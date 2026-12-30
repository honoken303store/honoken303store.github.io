# TOBAL2_duck_Training.py
# トバル2（DuckStation）のトレーニング用ツールをひとまとめにした小窓。
# 起動するとトップメニューが出るので、使う機能を1つ選ぶ。選んだ機能の画面に切り替わる。
#
#   1. フレーム表示   発生・持続・全体F、当たった時の硬直と有利F（読むだけ）
#   2. 2Pマクロ       2Pが操作するキャラに台本どおりの入力をさせる（コードを書き換える）
#   3. AIをクエストにする  CPUのAIをクエストの値にする（コードを書き換える）
#   4. ハイパー       技の後隙を0Fにする（ハイパーの残り時間を書き戻す）
#   5. 攻撃部位       当てた技の部位番号と、経験値が入る部位（読むだけ）
#
# 「バックステップ連打で転ばない」はメニューのチェックでON/OFF。どの機能を開いていても効く
# （開いている機能のGDB接続を借りて書く。メニュー画面にいる間は接続が無いので効かない）。仕組みは下の「共通」の節
#
# 同時に使えるのは1つだけ（DuckStationのGDBサーバーには1本しか繋がらないため）。
# 上の「◀ メニュー」で戻ると、その機能は終わる（書き換えたコードと値は元に戻し、GDBの接続も切る）。
# 窓を閉じた時も同じ。
#
# 準備: DuckStation 設定 → デバッグ → 「GDB サーバーを有効化」をオン（ポート2345）
# 起動: Windows は  py TOBAL2_duck_Training.py
#       Mac/Linux は python3 TOBAL2_duck_Training.py
# 必要なもの: 同じ場所の TOBAL2_duck_JKguard.py（GDBの読み書き・技表の読み込みを使う）と waza フォルダ
# ログ: logs/フレーム（フレーム表示）、logs/マクロ（台本の前回分）、logs/部位（攻撃部位）
#
# 2026-12-22 旧 TOBAL2_duck_FrameData.py / Macro.py / Training.py / Hyper.py / EXPpart.py を1つにまとめた。
# 各機能の中身（読み書きするアドレス・判定）は元のファイルのまま。

import csv
import json
import struct
import time
import tkinter as tk
import tkinter.font as tkfont
import traceback
from collections import deque
from datetime import datetime
from pathlib import Path
from tkinter import filedialog, messagebox

import TOBAL2_duck_JKguard as jk
from TOBAL2_duck_JKguard import GdbClient, LABEL_MODES, NAME_MAX, NAME_TABLE_ADDR, RAM, u16

# ---- 共通 ----
CHAR_BASE = 0x80123DCC     # キャラ構造体（1体目）。2体目は + CHAR_SIZE
CHAR_SIZE = 0x2244
OFF_CTRL = 0x06            # 操作者: 0=1P / 1=2P / 2=CPU
CTRL_NAME = {0: "1P", 1: "2P", 2: "CPU"}
FRAME_ADDR = RAM + 0x0F7EE8  # 通しのフレームカウンタ（u32）


def s16(v):
    v &= 0xFFFF
    return v - 0x10000 if v & 0x8000 else v


def u32(data, offset):
    return int.from_bytes(data[offset:offset + 4], "little")


# ---- バックステップ連打で転ばない（メニューのチェック。どの機能を開いていても効く）----
# 仕組み（2026-12-21 コードで確認、実機未確認）
#   ゲームのあちこちに「モード値 0x800F9068 が4（クエスト）かどうか」の分岐があり、分岐の直前の命令は全部
#     lbu v1,-0x6f98(v1)   （モード値を読む）
#   これを ori v1,zero,4（「モード値は4」とする）に差し替えると、その分岐だけクエストと同じ道を通る。
#   ・+0x2000 後ろへ動いたFの累計。クエスト以外で100以上になると転ぶ（0x8003B38C〜、動作0x2F0を入れて累計を0に戻す）
#   ・+0xC76 連続で後ろへ動いたF（最大40、動いていない間は1ずつ減る）。クエスト以外で11以上だと状態ビット 0x10000
#     （+0x1544）が立ち、その間に殴られると強制ダウン（0x8004FF68）・のけぞり関係の値が半分（0x8004E0FC）
#   ・差し替え: 0x8003B38C（転ぶ）と 0x80036898（ビット0x10000）。クエストではどちらも起きない
#   ・念のため、ONの間は +0x2000 が溜まってきたら0に戻す（コードの差し替えが効かなかった時の保険）
# GDBは1本しか繋がらないので、開いている機能の接続（tool.gdb）を借りて書く。
MODE_ADDR = 0x800F9068
QUEST_MODE = 4
ORIG_INSN = bytes.fromhex("68906390")   # lbu v1,-0x6f98(v1)
QUEST_INSN = bytes.fromhex("04000334")  # ori v1,zero,4
BACK_PATCHES = (0x8003B38C, 0x80036898)
OFF_BACK_TOTAL = 0x2000  # 後ろへ動いたFの累計（s16）
BACK_RESET_AT = 60       # 保険: 累計がこれ以上なら0に戻す（転ぶのは100）


def no_back_fall(gdb, on):
    """ON/OFF に合わせてコードを差し替える。戻り値は (表示の文字, 色)"""
    codes = [gdb.read(a, 4) for a in BACK_PATCHES]
    bad = [f"{a:08X}" for a, c in zip(BACK_PATCHES, codes) if c not in (ORIG_INSN, QUEST_INSN)]
    if bad:
        return f"ゲームの版が想定と違うので書き込みません（{bad[0]}）", "orange"
    in_quest = gdb.read(MODE_ADDR, 1)[0] == QUEST_MODE
    active = on and not in_quest
    want = QUEST_INSN if active else ORIG_INSN
    for a, c in zip(BACK_PATCHES, codes):
        if c != want:
            gdb.write(a, want)
    if active:
        for i in range(2):
            b = CHAR_BASE + CHAR_SIZE * i + OFF_BACK_TOTAL
            if s16(u16(gdb.read(b, 2), 0)) >= BACK_RESET_AT:
                gdb.write(b, struct.pack("<h", 0))
        return "効いています", "#6f6"
    if on:
        return "クエスト中なので何もしません", "#ff6"
    return "OFF", "#888"


def back_fall_restore(gdb):
    """元の命令に戻す（版が違う時は触らない）"""
    for a in BACK_PATCHES:
        if gdb.read(a, 4) == QUEST_INSN:
            gdb.write(a, ORIG_INSN)


# ==============================================================================
# 1. フレーム表示（旧 TOBAL2_duck_FrameData.py）
# ==============================================================================
# トバル2（DuckStation）のフレーム表示の小窓。GDBサーバー経由で読む（JKガード監視・バトルログと同じ方式）。
#
# 攻撃側（自分・敵どちらも）: 今出している技の 発生F・持続・全体F と、今そのモーションの何F目か
# 受ける側: 当たった瞬間に、ヒット（のけぞり）/ガード/ダウン と 硬直F・有利F を出す
#
# 使う値（2026-12-09 コードで確認）
#   +0x1B  今のモーションの何F目（u8、毎F +1）
#   +0x9A  持続の始まり＝発生（u8）  … 0x80033000 で +0x1B ≧ +0x9A になると段階 +0x98 が 1→2
#   +0x9B  持続の終わり（u8）          … +0x1B ≧ +0x9B で段階 2→3（硬直）
#   +0x9C  動けるF＝全体（u8）         … +0x1B ≧ +0x9C で段階 3→次。ヒット処理の R（0x8004FA98）も 9C − 1B
#          3つともモーション開始時（0x80032404〜）にモーションの見出しの4〜6バイト目から入る。攻撃でない動きは 0
#   +0x76  モーションの長さ（u8、参考）
#   +0xC7E 硬直の残り（s16、毎F −1）。ヒット処理 0x8004DDF0 が書く
#   +0xC14 動きの分類（先頭 08=ダウン版のやられ、09=のけぞり、0C=ガード硬直）
#   +0xC68 当たり種別（ビット 0x4 = カウンター）
#
# 通し発生（2026-12-15 追加）: ジャンプキックのように「ジャンプ 00D1 → 019A → 0199」とモーション（技ID）が切り替わる技は、
#   +0x9A が最後のモーションの中での発生なので、動き始めからのF数が分からない。そこで通しのフレームカウンタ 0x800F7EE8 で
#   「各モーションが始まった通しF」＝カウンタ − +0x1B を記録し、攻撃のモーションが発生Fに届いた瞬間に前のモーションをさかのぼって
#   通し発生 =（攻撃のモーションの始まり − 動き始め）+ 発生 を出す。1モーションだけの技なら 発生 と同じ値になる
#   さかのぼるのを止める所（＝ここまでは動き始めに含めない）:
#     待機の動き（立ち・前歩き・横移動・ガード・走り・技表の 待機ID）、やられ/ガード中、全体Fまで出し切った技、掴んだ後の動き、
#     STANCE_F 以上続いた動き（しゃがみ等の構えとみなす）
#   通し全体 = 動き始めから、最後のモーションの全体F（動けるF）まで
#   2026-12-30 直した点: ジャンプ 00D1・019A と、当たった後のつなぎ（161A など）は見出しが「発生1F」なので「もう攻撃が出た技」と
#     みなされ、そこで切れて通し発生が最後のモーションの発生（＝トレーニングモードの表示）と同じ値になっていた。
#     モーションの旗 +0x50（見出しの先頭4バイト）で打撃・掴みを見分け、連携の前の段も含めて最初の入力からの通しにした
#     例: チャコ Ｇ下､中 を空振りで最速 1619 10F → 1673 発生8F ＝ 通し発生18F・通し全体50F（データからの計算。当たると 161A をはさむので長くなる）
#
# 掴み（Ｇ＋中、全キャラ共通、2026-12-30 ディスクのデータで確認）: 当たらなくても、出した時点で記録する
#   02F1 発生10F 全体40F（正面）/ 00CD・00CE 16F・34F、00CF・00D0 20F・38F（向き違い）/ 0242・0243 17F・35F（出る条件は未確認）
#   0x800F7EE8 は1フレームに1増える前提（判定記録ツールで使っている値）。1つのモーションの中で カウンタの増え と +0x1B の増えが
#   食い違った時は状態表示に「カウンタずれ」の回数を出す
#
# 有利F = 受けた側の硬直 −（攻撃側の 9C − 1B）
#   どちらも毎F 1ずつ減るので、読むのが何F遅れても差は変わらない（ポーリングの遅れに強い）。
#   ただし「同じフレームの中でどちらが先に減るか」で ±1F ずれる可能性はある → トレーニングモードの表示と一度見比べること
# 硬直F は読んだ時点の値。前回の読み取りから攻撃側のFが2以上進んでいた時は「読み遅れ」として幅で出す
#
# 画面: 「表示: 技名/コマンド」ボタンで技の出し方を切り替え。有利不利は攻撃側から見て 動ける=プラス(緑)、動けない=マイナス(赤)
# 記録: logs/フレーム/日時.csv（当たりごとの1行）と 日時_まとめ.csv（技ごとの一覧、更新のたびに書き直す）
#       「CSV書き出し」ボタンで、まとめと同じ形のCSVを好きな場所に保存できる（技名とコマンドの両方の列あり）
#       技の一覧（表）は起動時は出さない。「CSV読み込み」ボタンでまとめ形式のCSVを読むと表が出て、以後の当たりも表に足される
#       （読み込む前の当たりも裏では数えていて、読み込んだ時に表に一緒に並ぶ）

PLAYER_BASE = RAM + 0x123DCC
ENEMY_BASE = RAM + 0x126010
SIDES = (("player", "自分", PLAYER_BASE), ("enemy", "敵", ENEMY_BASE))
OTHER = {"player": "enemy", "enemy": "player"}

HEAD_SIZE = 0xA6       # +0x00〜+0xA5（名前番号 +0x05、F +0x1B、技ID +0x1C、長さ +0x76、段階 +0x98、9A〜9C、HP +0xA4）
HIT_OFFSET = 0xC10     # +0xC10〜+0xC81（分類 +0xC14、当たり種別 +0xC68、硬直 +0xC7E、カウンター加算 +0xC80）
HIT_SIZE = 0xC82 - HIT_OFFSET
NO_DATA = (0, 0xFF)    # 9C がこの値なら攻撃のフレームデータなし

HIT_KINDS = {0x08: "ダウン", 0x09: "ヒット", 0x0C: "ガード"}
HURT_KINDS = {0x08, 0x09, 0x0A, 0x0B, 0x0C}   # やられ・ガード中（通し発生のさかのぼりはここで止める）
# 通し発生に含めない待機の動き: 待機ID 0000・立ち・前歩き・横移動・ガード・走り（技表の 待機ID も起動時に足す）
IDLE_MOVES = {0x0000, 0x0003, 0x0008, 0x0009, 0x0037, 0x01D4}
STANCE_F = 90           # これ以上続いた攻撃でない動きは構え（しゃがみ等）とみなし、動き始めに含めない
CHAIN_KEEP = 16         # 覚えておくモーションの数
COUNTER_BIT = 0x4
# モーションの旗 +0x50
FLAG_ATTACK = 0x40      # 技の動き（打撃・掴み・当たった後のつなぎ）
FLAG_STRIKE = 0x200     # 打撃の判定がある
FLAG_GRAB = 0x40000     # 掴みの判定がある（FLAG_ATTACK と両方）
JUMP_FLAGS = 0x20       # ジャンプ 00D1・019A は旗がこれだけ
# 掴みの名前（Ｇ＋中。1発目の枠 327〜331 と 337・338。全キャラ同じ技ID）
GRAB_NAMES = {0x02F1: "掴み", 0x00CE: "掴み(向き1)", 0x00CD: "掴み(向き2)", 0x00CF: "掴み(向き3)", 0x00D0: "掴み(向き4)",
              0x0243: "掴み(0243)", 0x0242: "掴み(しゃがみ0242)"}
PHASES = {1: "発生前", 2: "持続中", 3: "硬直中"}

POLL_MS = 16            # 約1フレーム
RETRY_MS = 1000
READ_TRIES = 3          # 読んでいる途中でフレームが進んだら読み直す回数
SETTLE_POLLS = 4        # 硬直が増えてから分類（09/0C/08）が入るまで待つ回数
MAIN_RAM_END = RAM + 0x200000
LOG_DIR = Path(__file__).resolve().parent / "logs" / "フレーム"
MEMORY_KEEP = 50                           # 技ごとに残す通し発生の数（新しい方から）
HISTORY_LINES = 300
PLUS_COLOR = "#1f9d3a"   # 有利（プラス）
MINUS_COLOR = "#d62828"  # 不利（マイナス）
# 画面の表: (見出し, 幅px, 左寄せか)。見出しが空の列は 技名/コマンド（切り替えで変わる）
TABLE_COLUMNS = (("攻撃側", 50, False), ("技ID", 50, False), ("", 230, True), ("発生", 40, False), ("通し発生", 60, False),
                 ("持続", 60, False), ("全体", 40, False), ("通し全体", 60, False), ("ヒット硬直", 76, False), ("ヒット有利不利", 96, False),
                 ("ガード硬直", 76, False), ("ガード有利不利", 96, False))

EVENT_HEADER = ["時刻", "攻撃側", "技ID", "技名", "コマンド", "発生", "通し発生", "通しの内訳", "持続", "全体", "通し全体", "当たった時のF", "受けた側", "結果", "カウンター",
                "硬直(読んだ時)", "読み遅れF", "攻撃側の残り", "有利不利F", "ダメージ", "カウンター加算", "受けた側の分類", "敵名", "モーション長"]
SUMMARY_HEADER = ["攻撃側", "技ID", "技名", "コマンド", "発生", "通し発生(最新)", "通し発生(範囲)", "通しの内訳(最新)", "持続", "全体", "通し全体(最新)", "通し全体(範囲)",
                  "ヒット回数", "ヒット硬直", "ヒット有利不利(最新)", "ヒット有利不利(範囲)",
                  "ガード回数", "ガード硬直", "ガード有利不利(最新)", "ガード有利不利(範囲)", "ダウン回数", "最後の敵"]


def parse_side(head, hit):
    h = lambda off: off - HIT_OFFSET
    return {
        "name_id": head[0x05],
        "frame": head[0x1B],
        "move": u16(head, 0x1C),
        "flags": u32(head, 0x50),
        "length": head[0x76],
        "phase": head[0x98],
        "start": head[0x9A],
        "active_end": head[0x9B],
        "total": head[0x9C],
        "hp": u16(head, 0xA4),
        "kind": u32(hit, h(0xC14)) >> 24,
        "hit_flags": u32(hit, h(0xC68)),
        "stun": s16(u16(hit, h(0xC7E))),
        "counter_add": s16(u16(hit, h(0xC80))),
    }


def read_state(gdb):
    """自分・敵の F と硬直を同じフレームのものとして読む。最初と最後で値（通しのフレームカウンタも）が変わっていたら読み直す"""
    for _ in range(READ_TRIES):
        gf = gdb.read(FRAME_ADDR, 4)
        hits = {key: gdb.read(base + HIT_OFFSET, HIT_SIZE) for key, _, base in SIDES}
        heads = {key: gdb.read(base, HEAD_SIZE) for key, _, base in SIDES}
        again = {key: gdb.read(base + 0xC7E, 2) for key, _, base in SIDES}
        gf_again = gdb.read(FRAME_ADDR, 4)
        if gf == gf_again and all(again[key] == hits[key][0xC7E - HIT_OFFSET:0xC80 - HIT_OFFSET] for key, _, _ in SIDES):
            break
    state = {key: parse_side(heads[key], hits[key]) for key, _, _ in SIDES}
    state["gf"] = u32(gf_again, 0)
    return state


def has_data(side):
    return side["total"] not in NO_DATA and side["start"] not in NO_DATA


def is_grab(side):
    return side["flags"] & (FLAG_GRAB | FLAG_ATTACK) == FLAG_GRAB | FLAG_ATTACK


def is_move(side):
    """打撃か掴みの判定が出る技（ジャンプや、当たった後のつなぎは含まない）"""
    return has_data(side) and (bool(side["flags"] & FLAG_STRIKE) or is_grab(side))


def active_text(side):
    end = side["active_end"]
    if end in NO_DATA or end <= side["start"]:
        return "-"
    return f"{side['start']}〜{end - 1}"


def move_name(move, mode=0):
    """技表（waza フォルダ）に載っている技だけ名前を出す。mode: 0=技名、1=コマンド（CSV は常に技名）"""
    return jk.KNOWN_IDS[move][mode] if move in jk.KNOWN_IDS else ""


def move_short(move):
    """内訳用。技表の名前があれば ID(名前)"""
    name = move_name(move)
    return f"{move:04X}({name})" if name else f"{move:04X}"


def through_parts_text(t):
    """通し発生の内訳: 00D1(ジャンプ) 9F → 019A 5F → 0199 発生4F"""
    if t is None:
        return ""
    return " → ".join([f"{move_short(m)} {n}F" for m, n in t["before"]] + [f"{move_short(t['move'])} 発生{t['start']}F"])


class Chain:
    """片方のキャラのモーションの並びを覚えて、攻撃が発生Fに届いた時に動き始めからの通し発生を出す"""

    def __init__(self, idle_moves=IDLE_MOVES):
        self.idle = set(idle_moves)
        self.segs = []          # {"move", "begin"(通しF), "data", "start", "active", "hurt", "frame", "gf"}
        self.last = None        # 最後に出した通し発生
        self.mismatch = 0       # カウンタと +0x1B の増えが食い違った回数

    def reset(self):
        self.segs.clear()

    def update(self, side, gf):
        """今のモーションが発生Fに届いた瞬間だけ、通し発生の dict を返す"""
        cur = self.segs[-1] if self.segs else None
        if cur is None or side["move"] != cur["move"] or side["frame"] < cur["frame"]:
            cur = {"move": side["move"], "begin": gf - side["frame"], "data": has_data(side), "start": side["start"],
                   "whole": side["total"], "is_move": is_move(side), "grab": is_grab(side),
                   "attack": bool(side["flags"] & FLAG_ATTACK), "jump": side["flags"] == JUMP_FLAGS, "active": False, "hurt": False, "frame": side["frame"], "gf": gf}
            self.segs.append(cur)
            del self.segs[:-CHAIN_KEEP]
        elif gf - cur["gf"] != side["frame"] - cur["frame"]:
            self.mismatch += 1
        cur["frame"], cur["gf"] = side["frame"], gf
        if side["kind"] in HURT_KINDS:
            cur["hurt"] = True
        if cur["data"] and not cur["active"] and not cur["hurt"] and side["frame"] >= cur["start"]:
            cur["active"] = True
            if cur["is_move"]:
                self.last = self.through()
                return self.last
        return None

    def stops(self, seg, length):
        if seg["move"] in self.idle or seg["hurt"] or length >= STANCE_F:
            return True
        if not seg["active"] or seg["jump"]:
            return False
        # 発生Fを過ぎた動き: 連携の前の段なら含める。掴んだ後・技でない動き・全体Fまで出し切った技なら止める
        return seg["grab"] or not seg["attack"] or length >= seg["whole"]

    def through(self):
        """最後のモーション（今発生した攻撃）から前へさかのぼる"""
        att = self.segs[-1]
        first = len(self.segs) - 1
        while first > 0:
            seg = self.segs[first - 1]
            if self.stops(seg, self.segs[first]["begin"] - seg["begin"]):
                break
            first -= 1
        before = [(self.segs[i]["move"], self.segs[i + 1]["begin"] - self.segs[i]["begin"])
                  for i in range(first, len(self.segs) - 1)]
        return {"move": att["move"], "begin": att["begin"], "start": att["start"], "before": before,
                "grab": att["grab"], "single": att["whole"],
                "total": att["begin"] - self.segs[first]["begin"] + att["start"],     # 通し発生
                "whole": att["begin"] - self.segs[first]["begin"] + att["whole"]}     # 通し全体

    def current(self, side):
        """今出ている攻撃の通し発生（まだ発生していない・別の技なら None）"""
        t = self.last
        if t and self.segs and self.segs[-1]["move"] == side["move"] == t["move"] and self.segs[-1]["begin"] == t["begin"]:
            return t
        return None


def adv_text(value):
    return "-" if value is None else f"{value:+d}"


def adv_show(value, unit=""):
    """画面用。攻撃側から見て 動ける側=プラス、動けない側=マイナス、五分=±0"""
    if value is None:
        return "-"
    return ("±0" if value == 0 else f"{value:+d}") + unit


def adv_tag(value):
    """プラス=緑、マイナス=赤（五分と不明は色なし）"""
    if not value:
        return ""
    return "plus" if value > 0 else "minus"


def table_tabs():
    """各行は「\\t列1\\t列2…」で書く。左寄せの列は列の左端、それ以外は列の真ん中にタブ位置を置く"""
    tabs, x = [], 0
    for _, width, left in TABLE_COLUMNS:
        tabs += [str(x + 4), "left"] if left else [str(x + width // 2), "center"]
        x += width
    return tabs


def segments_args(segments):
    """[(文字, タグ), ...] → Text.insert にそのまま渡せる形"""
    return [x for text, tag in segments for x in (text, tag)]


class MoveStats:
    """技ごとのまとめ。硬直・有利はダメージ（レベル差）で変わるので最新と範囲を持つ"""

    def __init__(self, side, move, start, active, total):
        self.side, self.move = side, move
        self.start, self.active, self.total = start, active, total
        self.results = {"ヒット": [], "ガード": [], "ダウン": []}
        self.enemy = ""
        self.through_begin = None
        self.wholes = []    # [通し全体]。through と同じ並び
        self.through = []   # [(通し発生, 内訳の文字)]。ジャンプ攻撃は押すタイミングで変わるので最新と範囲を出す

    def add_through(self, t):
        """同じ1回の技が何回当たっても1回だけ数える（モーションの始まりの通しFで見分ける）"""
        if t is not None and t["begin"] != self.through_begin:
            self.through_begin = t["begin"]
            self.through.append((t["total"], through_parts_text(t)))
            del self.through[:-MEMORY_KEEP]
            self.wholes.append(t["whole"])
            del self.wholes[:-MEMORY_KEEP]

    def whole_cells(self):
        if not self.wholes:
            return ["", ""]
        lo_, hi_ = min(self.wholes), max(self.wholes)
        return [self.wholes[-1], f"{lo_}〜{hi_}" if lo_ != hi_ else ""]

    def whole_show(self):
        latest, span = self.whole_cells()
        return f"{latest}*" if span else str(latest)

    def through_cells(self):
        if not self.through:
            return ["", "", ""]
        totals = [n for n, _ in self.through]
        span = f"{min(totals)}〜{max(totals)}" if min(totals) != max(totals) else ""
        return [self.through[-1][0], span, self.through[-1][1]]

    def through_show(self):
        if not self.through:
            return ""
        totals = [n for n, _ in self.through]
        return str(self.through[-1][0]) + ("*" if min(totals) != max(totals) else "")

    def add(self, result, stun, adv):
        self.results.setdefault(result, []).append((stun, adv))

    def cells(self, result):
        rows = self.results.get(result, [])
        if not rows:
            return [0, "", "", ""]
        advs = [a for _, a in rows if a is not None]
        stun = rows[-1][0]
        span = f"{adv_show(min(advs))}〜{adv_show(max(advs))}" if advs and min(advs) != max(advs) else ""
        return [len(rows), stun, adv_show(rows[-1][1]), span]

    def row(self):
        return [self.side, f"{self.move:04X}", move_name(self.move), move_name(self.move, 1),
                self.start, *self.through_cells(), self.active, self.total, *self.whole_cells(),
                *self.cells("ヒット"), *self.cells("ガード"), len(self.results["ダウン"]), self.enemy]


class Tracker:
    """読み取りごとの状態から、当たり（硬直が増えた瞬間）を見つけて有利Fを出す。GUIなしで試せるように分けてある"""

    def __init__(self, idle_moves=IDLE_MOVES):
        self.prev = None
        self.pending = {}   # 受けた側 → 分類待ちの当たり
        self.stats = {}     # (攻撃側, 技ID, 発生, 全体) → MoveStats
        self.chains = {key: Chain(idle_moves) for key, _, _ in SIDES}
        self.started = []   # この読み取りで発生Fに届いた攻撃 [(攻撃側, 通し発生)]

    def reset(self):
        """接続が切れた時など。前の読み取りとのつながりを捨てる"""
        self.prev = None
        for chain in self.chains.values():
            chain.reset()

    def update(self, state, enemy_name=""):
        """確定した当たりのリストを返す"""
        done = []
        prev = self.prev
        self.started = []
        for key, _, _ in SIDES:
            t = self.chains[key].update(state[key], state["gf"])
            if t is not None:
                self.started.append((key, t))
                me = state[key]     # 当たらなくても（空振り・掴みでも）表に載せる
                stats = self.stats_for(key, me["move"], me["start"], active_text(me), me["total"])
                stats.add_through(t)
                stats.enemy = enemy_name
        for key, label, _ in SIDES:
            me, attacker_key = state[key], OTHER[key]
            att = state[attacker_key]
            if prev is not None:
                before = prev[key]
                rose = me["stun"] > max(before["stun"], 0)
                entered = me["kind"] in HIT_KINDS and me["kind"] != before["kind"]
                if (rose or entered) and key not in self.pending:
                    att_before = prev[attacker_key]
                    same_move = att_before["move"] == att["move"] and att["frame"] >= att_before["frame"]
                    late = max(att["frame"] - att_before["frame"] - 1, 0) if same_move else None
                    remain = att["total"] - att["frame"] if has_data(att) else None
                    self.pending[key] = {
                        "time": datetime.now(), "polls": 0, "attacker": attacker_key, "move": att["move"],
                        "start": att["start"], "active": active_text(att), "total": att["total"], "length": att["length"],
                        "frame": att["frame"], "has_data": has_data(att), "stun": me["stun"], "late": late,
                        "remain": remain, "hp_before": before["hp"], "enemy": enemy_name,
                        "through": self.chains[attacker_key].current(att),
                    }
                elif key in self.pending and rose:
                    # 分類待ちの間にもっと大きな硬直が入った（分類が入るのと同時に書き直された）→ 値を取り直す
                    p = self.pending[key]
                    p["stun"] = me["stun"]
                    if p["has_data"] and att["move"] == p["move"]:
                        p["remain"] = att["total"] - att["frame"]
            if key in self.pending:
                p = self.pending[key]
                p["polls"] += 1
                if me["kind"] in HIT_KINDS or p["polls"] > SETTLE_POLLS:
                    del self.pending[key]
                    done.append(self.finish(p, key, me))
        self.prev = state
        return done

    def stats_for(self, attacker_key, move, start, active, total):
        side = dict((k, l) for k, l, _ in SIDES)[attacker_key]
        return self.stats.setdefault((side, move, start, total), MoveStats(side, move, start, active, total))

    def finish(self, p, defender, me):
        result = HIT_KINDS.get(me["kind"], f"分類{me['kind']:02X}")
        counter = bool(me["hit_flags"] & COUNTER_BIT) and result != "ガード"
        adv = None
        if p["remain"] is not None and result in ("ヒット", "ガード"):
            adv = p["stun"] - p["remain"]
        event = {**p, "defender": defender, "result": result, "counter": counter, "adv": adv,
                 "damage": max(p["hp_before"] - me["hp"], 0), "counter_add": me["counter_add"], "kind": me["kind"]}
        if p["has_data"]:
            stats = self.stats_for(p["attacker"], p["move"], p["start"], p["active"], p["total"])
            stats.add(result, p["stun"], adv)
            stats.add_through(p["through"])
            stats.enemy = p["enemy"]
        return event


def event_row(e):
    labels = {k: l for k, l, _ in SIDES}
    return [e["time"].strftime("%H:%M:%S.%f")[:-3], labels[e["attacker"]], f"{e['move']:04X}", move_name(e["move"]),
            move_name(e["move"], 1), e["start"] if e["has_data"] else "",
            "" if e["through"] is None else e["through"]["total"], through_parts_text(e["through"]), e["active"] if e["has_data"] else "", e["total"] if e["has_data"] else "",
            "" if e["through"] is None else e["through"]["whole"], e["frame"], labels[e["defender"]], e["result"], "あり" if e["counter"] else "",
            e["stun"], "" if e["late"] is None else e["late"], "" if e["remain"] is None else e["remain"],
            "" if e["adv"] is None else adv_show(e["adv"]), e["damage"], e["counter_add"], f"{e['kind']:02X}", e["enemy"], e["length"]]


def stun_text(e):
    """読み遅れがあれば幅で出す（遅れた分だけ硬直が減って見えている）"""
    if e["late"]:
        return f"{e['stun']}〜{e['stun'] + e['late']}F"
    return f"{e['stun']}F"


def event_segments(e, mode=0):
    """当たり1回分の表示。有利不利の数字だけ色を付けるので (文字, タグ) のリストで返す"""
    labels = {k: l for k, l, _ in SIDES}
    name = move_name(e["move"], mode) or f"{e['move']:04X}"
    result = e["result"] + ("(カウンター)" if e["counter"] else "")
    head = f"{labels[e['attacker']]}の{name} → {result}  "
    damage = f"  ダメ{e['damage']}"
    if e["result"] == "ダウン":
        return [(f"{head}ダウン {e['stun']}F{damage}", "")]
    return [(f"{head}硬直 {stun_text(e)}  有利不利 ", ""), (adv_show(e["adv"], "F"), adv_tag(e["adv"])), (damage, "")]


def append_csv(path, header, row):
    is_new = not path.exists()
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8-sig", newline="") as f:
        w = csv.writer(f)
        if is_new:
            w.writerow(header)
        w.writerow(row)


def write_summary(path, stats):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    with tmp.open("w", encoding="utf-8-sig", newline="") as f:
        w = csv.writer(f)
        w.writerow(SUMMARY_HEADER)
        for s in sorted(stats.values(), key=lambda s: (s.side, s.move)):
            w.writerow(s.row())
    tmp.replace(path)


def to_int(text):
    try:
        return int(text)
    except (TypeError, ValueError):
        return None


def adv_parse(text):
    """adv_show の逆。「±0」「+3」「-11」→ 数、それ以外 → None"""
    text = (text or "").strip()
    return 0 if text == "±0" else to_int(text)


def span_parse(text, parse):
    """「a〜b」→ (a, b)。範囲が無ければ None"""
    if "〜" not in (text or ""):
        return None
    lo, hi = (parse(x) for x in text.split("〜", 1))
    return None if lo is None or hi is None else (lo, hi)


def load_summary_csv(path):
    """まとめ.csv / CSV書き出し と同じ形のCSVを読んで、Tracker.stats と同じ形の辞書を返す。
    CSVには最新と範囲しか無いので、範囲の両端と最新を当たりとして置き直す（回数は CSV の回数にそろえる）"""
    stats = {}
    with Path(path).open(encoding="utf-8-sig", newline="") as f:
        reader = csv.DictReader(f)
        missing = [h for h in ("攻撃側", "技ID", "発生", "全体") if h not in (reader.fieldnames or [])]
        if missing:
            raise ValueError(f"まとめの形のCSVではありません（{'・'.join(missing)} の列が無い）")
        for r in reader:
            r = {k.replace("有利(", "有利不利("): v for k, v in r.items() if k}   # 12/12 の古い列名（ヒット有利(最新) 等）も読む
            try:
                move = int(r["技ID"], 16)
            except (TypeError, ValueError):
                continue
            s = MoveStats(r["攻撃側"], move, to_int(r["発生"]), r.get("持続", ""), to_int(r["全体"]))
            s.enemy = r.get("最後の敵", "")
            latest = to_int(r.get("通し発生(最新)"))
            if latest is not None:
                span = span_parse(r.get("通し発生(範囲)"), to_int)
                s.through = [(n, "") for n in (span or ())] + [(latest, r.get("通しの内訳(最新)", ""))]
            whole = to_int(r.get("通し全体(最新)"))
            if whole is not None:
                s.wholes = [*(span_parse(r.get("通し全体(範囲)"), to_int) or ()), whole]
            for result in ("ヒット", "ガード"):
                count = to_int(r.get(f"{result}回数")) or 0
                if not count:
                    continue
                stun = to_int(r.get(f"{result}硬直"))
                span = span_parse(r.get(f"{result}有利不利(範囲)"), adv_parse)
                latest = adv_parse(r.get(f"{result}有利不利(最新)"))
                ends = [a for a in (span or ()) if a != latest]   # 最新が範囲の端なら、もう片方の端だけ足せば範囲が戻る
                rows = [(stun, a) for a in ends][:count - 1] + [(stun, latest)]
                for _ in range(count - len(rows)):
                    rows.insert(0, rows[-1])
                for stun_, adv in rows:
                    s.add(result, stun_, adv)
            for _ in range(to_int(r.get("ダウン回数")) or 0):
                s.add("ダウン", None, None)
            stats[(s.side, s.move, s.start, s.total)] = s
    return stats


class FrameData:
    def __init__(self, root, parent):
        self.root = root
        self.parent = parent
        self.closed = False
        files, errors = jk.load_waza()
        jk.build_known_ids(files)
        for move, name in GRAB_NAMES.items():
            jk.KNOWN_IDS.setdefault(move, (name, "Ｇ中"))
        self.gdb = GdbClient()
        idle = set(IDLE_MOVES)
        for data in files.values():
            idle |= {int(i, 16) for i in data.get("待機ID", [])}
        self.tracker = Tracker(idle)
        self.table_shown = False    # 技の一覧はCSVを読み込むまで出さない
        self.names = {}
        started = f"{datetime.now():%Y%m%d_%H%M%S}"
        self.event_path = LOG_DIR / f"{started}.csv"
        self.summary_path = LOG_DIR / f"{started}_まとめ.csv"
        self.events = 0
        self.last_tick = None
        self.interval_ms = 0.0
        self.mode = 0               # 0=技名、1=コマンド（ボタンで切り替え）
        self.last_state = None
        self.last_event = None
        self.history_items = deque(maxlen=HISTORY_LINES)  # (時刻, 当たり) か (None, メッセージ)。新しい順
        font = "TkFixedFont"
        top = tk.Frame(self.parent)
        top.pack(fill="x", padx=6, pady=(6, 0))
        self.status = tk.Label(top, text="接続待ち", font=font, anchor="w")
        self.status.pack(side="left", fill="x", expand=True)
        self.mode_button = tk.Button(top, text=f"表示: {LABEL_MODES[self.mode]}", command=self.toggle_mode)
        self.mode_button.pack(side="right")
        tk.Button(top, text="CSV書き出し", command=self.export_csv).pack(side="right", padx=(0, 4))
        tk.Button(top, text="CSV読み込み", command=self.import_csv).pack(side="right", padx=(0, 4))
        self.moves = tk.Label(self.parent, text="", font=font, justify="left", anchor="w")
        self.moves.pack(fill="x", padx=6, pady=4)
        bg = self.root.cget("bg")
        self.last = self.make_text(height=2, font=(font, 14, "bold"), fg="#1a4f9c", bg=bg, wrap="char",
                                   relief="flat", borderwidth=0, highlightthickness=0)
        self.last.pack(fill="x", padx=6, pady=(0, 4))

        self.table = self.make_text(height=11, width=1, font="TkDefaultFont", wrap="none", tabs=table_tabs())
        self.table.tag_configure("head", font=("TkDefaultFont", 0, "bold"))
        self.history = self.make_text(height=8, width=70, font=font, wrap="none")
        self.history.pack(fill="both", expand=True, padx=6, pady=6)
        for line in reversed(errors):
            self.history_items.appendleft((None, line))
        self.show_last()
        self.refresh_table()
        self.render_history()
        self.root.after(0, self.tick)

    def make_text(self, **options):
        """読むだけの Text。プラス/マイナスの色のタグを付けておく"""
        w = tk.Text(self.parent, state="disabled", cursor="arrow", **options)
        w.tag_configure("plus", foreground=PLUS_COLOR)
        w.tag_configure("minus", foreground=MINUS_COLOR)
        return w

    def set_text(self, widget, segments):
        widget.config(state="normal")
        widget.delete("1.0", "end")
        if segments:
            widget.insert("1.0", *segments_args(segments))
        widget.config(state="disabled")

    def export_csv(self):
        """表の中身（技ごとのまとめ）を好きな場所に書き出す。自動の まとめ.csv と同じ形"""
        if not self.tracker.stats:
            messagebox.showinfo("CSV書き出し", "まだ書き出す技がありません（当たりが記録されると表に並びます）", parent=self.root)
            return
        LOG_DIR.mkdir(parents=True, exist_ok=True)
        path = filedialog.asksaveasfilename(
            parent=self.root, title="フレーム表をCSVで書き出す", initialdir=LOG_DIR,
            initialfile=f"フレーム表_{datetime.now():%Y%m%d_%H%M%S}.csv",
            defaultextension=".csv", filetypes=[("CSV", "*.csv")])
        if not path:
            return
        write_summary(Path(path), self.tracker.stats)
        self.add_history((None, f"CSVに書き出しました: {path}（{len(self.tracker.stats)}技）"))

    def import_csv(self):
        """まとめ形式のCSVを読んで表に並べ、表を出す。同じ技（攻撃側・技ID・発生・全体が同じ）は今回の記録の方を残す"""
        LOG_DIR.mkdir(parents=True, exist_ok=True)
        path = filedialog.askopenfilename(
            parent=self.root, title="フレーム表のCSVを読み込む", initialdir=LOG_DIR, filetypes=[("CSV", "*.csv")])
        if not path:
            return
        try:
            loaded = load_summary_csv(path)
        except (OSError, ValueError, UnicodeDecodeError, csv.Error) as e:
            messagebox.showerror("CSV読み込み", f"読めませんでした: {e}", parent=self.root)
            return
        added = 0
        for key, s in loaded.items():
            if key not in self.tracker.stats:
                self.tracker.stats[key] = s
                added += 1
        if not self.table_shown:
            self.table_shown = True
            self.table.pack(fill="both", expand=True, padx=6, before=self.history)
        self.refresh_table()
        self.add_history((None, f"CSVを読み込みました: {path}（{len(loaded)}技、うち新しく表に足した {added}技）"))

    def toggle_mode(self):
        self.mode = 1 - self.mode
        self.mode_button.config(text=f"表示: {LABEL_MODES[self.mode]}")
        self.show_last()
        self.refresh_table()
        self.render_history()
        if self.last_state is not None:
            self.render(self.last_state)

    def show_last(self):
        if self.last_event is None:
            self.set_text(self.last, [("（まだ当たりなし）", "")])
        else:
            self.set_text(self.last, event_segments(self.last_event, self.mode))

    def history_segments(self, item):
        when, e = item
        if when is None:
            return [(e, "")]
        return [(f"{when:%H:%M:%S} ", ""), *event_segments(e, self.mode)]

    def render_history(self):
        segments = []
        for i, item in enumerate(self.history_items):
            segments += ([("\n", "")] if i else []) + self.history_segments(item)
        self.set_text(self.history, segments)

    def add_history(self, item):
        """新しい行を先頭に足す（全部を書き直さない）"""
        self.history_items.appendleft(item)
        self.history.config(state="normal")
        newline = [("\n", "")] if len(self.history_items) > 1 else []
        self.history.insert("1.0", *segments_args(self.history_segments(item) + newline))
        self.history.delete(f"{HISTORY_LINES + 1}.0 -1c", "end")
        self.history.config(state="disabled")

    def close(self):
        self.closed = True
        self.gdb.close()

    def enemy_name(self, name_id):
        if name_id not in self.names:
            pointer = int.from_bytes(self.gdb.read(NAME_TABLE_ADDR + name_id * 4, 4), "little")
            if not RAM <= pointer <= MAIN_RAM_END - NAME_MAX:
                return f"?{name_id}"
            self.names[name_id] = self.gdb.read(pointer, NAME_MAX).split(b"\0")[0].decode("latin1")
        return self.names[name_id]

    def move_line(self, key, label, side):
        name = move_name(side["move"], self.mode)
        head = f"{label} 技{side['move']:04X} {name}"
        last = self.tracker.chains[key].last
        # 最後に出した技の数字は、技が終わって立ちに戻っても残す
        through = "\n    最後の技 -\n"
        if last:
            last_name = move_name(last["move"], self.mode) or f"{last['move']:04X}"
            through = (f"\n    最後の技 {last_name}  発生 {last['start']}F  全体 {last['single']}F"
                       f"  ／ 通し発生 {last['total']}F  通し全体 {last['whole']}F\n      内訳 {through_parts_text(last)}")
        if not has_data(side):
            return f"{head}\n    （攻撃ではない動き）  {side['frame']}F目{through}"
        phase = PHASES.get(side["phase"], "動ける" if side["frame"] >= side["total"] else f"段階{side['phase']}")
        return (f"{head}\n    発生 {side['start']}F  持続 {active_text(side)}  全体 {side['total']}F"
                f"   今 {side['frame']}F目 {phase}{through}")

    def render(self, state):
        self.last_state = state
        mismatch = sum(c.mismatch for c in self.tracker.chains.values())
        self.status.config(text=f"接続中  当たり {self.events}回  間隔 {self.interval_ms:.0f}ms"
                                + (f"  カウンタずれ {mismatch}回" if mismatch else ""))
        self.moves.config(text="\n".join(self.move_line(key, label, state[key]) for key, label, _ in SIDES))

    def refresh_table(self):
        if not self.table_shown:
            return
        heads = [h if h else LABEL_MODES[self.mode] for h, _, _ in TABLE_COLUMNS]
        segments = [("\t" + "\t".join(heads), "head")]
        for s in sorted(self.tracker.stats.values(), key=lambda s: (s.side, s.move)):
            cells = [s.side, f"{s.move:04X}", move_name(s.move, self.mode), s.start, s.through_show(), s.active, s.total, s.whole_show()]
            segments.append(("\n\t" + "\t".join(str(c) for c in cells), ""))
            for result in ("ヒット", "ガード"):
                rows = s.results.get(result, [])
                stun, adv = rows[-1] if rows else ("", None)
                segments.append((f"\t{stun}\t", ""))
                segments.append((adv_show(adv) if rows else "", adv_tag(adv)))
        self.set_text(self.table, segments)

    def tick(self):
        if self.closed:
            return
        now = time.perf_counter()
        if self.last_tick is not None:
            self.interval_ms += ((now - self.last_tick) * 1000 - self.interval_ms) * 0.05
        self.last_tick = now
        try:
            if self.gdb.sock is None:
                self.gdb.connect()
            state = read_state(self.gdb)
            enemy = self.enemy_name(state["enemy"]["name_id"])
            for e in self.tracker.update(state, enemy):
                self.events += 1
                append_csv(self.event_path, EVENT_HEADER, event_row(e))
                self.last_event = e
                self.show_last()
                self.add_history((e["time"], e))
                if e["has_data"]:
                    write_summary(self.summary_path, self.tracker.stats)
                    self.refresh_table()
            for key, t in self.tracker.started:
                if t["grab"]:       # 掴みは当たりとして数えないので、出した時に履歴へ1行出す
                    label = "自分" if key == "player" else "敵"
                    self.add_history((None, f"{datetime.now():%H:%M:%S} {label}の{move_name(t['move']) or '掴み'}({t['move']:04X})"
                                            f"  発生 {t['start']}F  全体 {t['single']}F"))
            if self.tracker.started:
                write_summary(self.summary_path, self.tracker.stats)
                self.refresh_table()
            self.render(state)
        except (OSError, ConnectionError) as e:
            self.gdb.close()
            self.tracker.reset()
            self.last_tick = None
            self.status.config(text=f"接続待ち: {e}")
            self.root.after(RETRY_MS, self.tick)
            return
        except Exception as e:
            last = traceback.format_exc().strip().splitlines()
            self.add_history((None, f"エラー: {type(e).__name__}: {e} @ {last[-3].strip() if len(last) >= 3 else ''}"))
            self.gdb.close()
            self.tracker.reset()
            self.last_tick = None
            self.root.after(RETRY_MS, self.tick)
            return
        spent_ms = (time.perf_counter() - now) * 1000
        self.root.after(max(1, round(POLL_MS - spent_ms)), self.tick)


# ==============================================================================
# 2. 2Pマクロ（旧 TOBAL2_duck_Macro.py）
# ==============================================================================
# トバル2（DuckStation）の2P入力マクロ。対戦モード・トレーニングで「2Pが操作するキャラ」に台本どおりの入力をさせる。
#
# 仕組み（2026-12-15 コードで確認）
#   キャラ構造体 0x80123DCC + 0x2244×i（i=0,1）
#     +0x06   操作者: 0=1P / 1=2P / 2=CPU
#     +0x1BE4 そのFのボタン（u16）→ 入力履歴 +0x19E4（128F分）に入り、技の判定はそこから読む
#   2Pのボタンは 0x80038A7C〜 で 0x80128334（ポート2のパッド値）から +0x1BE4 に写される
#     方向: 上0x1000 右0x2000 下0x4000 左0x8000 / ボタン: G=0x08 上=0x10 下=0x40 中=0x80
#   ここを「フック」へのジャンプに差し替え、フックが台本の表からボタンを出す。
#   表の再生はゲームの中で1Fずつ進むので、GDBの読み書きの遅れに関係なくフレーム単位で正確。
#
#   前/後: カメラの角度 gp+0x1018 とキャラの角度 +0xC60 から、どちらの横キーが前か計算する（0x80039614〜 と同じ計算）
#          50msごとに計算して変換表を書き直す。↑/↓ は画面の上下キーそのまま。
#
# 空き領域 0x8010C000〜: 手元のステート20個すべてで0だった（ゲームが使っていない前提。万一ほかの値が入っていたら書かない）
#
# 台本の書き方（1行＝入力とF数）
#   中 1        中を1F押す
#   - 1         何も押さない（5 でも可）
#   待機 20     何も押さずに20F待つ（「- 20」と同じ）
#   20          数字だけの行（2桁以上）も待ち。1桁はテンキーの方向（2=↓）なのでそのまま
#   6+中 1      前＋中（+ は省略可: 6中 1）
#   2 5         しゃがみ5F
#   方向はテンキー表記（6=前 4=後 8=↑ 2=↓ 9/7/3/1=斜め）か →←↑↓。ボタンは 上 中 下 G
#   F数を省くと1F。# から後ろはコメント
#
# 邪魔された時（2Pが のけぞり・ガード硬直・ダウン・寝ている の間）
#   台本は止まり、その間はその行の G だけ押し続ける（ガードし続けの台本が途切れないように）
#   「続きから」: 動けるようになったら止まった行から再開 / 「最初から」: 台本の1行目からやり直す
#   「復帰後の待ちF」: 動けるようになってから何F待って再開するか（0=すぐ。起き上がりの瞬間の入力で起き上がり攻撃などが出るのを避けたい時に増やす）

GP = 0x800F7ED4
CAM_ADDR = GP + 0x1018

PATCH_ADDR = 0x80038A7C
ORIG_CODE = bytes.fromhex("1380023c34834294")  # lui v0,0x8013 / lhu v0,-0x7ccc(v0)
RETURN_ADDR = 0x80038A88  # sh v0,0x1be4(s0)

HOOK_ADDR = 0x8010C000
CTRL = 0x8010C100          # 台本の状態（下の CT_* の位置）
CT_N, CT_POS, CT_LOOP, CT_FRAMES = 0x00, 0x04, 0x08, 0x0C   # 台本の長さN（0=止める）/ 今の位置 / ループ先 / 経過F
CT_MAP = 0x10              # 変換表 u16×16（前後↑↓ → 実際のキー）
CT_MODE, CT_WAITF, CT_WAITC = 0x30, 0x34, 0x38              # 邪魔された時 0=続きから 1=最初から / 復帰後の待ちF / 待ちの残り
MAP_ADDR = CTRL + CT_MAP
TABLE_ADDR = CTRL + 0x40
TABLE_MAX = 8000           # 0x8011A1C0 まで（空き領域 0x80111A60 の手前）

# 「邪魔された」とみなす状態（構造体 +0xC17。状態表 0x800105C0）
#   07 寝ている / 08 空中のやられ（ダウン版） / 09 のけぞり / 0C ガード硬直
STUN_STATES = (0x07, 0x08, 0x09, 0x0C)
STUN_MASK = sum(1 << x for x in STUN_STATES)

BTN = {"G": 0x08, "Ｇ": 0x08, "上": 0x10, "下": 0x40, "中": 0x80}
# 方向は表の上4ビットに「前1 後2 ↑4 ↓8」で入れ、フックが変換表で実際のキーに直す
D_F, D_B, D_U, D_D = 1, 2, 4, 8
NUMPAD = {"5": 0, "6": D_F, "4": D_B, "8": D_U, "2": D_D,
          "9": D_F | D_U, "7": D_B | D_U, "3": D_F | D_D, "1": D_B | D_D}
ARROW = {"→": D_F, "←": D_B, "↑": D_U, "↓": D_D, "前": D_F, "後": D_B}
RAW_R, RAW_L, RAW_U, RAW_D = 0x2000, 0x8000, 0x1000, 0x4000

SCRIPT_DIR = Path(__file__).with_name("logs") / "マクロ"
LAST_SCRIPT = SCRIPT_DIR / "前回.txt"

PRESETS = [   # ボタンは3列で並ぶ（上中下 / 前 / 後 がそろう）
    ("上 連打", "上 1\n- 1"),
    ("中 連打", "中 1\n- 1"),
    ("下 連打", "下 1\n- 1"),
    # 前・後は間を20F空ける（1Fだけ離すと 66/44 と読まれてダッシュ技・後後中が出る）
    ("前上 連打", "6+上 1\n待機 20"),
    ("前中 連打", "6+中 1\n待機 20"),
    ("前下 連打", "6+下 1\n待機 20"),
    ("後上 連打", "4+上 1\n待機 20"),
    ("後中 連打", "4+中 1\n待機 20"),
    ("後下 連打", "4+下 1\n待機 20"),
    ("掴み 連打", "G+中 1\n- 1"),   # 掴み＝Ｇ中（技表の内部データ）
]


# ---- MIPS 組み立て ----
R = {"zero": 0, "v0": 2, "t0": 8, "t1": 9, "t2": 10, "t3": 11, "t4": 12, "t5": 13,
     "t6": 14, "t7": 15, "s0": 16}


def lo(addr):
    v = addr & 0xFFFF
    return v - 0x10000 if v & 0x8000 else v


def hi(addr):
    return ((addr - lo(addr)) >> 16) & 0xFFFF


def assemble(prog, base):
    """[(命令, 引数...)] とラベル（文字列）を機械語にする。分岐先はラベル名で書く"""
    labels, pc = {}, base
    for x in prog:
        if isinstance(x, str):
            labels[x] = pc
        else:
            pc += 4
    out, pc = [], base

    def I(op, rs, rt, imm):
        return (op << 26) | (R[rs] << 21) | (R[rt] << 16) | (imm & 0xFFFF)

    def Rr(rs, rt, rd, sa, funct):
        return (R[rs] << 21) | (R[rt] << 16) | (R[rd] << 11) | (sa << 6) | funct

    def br(label):
        return (labels[label] - (pc + 4)) >> 2

    for x in prog:
        if isinstance(x, str):
            continue
        op, *a = x
        w = {
            "nop": lambda: 0,
            "lui": lambda: I(0x0F, "zero", a[0], a[1]),
            "lw": lambda: I(0x23, a[2], a[0], a[1]),
            "sw": lambda: I(0x2B, a[2], a[0], a[1]),
            "lhu": lambda: I(0x25, a[2], a[0], a[1]),
            "lbu": lambda: I(0x24, a[2], a[0], a[1]),
            "addiu": lambda: I(0x09, a[1], a[0], a[2]),
            "andi": lambda: I(0x0C, a[1], a[0], a[2]),
            "ori": lambda: I(0x0D, a[1], a[0], a[2]),
            "beq": lambda: I(0x04, a[0], a[1], br(a[2])),
            "bne": lambda: I(0x05, a[0], a[1], br(a[2])),
            "sll": lambda: Rr("zero", a[1], a[0], a[2], 0x00),
            "srl": lambda: Rr("zero", a[1], a[0], a[2], 0x02),
            "srlv": lambda: Rr(a[2], a[1], a[0], 0, 0x06),
            "addu": lambda: Rr(a[1], a[2], a[0], 0, 0x21),
            "or": lambda: Rr(a[1], a[2], a[0], 0, 0x25),
            "sltu": lambda: Rr(a[1], a[2], a[0], 0, 0x2B),
            "j": lambda: (0x02 << 26) | ((a[0] >> 2) & 0x3FFFFFF),
        }[op]()
        out.append(struct.pack("<I", w))
        pc += 4
    return b"".join(out)


def build_hook():
    c = lambda off: lo(CTRL + off)  # noqa: E731
    prog = [
        ("lui", "t0", hi(CTRL)),
        ("lw", "t1", c(CT_N), "t0"),
        ("lui", "v0", 0x8013),
        ("beq", "t1", "zero", "out_pad"),       # 台本なし → 本物のパッド
        ("lhu", "v0", -0x7CCC, "v0"),           # （遅延スロット）2Pのパッド 0x80128334
        ("lw", "t2", c(CT_POS), "t0"),
        # 邪魔されているか: +0xC17 の状態が STUN_STATES のどれか
        ("lbu", "t6", 0xC17, "s0"),
        ("ori", "t7", "zero", STUN_MASK),
        ("srlv", "t7", "t7", "t6"),
        ("andi", "t7", "t7", 1),
        ("beq", "t7", "zero", "free"),
        ("nop",),
        # 邪魔されている: 待ちFをセットし、「最初から」なら位置を0に戻す
        ("lw", "t3", c(CT_WAITF), "t0"),
        ("lw", "t5", c(CT_MODE), "t0"),
        ("sw", "t3", c(CT_WAITC), "t0"),
        ("beq", "t5", "zero", "hold"),
        ("nop",),
        ("ori", "t2", "zero", 0),
        ("sw", "zero", c(CT_POS), "t0"),
        "hold",
        # 止まっている間は、今の位置の行の G だけ押し続ける（ガード硬直→ガードにすき間なく戻るため）
        ("sll", "t3", "t2", 1),
        ("addu", "t3", "t3", "t0"),
        ("lhu", "v0", lo(TABLE_ADDR), "t3"),
        ("nop",),
        ("beq", "zero", "zero", "out"),
        ("andi", "v0", "v0", 0x08),
        "free",
        # 復帰後の待ちFが残っていれば、1減らして止まったまま
        ("lw", "t3", c(CT_WAITC), "t0"),
        ("nop",),
        ("beq", "t3", "zero", "step"),
        ("nop",),
        ("addiu", "t3", "t3", -1),
        ("beq", "zero", "zero", "hold"),
        ("sw", "t3", c(CT_WAITC), "t0"),
        "step",
        # 1F進める
        ("sll", "t3", "t2", 1),
        ("addu", "t3", "t3", "t0"),
        ("lhu", "v0", lo(TABLE_ADDR), "t3"),
        ("addiu", "t2", "t2", 1),
        ("sltu", "t3", "t2", "t1"),
        ("bne", "t3", "zero", "store"),
        ("nop",),
        ("lw", "t2", c(CT_LOOP), "t0"),
        ("nop",),
        "store",
        ("sw", "t2", c(CT_POS), "t0"),
        # 方向（上4ビット＝前後↑↓）を変換表で実際のキーに直す
        ("srl", "t4", "v0", 12),
        ("sll", "t4", "t4", 1),
        ("addu", "t4", "t4", "t0"),
        ("lhu", "t5", c(CT_MAP), "t4"),
        ("andi", "v0", "v0", 0x0FFF),
        ("or", "v0", "v0", "t5"),
        "out",
        ("lw", "t3", c(CT_FRAMES), "t0"),
        ("nop",),
        ("addiu", "t3", "t3", 1),
        ("sw", "t3", c(CT_FRAMES), "t0"),
        "out_pad",
        ("j", RETURN_ADDR),                     # 元の sh v0,0x1be4(s0) へ
        ("nop",),
    ]
    code = assemble(prog, HOOK_ADDR)
    assert len(code) <= CTRL - HOOK_ADDR
    return code


HOOK_CODE = build_hook()
PATCH_CODE = struct.pack("<II", (0x02 << 26) | ((HOOK_ADDR >> 2) & 0x3FFFFFF), 0)  # j HOOK / nop


# ---- 台本 ----
MACRO_HELP = """\
【台本の書き方】1行 ＝ 入力 F数
 中 1      中を1F押す
 6+中 1    前＋中（+ は省略可: 6中 1）
 4+中 1    後＋中
 2 5       しゃがみ5F
 G+中 1    掴み（G と中を同時）
 待機 20   何も押さずに20F
           （20 だけ / - 20 も同じ）

方向  6=前 4=後 8=↑ 2=↓
      9 7 3 1=斜め（→←↑↓ も可）
      前後は2Pの向きに合わせて自動
ボタン 上 中 下 G
F数を省くと1F。# から後ろはメモ

【動き】上の行から順に押す
「繰り返す」→ 最後の行の次は1行目へ
邪魔されたら（のけぞり・ガード等）
  台本は止まる（行に G があれば G だけ押す）
  動けたら下の「続きから/最初から」で再開

【注意】
同じ方向を 1Fだけ離して押し直すと
44/66（ダッシュ）と読まれて別の技に
→ 間に「待機 20」などを挟む"""


WAIT_WORDS = ("待機", "待ち", "待", "wait", "w")


def parse_script(text):
    """台本 → [(表の値, F数)]。書き方がおかしい行は ValueError"""
    steps = []
    for no, line in enumerate(text.splitlines(), 1):
        line = line.split("#")[0].strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) == 1 and parts[0].isdigit() and len(parts[0]) >= 2:
            parts = ["-", parts[0]]          # 「20」だけ → 20F待つ（方向 2+0 とは読まない）
        if parts[0] in WAIT_WORDS:
            parts[0] = "-"
        inp = parts[0]
        frames = 1
        if len(parts) >= 2:
            try:
                frames = int(parts[1])
            except ValueError:
                raise ValueError(f"{no}行目: F数が数字ではありません: {parts[1]}")
            if frames < 1:
                raise ValueError(f"{no}行目: F数は1以上にしてください")
        val = 0
        d = 0
        for ch in inp:
            if ch in "+＋-ー・":
                continue
            if ch in BTN:
                val |= BTN[ch]
            elif ch in NUMPAD:
                d |= NUMPAD[ch]
            elif ch in ARROW:
                d |= ARROW[ch]
            else:
                raise ValueError(f"{no}行目: 読めない文字「{ch}」")
        if d & D_F and d & D_B or d & D_U and d & D_D:
            raise ValueError(f"{no}行目: 反対の方向を同時に押しています")
        steps.append((val | (d << 12), frames))
    if not steps:
        raise ValueError("台本が空です")
    return steps


def expand(steps, loop):
    table = []
    for val, frames in steps:
        table += [val] * frames
    if not loop:
        table.append(0)  # 1回だけの時は最後に「何も押さない」を足して、そこで止まる
    if len(table) > TABLE_MAX:
        raise ValueError(f"長すぎます（{len(table)}F、上限 {TABLE_MAX}F）")
    return table


# ---- 向き ----
T5154 = [0, 0, 0xC00, 0xE00, 0x800, 0, 0xA00, 0, 0x400, 0x200, 0, 0, 0x600, 0, 0, 0]
T51C4 = [1, 5, 4, 6, 2, 0xA, 8, 9]


def rel_code(raw, cam, ch):
    """キー raw を押した時のキャラから見た方向（1=前 2=後 4,8=横）。0x80039614〜 と同じ計算"""
    d = (cam - ch) & 0xFFF
    c = 0
    if 0x4FB <= d < 0x5F4 or 0xCFB <= d < 0xDF4:
        c = 0xFA
    if 0x20C <= d < 0x305 or 0xA0C <= d < 0xB05:
        c = -0xFA
    a = s16(T5154[raw >> 12] + cam)
    return T51C4[(((a - c - ch + 0x100) >> 8) & 0xE) >> 1]


def forward_key(cam, ch):
    """前に当たる横キー（右 or 左）"""
    if rel_code(RAW_R, cam, ch) & 1:
        return RAW_R
    if rel_code(RAW_L, cam, ch) & 1:
        return RAW_L
    # 横キーがどちらも前にならない（カメラが斜め）時は、後ろに近くない方
    return RAW_L if rel_code(RAW_R, cam, ch) & 2 else RAW_R


def build_map(fwd):
    back = RAW_L if fwd == RAW_R else RAW_R
    m = []
    for n in range(16):
        v = 0
        if n & D_F:
            v |= fwd
        if n & D_B:
            v |= back
        if n & D_U:
            v |= RAW_U
        if n & D_D:
            v |= RAW_D
        m.append(v)
    return struct.pack("<16H", *m)


# ---- 小窓 ----
class Macro:
    def __init__(self, root, parent):
        self.root = root
        self.parent = parent
        self.closed = False
        self.gdb = GdbClient()
        self.connected = False
        self.playing = False
        self.table = []
        self.loop_start = 0
        self.fwd = None
        self.last_check = 0.0
        self.p2 = None
        self.armed = False       # 「再生」でフックを入れた後か（入れるまではゲームのコードに触らない）
        self.last_try = 0.0      # 最後に接続を試した時刻

        self.status = tk.Label(self.parent, text="未接続", font=("Menlo", 13), fg="white", bg="black",
                               justify="left", anchor="w")
        self.status.pack(fill="x", padx=6, pady=(6, 2))

        pf = tk.Frame(self.parent, bg="black")
        pf.pack(fill="x", padx=6)
        for i, (name, text) in enumerate(PRESETS):
            tk.Button(pf, text=name, command=lambda t=text: self.set_text(t)).grid(
                row=i // 3, column=i % 3, sticky="ew", padx=1, pady=1)

        af = tk.Frame(self.parent, bg="black")
        af.pack(fill="x", padx=6, pady=(4, 0))
        tk.Label(af, text="待機", fg="white", bg="black").pack(side="left")
        self.add_wait_var = tk.StringVar(value="20")
        sb = tk.Spinbox(af, from_=1, to=600, width=4, textvariable=self.add_wait_var)
        sb.pack(side="left", padx=2)
        sb.bind("<Return>", lambda e: self.add_wait())
        tk.Label(af, text="F", fg="white", bg="black").pack(side="left")
        tk.Button(af, text="台本の最後に足す", command=self.add_wait).pack(side="left", padx=4)

        tf = tk.Frame(self.parent, bg="black")
        tf.pack(fill="both", expand=True, padx=6, pady=4)
        tk.Label(tf, text=MACRO_HELP, font=("Menlo", 11), fg="#bbb", bg="black", justify="left",
                 anchor="nw").pack(side="right", fill="y", padx=(6, 0))
        self.text = tk.Text(tf, width=24, height=12, font=("Menlo", 14), bg="#111", fg="white",
                            insertbackground="white")
        self.text.pack(side="left", fill="both", expand=True)
        try:
            self.set_text(LAST_SCRIPT.read_text(encoding="utf-8"))
        except OSError:
            self.set_text(PRESETS[1][1])

        mf = tk.Frame(self.parent, bg="black")
        mf.pack(fill="x", padx=6)
        tk.Label(mf, text="邪魔されたら:", fg="white", bg="black").pack(side="left")
        self.mode_var = tk.IntVar(value=1)
        for val, label in ((0, "続きから"), (1, "最初から")):
            tk.Radiobutton(mf, text=label, value=val, variable=self.mode_var, command=self.on_mode_change,
                           fg="white", bg="black", selectcolor="black").pack(side="left")
        self.wait_var = tk.StringVar(value="0")
        tk.Spinbox(mf, from_=0, to=600, width=4, textvariable=self.wait_var,
                   command=self.on_mode_change).pack(side="right")
        tk.Label(mf, text="復帰後の待ちF", fg="white", bg="black").pack(side="right")
        self.wait_var.trace_add("write", self.on_mode_change)

        bf = tk.Frame(self.parent, bg="black")
        bf.pack(fill="x", padx=6, pady=(0, 6))
        self.loop_var = tk.BooleanVar(value=True)
        tk.Checkbutton(bf, text="繰り返す", variable=self.loop_var, fg="white", bg="black",
                       selectcolor="black").pack(side="left")
        tk.Button(bf, text="停止", command=self.stop).pack(side="right")
        tk.Button(bf, text="再生", command=self.play).pack(side="right", padx=4)
        self.tick()

    def set_text(self, t):
        self.text.delete("1.0", "end")
        self.text.insert("1.0", t.strip() + "\n")

    def add_wait(self):
        """入力欄のF数で「待機 N」の行を台本の最後に足す"""
        try:
            frames = int(self.add_wait_var.get())
        except ValueError:
            frames = 0
        if frames < 1:
            self.status.config(text="待機のF数は1以上の数字にしてください")
            return
        body = self.text.get("1.0", "end").rstrip("\n")
        self.text.delete("1.0", "end")
        self.text.insert("1.0", (body + "\n" if body else "") + f"待機 {frames}\n")
        self.text.see("end")

    # -- GDB --
    def ensure_connected(self):
        if not self.connected:
            self.gdb.connect()
            self.connected = True

    def write(self, addr, data):
        self.gdb.write(addr, data)

    def install(self):
        """フックとパッチを入れる。入れられない時は理由の文字列を返す"""
        site = self.gdb.read(PATCH_ADDR, 8)
        if site == PATCH_CODE and self.gdb.read(HOOK_ADDR, len(HOOK_CODE)) == HOOK_CODE:
            return None
        if site not in (ORIG_CODE, PATCH_CODE):
            return f"パッチ先の命令が想定と違います（{site.hex()}）。ゲームの版が違う可能性"
        # 空き領域は「0のまま」か「前に入れたフック」のはず。どちらでもなければゲームが使っている
        hook_area = self.gdb.read(HOOK_ADDR, 0x100)
        if hook_area[:len(HOOK_CODE)] != HOOK_CODE and any(hook_area):
            return "空き領域 0x8010C000 にゲームのデータが入っています。書き込みを中止しました"
        self.write(CTRL, bytes(0x40))                 # 台本なし（本物のパッド）から始める
        self.write(HOOK_ADDR, HOOK_CODE)
        self.write(PATCH_ADDR, PATCH_CODE)
        self.fwd = None
        return None

    def uninstall(self):
        if self.gdb.read(HOOK_ADDR, len(HOOK_CODE)) == HOOK_CODE:   # フックを入れていない時は空き領域に触らない
            self.write(CTRL, bytes(4))
        if self.gdb.read(PATCH_ADDR, 8) == PATCH_CODE:
            self.write(PATCH_ADDR, ORIG_CODE)

    def find_p2(self):
        for i in range(2):
            base = CHAR_BASE + CHAR_SIZE * i
            if self.gdb.read(base + 6, 1)[0] == 1:
                return base
        return None

    def update_dir(self):
        if self.p2 is None:
            return
        cam = struct.unpack("<H", self.gdb.read(CAM_ADDR, 2))[0]
        ch = struct.unpack("<h", self.gdb.read(self.p2 + 0xC60, 2))[0]
        fwd = forward_key(cam, ch)
        if fwd != self.fwd:
            self.write(MAP_ADDR, build_map(fwd))
            self.fwd = fwd

    def load_table(self):
        self.write(CTRL, bytes(4))  # いったん止める
        self.write(TABLE_ADDR, struct.pack(f"<{len(self.table)}H", *self.table))
        self.update_dir()
        self.write(CTRL + CT_POS, struct.pack("<III", 0, self.loop_start, 0))
        self.write_mode()
        self.write(CTRL, struct.pack("<I", len(self.table)))

    def wait_frames(self):
        try:
            return max(0, min(600, int(self.wait_var.get())))
        except (ValueError, tk.TclError):
            return 0

    def write_mode(self):
        self.write(CTRL + CT_MODE, struct.pack("<III", self.mode_var.get(), self.wait_frames(), 0))

    def on_mode_change(self, *_):
        if self.connected and self.playing:
            try:
                self.write_mode()
            except Exception as e:
                self.drop(e)

    # -- ボタン --
    def play(self):
        src = self.text.get("1.0", "end")
        try:
            steps = parse_script(src)
            loop = self.loop_var.get()
            self.table = expand(steps, loop)
            self.loop_start = 0 if loop else len(self.table) - 1
        except ValueError as e:
            messagebox.showerror("台本エラー", str(e))
            return
        try:
            SCRIPT_DIR.mkdir(parents=True, exist_ok=True)
            LAST_SCRIPT.write_text(src, encoding="utf-8")
        except OSError:
            pass
        try:
            self.ensure_connected()
            reason = self.install()
            if reason:
                messagebox.showerror("書き込めません", reason)
                return
            self.p2 = self.find_p2()
            self.load_table()
            self.playing = True
            self.armed = True
        except Exception as e:
            self.drop(e)

    def stop(self):
        self.playing = False
        try:
            if self.connected and self.armed:
                self.write(CTRL, bytes(4))
        except Exception as e:
            self.drop(e)

    def close(self):
        self.closed = True
        try:
            if self.connected:
                self.uninstall()
        except Exception:
            pass
        self.gdb.close()

    def drop(self, e):
        traceback.print_exc()
        self.gdb.close()
        self.connected = False
        self.playing = False
        self.armed = False
        self.status.config(text=f"接続エラー: {e}\nDuckStationのGDBサーバー（ポート2345）を確認", fg="orange")

    # -- 毎回 --
    def tick(self):
        if self.closed:
            return
        try:
            if self.connected and self.armed:
                now = time.time()
                if now - self.last_check > 0.5:
                    self.last_check = now
                    self.p2 = self.find_p2()
                    # ステートを読み込むとパッチが消えるので入れ直す
                    if self.gdb.read(PATCH_ADDR, 8) != PATCH_CODE or \
                            self.gdb.read(HOOK_ADDR, len(HOOK_CODE)) != HOOK_CODE:
                        reason = self.install()
                        if reason:
                            self.playing = False
                            self.status.config(text=reason, fg="orange")
                        elif self.playing:
                            self.load_table()
                    elif self.playing and struct.unpack("<I", self.gdb.read(CTRL, 4))[0] != len(self.table):
                        self.load_table()
                self.update_dir()
                n, pos, _, frames = struct.unpack("<4I", self.gdb.read(CTRL, 16))
                stunned = self.p2 is not None and self.gdb.read(self.p2 + 0xC17, 1)[0] in STUN_STATES
                waiting = struct.unpack("<I", self.gdb.read(CTRL + CT_WAITC, 4))[0]
                who = "2P操作のキャラ: いない（2Pをパッド操作にする）" if self.p2 is None else \
                    f"2P操作のキャラ: {'1' if self.p2 == CHAR_BASE else '2'}体目"
                side = {RAW_R: "→キー", RAW_L: "←キー"}.get(self.fwd, "?")
                if self.playing and n:
                    state = f"再生中 {pos + 1}/{n}F（経過 {frames}F）"
                    if stunned:
                        state += " 邪魔されて停止中"
                    elif waiting:
                        state += f" 復帰待ち {waiting}F"
                else:
                    state = "停止中（2Pは本物のパッド）"
                self.status.config(text=f"{state}\n{who}\n前 = {side}", fg="white")
            elif self.connected:
                self.status.config(text="接続中　停止中（2Pは本物のパッド。「再生」で台本を入れる）", fg="white")
            elif time.time() - self.last_try >= 1.0:
                self.last_try = time.time()
                self.ensure_connected()
        except Exception as e:
            self.drop(e)
        self.root.after(50, self.tick)


# ==============================================================================
# 3. AIをクエストにする（旧 TOBAL2_duck_Training.py）
# ==============================================================================
# CPUのAIをクエストと同じにする（敵ごとのAIパラメータ＋クエスト用の判断の道）。
# （元は「B. バックステップ連打で転ばない」もここにあった → 12/22 メニューのチェックに移した。仕組みの説明は下に残す）
# OFFにした時・小窓を閉じた時は、書き換えたコードと値を元に戻す。
#
# 仕組み（2026-12-21 コードで確認、実機未確認）
#   モード値 0x800F9068（4=クエスト、トレーニングは1と見られる）。
#   ゲームのあちこちに「モード値が4（クエスト）かどうか」の分岐がある。分岐の直前の命令は全部同じ
#     lbu v1,-0x6f98(v1)   （モード値を読む）
#   なので、これを ori v1,zero,4（「モード値は4」とする）に差し替えると、その分岐だけクエストと同じ道を通る。
#
#   A. AI（キャラ構造体 0x80123DCC + 0x2244×i）
#     ・基本値 +0x2086 から6バイト間隔で11個（投げ抜け ガード つかみ 投げ かわし 攻撃性 隠1 隠2 かしこさ おいうち 反応）
#       トレーニングでは読み込み 0x8003ED5C が表の外（0x800C7C99）を読み、全敵が 48 62 78 142 158 1 4 30 14 17 0 になる。
#       → クエストの敵データ（0x800D9588〜のタグ形式、vault「敵AIデータ一覧」）の値を、名前番号（+0x05）で引いて書く
#     ・攻めフラグ +0x200C のビット0x20 も敵データどおりにする（トレーニングは全員なし）
#     ・つかみ間隔 +0x202A: クエストは NORMAL固定（0x800C7EC8）。トレーニングは難易度の表 → クエストの値を書く
#     ・コードの差し替え（AI判断の中のモード分岐4か所）
#         0x8003F594 補正（HP差51以上・直近にくらったダメージで攻撃性などが変わる）→ クエストは補正なし
#         0x8003F6B8 クエストだけの判断（遠い時にアイテム関係の行動へ。トレーニングでは乱数を引く回数が揃う）
#         0x8003F95C / 0x8003F9B8 難易度の表で一部の行動を止める判断 → クエストは止めない
#   B. バックステップ
#     ・+0x2000 後ろへ動いたFの累計。クエスト以外で100以上になると転ぶ（0x8003B38C〜、動作0x2F0を入れて累計を0に戻す）
#     ・+0xC76 連続で後ろへ動いたF（最大40、動いていない間は1ずつ減る）。クエスト以外で11以上だと状態ビット 0x10000
#       （+0x1544）が立ち、その間に殴られると強制ダウン（0x8004FF68）・のけぞり関係の値が半分（0x8004E0FC）
#     ・差し替え: 0x8003B38C（転ぶ）と 0x80036898（ビット0x10000）。クエストではどちらも起きない
#     ・念のため、ONの間は +0x2000 が溜まってきたら0に戻す（コードの差し替えが効かなかった時の保険）

OFF_NAME = 0x05          # 名前番号（u8）
OFF_BASE = 0x2086        # 基本値（u16、6バイト間隔で11個）
OFF_EFF = 0x2084         # 実効値（s16）。毎F 基本値＋補正 で作り直される
OFF_FLAGS = 0x200C       # ビット0x20 = 攻めフラグ（下位バイトだけ読み書きする）
ATTACK_FLAG = 0x20
OFF_GRAB = 0x202A        # つかみ間隔（u16）

QUEST_GRAB_ADDR = 0x800C7EC8  # クエストのつかみ間隔（NORMALの値）

AI_PATCHES = (0x8003F594, 0x8003F6B8, 0x8003F95C, 0x8003F9B8)

PARAM_NAMES = ("投抜", "ガード", "つかみ", "投げ", "かわし", "攻撃性", "隠1", "隠2", "かしこさ", "おいうち", "反応")

# クエストの敵のAIの値（vault 07.調査/03.敵/AI/261031_敵AIデータ一覧.md から作成）
# 名前番号: (名前, 攻めフラグ, (投抜 ガード つかみ 投げ かわし 攻撃性 隠1 隠2 かしこさ おいうち 反応))
QUEST_AI = {
    12: ("MARK", 0, (142, 48, 62, 78, 142, 158, 128, 128, 30, 14, 17)),
    14: ("MARK2", 0, (1, 128, 1, 1, 46, 238, 128, 128, 224, 12, 1)),
    17: ("BROWN LIZARD", 0, (49, 1, 10, 33, 37, 19, 128, 128, 5, 1, 15)),
    18: ("WYVERN", 0, (142, 48, 62, 78, 142, 158, 128, 128, 30, 14, 17)),
    19: ("DEINO", 0, (1, 2, 32, 17, 10, 14, 128, 128, 4, 1, 31)),
    22: ("BROWN APE", 1, (1, 2, 32, 17, 10, 14, 128, 128, 4, 1, 31)),
    23: ("SKELETON", 1, (46, 49, 48, 78, 14, 112, 128, 128, 16, 6, 40)),
    24: ("SILVER WIZARD", 0, (46, 49, 48, 78, 14, 112, 128, 128, 254, 6, 40)),
    25: ("CHOCOBO", 0, (128, 30, 128, 128, 128, 225, 128, 128, 15, 128, 28)),
    26: ("SILVER GOREM", 1, (1, 49, 48, 78, 14, 112, 128, 128, 16, 6, 40)),
    27: ("AZURITE GOREM", 1, (49, 68, 32, 35, 56, 51, 128, 128, 55, 1, 16)),
    28: ("BRONZE GOREM", 1, (16, 17, 129, 64, 16, 16, 128, 128, 5, 3, 42)),
    30: ("WRAITH", 1, (1, 97, 48, 254, 62, 112, 128, 128, 160, 6, 8)),
    31: ("WHITE FERRET", 0, (16, 17, 129, 128, 64, 17, 128, 128, 5, 3, 26)),
    32: ("THIN MAN", 0, (16, 17, 129, 128, 64, 17, 128, 128, 5, 3, 26)),
    33: ("ZIRCON GOREM", 0, (16, 17, 129, 128, 64, 17, 128, 128, 5, 3, 26)),
    37: ("ZOMBIE", 0, (1, 8, 32, 17, 10, 10, 128, 128, 3, 1, 47)),
    39: ("TATEGAMI", 0, (49, 16, 32, 49, 42, 35, 128, 128, 18, 1, 15)),
    41: ("LICH", 1, (49, 68, 32, 35, 56, 51, 128, 128, 55, 1, 16)),
    42: ("RIPPER", 1, (254, 33, 16, 33, 78, 224, 128, 128, 140, 4, 50)),
    46: ("MUJAKI", 0, (142, 33, 16, 33, 30, 112, 128, 128, 16, 4, 40)),
    47: ("PHANTOM", 1, (46, 49, 48, 78, 14, 112, 128, 128, 16, 6, 40)),
    48: ("AXE BEAK", 0, (1, 1, 32, 17, 10, 254, 128, 128, 3, 1, 47)),
    49: ("BLUE EMU", 0, (1, 1, 32, 17, 10, 254, 128, 128, 4, 1, 31)),
    51: ("BLUE JELLY", 1, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    52: ("TIE TAMPER LD", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    53: ("BEAR", 0, (1, 8, 32, 17, 10, 10, 128, 128, 3, 1, 47)),
    54: ("OWL BEAR", 0, (1, 16, 32, 49, 42, 35, 128, 128, 18, 1, 15)),
    55: ("RED JELLY", 0, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    57: ("YELLOW JELLY", 1, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    58: ("EXECUTER", 1, (49, 68, 32, 35, 56, 51, 128, 128, 140, 1, 50)),
    59: ("PUNK HEAD", 1, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    60: ("BLIND BEAST", 1, (49, 68, 32, 35, 56, 51, 128, 128, 55, 1, 16)),
    61: ("DEEP BLUE", 0, (1, 1, 1, 64, 16, 16, 128, 128, 4, 2, 41)),
    62: ("STAR", 1, (142, 33, 16, 33, 30, 112, 128, 128, 16, 4, 120)),
    63: ("BLUE STAR", 1, (46, 49, 48, 78, 14, 112, 128, 128, 16, 6, 100)),
    64: ("RED STAR", 1, (254, 33, 16, 33, 78, 224, 128, 128, 48, 4, 100)),
    65: ("GREEN STAR", 1, (49, 68, 32, 35, 56, 51, 128, 128, 55, 1, 100)),
    66: ("BLACK STAR", 1, (49, 68, 32, 35, 56, 51, 128, 128, 55, 1, 100)),
    67: ("GRAY GHOUL", 1, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    68: ("GREEN GHOUL", 1, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    69: ("BLUE SKELETON", 1, (254, 33, 16, 33, 78, 224, 128, 128, 48, 4, 24)),
    70: ("WIGHT", 1, (16, 17, 129, 64, 16, 16, 128, 128, 5, 3, 42)),
    71: ("IKKAKU", 0, (49, 16, 32, 49, 42, 35, 128, 128, 18, 1, 15)),
    73: ("GRELL", 1, (1, 16, 32, 2, 8, 3, 128, 128, 3, 1, 47)),
    74: ("PENGUIN", 1, (1, 1, 10, 1, 5, 64, 128, 128, 1, 1, 64)),
    75: ("GRIMLOCK", 0, (1, 2, 32, 17, 10, 14, 128, 128, 4, 1, 31)),
    76: ("KNOCKER", 0, (1, 2, 32, 17, 10, 14, 128, 128, 4, 1, 31)),
    77: ("RED CAP", 1, (49, 1, 10, 33, 37, 19, 128, 128, 5, 1, 15)),
    78: ("JAKI", 0, (49, 1, 10, 33, 37, 19, 128, 128, 5, 1, 15)),
    80: ("RED CREST", 0, (1, 2, 32, 17, 10, 14, 128, 128, 4, 1, 31)),
    81: ("GRAY MOUSE", 1, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    82: ("WHITE MOUSE", 1, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    83: ("BROWN MOUSE", 1, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    84: ("BLACK MOUSE", 1, (142, 33, 16, 33, 30, 112, 128, 128, 16, 4, 40)),
    86: ("GREEN LIZARD", 0, (49, 1, 10, 33, 37, 19, 128, 128, 5, 1, 15)),
    87: ("GRAY LIZARD", 1, (49, 1, 10, 33, 37, 19, 128, 128, 5, 1, 15)),
    88: ("BATTLE EMU", 0, (1, 1, 32, 17, 10, 254, 128, 128, 3, 1, 47)),
    89: ("GAZE EYE", 0, (49, 1, 10, 33, 37, 19, 128, 128, 5, 1, 15)),
    90: ("SMALL HELM", 0, (49, 1, 10, 33, 37, 19, 128, 128, 5, 1, 15)),
    91: ("VIOLET WORM", 0, (1, 1, 1, 64, 16, 16, 128, 128, 4, 2, 41)),
    92: ("REPAIR DROID", 0, (1, 16, 32, 2, 8, 3, 128, 128, 3, 1, 47)),
    93: ("PATROL DRONE", 0, (1, 16, 32, 2, 8, 3, 128, 128, 3, 1, 47)),
    94: ("ALIEN'S COCOON", 0, (1, 3, 32, 2, 8, 16, 128, 128, 3, 1, 31)),
    95: ("ATTACKER", 0, (1, 16, 32, 2, 8, 3, 128, 128, 3, 1, 47)),
    96: ("HAMMER HEAD", 0, (1, 16, 32, 2, 8, 3, 128, 128, 3, 1, 47)),
    97: ("DUAL HAMMER", 0, (1, 16, 32, 2, 8, 3, 128, 128, 3, 1, 47)),
    98: ("GREAT HAMMER", 0, (1, 1, 32, 2, 8, 254, 128, 128, 3, 1, 31)),
    99: ("CARRIER", 0, (1, 16, 32, 2, 8, 3, 128, 128, 3, 1, 47)),
    100: ("EMPTY CARRIER", 1, (1, 16, 32, 2, 8, 3, 128, 128, 3, 1, 47)),
    101: ("HEAVY ATTACKER", 0, (1, 3, 32, 2, 8, 16, 128, 128, 3, 1, 31)),
    102: ("M1 DROID", 0, (1, 16, 32, 2, 8, 3, 128, 128, 3, 1, 47)),
    103: ("POWER CARRIER", 0, (1, 3, 32, 2, 8, 16, 128, 128, 3, 1, 31)),
    104: ("RED ATTACKER", 0, (49, 16, 32, 49, 42, 35, 128, 128, 18, 1, 15)),
    105: ("THOR'S HAMMER", 0, (16, 17, 129, 128, 64, 17, 128, 128, 5, 3, 26)),
    106: ("GAE BOLG", 0, (49, 16, 32, 49, 42, 35, 128, 128, 18, 1, 15)),
    107: ("GIGA PILE", 0, (49, 16, 32, 49, 42, 35, 128, 128, 18, 1, 15)),
    108: ("PILE DRIVER", 0, (1, 1, 1, 112, 32, 254, 128, 128, 4, 2, 25)),
    109: ("BROWN MOLE", 0, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    110: ("GRAY MOLE", 0, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    111: ("RED FROG", 1, (49, 1, 10, 33, 37, 19, 128, 128, 5, 1, 15)),
    112: ("GREEN FROG", 1, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    113: ("YELLOW FROG", 1, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    114: ("GRAY FROG", 0, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    115: ("GREEN MAN", 0, (49, 16, 32, 49, 42, 35, 128, 128, 18, 1, 15)),
    116: ("LASER DRONE", 0, (1, 3, 32, 2, 8, 16, 128, 128, 3, 1, 31)),
    117: ("VORTEX SHELL", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    118: ("GHARBI", 1, (254, 33, 16, 33, 78, 224, 128, 128, 48, 4, 24)),
    119: ("FROST BEAR", 0, (1, 16, 32, 49, 42, 35, 128, 128, 18, 1, 15)),
    120: ("PURPLE BEAR", 0, (1, 8, 32, 17, 10, 10, 128, 128, 3, 1, 47)),
    121: ("DARK THING", 0, (1, 1, 1, 64, 16, 16, 128, 128, 4, 2, 41)),
    122: ("SILVER APE", 0, (1, 8, 32, 17, 10, 10, 128, 128, 3, 1, 47)),
    123: ("GOLD APE", 0, (1, 8, 32, 17, 10, 10, 128, 128, 3, 1, 47)),
    124: ("COELOPHYSIS", 0, (49, 1, 10, 33, 37, 19, 128, 128, 5, 1, 15)),
    125: ("STRUTHIOMIMUS", 0, (46, 49, 48, 78, 14, 112, 128, 128, 160, 6, 40)),
    126: ("DAGGER TAIL", 0, (49, 68, 32, 35, 56, 51, 128, 128, 160, 1, 16)),
    127: ("SHILPHID", 1, (46, 97, 48, 254, 62, 112, 128, 128, 200, 6, 8)),
    128: ("DRYAD", 1, (46, 97, 48, 254, 62, 112, 128, 128, 200, 6, 8)),
    129: ("BIG HAND", 0, (1, 1, 1, 64, 16, 16, 128, 128, 4, 2, 41)),
    130: ("SNAKY HEAD", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    131: ("BISHOP", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    132: ("UNDINE", 1, (49, 68, 32, 35, 56, 51, 128, 128, 55, 1, 16)),
    133: ("WATER DEVIL", 0, (49, 1, 10, 33, 37, 19, 128, 128, 5, 1, 15)),
    134: ("TIE TAMPER", 0, (16, 17, 129, 128, 64, 17, 128, 128, 5, 3, 26)),
    135: ("GIGA HAMMER", 0, (16, 17, 129, 64, 16, 16, 128, 128, 5, 3, 42)),
    136: ("GRAVEL CARRIER", 0, (16, 17, 129, 64, 16, 16, 128, 128, 5, 3, 42)),
    137: ("POWER CARRIER2", 0, (16, 17, 129, 64, 16, 16, 128, 128, 5, 3, 42)),
    138: ("BLACK FERRET", 0, (254, 33, 16, 33, 78, 224, 128, 128, 48, 4, 24)),
    139: ("DUAL PILE", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    140: ("SEEKER", 0, (1, 1, 1, 64, 16, 16, 128, 128, 4, 2, 41)),
    141: ("ANALYZER", 0, (16, 17, 129, 128, 64, 17, 128, 128, 5, 3, 26)),
    143: ("FEELER", 1, (1, 3, 32, 2, 8, 16, 128, 128, 3, 1, 31)),
    144: ("DARK FEELER", 0, (49, 16, 32, 49, 42, 35, 128, 128, 18, 1, 15)),
    145: ("RED SPIKE", 0, (16, 17, 129, 64, 16, 16, 128, 128, 5, 3, 42)),
    146: ("ROCK BREAKER", 0, (1, 1, 1, 64, 16, 16, 128, 128, 4, 2, 41)),
    147: ("LODE HAMMER", 0, (1, 1, 1, 64, 16, 16, 128, 128, 4, 2, 41)),
    148: ("CARRIER LDE", 1, (1, 1, 1, 64, 16, 16, 128, 128, 4, 2, 41)),
    149: ("POWER HAMMER", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    150: ("BLACK WORM", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    153: ("OHMA", 0, (49, 68, 32, 35, 56, 51, 128, 128, 55, 1, 16)),
    154: ("OHMA2", 0, (49, 68, 32, 35, 56, 51, 128, 128, 55, 1, 16)),
    165: ("WIZARD PHANTOM", 1, (254, 33, 16, 33, 78, 224, 128, 128, 48, 4, 24)),
    166: ("TAXIM", 1, (142, 33, 16, 33, 30, 112, 128, 128, 180, 4, 40)),
    167: ("GHOST", 1, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    169: ("VIOLET PENGUIN", 1, (1, 1, 10, 1, 5, 64, 128, 128, 1, 1, 64)),
    174: ("BROWN FERRET", 0, (16, 17, 129, 64, 16, 16, 128, 128, 5, 3, 42)),
    175: ("MOHICAN PENGUIN", 1, (1, 1, 10, 1, 5, 64, 128, 128, 1, 1, 64)),
    176: ("ORC", 1, (49, 68, 32, 35, 56, 51, 128, 128, 55, 1, 16)),
    177: ("DARK ORC", 0, (16, 17, 129, 64, 16, 16, 128, 128, 5, 3, 42)),
    178: ("ORC GUARD", 1, (46, 49, 48, 78, 14, 112, 128, 128, 16, 6, 40)),
    179: ("SILVER EMU", 0, (142, 1, 16, 33, 30, 254, 128, 128, 16, 4, 40)),
    180: ("BLUE LIZARD", 1, (142, 33, 16, 33, 30, 112, 128, 128, 16, 4, 40)),
    181: ("KILLER APE", 1, (49, 68, 32, 35, 56, 51, 128, 128, 55, 1, 16)),
    182: ("VIOLET DEVIL", 1, (49, 68, 32, 35, 56, 120, 128, 128, 55, 1, 16)),
    183: ("KASYABO", 1, (142, 33, 16, 33, 30, 112, 128, 128, 16, 4, 40)),
    184: ("JOKER", 1, (49, 68, 32, 35, 56, 51, 128, 128, 240, 1, 16)),
    185: ("PSYCHO CHUJI", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    186: ("PSYCHO EPON", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    187: ("PSYCHO OLIEMS", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    188: ("PSYCHO ILL", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    189: ("PSYCHO MARY", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    190: ("PSYCHO FEI", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    191: ("PSYCHO HOM", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    192: ("PSYCHO GREN", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    193: ("PSYCHO DOCTOR V", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    194: ("PSYCHO CHACO", 0, (1, 1, 1, 112, 32, 16, 128, 128, 4, 2, 25)),
    196: ("BOX MAN", 1, (1, 1, 10, 1, 5, 1, 128, 128, 1, 1, 64)),
    197: ("PUPPET", 1, (49, 1, 10, 33, 37, 19, 128, 128, 5, 1, 15)),
    198: ("SPECTER", 1, (254, 33, 16, 33, 78, 224, 128, 128, 48, 4, 24)),
    200: ("BERSERKER", 1, (49, 68, 32, 35, 56, 51, 128, 128, 140, 1, 50)),
}


class QuestAI:
    def __init__(self, root, parent):
        self.root = root
        self.parent = parent
        self.closed = False
        self.gdb = GdbClient()
        self.connected = False
        self.checked = False
        self.saved = [None, None]   # 書き換える前の値 {name, base, flag, grab}（体ごと）

        self.ai_var = tk.BooleanVar(value=True)
        tk.Checkbutton(self.parent, text="CPUのAIをクエストの値にする", variable=self.ai_var, font=("Menlo", 13),
                       fg="white", bg="black", selectcolor="black", anchor="w").pack(fill="x", padx=8, pady=(6, 0))
        # ダウンした時の判断 0x80041B18 は「敵HP ≧ 相手HP」なら起き上がり下段・転がりの抽選に入る。トレーニングはHPが減らず同じ値のまま
        tk.Label(self.parent, text="敵は「起き上がり下段」を使ってくる可能性があります\n"
                                   "（トレーニングはHPが減らず、いつも互角の扱いになるため）",
                 font=("Menlo", 11), fg="#ffd166", bg="black", justify="left", anchor="w").pack(fill="x", padx=8, pady=(4, 0))

        self.labels = []
        for i in range(2):
            lab = tk.Label(self.parent, text="", font=("Menlo", 12), fg="white", bg="black", justify="left", anchor="w")
            lab.pack(fill="x", padx=8, pady=(6, 0))
            self.labels.append(lab)

        self.status = tk.Label(self.parent, text="未接続", font=("Menlo", 12), fg="white", bg="black",
                               justify="left", anchor="w")
        self.status.pack(fill="x", padx=8, pady=(6, 8))
        self.tick()

    # ---- 読み書き ----
    def base(self, i):
        return CHAR_BASE + CHAR_SIZE * i

    def set_patches(self, addrs, on):
        want = QUEST_INSN if on else ORIG_INSN
        for a in addrs:
            if self.gdb.read(a, 4) != want:
                self.gdb.write(a, want)

    def read_char(self, i):
        b = self.base(i)
        head = self.gdb.read(b, 8)
        blk = self.gdb.read(b + 0x2000, 0xD0)   # +0x2000〜+0x20CF
        g = lambda off, fmt="<H": struct.unpack_from(fmt, blk, off - 0x2000)[0]
        return {
            "name": head[OFF_NAME],
            "ctrl": head[OFF_CTRL],
            "base": [g(OFF_BASE + 6 * k) for k in range(11)],
            "eff": [g(OFF_EFF + 6 * k, "<h") for k in range(11)],
            "flag": blk[OFF_FLAGS - 0x2000],
            "grab": g(OFF_GRAB),
        }

    def write_values(self, i, c, base, attack, grab):
        b = self.base(i)
        for k in range(11):
            if c["base"][k] != base[k]:
                self.gdb.write(b + OFF_BASE + 6 * k, struct.pack("<H", base[k]))
        flag = (c["flag"] | ATTACK_FLAG) if attack else (c["flag"] & ~ATTACK_FLAG)
        if flag != c["flag"]:
            self.gdb.write(b + OFF_FLAGS, bytes([flag]))
        if c["grab"] != grab:
            self.gdb.write(b + OFF_GRAB, struct.pack("<H", grab))

    def restore(self, i, c=None):
        s = self.saved[i]
        if s is None:
            return
        if c is None:
            c = self.read_char(i)
        if c["name"] == s["name"]:
            self.write_values(i, c, s["base"], s["flag"] & ATTACK_FLAG, s["grab"])
        self.saved[i] = None

    def restore_all(self):
        self.set_patches(AI_PATCHES, False)
        for i in range(2):
            self.restore(i)

    # ---- 窓 ----
    def close(self):
        self.closed = True
        try:
            if self.connected and self.checked:
                self.restore_all()
        except Exception:
            traceback.print_exc()
        self.gdb.close()

    def drop(self, e):
        traceback.print_exc()
        self.gdb.close()
        self.connected = False
        self.checked = False
        self.saved = [None, None]
        self.status.config(text=f"接続エラー: {e}\nDuckStationのGDBサーバー（ポート2345）を確認", fg="orange")

    def check_version(self):
        for a in AI_PATCHES:
            code = self.gdb.read(a, 4)
            if code not in (ORIG_INSN, QUEST_INSN):
                return f"{a:08X} が {code.hex()}"
        return None

    def tick(self):
        if self.closed:
            return
        try:
            if not self.connected:
                self.gdb.connect()
                self.connected = True
            if not self.checked:
                bad = self.check_version()
                if bad:
                    self.status.config(text=f"ゲームの版が想定と違います（{bad}）\n書き込みは行いません", fg="orange")
                    self.root.after(1000, self.tick)
                    return
                self.checked = True
            self.step()
            self.root.after(200, self.tick)
        except Exception as e:
            self.drop(e)
            self.root.after(1000, self.tick)

    def step(self):
        mode = self.gdb.read(MODE_ADDR, 1)[0]
        in_quest = mode == QUEST_MODE
        ai_on = self.ai_var.get() and not in_quest

        self.set_patches(AI_PATCHES, ai_on)
        quest_grab = struct.unpack("<H", self.gdb.read(QUEST_GRAB_ADDR, 2))[0]

        for i in range(2):
            c = self.read_char(i)
            q = QUEST_AI.get(c["name"])
            who = CTRL_NAME.get(c["ctrl"], f"?{c['ctrl']}")
            name = q[0] if q else f"名前番号{c['name']}"
            note = ""

            # A. AI: CPUが操作している体だけ
            if ai_on and c["ctrl"] == 2 and q:
                s = self.saved[i]
                if s is None or s["name"] != c["name"]:
                    self.saved[i] = {"name": c["name"], "base": c["base"][:], "flag": c["flag"], "grab": c["grab"]}
                self.write_values(i, c, q[2], q[1], quest_grab)
                c["base"] = list(q[2])
                note = "クエストの値に上書き中" + ("（攻めフラグあり）" if q[1] else "")
                color = "#6f6"
            else:
                if self.saved[i] is not None:
                    self.restore(i, c)
                    c = self.read_char(i)
                if c["ctrl"] != 2:
                    note = "CPUではない"
                elif not q:
                    note = "クエストの値なし（自キャラなど）→ 書き換えない"
                else:
                    note = "元の値"
                color = "#888" if c["ctrl"] != 2 else "white"

            vals = " ".join(f"{n}:{v}" for n, v in zip(PARAM_NAMES, c["base"]))
            self.labels[i].config(
                text=(f"{i + 1}体目 [{who}] {name}  {note}\n"
                      f"  {vals}"),
                fg=color)

        if in_quest:
            self.status.config(text="クエスト中（モード4）なので何も書き換えません", fg="#ff6")
        else:
            self.status.config(text=f"接続中 モード値{mode}  " + ("AI: クエスト化" if ai_on else "AI: そのまま"), fg="white")


# ==============================================================================
# 4. ハイパー（旧 TOBAL2_duck_Hyper.py）
# ==============================================================================
# トバル2（DuckStation）で「ハイパー状態」（技の後隙が無くなる状態）をトレーニングなどで好きに使う小窓。
#
# 仕組み（2026-12-21 コードで確認）
#   キャラ構造体 0x80123DCC + 0x2244×i（i=0,1）
#     +0x199C  ハイパーの残り時間（s32、フレーム数）。0より大きい間がハイパー
#   ハイパー薬（薬の番号5、使った時の処理 0x80091CC8）:
#     +0x199C += 60×64×(2倍の倍率 +0x19C3)、上限 0xF9C0（63936F ≒ 17分46秒）
#   毎F 1ずつ減る（0x80037574）
#   技が始まる時（0x80031D70）: +0x199C > 0 なら
#     モーションのフラグ +0x20 に 0x800 が無く、0x200 がある（または +0x155B = 0x0F）技は
#     +0x9C（動けるF＝全体）を +0x9B（持続の終わり）に置き換える → 後隙が 0F になる
#   ほかに +0x199C を読む所: 命中処理 0x8004DBFC / 0x8004DD20（ハイパー中だけ別の判定 0x80032DE4 を通す、中身は未調査）、
#   表示 0x80058874（残り時間の表示と思われる）
#
# このツールは、ONにしたキャラの +0x199C を減ってきたら上限まで書き戻すだけ（ゲームのコードは書き換えない）。
# 技が始まる時に見る値なので、ONにした直後に出ていた技には効かず、次の技から効く。

OFF_HYPER = 0x199C
HYPER_MAX = 0xF9C0
REFILL_BELOW = 0xF000      # これより減っていたら上限に戻す

# 版の確認: 0x80031D70 の命令が「lw v0,0x199c(s0) / lw a0,0x20(s0)」であること
HYPER_CHECK_ADDR = 0x80031D70
HYPER_CHECK_CODE = bytes.fromhex("9c19028e2000048e")



class Hyper:
    def __init__(self, root, parent):
        self.root = root
        self.parent = parent
        self.closed = False
        self.gdb = GdbClient()
        self.connected = False
        self.checked = False
        self.was_on = [False, False]

        self.vars = []
        self.labels = []
        for i in range(2):
            f = tk.Frame(self.parent, bg="black")
            f.pack(fill="x", padx=8, pady=(8 if i == 0 else 2, 2))
            v = tk.BooleanVar(value=(i == 0))
            tk.Checkbutton(f, text=f"{i + 1}体目をハイパーにする", variable=v, font=("Menlo", 13),
                           fg="white", bg="black", selectcolor="black",
                           command=lambda n=i: self.on_toggle(n)).pack(side="left")
            lab = tk.Label(f, text="", font=("Menlo", 13), fg="white", bg="black", width=22, anchor="w")
            lab.pack(side="left", padx=6)
            self.vars.append(v)
            self.labels.append(lab)

        self.status = tk.Label(self.parent, text="未接続", font=("Menlo", 12), fg="white", bg="black",
                               justify="left", anchor="w")
        self.status.pack(fill="x", padx=8, pady=(4, 8))
        self.tick()

    def base(self, i):
        return CHAR_BASE + CHAR_SIZE * i

    def read_hyper(self, i):
        return struct.unpack("<i", self.gdb.read(self.base(i) + OFF_HYPER, 4))[0]

    def write_hyper(self, i, v):
        self.gdb.write(self.base(i) + OFF_HYPER, struct.pack("<i", v))

    def on_toggle(self, i):
        # OFFにした時はその場で0に戻す（クエストのハイパー薬の残りも消えるので注意）
        if not self.vars[i].get() and self.connected:
            try:
                self.write_hyper(i, 0)
            except Exception as e:
                self.drop(e)

    def close(self):
        self.closed = True
        try:
            if self.connected:
                for i in range(2):
                    if self.vars[i].get():
                        self.write_hyper(i, 0)
        except Exception:
            pass
        self.gdb.close()

    def drop(self, e):
        traceback.print_exc()
        self.gdb.close()
        self.connected = False
        self.checked = False
        self.status.config(text=f"接続エラー: {e}\nDuckStationのGDBサーバー（ポート2345）を確認", fg="orange")

    def tick(self):
        if self.closed:
            return
        try:
            if not self.connected:
                self.gdb.connect()
                self.connected = True
            if not self.checked:
                code = self.gdb.read(HYPER_CHECK_ADDR, 8)
                if code != HYPER_CHECK_CODE:
                    self.status.config(text=f"ゲームの版が想定と違います（{code.hex()}）\n書き込みは行いません",
                                       fg="orange")
                    self.root.after(1000, self.tick)
                    return
                self.checked = True
            for i in range(2):
                ctrl = self.gdb.read(self.base(i) + OFF_CTRL, 1)[0]
                v = self.read_hyper(i)
                if self.vars[i].get() and v < REFILL_BELOW:
                    self.write_hyper(i, HYPER_MAX)
                    v = HYPER_MAX
                who = CTRL_NAME.get(ctrl, f"?{ctrl}")
                if v > 0:
                    self.labels[i].config(text=f"[{who}] ハイパー中 残り{v / 60:.0f}秒", fg="#ff6")
                else:
                    self.labels[i].config(text=f"[{who}] 通常", fg="#888")
            self.status.config(text="接続中（ONの間は残り時間を自動で戻す）", fg="white")
            self.root.after(200, self.tick)
        except Exception as e:
            self.drop(e)
            self.root.after(1000, self.tick)


# ==============================================================================
# 5. 攻撃部位（旧 TOBAL2_duck_EXPpart.py）
# ==============================================================================
# TOBAL2 攻撃部位チェッカー（DuckStation用）
# 技を当てるたびに「技ID / 攻撃部位番号 / 経験値が入る部位」を小窓に表示する。
# トレーニングモードでも使える（経験値の行き先は攻撃部位番号だけで決まるため）。
# クエストモードでは、実際に増えた経験値も一緒に表示する（答え合わせ用）。
#
# ゲーム側の仕組み（0x8003829c をコードから読んだもの）:
#   攻撃部位番号 +0x187A → 部位表 0x800C9364 の4バイト（ビット = 球の番号）
#   上から順に判定して最初に当てはまったものが経験値の行き先
#     球0 を含む        → 頭
#     球14,15 を含む    → 左手
#     球18,19 を含む    → 右手
#     球4〜7 を含む     → 左足
#     球8〜11 を含む    → 右足
#     どれでもない      → 体（ひじ 球13・17 だけの技も体）
#   ※投げは別の経路で「投げ」に入る
#   量（0x80038510）: 当てた後の相手HPが0なら4倍（とどめ・HP0の相手への追い打ち）。ログでは「×4」と出す
#
# ログ: このファイルと同じ場所の logs/部位 フォルダに CSV（BOM付きUTF-8）で保存される

EXP_PLAYER = 0x80123DCC
EXP_ENEMY = 0x80126010
EXP_PART_TABLE = 0x800C9364
EXP_ADDR = 0x801256E2   # 2バイト×8: 頭 体 左手 右手 左足 右足 投げ 防御

EXP_SLOT_NAMES = ["頭", "体", "左手", "右手", "左足", "右足", "投げ", "防御"]
EXP_POLL_MS = 5
EXP_RETRY_MS = 1000
EXP_FLASH_SEC = 1.2
EXP_WAIT_FRAMES = 10     # 攻撃が終わってから経験値を見比べるまで待つフレーム数
EXP_LOG_LINES = 300
EXP_HERE = Path(__file__).resolve().parent
EXP_LOG_DIR = EXP_HERE / "logs" / "部位"
EXP_WAZA_DIR = EXP_HERE / "waza"

# 人体図のマス（行, 列）。画面に向かって左に「左」を置く
EXP_FIGURE = {0: (0, 1), 2: (1, 0), 1: (1, 1), 3: (1, 2), 4: (2, 0), 5: (2, 2)}

EXP_COLOR_IDLE = "gray20"
EXP_COLOR_ACTIVE = "#2f6fa8"
EXP_COLOR_HIT = "#b03030"


def s16_at(b, o):
    v = u16(b, o)
    return v - 0x10000 if v >= 0x8000 else v


def exp_slot(bits):
    """0x8003829c と同じ判定"""
    if bits & 0x1:
        return 0
    if bits & 0xC000:
        return 2
    if bits & 0xC0000:
        return 3
    if bits & 0xF0:
        return 4
    if bits & 0xF00:
        return 5
    return 1


def spheres(bits):
    return ",".join(str(i) for i in range(32) if bits >> i & 1) or "-"


def load_waza_names():
    """waza フォルダのJSONから 技ID → 技名 を作る（連続技は最後のIDをその技の名前にする）"""
    names = {}
    for path in sorted(EXP_WAZA_DIR.glob("*.json")):
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
            moves = data["技"]
            for move in moves:
                if move["ID"]:
                    names.setdefault(int(move["ID"][-1], 16), move["技名"])
            for move in moves:
                for i in move["ID"]:
                    names.setdefault(int(i, 16), move["技名"])
        except (OSError, ValueError, KeyError, TypeError):
            pass
    return names


class ExpPart:
    def __init__(self, root, parent):
        self.root = root
        self.parent = parent
        self.closed = False
        self.gdb = GdbClient()
        self.start = time.monotonic()
        self.last_frame = None
        self.attack = None
        self.prev_hit = False
        self.pending = []        # 経験値の答え合わせ待ち（フレーム, 攻撃）
        self.flash_until = 0.0
        self.flash_slot = None
        self.waza_names = load_waza_names()

        EXP_LOG_DIR.mkdir(parents=True, exist_ok=True)
        self.log_path = EXP_LOG_DIR / f"{datetime.now():%Y%m%d_%H%M%S}.csv"
        self.log_file = self.log_path.open("w", encoding="utf-8-sig", newline="")
        self.log_csv = csv.writer(self.log_file)
        self.log_csv.writerow(["時刻", "技ID", "技名", "部位番号", "部位ビット", "球", "経験値の行き先", "結果", "実際に増えた経験値"])
        self.fonts = fonts = {}
        for size in (13, 15, 20):
            fonts[size] = tkfont.nametofont("TkFixedFont").copy()
            fonts[size].configure(size=size)

        self.status = tk.Label(self.parent, text="", font=fonts[15], fg="white", bg="black",
                               justify="left", anchor="w", padx=10, pady=6)
        self.status.pack(fill="x")

        figure = tk.Frame(self.parent, bg="black", padx=10, pady=4)
        figure.pack()
        self.cells = {}
        for slot, (row, col) in EXP_FIGURE.items():
            cell = tk.Label(figure, text=EXP_SLOT_NAMES[slot], font=fonts[20], fg="white", bg=EXP_COLOR_IDLE,
                            width=5, pady=6)
            cell.grid(row=row, column=col, padx=3, pady=3)
            self.cells[slot] = cell

        self.last_label = tk.Label(self.parent, text="", font=fonts[15], fg="#ffd84d", bg="black",
                                   justify="left", anchor="w", padx=10, pady=4)
        self.last_label.pack(fill="x")

        controls = tk.Frame(self.parent, bg="black", padx=10, pady=4)
        controls.pack(fill="x")
        tk.Button(controls, text="区切り", command=lambda: self.add_log("────", "info")).pack(side="left")
        tk.Button(controls, text="ログを消す", command=self.clear_log).pack(side="left")

        self.log = tk.Text(self.parent, font=fonts[13], fg="white", bg="gray10", width=58, height=16,
                           padx=10, pady=6, borderwidth=0, highlightthickness=0, state="disabled")
        self.log.pack(fill="both", expand=True)
        self.log.tag_configure("info", foreground="gray60")
        self.log.tag_configure("hit", foreground="#9fe89f")
        self.log.tag_configure("miss", foreground="gray50")
        self.add_log(f"ログ保存先: logs/部位/{self.log_path.name}", "info")
        self.add_log("  時刻   技ID  技名        部位 球           → 行き先  （クエスト）増えた経験値", "info")
        self.root.after(0, self.tick)

    def close(self):
        self.closed = True
        self.gdb.close()
        self.log_file.close()

    def add_log(self, text, tag=""):
        self.log.config(state="normal")
        self.log.insert("end", text + "\n", tag)
        if int(self.log.index("end-1c").split(".")[0]) > EXP_LOG_LINES:
            self.log.delete("1.0", "2.0")
        self.log.see("end")
        self.log.config(state="disabled")

    def clear_log(self):
        self.log.config(state="normal")
        self.log.delete("1.0", "end")
        self.log.config(state="disabled")

    def read_state(self):
        g = self.gdb
        frame = u32(g.read(FRAME_ADDR, 4), 0)
        p0 = g.read(EXP_PLAYER, 0x20)
        part = u16(g.read(EXP_PLAYER + 0x187A, 2), 0)
        atk = g.read(EXP_PLAYER + 0x1F17, 1)[0]
        ehp = s16_at(g.read(EXP_ENEMY + 0xA4, 2), 0)
        hitbits = u32(g.read(EXP_ENEMY + 0x1F10, 4), 0)
        bits = u32(g.read(EXP_PART_TABLE + 4 * part, 4), 0) if part < 64 else 0
        ex = g.read(EXP_ADDR, 16)
        return {
            "frame": frame, "waza": u16(p0, 0x1E), "part": part, "bits": bits, "atk": atk,
            "ehp": ehp, "hitbits": hitbits, "exp": [u16(ex, 2 * i) for i in range(8)],
        }

    def waza_label(self, waza):
        return self.waza_names.get(waza, "")

    def finish(self, attack, exp1):
        diff = [b - a for a, b in zip(attack["exp0"], exp1)]
        gained = " ".join(f"{EXP_SLOT_NAMES[i]}+{d}" for i, d in enumerate(diff) if 0 < d < 1000) or "-"
        hit = bool(attack["hits"])
        rows = attack["hits"] or [(attack["part"], attack["bits"], False)]
        name = self.waza_label(attack["waza"])
        for part, bits, ko in rows:
            dest = EXP_SLOT_NAMES[exp_slot(bits)] + ("×4" if ko else "")
            result = "当たり" if hit else "空振り"
            self.add_log(f"{attack['start']:7.2f}s {attack['waza']:04X}  {name[:10]:<10s} {part:3d}  "
                         f"{spheres(bits):<12s} → {dest:<5s} {'' if hit else '(空振り)'} {gained if hit else ''}",
                         "hit" if hit else "miss")
            self.log_csv.writerow([f"{attack['start']:.2f}", f"{attack['waza']:04X}", name, part, f"0x{bits:X}",
                                   spheres(bits), dest, result, gained])
        self.log_file.flush()
        part, bits, ko = rows[-1]
        self.last_label.config(
            text=f"直前: {attack['waza']:04X} {name}  部位{part} → {EXP_SLOT_NAMES[exp_slot(bits)]}{'×4(HP0)' if ko else ''}"
                 + (f"   実際: {gained}" if hit and gained != "-" else ""))

    def update(self, s, now):
        if s["atk"] and self.attack is None:
            self.attack = {"start": now, "waza": s["waza"], "hits": [], "part": s["part"],
                           "bits": s["bits"], "exp0": s["exp"], "hp0": s["ehp"]}
            self.prev_hit = False
        a = self.attack
        if a is not None:
            hit_now = bool(s["hitbits"]) or s["ehp"] < a["hp0"]
            if s["atk"]:
                a["part"], a["bits"] = s["part"], s["bits"]
            if hit_now and not self.prev_hit:
                a["hits"].append((s["part"], s["bits"], s["ehp"] <= 0))
                self.flash_slot = exp_slot(s["bits"])
                self.flash_until = now + EXP_FLASH_SEC
            a["hp0"] = min(a["hp0"], s["ehp"])
            self.prev_hit = hit_now
            if not s["atk"]:
                self.pending.append((s["frame"] + EXP_WAIT_FRAMES, a))
                self.attack = None
        for item in list(self.pending):
            if s["frame"] >= item[0] or s["frame"] < item[0] - EXP_WAIT_FRAMES - 600:
                self.pending.remove(item)
                self.finish(item[1], s["exp"])

    def render(self, s, now):
        name = self.waza_label(s["waza"])
        dest = EXP_SLOT_NAMES[exp_slot(s["bits"])]
        self.status.config(text=f"技 {s['waza']:04X} {name}\n部位番号 {s['part']}（球 {spheres(s['bits'])}）→ {dest}")
        active = exp_slot(s["bits"]) if s["atk"] else None
        for slot, cell in self.cells.items():
            if now < self.flash_until and slot == self.flash_slot:
                color = EXP_COLOR_HIT
            elif slot == active:
                color = EXP_COLOR_ACTIVE
            else:
                color = EXP_COLOR_IDLE
            cell.config(bg=color)

    def tick(self):
        if self.closed:
            return
        try:
            if self.gdb.sock is None:
                self.gdb.connect()
                self.add_log("DuckStationに接続しました", "info")
            s = self.read_state()
        except OSError as e:
            if self.gdb.sock is not None:
                self.add_log(f"接続が切れました: {e}", "info")
            self.gdb.close()
            self.attack = None
            self.pending.clear()
            self.last_frame = None
            self.status.config(text="DuckStation 未接続\n(GDBサーバー待ち)")
            self.root.after(EXP_RETRY_MS, self.tick)
            return
        if s["frame"] != self.last_frame:
            self.last_frame = s["frame"]
            now = time.monotonic() - self.start
            self.update(s, now)
            self.render(s, now)
        self.root.after(EXP_POLL_MS, self.tick)


# ==============================================================================
# トップメニュー
# ==============================================================================
APP_TITLE = "トバル2 トレーニング"

# (名前, 説明, 画面のクラス, 背景色)
TOOLS = (
    ("フレーム表示", "発生・持続・全体F、当たった時の硬直と有利F（読むだけ）", FrameData, None),
    ("2Pマクロ", "2Pが操作するキャラに台本どおりの入力をさせる", Macro, "black"),
    ("AIをクエストにする", "CPUのAIをクエストの値にする", QuestAI, "black"),
    ("ハイパー", "技の後隙を0Fにする（ハイパーの残り時間を書き戻す）", Hyper, "black"),
    ("攻撃部位", "当てた技の部位番号と、経験値が入る部位（読むだけ）", ExpPart, "black"),
)


class Launcher:
    def __init__(self):
        self.root = root = tk.Tk()
        root.attributes("-topmost", True)
        self.default_bg = root.cget("bg")   # フレーム表示は元から標準の色
        self.tool = None
        self.frame = None
        self.back_var = tk.BooleanVar(value=True)   # バックステップ連打で転ばない

        # 機能を開いている間だけ出す上の帯（転ばないのチェックもここで切り替えられる）
        self.bar = tk.Frame(root, bg="#333")
        tk.Button(self.bar, text="◀ メニュー", command=self.show_menu).pack(side="left", padx=4, pady=4)
        self.bar_label = tk.Label(self.bar, text="", font=("Menlo", 13, "bold"), fg="white", bg="#333")
        self.bar_label.pack(side="left", padx=8)
        self.back_label = tk.Label(self.bar, text="", font=("Menlo", 11), fg="#888", bg="#333")
        self.back_label.pack(side="right", padx=(0, 8))
        self.back_check(self.bar, "#333").pack(side="right")

        root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.show_menu()
        self.back_tick()

    def back_check(self, parent, bg):
        return tk.Checkbutton(parent, text="バックステップ連打で転ばない", variable=self.back_var, font=("Menlo", 12),
                              fg="white", bg=bg, activebackground=bg, selectcolor=bg)

    def tool_gdb(self):
        """開いている機能のGDB接続（繋がっている時だけ）"""
        gdb = getattr(self.tool, "gdb", None)
        return gdb if gdb is not None and gdb.sock is not None else None

    def back_tick(self):
        """転ばない機能: 開いている機能の接続を借りて、200msごとに差し替えを合わせる"""
        gdb = self.tool_gdb()
        if self.tool is None:
            text, color = "", "#888"
        elif gdb is None:
            text, color = "（未接続）", "#888"
        else:
            try:
                text, color = no_back_fall(gdb, self.back_var.get())
            except Exception as e:
                traceback.print_exc()
                gdb.close()   # 返事の読み残しで機能側が読み違えないよう、接続を切って機能に繋ぎ直させる
                text, color = f"通信エラー: {e}", "orange"
        self.back_label.config(text=text, fg=color)
        self.root.after(200, self.back_tick)

    def clear(self):
        """開いている機能を終わらせる（書き換えたものを戻し、GDBを切る）"""
        if self.tool is not None:
            gdb = self.tool_gdb()
            if gdb is not None:
                try:
                    back_fall_restore(gdb)   # 転ばないの差し替えも戻す（次の機能を開けばまた入る）
                except Exception:
                    traceback.print_exc()
            try:
                self.tool.close()
            except Exception:
                traceback.print_exc()
            self.tool = None
        if self.frame is not None:
            self.frame.destroy()
            self.frame = None

    def show_menu(self):
        self.clear()
        self.bar.pack_forget()
        self.root.title(APP_TITLE)
        self.root.configure(bg="black")
        self.frame = tk.Frame(self.root, bg="black", padx=12, pady=10)
        self.frame.pack(fill="both", expand=True)
        tk.Label(self.frame, text="使う機能を選んでください", font=("Menlo", 15, "bold"),
                 fg="white", bg="black").grid(row=0, column=0, columnspan=2, sticky="w", pady=(0, 8))
        for i, (name, desc, _, _) in enumerate(TOOLS):
            tk.Button(self.frame, text=f"{i + 1}. {name}", font=("Menlo", 14), width=18, anchor="w",
                      command=lambda n=i: self.open(n)).grid(row=i + 1, column=0, sticky="w", pady=3)
            tk.Label(self.frame, text=desc, font=("Menlo", 12), fg="#bbb", bg="black",
                     anchor="w").grid(row=i + 1, column=1, sticky="w", padx=(10, 0))
        tk.Label(self.frame, justify="left", font=("Menlo", 11), fg="#888", bg="black",
                 text="同時に使えるのは1つだけ（GDBサーバーに繋がるのは1本のため）。\n"
                      "「◀ メニュー」で戻ると、その機能は終わり、書き換えたものは元に戻ります。"
                 ).grid(row=len(TOOLS) + 1, column=0, columnspan=2, sticky="w", pady=(10, 0))
        opt = tk.Frame(self.frame, bg="#222", padx=8, pady=6)
        opt.grid(row=len(TOOLS) + 2, column=0, columnspan=2, sticky="ew", pady=(12, 0))
        self.back_check(opt, "#222").pack(anchor="w")
        tk.Label(opt, text="どの機能を開いていても効きます（メニュー画面にいる間は効きません）。\n"
                           "クエスト中は何もしません。機能を開いた後も上の帯で切り替えられます。",
                 font=("Menlo", 11), fg="#888", bg="#222", justify="left").pack(anchor="w")
        self.root.geometry("")

    def open(self, i):
        name, _, cls, bg = TOOLS[i]
        self.clear()
        self.bar.pack(fill="x")
        self.bar_label.config(text=name)
        self.root.title(f"{APP_TITLE} - {name}")
        self.root.configure(bg=bg or self.default_bg)
        self.frame = tk.Frame(self.root, **({"bg": bg} if bg else {}))
        self.frame.pack(fill="both", expand=True)
        self.root.geometry("")
        try:
            self.tool = cls(self.root, self.frame)
        except Exception as e:
            traceback.print_exc()
            messagebox.showerror(APP_TITLE, f"{name} を開けませんでした:\n{type(e).__name__}: {e}", parent=self.root)
            self.show_menu()

    def on_close(self):
        self.clear()
        self.root.destroy()


def main():
    Launcher().root.mainloop()


if __name__ == "__main__":
    main()
