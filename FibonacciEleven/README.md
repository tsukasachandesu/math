# フィボナッチ数の全項逆数和と三次補正の消滅

[第10稿](https://github.com/tsukasachandesu/math/tree/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciTen)に続く研究ノート。未査読。
**全項逆数和の超越性は未証明である。**

最初に[現在地と残る四つのまとまり](status.md)を参照されたい。
主例の高さ、二階微分の同時比較、$0.962n$ の評価、三階項の末尾の扱い、
二群の補助成分の相殺、$P_+,P_-$ の例は、議論で提示された計算を踏まえた。
以下ではそれらを検算し、追加で得られた結論とその根拠を記す。

| 章 | 主な結果 |
|---|---|
| [二階微分](hessian.md) | $p=\nu=64$ の全格子で $P_{o_1,o_1}=P_{o_1,o_2}=P_{o_1,e_1}=0$ |
| [交差微分](cross.md) | $w(P_{o_1})\ge0.654$、全方向で $w(P_{o_1,h_1,s})\ge0.0811$ |
| [三階項](third.md) | 奇数群で第19次、$2\bmod4$ 群で第12次まで恒等零 |
| [微分後の第6次](sixth.md) | 二群での第6次の比較と、$w(P_{o_1,d_2,o_4})\ge0.0002$ |
| [補助変数 28 個](sixteen.md) | $p=\nu=16$ では第8稿の指定の高さで全ての目標係数が消える |

$w(B)$ は変数に級数を代入した後の原点次数を $n$ で割った値である。
「恒等零」とある二階微分は変数に代入する前から零である。

## 双対格子からの別稿

[二階微分と固定素数での一周期判定](dual.md) は別に書かれた第11稿である。§10.5 の (19) を [第12稿](../FibonacciTwelve/README.md) 以降で参照する。[別稿の検算](check_fibonacci_eleven.py) は本文の式番号に対応する。

## 検査の範囲

[Hessian.lean](Hessian.lean) は隣接する二項の次数比較と区間の不等式を扱う。
[Cross.lean](Cross.lean)、[Third.lean](Third.lean)、[Sixth.lean](Sixth.lean)、
[Sixteen.lean](Sixteen.lean) は各章で使う有理数の不等式を扱う。
素数冪の漸近評価、局所展開からの整除、分母の評価、各定理全体は紙上の論証である。

Python 3.10 以降の標準ライブラリで次を実行できる。

~~~sh
python3 -B check_third.py
~~~

[check_third.py](check_third.py) は三階項の 194 個の区間で最後の未検査の次数を含めて比較する。
Lean 4.34.1 と Mathlib のコミット `d13f23b723b8a846827a245b89c10fc7d3f11612` を使用した。
対応する Mathlib のビルドまたはキャッシュがある状態で、このフォルダから次の手順で実行する。

~~~sh
notes="$(pwd)"
cd /path/to/mathlib4
lake env python3 "$notes/verify_lean.py"
~~~

[検査スクリプト](verify_lean.py) は警告をエラーとし、全ての `#print axioms` の出力を照合する。
許すのは `propext`、`Classical.choice`、`Quot.sound` のみである。
