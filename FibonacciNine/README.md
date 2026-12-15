# フィボナッチ数の全項逆数和と一周期の非消滅

[第7稿](../FibonacciSeven/README.md)・[第8稿](../FibonacciEight/README.md) に続く研究ノート。未査読。
$F_0=0,\ F_1=1,\ F_{n+2}=F_{n+1}+F_n$ とし、最初の二つの $1$ をともに含む

$$
 S=\sum_{n=1}^\infty\frac1{F_n}
$$

を扱う。**全項和の超越性は未証明である。** 収束と $S\notin\mathbb Q(\sqrt5)$、および一周期を使った超越性の十分条件の証明を Lean で検証した。
十分条件の仮定を満たす補助多項式の構成が残る。

## 結果の一覧

| 内容 | 結論 | 検証範囲 |
|---|---|---|
| [全項和の直接証明](quadratic.md) | 任意の $a,b\in\mathbb Q$ に対して $S\ne a+b\sqrt5$。特に無理数である。結論は既知 | [Reciprocal.lean](Reciprocal.lean)・[Exclusion.lean](Exclusion.lean) までの全証明 |
| [一周期の判定](criterion.md)・[次数制限の除去](differences.md) | $S$ が代数的なら、所定の全ての短い解が周期全体で消える | [GeneralCriterion.lean](GeneralCriterion.lean) までの全証明。存在条件は仮定 |
| [近似の下界](near.md) | $[\mathbb Q(\alpha):\mathbb Q]\le3$ で $\lvert S-\alpha\rvert\gg M(\alpha)^{-106.31}$。二次以下は指数 $9.684$、$\sqrt5\in\mathbb Q(\alpha)$ の四次は $27.9$ | 紙上の証明。離散凸性と数値不等式の一部を Lean で検証 |
| [次数を分けたパデ近似](rectangular.md) | 隣接行列式と共通分母の漸近式。部分和を二つ引くと初出添字 $2\bmod4$ の素因数の寄与が落ちる | 紙上の証明と有限例の検算 |
| [第8稿の双対格子との比較](comparison.md) | 分離に成功すると、全ての十分大きな高さで二変数の強い三次近似が必要 | 第8稿の (D1), (W7) を使う紙上の帰結 |
| [三次補正の必要条件](obstruction.md) | 短い解で目標を残すには、基本変数と補助変数が一緒に現れる三次項が必要 | 紙上の証明。[定数の比較](ObstructionConstants.lean) を Lean で検証 |
| [全格子の二階微分](full_lattice.md) | 全補正を許しても、一部の三階微分は原点で高い次数まで消える | 紙上の証明。[二つの下界の反復](FullLatticeConstants.lean) を Lean で検証 |

$M(\alpha)$ は原始最小多項式のマハラー測度である。近似下界の証明では支配項が切り替わるところで行番号を 2 だけ動かし、二通りのうち少なくとも一方で相殺を避ける。

## 未解決の存在条件

$f(z)=\sum_{n\ge1}z^n/F_n$ とする。任意の正整数 $D,L$ に対し、素数 $p>\max(5,L)$ と次数上限 $E$ を固定する。
$u$ を $p\mid F_u$ となる最小の正整数として、奇数または 4 の倍数とする。
この選び方を工夫して、任意に大きな正整数 $r$ で次を満たす $P=\sum c_{ij}z^iY^j\in\mathbb Z[z,Y]$ を作れれば超越性が従う。

$$
 \begin{gathered}
 \deg_z P\le n,\quad \deg_Y P\le e,\quad 1\le e\le E,\quad n\ge Der,\quad
 \sum_{i,j}|c_{ij}|\le 2^{er^2},\\
 \operatorname{ord}_0P(z,f(z))\ge2n+1,\qquad P\notin (p,z^u-1).
 \end{gathered}
$$

最後の条件は、ある $j$ とある剰余類 $k\bmod u$ について $\sum_{i\equiv k\bmod u} c_{ij}$ が法 $p$ で非零という意味である。
[第7稿の高さ判定](../FibonacciSeven/README.md) の $z=1$ での検査を、別の素数で一周期全体に広げる。
$e\ge p$ の場合にも階乗で割った差分で判定できる。$r$ ごとに $p,E$ を取り直してよいという主張ではない。

Lean で検証した含意は次である。仮定と結論はともに [GeneralCriterion.lean](GeneralCriterion.lean) で確認できる。

~~~lean
theorem transcendental_of_orbitTest (test : OrbitTest) : Transcendental ℚ S
~~~

## 参照した証明の考え方

- [OAI の Theta.lean](../lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/Theta.lean) の積と対数微分の差分式を、係数の畳み込みと実級数の恒等式に移した。
- [Alpöge 氏らの Unipotent.lean](../alpoge/rh-grh/lean/src/ReciprocityTheory/SemistableReduction/Unipotent.lean) の共役を用いる下界に沿い、二次体では整数対のノルム、一般の場合には数体の整数環で積を評価した。
- [第8稿の双対格子](../FibonacciEight/dual_chain.md) の転移と [混合三次項の高さ判定](../FibonacciEight/cubic_window.md) の部分空間定理は、比較の章で用いた。一周期の判定はこれらを仮定しない。

## 再現方法

Lean は [4.34.1](../lean/lean-toolchain)、Mathlib は [リポジトリの指定](../lean/lake-manifest.json) に合わせて
`d13f23b723b8a846827a245b89c10fc7d3f11612` を使用した。
対応する依存関係のある環境で、リポジトリのルートから実行する。

~~~bash
python3 FibonacciNine/check_orbit.py
python3 FibonacciNine/check_near.py
python3 FibonacciNine/check_rectangular.py
python3 FibonacciNine/check_obstruction.py
python3 FibonacciNine/check_full_lattice.py
cd lean
lake env python3 ../FibonacciNine/verify_lean.py
~~~

同じ版の Mathlib 単体のチェックアウトからも、`lake env python3 /path/to/math/FibonacciNine/verify_lean.py` で検証できる。
この方法で [verify_lean.py](verify_lean.py) を実行し、27 ファイルを一時ディレクトリにコンパイルした。
警告をエラーとし、81 件の公理依存の出力について `propext`, `Classical.choice`, `Quot.sound` 以外がないことを確認した。

Python の五つの検算は標準ライブラリだけを使う。
[一周期の例](check_orbit.py) には $p=e=7$ とした二例と、通常の値の還元だけでは見えない第 7 差分の例を含めた。
[配置の検算](check_near.py) は 53,582 個の配置を、[パデ近似の検算](check_rectangular.py) は 1,378 組の次数と 37,513 件の局所条件などを確かめる。
[三次補正の検算](check_obstruction.py) は 558 個の素数で基本級数の比 8,928 件と補助級数の係数 138,384 件を法素数冪で比較する。
[全格子の検算](check_full_lattice.py) は 128 個の方向と補助変数の方向が張る空間の次元の変化を調べる。
これらの有限計算から漸近的な存在条件は導いていない。
