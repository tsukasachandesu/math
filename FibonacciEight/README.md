# フィボナッチ数の全項逆数和と共通零点の排除

[第7稿](../FibonacciSeven/README.md)に続く研究ノート。未査読。対象は $F_1=F_2=1,\ F_{j+2}=F_{j+1}+F_j$ に対する

$$
 S=\sum_{j\ge1}\frac1{F_j}
$$

の超越性である。**全項和の超越性も、第7稿の高さ定数 $\gamma=0$ も未証明である。** 以下では、代数性が強制する共通消滅を調べる。有限体、整数格子、半線形写像に関する補題を Lean で検証した。解析的評価、数論的な適用、漸近的な主張は紙上の議論である。

## 総次数 3 の続稿　式 (8) の共体積と丸め誤差

**第7稿の提案の訂正。** [総次数 3 のノート §6](../FibonacciSeven/residue_pairs.md) の偶数添字の構成では、同稿 (1) の下で、十分大きい $n$ の全ての短い解に対し $[U^3]P=[V^3]P=0$ となる。$S$ の代数性は必要ない。三重極を作る項が一つしかないためである。[共体積の章 §§2–5](cubic_volume.md) で、式 (8) の第一項が既に大きすぎることと、個々の短い解でも純三乗を残せないことを別々に示す。

そこで $f(z)=\sum_{j\ge1}z^j/F_j$ として、**$f(-z)f(-z^2)f(-z^4)$ の係数を残す**。三因子は $z=1$ で同じ値になり、極の半径の集合は互いに交わらない。$g(z)=(1-z^4)(1-z^8)(1-z^{16})$ を掛けたこの積に、次数 $\lfloor\delta n\rfloor$ 以下の多項式を掛ける。その $a=\lfloor\delta n\rfloor+1$ 個の係数への射影を $C$、原点での消滅条件を満たす整数格子を $\Lambda$、射影が零の部分を $\Lambda_0$ とする。

| 段階 | 得られた評価 |
|---|---|
| [混合三次項 (M2)–(M7)](cubic_mixed.md) | 代数性から導く区間条件を保ち、実数上の補間で一座標あたりの平均対数高さを $\delta^2 n^2/3+O(n)$ 以下にする |
| [整数指数 (I1)](cubic_index.md) | 素数が初めて $F_d$ を割る添字 $d$ の偶奇で補正を変える。全座標共通の倍率 $N_n$ で $N_n\mathbb Z^a\subseteq C\Lambda$、$\log_\phi N_n=O(n^{3/2})$ を得る |
| [丸め (R3)–(R9)](cubic_rounding.md) | Alpöge 氏らの最近平面法と OAI の転移定理を使い、小さいまま全格子の双対に延長できる成分を丸めの費用から除く |
| [テイラー係数の合同 (R10)–(R12)](cubic_rounding.md) | 補正列上でほぼ整数になる線形形式を目標列に適用する。指定した射影 $N_n z$ の整数解を判定する十分条件と必要条件で、検査の精度の比は $16(\dim\Lambda_0)^2$ になる |

最初の二つを合わせると、$\phi=(1+\sqrt5)/2$ として、[混合三次項の章 §1](cubic_mixed.md) の許容高さ $\phi^{Hn^2}/8$ に対し

$$
 \frac{\log_\phi(\det\Lambda/\det\Lambda_0)}{a n^2}
 \le \frac{\delta^2}{3}+o(1)<H
$$

となる。これで式 (8) の第一項に相当する部分は収まる。**全係数の高さを同時に抑える段階が残る。** 第二項を元のまま使うと、混合三次項でも極から来る方向で上限を超える。一方、それらの方向は全格子の双対に小さく延長できる。次の目標は、(E) の延長で吸収できない成分を次元 $o(n)$ の部分空間に収めること。任意に大きな代数的次数の上限 $D$ ごとに、十分大きい全ての区間 $[N,2N]$ のどこかの 4 の倍数 $n$ でこれを示せば、(R7) と (M2) から超越性が従う。

**別の攻め方。** (R10) では、同じ剰余類を互いに素な分母を持つ二つの行列から近似できる。もし $S$ が代数的なら、対象の区間内では少なくとも $n^3/\log n$ の定数倍の剰余類を選び、その全ての部分和を (R11) の精度で分離できる。従って、二通りの近似を使ってこの個数を抑えることも、丸めの問題を解く手がかりになる。

## 五変数の十分条件

[曲線の章](curve.md)では、偶数項、重みを付けた偶数項、奇数項の三つの級数に、和の順序を交換した二つの級数を加える。$z=1$ での値は三種類のままで、補助多項式の変数を増やせる。係数の共役も同じ消滅の議論に使う。[係数の章](defect.md)ではその帰結を、未知の $S$ を使わずに調べられる形にする。

次数の上限 $D$ を固定し、整数 $e\ge10^{12}D^4,\ 1\le s\le\sqrt e$ と、次を満たす正整数 $k$ を選ぶ。

$$
 4\cdot2001\cdot8192^2D^4\binom{k+3}{4}<se .
$$

$S$ が次数 $D$ 以下の代数的数なら、無限に多くの区間 $[N,2N]$ で次が必要になる。区間内の全ての整数 $n$ について、[曲線の章の (2)](curve.md) を満たす全ての整数係数多項式 $P(z,U,V,W,R,T)$ で

$$
 [U^iV^jW^\ell R^aT^b]P=0
 \qquad\text{if}\qquad i+2j+\ell+a+b>6e-2k .
$$

左辺は $z$ の多項式である。$s=\lfloor\sqrt e\rfloor$ なら、$D$ 固定で消える重みの範囲を $e^{3/8}/D$ の定数倍まで広げられる。

従って、任意に大きい $D$ ごとに、十分大きい **全ての区間** $[N,2N]$ のどこかでこの範囲の係数を一本でも非零にできれば超越性が従う。鳩の巣原理は短い解の存在を与える。指定した係数を非零に保った短い解を作る段階が残る。[格子の章の (L2)](lattice.md) は、この問題のための双対距離を与える。

## 第7稿から出発する場合

| 調べる対象 | この稿での進展 | 排除に必要なこと |
|---|---|---|
| [共通零点の重複度](barrier.md) | 離散不等式を対数関数と比較する。移動幅を $T^{-2/3}W/e$ とすると必要な重複度の比を $\exp(-T)$ から定数倍の $T^{-2/3}\exp(-K T^{1/3})$ に強化できる | 必要な長さと重複度を同時に実現する軌道を排除する |
| [固定因子と法3](ternary.md) | 移動 $0,\pm4$ の三つの最大公約式を $Z=Y^3+Y$ の三成分の問題にする。次数の低下も扱う | 次数低下の検査と、各既約式について余りの一係数を分離する |
| [原始素因子と終結式](heights_crt.md) | 因子の次数 $d$ を使い必要な訪問回数を約 $1/d$ にする。根が衝突する法の損失は周期 $u$ ごとに対数で $O(\log u)$ | 合同条件の不足分が任意の固定べき $u^C$ を超える列を作る |
| [動く中心と法5](moving.md) | 標数零で取った行列式の共通因子について、法5の低次の係数が一つでも非零なら無限遠を含めて排除できる | 同じ $W$ の解から、判定を通る行列式を取る |
| [有限の共通軌道の高さ](heights.md) | 平均高さの二次の係数を $49/750-24/(125\pi^2)$ まで上げ、線形空間との交わりの次元を加味する | 特殊化と交わる、次元と高さの小さい部分空間を得る |

固定因子は $W$ を変えても同じ最小多項式なので、任意に大きな $W$ で矛盾すればよい。動く中心の場合は、各 $W$ の中で全ての候補を排除する必要がある。5変数の区間条件はこの二つと量化が異なる。**全項和の超越性を示すには、固定因子の排除だけでも十分である。**

## 出典と Lean の範囲

検討した資料は、[基準版 dc31cf36](https://github.com/tsukasachandesu/math/tree/dc31cf3617f20c027f3b26db3d440e22bf2cf162) の [FibonacciSeven](../FibonacciSeven)、[FibonacciSix.zip](../FibonacciSix.zip)、[alpoge](../alpoge)、[lean](../lean) と、提供された研究ノート2本である。ここでは添付の論証を再検討して必要な式と前提を記載した。添付そのものやその中で言及された別添スクリプトがなくても読める。

- **FibonacciSeven_research.md** §§2–6 から、重複度の増幅、原始素因子、行列式の高重根、射影根の判定を採用した。
- **Fibonacci_research.md** §§1–5, 7 から、奇数項の平方、変分法での比較、平均高さとプリュッカー座標、三関数の曲線消滅と区間の量化を採用した。同稿の移動量の分母の漸近式や法 $5^a$ の微分公式は、今回の5変数の主張の前提には使わない。

| 実装 | 証明した部分 | 入力として残るもの |
|---|---|---|
| [CubicNorm.lean](CubicNorm.lean) | $\mathbb Z[\phi]$ のノルム、極での小さい評価値から零点と組立除法による高さ下界を得る部分 | 最大値原理による評価値の上界、漸近定数の比較 |
| [BarrierComparison.lean](BarrierComparison.lean) | 有限個の比較不等式から座標ごとの狭義下界 | 数論的な上界と対数関数の積分評価 |
| [OrbitThree.lean](OrbitThree.lean)・[TernaryGCD.lean](TernaryGCD.lean) | 三成分表示の同型、三移動と最大公約式の整除の同値、複数行の次数評価 | 移動の還元、原始最小多項式と商の整性 |
| [OrbitCRT.lean](OrbitCRT.lean) | 零因子のある環での平行移動、終結式を掛けた整除、次数による矛盾 | 周期ごとの終結式の付値とその総和 |
| [OrbitMinor.lean](OrbitMinor.lean) | 列の整除からの行列式の位数、異なる根が還元で合流するときの加算 | 代数的中心での局所座標、行列式の非消滅 |
| [ShortBasis.lean](ShortBasis.lean)・[OrbitTransfer.lean](OrbitTransfer.lean) | 簡約基底の先頭部分の評価、双対距離から指定した非零値を持つ短いベクトルを取得 | 基底の簡約条件と、必要な距離下界 |
| [ShiftSpan.lean](ShiftSpan.lean) | 半線形作用の全軌道で張れるベクトルを最初の有限個の反復で表す | 定数行が全反復の線形包に入ることと小行列式の高さ |

[OAI の Transference](../lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transference.lean) は直接 import する。[Alpöge 氏らの IsRed](../alpoge/rh-grh/lean/src/ReciprocityTheory/ReducedBases/LatticeReduction.lean) は定義を合わせ、Mathlib の直交化に対して必要な補題を証明した。次の形式化には [多変数ハッセ微分](../lean/OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Hasse.lean)、[階数と小行列式](../lean/OAI/NumberTheory/Transcendence/Shared/Rank.lean)、[還元前後の階数比較](../lean/OAI/NumberTheory/Transcendence/Shared/Matrix/RankMinor.lean) を利用できる。[有効部分空間定理](../alpoge/arithmetic/Arithmetic/project-11/src/Statements/EffectiveSubspace.lean) の超平面を一つ得ても、必要な次元まで独立な条件を反復できることは別途示す必要がある。

## 再検証

Python 3.10 以上の標準ライブラリで、リポジトリのルートから次を実行する。検算は有限の例に限られる。

```bash
python3 -B FibonacciEight/check_cubic_volume.py
python3 -B FibonacciEight/check_cubic_mixed.py
python3 -B FibonacciEight/check_cubic_index.py
python3 -B FibonacciEight/check_cubic_rounding.py
python3 -B FibonacciEight/check_curve.py
python3 -B FibonacciEight/check_three.py
python3 -B FibonacciEight/check_lattice.py
```

- [check_cubic_volume.py](check_cubic_volume.py) は小さい 24 例で射影の指数と共体積を分けて計算する。
- [check_cubic_mixed.py](check_cubic_mixed.py) は極を有限個にした積の展開と補間、定数と指数の計算を確認する。
- [check_cubic_index.py](check_cubic_index.py) は 13 例で局所的な補正と階数の計算を確認する。
- [check_cubic_rounding.py](check_cubic_rounding.py) は二成分の出力の単位ベクトル 132 本の持ち上げとグラフ格子 3 例、合同による判定の例を検算する。
- [check_curve.py](check_curve.py) は $\mathbb Q(\sqrt5)$ で五つの差分式、共役、偶数・奇数の二段移動、方向変数の次数と定数比較を検算する。
- [check_three.py](check_three.py) は法3の次数7以下の非零多項式 6560 本、零多項式と二行の例を扱う。
- [check_lattice.py](check_lattice.py) は六つの小さい整数核で、簡約基底の先頭部分を使う列挙と独立な全探索を比較する。

今回追加した [CubicNorm.lean](CubicNorm.lean) は Lean 4.34.1 の Init だけで実行し、5 件の定理の公理依存を確認した。

```bash
lean -DwarningAsError=true FibonacciEight/CubicNorm.lean
```

全ファイルの検証には [lean-toolchain](../lean/lean-toolchain) の 4.34.1、Mathlib は [lake-manifest.json](../lean/lake-manifest.json) の `d13f23b723b8a846827a245b89c10fc7d3f11612` を使う。対応する Mathlib のキャッシュがある場合、同じくリポジトリのルートから実行できる。

```bash
cd lean
lake env python3 ../FibonacciEight/verify_lean.py
```

同じ版の Mathlib 単体のチェックアウトでも、そこで `lake env python3 /path/to/math/FibonacciEight/verify_lean.py` と実行できる。従来の 8 ファイルの検証にはこちらを使用した。今回の追加分は上の単独のコマンドで検証した。[verify_lean.py](verify_lean.py) は OAI の Transfer と Transference のソース、続いてこのディレクトリの Lean 9 ファイルを一時ディレクトリにコンパイルする。警告をエラーとして扱い、`#print axioms` の対象 30 件（定理 29 件と線形同型 1 件）で `propext`, `Classical.choice`, `Quot.sound` 以外の公理への依存がないことを確認する。リポジトリ全体のビルドや、紙上の命題全体の検証は含まない。
