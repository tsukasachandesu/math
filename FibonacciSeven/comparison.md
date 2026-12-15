# 関数の独立性と特殊値の区別

照合した版は [eb03249](https://github.com/tsukasachandesu/math/tree/eb03249ef0530d411cff2cdc61a91c3daff80bc4) である。[scope.md](scope.md) を補い、片側の級数と両側のテータ積を結ぶとき、独立性がどの変数に関するものかを明確にする。以下の紙上の結果は、リポジトリのプレプリントやその大規模な形式証明を仮定しない。

## 1　異なる極の軌道を持つ複数の関数

$0<|q|<1$ とし、$a\ne0$ に対して

$$
 H_a(z)=\sum_{m\ge0}\frac{a q^m z}{1-aq^m z},\qquad
 R_a(z)=\frac{az}{1-az},\qquad \delta=z\frac{d}{dz}
$$

と置く。級数は極を除いて局所一様に絶対収束し、$H_a(qz)=H_a(z)-R_a(z)$ である。

**命題。** $a_i/a_j\notin q^{\mathbb Z}$ $(i\ne j)$ を満たす有限個の $a_i$ について、全ての $\delta^kH_{a_i}$ $(k\ge0)$ は $\mathbb C(z)$ 上代数的独立である。

**証明。** 組 $(i,k)$ の有限集合に対する多項式関係を仮定する。これらの変数をまとめて $\mathbf X$、対応する $\delta^k R_{a_i}$ を $\mathbf R$ と書く。全次数を優先する辞書式順序で先頭単項式が最小の非零関係 $P(z,\mathbf X)$ を選び、先頭係数を 1 にする。$\delta$ が引数の $q$ 倍と可換であるから

$$
 P(qz,\mathbf X-\mathbf R(z))-P(z,\mathbf X)
$$

も関係である。先頭項が消え、その下の項しか現れないため、この差は多項式として零になる。最高斉次部 $P_D$ の係数は $z\mapsto qz$ で不変な有理関数なので定数である。これは原点でのローラン展開からも分かる。$D\ge1$ であり、次の次数を比較すると

$$
 P_{D-1}(qz,\mathbf X)-P_{D-1}(z,\mathbf X)
    =\sum_{i,k}(\partial_{X_{i,k}}P_D)(\mathbf X)\,\delta^kR_{a_i}(z).
$$

標数零なので、ある単項式の係数について
$c(qz)-c(z)=\sum b_{i,k}\delta^k R_{a_i}(z)$、$c\in\mathbb C(z)$、$b_{i,k}$ は全ては零でない定数となる。非零係数のある $i$ 一つに注目する。右辺は $a_i^{-1}q^{\mathbb Z}$ 上にちょうど一つ極を持つ。その $i$ で最大の $k$ の項が位数 $k+1$ の極を持ち、他の $i$ の極は別の軌道にあるためである。左辺はその軌道に極がないか、$c$ の極の添字の両端から少なくとも二つ極を持つ。矛盾である。□

これは [第6稿付属資料](../FibonacciSix.zip) の **sixth_literature.md** 第3節の次数降下を複数の軌道に適用したものである。一般の差分方程式と微分超越性については [Adamczewski, Dreyfus, Hardouin](https://arxiv.org/abs/1910.01874) も参照されたい。新規性の優先主張はしない。

## 2　両側積が与えるもの

今度は $t=\phi^{-1}$、$q=-t^2$ とする。$-1\notin q^{\mathbb Z}$ なので、命題は $f(z)=\sqrt5 H_t(z)$ と $f(-z)=\sqrt5 H_{-t}(z)$ およびそれらの導関数に同時に使える。

[Theta.lean](../lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/Theta.lean#L123-L158) の `H_rec` では、$P(q,X)=\prod_{m\ge0}(1-Xq^m)$ に対して $\lvert q\rvert<1$ と $P(q,X)\ne0$ が仮定されている。$X=\pm t$ では全因子が非零で $\sum_m |Xq^m|<\infty$ だから成立する。同ファイルの $H(q,X)=-X\partial_X\log P(q,X)$ は $X=az$ で上の $H_a(z)$ になる。

[Adelic comparison for tensors and Hodge filtrations の積表示](../preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L11400-L11416) の両側の積因子だけを取り出すと

$$
 -X\partial_X\log\big(P(q,X)P(q,q/X)\big)
       =H(q,X)-H(q,q/X).
$$

$X=tz$ では右辺は $H_t(z)-H_{-t}(1/z)$ である。第1節で独立性を証明した二つ目の引数は $z$ である点に注意する。$z=1$ で、この差の $\sqrt5$ 倍が

$$
 S-f(-1)=2\sum_{j\ge1}\frac1{F_{2j-1}}
$$

となる。この差の超越性は [Elsner・Shimomura・Shiokawa の序論](https://www.impan.pl/shop/en/publication/transaction/download/product/83465) にある奇数添字の結果から従う。従って $S$ が代数的なら $f(-1)$ は超越的である。関数が代数的独立でも、特定の代数的な引数での独立性は別の問題である。例えば第1節の全ての関数は $z=0$ で零になる。

## 3　適用に必要な仮定

| 対象 | 照合した仮定・結論 | この問題で必要になる追加の議論 |
|---|---|---|
| [複素数のシャニュエル予想に対応する命題](../lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L12-L16) と [5進の場合](../lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean#L235-L250) | 有限個の数と指数関数値が生成する体の超越次数を評価する。後者には指数関数の収束半径の条件がある | 無限積の対数微分値をそのような有限個の数との関係に帰着する必要がある。実数の和から5進の値への移行も自動的にはできない |
| [曲線の周期の多項式近似](../lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L66-L76) と [周期行列の論文](../preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L139-L158) | 近似定理は周期体への所属と対象の超越性をともに仮定する。論文は比較同型の行列成分の関係を扱う | この近似定理を直接 $S$ に使うと、示すべき超越性が仮定に入る。[三次までの近似](cubic.md) は行列式から直接証明した |
| [曲線の周期の部分空間定理](../lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L186-L199) | 次元、有限素点集合、各素点の独立な行、無限素点の周期係数と有限素点の代数的係数を固定してから有限個の例外部分空間を得る | $W$ とともに係数や次元が変わる入力に対する一様性が必要になる |
| [Alpöge 氏らの有効部分空間定理](../alpoge/arithmetic/Arithmetic/project-11/src/Statements/EffectiveSubspace.lean#L59-L73) | 各点の一次独立性、積の小ささ、高さの閾値を仮定し、与えた非零ベクトルを含む高さの小さい超平面を得る。[公開検証記録](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html) の対象は同プロジェクトの命題 | 個々のベクトルに対する結論を、全ての小さい解の共通零点軌道の排除に変える論証が必要になる |
| [スコーレム問題](../alpoge/arithmetic/Arithmetic/project-03/src/Statements/SkolemProblem.lean#L17-L40) | 整数係数の定係数線形漸化式から得られる列についての決定問題 | [scope.md 第4節](scope.md) により $Y$ に依存する有理関数をこの軌道上で評価した列は多項式係数の線形漸化式さえ満たさない |
| [テンソルの階数評価](../preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L432-L482) と [同時比較の論文](../preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L71-L84) | 前者は特定のテンソルの行列表示に対する誤差と整除性を用いる。後者では素数ごとの確率分布と無限素点の平均対数ノルムが現れる | 今回は一つの素数 5 の下で指定した列を復元する必要がある。[ガウス付値の証明](gauss_orbit.md) ではその列の表示を直接構成した |

全項一乗の和については [Duverney・Suzuki・Tachiya, Remark 1.1](https://arxiv.org/pdf/1908.07290#page=3) が無理性と $\mathbb Q(\sqrt5)$ への非所属を整理している。[Nguyen の部分列の結果](https://arxiv.org/abs/2009.02446) に必要な $n_{k+1}/n_k\ge c>2$ も全項では成立しない。以上の照合は関係するソースと命題を読んだもので、大規模な二つの Lean プロジェクト全体の再ビルドは行っていない。
