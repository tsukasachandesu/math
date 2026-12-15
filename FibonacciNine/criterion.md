# 有限体上の一周期を使う高さ判定

**条件付き定理**　以下の条件 $\mathcal P$ が成立すれば、全項の逆数和
$S=\sum_{k\ge1}1/F_k$ は超越数である。この含意と、その対偶の定量的な形を
[Criterion.lean](Criterion.lean) で検証した。$\mathcal P$ の成立は未証明である。

[第7稿](../FibonacciSeven/README.md)の高さ判定は原点での消滅と $P(1,Y)$ の法 5 での非消滅を使う。
ここでは別の素数を使い、周期内の全点にわたって非消滅を調べる。
例えば $p=13$ のとき周期は $u=7$ である。多項式 $z-1$ は $z=1$ では消えるが
$z^7-1$ で割った余りは消えない。これは二つの非消滅条件の違いのみを示す例である。

## 1　有限計算で確かめる条件

$F_0=0$, $F_1=1$, $F_{k+2}=F_{k+1}+F_k$ とし、
$f(z)=\sum_{k\ge1}z^k/F_k$ とする。整数係数の多項式

$$
 P(z,Y)=\sum_{j=0}^e\sum_{i=0}^n c_{ij}z^iY^j,\qquad
 M(P)=\sum_{i,j}|c_{ij}|
$$

を考える。$n,e$ は次数の上限でよい。$p>5$ を素数とし、$u$ を
$p\mid F_u$ となる最小の正の整数とする。$u$ は奇数または 4 の倍数とする。

**条件 $\mathcal P$**　任意の正整数 $D,L$ に対し、上のような $p>L$ と $u$ を固定でき、
任意に大きい正整数 $r$ について、次の全条件を満たす $P,n,e$ が存在する。

$$
 \begin{gathered}
 1\le e<p,\qquad n\ge Der,\qquad M(P)\le 2^{er^2},\\
 \operatorname{ord}_0P(z,f(z))\ge 2n+1,\qquad
 P\notin(p,z^u-1).
 \end{gathered} \tag{1}
$$

最後の条件は、ある $0\le j\le e$, $0\le k<u$ について

$$
 \sum_{\substack{0\le i\le n\\ i\equiv k\bmod u}} c_{ij}\not\equiv 0\pmod p
 \tag{2}
$$

という整数の検査である。$p$ と $u$ を選んでから $r$ を大きくする順序が必須である。
特に、各 $P$ に対して後から $u>n$ となる素数を選んでも (1) の証明にならない。
Lean の定義は $D,L,r$ に 0 も許すが、正のものに限った条件と同値である。

(1) なら $e\log_2 M(P)/n^2\le D^{-2}$ である。逆に非消滅と消滅次数を固定したまま、
任意の $D,L$ で、ある固定した $p>L$ と $1\le e<p$ に対し、任意に大きい $n$ で
$e\log_2 M(P)/n^2\le 1/(4D^2)$ が実現できれば $r=\lfloor n/(De)\rfloor$ と取ればよい。
係数の最大値 $H(P)$ と $M(P)$ は $H(P)\le M(P)\le(n+1)(e+1)H(P)$ を満たす。
この高さの換算は紙上の説明である。法 5 の条件と (2) の同値性は仮定していない。

## 2　軌道上の解析的評価

[全項和の直接証明](quadratic.md)と同じ $t=(\sqrt5-1)/2$, $q=-t^2$ を使い、

$$
 a_0=1,\qquad a_{k+1}=\frac{-tq^k a_k}{1-q^{k+1}},\qquad
 A(z)=\sum_{k\ge0}a_kz^k,\qquad B(z)=\sum_{k\ge0}(-\sqrt5\,k)a_kz^k
$$

と置く。$|x|\le1$ では $B(x)=f(x)A(x)$、かつ

$$
 f(1)=S,\qquad f(qx)=f(x)-\frac{\sqrt5\,t x}{1-tx}.
 \tag{3}
$$

実際、$f(x)=\sqrt5\sum_{k\ge1}(tx)^k/(1-q^k)$ から差を取れば等比級数になる。
$B=fA$ は同じ式と $a_k$ の漸化式を用いた畳み込みである。
$A(0)=1$ なので、消滅次数は

$$
 E(z)=\sum_{i,j}c_{ij}z^iB(z)^jA(z)^{e-j}
$$

の $0$ 次から $2n$ 次までの係数がすべて零となる条件で判定できる。
Lean の orderTest はこの有限和を直接検査する。

$R=2^r$, $r\ge1$ とする。$|q|<2/5$ および $|a_{k+1}|\le |q|^k|a_k|$ により
$|a_k|\le 2^{-k(k-1)/2}$ である。
$k+2+rk+k\le k(k-1)/2+10r^2$ と $\sqrt5\,k\le2^{k+2}$ から、
$A,B$ のいずれも係数の絶対値に $R^k$ を掛けた和は $G=2^{10r^2+1}$ 以下になる。
従って $|x|\le1$ で $|E(x)| R^{2n+1}\le M(P)R^n G^e$ である。

$m\ge1$ なら $|A(q^m)-1|\le\sum_{k\ge1}(2/5)^k=2/3$ であり、
$|A(q^m)|\ge1/4$ が使える。$h=er^2$ と書くと、(1) の高さと消滅次数だけで

$$
 |P(q^m,f(q^m))|\,2^{rn}\le 2^{14h}. \tag{4}
$$

[WeightedSeries.lean](WeightedSeries.lean) は絶対収束する優級数の積と和を、
[EulerBounds.lean](EulerBounds.lean) と [OrbitValues.lean](OrbitValues.lean) は係数評価と (3) を、
[Auxiliary.lean](Auxiliary.lean) は (4) を証明する。

## 3　代数性が強制する厳密な零点

$S$ が代数的と仮定する。$K=\mathbb Q(t,S)$、$k=[K:\mathbb Q]-1$ とし、$D=4(k+15)$ と取る。
$D_0 S$ が代数的整数になる正整数 $D_0$ を一つ固定し、$p>D_0$ とする。
$K$ の整数環から標数 $p$ の剰余体への写像を一つ取る。

$m\ge1$ を固定し、$x=q^m$, $y=d f(q^m)$ において $x,y,d$ を代数的整数とする。
(3) の分母を払えば $d=D_0\prod_{i=0}^{m-1}(1-tq^i)$ とできる。
$x,y,d$ の全共役の絶対値が $2^J$ 以下となる自然数 $J$ を固定する。
$\xi=d^e P(x,f(x))$ は代数的整数である。その実絶対値は (4) から
$2^{14h+Je-rn}$ 以下、他の共役の絶対値はそれぞれ $2^{h+J(n+e)}$ 以下である。

$r>4J(k+1)$ なら

$$
 14h+Je+k(h+J(n+e))<rn.
$$

従って $\xi$ のノルムの絶対値は 1 未満となり、$\xi=0$ である。
これは任意の**固定した有限個**の $m$ について同時に成立する。
[IntegerBound.lean](IntegerBound.lean), [ForcedZero.lean](ForcedZero.lean),
[NumberModel.lean](NumberModel.lean) がその数体の計算を扱う。

## 4　有限体の二方向の補間

剰余体における $t,q$ の像を $a,z$ とする。$a^2=1-a$, $z=-a^2$ と

$$
 1-z^j=a^j(2a+1) F_j
$$

から $z$ の位数は $u$ である。$a\ne0$, $(2a+1)^2=5\ne0$ に注意する。
$u$ が奇数なら $a^u=1$ は $z^u=-1$ を、$4\mid u$ なら $z^{u/2}=1$ を導くので、
いずれも $a^u\ne1$ である。よって $1-az^i$ はどれも零ではなく、(3) を還元できる。

$$
 T_m=\sum_{i=0}^{m-1}\frac{(2a+1)az^i}{1-az^i},\qquad
 C=T_u=(2a+1)\frac{u\,a^u}{1-a^u}\ne0.
$$

実際、$(1-a^u)/(1-az^i)$ を等比和に展開して $i$ で足すと定数項だけが残る。
$z$ の位数 $u$ は $p$ と互いに素である。

$\bar S$ を $D_0S$ の像を $D_0$ で割ったものとする。
$0\le l<u$, $0\le b<p$ について $m=(b+1)u+l$ を使うと、第3節より十分大きな $r$ で

$$
 \bar P(z^l,\bar S-T_l-(b+1)C)=0.
$$

$l$ を固定すると $Y$ の相異なる $p>e$ 個の零点がある。従って $\bar P(z^l,Y)$ は零多項式である。
次に $Y$ の各係数について $z^u-1$ で割った余りを考えると、次数は $u$ 未満で
相異なる $u$ 個の零点を持つ。すべての余りが零となり (2) に反する。□

[GoodPrime.lean](GoodPrime.lean), [ResidueGrid.lean](ResidueGrid.lean),
[Reduction.lean](Reduction.lean) でこの計算を検証した。
[Criterion.lean](Criterion.lean) の algebraic_obstruction は $D,L$ を素数より先に固定することを明示している。
