# 全項逆数和が $\mathbb Q(\sqrt5)$ に属さないことの直接証明

$F_0=0$, $F_1=1$, $F_{n+2}=F_{n+1}+F_n$ とする。

**定理**　級数 $S=\sum_{n\ge1}1/F_n$ は収束し、任意の $a,b\in\mathbb Q$ について
$S\ne a+b\sqrt5$ である。特に $S$ は無理数である。

これは既知の結論である。文献については[第8稿の曲線の章](../FibonacciEight/curve.md)の冒頭を参照されたい。ここでは補助多項式の存在を仮定せず、二つの実埋め込みで同じ漸化式を追う。定理までの計算は Lean で検証した。

$q$ 対数を $q$ 指数関数の対数微分として扱う Bézivin の方法については
[Zudilin (2016), p. 2](https://doi.org/10.1007/s40993-016-0042-x) に解説がある。
以下では $q$ とその共役の両方について必要な評価を直接示す。

## 1　積の対数微分を係数の式にする

[第7稿](../FibonacciSeven/lower.md)と同じく

$$
 \phi=\frac{1+\sqrt5}{2},\qquad \psi=\frac{1-\sqrt5}{2},\qquad
 t=-\psi=\phi^{-1},\qquad q=-t^2
$$

と置く。$0<t<1$, $t^2=1-t$, $|q|<2/5$ である。
[OAI の Theta.lean](../lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/Theta.lean) の
$P(q,x)=\prod_{m\ge0}(1-xq^m)$ に対する `P_rec` と `H_rec` から着想を得た。
$A(z)=P(q,tz)$ とすれば $A(z)=(1-tz)A(qz)$ であり、原点の近くで

$$
 -\sqrt5\,z\frac{A'(z)}{A(z)}
 =\sqrt5\sum_{m\ge0}\frac{tq^mz}{1-tq^mz}
 =\sum_{k\ge1}\frac{z^k}{F_k}.
$$

Lean の証明では無限積やその微分を必要としない。次の漸化式から始める。

$$
 a_0=1,\quad (1-q^{n+1})a_{n+1}=-tq^na_n,
 \qquad c_n=\frac{t^{n+1}}{1-q^{n+1}}.                                      \tag{1}
$$

$a_n$ は全て非零である。ビネの公式で $\sqrt5 c_n=1/F_{n+1}$ を得る。
$1-q^{n+1}\ge 1-|q|=t$ より $0<c_n\le t^n$ かつ

$$
 |a_{n+1}|\le |q|^n |a_n|.
$$

従って両級数は絶対収束する。

$d_n=\sum_{k=0}^n a_k c_{n-k}$ と置き、$d_{-1}=0$ と約束する。
$1-q^{n+1}=(1-q^k)+q^k(1-q^{n+1-k})$ を使うと

$$
\begin{aligned}
 (1-q^{n+1})d_n
 &= -t\sum_{k=0}^{n-1}q^ka_k c_{n-1-k}
       +\sum_{k=0}^n q^ka_k t^{n+1-k}\\
 &=tq^n(a_n-d_{n-1}).
\end{aligned}
$$

二つ目の等号では $k<n$ に対して $t^{n-k}=(1-q^{n-k})c_{n-1-k}$ を使った。
(1) との比較で $d_n=-(n+1)a_{n+1}$ が帰納的に従う。コーシー積を取って

$$
 \boxed{\quad\sum_{n\ge0}(S+\sqrt5\,n)a_n=0.\quad}                         \tag{2}
$$

これは $F_1=F_2=1$ の両項を含む恒等式である。
[LogDerivative.lean](LogDerivative.lean) の `convolution`, `hasSum_relation` が一般の実数 $t,q$ に対する係数計算を、
[Reciprocal.lean](Reciprocal.lean) の `reciprocal_summable`, `term_sum` がこの特殊化を扱う。

## 2　二つの実埋め込み

$\theta_n=(S+\sqrt5\,n)a_n$, $X_n=(\theta_0+\dots+\theta_n)/a_n$ と置く。
$n\ge1$ で $|\theta_{n+1}|\le(4/5)|\theta_n|$ である。(2) の残りの和を使えば、全ての $n\ge0$ で

$$
 |X_n|\le5\frac{|\theta_{n+1}|}{|a_n|}
         \le 5(S+\sqrt5(n+1))|q|^n.                                         \tag{3}
$$

一方、$a_n/a_{n+1}=-t-\phi(-\phi^2)^n$ から

$$
 X_0=S,\qquad X_{n+1}=(-t-\phi(-\phi^2)^n)X_n+S+\sqrt5(n+1).                \tag{4}
$$

$S=a+b\sqrt5$ と仮定し、$s=a-b\sqrt5$ と置く。(4) の共役を取ると

$$
 Y_0=s,\qquad Y_{n+1}=(\phi+tq^n)Y_n+s-\sqrt5(n+1).                           \tag{5}
$$

ここで共役を取ったのは有限個の演算で書いた (4) だけである。
$|\phi+tq^n|\le\phi+t=\sqrt5\le9/4$ と $n+1\le (9/4)^{n+1}$ を用いると、(5) より帰納的に

$$
 |Y_n|\le (|s|+\sqrt5)(n+1)(9/4)^n.                                         \tag{6}
$$

## 3　整数のノルム

正整数 $d$ を $a,b$ の共通分母とする。[Alpöge 氏らの Unipotent.lean](../alpoge/rh-grh/lean/src/ReciprocityTheory/SemistableReduction/Unipotent.lean)
の `unipotent_holds` には、非零の代数的整数なら絶対値が 1 以上の共役を持つという議論がある。
ここでは片方の上界 (6) が増加するので、二つの絶対値の積を使う。

$\phi^2=\phi+1$, $\psi^2=\psi+1$ だから、(4), (5) から

$$
 (dX_n,dY_n)=(u_n+v_n\phi,\ u_n+v_n\psi),\qquad u_n,v_n\in\mathbb Z.
$$

従って $d^2X_nY_n=u_n^2+u_nv_n-v_n^2$ は整数である。
(3), (6) によれば

$$
 |d^2 X_n Y_n|\le 5d^2(S+\sqrt5)(|s|+\sqrt5)(n+1)^2
      \left(\frac94|q|\right)^n\longrightarrow0.
$$

実際、$(9/4)|q|<9/10$ である。十分大きな全ての $n$ でこの整数は零となり、$X_n=0$ となる。
(4) に代入すれば $S+\sqrt5(n+1)=0$ となり、正値性に反する。□

[QuadraticLattice.lean](QuadraticLattice.lean) の `Pair.small`, `XY_pair` と
[Exclusion.lean](Exclusion.lean) の `eventually_small`, `not_in_quadratic_field` および
`irrational_reciprocal_fibonacci` がこの結論までを検証する。

## 4　超越性への適用範囲

$S$ の別の共役 $s'$ が $\sqrt5$ を固定する埋め込みで現れると、対応する (4) の解は

$$
 X_n+\frac{s'-S}{a_n}\sum_{j=0}^{n}a_j
$$

となる。$\sum_{j\ge0}a_j=A(1)\ne0$ である一方、(1) から $|a_n|=t^{n^2}/\prod_{j=1}^n(1-q^j)$ である。
いずれの積も各因子が正で、1 との差の絶対値の和が有限である。従って $s'\ne S$ なら、この解の絶対値は $\phi^{n^2}$ と同じオーダーで増加する。
(3) と (6) を使ったノルムの上界だけでは一般の代数次数を扱えない。この節の漸近的な説明は紙上の議論である。
