# 短い解に必要な実次数と追加の消滅条件

ここでいう短い解は [高さの章](heights.md) の $K_n$ に属する非零整数解のうち
$H(P)\le X_{\rm ht}=2^{n^2/(20eD^2)}$ のものである。合同条件はまだ課さない。
以下で $\log$ は自然対数、$\phi=(1+\sqrt5)/2$ とする。

**結論**　$D,e$ を固定し、無限に多くの $n$ で短い解があるなら

$$
 \log(e+1)>16.4D.
$$

各 $D$ についてそのような $e=e(D)$ を取れる場合、
$\liminf_{D\to\infty}\log(e(D)+1)/D\ge16.55162\ldots$ である。
[第12稿 (28)](../FibonacciTwelve/README.md) とは原点の次数と高さ上限が異なる。

## 1　実次数での積分評価

実際の $Y$ 次数が $d$ の列に移り、[第12稿 (29)](../FibonacciTwelve/README.md) の $x_i,h,b_i$ を取る。
$x_0\ge4$、$x_d\le1$、$\sum_i x_i\le d+1$ に注意する。

$$
 \kappa=3/\pi^2,\qquad A=(\log_\phi 2)/20,\qquad C=6\zeta(3),\qquad
 l=d+1,\quad t=\log l,\qquad a_i=1+\int_i^{i+1}\log s\,ds .
$$

$a_0=0$、$\sum_i a_i=lt$ である。まず高さ上限を用いずに

$$
 9(C-W_0/l)^2\le hl\left(Ct^2/\kappa+t Z\right)
 \tag{D1}
$$

を示す。ここで

$$
 w(u)=\frac1u\int_0^u\frac{\log^2(1/r)}{(1-r)^2}\,dr,\qquad
 W_i=l\int_{i/l}^{(i+1)/l}(w(u)-w(1))\,du,\qquad
 Z=\sum_{i=1}^{d-1}\frac{(d-i)W_i^2}{l^2a_i}.
$$

$w$ は非増加である。実際 $y/(1-\exp(-y))$ は $y\ge0$ で増加する。級数展開と積分から $w(1)=\pi^2/3$、$\int_0^1w=C$ を得る。

$X(s)=x_{\lfloor s\rfloor}$、$g(s,v)=\log^2(v/s)/(v-s)^2$ として

$$
 I=\int_{0<s<v<l}(X(s)-X(v))g(s,v)\,ds\,dv
   =Cx_0-\int_0^1w(u)X(lu)\,du .
$$

実際、$s=rv$ と置くと内側の $\int_0^l(X(rv)-X(v))\,dv/v$ は
$x_0\log(1/r)-\int_{rl}^l X(s)\,ds/s$ に等しい。
$\sum x_i\le l$ と $x_d\le1$ を使い、$i=0$ を分離して残りをコーシー・シュワルツで抑えると

$$
 3(C-W_0/l)\le I+\sqrt{Z\sum_i a_i b_i}.
$$

$j<i$ で $s\in(j,j+1),v\in(i,i+1)$ の単位正方形を $Q_{ji}$ とする。
$s,v$ の小数部分を交換すると、和を保ったまま差が $i-j$ の両側に対称に移る。
和を固定すると $\log(v/s)/(v-s)$ は差 $v-s>0$ とともに増える。
これは $\operatorname{arctanh}(x)/x$ の級数に $x=(v-s)/(v+s)$ を使えば分かる。従って

$$
 (i-j)\int_{Q_{ji}} g\le\int_{Q_{ji}} (v-s)g,\qquad
 \left((i-j)\int_{Q_{ji}}g\right)^2
 \le(a_i-a_j)\int_{Q_{ji}}\frac{\log^3(v/s)}{(v-s)^2}\,ds\,dv .
$$

二つ目は $\int_{Q_{ji}}\log(v/s)=a_i-a_j$ による。最後の積分を全て足すと、
$1\le v\le l,\ 0<s<v$ に領域を広げて $Ct$ 以下となる。
(29) の各行を $a_i$ 倍して足した式は

$$
 \kappa\sum_{j<i}(a_i-a_j)\frac{(x_j-x_i)_+^2}{(i-j)^2}
 \le hlt-\sum_i a_i b_i .
$$

これと単位正方形の評価より $I\le\sqrt{Ct/\kappa}\sqrt{hlt-\sum_i a_i b_i}$。
二項をまとめてもう一度コーシー・シュワルツを使うと (D1) となる。

## 2　定数の一様評価

$y=\log(1/u)$ と置く。$2\sinh(x/2)\ge x$ から
$x^2/(1-\exp(-x))^2-x^2\le2$ である。
$x\ge y$ にわたり密度 $\exp(y-x)$ で平均して $w(1)$ を引くと

$$
 0\le w(\exp(-y))-w(1)\le(1+y)^2,\qquad
 W_0/l\le (t^2+4t+5)\exp(-t).
$$

$i\ge1$ の区間上で $a_i\ge2\log 2$、$t\le a_i+y$ である。$W_i^2$ を被積分関数の二乗平均で抑え、$(d-i)/l\le1$ として

$$
 tZ\le\int_0^\infty (1+y)^4(1+y/(2\log2))\exp(-y)\,dy
 =65+261/(2\log2)<254.
$$

従って実次数の異なる列で $d\to\infty$ ならば (D1) から
$\liminf d\,h\log^2 d\ge9\kappa C$ が従う。この主張にはまだ $h$ の上限を使っていない。

短い解では $h\le A/(eD^2)$ である。(29) の $i=d$ の項から $9\kappa/d^2\le h$ なので
$d\ge9\kappa D^2/A>37$、$t>3.5$ である。(D1) と $e\ge d$ より

$$
 t^2\ge (9\kappa C/A)D^2(1-\exp(-t))(1-W_0/(lC))^2-\kappa tZ/C .
 \tag{D2}
$$

右辺の下界に $t\ge3.5$、次に $t\ge13$ を使って順に $t>13D,\ t>16.2D$ を得る。
$t\ge16$ では $t/a_i\le1+(y/t)(t/a_i)$ を 3 回代入し、残りに $a_i\ge2\log 2$ を使うと

$$
 tZ\le65+261/16+1370/16^2+8742/(16^2\cdot2\log2)<112 .
$$

ここで $65,261,1370,8742$ は順に $(1+y)^4\exp(-y)$ の 0 次から 3 次までのモーメントである。
(D2) に再度代入して $t>16.4D$ を得る。$D\to\infty$ では $t/D$ の下極限は
$\sqrt{9\kappa C/A}=16.551622\ldots$ 以上となる。[定数の検算](check_degree.py) では丸めの向きも確認できる。

## 3　短い解すべてに追加で課される原点の条件

ここだけ $m=\exp T,\ e=\lceil T^2m\rceil,\ T\ge6$ とする。十分大きな $n$ では全ての短い解が

$$
 \operatorname{ord}_0 [Y^i]P(z,f(z)+Y)\ge\left\lceil n/(10T)\right\rceil
 \qquad(0\le i\le\lfloor2m\rfloor)
$$

を満たす。零係数の次数は $+\infty$ とする。

もし反例が無限にあれば、部分列で $i\le\min(d,2m)$ かつ $x_i\le0.1/T$ である。
$x_j+j/(10Tm)$ を $0\le j\le d$ で最小にする $k$ を取ると
$k\le3m$、$x_k\le0.3/T$。$j+1\le m/4$ なら元の消滅条件から $x_j\ge4\log4/T>5/T$ なので $k$ はこの範囲の外である。
従って (29) の $k$ 行の正の和は最初の $\lfloor m/4\rfloor\ge m/5$ 項だけで $16/(45T^2m)$ 以上。
一方、引かれる和は最小性と $x_j\ge0$ により

$$
 \sum_{j>k}\frac{(x_k-x_j)_+^2}{(j-k)^2}
 \le\int_0^\infty\min\{(10Tm)^{-2},(0.3/(uT))^2\}\,du
 =0.06/(T^2m).
$$

従って $h>0.0898/(T^2m)$ となり、$h\le A/(eD^2)$ と矛盾する。

この追加条件を $w_i$ との最大値で組み込むと、新しい条件数は元の個数に高々
$(2m+1)\lceil n/(10T)\rceil$ を足したものとなる。
非増加性は保たれ、条件数を $e+1$ で割った値は十分大きい $n$ で $n/2-e^2$ 未満である。
よって [全行階数の証明 (62)](quotient.md) がそのまま使える。
元の $w_i=0$ であった $\lceil m\rceil\le i\le\lfloor2m\rfloor$ だけを数えても

$$
 \operatorname{codim}_{K_n} V(X_{\rm ht})\ge0.09 mn/T .
$$

高さ制限を外した核と短い解の空間の差には、原点での追加の消滅が含まれる。従って全ての差を $z=1$ での消滅に帰する次元評価には限界がある。
