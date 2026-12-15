# 高さを課した部分空間の法 5 での階数

[第15稿 (78), (85)](../FibonacciFifteen/README.md) の記号を使う。ここでは第15稿 (86) の全係数空間での次元評価を、**短い解の張る部分空間上での法 5 の階数下界**に替える。比較に使う空間は、原点の追加条件を満たす核である。同時に、高さの条件だけでも $p/e$ をどれだけ小さくする必要があるかを調べる。以下は紙上の証明である。

## 1　結果

$0<\tau\le1/40$, $1\le p\le e$ とする。$n$ に対して [局所補題](local.md) の $\mathcal K(n,e;5n,p)$ に属する、高さ $X=2^{\tau n^2/e}$ 以下の整数解の有理線形包を $V_X$ とする。$b$ は第15稿 §5 の**最大の**選択を使う。$\rho_{b,k}$ は [局所補題 (88)](local.md) の剰余の次元、$s_b(P)$ は $T_bP=P(z,5^{-b}y)$ の係数の最小付値を 0 にして還元した多項式の $z=1$ での位数である。次を置く。

$$
 T=\log((e+1)/p),\qquad c=\frac{\zeta(3)\log_2\phi}{\pi^2},\qquad
 S_n=\min_{0\ne P\in \mathcal K(n,e;5n,p)\cap\mathbb Z[z,Y],\ H(P)\le X}s_b(P).
$$

$\log$ は自然対数で、空集合での最小値は $+\infty$。常に各 $\tau,e,p$ を固定して先に $n\to\infty$ とする。

**定理 2**　$\tau,e,p$ の任意の列で $\tau T^2\to\infty$ とする。$a=(\tau T^2)^{-1/2}$ とし、$0<\xi\le a/3$ は $n$ に依存しないものとする。このとき

$$
 \liminf_{n\to\infty}\frac{\rho_{b,\lceil\xi n\rceil}(V_X)}{en}
 \ge(1-o(1))\xi-\frac{384c+o(1)}{\tau T^2}. \tag{89}
$$

二つの $o(1)$ は外側の列に沿って 0 になり、$\xi$ に一様である。また

$$
 \boxed{\displaystyle\limsup_{n\to\infty}S_n/n
 \le\frac{384c+o(1)}{\tau T^2}.} \tag{90}
$$

したがって任意の $\tau$ とそれとは独立に指定した $\varepsilon>0$ に対し、$p=1$、十分大きい固定 $e$ で、十分大きい**全ての** $n$ について同一の解が高さの条件と $s_b/n<\varepsilon$ を満たす。

**定理 3**　逆に、$\tau\to0$ の列の各項で $e,p$ を固定し、無限に多くの $n$ で $V_X\ne0$ と仮定すると

$$
 \boxed{\displaystyle\liminf\tau T^2\ge288c.} \tag{91}
$$

こちらは法 5 を課す前から必要である。従って (85) の幅は、$\tau\to0$ で高々
$\frac{\tau}{50}(1+o(1))\exp(-2\sqrt{(288c-o(1))/\tau})$ となる。一方 (90) の右辺を (85) の幅で割ると、定数因子を除いて $\exp(2T)/(\tau^2 T^2)$ となる。(90) は $S_n$ の上界なので、これは両評価の差であり、(85) に対する反例を与えない。

## 2　消滅次数の選択と階数

定理 2 の外側の列で十分先を考える。$a\to0$ かつ $1/a\le T$ である。
$$
 m=\lfloor(e+1)/T^2\rfloor,\quad t=\log(m/p)=T-2\log T+o(1),
 \qquad l=\lfloor an\rfloor,\qquad W=4n+l .
$$
$e+1=p\exp(T)$ より $m>p$ である。$z$ 次数を $l$ 以下に縮めて
$$
 v_i=\min\left(1,\frac{\log^+(m/(i+1))}{t}\right),\qquad
 w_i=\lceil Wv_i\rceil,\qquad \log^+(x)=\max(0,\log x)
$$
と置く。$\operatorname{ord}_0 B_i\ge w_i$ の核を $U$ と書く。$i<p$ では $w_i=W$ だから、$z^{n-l}U\subseteq\mathcal K(n,e;5n,p)$。この乗法は高さを保ち、法 5 の剰余には単元を掛ける。

$L=5^r$ を $l/(2m)$ 以下で最大の 5 の冪とし、$R=\lceil W/L\rceil$, $D=R+m-2$ と置く。固定した外側のパラメータで $n$ を十分大きくすれば
$$
 D=O(m/a)=o(e),\qquad 5^{b+1}\le\tau pn/(e(e+1))<L.
$$
実際 $L>l/(10m)$、$m/(ae)=O(1/T)$ である。$w_i>0$ は $i<m$ のときだけなので、[補題 1](local.md) で重複度を $m$ とすれば、$U$ の余次元はちょうど $\sum_iw_i$ である。同じ補題で長方形の接触条件を満たす部分空間から
$$
 \rho_{b,k}(U)\ge(e-D+1)k\qquad(1\le k\le l/2)
$$
も従う。

$X_0=X/((5/2)(n+1)(e+1)5^{be})$ とし、$U$ の高さ $X_0$ 以下の整数点の有理線形包を $U_0$ とする。$b=O(\log n)$ なので $\log_2 X_0=\tau n^2/e-O_e(\log n)$。
[第12稿 (25)](../FibonacciTwelve/README.md) を次数 $l$ で使い、今求めた余次元を引くと
$$
 \limsup_{n\to\infty}\frac{\dim U-\dim U_0}{en}
 \le \frac{(4+a)^3\log_2\phi}{\tau\pi^2}
    \sum_{i<j}\frac{(v_i-v_j)^3}{(j-i)^2}. \tag{92}
$$
ここで $l/n\to a>0$ は $n$ に関する極限での関係である。

和を $x=i+1$, $y=j+1$ に移す。$x<p$ の寄与は
$$
 \le \frac p{t^3}\sum_{y>p}\frac{\log^3(y/p)}{(y-p)^2}=O(t^{-3}).
$$
$y\le2p$ では $\log(y/p)\le(y-p)/p$ を使い、残りは $2^up<y\le2^{u+1}p$ ごとに足せば定数は $p$ に依存しない。$p\le x<m$ の寄与は
$$
 \le \frac1{t^3}\sum_{x=p}^{m-1}\sum_{j\ge1}\frac{\log^3(1+j/x)}{j^2}
 =\frac{6\zeta(3)+o(1)}{t^2}.
$$
実際、内側の和に $x$ を掛けるとリーマン和で $\int_0^\infty\log^3(1+u)\,du/u^2=6\zeta(3)$ に収束する。積分値は $s=\log(1+u)$ として $e^s/(e^s-1)^2=\sum_{j\ge1}j e^{-js}$ を積分して得る。リーマン和の尾は十分遠方で単調減少する可積分関数により一様に制御できる。$\sum_{x=p}^{m-1}1/x=t+O(1)$ で、小さい $x$ の固定個の寄与は $O(1)$ である。$t/T\to1$ なので (92) の右辺は $(384c+o(1))/(\tau T^2)$ 以下となる。

飽和格子の還元は包含と次元を保つので、射影後の次元差は $\dim U-\dim U_0$ 以下である。$z^{n-l}U_0\subseteq V_X$ と合わせて (89) を得る。さらに、任意の固定した $\epsilon>0$ に対し $\xi=(384c+\epsilon)/(\tau T^2)$ とすれば、十分先で $\xi<a/3$ かつ $\rho_{b,\lceil\xi n\rceil}(U_0)>0$ である。ここは $V_X$ まで広げる前の空間で正であることが重要である。

$U_0$ の基底を高さ $X_0$ 以下の整数点 $P_i$ から選ぶ。射影が非零の格子点を $5^{be}T_bP_i$ の有理線形結合で表し、各係数から 5 の整数倍を引いて絶対値を $5/2$ 以下にする。これで剰余を保った整数点になり、$T_b^{-1}$ で戻すと高さは $(5/2)(n+1)(e+1)5^{be}X_0=X$ 以下である。最後に $z^{n-l}$ を掛ければ $s_b<\lceil\xi n\rceil$。これで (90) が従う。□

## 3　高さから強制される重複度の制約

定理 3 を証明する。各 $\tau,e,p$ で非零整数解の無限列から $Y$ の実次数 $d$ が一定の部分列を選ぶ。$d\ge p$ である。実際 $d<p$ なら $B_d(P)$ は次数 $n$ 以下の非零多項式で矛盾する。さらに [第15稿 (72)](../FibonacciFifteen/README.md) と同様に極限 $x_i=\lim\operatorname{ord}_0 B_i(P)/n$ と $h=\lim n^{-2}\log_\phi H(P)$ を取る。$\kappa=3/\pi^2$ とすれば
$$
 x_j\ge5\ (j<p),\quad x_d\le1,\quad
 0\le h\le\frac{\tau}{e\log_2\phi}.
$$
(72) の $i=d$ の行から $h\ge16\kappa p/d^2$ なので、外側の列では $d/p\to\infty$。全行を足した場合と $i\ge p$ だけを足した場合はそれぞれ
$$
 \sum_{i<d}(x_i-1)_+^2\le d(d+1)h,\qquad
 \kappa\sum_{i=p}^d\sum_{j=0}^{p-1}
 \frac{(x_j-x_i)_+^2}{(i-j)^2}\le(d+1)h=o(1). \tag{93}
$$
従って任意の固定した $C>1$ について
$$
 \sum_{i=p}^{\lfloor Cp\rfloor}(5-x_i)_+^2=o(p).
$$
実際、二重和の内側の $p$ 個の分母は $(Cp)^2$ 以下である。

$L=d+2$, $Z(s)=x_{\lfloor s\rfloor-1}$ ($1\le s<L$) とする。(72) の各行に $a_i=\log^+((i+1)/p)$ を掛けて足し、非負の項を落とすと
$$
 (d+1)h\log((d+1)/p)
 \ge\kappa\sum_{0\le j<i\le d}
 \frac{(a_i-a_j)(x_j-x_i)_+^2}{(i-j)^2}.
$$
$1+\eta<R_0$, $A>2+2/\eta$ を固定する。右辺は
$$
 (1-O_\eta(A^{-1}))\kappa
 \int_{1+\eta}^{R_0}\frac{\log R}{(R-1)^2}
 \int_{Ap}^{L/R}(Z(s)-Z(Rs))_+^2\frac{ds}{s}\,dR
$$
以上である。$v=Rs$ とすると核は $\log(v/s)/(v-s)^2$。領域内で $v-s\ge\eta s$ だから、各単位正方形で左下端の値との相対差は $O_\eta(A^{-1})$ 以下である。対象の正方形では $a_i-a_j=\log((i+1)/(j+1))$ であり、境界で切った正方形の寄与も非負である。

差を二乗前に積分すると
$$
 \int_{Ap}^{ARp} Z(s)\frac{ds}{s}
 -\int_{L/R}^L Z(s)\frac{ds}{s}\ge 4\log R-o(1)
$$
を得る。最初の区間では (93) の直後の評価を $C>AR_0$ で用い、後の区間では (93) の第一式と $dh=o(1)$ を用いる。コーシー・シュワルツの不等式により誤差は固定した範囲の $R$ について一様である。再び同じ不等式で二乗積分に戻し、積分区間の対数長が $\log(L/p)$ 以下であることを使う。外側の列で下極限を取り、$A\to\infty$, $\eta\downarrow0$, $R_0\to\infty$ として
$$
 \liminf (d+1)h\log^2((d+1)/p)
 \ge16\kappa\int_1^\infty\frac{\log^3R}{(R-1)^2}\,dR
 =96\kappa\zeta(3).
$$
$\log((d+1)/p)\le T$ と $d\le e$ を使えば (91) を得る。□

この下界は $p$ を増やして幅を広げる方法への制約である。各 $\tau$ に応じて固定した小さい $p/e$ を取ること自体を排除するものではない。
