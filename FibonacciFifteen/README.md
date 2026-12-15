# 第15稿　指数の定数と法5の条件

> [第13稿の別稿](../FibonacciThirteen/position.md) と [第14稿](../FibonacciFourteen/README.md) の式番号を用いる。§5 の (85) の同時成立に関する続きは [第16稿](../FibonacciSixteen/README.md)。

2026年12月16日　研究ノート・未査読

参照する版は [tsukasachandesu/math の 61a6b82](https://github.com/tsukasachandesu/math/tree/61a6b826aa94bc9518218c30bc9f47d88e90db4b)。第12稿 (25), (29)、第13稿 (50)、第14稿 (58)–(69) の記号を必要な箇所で再掲する。結果は紙上のものである。

**結論。** 法5の条件を維持したときの指数の定数を第14稿より小さくできる。さらに、複数のハッセ微分を同時に使って法5の条件を復元できる範囲を広げる。一方、法5の条件を外した問題については定数が零に近づく速さを上下から同じオーダーで決定できる。法5の条件を維持した場合の極限が零かどうか、及び全項逆数和の超越性は依然として未証明である。

## 1　何の極限を求めているか

$F_1=F_2=1$, $F_{k+2}=F_{k+1}+F_k$, $f(z)=\sum_{k\ge1}z^k/F_k$, $\phi=(1+\sqrt5)/2$, $t=1/\phi$, $q=-t^2$ と置く。$n,e$ は正整数。$H(P)$ は係数の絶対値の最大値、$\|P\|_1$ はその総和。添字なしの対数は自然対数とする。
$$
\begin{aligned}
 \Lambda_{n,e}&=\{P\in\mathbb Z[z,Y]:\deg_z P\le n,\ \deg_Y P\le e,\ 
 \operatorname{ord}_0P(z,f(z))\ge4n+1\},\\
 m_e(n)&=\min\{H(P): P\in\Lambda_{n,e},\ 5\nmid P(1,0)\},\\
 m_e^\circ(n)&=\min\{H(P):0\ne P\in\Lambda_{n,e}\},\\
 \gamma_{4,e}&=\liminf_{n\to\infty}\frac{e\log_2 m_e(n)}{n^2},\qquad
 \gamma_4=\inf_e\gamma_{4,e}=\lim_{e\to\infty}\gamma_{4,e}.
\end{aligned}
$$
空集合の最小値は $+\infty$ とする。$\gamma^\circ_{4,e}$ は $m_e^\circ$ を用いる。最後の極限は第14稿 §5 の冪を取る議論による。

本稿の結果をまとめると、$c= \zeta(3)\log_2\phi/\pi^2$ として
$$
\boxed{
162c\ \le\ \liminf_{e\to\infty}\gamma^\circ_{4,e}(\log e)^2
\ \le\ \limsup_{e\to\infty}\gamma^\circ_{4,e}(\log e)^2
\ \le\ 384c,} \tag{70}
$$
$$
\boxed{\gamma_4<331,\qquad
 \limsup_{e\to\infty}\limsup_{n\to\infty}
 \frac{e\log_2 m_e(n)}{n^2}<596.} \tag{71}
$$
(70) の両端は約 $13.698$ と $32.469$ である。左端の下界は $\gamma_{4,e}$ にも及ぶ。従って第14稿 (69) で仮に対数の冪を指定するなら $\alpha>2$ は不可能、$\alpha=2$ のときは $C\ge162c$ が必要である。

## 2　法5を外したときの速さ

$B_i(P)=[Y^i]P(z,f(z)+Y)$、$\kappa=3/\pi^2$ と書く。実際の $Y$ 次数 $d$ を固定した部分列で $x_i=\lim\operatorname{ord}_0 B_i/n$, $h=\lim n^{-2}\log_\phi H(P)$ を取る。[第7稿 lower.md §1](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciSeven/lower.md) と第12稿 (29) は
$$
 \sum x_i\le d+1,\quad x_0\ge4,\quad x_d\le1,\qquad
 \kappa\left(\sum_{j<i}\frac{(x_j-x_i)_+^2}{(i-j)^2}
 -\sum_{j>i}\frac{(x_i-x_j)_+^2}{(j-i)^2}\right)
 +\frac{(x_i-1)_+^2}{d-i}\le h
 \tag{72}
$$
を与える。$i=d$ で最後の分数は0とする。$u_+=\max(u,0)$ である。

**下界。** 各 $e$ で下極限を実現する $n$ の部分列を選ぶ。$(\log e)^2 e h$ が有界な部分列だけ考えればよい。(72) で $i=d$ として $h\ge9\kappa/d^2$、ゆえに $d\to\infty$。全行を足し、別に $i\ge1$ の行を足すと
$$
 \sum_{i<d}(x_i-1)_+^2\le d(d+1)h,\qquad
 \kappa\sum_{i=1}^d\frac{(x_0-x_i)_+^2}{i^2}\le dh .
$$
従って $\sum_i(x_i-1)_+=o(d)$ で、固定した各 $i$ について $x_i\ge4-o(1)$。第13稿 (50) の証明をこのまま使える。計算を短く再掲する。

(72) の行に $\log(i+1)$ を掛けて足す。$L=d+2$, $X(s)=x_{\lfloor s\rfloor-1}$ ($1\le s<L$) とする。$1+\eta<R_0$ と $A>2+1/\eta$ を固定する。左辺の対の和は
$$
 (1-O_\eta(1/A))\kappa\int_{1+\eta}^{R_0}
 \frac{\log R}{(R-1)^2}\int_A^{L/R}(X(s)-X(Rs))_+^2\,\frac{ds}{s}\,dR
$$
以上である。$v=Rs$ とすると核は $\log(v/s)/(v-s)^2$ で、各単位正方形で左端との差が相対 $O_\eta(1/A)$ だからである。内側で二乗の前の差を積分すると、区間の端で
$$
 \int_A^{AR}X(s)\frac{ds}{s}-\int_{L/R}^L X(s)\frac{ds}{s}\ge3\log R-o(1)
$$
となる。コーシー・シュワルツの不等式を用い、右辺の上限 $(d+1)h\log L$ と比較し、先に $d\to\infty$、次に $A\to\infty,\eta\downarrow0,R_0\to\infty$ とすれば
$$
 \liminf dh(\log d)^2\ge9\kappa\int_1^\infty\frac{\log^3 R}{(R-1)^2}\,dR
 =54\kappa\zeta(3).
$$
$d\le e$ と対数の底の変換で (70) の下界を得る。

**上界。** $T=\log(e+1)$ とし $v_i=4(1-\log(i+1)/T)$, $w_i=\lceil nv_i\rceil+1$ と取る。$N=(e+1)(n+1)$ とする。第12稿 (25) で $\operatorname{ord}_0B_i\ge w_i$ を課し、高さ $X$ 以下の解の有理線形包の次元を $d_X$ とすると
$$
 (N-d_X)\log_\phi X\le\left(\sum_iw_i\right)\log_\phi X+
 \frac1{\pi^2}\sum_{i<j}\frac{(w_i-w_j)^3}{(j-i)^2}+o_e(n^3).
$$
従って $\sum v_i<e+1$ なら
$$
 \limsup_{n\to\infty}\frac{e\log_2 m_e^\circ(n)}{n^2}
 \le\frac{e\log_2\phi}{e+1-\sum v_i}\,E(v),\qquad
 E(v)=\frac1{\pi^2}\sum_{i<j}\frac{(v_i-v_j)_+^3}{(j-i)^2}. \tag{73}
$$
実際、右辺より任意に大きい定数を取れば $d_X>0$ になる。$\sum v_i=O(e/T)$。$x=i+1$ とすると
$$
 \sum_{k\ge1}\frac{\log^3(1+k/x)}{k^2}
 =\frac1x\left(\int_0^\infty\frac{\log^3(1+y)}{y^2}\,dy+o(1)\right).
$$
積分値は $6\zeta(3)$ である。正の尾を加えたこの評価を $x$ について足すと $E(v)\le (384\zeta(3)/\pi^2+o(1))/T^2$。これで (70) を得る。

**重みだけを最適化する方法の限界。** (73) の右辺について、$v_0=4$, $v_i\ge0$, $\sum v_i<e+1$ を満たす全ての重みで下限を取っても、$(\log e)^2$ を掛けた極限は $384c$ である。これは (73) の最適化に関する結論で、実際の最小高さの極限値の主張ではない。

実際、$e\ge4$ として、$v_i$ は4で切ってよい。境界 $\sum v_i=e+1$ では $E(v)>0$ なので最小点がある。$\lambda=E(v)/(e+1-\sum v_i)$ とすると最小点は $E(v)+\lambda\sum v_i$ を最小にする。$A_i=-\partial_iE$ とし、$i>0$ では $v_i>0$ なら $A_i=\lambda$、$v_i=0$ なら $A_i\le\lambda$。$v_i<v_{i+1}$ なら (72) の括弧の形で各項を比較して $A_i>A_{i+1}$ となる。$j=0$ の項で厳密になるので矛盾する。従って最小点は非増加である。

$K=e+1$, $s=\sum v_i/K$ とする。上界から $E(v)=o(1)$ であり、
$$
 \sum_{i<j}|v_i-v_j|^3\le\pi^2 K^2 E(v)
$$
より $\sum_i|v_i-s|=o(K)$。また各固定 $i$ では $v_i\to4$。$s$ が $s_*\in[0,1]$ に収束する部分列で、下界の積分比較を核 $1/(v-s')^2$（変数 $s',v$）と差の三乗に適用する。両端の差は $(4-s_*)\log R+o(1)$。ヘルダーの不等式で
$$
 \liminf E(v)(\log e)^2\ge \frac{6\zeta(3)}{\pi^2}(4-s_*)^3 .
$$
$s_*=1$ は (73) の右辺の最小値に対する既得の上界と両立しない。$0\le s_*<1$ では $(4-s_*)^3/(1-s_*)\ge64$ であり、主張が従う。

## 3　法5の条件付きでの定数を小さくする

ここでは $e=4$ の列をまず作る。以下の定数の検証は付属の check_fibonacci_fifteen.py にも収めた。

### 3.1　入力次数の制限を全ての分母に反映する

一時的に $z$ 次数を $n_0$、必要な消滅次数を $W$ とする。$W>n_0+1$, $W=O_e(n_0)$ とし、行列
$$
 A_{k,(i,j)}=[z^k]z^if^j,\quad 0\le k<W,\quad 0\le i\le n_0,\quad 0\le j\le e
$$
の行が一次独立とする。$a=W-n_0-1$ とおく。$\Lambda=\ker A\cap\mathbb Z^{(n_0+1)(e+1)}$ に対して
$$
\boxed{\displaystyle
 \log_\phi\operatorname{covol}\Lambda\le
 \frac1{\pi^2}\sum_{j=1}^e
 \frac{W^3-(W-(e-j+1)(n_0+1))_+^3}{j^2}
 -\frac{(e+1)a^3}{3e^2}+o_e(n_0^3).} \tag{74}
$$

**有限素点の証明。** 第14稿 (62) と同様、$\operatorname{covol}\Lambda=\sqrt{\det(AA^{\mathsf T})}/\operatorname{covol}(A\mathbb Z^N)$ を使う。ここでの $N=(n_0+1)(e+1)$。素数 $\ell\ne2,5$ の初出添字を $u$、$h_\ell=v_\ell(F_u)$ とする。$u>4(e+1)\sqrt W$ のときは $W$ 次未満で $v_\ell([z^k]z^if^j)\ge-h_\ell\min(j,\lfloor k/u\rfloor)$。実際、分母に $\ell$ を含む因子は少なくとも $u$ 次を使い、各因子の付値損失は高々 $h_\ell$ である。

任意の最大サイズの小行列式の展開の各項で、第 $r$ 層、すなわち $j\ge r$ かつ $k\ge ru$ の対応は
$$
 \min((W-ru)_+,(e-r+1)(n_0+1))
$$
本以下である。同じ行も同じ列も二度は使えないためである。これを $1\le r\le e$ で足す。第12稿 §3 の初出添字の集計
$\sum_u\varphi(u)(H-ru)_+=H^3/(\pi^2r^2)+O_e(W^2\log W)$
を二回使うと、(74) の和が得られる。$\varphi$ はオイラー関数。小さい $u$ と例外素数の寄与は同節通り $o_e(n_0^3)$。ここで行列の像の共体積は最大小行列式の有理数としての最大公約数の絶対値である。

### 3.2　実素点で極ごとの階数を数える

$\delta_v=tq^v$ とおく。$k>n_0$ の行と $j\ge1$ の列に対し
$$
 [z^{k-i}]f^j=\sum_{v\ge0}\delta_v^{\,k-i}p_{v,j}(k-i),\qquad
 \deg p_{v,j}\le j-1 .
$$
多項式の係数は $O_e((v+1)^e)$。実際、$f=\sqrt5\sum_{v\ge0}\delta_v z/(1-\delta_v z)$ の極 $z=1/\delta_v$ で局所変数 $x=1-\delta_v z$ を使うと、$f-\sqrt5/x$ は $|x|\le1/10$ で $O(v+1)$。先行する $v$ 項は各々有界、後続項は幾何級数で抑えられる。主部を取り、$|z|=\phi^{2M}$ 上の積分を $M\to\infty$ とすれば、$k-i>0$ より外周の寄与は消える。これが上の式を与える。

従ってこの $a$ 行の行列は、行側が $\delta_v^{k-n_0}(k-n_0)^b$、列側が $\delta_v^{n_0-i}$ と $O_e((v+1)^e(n_0+1)^e)$ の積である階数1の行列の和になる。$0\le b<e$ であり、極一つにつき高々 $e$ 本である。$j=0$ 列はこの部分で零。コーシー・ビネの公式で $a$ 次小行列式を展開すると、異なる組 $(v,b)$ を $a$ 本使う。$v$ を小さい順に並べたものを $v_r$ ($1\le r\le a$) とする。

$2v_r+1\ge2\lfloor(r-1)/e\rfloor+1$。一方、行の $k-n_0$ は $1,\ldots,a$、列の $n_0-i$ は一つの値につき高々 $e$ 回現れる。並べ替え不等式により、各展開項の $\phi$ の負の指数の大きさは少なくとも
$$
 \sum_{r=1}^a(2\lfloor(r-1)/e\rfloor+1)
 \left(a-r+1+\left\lfloor\frac{a-r}{e}\right\rfloor\right)
 =\frac{(e+1)a^3}{3e^2}+O_e(n_0^2).
$$
無限和は各組で $\phi^{-(2v_r+1)}$ を一因子ずつ残して評価する。行側の $k-n_0$ を一つずつ減らしても、下界の主項は変わらない。残した因子に $(v_r+1)^e$ を掛けた和は収束し、置換の数などの対数は $O_e(n_0\log n_0)$。残りの行の各成分は $O_e(1)$ なのでラプラス展開とコーシー・ビネの公式により $\log_\phi\sqrt{\det(AA^{\mathsf T})}$ に (74) の負の項が得られる。□

### 3.3　短い解の次元と5進単元

$L=5^s$, $0<\theta\le1/20$, $m=\lfloor\theta L\rfloor$, $n_0=L+m-1$, $W=5L$, $e=4$ とする。ここでは $\theta$ を固定して $L$ を十分大きくする。この節での $m$ は整数であり最小高さの記号 $m_e(n)$ とは別である。

$Z_L=5^sf\bmod z^{5L}$ は $v_5(F_a)=v_5(a)$ より5進整係数で、法5での先頭次数は $L$。従って $z^i Z_L^j$ ($0\le i<L,\ 0\le j<5$) は先頭次数が順に異なり $\mathbb Z_{(5)}[z]/(z^{5L})$ の基底となる。行列 $A$ の階数は $5L$、核の階数は $5m$。$z^L$ をこの基底で展開し、第14稿補題5のように引き算すると、核に属する整数係数多項式 $P_0$ で
$$
 \deg_z P_0\le L,\qquad U_0=P_0(z,5^{-s}y)\in\mathbb Z[z,y],
 \qquad U_0(z,0)\equiv c_0 z^L\bmod5,\quad 5\nmid c_0
$$
が得られる。実際、基底展開における $j=0$ の係数は法5で全て零であり、5と素な分母だけを払えばよい。

$T_sP=P(z,5^{-s}y)$ とし、核の有理部分空間 $V$ から $T_sV$ の整数点を取り、$y=0$ を代入して法 $(5,(z-1)^m)$ で還元する。像の次元を $r(V)$ と書く。$z^aP_0$ ($0\le a<m$) により全核では $r=m$ である。第14稿 (64) の飽和の議論により、全核での余次元が $m$ 未満の部分空間上でも $r>0$ となる。

ここで逐次最小値の最初の部分を見積もる。最大ノルムの第 $j$ 逐次最小値を $\lambda_j$ とし、
$$
 g(x)=\frac3{\pi^2}\left((5-x)^2-\frac{49}{36}x^2\right).
$$
$1\le j\le4m$ について一様に
$$
 L^{-2}\log_\phi\lambda_j\ge g((5m-j)/L)-o(1). \tag{75}
$$
実際、第7稿 lower.md §1 の移動行列式により、非零解の実次数 $d$ は
$\sum_{i=0}^d\operatorname{ord}_0 B_i\le(d+1)(n_0+d^2)$ を満たす。$d\le3$ は不可能であり、$d=4$ で $\operatorname{ord}_0 B_1\le5m+75$。従って $B_1$ の $0$ 次から $5m+75$ 次までの係数を取る写像は有理核上で単射。独立な $j$ 本の解の少なくとも一つは $\operatorname{ord}_0 B_1\le5m+76-j$ を満たす。(72) を $i=1$ で用い、すべての次数を $L$ で規格化すると、$x_0\ge5$, $x_1\le(5m-j)/L+o(1)$ となる。負の和は絶対値で高々 $(1+1/4+1/9)x_1^2$、$g$ はここで減少する。非負の実素点の項は捨ててよい。一様性が破れるなら違反する $j=j(L)$ の比 $j/L$ と規格化した各次数が収束する部分列を取り、同じ議論で矛盾する。これで (75) を得る。

次の二定数を定める。
$$
\begin{aligned}
 C(\theta)&=\frac1{\pi^2}\sum_{j=1}^4
  \frac{125-(5-(5-j)(1+\theta))_+^3}{j^2}
  -\frac5{48}(4-\theta)^3,\\
 D(\theta)&=\frac{C(\theta)-\int_\theta^{5\theta}g(x)\,dx}{\theta}.
\end{aligned}
$$
最大ノルムの逐次最小値はユークリッドノルムのもの以下であり、単位球の体積の対数は $O(L\log L)$ である。ミンコフスキーの第二定理と (74) から $\sum_j\log_\phi\lambda_j\le C(\theta)L^3+o(L^3)$。先頭 $4m$ 本に (75) を適用し、残り $m$ 本を全て $\lambda_{4m+1}$ で下から抑えると
$$
 \log_\phi\lambda_{4m+1}\le(D(\theta)+o(1))L^2.
$$
ここで (75) のリーマン和の積分区間は $[\theta,5\theta]$ である。高さ $\lambda_{4m+1}$ 以下の点の有理線形包は余次元が高々 $m-1$。従って $r>0$。第14稿 §4 の丸めで
$$
 U=T_sP\in\mathbb Z[z,y],\quad \log_\phi H(P)\le(D(\theta)+o(1))L^2,
 \qquad a_0=\operatorname{ord}_{z=1}\overline{U(z,0)}<m \tag{76}
$$
を得る。丸めによる倍率は高々 $(5/2)N5^{4s}$ である。

### 3.4　補間では定数項だけを読む

$J=m$, $x_i=q^i-1$ ($0\le i<J$), $D_J(z)=\prod_{i<J}(1-tq^iz)$, $T_i(z)=f(z)-f(q^iz)$。この $T_i(z)$ は有理関数で、直前の変数変換 $T_sP$ と区別する。
$$
 \mathcal F(X)=P(z(1+X),Y+f(z(1+X))-f(z)).
$$
$k\ge1$ について $\binom ak=(a/k)\binom{a-1}{k-1}$ と $v_5(F_a)=v_5(a)$ により
$$
 v_5\big([X^kz^a](f(z(1+X))-f(z))\big)\ge-v_5(k).
$$
$P(z,Y)=U(z,5^sY)$ なので $0\le k<L$ で $[X^k]\mathcal F$ は5進整係数、還元は $z^k\partial_z^{[k]}U(z,0)$ の還元である。$\partial^{[k]}$ はハッセ微分を表す。$k\ge L$ でも各係数の付値は $-4\log_5 k$ 以上である。

$\ell_i$ を節点 $x_i$ のラグランジュ基底多項式の $X^{a_0}$ 係数とする。$k\ge J$ で $\sum_i\ell_i x_i^k$ の付値は $(k-a_0)/2$ 以上。これは $X^k$ を $\prod(X-x_i)$ で割った余りの対応する係数が節点の次数 $k-a_0$ の整係数斉次式となり、$v_5(x_i)\ge1/2$ であるためである。従って $J\le k<L$ で誤差の付値は $1/2$ 以上、$k\ge L$ でも一様に $(k-a_0)/2-4\log_5 k\ge1/2$ である。$\pi_5=\sqrt5$ として
$$
 D_J^4\sum_{i<J}\ell_i P(q^iz,Y-T_i(z))
 \equiv D_J^4 z^{a_0}\partial_z^{[a_0]}U(z,0)\pmod{\pi_5}.
$$
左辺は局所整係数多項式である。$D_J(1)$ は単元、従って左辺は $(1,0)$ で単元である。特に $z$ の次数を増やす余分な $z^J$ 因子は使わない。

第12稿 §6.3 と同様、$D_J^4P(q^iz,Y-T_i(z))$ の $1,\phi$ 成分を取り、整数格子の飽和と丸めを使う。各成分は $Y=f(z)$ で $5L$ 次以上消える。有限拡大の整数環で単元の値を持つ線形結合があるため、有理線形包の整数格子でも単元を実現できる。高さは元の生成元を使った丸めで抑えられる。これで整数係数の $Q_L$ があり、
$$
\begin{aligned}
 &5\nmid Q_L(1,0),\qquad \operatorname{ord}_0 Q_L(z,f(z))\ge5L,\qquad
 \deg_Y Q_L\le4,\quad \deg_z Q_L\le L+5m-1,\\
 &\log_2\|Q_L\|_1\le (A(\theta)+o(1))L^2,\qquad
 A(\theta)=\log_2\phi\,[D(\theta)+2\theta(1+\theta)+4\theta^2].
\end{aligned} \tag{77}
$$
高さの評価は第12稿 (38) 第一行で $n=n_0$, $e=4$ としたもの。$\theta=1/20$ とし、$n=\lfloor5L/4\rfloor$ と取る。$L\equiv1\bmod4$ なので $4n+1=5L$。従って
$$
 \gamma_4\le\gamma_{4,4}\le \frac{64}{25} A(1/20)
 =330.96307\ldots<331.
$$

**全ての十分大きい $n$ への拡張。** $\theta<1/20$ を固定し $k=\lfloor e/4\rfloor$ とする。$\mu=(4n+1)/(5k)$ に対し $L\le\mu<5L$ となる5の冪を選ぶ。$j=\lceil k(\mu-L)/(4L)\rceil$ として $Q_L^{k-j}Q_{5L}^j$ を使う。$k$ 個の長さの平均 $\bar L$ は $\mu\le\bar L<\mu+4L/k$ を満たす。$(1+5\theta)<5/4$ なので、先に $e$ を十分大きく、その後 $n$ を十分大きくすれば $z$ 次数は $n$ 以下となる。原点の位数は $5k\bar L\ge4n+1$。$y=j/k$ とすると二乗平均と平均の二乗の比は
$$
 \frac{1+24y}{(1+4y)^2}\le\frac95.
$$
従って二重上極限は $\frac95\frac{64}{25} A(\theta)$ 以下。最後に $\theta\uparrow1/20$ として (71) が従う。第11稿 (19) の行列は原点で $2n+1$ 次以上の消滅を課すのでこの多項式も使える。$596$ まで厳密な余裕があり、内積の評価から、十分大きい固定 $e$ とその後の全ての十分大きい $n$ で
$$
 \Delta_5(c_{0,0,0})\ge 2^{-596 n^2/e}.
$$
定数は改善されたが、任意の $D$ に必要な $1/D^2$ には達しない。

## 4　重複補間によって法5の条件を緩める

第14稿の変数変換を、同時に消える複数の $B_i$ に適用する。ここから $p$ は微分に使う正整数で、素数は常に5とする。$1\le p\le e$ を固定し、整数係数多項式 $P\ne0$ は二次数 $(n,e)$ 以下で
$$
 \operatorname{ord}_0 B_i(P)\ge W\quad(0\le i<p)
 \tag{78}
$$
とする。$J$ は $n$ に比例する正整数、$b\ge0$, $B=5^{b+1}$ で $B\le J$ とする。
$$
 K_l=(p-l)J-\lceil\sqrt{pJ}\rceil\quad(0\le l<p).
$$
$U=5^{-\mu}P(z,5^{-b}y)$ は係数の最小付値が0となるよう $\mu$ を取る。$s_b=\operatorname{ord}_{z=1}\bar U$ は $y$ の全係数についての最小消滅次数。

**定理。** $1\le h\le p$ に対し、十分大きい $n$ で
$$
 \boxed{s_b<hB,\qquad (e+1)B\le K_{h-1}} \tag{79}
$$
なら、整数係数多項式 $Q$ で次を全て満たすものがある。
$$
 \begin{aligned}
 5\nmid Q(1,0),\qquad &\deg_YQ\le e,\qquad
 \deg_zQ\le n+(e+6p)J+p,\\
 &\operatorname{ord}_0 Q(z,f(z))\ge W-p+1,\\
 \log_2\|Q\|_1&\le\log_2 H(P)+(2Jn+(e+p)J^2)\log_2\phi+O_e(J+\log n).
 \end{aligned} \tag{80}
$$
以下では (79) より細かい判定を示す。

### 4.1　一つの半径で係数を復元する

$K_5=\mathbb Q_5(\sqrt5)$, $\mathcal O$ をその整数環、$v(5)=1$ とし、還元は $\pi_5=\sqrt5$ を法とする。
$$
 \Psi=5^b\log(1-u),\qquad \Psi_0=\Psi\bmod u^B,\qquad \chi=\Psi-\Psi_0 .
$$
$\Psi_0$ は整係数である。$G\in\mathcal O[[u]][V]$, $\deg_V G\le e$ に対して
$$
 M(u,V)=G(u,V+\Psi_0),\qquad
 H_l(u)=[T^l]G(u,T+\Psi)=[T^l]M(u,T+\chi).
$$
次の領域の各係数 $[u^mV^j]M$ は、$[u^a]H_l$ ($l<h,\ a<K_l$) の線形結合で法 $\pi_5$ まで復元できる。係数の付値は $1/2-h$ 以上で、$G$ に依存しない。
$$
 m<hB,\qquad m+jB<L_h,\qquad
 L_h=\min_{0\le l<h}(K_l+lB)=K_{h-1}+(h-1)B. \tag{81}
$$

**証明。** 全てのデータ $[u^a]H_l$ が $5^h\mathcal O$ に入ると仮定する。$M$ のうち $a+jB<L_h$ である $u^aV^j$ だけを残して $M_*$ とする。$\operatorname{ord}_0\chi=B$ なので $T^l$ の係数の $L_h-lB$ 次未満は変わらない。

有限拡大で $v(\omega)=1/B$ を選ぶ。$\chi(\omega u)$ の $k$ 次係数 ($k\ge B$) の付値は $b-v_5(k)+k/B$ で、最小値0を $k=B$ のみで取る。実際、$j=v_5(k)-b-1>0$ なら $k\ge B5^j$ に対する $5^j-1-j>0$ を使えばよい。この有限拡大に限りその整数環の極大イデアルを法として還元すると、還元は $c_1u^B$ ($c_1\ne0$) である。

(81) に単元の係数があれば $M_*(\omega u,V)$ の最小付値 $\tau$ は $\tau\le m/B<h$ を満たす。最小付値で規格化して還元した多項式を $I(u,V)$ とすると、$I\ne0$, $\deg_u I<hB$ である。ところが $I(u,T+c_1u^B)$ の $T^l$ 係数は $l<h$ なら次数が $L_h-lB$ 未満で、その全係数が仮定より零。従って $I$ は $(V-c_1u^B)^h$ の倍数である。$u$ 次数に矛盾する。

この含意を合同式に直す。必要なだけ切断した $G$ の係数列を $x$、データを与える行列を $D$、目標の係数を取る行を $c'$ とする。標準行及び $D/5^h$ の行が生成する格子の双対は $x\in\mathcal O^a,\ Dx\in5^h\mathcal O^{a'}$ を満たす列全体である。上の含意より $c'/\pi_5$ はこの双対上で整値を取る。二重双対を取れば、$c'$ は付値 $1/2-h$ 以上の倍率による $D$ の行の結合と $\pi_5$ の倍数の整係数行の和となる。□

### 4.2　フィボナッチ級数への適用と重複節点

第12稿 (34) を使い
$$
 f(z)=C\log(1-tz)+R(z),\quad C=\sqrt5/\log q\in\mathcal O^\times,\qquad
 R(z)=\sum_{\nu\ge1}a_\nu\sum_{m\ge1}m^{\nu-1}(tz)^m,\quad v(a_\nu)\ge\nu/4
$$
と置く。特に $R$ は係数ごとに法 $\pi_5$ で消える。$A_0=\phi-z$, $B_0=z/A_0$ と書き、
$$
 G(u,V)=U(z+A_0u,\ y+CV+5^b(R(z+A_0u)-R(z)))
$$
とする。§4.1 は $z,y$ の係数ごとに適用できる。還元した $M$ は多項式だから、還元してから $z=1,y=0$ を代入できる。このとき得る多項式は
$$
 \bar U(1+\overline{\phi-1}\,u,\ \bar C(V+\bar\Psi_0)). \tag{82}
$$
(81) に属するどれか一つの係数が (82) で非零なら十分である。(79) なら $m=s_b$ で $[Z^my^j]\bar U(1+Z,y)\ne0$ となる $j$ を取れる。$\Psi_0(0)=0$ と $m$ の最小性により、(82) でも対応する係数は非零。$m+jB<(h+e)B\le L_h$ で (81) を満たす。

一方、
$$
 F_l(X)=H_l(B_0X)=[T^l]U\big(z(1+X),y+CT+5^b(f(z(1+X))-f(z))\big).
$$
$0\le l<h$ ごとに $d_l=p-l$ とし、$x_i=q^i-1$ ($0\le i<J$) の各点で $0\le r<d_l$ のハッセ微分 $[w^r]F_l(x_i+w)$ を使う。次数 $d_l J$ 未満のエルミート補間によって $X^a$ の係数を取り出し $B_0^{-a}$ 倍する。$a<K_l$ とする。

$X^k$ を $\prod_i(X-x_i)^{d_l}$ で割った余りの $X^a$ 係数は $k\ge d_lJ$ なら付値 $(k-a)/2$ 以上である。第12稿 §6.2 と同じ斉次性で、重複する根も許せる。$H_l$ の $k$ 次係数の付値は $-e\log_5 k$ 以上 ($k\ge1$)。誤差は $B_0^{k-a}$ を含むので形式整級数で、各係数の付値は
$$
 (k-a)/2-e\log_5 k\ge \tfrac12\sqrt{pJ}-e\log_5(d_lJ)
$$
以上となる。ここでは $k\ge d_lJ$ で左辺が増加するほど $J$ が大きいとした。よって (81) の倍率を掛けても誤差は法 $\pi_5$ で消える。

### 4.3　微分に現れる無限級数を有理関数に替える

節点データには $f$ の微分が含まれる。これをそのまま多項式と見なすことはできない。以下で必要な精度と次数を同時に確認する。

まずエルミート補間の係数の付値は $-pJ$ 以上である。実際、各節点の基本多項式は
$$
 L_i(X)=\prod_{j\ne i}\left(\frac{X-x_j}{x_i-x_j}\right)^{d_l}.
$$
$[w^r]$ に対応する補間多項式は $L_i(X)(X-x_i)^r$ に $1/L_i(x_i+w)$ の $d_l-r$ 次未満の切断を $w=X-x_i$ で掛けたもの。$v(x_i-x_j)=1/2+v_5(i-j)$ なので損失は高々
$$
 d_l\sum_{j\ne i}v(x_i-x_j)+(d_l-1)\max_{j\ne i}v(x_i-x_j)
 \le3d_l J/4+O_e(\log J)<pJ.
$$
ここで $v_5(a!)\le a/4$ を使った。

$Z=z+q^{-i}zw$ として
$$
 f(q^iz+zw)-f(z)=-T_i(z)+(f(Z)-f(z))-(T_i(Z)-T_i(z)).
$$
$f(Z)-f(z)$ では対数の差と $R(Z)-R(z)$ を用いる。$w$ の $k$ 次係数で $k\ge1$ のとき、対数の差の分母は定数を除き $(1-tz)^k$。$R$ の第 $\nu$ 項は $(1-tz)^\nu$ を分母とする有理関数なので、差の $k$ 次係数では分母は $(1-tz)^{\nu+k}$ で足りる。これは $\sum m^{\nu-1}x^m=(x\,d/dx)^{\nu-1}(x/(1-x))$ から従う。全て分子次数は分母次数を超えない。

積の展開で $R$ に由来する添字の合計 $\sum\nu>4pJ$ の部分を捨てる。誤差の付値は $pJ-O_e(1)$ より大きい。補間の係数損失は実際には $3pJ/4+O_e(\log J)$ 以下なので、§4.1 の復元倍率を入れても誤差はやがて法 $\pi_5$ で消える。残る分母は $(1-tz)^{4pJ+p}$ で払える。$T_i(Z)-T_i(z)$ の $w^k$ 項は $D_i^{k+1}$ で分母が払える。差を $j$ 個掛けた項には $P$ の $Y$ に関する $l+j$ 階微分が現れる。残る $Y$ 次数は $e-l-j$ 以下なので、定数移動 $-T_i(z)$ の分まで込みで $D_J^{e+p}$ が使える。

全体に
$$
 z^{pJ}(1-tz)^{4pJ+p}D_J^{e+p}
$$
を掛ける。$z^{pJ}$ が $B_0^{-a}$ の分母を払い、近似誤差に生じた負次数も消す。付値は下がらない。いずれの因子も $z=1$ で単元。最後に $y=5^bY$ とする。このように得られた局所整係数多項式は $(1,0)$ で単元である。

**整数係数への降下。** この多項式は
$$
 D_J^{e-c'}\,(\partial_z^{[a']}\partial_Y^{[c']}P)
                 (q^iz,Y-T_i(z)),\qquad a'+c'\le r+l\le p-1
$$
に $z$ の単項式を掛けたものの局所体上の線形結合に入る。$D_J^{e-c'}$ は移動後の $P$ の微分の分母を払い、残る $D_J^{p+c'}$ が他の有理係数の分母を払う。乗数の次数は $pJ+4pJ+p+(p+c')J+a'$ 以下である。従って生成元の次数を合わせると $n+(e+6p)J+p$ 以下となる。残った乗数の係数は局所体上のスカラーに含め、乗数の高さは使わない。

(78) と合成関数のハッセ微分公式により、各生成元は $Y=f(z)$ で $W-p+1$ 次以上消える。実際、$P(z+X,f(z)+T)$ を $B_i(z+X)(T+f(z)-f(z+X))^i$ の和に展開すると、総次数 $<p$ には $i<p$ しか寄与しない。$z$ の微分の分だけ原点の位数が下がる。第12稿 §6.3 の飽和と丸めで、単元の条件を保ったまま整数係数に降ろせる。両実埋め込みで生成元の高さの増加は第12稿 (38) と同じ計算で (80) 以下、ハッセ微分による追加の対数費用は $O_e(\log n)$。これで定理が従う。□

### 4.4　どれだけの係数を調べられるか

$B\le J$ のもとで、$m=rB+s$, $0\le r<p$, $0\le s<B$ とする。$h=r+1$ を使えば (81) は
$$
 \boxed{jB+s<K_r.} \tag{83}
$$
特に $p\le e/5$ とし、$pJ/e$ 以上の最小の5の冪を $B$ と取れば、十分大きな $J$ に対し $B\le J$ かつ $eB\ge pJ$。各 $r$ で (83) の $(j,s)$ の個数はちょうど $K_r$ となる。全体では
$$
 \sum_{r=0}^{p-1}K_r=\frac{p(p+1)}2J-p\lceil\sqrt{pJ}\rceil. \tag{84}
$$
$pB\le n+1$ なら、これらは元の全係数空間（変数変換後の $U$ の空間）上で独立である。実際、(82) は $u^{pB}$ を法として、$z=1+\overline{\phi-1}\,u$ という可逆な座標変換と $V$ の可逆な一次変換である。$0\le m<pB$ の全ての $u^mV^j$ 係数を自由に指定できる。原点の消滅と高さを課した空間への制限後の独立性はここからは従わない。

**この局所復元の限界。** 共通の切断次数 $K$ で $[u^a]H_l$ ($a<K,\ l<h$) だけを使う場合、
$$
 G=u^m(V-\Psi_0)^e,\qquad H_l=\binom el u^m\chi^{e-l}
$$
と取る。$m+(e-h+1)B\ge K$ ならデータは全て厳密に零だが、$M=u^m V^e$ の該当係数は1である。$h=1$ では最上位の $V^e$ について (81) の第二の境界が一致する。これは任意の局所入力に共通する復元の制約で、フィボナッチ核に対する反例ではない。

## 5　残った差を定量化する

$0<\tau\le1/40$ とし、$W=5n$, $J=\lfloor\tau n/e\rfloor$, $h=\lceil p/2\rceil$ とする。$K_{h-1}/(e+1)$ 以下の最大の5の冪を $B$ とすれば、(79) で許される範囲は
$$
 \liminf_{n\to\infty}\frac{hB}{n}
 \ge\frac{\tau h(p-h+1)}{5e(e+1)}
 \ge\frac{\tau}{40}\left(\frac pe\right)^2 .
$$
単純な節点だけの第14稿 (63) での幅は $J/(e+2)$ 程度であった。今回の改良は $p$ が増えると有効になる。

**十分条件。** 任意に小さい $\tau>0$ に対して $e,p$ を固定でき、無限に多くの $n$ で (78) を満たす非零整数解に
$$
 \frac{e\log_2H(P)}{n^2}\le\tau,\qquad
 \frac{s_b}{n}<\frac{\tau}{50}\left(\frac pe\right)^2 \tag{85}
$$
を同時に課せれば $\gamma_4=0$ である。実際、$n'=n+(e+6p)J+p$ とすると $4n'+1\le5n-p+1$ がやがて成立する。(80) により
$$
 \gamma_4\le \tau+(2\tau+2\tau^2)\log_2\phi .
$$
先に固定した $\tau,e,p$ で $n\to\infty$ とし、その後に $\tau\downarrow0$ とすればよい。

**第一の条件だけを満たす解。** $T$ を十分大きく固定し、$e$ をその後十分大きく固定する。$p=\lfloor(e+1)\exp(-T)\rfloor$ とし
$$
 v_i=5\min(1,\log((e+1)/(i+1))/T),\qquad w_i=\lceil n v_i\rceil
$$
と取る。$i<p$ では $w_i=5n$。$\sum v_i\le5(e+1)/T$。また
$$
 E(v)\le\frac{750\zeta(3)+o_{e\to\infty}(1)}{\pi^2T^2}.
$$
実際、$x=i+1$ として切断位置の両側を一括で数える。$x$ と $Rx$ の間で切断された対数差は
$$
 \Delta(x,R)=\int_1^R \mathbf1_{\{(e+1)\exp(-T)<sx<e+1\}}\frac{ds}{s}.
$$
$\Delta^3\le(\log R)^2\Delta$ で、$\int_0^\infty\Delta(x,R)\,dx/x=T\log R$。$x/(e+1)$ を変数にした二重リーマン和はこの積分で上から抑えられる。固定 $T$ では切断位置は正で、対角上で核は連続的に0へ延長できる。変数変換で残る積分は $\int_1^\infty (\log R)^3/(R-1)^2\,dR=6\zeta(3)$ なので、$5^3\cdot6=750$ を得る。

従って $T$ を $\tau$ に応じて大きく取れば、第12稿 (25) で高さの条件まで達成できる。同じ方法で $X=2^{\tau n^2/e}$ とした解の有理線形包 $V_X$ について得る余次元の割合の上界は
$$
 \limsup_{n\to\infty}\frac{N-\dim V_X}{N}
 \le \frac5T+\frac{750\zeta(3)\log_2\phi+o_{e\to\infty}(1)}{\pi^2\tau T^2}. \tag{86}
$$
一方、(84) による全係数空間での検出可能な割合は、$n\to\infty$ で $\tau p(p+1)/(2e(e+1))$、その後 $e\to\infty$ で $\tau\exp(-2T)/2$ となる。(84) では (79) より広い射影を使い、$B$ の選択も異なる。この場合にも (86) との比較だけで非零性を保証できない。

**さらに、全係数空間を基準とした次元比較には構造上の制約がある。** (78) のうち $0\le k\le n$、$0\le i<p$ の $[z^k]B_i$ に対応する行だけで $p(n+1)$ 本が独立である。入力列 $z^kY^i$ に制限すれば単三角になる。従って
$$
 N-\dim V_X\ge p(n+1)>\frac{p(p+1)}2 J .
$$
最後は $J\le\tau n/e$ による。全係数空間を基準にすれば、余次元を (84) より小さくする方針は高さにかかわらず成立しない。今後必要な情報は、整数核の内部で短い点が張る空間の法5での位置である。

## 6　Lean ソースと検算

- [OpenAI の Rank.lean](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Geometry/Rank.lean#L30-L62) の Optimal.finrank_flag では重みごとの階数を数える。§3.1 では各分母の段階で使用できる行と列の両方の本数を数えた。
- [OpenAI の Slopes.lean](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Geometry/Slopes.lean#L181-L253) の posSum と score_max は傾きの累積を扱う。§3.3 では、逐次最小値の先頭部分の対数和に下界を与え、残りに使える量を差し引いた。
- [Alpöge 氏らの LatticeReduction.lean](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/alpoge/rh-grh/lean/src/ReciprocityTheory/ReducedBases/LatticeReduction.lean#L12-L159) の簡約と丸めは第14稿 (58)–(59) に対応する。[同じく M23324.lean](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/alpoge/arithmetic/Arithmetic/project-11/src/P/M23324.lean#L8-L29) の冪零元に対する二項展開から、$P\equiv(z-1)^s A\bmod5$ なら $r\ge m$ に対し $P^r$ は法 $5^{m+1}$ で $(z-1)^{s(r-m)}$ の倍数となる。単純に冪を取るとこの消滅も増える。
- 格子の一般論は Henk–Thiel, [Restricted Successive Minima](https://arxiv.org/abs/1302.1407) と、[Bombieri–Vaaler の補題の解説](https://www1.cmc.edu/pages/faculty/lenny/talks/siegel_lemma_talk.pdf) も参照した。これらの文献から (85) の無限回成立を直接は導いていない。

付属の check_fibonacci_fifteen.py は、マチンの公式と対数級数による有理区間で (71) の定数を確認する。§3.1 の行列式の展開に関する本数の計算を28,448通り、§4.4 の局所反例を3通り検査した。検算は有限の範囲に限られる。新しい命題の Lean 形式検証は行っていない。
