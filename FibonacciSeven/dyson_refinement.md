# フィボナッチ数の階乗を使ったパデ近似の重み

[対角パデ近似の多重和](dyson.md) の多項式ごとに分母を払う前に、各一次式 $U_k$ にフィボナッチ数の階乗 $F_k!$ を掛ける。こうすると、各項から取り除ける共通因子が変わる。さらに、最小公倍数の増分ごとに共通因子の指数を見積もる。実埋め込みにおける相殺を保つため、黄金比のべきも変更する。

## 1　結果

$\phi=(1+\sqrt5)/2$、$q=-\phi^{-2}$、$\kappa=3/\pi^2$ とし、対数の底は $\phi$ とする。$f,\lambda_e,\gamma$ は [README](README.md) の通りとする。

**定理。** 整数 $e\ge2,\ c\ge1$ を固定し、$x=(e-1)/(2\cdot5^c)<1/2$ とする。このとき

$$
 \lambda_e\le 1+\kappa-\kappa x+C'_e x^2,\qquad
 C'_e=\frac{1}{e-1}\left(
 \frac{2e+1}{8}+\frac{e+1}{2}
 -\left(\frac12-\kappa\right)\frac{2e-1}{6}\right).
 \tag{1}
$$

さらに、$1/4<x<1/3$ の実数 $x$ に対して

$$
 \begin{aligned}
 G(x)&=\kappa\left(x-x^2+\frac{(1-x)^3}{27x}
  -\left(1-x+\frac{x^2}{3}\right)
   \left(\frac{\pi^2}{6}-\frac{49}{36}\right)\right),\\
 B(x)&=1+\kappa-\kappa x+\left(\frac7{12}+\frac\kappa3\right)x^2-G(x),\\
 \gamma&\le B(x),\qquad
 \boxed{\gamma\le B(287776/10^6)=1.260581951289\ldots<1.260582.}
 \end{aligned} \tag{2}
$$

[従来の評価](dyson.md) の一次の係数 $-(1/2-\kappa)$ が $-\kappa$ に変わり、二次の係数の極限は変わらない。式 (1) によるこの改善に、式 (2) ではさらに共通因子の寄与が加わる。この上界だけから $\gamma=0$ や $f(1)$ の超越性は導けない。

## 2　整数係数と法 5 の条件

[dyson.md](dyson.md) の (4), (5), (7), (8), (10) および第4節の評価を使う。特に $D_k=\operatorname{lcm}_{1\le j\le k}F_j$、$F_k!=\prod_{j=1}^k F_j$、$D_k U_k\in\mathbb Z[z,Y]$ とする。整数 $b\to\infty$ に対し

$$
 s=5^b,\qquad N=5^{b+c},\qquad m=2N-1,\qquad
 L=(e-1)s,\qquad n=em
$$

と置く。$L<N$ かつ $L/m\to x$ である。$b_{\boldsymbol a}(q)$ は同稿 (7) のローラン多項式の係数とし、その台の上で

$$
 k_i=m+a_i,\qquad A=\sum_i a_i^2,\qquad H_k=\frac{F_k!}{D_k}
$$

とする。$\sum_i a_i=0$ なので $A$ は偶数である。$D_{k+1}\mid F_{k+1}D_k$ より $H_k\mid H_{k+1}$ である。$k_i$ を降順に並べたものを $k_{[j]}$ とすると、同稿第3節の上界を $-\boldsymbol a$ に使って

$$
 k_{[j]}\ge m-(j-1)s,\qquad
 C_0:=\prod_{j=0}^{e-1} H_{m-js}\ \Bigm|\ \prod_i H_{k_i}
$$

を得る。第4節までは $C_*=C_0$ とし、第5節で $C_*$ を別の共通因子に替える。$C_*$ の 5 の指数だけを次のように変更する。

$$
 C=C_*\,5^{e v_5(H_m)-v_5(C_*)}.
$$

$N\le k_i<3N$ なので、$v_5(F_j)=v_5(j)$ とルジャンドルの公式により、5 進表示の各桁の和を $s_5$ と書けば

$$
 v_5(H_{k_i})=(k_i-s_5(k_i))/4-(b+c).
$$

$s_5(m)=4(b+c)+1$ は $N\le k_i\le m+L$ の範囲で最大である。実際、先頭の桁が 1 なら $m$ だけがこの値を取り、2 なら下位の桁が全て 4 となる $3N-1$ は $m+L$ より大きい。従って $k_i<m$ なら不等号は厳密である。$\sum_i k_i=em$ と合わせて

$$
 \frac{\prod_i H_{k_i}}{C}\in\mathbb Z,\qquad
 5\mid\frac{\prod_i H_{k_i}}{C}\quad\Longleftrightarrow\quad
 \boldsymbol a\ne\boldsymbol0.
 \tag{3}
$$

次を定める。整数 $h$ は第3節で選ぶ。

$$
 R=\frac1{e!\,C}\sum_{\boldsymbol a} b_{\boldsymbol a}(q)
       \phi^{-3A/2}\prod_{i=1}^e F_{k_i}! U_{k_i}(z,Y),
 \qquad
 P=\operatorname{Tr}_{\mathbb Q(\sqrt5)/\mathbb Q}(\phi^h R).
 \tag{4}
$$

添字の置換の軌道ごとに和をまとめると、$b_{\boldsymbol a}(q)/e!$ の代わりに $b_{\boldsymbol a}(q)/|G_{\boldsymbol a}|$ が現れ、これは同稿の補題3により整数である。$F_k! U_k=H_k(D_k U_k)$ と (3) により $R$ は $\mathbb Z[\phi]$ 係数、$P$ は整数係数となる。各項は $z$ 次数 $n$ 以下、$Y$ 次数 $e$ 以下で、$Y=f(z)$ での零位数は $\sum_i(2k_i+1)=2n+e$ 以上である。

中央項について $D_m B_m^{\rm P}(1)$ が 5 進単元となることを直接確認する。$j\le m$ で $v_5(F_j)=b+c$ となるのは $j=N$ だけなので

$$
 D_m B_m^{\rm P}(1)\equiv
 \frac{D_m}{F_N}\sum_{j=0}^{N-1}[z^j]A_m(z)\pmod5 .
$$

$[z^j]A_m$ の 5 進付値は通常の二項係数の積
$\binom{m}{j}\binom{2m-j}{m}$ の付値と等しい。$m=2N-1$ の下位 $b+c$ 桁は全て 4 である。$0\le j<N$ では、$m+(m-j)$ に 5 進の繰り上がりがないのは $m-j=N$ のときだけであり、このとき $j+(m-j)$ にも繰り上がりはない。ルジャンドルの公式より上の和には $j=N-1$ の項だけが残る。(3) と同稿の補題3による $5\nmid b_{\boldsymbol0}(q)/e!$ および $\operatorname{Tr}(\phi^h)\equiv2\cdot3^h\bmod5$ から、$P(1,0)\not\equiv0\bmod5$ となる。

## 3　二つの実埋め込み

ビネの公式により

$$
 \prod_i F_{k_i}!=
 \frac{\phi^{em(m+1)/2+A/2}}{(\sqrt5)^{em}}\prod_i(q;q)_{k_i}.
$$

従って第一の実埋め込みでの (4) は、共通因子

$$
 Z=\frac{\phi^{em(m+1)/2}}{C(\sqrt5)^{em}}
$$

を除くと、[dyson.md](dyson.md) の (9) の $R/\mathcal D$ において各 $U_k$ を $(q;q)_k U_k$ に替えた式に等しい。重み $\phi^{-3A/2}$ のうち $\phi^{A/2}$ と合わせて $\phi^{-A}$ が残るためである。

この変更でも同稿の補題2の展開と誤差評価は保たれる。実際、

$$
 (q;q)_k=G(q^k),\qquad
 G(X)=\frac{(q;q)_\infty}{(qX;q)_\infty}
 =\sum_{j\ge0}g_j X^j,\qquad
 g_j=(q;q)_\infty\,\frac{q^j}{(q;q)_j}
$$

なので $|g_j|\ll |q|^j$ である。展開係数は $\sum_{j=0}^i g_j C_{i-j}(z)$ に変わり、絶対値の上界は定数倍を除き従来通り $(i+1)^2\phi^{i^2/2}$ である。従来の誤差に有界な $G(q^k)$ を掛けた項のほか、$i<L$ の項から積の次数が $L$ 以上になる部分がある。後者の総和は

$$
 \ll\sum_{i<L}(i+1)^2\phi^{i^2/2}|q|^{ki}
                   |q|^{(k+1)(L-i)}
 \ll (L+1)^2\phi^{L^2/2-2kL}
$$

である。$L\le 2m/3$ なので $L\le2k_i$ も成り立つ。各有限和の展開係数が $k_i$ と独立であることから、同稿第4節で辺ごとに行う相殺は全て有効であり、

$$
 \log H(R)\le\log Z+em^2+J_++O_e(\log(2m)),
 \quad J_+=-me(e-1)s+\frac{e(e-1)(2e+1)}4s^2 .
 \tag{5}
$$

第二の実埋め込みでは $F_k!,U_k$ が有理係数であることを使い、第一の実埋め込みでの絶対値の上界をそのまま利用する。$\prod_i F_{k_i}!/C\ll_e Z\phi^{A/2}$、$\prod_i |U_{k_i}|\ll_e\phi^{em^2+A}$ が $|z|=|Y|=1$ で成立する。$\phi^{-3A/2}$ の共役の絶対値は $\phi^{3A/2}$ なので、辺の添字 $v_{ij}$ を固定した項の上界は同稿 (10) により定数倍を除き

$$
 Z\phi^{em^2+\mathcal S'},\qquad
 \mathcal S'=3A+\sum_{i<j}(s^2-v_{ij}^2)
$$

となる。各 $v_{ij}$ を独立に、平均 $v_{ij}$ で値が $\pm s$ の確率変数に置き換えると、$\mathcal S'$ の期待値は $5\sum_{i<j}(s^2-v_{ij}^2)$ だけ増える。従って最大値は全ての辺で端点を取る場合に達する。同稿第5節の三頂点の数え上げより、この場合 $A\le e(e^2-1)s^2/3$ である。項数は固定した $e$ で $m$ の多項式で抑えられ、第二の実埋め込みをプライムで表すと

$$
 \log H(R')\le\log Z+em^2+J'_-+O_e(\log(2m)),
 \qquad J'_-=e(e^2-1)s^2.
 \tag{6}
$$

$h$ を $(J'_--J_+)/2$ に最も近い整数に取ると (5), (6) より

$$
 \log H(P)\le\log Z+em^2+(J_++J'_-)/2+O_e(\log(2m)).
$$

## 4　最初の共通因子による評価

$\log H_k=(1/2-\kappa)k^2+O(k\log(2k))$ であり、$C_0$ から $C$ への変更は対数で $O_e(m)$ に収まる。従って

$$
 \log Z=\frac{em^2}{2}
 -\left(\frac12-\kappa\right)
 \left(em^2-e(e-1)ms+\frac{e(e-1)(2e-1)}6s^2\right)
 +O_e(m\log(2m)).
$$

これを代入し、$em^2=n^2/e$ で割ってから $b\to\infty$ とすると (1) が従う。ここで $C'_\infty=7/12+\kappa/3$、$x_*=\kappa/(2C'_\infty)$ と置く。$0<x_*<1/2$ なので $c\to\infty$ に対し $e=1+\lfloor 2\cdot5^c x_*\rfloor$ と取れば、$x\to x_*,\ C'_e\to C'_\infty$ となる。この段階で $\gamma\le 1+\kappa-\kappa^2/(4C'_\infty)<1.270227$ が従う。

## 5　最小公倍数の増分による改良

$D_0=1,\ \rho_u=D_u/D_{u-1}$ とすると

$$
 F_j=\prod_{u\mid j}\rho_u,\qquad
 H_k=\prod_{u\le k}\rho_u^{\lfloor k/u\rfloor-1}.
 \tag{7}
$$

実際、フィボナッチ数の加法公式と $\gcd(F_j,F_{j+1})=1$ にユークリッドの互除法を適用すれば $\gcd(F_a,F_b)=F_{\gcd(a,b)}$ である。各素数べきが初めて $F_u$ を割れば、$F_j$ を割るのは $u\mid j$ の場合に限る。この素数べきに対応する素数一つ分がちょうど $\rho_u$ に計上されるので、第1式が従う。第2式はその積から $D_k$ を除けばよい。

$u\le L$ では全ての $k_i$ が $u$ より大きく、
$\sum_i \lfloor k_i/u\rfloor\ge\lceil em/u\rceil-e$ である。そこで (7) による $C_0$ の表示のうち、$u\le L$ だけを一括して入れ替え、

$$
 C_* = C_0
 \prod_{u=1}^L \rho_u^{
 \lceil em/u\rceil-e-\sum_{j=0}^{e-1}\lfloor (m-js)/u\rfloor}
 \tag{8}
$$

とする。置換後の指数は $\lceil em/u\rceil-2e\ge0$ であり、$C_*$ は依然として $\prod_i H_{k_i}$ の約数である。個々の指数が $C_0$ のものより増える必要はない。従って第2節の (3) 以降、第3節の高さ評価までがそのまま適用できる。$C_*, C_0$ はいずれも中央項の $H_m^e$ の約数で、5 の指数の補正は対数で $O_e(m)$ 以内である。

$e,c$ を固定したまま $b\to\infty$ とする。$x_e=(e-1)/(2\cdot5^c)$ と記す。部分和 $\sum_{u\le L}\log\rho_u=\log D_L=\kappa L^2+O(L\log(2L))$ にアーベルの和公式を使うと

$$
 \sum_{u\le L}\frac{\log\rho_u}{u}=2\kappa L+O(\log^2(2L)).
$$

また、$k=m-js$、$v=\lim k/m=1-jx_e/(e-1)$ に対し

$$
 \frac1{m^2}\sum_{u\le L}\left\lfloor\frac{k}{u}\right\rfloor\log\rho_u
 =\frac1{m^2}\sum_{d\ge1}\log D_{\min(L,\lfloor k/d\rfloor)}
 \ \longrightarrow
 \kappa\sum_{d\ge1}\min(x_e,v/d)^2.
$$

右辺の極限と和の交換は $\log D_h\ll h^2$ による可算和の優収束定理で正当化できる。従って、(8) で $\lceil em/u\rceil\ge em/u$ を使うと

$$
 \liminf_{b\to\infty}\frac{\log(C_*/C_0)}{em^2}\ \ge
 \kappa\left(2x_e-x_e^2-
 \frac1e\sum_{j=0}^{e-1}\sum_{d\ge1}
 \min\left(x_e,\frac{1-jx_e/(e-1)}{d}\right)^2\right).
 \tag{9}
$$

この右辺を (1) の右辺から引くことができる。

$1/4<x<1/3$ を指定し、今度は $c\to\infty,\ e=1+\lfloor 2\cdot5^c x\rfloor$ として $x_e\to x$ とする。$d$ に関する和は $1/d^2$ を用いて一様に収束するため、(9) の二重和の平均はリーマン和の極限

$$
 \frac1x\int_{1-x}^1 \sum_{d\ge1}\min(x,v/d)^2\,dv
$$

に収束する。$d=1,2$ から $2x^2$、$d=3$ からは $v=3x$ で分けて
$x-2x^2-(1-x)^3/(27x)$、$d\ge4$ からは
$(1-x+x^2/3)(\pi^2/6-49/36)$ が得られる。従って (9) の右辺は $G(x)$ に収束する。各組について $\gamma\le\lambda_e$ であるから (2) が従う。

[check_dyson_refinement.py](check_dyson_refinement.py) では (8) を使った有限例の整数係数、合同式、消滅次数と、(2) の数値上界を検算する。
