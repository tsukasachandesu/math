# 第15稿 (85) の重複度と法5の条件の同値変形

[第15稿](../FibonacciFifteen/README.md) の (85) は、任意に小さい $\tau$ に対して $e,p$ を選び直せるという量化のもとで、$p=1$ としても同値である。さらに、変数を拡大した後の多項式が整係数で $(1,0)$ で単元になることまで要求できる。この同値性を証明する。どちらかの存在命題を無条件に証明する問題は残る。

## 1　命題と量化

$f(z)=\sum_{k\ge1}z^k/F_k$ とし、$F_1=F_2=1$ から始まるフィボナッチ数を使う。$B_i(P)=[Y^i]P(z,f(z)+Y)$、$H(P)$ は係数絶対値の最大値、$\|P\|_1$ はその和とする。$T_bP=P(z,5^{-b}y)$ と書く。$P\ne0$ については、$T_bP$ の全係数の5進付値の最小値を $\mu_b$ とし、$5^{-\mu_b}T_bP$ を法5で還元して $z=1$ での消滅次数を取ったものが $s_b$ である。

$0<\tau\le1/40$、整数 $1\le p\le e$ を固定し、十分大きい $n$ に対し
$$
 J=\lfloor\tau n/e\rfloor,\quad h=\lceil p/2\rceil,\quad
 K_l=(p-l)J-\lceil\sqrt{pJ}\rceil
$$
とする。$5^{b+1}$ は $K_{h-1}/(e+1)$ 以下の最大の5の冪とする。これを $b=b(\tau,e,p,n)$ と書く。

**命題。** 次の二つは同値である。

1. 任意に小さい $\tau>0$ について $e,p$ を固定でき、無限に多くの $n$ で二次数 $(n,e)$ 以下の非零整数係数多項式 $P$ が
   $$
   \operatorname{ord}_0 B_i(P)\ge5n\quad(0\le i<p),\qquad
   e\log_2H(P)\le\tau n^2,\qquad
   s_b<\frac{\tau n}{50}(p/e)^2
   $$
   を満たす。
2. **全ての** $0<\tau'\le1/40$ に対して $0<\eta<1$ があり、全ての十分大きい整数 $e'$ に対し、無限に多くの $n'$ で、二次数 $(n',e')$ 以下の整数係数多項式 $P'$ が次を満たす。
   $$
   \begin{gathered}
   \operatorname{ord}_0 B_i(P')\ge5n'\quad(0\le i<\lfloor\eta e'\rfloor),\qquad
   e'\log_2H(P')\le\tau'(n')^2,\\
   5\nmid P'(1,0),\qquad T_dP'\in\mathbb Z[z,y]
     \quad(d\in\mathbb Z_{\ge0},\ 5^{d+1}\le\eta n'/e').
   \end{gathered}
   $$

実際、2 の同じ $P'$ が $1\le p'\le\lfloor\eta e'\rfloor$ の全てで使える。$b'=b(\tau',e',p',n')$ とすると
$$
 5^{b'+1}\le\frac{\tau'p'n'}{e'(e'+1)}\le\frac{\eta n'}{e'}
$$
なので、$T_{b'}P'$ は整係数で $\mu_{b'}=s_{b'}=0$ となる。これで 2 から 1 が従う。従って 1 で常に $p=1$ を指定した命題も、正整数値関数 $g(E)=o(E)$ を先に一つ固定して常に $p=g(e)$ を指定した命題も同値となる。

1 から 2 へは、まず補間で単元を得てから、増えた次数に見合うだけ原点の消滅次数を補う。最後に整数冪を取って重複度と変数拡大の範囲を合わせる。$\eta$ は $\tau'$ に依存してよく、$\tau'\downarrow0$ での正の一様下界は主張しない。

## 2　変数を拡大したまま整数係数に戻す

[第15稿 §4](../FibonacciFifteen/README.md) の (78)–(79) を仮定する。同稿の (80) は
$$
 T_bQ\in\mathbb Z[z,y],\qquad 5\nmid Q(1,0)
$$
と強められる。以下では $e$ 固定、$J$ は $n$ に比例し、$b=O(\log n)$ とする。ここでは $b$ が許容範囲で最大である必要はない。

実際、同稿 §4.3 で分母を払った後、$y=5^bY$ と戻す**前**に、局所整数環係数で $(1,0)$ で単元の式がある。これは同稿の整数係数の生成元 $P_i$ に $T_b$ を作用させたものの局所体上の線形結合である。ここで $P_i$ は同稿の移動・微分・単項式倍を施した式を $1,\phi$ の成分に分けたもので、$\phi=(1+\sqrt5)/2$ とする。$T_b$ による変数変換の倍率は局所体上のスカラーに含めてよい。

$V$ をこの $P_i$ の有理線形包、$N$ を出力の係数の個数とする。格子 $T_bV\cap\mathbb Z^N$ は飽和しているので、その基底は $\mathbb Z^N$ の基底に延長できる。従って局所体上の線形包と整数環の共通部分も同じ基底で生成される。ある基底元 $U$ が $(1,0)$ で単元となる。$P_i$ から有理基底を選び、$U$ を $5^{be}T_bP_i$ の有理線形結合で表す。各倍率から5の整数倍を引き、絶対値を $5/2$ 以下にする。得た $U'$ は整係数で、法5で $U$ と等しい。$Q=T_b^{-1}U'$ は整係数で、原点の消滅条件を満たし、
$$
 \|Q\|_1\le(5/2)N5^{be}\max_i\|P_i\|_1
$$
となる。追加の対数費用は $O_e(\log n)$ で (80) の誤差内に収まる。

同じ丸めは、局所解の $(1,0)$ での値の代わりに $z=1$ のまわりのいずれかの係数が法5で非零である場合にも使える。また $T_bQ$ が整係数なら、$0\le d\le b$ に対し $T_dQ=(T_bQ)(z,5^{b-d}y)$ も整係数で、$(1,0)$ での値は変わらない。

## 3　原点の消滅次数を補う因子

**補題。** 絶対定数 $C_0>0$ があり、全ての十分大きい整数 $m$ について整数係数多項式 $R_m$ と整数 $b_0\ge0$ を
$$
 \begin{gathered}
 \deg_zR_m\le3m/2,\quad \deg_YR_m\le100,\quad
 \operatorname{ord}_0 R_m(z,f(z))\ge10m,\qquad
 \log_2\|R_m\|_1\le C_0m^2,\\
 5^{b_0+1}>m/781250,\qquad T_{b_0}R_m\in\mathbb Z[z,y],
 \qquad 5\nmid R_m(1,0)
 \end{gathered}
$$
と取れる。

**証明。** $L=5^r$ を $m/2$ 以下の最大の5の冪とする。$m/10<L\le m/2$ なので $\lceil10m/L\rceil\le100$ である。二次数 $(m,100)$ 以下で $\operatorname{ord}_0P(z,f(z))\ge10m$ を課した有理空間を $W_m$ とする。[原点の局所補題](local.md) を $p=1$, $W=10m$ で使うと、条件の階数は $10m$ である。また
$$
 b_0=r-8,\qquad B_0=5^{b_0+1}=L/78125
$$
とすれば、$T_{b_0}W_m\cap\mathbb Z^{101(m+1)}$ の中に、法5で $z^L$ の非零定数倍となる元が $z$ 次数 $L$ 以下で存在する。これに $z^i$ を掛けると、$0\le i<B_0$ で次数は $m$ 以下となる。$z^L$ は $\mathbb F_5[z]/(z-1)^{B_0}$ の単元なので、法5でさらに $(z-1)^{B_0}$ を法とする像の次元は少なくとも $B_0$ である。

$X=2^{C m^2}$ とし、高さ $X$ 以下の整数解が張る有理部分空間を $V_X\subseteq W_m$ とする。[第12稿 (25)](../FibonacciTwelve/README.md) で $w_0=10m$, $w_i=0$ ($i\ge1$) とすると
$$
 \limsup_{m\to\infty}\frac{\dim W_m-\dim V_X}{m}
 \le \frac{1000\log_2\phi}{C\pi^2}\sum_{j=1}^{100}\frac1{j^2}.
$$
右辺が $1/781250$ 未満となるよう定数 $C$ を固定する。$B_0>m/781250$ より、十分大きな $m$ で余次元は $B_0$ 未満である。飽和格子の還元は包含と次元を保ち、射影で次元差は増えない。よって $T_{b_0}V_X$ の飽和格子にも同じ射影が法5で非零となる元がある。§2 の丸めを使うと、対数高さ $C m^2+O(\log m)$ 以下で $s_{b_0}<B_0$ を満たす入力が得られる。

ここで $e=100$, $p=h=1$, $J_0=\lfloor m/424\rfloor$ とする。$101B_0\le101m/156250<J_0-\lceil\sqrt{J_0}\rceil$ が十分大きな $m$ で成り立つ。[第15稿 (79)–(80)](../FibonacciFifteen/README.md) と §2 によって、$z$ 次数 $m+106J_0+1\le3m/2$、原点の位数 $10m$ 以上、対数高さ $O(m^2)$ で所要の $R_m$ を得る。□

## 4　重複度を指定する

命題の 1 を仮定し、$\tau'$ を先に固定する。1 の $\tau$ は
$$
 101(3\tau+400 C_0\tau^2)<\tau'
$$
となるように選ぶ。対応する $e,p$ を固定し、1 の無限列上で $n$ を増やす。[第15稿 §5](../FibonacciFifteen/README.md) の $hB/n$ の下極限の評価より、十分大きな $n$ で $s_b<hB$ となる。(80) と §2 から $T_bQ$ が整係数かつ $5\nmid Q(1,0)$ であり
$$
 \deg_z Q\le n+\lceil8\tau n\rceil,\qquad
 \deg_Y Q\le e,\qquad
 \operatorname{ord}_0 Q(z,f(z))\ge5n-p+1,\qquad
 \log_2\|Q\|_1\le3\tau n^2/e
$$
となる $Q$ がある。最後の評価には $\tau+(2\tau+2\tau^2)\log_2\phi<3\tau$ を使った。

次のように取る。
$$
 \begin{aligned}
 m&=\lceil20\tau n/e\rceil,\qquad A=Q R_m^e,\\
 n_1&=n+\lceil8\tau n\rceil+\lceil3em/2\rceil,\qquad e_1=101e.
 \end{aligned}
$$
$A$ の二次数は $(n_1,e_1)$ 以下で、$T_dA$ は $0\le d\le\min(b,b_0)$ の全てで整係数となり、$5\nmid A(1,0)$ である。また
$$
 \operatorname{ord}_0 B_0(A)-5n_1
 \ge (5/2)em-40\tau n-O_e(1)\ge10\tau n-O_e(1).
$$
ここで $B_0(A)=A(z,f(z))$ である。$n_1/n\to1+38\tau$ なので、例えば $\delta=\tau$ として十分大きい $n$ で $\operatorname{ord}_0 B_0(A)\ge(5+\delta)n_1$ となる。一方、係数絶対値和の劣乗法性から
$$
 \limsup_{n\to\infty}\frac{e_1\log_2\|A\|_1}{n_1^2}
 \le101(3\tau+400 C_0\tau^2)<\tau'.
$$

$b$ の定義と補題から
$$
 \liminf_{n\to\infty}\frac{5^{b+1}}n
 \ge\frac{\tau(p-h+1)}{5e(e+1)},\qquad
 \frac{5^{b_0+1}}n>\frac{20\tau}{781250e}.
$$
従って、$c>0$ を両方の右辺より小さく固定すれば、十分大きい $n$ で $5^{\min(b,b_0)+1}\ge c n$ である。ここで $0<\eta<1$ を
$$
 (1-2\eta e_1)(5+\delta)\ge5,\qquad 2\eta/e_1<c
$$
となるように固定する。この選択は $e',n'$ に依存しない。

十分大きい整数 $e'$ を任意に取り、$k=\lfloor e'/e_1\rfloor$, $n'=kn_1$, $P'=A^k$ と置く。$k$ は $n$ に依存しない。二次数は $(n',e')$ 以下で、$5\nmid P'(1,0)$ である。$n_1/n\to1+38\tau<2$ だから、十分大きな $n$ で
$$
 5^{d+1}\le\eta n'/e'\quad\Longrightarrow\quad
 5^{d+1}\le\eta n_1/e_1<c n\le5^{\min(b,b_0)+1}.
$$
従って指定した全ての $d$ で $T_dP'$ は整係数である。

$0\le i<\lfloor\eta e'\rfloor$ なら $i/k<2\eta e_1<1$ となる。$B_i(A^k)$ の積の展開では少なくとも $k-i$ 個の因子が $B_0(A)$ である。従って原点の位数は
$$
 (k-i)(5+\delta)n_1\ge (1-2\eta e_1)(5+\delta)n'\ge5n'
$$
以上である。高さについても
$$
 \frac{e'\log_2 H(P')}{(n')^2}
 \le \frac{e'}{k e_1}\frac{e_1\log_2\|A\|_1}{n_1^2}.
$$
最初の因子は $e'\to\infty$ で1に近づき、第二の因子の $n$ に関する上極限は $\tau'$ 未満である。よって十分大きな各 $e'$ で、1 の無限列上の十分大きい $n$ 全てについて右辺は $\tau'$ 未満となる。固定した $k$ のもとで $n'=kn_1$ は無限に多くの値を取る。以上で 2 を得た。□

この議論で §3 の大きな固定定数を許せたのは、補うべき位数が $O(\tau n)$ で、その因子の対数高さが $O(\tau^2 n^2/e)$ に収まるためである。最初の $Q$ を得る段階では 1 の二条件を同時に使っている。従って補正因子だけでは (85) の実現には至らない。

## 5　重複度、幅、許容誤差を含まない一つの極限

$p=1$ にできることを利用して、目標を一つの行と一つの法に固定する。$n\ge5e^2$ に対して
$$
 b_*(n,e)=\lfloor\log_5(n/e^2)\rfloor-1,\qquad
 A^*_{a,(i,j)}=[z^a]z^i(5^{b_*}f(z))^j
 \quad(0\le a<5n,\ 0\le i\le n,\ 0\le j\le e).
$$
行 $c$ は $c_{ij}=\mathbf1_{j=0}$、$N=(n+1)(e+1)$ とし、
$$
 M_e(n)=\min_{x\in\mathbb Z^N,\ A^*x=0,\ 5\nmid cx}\|x\|_\infty,
 \qquad
 D_e(n)=\operatorname{dist}_\infty(c,\operatorname{row}_{\mathbb R} A^*+5\mathbb Z^N)
$$
とする。空集合の最小値と $-\log_2 0$ は $+\infty$。$A^*$ は [第14稿](../FibonacciFourteen/README.md) の $A^{(4)}$ と切断次数も列の倍率も異なる。

**系**　次の極限は存在し、有限である。
$$
 \boxed{\displaystyle
 \Gamma=\inf_{e\ge1}\liminf_{n\to\infty}\frac{e\log_2 M_e(n)}{n^2}
 =\lim_{e\to\infty}\liminf_{n\to\infty}\frac{-e\log_2 D_e(n)}{n^2}.} \tag{94}
$$
[第15稿 (85)](../FibonacciFifteen/README.md) の所定の量化での成立は $\Gamma=0$ と同値である。

**証明**　$R(z,y)$ を $x$ の表す多項式、$P(z,Y)=R(z,5^{b_*}Y)$ とする。すると $A^*x=0$ は $P(z,f(z))$ が $5n$ 次以上で消える条件であり、$cx=P(1,0)$ である。$H(R)\le H(P)\le5^{b_*e}H(R)$ で、固定 $e$ に対しこの対数差は $O_e(\log n)$。
$T_{b_*}P$ が整係数で $5\nmid P(1,0)$ という条件の最小高さを用いても、(94) の内側の下極限は同じである。これを $g_e$ と書く。

$E\ge e$, $k=\lfloor E/e\rfloor$ とし、$P^k$ を次数 $(kn,E)$ で使う。$kn/E^2\le n/e^2$ より $b_*(kn,E)\le b_*(n,e)$ なので整係数性は保たれる。$H(P^k)\le(NH(P))^k$ より、まず $n\to\infty$ として $g_E\le E g_e/(ke)$。従って $\lim_Eg_E=\inf_e g_e$ である。有限性は §3 の補正因子から従う。実際、$e$ を十分大きく固定して $k=\lfloor e/100\rfloor$、$m=\lceil n/(2k)\rceil$ とすれば、$R_m^k$ は $z$ 次数が $3km/2\le n$、接触次数が $10km\ge5n$ で、$n/e^2\le m/781250$ も成立する。従って $g_e\le C_0 e/(4k)$ である。

[第14稿 (58)–(59)](../FibonacciFourteen/README.md) を $A^*,c,5$ に適用すると、有限の場合には $-\log_2 D_e(n)=\log_2 M_e(n)+O(N)$、無限の場合には $D_e(n)=0$。この誤差は固定 $e$ で $e/n^2$ を掛けると消える。これが (94) を示す。

§1 の命題の 2 で $e'$ を $1/\eta$ 以上に取れば $n'/(e')^2\le\eta n'/e'$ なので $d=b_*(n',e')$ が使える。従って 1 から $\Gamma=0$ が従う。逆に $\Gamma=0$ なら $g_e<\tau$ となる $e$ を固定し、無限に多くの $n$ で上記の $P$ を高さ上限内に取れる。第15稿の $p=1$ での $b$ は $5^{b+1}\le\tau n/(e(e+1))\le n/e^2$ より $b\le b_*$。従って $T_bP$ は整係数で $5\nmid P(1,0)$、特に $s_b=0$ となる。□

ここで $\Gamma=0$ は未証明である。$D_e(n)$ の定義には、求める短い解を事前に与える必要がない。元の (85) で選んだ同じ $e,p,n$ のまま $s_b$ を 0 に変えられるとは述べていない。
