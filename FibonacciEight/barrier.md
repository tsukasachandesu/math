# 対数関数との比較による共通零点の重複度の増幅

**結論。** 第7稿の小さい整数解の族 $\mathcal P(a)$ をそのまま用いて、原点での消滅条件がどの係数まで続くかを明示的に評価する。原点で $BW$ 次の消滅が必要なら、下の式 (2) の $M_B$ まで使える。$a$ と $B$ をともに $T^{-2/3}$ の定数倍にすると、固定共通因子と移動する共通零点のいずれにも、幅 $\asymp T^{-2/3} W/e$ で重複度の比 $M_B/e\asymp T^{-2/3}\exp(-K T^{1/3})$ が必要になる。第7稿の当初の比は $p/e\sim\exp(-T)$ である。

以下は第6稿・第7稿の紙上の結果を前提とする追加の証明案であり、Lean による形式検証は済んでいない。移動幅に応じて必要な重複度を強める。これらを満たす一つの軌道の排除、全項和の超越性、$\gamma=0$ はいずれも未解決である。

## 1　族と量化

$F_1=F_2=1$, $F_{n+2}=F_{n+1}+F_n$ とし、

$$
 \phi=(1+\sqrt5)/2,\quad q=-\phi^{-2},\quad
 f(z)=\sum_{n\ge1}z^n/F_n,\quad S=f(1),\quad K_0=\mathbb Q(\sqrt5).
$$

$\log$ は自然対数、$\log_\phi$ は底 $\phi$ の対数である。整数 $e$ は $Y$ 次数の上限であり、指数関数を $\exp$ で表す。

[第7稿の族の定義](../FibonacciSeven/orbit_length.md#L100-L123)に従い、$T\ge30$ と $2/T\le a\le1/10$ を固定し、次に整数 $e$ を十分大きく固定し、最後に整数 $W$ を大きくする。$a$ は $T$ とともに変えてよい。$C=1-a$、$p=\lfloor(e+1)\exp(-T)\rfloor\ge1$ とする。$\mathcal P(a)$ は内容が 1 で、$Y$ の係数が $\mathbb Q[z]$ 上で互いに素な整数多項式 $P$ のうち、

$$
 \begin{gathered}
  1\le n=\deg_z P\le aW,\quad p\le r=\deg_Y P\le e,\qquad
  \log_\phi H(P)\le 2W^2/(aeT^2)+W^{3/2},\\
  w_i=\operatorname{ord}_0 [Y^i]P(z,f(z)+Y)\ge CW\qquad(0\le i<p)
 \end{gathered}
$$

を満たすものの全体である。$H(P)$ は係数絶対値の最大値とする。$i>r$ では $w_i=+\infty$ とする。この族の非空性は上記リンクの個数評価による。

以下で使う実数を

$$
 R=\frac{aC^2}{2}e,\quad U=\log(R/p)+\sqrt2,\quad
 h=\frac{2}{aeT^2},\quad \kappa=\frac3{\pi^2}
$$

と置く。添字と対応する正整数を $t=i+1$ と書く。$p<R<e$、$0<U<T$ が成立する。実際、$R/p\ge 0.405\exp(T)/T$ であり、$p\ge(e+1)\exp(-T)/2$ から $R/p\le0.1\exp(T)$ である。

**命題 1。** $p\ge2T$ を満たす $e$ を固定する。十分大きい全ての $W$ で、全ての $P\in\mathcal P(a)$ に対して

$$
 \boxed{\quad \frac{w_{t-1}}W\ \ge\ \frac C U\log(R/t)\qquad(p<t<R).\quad}                 \tag{1}
$$

従って $a<B<C$ なら、

$$
 \boxed{\quad
 M_B=\max\left\{p,\left\lfloor R\exp(-BU/C)\right\rfloor\right\},
 \qquad M_B\le r,\qquad w_i\ge BW\quad(0\le i<M_B).
 \quad}                                                        \tag{2}
$$

実際、$w_r=\operatorname{ord}_0[Y^r]P(z,Y)\le aW$ なので、(1) と当初の条件から最後の二つの主張が従う。

## 2　離散不等式と比較関数

[第7稿の有限素点の評価](../FibonacciSeven/lower.md#L35-L111)から出発する。$W\to\infty$ の列に沿い、部分列を取って $r$ を一定とし、$x_i=\lim\min(1,w_i/W)$、$0\le i\le e$ とする。このとき $x_i\ge C$ ($i<p$)、$0\le x_i\le1$ であり、

$$
 A_i(x)=\kappa\left(
 \sum_{j<i}\frac{(x_j-x_i)_+^2}{(i-j)^2}
 -\sum_{j>i}\frac{(x_i-x_j)_+^2}{(j-i)^2}
 \right)\le h,\qquad u_+=\max(u,0).                            \tag{3}
$$

実際、次数上限 $n_*=\lfloor aW\rfloor$ なら $w_0\ge2n_*+1$ で、引用先の非零行列式から $\sum_{i=0}^r w_i\le(r+1)(n_*+r^2)$ となる。切断前の極限を $i\le r$ で取れる。有限素点の下界と $|z|=1$ におけるコーシーの係数評価を合わせ、$n_*^2/W^2$ を掛ければ (3) を切断前かつ実次数までの列に得る。$w_i/W$ の上限を 1 に切って $i>r$ を 1 で埋めると、$x_i=1$ なら $A_i(x)\le0$。$x_i<1$ なら左の正の和は増えず、差し引く和は変わらない。

比較関数を

$$
 z_{t-1}=\begin{cases}
 C & 1\le t\le p,\\
 (C/U)\max(0,\log(R/t)) & p<t\le e+1
 \end{cases}
$$

と置く。核心は

$$
 A_{t-1}(z)>h\qquad (p<t<R) .                                 \tag{4}
$$

これが成り立てば、$x_i-z_i$ の負の最小値は存在しない。もしあれば $p<i+1<R$ で達成され、$x_j-x_i\ge z_j-z_i$ が全 $j$ で成り立つため $A_i(x)\ge A_i(z)>h$ となる。同じ理由で、この開区間では $x_i=z_i$ も起きない。$e$ は固定され添字は有限個なので、反例列を取るとこの狭義不等式に反する。これで実際の $W$ について (1) が従う。

### 2.1　左側の和

以下 $p<t<R$ とし、共通因子 $\kappa C^2/U^2$ を外す。$L_t=\log(t/p)>0$、$F_t(s)=\log^2(t/s)/(t-s)^2$ と置き、$s=t$ には連続値 $1/t^2$ を入れる。左側の和は

$$
 (L_t+\sqrt2)^2\sum_{s=1}^p\frac1{(t-s)^2}
       +\sum_{s=p+1}^{t-1} F_t(s).
$$

最初の和で $\sum_{s=1}^p(t-s)^{-2}$ は増加関数の右端和なので、$I=\int_0^p(t-s)^{-2}ds=p/(t(t-p))$ 以上である。他方、$[0,p]$ で重み $(t-s)^{-2}$ は増加し、$\log^2(t/s)$ は減少する。その加重平均は単純平均以下である。実際、各関数の二点での値の差を掛け合わせると非正であり、これを二重積分すればよい。従って

$$
 \int_0^p F_t(s)\,ds\le I\int_0^1 (L_t-\log u)^2du=I(L_t^2+2L_t+2).
$$

このため最初の和は $\int_0^p F_t(s)\,ds$ を少なくとも $2(\sqrt2-1)L_t I$ 上回る。ここで

$$
 \frac{L_t}{1-\exp(-L_t)}\le L_t+1<T\le 2(\sqrt2-1)p             \tag{5a}
$$

とする。最初の不等式は $\exp(L_t)\ge1+L_t$、次は $L_t<U-\sqrt2<T-\sqrt2$ であり、最後は例えば **$p\ge2T$** なら成り立つ。すると $2(\sqrt2-1)L_t I\ge L_t^2/(t-p)^2=F_t(p)$ となる。$F_t(s)$ は $s$ について減少するので、余裕の分で $[p,p+1]$ の積分を覆える。残る $[p+1,t]$ では左端和を使えばよい。$t=p+1$ ならこの最後の区間は長さ 0 である。結局

$$
 (L_t+\sqrt2)^2\sum_{s=1}^p\frac1{(t-s)^2}
       +\sum_{s=p+1}^{t-1} F_t(s)
       \ \ge\ \int_0^t F_t(s)\,ds.                               \tag{5}
$$

### 2.2　右側の和

右側で差し引く和は

$$
 \sum_{s=t+1}^{e+1}\frac{\min(\log(s/t),\log(R/t))^2}{(s-t)^2}
 \le \int_t^\infty\frac{\min(\log(s/t),\log(R/t))^2}{(s-t)^2}\,ds .   \tag{6}
$$

ここでも被積分関数は減少する。(5)、(6) の単調性には、$\log$ の差商

$$
 \frac{\log s-\log t}{s-t}=\int_0^1\frac{du}{t+u(s-t)}
$$

が各変数について減少することを使える。上で切った後の $s\ge R$ の部分も減少する。

(6) の上限の積分で $\min$ を外したものは、変数変換 $s\mapsto t^2/s$ により (5) の積分に等しい。この切断で節約する量は、部分積分により

$$
 \begin{aligned}
 J(t)&=\int_R^\infty
    \frac{\log^2(s/t)-\log^2(R/t)}{(s-t)^2}\,ds
   =2\int_R^\infty \frac{\log(s/t)}{s(s-t)}\,ds \\
 &\ge 2\int_R^\infty \frac{\log(s/R)}{s(s-R)}\,ds
   =\frac2R\int_0^1\frac{-\log u}{1-u}\,du=\frac{\pi^2}{3R}.
 \end{aligned}                                                 \tag{7}
$$

不等式には差商の単調性を再び用いた。最後の等式は幾何級数と $\sum_{j\ge1}j^{-2}=\pi^2/6$ による。

### 2.3　定数の確認

(5)–(7) より

$$
 A_{t-1}(z)\ge\frac{\kappa C^2}{U^2}\frac{\pi^2}{3R}
  =\frac{2}{aeU^2}>\frac{2}{aeT^2}=h.                           \tag{8}
$$

これで (4) が示され、命題 1 の証明が完了する。離散不等式の比較には $p\ge2T$ で十分である。族の非空性と第4節の幾何学的構成には、引用先に従い十分大きい $e$ を取る。原点の条件を実際の整数解に移すための $W$ の有効な下限は与えていない。

## 3　固定共通因子への適用

$D\ge4$ を固定し、$S$ が次数 $d\le D$ の代数的数だと仮定する。$G$ をその $\mathbb Q$ 上の首一最小多項式とする。[第7稿の移動](../FibonacciSeven/bridge.md#L36-L59)を

$$
 T_i(z)=f(z)-f(q^i z),\qquad
 D_i(z)=\prod_{\min(0,i)\le j<\max(0,i)}(1-\phi^{-1}q^jz)
$$

と記す。$T_i$ は有理関数で、$T_{i+1}-T_i=\sqrt5\,\phi^{-1}q^i z/(1-\phi^{-1}q^i z)$ である。$\delta>0$、$a<B<C$ とし、

$$
 H_\delta=\frac2{aT^2}+a\delta+\frac{\delta^2}2,\qquad
 \boxed{\ B>a+\delta+\sqrt{D H_\delta}\ }.                      \tag{9}
$$

このとき、全ての $P\in\mathcal P(a)$ と $|i|\le\lfloor\delta W/e\rfloor$ について

$$
 \operatorname{mult}_{(q^i,S-T_i(1))}P\ge M_B,\qquad
 G(Y)^{M_B}\mid D_i(1)^rP(q^i,Y-T_i(1))\quad\text{in }K_0[Y].   \tag{10}
$$

**証明。** 全次数 $b+c<M_B$ のハッセ微分 $P^*=\partial_z^{[b]}\partial_Y^{[c]}P$ を取る。$P(z+U',f(z)+V)$ の $U'^b V^c$ 係数を求めるとき、$[Y^j]P(z+U',f(z+U')+Y)$ に $(V+f(z)-f(z+U'))^j$ を掛けるため $j\le b+c$ だけが寄与する。よって $P^*(z,f(z))$ の原点の位数は $BW-M_B+1$ 以上である。

[第7稿の命題4の証明](../FibonacciSeven/orbit_length.md#L145-L193)に従う。$n_*=\lfloor aW\rfloor$、$u_i=\phi^{\operatorname{sgn}(i)\lfloor |i|n_*+ei^2/2\rfloor}$ とし、

$$
 Q_i(z,Y)=u_i D_i(z)^e P^*(q^iz,Y-T_i(z)).
$$

両実埋め込みで対数高さは $(H_\delta+o(1))W^2/e$ 以下であり、$z$ 次数は $(a+\delta)W$ 以下である。微分の費用は $O_e(\log W)$ である。$Q_i(z,f(z))$ の原点での位数には同じ下界を使える。正負の両方で、引用先の負方向の最大値原理を半径 $\phi^{2v}$、$v$ を $(B-a-\delta)W/e$ の最近接整数として適用すると

$$
 \log_\phi|Q_i(1,S)|\le
 (H_\delta-(B-a-\delta)^2+o(1))W^2/e .
$$

このとき $D_v^e$ を掛け、最初の $v$ 個の極を払う。境界での寄与は $ev^2-2v((B-a-\delta)W-O_e(1))$ 以下に $o(W^2/e)$ を加えた量である。

$Q_i(1,S)\ne0$ なら、$S$ の固定分母の $e$ 乗を払って $K_0(S)$ で整数ノルムを取る。$\sqrt5\in\mathbb Q(S)$ なら指定した一埋め込み、そうでなければ $S$ を固定する二埋め込みで上の利得を使える。後者では共役が $i,-i$ を符号を除いて交換する。従って $dH_\delta\ge(B-a-\delta)^2+o(1)$ となり (9) に反する。全微分の零性から重複度が従う。対称区間を用いたので、$K_0$ 上の最小多項式とその共役の双方が対応する重複度で現れ、分離性により $G^{M_B}$ が割り切る。$P$ の係数の原始性により各特殊化は非零である。□

### 元の対称区間を保つ具体値

以下では各行で $D,T$ を固定してから $e,W$ を順に大きくする。$B$ は原点で必要な位数を $W$ で割った値である。

| $D$ | $a$ | $T$ の下限 | $\delta$ | $B$ | $D H_\delta$ の上限 | $(B-a-\delta)^2$ の下限 |
|---|---|---|---|---|---|---|
| $D\ge100$ | $1/10$ | $20\sqrt D$ | $1/D$ | $0.51$ | $0.155$ | $0.16$ |
| $D\ge100$ | $1/(10\sqrt D)$ | $20D^{3/4}$ | $13/(20\sqrt D)$ | $0.65$ | $0.32625$ | $0.330625$ |
| $D\ge4$ | $1/10$ | $20\sqrt D$ | $1/(2D)$ | $0.59$ | $0.13125$ | $0.133225$ |

最初の二行は第7稿の対称区間を維持する。三行目では幅を半分にする。いずれも $aT\ge2$ で (9) が成り立つ。例えば一行目の $B/C=17/30$ なので、$e\to\infty$ とした後の $M_B/e$ は十分大きな $T$ で $0.0405^{13/30}\exp(-17(T+\sqrt2)/30)$ になる。

## 4　移動する共通零点への適用

$\gamma$ は[第7稿の高さ判定](../FibonacciSeven/README.md#L25-L55)における下限である。$\gamma>0$ を仮定する。$a<B<C$ と $\delta>0$ について、ある $u$ と整数 $b\ge3$ が

$$
 3(a+\delta)<u<B/2,\qquad bH_\delta/u^2<\gamma                \tag{11}
$$

を満たすとする。十分大きい $e$、次いで十分大きい全ての $W$ について、$|x-1|_5<1$ となる共通中心 $(x,\beta)$ があり、

$$
 \operatorname{mult}_{(q^ix,\,\beta-T_i(x))}P\ge M_B
 \quad(P\in\mathcal P(a),\ |i|\le\lfloor\delta W/e\rfloor).     \tag{12}
$$

$\beta=\infty$ も含め、各 $P$ は自身の $Y$ 次数で斉次化する。

**証明。** [第7稿の定理1](../FibonacciSeven/orbit_length.md#L5-L56)および[系5](../FibonacciSeven/orbit_length.md#L197-L222)の構成で、全次数 $<M_B$ の微分まで行を増やし、出力二次数を $(\lfloor uW\rfloor,be)$ とする。(2) から各行の原点での位数は $BW-M_B+1\ge 2\lfloor uW\rfloor+1$ となる。増やした行の零点スキームは元の有限スキームの閉部分スキームである。[ガウス付値の構成](../FibonacciSeven/gauss_orbit.md#L143-L204)には微分しない行を使える。$m=\lfloor\delta W/e\rfloor$、$d_m=\lfloor aW\rfloor+em$ とすると、$3d_m\le\lfloor uW\rfloor$、$be\ge3e$ により次数制御も成り立つ。差商のための補助定数は $e,T,\delta$ を固定した後に選べる。

円板内に共通点がない $W$ が無限にあれば、同じ行の割り算と整数格子への降下を用い、両実埋め込みの高さを単数でそろえて

$$
 \gamma\le\lambda_{be}\le bH_\delta/u^2
$$

を得る。これは (11) に反する。円板内で全ての移動の分母が単元なので (12) が従う。なお、有限中心が一つもないときには、引用した定理1の証明により、増やした行の局所環で $v=1/Y$ の冪零指数 $t_x>(b-3)e+1$ の点が必要になる。□

例えば、$a=1/10$、$\delta=\min(1/32,\gamma/4)$ なら $B=0.79$、$u=0.394$、$b=3$ でよい。実際 $3(a+\delta)\le0.39375$、$2u=0.788$ であり、$3(0.1\delta+\delta^2/2)/u^2<0.56\gamma$ なので $T$ を十分大きくすればよい。

## 5　幅を変えて重複度を上げる

正定数 $A,L,K$ を固定し、

$$
 s=T^{-2/3},\qquad a=As,\qquad \delta=Ls,\qquad B=Ks,\qquad
 H_*=2/A+AL+L^2/2
$$

とする。大きい $T$ で $2/T\le a\le1/10$ かつ $H_\delta=s^2 H_*$ である。

* 固定した $D$ で $S$ が次数 $D$ 以下の代数的数なら、$K>A+L+\sqrt{D H_*}$ により (9) が成立し、(10) が必要になる。
* $\gamma>0$ の場合、$K>\max(6(A+L),\sqrt{12H_*/\gamma})$ とすれば、$b=3$、$u/s$ を $\max(3(A+L),\sqrt{3H_*/\gamma})$ と $K/2$ の間に選んで (11) が成立し、(12) が必要になる。

特に $A=L=1$ なら、順に $K>2+\sqrt{7D/2}$、$K>\max(12,\sqrt{42/\gamma})$ でよい。小さな正定数 $L$ を許すなら、固定した $D$ の場合は $A=(D/2)^{1/3}$ で $K>3(D/2)^{1/3}$、移動する場合は $A=(2/(3\gamma))^{1/3}$ で $K>6(2/(3\gamma))^{1/3}$ の任意の値を取り、その後 $L$ を十分小さく選べる。これは $L\downarrow0$ での上記の十分条件の最適化である。

各 $T$ について先に $e\to\infty$ とすれば、$p/e\to\exp(-T)$ より

$$
 \lim_{e\to\infty}\frac{M_B}{e}
 =\max\!\left\{\exp(-T),
      \left(\frac{aC^2}2\right)^{1-B/C}\!
      \exp\!\left(-\frac BC(T+\sqrt2)\right)\right\}.
$$

よって

$$
 \boxed{\quad \lim_{e\to\infty}M_B/e
      \sim (A/2)T^{-2/3}\exp(-K T^{1/3})\quad(T\to\infty).\quad}    \tag{13}
$$

実際 $BT/C=KT^{1/3}+O(T^{-1/3})$、$(B/C)\log(aC^2/2)=o(1)$ である。長さは $2\lfloor L T^{-2/3}W/e\rfloor+1$ となる。

**量化上の注意。** (13) は $D$ または $\gamma$ と $A,L,K$ を固定しての漸近式である。$D$ と $T$ を同時に動かすときは (2)、(8)、(9) をその都度確認する。特に $p\ge1$ だけで (8) の証明で使う (5a) は保証されない。$W$ の極限を取る間、$T,e$ と微分の階数は固定される。異なる $T$ で $a$ を変えた族には包含を仮定しない。移動する共通中心は $W$ ごとに変わり得る。

## 6　変分法との関係と残る課題

[第6稿付属資料](../FibonacciSix.zip)の `previous/fourth_count.md` §2 と `sixth_dualrank.md` §§6–7 では、$A_i$ を三乗の差の和の負の偏微分として、最小解との比較と対数尺度での極限を扱う。そこでの発想を用い、ここでは (4) を満たす比較関数を直接与えた。最小解の一意性や極限形の決定は使わない。

$a$ と $0<\theta<1$ を固定し、$m_\theta=\lfloor p\exp(\theta T)\rfloor$ と置く。(1) より、$e$ を大きくした後の $t=m_\theta$ での下界は

$$
 C\,\frac{(1-\theta)T+\log(aC^2/2)}
             {T+\log(aC^2/2)+\sqrt2}\longrightarrow C(1-\theta).
$$

従って $a=1/10$ の固定比率での下界 $0.9(1-\theta)$ も再現する。添付『Fibonacci_research.md』§2 の変分法で評価できる実次数 $r/e$ の正の定数下界をここでは主張しない。今回の比較式の利点は、$a$ と必要な $B$ をともに小さくした (13) でも誤差を確認できる点にある。

最後に、(13) の比は依然として 0 に収束する。固定した代数次数 $d$ について、必要条件 $d M_B\le e$ だけでは矛盾しない。また、移動する中心を排除するには、この幅での全ての共通零点を同じ $W$ の行で調べることが一つの方法となる。固定共通因子の場合は $G$ が $W$ に依存しないため異なる $W$ を併用できる。いずれの場合も有限個の小さな $W$ の検算だけでは、任意に大きい $W$ についての結論は出ない。
