# 高さ制限を外した法 5 の像と、剰余を指定するための整数指数

[第12稿 §§3, 6, 7](../FibonacciTwelve/README.md) の原点での条件を保ちながら、法 5 で非零となる剰余の高さを評価する。[固定素数の章 §10](../FibonacciTwelve/fixed-prime.md) の両側ローラン級数と [第7稿](../FibonacciSeven/lower.md) の半線形移動を使う。紙上の証明で、Lean では未検証である。

## 設定と結論

この章では $W$ を原点の消滅条件の個数、$\mathcal I_s$ をその条件を並べた線形写像の像格子、$\mathcal K_s$ を変数変換後の整数核とする。添字 $s$ は $z$ 次数の上限である。

$T\ge12$、$m=\exp T$、$e=\lceil T^2m\rceil$、$D\ge1$ を固定する。
$w_i=\lceil(4n+1)(1-\log(i+1)/T)_+\rceil$、$W=\sum_iw_i$ とし、第12稿の許す $b\ge0$、$B=5^{b+1}$ を取る。特に $B\le n/((e+1)(e+2)D^2)$。
$f(z)=\sum_{k\ge1}z^k/F_k$、$F=5^bf$ とする。$Y$ 次数を $a$、$z$ 次数を $s$ で抑えた整数多項式上で

$$
 \mathcal J(P)=\big([Y^i]P(z,F+Y)\bmod z^{w_i}\big)_i,\qquad
 \mathcal I_s=\mathcal J(\mathbb Z[z,Y]_{s,a}),\qquad \mathcal K_s=\ker \mathcal J\cap\mathbb Z[z,Y]_{s,a}
$$

と置く。$a\ge\max\{i:w_i>0\}$ とする。$\mathcal I_\infty=\mathcal I_{w_0-1}$ である。
$a=e$ の場合、$\mathcal K_n$ は第12稿の変換 $T_b$ を施した後の全有理核と整数格子の交わりである。

$R_B$ を $z^B-1$ で割った余りの係数列を取る作用素とし、$a=e$ で $\mathcal L=R_B\mathcal K_n\subseteq\mathbb Z^c$、$c=(e+1)B$ とする。法 5 では $z^B-1=(z-1)^B$ なので、$R_BU\not\equiv0$ が求める低次成分の条件である。

**命題10**　絶対定数 $C_1$ が存在し、十分大きい $n$ で次が成立する。$a_0=50\lceil2m\rceil$ とする。

$$
 \dim_{\mathbb F_5}(\mathcal L\bmod5)\ge (e-a_0+1)B,
 \qquad
 \frac{\log[\mathbb Z^c:\mathcal L]}{c}
 \le C_1\frac{n^2}{eT^3}+O_T(n\log n).
$$

従って、ある $U\in\mathcal K_n$ について $R_BU\not\equiv0\pmod5$ かつ

$$
 \log\|R_BU\|_\infty\le C_1\frac{n^2}{eT^3}+O_T(n\log n)
$$

を得る。$n\to\infty$ を先に取り、その後 $T\to\infty$ とする。ここで評価したのは剰余だけである。

## 1　全素数で使える局所補題

$\phi=(1+\sqrt5)/2$、$t=\phi^{-1}$、$q=-t^2$、$\sigma P=P(qz,Y-5^b\sqrt5\,tz/(1-tz))$ とする。$F(z)-F(qz)=5^b\sqrt5\,tz/(1-tz)$ を用いる。
素数 $\ell$ に対し $\mathbb Q_\ell(\sqrt5)$ の整数環を $\mathcal O$、一様化元を $\varpi$、$v(\varpi)=1$ とする。以下の格子は必要に応じて $\mathcal O$ に拡大する。有限自由拡大であり、基本因子の付値は分岐指数倍になる。

$h=\lfloor W/(a+1)\rfloor$、$s\ge h+a^2$ とする。

$$
 L_\ell=\max_{1\le k\le w_0} v(F_k),\qquad
 C_\ell=\sum_{j=1}^a jv(5^b j\sqrt5).
$$

ある整数 $\lambda\ge0$、$\lambda\ll_a L_\ell+C_\ell$ について

$$
                   \varpi^\lambda \mathcal I_\infty\subseteq\mathcal I_s. \tag{A}
$$

**証明**　ガウス付値 $v_G$ は係数の最小付値である。負の方向に係数が零に近づき、全係数が有界な両側ローラン級数を使う。積の各係数の和は収束し、規格化して還元すれば剰余体上の通常のローラン級数になるので $v_G$ は乗法的である。付値零の元は、還元の逆元を持ち上げて等比級数で補正すれば逆元を持つ。この級数体は係数の一様ノルムに関して完備であり、有理関数体を含む。$z\mapsto qz$ は等長である。

任意の有理関数 $A(z)$ と正整数 $j$ について

$$
 v_G\left(A(qz)-A(z)-j5^b\sqrt5\,tz/(1-tz)\right)
 \le v(j5^b\sqrt5).
$$

実際、$k\to\infty$ かつ $q^k\to1$ となる部分列で $k$ 次係数を取る。$(q^k-1)[z^k]A$ は零に近づき、残りの項の付値は右辺に等しい。
$R$ の $Y$ 次数が $a$、最高次係数が $R_a$ なら、$R,\sigma R,\ldots,\sigma^aR$ の $Y$ 係数を行に並べた行列の行列式 $\Delta$ に対し

$$
                  v_G(\Delta)\le(a+1)v_G(R_a)+C_\ell. \tag{B}
$$

実際、$R/R_a$ を $Q$ として各行を首一にし、隣接する行の差を取ると $\sigma Q-Q$ の一つ小さい行列式になる。$[Y^{a-1}]Q=A$ とすれば、差の最高次係数は直前に評価した式である。これを反復する。

列数から $z$ 次数 $h$ 以下の非零の核元 $P$ があり、$v_G(P)=0$ とできる。$v_j=v_G([Y^j]P)$ とする。$v_r=0$ の添字から始め、より大きな $j$ で $v_j\le(a+1)v_r+C_\ell+3aL_\ell$ となるものがあれば $r$ をそれに替える。高々 $a$ 回で止まる。停止時の $\lambda=(a+1)v_r+C_\ell$ は所定の大きさである。

$$
                  R=Y^{a-r}\sum_{j\le r}[Y^j]P\,Y^j .
$$

$Y^{a-r}P$ は $w_i$ が非増加なので同じ消滅条件を満たす。捨てた項は $F$ を高々 $2a$ 回使っても出力の各係数が $\varpi^{\lambda+1+aL_\ell}$ の倍数になる。
$D_a=\prod_{l<a}(1-tq^lz)$ として $D_a^a\sigma^jR$、$0\le j\le a$ を行とする行列を $C$ とする。各行は整係数で次数 $h+a^2$ 以下、出力の全係数はやはり $\varpi^{\lambda+1+aL_\ell}$ の倍数である。これは代入後に $z\mapsto q^jz$ と $D_a^a$ 倍を行うからである。$D_a$ はガウス付値零なので (B) から $v_G(\det C)\le\lambda$。

任意の整係数の多項式行 $v$ に対し $u=\varpi^\lambda v C^{-1}$ は上の両側級数で係数が整である。$u_+$ を非負次数の部分として

$$
 \varpi^\lambda v-u_+ C=(u-u_+)C
$$

は左辺から非負次数、右辺から $h+a^2$ 未満の次数しか持たない整係数多項式である。$u_+$ は出力計算では $w_0$ 次未満の項だけを使う。逆代入 $Y\mapsto Y-F$ から $\varpi^{aL_\ell}\mathcal O^W\subseteq\mathcal I_\infty$ である。従って

$$
\varpi^\lambda\mathcal I_\infty\subseteq\mathcal I_s+\varpi^{\lambda+1+aL_\ell}\mathcal O^W\subseteq\mathcal I_s+\varpi^{\lambda+1}\mathcal I_\infty .
$$

$(\varpi^\lambda\mathcal I_\infty+\mathcal I_s)/\mathcal I_s$ に中山の補題を使えば (A) が従う。□

$\ell=5$ では $v(F_k)=2v_5(k)$ と $5^b\le n$ により $\lambda=O_a(\log n)$ である。

## 2　法 5 の像を作る

ここでは $a=a_0=50p$、$p=\lceil2m\rceil$ とする。$p$ は素数を表さない。$W\le(4n+1)m/T+O(m)$ なので $s=\lfloor n/2\rfloor$ で (A) を使える。この節では $\ell=5$、$v_5(5)=1$ とする。以下では整数 $M=O_T(\log n)$ を十分大きく取り $5^M\mathcal I_\infty\subseteq\mathcal I_s$ とする。

[第12稿 (34)](../FibonacciTwelve/README.md) で $f=C\log(1-tz)+R$、$C$ は単元である。$R$ は $5^{M+1}$ を法として

$$
 \widetilde R=J(z)/(1-tz)^H,\qquad
 H=4(M+1),\quad J\in\mathcal O[z],\quad\deg J\le H
$$

と書ける。同稿の係数 $v_5(a_j)\ge j/4$ により $R=\sum_{j\ge1} a_j\sum_{k\ge1}k^{j-1}(tz)^k$ を $j=H$ までで切ればよい。内側の和は $x/(1-x)$ に $x\,d/dx$ を $j-1$ 回作用させたものである。

$d=50$、$L=5^h$ を $0.9n/p$ 以下で最大の 5 のべきとする。よって $L>0.18n/p>n/(5(e+1)(e+2))\ge 5^b$ で $h>b$。部分分数分解

$$
 \frac1{\prod_{k=0}^L(X-k)^{d+1}}
 =\sum_{k=0}^L\sum_{j=0}^d \frac{c_{k,j}}{(X-k)^{j+1}},
 \qquad
 A(x,y)=\sum_{k,j}c_{k,j}x^k y^j/j!
$$

を使う。$A(\exp v,v)$ の $v^r$ 係数の $r!$ 倍は左辺の無限遠での $X^{-r-1}$ 係数である。よって原点次数は $(L+1)(d+1)-1$。

正規化した多項式

$$
 P(x,y)=(L!)^{d+1}5^{hd} A(x,y/(5^b C))
$$

は整係数で、剰余体上では $P(x,y)\equiv c_0(1-x^L)$、$c_0\ne0$ となる。実際、

$$
 c_{k,j}=\prod_{l\ne k}(k-l)^{-d-1}
 [u^{d-j}]\prod_{l\ne k}(1+u/(k-l))^{-d-1}.
$$

従って $[x^ky^j]P$ の付値は
$(d+1)v_5\binom Lk+(h-b)j-v_5(j!)$ 以上である。$j>0$ なら正で、$0<k<L$ でも正である。$k=j=0$ のとき、係数抽出で還元後に寄与するのは $l=L$ だけであり、$\binom{2d}d=\binom{100}{50}$ は 5 進単元である。$A(1,0)=0$ がもう一つの端点の符号を与える。

$x=1-tz$ と置き、

$$
 U(z,Y)=x^{Ha}\,P(x,Y-5^b\widetilde R)^p
$$

を作る。$Y$ 次数は $a$ 以下、$z$ 次数は $pL+Ha\le0.91n$ である。$R$ をそのまま使った式では $Y\mapsto F+Y$ を代入すると各因子の $Y$ 定数項が $A(\exp v,v)$ の定数倍になる。ここで $v=\log(1-tz)$ の原点次数は 1 である。$w_i>0$ なら $i<m$ なので、$Y^i$ 係数の原点次数は少なくとも

$$
 (p-i)((L+1)(d+1)-1)\ge (p/2)\cdot51L>4.59n .
$$

従って $\mathcal J(U)\in5^{M+1}\mathcal I_\infty$。実際、級数を代入する**前**に $\widetilde R$ と $R$ の差は $5^{M+1}$ の倍数であり、入力は $z^{w_0}$ で切れる。

(A) から $\mathcal J(U)=5\mathcal J(U_1)$ となる整係数多項式 $U_1$ を $z$ 次数 $s$ 以下に取れる。$U-5U_1$ は厳密な核元で、剰余体上の還元は $x^{Ha}c_0^p(1-x^L)^p$ である。$z=1$ で $x\equiv-1$、$L$ は奇数だからこれは単元である。ジェット写像の係数は有理数であり、整数核を $\mathcal O$ に拡大したものが局所整数核である。これは分母を払いスミス標準形を取れば分かる。$z$ 次数 $\lfloor0.91n\rfloor$ 以下の整数核の基底に対する係数を剰余体 $\mathbb F_5$ で合わせれば、同じ還元を持つ大域整数核元 $U_*$ が得られる。

最後に $(z-1)^kY^j U_*$、$0\le k<B$、$0\le j\le e-a_0$ を取る。$w_i$ が非増加で次数に余裕があるため、すべて $\mathcal K_n$ に入る。法 5 の余りで $U_*$ は $Y$ に依存せず $(z-1)^B$ を法として単元であるから、これらは独立である。これが像の次元の下界である。

## 3　整数指数

以下では $a=e$ とする。(A) より $\mathcal I_{n-B}$ は階数 $W$ を持つ。入力を $z^B-1$ で割った余りに移すと

$$
 \mathbb Z^c/\mathcal L\simeq\mathcal I_n/(z^B-1)\mathcal I_{n-B}.
$$

実際、左辺の剰余を持つ入力を選んでその出力を右辺に送る。入力の取り替えは $z^B-1$ 倍を足す操作であり、出力が右辺で零ならその操作で核元にできる。各切断級数上の $z^B-1$ 倍の行列式は $\pm1$。従って指数は $[\mathcal I_n:\mathcal I_{n-B}]$ である。

### 小さい周期

$\ell\ne2,5$ の初出添字を $u$、$h_\ell=v_\ell(F_u)$ とする。まず $u\le C_e\sqrt n$ および $2,5$ をまとめて扱う。ここで $C_e$ は後で十分大きく取る固定定数である。第12稿 §3 と同じく $v_\ell(F_{ku})=h_\ell+v_\ell(k)$、$\sum_{u\le C_e\sqrt n}\log F_u=O_e(n)$、$\log((4n+1)!)=O(n\log n)$ により、(A) の指数 $\lambda_\ell$ について

$$
 \sum_{\ell\ \text{この範囲}}\lambda_\ell\log\ell=O_e(n\log n).
$$

$2,5$ は $L_\ell=O(\log n)$ であり、$C_\ell$ は $\ell\le e$ または $\ell=5$ のときだけ必要になる。この群の $[\mathcal I_\infty:\mathcal I_s]$ への対数寄与は $O_e(W n\log n)$ である。

$\mathcal I_j$ の階数が $W$ になった後、$\ell$ ごとに $v_\ell([\mathcal I_j:\mathcal I_{j-1}])$ は非増加である。実際、出力の $z$ 倍が前の商から次の商への全射を与える。従って $s=\lfloor n/2\rfloor$ として

$$
 v_\ell([\mathcal I_n:\mathcal I_{n-B}])\le\frac B{n-s}v_\ell([\mathcal I_\infty:\mathcal I_s]).
$$

よって小さい周期の対数指数を $c$ で割った値は $O_e(n\log n)$ である。$B$ を最大に取る仮定も不要である。

### 中間の周期

$C_e\sqrt n<u\le 5n/e$ とする。$u\mid \ell\pm1$ より $C_e$ を大きく取れば $\ell>\max(e,w_0/u)$ である。$5^b$ は単元なので、局所指数の計算では $F$ を $f$ としてよい。$g=F_u f$ は $z^{w_0}$ を法として整係数で、ビネの公式により

$$
 g(z)\equiv\sum_{r u<w_0,\ r\ge1} t^{(r-1)u}\frac{z^{ru}}r\pmod\ell .
$$

従って剰余体上で $zg'(z)\equiv u z^u/(1-t^uz^u)\pmod{z^{w_0}}$。

$Y$ 次数を $d=\lfloor e/12\rfloor$ に狭めて、$g$ に対するジェット写像を剰余体上で考える。すべての $w_i>0$ の添字は $d$ 以下である。$z$ 次数 $h=\lfloor W/(d+1)\rfloor$ に非零の核元があり、$Y$ のべきを掛けて次数をちょうど $d$ にできる。これを $P$ とする。

$$
 \mathcal D=z(1-t^uz^u)\partial_z+u z^u\partial_Y
$$

は代入後の $z(1-t^uz^u)\partial_z$ に対応するので核を保つ。$P,\mathcal DP,\ldots,\mathcal D^dP$ は有理関数体上で独立である。実際、これらの全反復の線形包は $\mathcal D$ によって保たれる。そこに $Y$ について首一の $Y^j+a(z)Y^{j-1}+\cdots$ が入ると、$j>0$ ならば $\mathcal D$ の像は次数がちょうど $j-1$ である。$a'=-ju z^{u-1}/(1-t^u z^u)$ は単純極の留数が非零で不可能だからである。これで各次数を得る。最初の従属が起これば以後もその線形包から出ないので、最初の $d+1$ 行が独立である。

その係数を行に並べた正方行列 $C$ の次数は $h+du<n/2$ である。実際 $W\le(4n+1)m/T+O(m)$、$du\le5n/12$、$T\ge12$ である。任意の多項式行 $v$ に対し $vC^{-1}$ の無限遠での多項式部分を $Q$ とすれば、$v-QC$ は次数 $h+du$ 未満の多項式で、同じ出力を持つ。全次数を許すときの全射性は $Y\mapsto Y-g$ による。よって $g$ の写像は次数 $s$ で剰余体上全射、従って整数環上でも全射である。

入力を $P(z,F_uY)$ に戻すと第 $i$ 行の出力に $F_u^i$ が掛かる。一方、$f$ の各係数の分母の付値は高々 $h_\ell$ である。従って

$$
 \bigoplus_i \ell^{i h_\ell}\mathcal O^{w_i}
 \subseteq \mathcal I_s\subseteq\mathcal I_\infty
 \subseteq \bigoplus_i \ell^{-(e-i)h_\ell}\mathcal O^{w_i}.
$$

この範囲の $v_\ell([\mathcal I_\infty:\mathcal I_s])$ は $eWh_\ell$ 以下である。先ほどの単調性と $\sum h_\ell\log\ell\le\sum_{u\le5n/e}\log F_u\ll n^2/e^2$ から、対数指数を $c$ で割った値は

$$
 \ll \frac{e W}{n(e+1)}\frac{n^2}{e^2}\ll\frac{n^2}{eT^3}.
$$

### 大きい周期

最後に $u>5n/e$ とする。$\ell$ は十分大きい。$w_i>0$ なら $i<m$ なので $(e-i)u\ge w_i$。$f_0$ を $f$ の $u$ 次未満の部分として、整係数の $Y$ 首一多項式 $(Y-5^bf_0)^e$ は核に属する。

$z$ 次数に制限をつけない整数環上の核を $M$ とする。この $Y$ 次数上限 $e$ の係数空間を $M$ で割ったものは $\mathcal I_\infty$ であり、階数 $W$ の自由加群である。従って還元した核 $\bar M$ の余次元は $W$ である。ここでは有理係数を持つジェット行列自体を還元してはいない。

$h=\lfloor W/(e+1)\rfloor$ として、$\bar M$ の中に次数 $h$ 以下の非零の $P$ を取る。$Y$ 次数が $r<e$ なら $Y^{e-r}P$ も $\bar M$ に入る。実際、元の核への持ち上げを $Y^{e-r}$ 倍すると、$Y$ 次数が $e$ を超えた項の係数はすべて $\ell$ の倍数である。これを先ほどの首一多項式の整数環上の多項式倍で上から消して、次数が $e$ 以下になったところで止める。すべての操作は元の消滅条件を保ち、還元後には所定の式になる。以下ではこの置換を済ませて $P$ の $Y$ 次数が $e$ であるとする。

$D_e^e\sigma^j P$、$0\le j\le e$ は $\bar M$ に属する。これらは剰余体上の有理関数体で独立である。実際、(B) の降下で必要な非消滅は $a(qz)-a(z)=j5^b\sqrt5\,tz/(1-tz)$ が不可能なことによる。ここで $1\le j\le e<\ell$ である。右辺を $q$ の位数 $u$ の軌道で足すと $j5^b\sqrt5\,u(tz)^u/(1-(tz)^u)\ne0$ である。左辺の和は零である。中間の周期と同じ無限遠での割り算を使うと、任意の剰余類は次数 $h+e^2$ 未満で代表できる。従って $\mathcal I_s$ は $\mathcal I_\infty/\ell\mathcal I_\infty$ を生成し、中山の補題から局所的に $\mathcal I_s=\mathcal I_\infty$ である。

## 4　剰余の高さ

$\alpha=\dim(\mathcal L\bmod5)$、$j=c-\alpha+1$ とする。ミンコフスキーの第二定理を最大値ノルムで使い、全ての逐次最小値が 1 以上であることから、$j$ 番目の逐次最小値は $[\mathbb Z^c:\mathcal L]^{1/\alpha}$ 以下である。その長さ以下の独立な $j$ 本の有理線形包と $\mathcal L$ の交わりは $\mathcal L$ の中で飽和しており、$\mathcal L/5\mathcal L$ で次元 $j$ を持つ。$j>c-\alpha$ なので、標準座標の還元が非零である元を持つ。この元の基底係数を上記の短い $j$ 本について取り、各係数から最も近い 5 の倍数を引くと、同じ還元を持つ元で高さが $(5/2)j[\mathbb Z^c:\mathcal L]^{1/\alpha}$ 以下になる。$\alpha/c\ge1-a_0/(e+1)$ より所望の評価を得る。

この上界は $R_BU$ の高さに対するものである。第12稿 (43) に使うには、同じ剰余を持つ整数核元 $U$ の全係数も短くする必要がある。

## 5　剰余の核を含む部分空間での (61)

この節では [高さの章](heights.md) の $K_n,\mathcal H,\mathrm{Bad}$ を使う。$T\ge24$ とする。変数変換前の有理核 $K_n$ で

$$
 Z=K_n\cap\ker R_B
$$

と置く。$Z\subseteq V\subseteq K_n$ かつ $\mathrm{Bad}(V)$ なら、十分大きい $n$ で拡張に $K_n$ 自身を取り

$$
 \frac{\log_2\mathcal H(K_n)-\log_2\mathcal H(V)}{\dim K_n-\dim V}
 \ll\frac{n^2}{eT^2}
$$

とできる。暗黙の定数は絶対定数で、十分大きい $n$ の下限は $T$ に依存してよい。

**証明**　消滅条件 $w_i$ は $n$ のものに固定し、$K^{(s)}=K_n\cap\{\deg_z P\le s\}$、$h_s=\log_2\mathcal H(K^{(s)})$ とする。(A) より $s\ge s_0=\lfloor n/2\rfloor$ で条件の階数は $W$ である。$s>s_0$ で $K^{(s)}/K^{(s-1)}$ の次元は $e+1$。その整数格子の商を直交射影で測ると対数共体積は $h_s-h_{s-1}$ となる。$z$ 倍は次の商に単射を与え、整数格子を整数格子に送り、商ノルムを増やさない。従って増分は非増加で、

$$
 h_n-h_{n-B}\le\frac B{n-s_0}(h_n-h_{s_0})\le\frac{2B}{n}h_n .
$$

ここで $h_n\ll n^3/T^2$ である。実際、変数変換前の条件行列を $A$ とすると、直交射影と像の体積から
$\mathcal H(K_n)=\sqrt{\det(AA^{\mathsf t})}/\operatorname{covol}(A\mathbb Z^N)$
を得る。分子の対数は行の長さから $O_e(n\log n)$。分母は $z$ 次数の制限を外すと小さくなるか等しい。[第12稿 §3](../FibonacciTwelve/README.md) の像格子の評価で、その逆数の対数は [高さの章 §4](heights.md) の $\mathcal E_T n^3+o_T(n^3)$ 以下である。$\mathcal E_T\ll T^{-2}$ を使った。

$z^B-1$ は原点で単元なので、$Z$ の整数格子は $K^{(n-B)}$ の整数格子の $(z^B-1)$ 倍に等しい。この写像の逆は各剰余類での部分和で、ノルムは $n+1$ 以下である。従って $\log_2\mathcal H(Z)\ge h_{n-B}-O_e(n\log n)$。また $V/Z$ の整数格子は $R_B$ によってノルム $n+1$ 以下で整数格子に単射され、$\log_2\mathcal H(V)\ge\log_2\mathcal H(Z)-O_e(n\log n)$ である。一方、$T_bV$ の飽和格子を法 5 で還元するとその次元は $\dim V$ のまま保たれ、$R_B$ の核に入る。命題10の次元評価から $\dim K_n-\dim V\ge(e-a_0+1)B$ である。以上を割り合わせればよい。□

さらに $1\le j\le T$ を整数として、$V$ が $K_n$ 内の $z^{jB}-1$ の倍数全体、または $(z^B-1)^j$ の倍数全体を含めば、

$$
 \frac{\log_2\mathcal H(K_n)-\log_2\mathcal H(V)}{\dim K_n-\dim V}
 \ll \frac{j n^2}{eT^2}\le \frac{n^2}{eT}
$$

という (61) の評価も得られる。分子の増分を $B$ から $jB$ に替え、分母には元の法 5 の次元評価を使えばよい。後者の多項式で割るときも、$z^B-1$ による商と余りを $j$ 回取って余りを組み直せば、商と余りの作用素ノルムは $O_T((n+1)^j)$ である。従って共体積の対数の誤差は $O_T(n\log n)$ に収まる。

これらの包含は $\mathrm{Bad}(V)$ だけからは従わない。一般の $V$ については最後の共体積比較が残る。

## 有限例の検算

このディレクトリで `python3 -B check_projected.py` を実行する。[検算コード](check_projected.py) は $q$ 移動の係数 512 件、初出添字に関する還元 2,820 件、対数のパデ近似 1,074 件を確かめる。さらに小さな整数核を直接求め、指数の等式を 446 件（指数が 1 より大きいもの 120 件）検査する。指数の例には 5 のべき以外の $B$ も含む。これらの有限計算から漸近評価は導いていない。
