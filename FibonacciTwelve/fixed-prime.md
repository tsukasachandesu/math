# 全項逆数和の超越性に対する固定素数での十分条件

2026年12月15日　研究ノート・未査読

草稿 `FibonacciEleven.md` の §§9–10 を、[第12稿](README.md) の式 (19) の前提として収録した。元の節番号・式番号を維持し、冒頭に記号を補った。[FibonacciEleven](../FibonacciEleven/README.md) に収録した三次の混合項の議論とは独立に読める。**一般の (19) と全項逆数和の超越性は未証明である。**

$F_1=F_2=1$, $F_{k+2}=F_{k+1}+F_k$ とし、

$$
 \phi=\frac{1+\sqrt5}{2},\qquad K=\mathbb Q(\sqrt5),\qquad
 t=\phi^{-1},\qquad q=-t^2,\qquad
 f(z)=\sum_{k\ge1}\frac{z^k}{F_k},\qquad S=f(1)
$$

と置く。$c_{ij}$ は $P$ の $z^iY^j$ 係数である。素数 $p$ の初出添字とは $p\mid F_u$ となる最小の正整数 $u$ をいう。§10 では $p=5$ について $u$ を $q$ の還元の位数 $1$ として用いる。

## 9　一周期判定で全ての共役を使う

[第9稿の判定](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciNine/criterion.md) と [正規化差分](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciNine/differences.md) の記号を用いる。この節と §10 で $P\in\mathbb Z[z,Y]$ は二変数の多項式とする。

**命題5。** $S$ が代数的で $b=[\mathbb Q(S):\mathbb Q]$ なら、ある正整数 $D,L$ があって次が成立する。各固定素数 $p>\max(5,L)$ で初出添字 $u\not\equiv2\pmod4$ とし、$H=v_p(F_u)$、次数上限 $E$ も固定する。十分大きい $r$ について

$$
 1\le e\le E,\quad\deg_Y P\le e,\quad\deg_zP\le n,\quad n\ge Der,\quad
 \sum |c_{ij}|\le2^{er^2},\quad \operatorname{ord}_0 P(z,f(z))\ge2n+1
$$

なら

$$
 \boxed{ P\in(p^H,z^u-1)^b\subset\mathbb Z[z,Y].} \tag{14}
$$

**証明。** $S$ の全ての有理数体上の共役を $\beta_1,\ldots,\beta_b$ とする。$S$ の無理性より $b\ge2$ である。$K(S)/\mathbb Q$ の正規閉包内で全てが整で、相異なる二つの差が単元になるよう、有限個の有理素数を除く。

$T_0=0$, $T_{m+1}-T_m=\sqrt5\,tq^m/(1-tq^m)$ で $m\in\mathbb Z$ に対する $T_m$ を定義する。第9稿の [criterion.md §3](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciNine/criterion.md) のノルム比較で $D=4([K(S):\mathbb Q]-1+15)$ と取れる。すなわち固定した有限個の正の $m$ について、十分大きい $r$ で $P(q^m,S-T_m)=0$ である。


**ノルム評価の確認。** §10 でも使うため、素数に依存しない部分を記す。この段落の指数は底2である。

$$
 A(z)=\prod_{i\ge0}(1-tq^iz)=\sum_{k\ge0}a_kz^k,\qquad
 B(z)=-\sqrt5\,z A'(z).
$$

対数微分から $B=fA$ が原点付近および $|z|\le1$ で成立する。$A(z)=(1-tz)A(qz)$ より $|a_{k+1}|\le |q|^k|a_k|$、従って $|a_k|\le2^{-k(k-1)/2}$ である。$R=2^r$ とし、係数の絶対値に $R^k$ を掛けて足したノルムを使う。$rk+2k+2\le k(k-1)/2+10r^2$ より、$A,B$ のノルムはともに $2^{10r^2+1}$ 以下である。$\sum c_{ij}z^i B^j A^{e-j}$ は $2n+1$ 次未満で消え、ノルムは $2^{er^2}R^n 2^{e(10r^2+1)}$ 以下である。$m\ge1$ で $|A(q^m)-1|\le\sum_{k\ge1}|q|^k<3/4$ を使うと

$$
 |P(q^m,S-T_m)|\le2^{14er^2-rn}.
$$

ここで $f(q^m)=S-T_m$ は $f(z)-f(qz)=\sqrt5\,tz/(1-tz)$ から得る。$S$ が代数的なら、固定した各 $m$ について正整数 $d_m$ で $d_m(S-T_m)$ を代数的整数にできる。$q$ は代数的単元である。$k_0=[K(S):\mathbb Q]-1$ として、$d_m^e P(q^m,S-T_m)$ の絶対ノルムは

$$
 2^{(14+k_0)er^2-rn+O_m(n+e)}
$$

以下である。$n\ge 4(k_0+15)er$ なので、$r$ が十分大きければ1未満となる。これで厳密な零点を得た。この段落では $p$ 上の整性を用いていない。

ここで **負の添字も使う**。$K$ の非自明な自己同型 $\sigma$ は $t$ を $-1/t$、$q$ を $q^{-1}$ に移し、$m>0$ に対して

$$
 \sigma(T_m)=\sum_{a=0}^{m-1}\frac{\sqrt5}{1+tq^a}=T_{-m}
$$

である。後の等号は $tq^{-a-1}=-1/(tq^a)$ から従う。$S\mapsto\beta_i$ を正規閉包の自己同型に延長し、$K$ への制限に応じて $\eta_i=+1$ または $-1$ とする。従って固定した有限個の $m$ で

$$
 P(q^m,\beta_i-T_m)=0\qquad (\eta_i m>0)
$$

が得られる。ここでは $f$ の収束円外への代入を必要としない。

$1\le l\le u$ を固定し、$m=l+uj$, $a=q^l$, $\delta=q^u-1$ と置く。$p$ 上の一つの素点で $v(p)=1$ とすると $v(\delta)=H$ である。$K$ で $p$ は不分岐なので $P(a+a\delta X,Y)$ の係数の最小付値 $\lambda$ は整数である。零多項式なら結論は明らかである。$\lambda<bH$ と仮定して $p^{-\lambda}P(a+a\delta X,Y)$ を還元すると、非零の $R(X,Y)$ で $\deg_X R\le b-1,\deg_Y R\le E$ が残る。

$X_j=((1+\delta)^j-1)/\delta$ とし、$\mathscr D_s=\Delta^s/s!$ を前進差分の正規化とする。$X_j$ の全正規化差分は整であり還元すると $j$ のものに等しい。$T_{l+uj}$ については、還元後の対応する一次式は $\overline T_l+Cj$ である。ここで $C=\overline{\sqrt5}\,u\overline t^u/(1-\overline t^u)\ne0$ は一周期の和である。$\overline t^u\ne1$ は $u$ が奇数または4の倍数であることから従い、全ての分母が単元である。$\overline q$ の位数は $u$ なので $p\nmid u$ である。

実際、$T_{l+u(j+1)}-T_{l+uj}$ は $(1+\delta)^j$ の有理関数で1のまわりに整係数で展開できる。その $s-1$ 階差分は $\delta^{s-1}$ で割れる。展開の各冪を $(1+\delta)^{ij}$ の和に直せばよい。この証明は負の $j$ にも使える。従って $s\ge2$ なら $\mathscr D_s T_{l+uj}$ の付値は $(s-1)H-v_p(s!)$ 以上であり、これは正である。$X_j$ も同じ下界を持つ。正規化差分の積の公式

$$
 \mathscr D_s(FG)(j)=\sum_{a=0}^s\mathscr D_aF(j)\,\mathscr D_{s-a}G(j+a)
$$

により、代入後もこの比較が使える。

$J=E+b-1$ とし、$\eta_i=+1$ なら $j=0,\ldots,J$、$\eta_i=-1$ なら $j=-J-2,\ldots,-2$ を選ぶ。後者では $l=u$ の場合にも $m<0$ である。これらは $r$ を大きくする前に全て固定できる。上の零点から $R(X,\overline\beta_i-\overline T_l-CX)$ の、各区間の左端での $0,\ldots,J$ 階の正規化差分は全て零となる。正規化差分は整係数の持ち上げを使って標数零で計算してから還元する。整数点での単項式の正規化差分は整数であるため、結果は持ち上げに依存しない。次数 $k$ の単項式に対し $s>k$ なら0、$s=k$ なら1なので、三角性からこの多項式は恒等零である。従って $R$ は相異なる $b$ 個の一次式 $Y-\overline\beta_i+\overline T_l+CX$ の積で割れる。$C\ne0$ と $\deg_X R<b$ に反する。この議論には $p>E$ を必要としない。

よって $\lambda\ge bH$ である。$a$ は単元であるから $P(a+Z,Y)$ の $Z^j$ 係数は $j<b$ なら $p^{(b-j)H}$ で割れる。$\overline a$ を持ち上げた $u$ 乗根 $\xi_l$ は $v(a-\xi_l)\ge H$ を満たすので、二項展開から $P(\xi_l+Z,Y)$ でも同じ整除が成り立つ。

$W=z^u-1$ として $P=\sum_{j=0}^{b-1}W^jP_j+W^b P_*$, $\deg_zP_j<u$ と整数係数で割り算する。$j$ に関する帰納法で $p^{(b-j)H}\mid P_j$ を示す。$z=\xi_l+Z$ とした $Z^j$ 係数では、先行項は帰納法で必要なだけ割れ、残るのは $(u\xi_l^{u-1})^j P_j(\xi_l,Y)$ だけである。$u\xi_l^{u-1}$ は単元、全ての $\xi_l$ の還元は相異なるから、補間で主張を得る。これで (14) が従う。□

### 双対距離による十分条件

$b\ge2$ だけを使えば、代数性が強制する対象は少なくとも $(p^H,z^u-1)^2$ である。これは第9稿の $(p,z^u-1)$ に入るという条件を強めている。例えば $z^u-1$ は両イデアルの差を示すが、高い原点消滅を持つ例ではない。

$N_c=(n+1)(e+1)$ とし、$A$ の行を $0\le m\le2n$、列を $0\le i\le n,0\le j\le e$ で番号付けし、$A_{m,(i,j)}=[z^m]z^i f(z)^j$ とする。$0\le k<u$、$0\le j\le e$ に対し、整数行 $c_{k,j,s}$ を

$$
 c_{k,j,s}\cdot x=\sum_{i\equiv k\bmod u}\binom{\lfloor i/u\rfloor}{s}x_{ij},\qquad
 s=0,1,\quad m_s=p^{(2-s)H}
$$

で定める。これは $z^i=z^k(1+W)^{\lfloor i/u\rfloor}$ の展開から、順に $P_0,P_1$ の係数である。$x$ から作った $P$ がイデアルの二乗に入ることは、全ての行が対応する $m_s$ を法として消えることと同値である。

任意の $D,L$ に対し一組の $p,u,E$ を命題5の条件で固定した後、任意に大きい $r$ で $1\le e\le E$, $n\ge Der$ とある $k,j,s$ について

$$
 \operatorname{dist}_\infty\!\left(c_{k,j,s},
       \operatorname{row}_{\mathbb R} A+m_s\mathbb Z^{N_c}\right)
 >m_s N_c^3\,2^{-er^2} \tag{15}
$$

を示せれば $S$ は超越数である。実際、[第8稿の転移 (L1)](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciEight/lattice.md) で $B=2^{er^2}/N_c$ とすれば、$Ax=0$, $\|x\|_\infty\le B$, $m_s\nmid c_{k,j,s}\cdot x$ を満たす整数ベクトルを得る。係数絶対値和は $2^{er^2}$ 以下なので (14) に反する。**(15) の下界そのものは未証明である。** $b\ge b_0\ge2$ という独立の結果を仮定する場合、行は $0\le s<b_0$、法は $p^{(b_0-s)H}$ まで広げられる。

## 10　固定した素数で任意のべきまで消えること

前節では共役の数を使った。ここでは係数ごとの $p$ 進極限を使い、べきの上限と素数の制約をともに外す。**§9 の命題5を仮定する必要はない。** 第9稿のノルムによる厳密な零点だけを用いる。代償として、以下の証明は $r$ の有効な下界を与えない。

**命題6。** $S$ が代数的なら、ある正整数 $D$ があって次が成り立つ。任意の素数 $p$ を固定し、$K$ の $p$ 上の素点での $q$ の還元の乗法位数を $u$ とする。$p\ne5$ なら $u$ は初出添字である。$p=5$ では $u=1$ とする。任意の正整数 $E,M$ を固定する。十分大きい全ての $r$ で

$$
 1\le e\le E,\quad \deg_Y P\le e,\quad\deg_z P\le n,\quad
 n\ge Der,\quad \sum_{i,j}|c_{ij}|\le2^{er^2},\quad
 \operatorname{ord}_0P(z,f(z))\ge 2n+1
$$

を満たす全ての $P\in\mathbb Z[z,Y]$ について

$$
 \boxed{\quad P\in(p,z^u-1)^M.\quad} \tag{16}
$$

$M$ は $r$ とともに増やしてよいという主張ではない。§9 の条件を満たす各固定 $p$ で $M$ を大きくすれば $(p^H,z^u-1)^b$ も覆う。例えば $M=bH$ で足りる。

### 10.1　軌道上の関係式を差分方程式に帰着させる

$D$ は §9 と同じに取る。上記の $K$ の素点を $K(S)$ に延長し、完備化を $L$、整数環を $\mathcal O$、剰余体を $\kappa$ とする。$S$ のこの体での像に整性を仮定しない。$1\le l\le u$ を固定し

$$
 a=q^l,\quad \lambda=q^u,\quad \delta=\lambda-1,\quad X=z-a,\qquad
 z_j=a\lambda^j,\quad y_j=S-T_{l+uj}\quad(j\ge0)
$$

とする。$0<|\delta|_p<1$ である。$T_m$ は §9 の有限和であり

$$
 y_{j+1}=y_j+R(z_j),\qquad
 R(z)=-\sqrt5\sum_{i=0}^{u-1}\frac{tq^i z}{1-tq^i z}. \tag{17}
$$

各 $z_j$ では分母は非零である。実際、標数零で $tq^i z_j=1$ なら実絶対値で矛盾する。

$r$ が無限大に向かう任意の解列 $P_r$ を考える。$P_r(a+X,Y)$ の全係数は $\mathcal O$ に属する。**各固定係数が0に収束する**ことを示す。そうでなければ、ある一係数の絶対値が正の定数以上に保たれる部分列がある。$\mathcal O$ のコンパクト性と対角線論法により、全係数が収束し、非零の $A\in\mathcal O[[X]][Y]$, $\deg_Y A\le E$ に係数ごとに収束する部分列を取れる。

第9稿のノルム評価により、各固定 $j$ について十分大きい $r$ では $P_r(z_j,y_j)=0$ である。$|z_j-a|_p<1$、$Y$ 次数が有界なので、各 $j$ を固定したまま極限を取れる。$y_j$ が $j$ に関して有界である必要はない。従って $A(z_j-a,y_j)=0$ が全ての $j\ge0$ で成立する。

係数が有界な冪級数の環を $\mathcal B=\mathcal O[[X]][1/p]$ とする。この軌道で消える非零の $\mathcal B[Y]$ の元のうち、$Y$ 次数 $d$ が最小のものを改めて $A=\sum_{i=0}^d A_iY^i$ と書く。$z_{p^k}-a\to0$ であり、これらは互いに異なる。従って $d=0$ はあり得ない。実際、非零の有界冪級数は0の十分近くで最初の非零項が支配する。

$\tau$ は $z\mapsto\lambda z$、すなわち $X\mapsto\lambda X+a\delta$ による置換とする。$|a\delta|_p<1$ なので $\tau$ は $\mathcal B$ に作用する。(17) により

$$
 (\tau A_d)A(X,Y)-A_d(X)\sum_{i=0}^d(\tau A_i)(X)(Y+R(z))^i
$$

は軌道で消え、$Y$ 次数が $d$ より小さい。$\prod_{i=0}^{u-1}(1-tq^i z)^d$ を掛ければ $\mathcal B[Y]$ に入るので、最小性から恒等零となる。$Y^{d-1}$ 係数を比較すると

$$
 g=-\frac{A_{d-1}}{dA_d}\in\operatorname{Frac}(\mathcal B),\qquad
 \tau g-g=R(z). \tag{18}
$$

### 10.2　有界なローラン級数の原始関数

次の体を用いる。これは Amice 環と呼ばれる。$X$ の係数に関する上限ノルムを使う。

$$
 \mathcal E=\left\{\sum_{i\in\mathbb Z}b_i X^i:
  b_i\in L,\quad \sup_i|b_i|_p<\infty,\quad b_i\to0\ (i\to-\infty)\right\}.
$$

積の各係数は収束する。係数ごとの極限により一様ノルムで完備であり、単位球の還元は $\kappa((X))$ である。非零元をノルム1に直し、還元の逆元を持ち上げ、残差を等比級数で除けば逆元を得る。従って $\operatorname{Frac}(\mathcal B)$ がこの体に入る。以下のローラン級数での演算はこの体の中で行う。負冪がある場合に $X=z_j-a$ を代入することはない。

$\partial^{[k]}X^i=\binom ik X^{i-k}$ を負の整数 $i$ も含めて定める。二項係数は整数なので作用素ノルムは1以下である。$z=a+X$ として

$$
 \tau g=\sum_{k\ge0}\delta^k z^k\partial^{[k]}g
$$

が成り立つ。右辺はノルムで収束し、積の公式から環準同型を与える。$\mathcal B$ 上では各係数を二項展開で比較すれば元の置換に一致する。従って商にも同じ式が使える。

ここで $k\ge1$ に対し項別微分すると、中間の項が二つずつ消えて

$$
 \frac{d}{dX}\left(\sum_{i=0}^{k-1}(-1)^{k-1-i}z^i\partial^{[i]}g\right)
      = k z^{k-1}\partial^{[k]}g.
$$

$|\delta^k/k|_p\to0$ であり、括弧のノルムは $\|g\|$ 以下である。これに $\delta^k/k$ を掛けて全ての $k$ について加えると、**$(\tau g-g)/z$ は $\mathcal E$ に原始関数を持つ**。微分は有界作用素なので和と交換できる。

### 10.3　右辺が原始関数を持たないこと

$r_i=tq^i$ とし、(18) の右辺を $\sqrt5\,z$ で割ると

$$
 U(X)=-\sum_{i=0}^{u-1}\frac{r_i}{1-r_i(a+X)}.
$$

$\sqrt5$ が単元でないときも、体の中で割っている。$U$ が $\mathcal E$ に原始関数を持つことは、次の二つの場合のどちらでも不可能である。

* ある $i$ で $\overline r_i\overline a=1$ なら、$\overline q$ の位数からこの $i$ は唯一である。その項は $1/(X-(r_i^{-1}-a))$ であり、$|r_i^{-1}-a|_p<1$ なので $\mathcal E$ で負冪に展開すると $X^{-1}$ 係数は1である。他の項は非負冪しか持たない。微分したローラン級数の $X^{-1}$ 係数は必ず0であり矛盾する。
* 全ての分母の定数項が単元なら、$U$ の $X^{p^j-1}$ 係数は $-\sum_i(r_i/(1-r_i a))^{p^j}$ である。還元すると $U(0)$ の還元の $p^j$ 乗であり、
  $$
   \overline{U(0)}
   =-\frac{u\,\overline t^{\,u}\overline a^{\,u-1}}
            {1-\overline t^{\,u}\overline a^{\,u}}\ne0.
  $$
  これは $\prod_i(1-\overline r_i Z)=1-\overline t^{\,u}Z^u$ の対数微分であり、$p\nmid u$ を用いた。従って対象の係数は全て単元である。ところが、有界な係数 $b_i$ を持つ原始関数があれば同じ係数は $p^j b_{p^j}\to0$ となる。

これで (18) は不可能となり、§10.1 の各固定係数の零への収束が示された。

### 10.4　整数係数のイデアルに戻す

各 $l$ で $a=q^l$ と同じ還元を持つ $u$ 乗根を $\xi_l$ とする。$p\nmid u$ なので単根の持ち上げができる。$P_r(a+X,Y)$ の各固定係数が0に収束すると、$P_r(\xi_l+X,Y)$ の各固定係数も0に収束する。実際、展開中心の変更で次数 $i$ から次数 $k$ への寄与は $|\xi_l-a|_p^{i-k}$ 以下なので、尾部を一様に抑えられる。

$W=z^u-1$ として $P_r=\sum_{s=0}^{M-1}W^s P_{r,s}+W^M P_{r,*}$ と書く。各 $\deg_z P_{r,s}<u$ である。$z=\xi_l+X$ での $X^s$ 係数を小さい $s$ から順に比べれば、$P_{r,s}(\xi_l,Y)$ の各係数が0に収束する。実際、先行項の係数の収束を帰納的に用いれば、残る項は $(u\xi_l^{u-1})^s P_{r,s}(\xi_l,Y)$ である。全 $l$ で補間すれば $P_{r,s}$ の各整数係数が $p$ 進的に0に収束する。$u,E,M$ は固定なので、やがて全ての $s<M$ で $p^{M-s}\mid P_{r,s}$ となる。任意の反例列でこれが矛盾となり、(16) が成立する。□

### 10.5　双対格子から全項和の超越性への十分条件

任意の正整数 $D$ に対し、素数 $p$ と正整数 $E,M$ を固定でき、任意に大きい $r$ に対し $n\ge Der$, $1\le e\le E$ と、§9 の行 $c_{k,j,s}$ で $0\le s<M$ のものがあって

$$
 \boxed{\displaystyle
 \operatorname{dist}_\infty\!\left(c_{k,j,s},\operatorname{row}_{\mathbb R} A+
              p^{M-s}\mathbb Z^{N_c}\right)
       >p^{M-s}N_c^3\,2^{-er^2}}
 \tag{19}
$$

なら $S$ は超越数である。$A$ は §9 の消滅条件の行列、$N_c=(n+1)(e+1)$ である。(15) と同じ転移で、(16) に入らない短い整数解が得られるからである。

特に全ての $D$ で **$p=2$, $u=3$ と固定してもよい**。$F_3=2$ であり、実際 $\overline t$ は $\mathbb F_4^\times$ の位数3の元であり、§10.3 の第一の場合になる。さらに $M=1$ を選ぶなら、目標行は一つの $Y$ 次数について $z$ の指数が法3で同じ係数を足すだけである。$M>1$ ならその和が偶数でも、より高い2のべき、または二項係数を重みとした和で検出できる。

**残る問題。** (19) は双対距離の下界を仮定する。命題6は、$S$ が代数的と仮定した際の短い解について、各中心 $q^l$ での固定した各展開係数の $p$ 進的な消滅を証明したものであり、(19) は証明していない。整数係数の最大公約数が1であるだけでは、固定した $M$ の外に出る保証はない。例えば $(z^u-1)^rY+p^r$ は原始的であっても、各固定 $M$ に対しやがて $(p,z^u-1)^M$ に入る。この例は原点での高い消滅を満たさないので、格子についての反例ではない。

## 資料と検証範囲

* [Duverney–Suzuki–Tachiya, Remark 1.1](https://arxiv.org/pdf/1908.07290#page=3) は André-Jeannin による無理性と Bundschuh–Väänänen による $S\notin K$ を記録する。[Elsner–Shimomura–Shiokawa, p.205](https://www.impan.pl/shop/publication/transaction/download/product/82368) が整理する超越性の対象は、フィボナッチ数については全項の偶数乗逆数和と奇数添字の正整数乗逆数和である。
* [Lengyel, The order of the Fibonacci and Lucas numbers](https://www.fq.math.ca/Scanned/33-3/lengyel.pdf) と [Sanna, On the l.c.m. of shifted Fibonacci numbers](https://arxiv.org/pdf/2007.13330) は付値、円分因子、等差数列上のオイラー関数の和の参照先である。
* §10.2 の体と背景については [Pulita, Solvability of rank one $p$-adic differential and $q$-difference equations over the Amice ring, §1](https://arxiv.org/pdf/1505.00926) を参照。ここで必要な加法的差分方程式の不可能性は §§10.2–10.3 で直接証明した。
* ここでの証明は紙上のもので、§§9–10 全体の Lean による形式検証は行っていない。
