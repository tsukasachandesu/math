# 極を通る周期と二項式の終結式

全項和 $S=\sum_{j\ge1}1/F_j$ が代数的なら、[共通軌道の命題 4](orbit_length.md) は補助多項式に固定因子の整除を要求する。ここではその必要条件を強める。**全項和の超越性は未証明である。**

[続稿の合同条件](../FibonacciEight/heights_crt.md)では、移動量の分母が単元となる周期を使う。ここで使うのは、そこで除いた $u\equiv2\pmod4$ である。一周期の中にある一つの極が、$Y$ の上位係数の整除を強制する。さらに $z=1$ で上位係数が全て消える場合にも、$z^l=\pm t^v$ で同時に調べると高さの下界が残る。§§1–5 は紙上の証明で、abc 予想を仮定しない。§6 だけで [Alpöge 氏らの有理数上の abc の命題](../alpoge/arithmetic/Arithmetic/project-11/src/Statements/AbcInequalityRationals.lean) を入力とした場合の帰結を調べる。

## 1　整除の入力と結論

$F_1=F_2=1,\ F_{j+2}=F_{j+1}+F_j$ とし、

$$
 \phi=(1+\sqrt5)/2,\qquad t=\phi^{-1},\qquad q=-t^2,\qquad
 K=\mathbb Q(\sqrt5),\qquad
 T_0=0,\quad T_{i+1}-T_i=\sqrt5\,\frac{tq^i}{1-tq^i}
$$

と置く。以下の対数は底 $\phi$ とし、$H$ は係数の絶対値の最大値とする。$P\in\mathbb Z[z,Y]$ を非零、$r=\deg_Y P,\ \deg_z P\le n$ とし、$D_z^{[k]}P=[V^k]P(z+V,Y)$ を使う。次数 $d\ge1$ の固定した首一多項式 $G\in\mathbb Q[Y]$、整数 $M,J\ge1$ に対し、[続稿の (C1)](../FibonacciEight/heights_crt.md) と同じく

$$
 G(Y+T_i)^{M-k}\mid (D_z^{[k]}P)(q^i,Y)
 \quad\text{in }K[Y]\qquad (|i|\le J,\ 0\le k<M)                       \tag{1}
$$

を仮定する。$G$ の根の分離性は不要である。$S$ が代数的な場合、[命題 4](orbit_length.md) からは $G$ をその首一最小多項式、$M=p$ として使える。実際、全次数 $p$ 未満の混合微分の消滅から $k$ 階の $z$ 微分には $p-k$ 重の零点が残る。対称区間では共役が $i$ と $-i$ を入れ替えるので、$G$ の全ての根で同じ重複度が得られる。混合微分を含む強化は [続稿の (10)](../FibonacciEight/barrier.md) を参照されたい。

$F_1,\ldots,F_{u-1}$ のいずれも割らず $F_u$ を割る素数 $\ell\ne2,5$ について、$\ell^{v_\ell(F_u)}$ の積を $B_u$ とする。空積は $1$ とする。

**命題 1。** $0\le b\le r,\ b<dM$ に対し

$$
 A_b(z)=[Y^{r-b}]P(z,Y),\qquad m_b=M-\lfloor b/d\rfloor .
$$

$G$ のみに依存する下限より大きい全ての $u$ で

$$
 \boxed{\quad u\equiv2\pmod4,\quad u\le J
       \quad\Longrightarrow\quad
       A_b\in(B_u,z^u-1)^{m_b}\quad\text{in }\mathbb Z[z].\quad}      \tag{2}
$$

一つの周期につき $u$ 個の剰余類全てに整除が及ぶ。法から根の衝突に伴う因子を引く必要もない。例えば $d\ge4$ だけを使う場合、上位 4 本のうち $0\le b\le r$ を満たす係数には指数 $M$ を使える。

## 2　極をまたぐ二点

$\ell\mid B_u$ とし、$K$ の $\ell$ 上の任意の素点での付値を $v(\ell)=1$ とする。$h=v_\ell(F_u)$ と置く。局所整数環を $\mathcal O$ とする。$F_j=\phi^j(1-q^j)/\sqrt5$ から、剰余体での $q$ の位数は $u$、$v(q^u-1)=h$ である。$q$ の共役が $q^{-1}$ なので $u\mid\ell\pm1$、特に $\ell\ge u-1$ である。以後 $u$ は十分大きく、$\ell>3$ かつ $G$ の係数は整とする。

$u\equiv2\bmod4$ では $q^{u/2}\equiv-1\bmod\ell^h$ なので $t^u=(-q)^{u/2}\equiv1\bmod\ell^h$。剰余体の $u$ 乗根は $q$ のべきで尽くされ、長さ $u$ の連続区間には $tq^j\equiv1\bmod\ell$ となる $j$ がちょうど一つある。

$0\le i<u$ を固定し、$i-u\le j<i$ でこの一つを選ぶ。$(tq^j)^2=-q^{2j+1}$ より $2j+1\equiv u/2\bmod u$。従って $2j+1$ は $\pm u/2,\ \pm3u/2$ のいずれかである。$q^{u/2}-1$ と $1+tq^j$ は単元で、$\ell>3$ より

$$
 v(1-tq^j)=v(1+q^{2j+1})=v(1+q^{u/2})=h .
$$

二つの道 $0\to i$ と $0\to i-u$ では片方だけがこの極を通る。その終点を $i_*$ と書く。分母が非単元となる項は一つなので $v(T_{i_*})=-h$ となる。両端点とも $[-J,J]$ に入る。

(1) の右辺を $C(Y)$ とする。$C=0$ なら以下の付値評価は自明である。そうでなければ $C=G(Y+T_{i_*})^{M-k}Q(Y)$ と書き、$D=d(M-k)$ と置く。$G$ の根は全て整なので、移動後の $D$ 個の根の付値は全て $-h$。従って因子の $Y^a$ 係数の付値は $-(D-a)h$ 以上で、定数項では等号となる。係数の最小付値は積で加法的なので、整係数の $C$ から $Q$ の全係数の付値は $Dh$ 以上である。$\deg Q\le r-D$ のため $[Y^{r-b}]C$ に寄与するのは $a\ge D-b$ の項だけである。ゆえに

$$
 v\big((D_z^{[k]} A_b)(q^{i_*})\big)
   \ge \max(0,d(M-k)-b)h
   \ge (m_b-k)h\qquad(0\le k<m_b).                                 \tag{3}
$$

最後は $b=d\lfloor b/d\rfloor+s,\ 0\le s<d$ を代入すればよい。テイラー展開により $A_b\in(\ell^h,z-q^{i_*})^{m_b}$。$q^{i_*}\equiv q^i\bmod\ell^h$ なのでイデアルの中心は $q^i$ に移せる。この精度の扱いは [OAI のテイラー移動](../lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorTranslation.lean) にある、高次の係数を低次に移すときに増える付値に対応する。ここでは一変数のイデアルの等式で処理できる。

$i=0,\ldots,u-1$ のイデアルは互いに素で、$\prod_i(z-q^i)\equiv z^u-1\bmod\ell^h$。従って共通部分を取ると $A_b\in(\ell^h,z^u-1)^{m_b}$ となる。$z^u-1$ で反復除法を行い、次数 $u$ 未満の整数多項式を係数として展開すれば、第 $k$ 係数は $k<m_b$ で $\ell^{h(m_b-k)}$ の倍数である。全ての $\ell$ を合わせて (2) が従う。$\square$

## 3　二項式で上位係数を調べる

ここからは正整数 $m$ と整数多項式 $A\ne0$、$\deg A\le n$ が十分大きい全ての $u\equiv2\bmod4,\ u\le J$ に対して $A\in(B_u,z^u-1)^m$ を満たすとだけ仮定する。$A=A_b\ne0,\ m=m_b$ と取れる。$l\ge1$ を整数、$v\in\mathbb Z\setminus\{0\},\ \epsilon\in\{1,-1\}$ とする。$l$ が偶数のときは $v$ を奇数とする。$0\le k<m$ に対して

$$
 R_{l,v,\epsilon,k}=
 \operatorname{Res}_z(z^l-\epsilon t^v,\ D_z^{[k]}A)\in\mathbb Z[\phi]
$$

と置く。$t$ は単数なので負の $v$ も使える。$q=-t^2$ のべきに加えて $t$ の奇数べきに対しても評価できる。

**補題。** 対象の各 $u$ について

$$
 \gcd(l,u/2)=1\quad\Longrightarrow\quad
 B_u^{2(m-k)}\mid N_{K/\mathbb Q}R_{l,v,\epsilon,k}\quad\text{in }\mathbb Z . \tag{4}
$$

実際、ハッセ微分の積の公式から $D_z^{[k]}A\in(B_u,z^u-1)^{m-k}$。$\ell\mid B_u$ とし、その上の付値 $w$ を分解体に延ばす。$w(\ell)=1,\ h=v_\ell(F_u)$ とする。$z^l=\epsilon t^v$ の根 $\xi$ は単元なので

$$
 w((D_z^{[k]}A)(\xi))\ \ge\
       (m-k)\min(h,w(\xi^u-1)).
$$

- **$l$ が奇数の場合。** $\gcd(l,u)=1$ かつ $u$ は偶数なので、$\xi^u$ は $X^l-t^{vu}$ の根を一度ずつ走る。従って $\sum_\xi w(\xi^u-1)=w(1-t^{vu})\ge h$。各項は非負だから $h$ で切ってから足しても $h$ 以上である。終結式は評価値の積なので、$B_u^{m-k}$ が $\mathbb Z[\phi]$ で終結式を割る。これは (4) より強い。
- **$l$ が偶数の場合。** $g=u/2$ は奇数で、$\gcd(l,u)=2$ である。$\xi^u$ は $X^{l/2}-(\epsilon t^v)^g$ の根を二度ずつ走る。$a=(\epsilon t^v)^g$ は $a^2=t^{vu}\equiv1\bmod\ell^h$ を満たし、$t$ の共役が $-t^{-1}$ なので $a$ の共役は $-a^{-1}$ である。従って二つの共役の一方は $1$ に合同である。そちらの終結式で、重複を除いた根について前と同じ付値の和を取ると少なくとも $h$ となる。二重に現れるので終結式の付値は $2(m-k)h$ 以上、他方は非負である。これで (4) が従う。

どちらも剰余体で二項式が分離するという仮定は使っていない。

一方、$R=R_{l,v,\epsilon,k}\ne0$ なら

$$
 \tfrac12\log_\phi |N_{K/\mathbb Q}R|
 \le l\log_\phi H(A)+\frac{n|v|}{2}+O_{l,m}(\log(2n)).                         \tag{5}
$$

二つの実埋め込みで各根の絶対値は $\phi^{|v|/l}$ と $\phi^{-|v|/l}$ である。$D_z^{[k]}A$ の係数絶対値和は $(n+1)^{k+1}H(A)$ 以下なので、二つの積を掛けて (5) を得る。

## 4　$A(1)=0$ でも残る高さの下界

$m$ を固定し、$J\to\infty,\ n/J\to\rho>0$ とする。$A$ は各 $J$ で変わってよい。対象となる $u$ の下限だけは固定する。オイラー関数を $\varphi$ とし、

$$
 \tau=\liminf_{J\to\infty}\frac{\log_\phi H(A)}{J^2},\qquad
 c_l=\prod_{\substack{p\mid l\\p\ {\rm odd\ prime}}}\frac p{p+1},\qquad x_+=\max(x,0).
$$

**命題 2。** 任意の整数 $L\ge1$ に対し

$$
 \boxed{\quad
 \rho^2\ \ge\ 8\sum_{1\le l\le L}\varphi(l)
       \sum_{j=1}^{m}\left(\frac{j c_l}{2\pi^2}-l\tau\right)_+ .
 \quad}                                                              \tag{6}
$$

特に

$$
 \boxed{\qquad \tau\ge\frac{m^2}{1500\max(m,\rho)} .\qquad}            \tag{7}
$$

**法の大きさ。** 固定した正整数 $l$ について

$$
 \sum_{\substack{u\le J,\ u\equiv2\ (4)\\(u/2,l)=1}}\log_\phi B_u
 =\frac{c_l}{2\pi^2}J^2+o_l(J^2).                                     \tag{8}
$$

[続稿 §6](../FibonacciEight/heights_crt.md) の円分多項式による評価から、$\log_\phi B_u$ を $\varphi(u)$ に替える誤差の絶対値の総和は $O(J\log^2(2J))$。$u=2w,\ w$ 奇数では $\varphi(u)=\varphi(w)$ である。$X=J/2,\ D=2l$ と置き、$\varphi(w)=\sum_{ab=w}\mu(a)b$ および $\sum_{b\le Y,(b,D)=1} b=\varphi(D)Y^2/(2D)+O_D(Y+1)$ を使うと

$$
 \sum_{\substack{w\le X\\(w,D)=1}}\varphi(w)
 =\frac{X^2}{2\zeta(2)}\prod_{p\mid D}\frac p{p+1}
      +O_D(X\log(2X)).
$$

これが (8) を与える。下限未満の有限個を除いても主項は変わらない。

**根の数え方。** $\tau<\infty$ として下極限を実現する列を取る。$L$ と小さい $\eta>0$ を固定する。$1\le l\le L$ を整数、$v\ne0,\ (|v|,l)=1$ とし、

$$
 0<|v|<\frac{2J}{\rho}
    \left(\frac{(m-k)c_l}{2\pi^2}-l\tau-\eta\right)_+                  \tag{9}
$$

とする。異なる $u$ の $B_u$ は互いに素なので、(4) と (8) から、終結式が非零なら (5) の左辺は $(m-k)c_lJ^2/(2\pi^2)+o(J^2)$ 以上である。(5) の右辺は (9) によりこれより小さい。従って十分大きい $J$ では、両方の符号 $\epsilon$ で終結式が零となる。

終結式の零性だけでは共通根が一つあることしか言えない。ここで **$z^l-\epsilon t^v$ は $K$ 上既約** である。実際、次数 $s\ge1$ の首一因子の根の積を $a$ とすれば $a\in K,\ a^l=(\epsilon t^v)^s$ であり、$a$ は単数である。$K$ の単数の絶対値は $\phi$ の整数べきで尽くされる。なぜなら符号と $\phi$ のべきを掛けて $1\le x<\phi$ に移し、$1<x<\phi$ であれば整数のはずのトレースが $x-1/x\in(0,1)$ または $x+1/x\in(2,\sqrt5)$ に入ってしまうからである。よって $l\mid vs$。$(l,v)=1$ だから $l\mid s$ を得る。

従って (9) が成立するたびに $z^l-\epsilon t^v$ は $D_z^{[k]}A$ を割る。固定した $(l,v,\epsilon)$ に使える $k$ は 0 から連続しているので、その個数だけ $A$ に重複して現れる。異なる $v/l$ は根の絶対値が異なり、同じ既約分数では $\epsilon$ の異なる二式は互いに素である。各 $k$ について (9) の正の $v$ の個数は右辺の $\varphi(l)/l$ 倍に $O_l(1)$ を加えたもの。$v$ の正負、$\epsilon$ の二通り、二項式の次数 $l$ を掛けて足し、$n$ 以下であることを使う。$J$ で割って極限を取り、$\eta\downarrow0,\ j=m-k$ とすれば (6) が従う。

**一様な定数。** $f_l=\varphi(l)c_l/l$ とする。$1/f_l$ は $2\mid l$ のときの因子 2 と、奇素数 $p\mid l$ についての因子 $1+2/(p-1)$ の積である。積を展開し、各平方因子のない約数 $b$ の倍数を $L/b$ 以下で抑えると

$$
 \sum_{l\le L}\frac1{f_l}
 \le \frac32 L\prod_{p\ {\rm odd\ prime}}\left(1+\frac2{p(p-1)}\right)
 \le \frac32 L\exp(2(1-\ln 2)) < 3L .
$$

二つ目の不等式には $\sum_{n\ge3,\ n\ {\rm odd}}1/(n(n-1))=1-\ln 2$ を使った。ここで $\ln$ は自然対数である。$\sum_{l\le L}\sqrt l\ge 2L^{3/2}/3$ とコーシーの不等式により

$$
 \sum_{l\le L}\varphi(l)c_l
   =\sum_{l\le L}l f_l\ge\frac{4L^2}{27}.
$$

また $L\ge10$ なら、偶数 $l$ では $\varphi(l)\le l/2$ だから
$\sum_{l\le L}l\varphi(l)\le\sum_{l\le L}l^2-2\sum_{h\le L/2}h^2\le L^3/3$。
実際、平方和の差は $L$ が偶数なら $L^2(L+1)/4$、奇数なら $L(L+1)^2/4$ である。

(6) で正の部分を外し $\pi^2<10$ を使えば
$\rho^2\ge4m^2L^2/135-(8/3)mL^3\tau$。
$L=\lceil10\max(1,\rho/m)\rceil$ とすると $\rho^2/L^2\le m^2/100$ なので
$\tau\ge(3/8)(4/135-1/100)m/L$ を得る。$L\le11\max(1,\rho/m)$ により (7) が従う。$\square$

## 5　共通軌道への適用と限界

$e,M,a,\delta>0$ を固定し、$n=\lfloor aW\rfloor,\ J=\lfloor\delta W/e\rfloor,\ ae\ge\delta M$ とする。$e,M$ は整数とする。(1) が成り立つなら各 $P$ の実際の最高次係数 $A_0$ は非零である。従って $\rho=ae/\delta$ とし、(7) から

$$
 \boxed{\qquad
 \liminf_{W\to\infty}\frac{e\log_\phi H(P)}{W^2}
 \ \ge\ \frac{\delta^3}{1500a}\left(\frac Me\right)^2 .
 \qquad}                                                             \tag{10}
$$

同じ主張は (1) の成り立つ任意の無限列で使える。$A_0(1)\ne0$ も分かる場合には (2) を直接 $z=1$ で評価し、(8) の $l=1$ を使うと左辺には $\delta^2 M/(2\pi^2 e)$ という下界も得られる。$A_0(1)=0$ の場合にも (10) は残る。[続稿 §6](../FibonacciEight/heights_crt.md) の $d$ 固定で $M/e$ の三乗を含む下界と併用できる。ただし $M/e$ が指数的に小さいとき、(10) は [補助多項式の許容高さ](orbit_length.md) にまだ届かない。

**単独の整除条件の限界。** (2) を一本の係数 $A$ に課すだけなら、次数 $\le n$ で

$$
 \limsup_{J\to\infty}\frac{\log_\phi H(A)}{J^2}
 \ \le\ \frac{m(m+1)}{6\pi^2\rho}                                     \tag{11}
$$

を満たす非零整数多項式を選べる。実際、$z^u-1$ による展開で $k<m$ の次数 $u$ 未満の余りを $B_u^{m-k}$ で測れば、出力数の対数は高々

$$
 \binom{m+1}2\sum_{\substack{u\le J\\u\equiv2\ (4)}}u\log_\phi B_u
   =\left(\frac{m(m+1)}{6\pi^2}+o(1)\right)J^3 .
$$

最後は (8) の部分和分である。各入力係数を $0$ から、この出力数上界の $1/(n+1)$ 乗の整数部分まで動かし、出力の一致する二入力の差を取る。これで (11) を得る。$\rho\ge m$ の範囲では (7) と同じ $m^2/\rho$ の大きさになる。この構成は (1) や原点の消滅を保証しない。さらに強い下界には、例えば複数の係数を結ぶ (1) を使う余地がある。

**直接検査。** $A_b(z)=\sum_\nu a_\nu z^\nu$ とすれば、(2) は

$$
 B_u^{m_b-k}\ \bigm|\ \sum_{j\ge k}\binom jk\, a_{ju+i}
 \qquad (0\le i<u,\ 0\le k<m_b)
$$

と同値である。$d\ge4$ なら $b=0,\ldots,\min(3,r)$ で $m_b=M$ と取れる。[三次以下の排除](cubic.md) と [命題 4](orbit_length.md) の対象族を用いれば、各次数上限 $D\ge4$ に対し、許容範囲で $u$ が無限大に向かい、このうち一つが失敗する列を作れば十分である。今回その列は得ていない。

## 6　abc の入力で素数の一乗だけに絞る

[有理数上の abc の命題](../alpoge/arithmetic/Arithmetic/project-11/src/Statements/AbcInequalityRationals.lean) の
**NaturalInequalityAt** は、正の互いに素な $a,b$ と $c=a+b$ に対して $c\le K_\varepsilon\operatorname{rad}(abc)^{1+\varepsilon}$ を述べる。[同プロジェクトの証明ファイル](../alpoge/arithmetic/Arithmetic/project-11/src/Statements/AbcInequalityRationalsProved.lean) の対象では $\varepsilon=1/(N+1)$ を任意に小さくできる。ここではこれを仮定したとき、(8) の主項が **$v_\ell(F_u)=1$ の原始素数だけでも得られる** ことを示す。

偶数 $u$ について Lucas 数 $L_u=\phi^u+\phi^{-u}$ は $L_u^2=5F_u^2+4$ を満たす。$g=\gcd(5F_u^2,4)$ とし、上の入力を

$$
 a=5F_u^2/g,\qquad b=4/g,\qquad c=L_u^2/g
$$

に適用する。$\operatorname{rad}(abc)\le10 L_u\operatorname{rad}(F_u)$ より

$$
 2u\le(1+\varepsilon)\big(u+\log_\phi\operatorname{rad}(F_u)\big)
               +O_\varepsilon(1).
$$

$\varepsilon$ を固定して $u\to\infty$、次に $\varepsilon\downarrow0$ とすれば $\log_\phi(F_u/\operatorname{rad}(F_u))=o(u)$ である。指数 $h\ge2$ の原始素数を冪ごと除いても $h\le2(h-1)$ より失う対数は $o(u)$。従って (8) での損失は $o(J^2)$ に収まる。さらに $u\equiv2\bmod4$ では $t$ が剰余体の $\langle q\rangle$ に入るため、惰性ならフロベニウスは $t$ を $t^{-1}$ に移すはずだが、共役は $-t^{-1}$ で矛盾する。よってこれらは分解素数で $\ell\equiv1\bmod u$ を満たす。この分解の主張には abc の入力は要らない。

[ハッセ微分のライブラリ](../lean/OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Hasse.lean) の積の公式と [テイラー移動](../lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorTranslation.lean) の付値の考え方を §§2–3 で用いた。

[PoleDigits.lean](PoleDigits.lean) では、還元後の位数の条件や $q^u-1$ の付値などを仮定する。`unique_pole` は一周期内の極の存在と一意性、`pole_denominator` は極の添字での合同から得られる $1-tq^j$ の付値、`leading_exponent` は (3) の指数の比較を扱う。`translate_leading` は (3) の最初の不等式を入力とし、中心の差が $\ell^h$ で割り切れるとき、移動後の有限テイラー和の整除を与える。ガウス付値による最初の不等式、中国剰余定理を使う段階、終結式と高さの議論は紙上の証明である。

[有限検算](check_pole_crt.py) は二次の $G$ から (1) を満たす例を作り、極の位置、(2)、(4) を検査する。$A_0(1)=0$ の例を含む。abc を用いた漸近評価や (10) は有限検算の対象外である。
