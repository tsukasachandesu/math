# 一つの係数の復元と、次数を動かす双対距離の判定

[第12稿](../FibonacciTwelve/README.md) §6.5 の復元を、対数級数の係数の付値だけで行う。
これにより $e$ を固定しない列にも議論を適用できる。最後に、$e$ を固定したときの
[局所評価](local.md) (54) を小さい $b$ にも拡張する。

## 1　判定と量化条件

$\phi=(1+\sqrt5)/2$、$t=\phi^{-1}$、$q=-t^2$、$f(z)=\sum_{k\ge1}z^k/F_k$、$S=f(1)$ とする。
[高さと双対距離](heights.md) (45)–(50) の記号を使う。$K_n$ は二次数が $(n,e)$ 以下で

$$
 \operatorname{ord}_0[Y^h]P(z,f(z)+Y)\ge w_h\qquad(0\le h\le e)
$$

を満たす多項式の有理空間、$A$ はこの線形条件の行列とする。以下の判定には
$w_0\ge4n+1$ だけでよく、追加の条件を課してもよい。

$b\ge0$ は整数、$B=5^{b+1}$、$N=(n+1)(e+1)$ とし、$T_bP(z,y)=P(z,5^{-b}y)$、
$\Gamma_b=T_bK_n\cap\mathbb Z^N$ と置く。$c_{a,j}$ は $y^j$ の係数のうち $z$ の指数が
$a\bmod B$ のものの和を取る行である。

$$
 \Delta_b(n)=\max_{0\le a<B,\;0\le j\le e}
 \operatorname{dist}_\infty
 \big(c_{a,j},\operatorname{row}_{\mathbb R}(A T_b^{-1})+5\mathbb Z^N\big).
$$

行 $(h,k)$ に対して $AT_b^{-1}$ は [高さと双対距離](heights.md) §2 の $A_b$ の行の
$5^{bh}$ 倍なので、行空間は同じである。$R_BU$ は $U$ を $z^B-1$ で割った剰余とする。
法 5 で $z^B-1=(z-1)^B$ だから
$R_BU\not\equiv0$ は $\operatorname{ord}_{z=1}\bar U<B$ と同値である。

**定理9**　$n\to\infty$ の任意の列で $e\ge1$ は変わってよい。$b\to\infty$ かつ
$e^2B=o(n)$ とする。$S$ が次数 $d=[\mathbb Q(S):\mathbb Q]$ の代数的数なら

$$
 \boxed{\displaystyle
 \liminf\frac{-e\log_2\Delta_b(n)}{n^2}
 \ \ge\ \frac{9\log_2\phi}{d}.} \tag{60}
$$

$\Delta_b(n)=0$ では左辺の対応する項を $+\infty$ とする。従って上の二条件の下で
$-\log_2\Delta_b(n)=o(n^2/e)$ となる列が一つでもあれば、$S$ は超越的である。
そのような列の存在は仮定である。

## 2　法 5 の復元に必要な係数の数

$\pi=\sqrt5$、$\mathcal O$ は $\mathbb Q_5(\pi)$ の整数環、$v(5)=1$、上線は $\pi$ を法とする還元とする。
$\Psi(u)=5^b\log(1-u)$ とおく。$k\ge1$ について

$$
 v([u^k]\Psi)+k/B=b-v_5(k)+k/B\ge0
$$

で、等号は $k=B$ に限る。実際、$v_5(k)=h$ ごとの最小は $k=5^h$ で、
$h=b+1$ から $h$ を $a$ だけ動かすと値は $5^a-1-a$ になる。従って
$\Psi^\ell$ の係数が有理数であることを使うと、$\ell,j,k\ge0$ に対し

$$
 v([u^k]\Psi^\ell)\ge-\lfloor k/B\rfloor,\qquad
 5^j[u^{jB}]\Psi^\ell\equiv(-1)^j\mathbf1_{\ell=j}\pmod 5.
$$

後式で重み付き付値 0 を与え得るのは、全ての因子で $u^B$ を選ぶ項だけである。

$G\in\mathcal O[[u]][V]$、$\deg_VG\le e$ とし、$H(u)=G(u,\Psi(u))$ と置く。
$0\le s<B$、$0\le j\le e$ とすると
$5^j[u^{jB+s}]H$ は整で、還元は

$$
 (-1)^j[u^sV^j]\bar G+
 \sum_{m<s,\;0\le\ell\le e}\gamma_{m,\ell}[u^mV^\ell]\bar G
$$

の形になる。実際、$m>s$ からの寄与は付値が 1 以上であり、$m=s$ には上の後式を用いる。
$s$ の小さい順に解けば、$K=(e+1)B$ 個の先頭係数で $m<B$ の全係数を復元できる。
また $m<s$ の係数が還元後に全て消える場面では **一つの係数 $[u^{jB+s}]H$ だけ** を使えばよい。

任意の $G$ に対しこれらの係数を全て復元する場合、この $K$ は最小である。
実際、$u$ 次数 $<B$ の $G$ に限っても未知数は $K$ 個ある。先頭 $K-1$ 個以下の
$H$ の係数を零にする線形系には局所体上で非零解があり、係数の一つが単元になるように
規格化できる。この必要性は、特定の $G$ に対する非消滅の必要条件を与えるものではない。

## 3　$2K$ 個の移動による多項式の構成

ここだけ入力の $z$ 次数上限を $n_0\le n$ とする。$U\in\Gamma_b$ が
$\deg_z U\le n_0$、$R_BU\not\equiv0\pmod5$ を満たすとする。$s=\operatorname{ord}_{z=1}\bar U$ とし、
$[X^sy^j]\bar U(1+X,y)\ne0$ となる $j$ を一つ選ぶ。以後

$$
 a=jB+s,\qquad K=(e+1)B,\qquad J=2K,\qquad n_1=n_0+eJ+K
$$

とする。ここでの $K$ は係数の個数である。

[第12稿](../FibonacciTwelve/README.md) (34)–(35) により

$$
 \begin{gathered}
 f(z)=C\log(1-tz)+R(z),\qquad C=\pi/\log q\in\mathcal O^\times,\qquad
 R\in\pi\mathcal O[[z]],\\
 T_i(z)=f(z)-f(q^iz)=\pi\sum_{l=0}^{i-1}\frac{tq^l z}{1-tq^lz},\qquad
 D_i(z)=\prod_{l=0}^{i-1}(1-tq^lz).
 \end{gathered}
$$

移動量 $T_i(z)$ と変数の拡大 $T_bP$ は引数で区別する。
$A_0=\phi-z$、$B_0=z/A_0$、$x_i=q^i-1$ として

$$
 \begin{aligned}
 G(u,V)&=U\big(z+A_0u,\ y+CV+5^b(R(z+A_0u)-R(z))\big),\\
 H(u)&=G(u,\Psi(u))=\sum_{k\ge0}h_k(z,y)u^k,\\
 H(B_0x_i)&=U(q^iz,y-5^bT_i(z)).
 \end{aligned}
$$

最後の等式には $1-t(z+A_0u)=(1-tz)(1-u)$ を使った。$z,y$ の各係数に §2 を適用する。
$\bar R=0$ なので $\bar G$ は多項式となり、還元してから $z=1,y=0$ を代入できる。
このとき $u$ 次数 $<s$ の項は全て消え、

$$
 \left.\overline{5^j h_a}\right|_{z=1,y=0}
 =(-1)^j\overline{A_0(1)}^s\,\bar C^j [X^sy^j]\bar U(1+X,y)\ne0.
$$

ここで $\overline{A_0(1)}\ne0$ を用いた。

点 $x_0,\ldots,x_{J-1}$ に対するラグランジュ補間の $i$ 番目の基底多項式の
$a$ 次係数を $l_{a,i}$ と置き、次の多項式を作る。

$$
 Q_{\rm loc}(z,y)=5^j z^{K-a}A_0^a D_J(z)^e
 \sum_{i<J}l_{a,i}U(q^iz,y-5^bT_i(z)).
$$

$k<J$ では $\sum_i l_{a,i}x_i^k=\mathbf1_{k=a}$。$k\ge J$ ではこの和は
$X^k$ を $\prod_i(X-x_i)$ で割った余りの $X^a$ 係数であり、節点の次数 $k-a$ の
整数係数斉次式である。$v(x_i)\ge1/2$ よりその付値は $(k-a)/2$ 以上である。
§2 から $h_k$ の各係数の付値は $-k/B$ 以上だから、$B_0^{k-a}$ が整係数であることと

$$
 (k-a)/2-k/B\ge k(1/4-1/B)\ge k/20>0\qquad(k\ge J)
$$

を使える。この評価は $e$ に一様である。よって $Q_{\rm loc}$ は整係数で

$$
 Q_{\rm loc}\equiv z^K D_J^e\,5^jh_a\pmod\pi,\qquad
 Q_{\rm loc}(1,0)\in\mathcal O^\times .
$$

実際 $\bar q=1$、$\bar t=2$ なので $D_J(1)$ は単元である。$D_J^e$ は分母を全て払い、
$z$ 次数は $n_1$ 以下になる。

## 4　整数への降下と小さい拡大率

任意の整数 $0\le c\le b$ に対し、$Q_{\rm loc}(z,5^{b-c}y)$ も整係数で $(1,0)$ での値は単元である。
この多項式は次の行の局所体上の線形結合である。

$$
 V_i(z,y)=z^{K-a}A_0^aD_J(z)^e U(q^iz,5^{b-c}y-5^bT_i(z))\qquad(i<J).
$$

$P=T_b^{-1}U$ と置くと、$y=5^c(f(z)+Y)$ を代入した後の $U$ の部分は
$P(q^iz,f(q^iz)+Y)$ となる。従って §1 の $w_h$ はすべて保たれる。
$V_i$ を $\mathbb Z[\phi]$ の基底 $1,\phi$ で分けた整数の各行にも同じ条件が成り立つ。

これらの整数行の有理線形包と標準整数格子との交わりは飽和している。
その格子基底を標準整数格子の基底に延長すれば、整係数の局所解がこの格子基底の
$\mathcal O$ 線形結合になると分かる。従ってある格子元が $(1,0)$ で法 5 非零である。
それを元の整数行から選んだ有理基底で表し、各倍率を 5 の整数倍だけ変えて
絶対値を $5/2$ 以下にする。こうして得た $U_c\in\mathbb Z[z,y]$ は
$U_c(1,0)\not\equiv0\pmod5$ で、$U_c(z,5^c Y)$ は元の原点条件を満たす。

$H$ を係数の最大絶対値、$N_1=(n_1+1)(e+1)$ とすると

$$
 \log_2 H(U_c)\le \log_2 H(U)
 +(2Jn_0+eJ^2)\log_2\phi
 +O\big(e(J+b)+\log(2N_1)\big).
$$

暗黙の定数は絶対定数である。実際、両実埋め込みで $|q^i|^{n_0}\le\phi^{2Jn_0}$ であり、
係数絶対値和について $\|D_J\|_1\le2^J\phi^{J^2}$、
$\|D_JT_i\|_1\le\sqrt5 J\,2^J\phi^{J^2}$ となる。変数の倍率は $5^b$ 以下で、
$A_0^a$ の費用は $(1+\phi)^K$ 以下である。整数行への分解は固定行列であり、
丸めで用いる行は高々 $N_1$ 本である。

§5 では $c=b$ のまま降下し、§6 では $c$ を小さくできることを使う。

## 5　代数性の下でのノルム評価

(60) を証明する。$\Delta_b(n)>0$ の添字だけを考えればよい。
[第8稿 (L1)](../FibonacciEight/lattice.md) を法 5、半径 $10N^2/\Delta_b(n)$ で使うと、
$R_BU\not\equiv0\pmod5$ で

$$
 U\in\Gamma_b,\qquad \log_2H(U)\le -\log_2\Delta_b(n)+\log_2(10N^2)
$$

となる。$n_0=n$、$c=b$ として §4 を適用し、$Q(z,Y)=U_b(z,5^bY)$ を取る。
$e^2B=o(n)$ から $eJ+K=o(n)$ であり、
$2Jn+eJ^2=o(n^2/e)$ である。$b\le\log_5 n$、$e^2=o(n)$ を使えば、
変数を戻す $be\log_2 5$ も含めて

$$
 \deg_z Q\le n_1=n+o(n),\qquad
 \log_2 H(Q)\le -\log_2\Delta_b(n)+o(n^2/e),\qquad
 \operatorname{ord}_0 Q(z,f(z))\ge4n+1.
$$

$S$ を代数的と仮定し、$\mathbb Q(S)$ の 5 上の素点を一つ固定する。$b\to\infty$ なので、
十分先では $5^b S$ は極大イデアルに属する。$U_b(1,0)$ が単元であることから
$Q(1,S)=U_b(1,5^b S)\ne0$ である。この点で $b\to\infty$ が必要になる。

$L=4n+1$、$p=\lfloor (L-n_1)/e\rfloor$ と置く。$p$ は十分先で正整数である。
ビネの公式から

$$
 f(z)=\sqrt5\sum_{l\ge0}\frac{tq^lz}{1-tq^lz}.
$$

右辺は極を避けたコンパクト集合で正規収束する。半径 $\phi^{2p}$ の円の内部にある
$p$ 個の単純極は $D_p$ で払える。円周上で $|tq^lz|=\phi^{2p-2l-1}$ なので
$|f(z)|=O(p+1)$、$|D_p(z)|\le2^p\phi^{p^2}$ である。
また $|D_p(1)|\ge\prod_{l\ge0}(1-|tq^l|)>0$ である。
$D_p(z)^e Q(z,f(z))/z^L$ に最大値原理を適用すると

$$
 \begin{aligned}
 \log_2|Q(1,S)|
 &\le\log_2H(Q)+\big(ep^2-2p(L-n_1)\big)\log_2\phi
      +O\big(ep+e\log(2p)+\log(2N_1)\big)\\
 &=\log_2H(Q)-(9\log_2\phi+o(1))\,n^2/e .
 \end{aligned}
$$

ここで $ep^2-2p(L-n_1)=-(L-n_1)^2/e+O(e)$ を用いた。

固定正整数 $d_0$ で $d_0S$ を代数的整数にする。$d_0^e Q(1,S)$ は非零の代数的整数であり、
指定した実埋め込み以外の各埋め込みで、絶対値の 2 を底とした対数は
$\log_2H(Q)+O_S(e+\log(2N_1))$ 以下である。複素埋め込みを共役ごとに両方数える。
ノルムの絶対値が 1 以上なので

$$
 0\le d\log_2H(Q)-(9\log_2\phi+o(1))\,n^2/e.
$$

$H(Q)$ の上界を入れると (60) が従う。□

## 6　固定した $e$ での高さ上界を全ての許容 $b$ に広げる

ここでは [局所評価](local.md) の $T\ge24$、$m=\lceil\exp T\rceil$、
$e=\lceil T^2\exp T\rceil$ を固定する。$w_h$ は元の $n$ で設定したままとする。
十分大きい $n$ と

$$
 5\le B=5^{b+1}\le \frac{n}{(e+1)(e+2)}
$$

の全てについて、ある $U\in\Gamma_b$ が
$R_BU\not\equiv0\pmod5$、$\log_2H(U)=O_e(n^2)$ を満たすことを示す。

$B'=5^{b'+1}$ を $n/(8(e+1)(e+2))$ 以下で最大の 5 のべきとする。従って
$B'>n/(40(e+1)(e+2))$ である。
$b\ge b'$ なら (51) の階数下界は $n$ の正定数倍以上である。(52) に
$\log_2 H=C_e n^2$ を入れると短い解の張る空間の余次元は
$(\mathcal E_T/C_e+o_e(1))n$ 以下となる。$C_e$ を十分大きく取れば (51) の下界を下回る。
[式 (45)](heights.md) の飽和と丸めでこの場合の主張が従う。

$b<b'$ の場合、$n_0=\lfloor3n/4\rfloor$ まで入力次数を狭め、拡大率を $b'$ とする。
(51) はこの次数にも成立する。(52) の証明でも、[第12稿](../FibonacciTwelve/README.md) (25) の
列数を $(n_0+1)(e+1)$ に変えればよい。$w_i=O_e(n_0)$ であり、右辺の三乗和は元の
$w_i$ だけに依存する。原点の階数は引き続き $\sum_iw_i$ だから、(52) と同じ上界を得る。
従って前段と同じ次元比較により、
$R_{B'}U'\not\equiv0\pmod5$、$\log_2H(U')=O_e(n^2)$ の解を得る。
§§3–4 で入力を $U'$、$K=(e+1)B'$、$J=2K$、出力の拡大率を $c=b$ とすれば

$$
 n_1=n_0+(2e+1)(e+1)B'
 \le \frac{3n}{4}+\frac{(2e+1)n}{8(e+2)}<n.
$$

出力 $U_b$ は全ての原点条件を保ち、$U_b(1,0)$ は法 5 で非零である。
従って $R_BU_b\not\equiv0\pmod5$ であり、高さの対数は $O_e(n^2)$ である。
$T_b^{-1}$ で戻すときの高さの倍率は $5^{be}$ 以下である。(48) の下界と (45)–(47) を併せると
全範囲で $H_{\rm good}=2^{\Theta_e(n^2)}$、$\Delta_b=2^{-\Theta_e(n^2)}$ となる。
(54) の両側評価をこの範囲に拡張した。小さい $b$ については (53) の数値定数までは主張しない。

ここでの定数 $C_e$ は $e$ とともに大きくなり得る。
この結果だけでは (60) の仮定に必要な $o(n^2/e)$ の上界は得られない。

## 検算

[check_recovery.py](check_recovery.py) は標準ライブラリの有理数演算を用い、
§2 の係数の付値・対角成分と、低次係数が法 5 で消える場合の一行による復元を調べる。
本ディレクトリで `python3 -B check_recovery.py` を実行すると、係数 2015 個と復元例 68 個を検算する。
有限例の検算であり、(60) の仮定を満たす列の存在を示す計算ではない。
