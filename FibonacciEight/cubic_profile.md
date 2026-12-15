# 全係数の同時評価を二つの双対格子の個数で判定する

[丸めの章 §7](cubic_rounding.md) では、短い双対ベクトルがそれぞれ全格子に小さく延長できるかを調べた。ここでは **一つの延長を土台に、全格子の短い双対ベクトルを全て足す**。二つの格子の点数の比を取ると、短いベクトルが張る次元を長さごとに比べるだけでよくなる。個々の延長、基底の変換係数、延長可能な部分格子の飽和指数に上界を課さない。

[高さの章 (W1)](cubic_window.md) の $p,\nu$ と格子を使う。例えば $p=\nu=64$ なら、§3 の $s_0(t),s(t)$ に対する次の判定が得られる。

$$
 \boxed{\quad
 \frac1n\int_{1/132000}^{44} (s_0(t)-s(t))\,dt
   \ \le\ \frac{3587}{10^{15}} .
 \quad}                                                              \tag{P1}
$$

十分大きい **全ての区間** $[N,2N]$ のどこかの 4 の倍数 $n$ で (P1) を示せば、全項和 $S$ の超越性が従う。(P1) 自体の証明は得ていない。[一つの長さでの判定 (D5)–(D6)](dual_chain.md) では、右辺を $\delta h+o(1)$ とした上界を無条件に得る。§4 は積分を有限個の階数比較に移す。§5 では実際の格子の極から来る項が差の中で消える量を評価する。

## 1　目標座標の双対側に有限個の点を取る

ユークリッド内積を使い、格子の双対はそれぞれの実線形包の中で取る。

$$
 \begin{gathered}
 E=\operatorname{span}_{\mathbb R}\Lambda,\quad
 W=\operatorname{span}_{\mathbb R}\Lambda_0,\quad
 \mathcal V=E\cap W^\perp,\quad \pi=\operatorname{pr}_W|_E,\quad
 r=\dim E,\quad r_0=\dim W,\\
 \Gamma=\operatorname{pr}_{\mathcal V}\Lambda,\qquad
 K_L(b)=\{y\in L:\|y\|_2\le b\},\qquad \eta=r^2/B_n .
 \end{gathered}
$$

$C|_{\mathcal V}$ は $\mathbb R^a$ への同型である。[整数指数 (I1)](cubic_index.md) から $N_n\mathbb Z^a\subset C\Lambda$、$\log_\phi N_n=O(n^{3/2})$。この証明は $Y$ を使わない。$e_j$ を座標単位ベクトルとし

$$
 u_j=(C|_{\mathcal V})^{-1}(N_ne_j)\in\Gamma,\qquad 0\le j<a
$$

と置く。これは整数解の直交射影で、同じ出力を持つ実数解のうち最短のものである。従って [一様有界な実数解 (E1)](cubic_elliptic.md) から

$$
 \|u_j\|_2\le L_j=C_1 N_n,\qquad
 4\eta L_j<1 .                                                       \tag{P2}
$$

最後は $\log_\phi N_n=O(n^{3/2})$ より十分大きい $n$ で成立する。$L_j$ は実際の長さに替えてもよい。$u_j$ は $\mathcal V$ の実基底であり、$\Gamma$ の整数基底である必要はない。

$M_j$ を $4\eta L_jM_j<1$ を満たす正整数とする。次の集合は $\prod_j M_j$ 個の点からなる。

$$
 \mathcal T=\{z\in\mathcal V:
    \langle z,u_j\rangle\in\{0,1/M_j,\ldots,(M_j-1)/M_j\}
       \quad(0\le j<a)\}.
$$

$z,z'\in\mathcal T,\ v\in\Lambda^*,\ \pi v=0$ のとき、

$$
 \|v-(z-z')\|_2\le4\eta
   \quad\Longrightarrow\quad z=z',\quad v=0.                          \tag{P3}
$$

実際、$v$ と $u_j$ の内積は整数である。$v\in\mathcal V$ なので、射影前の整数解と対にしても同じ値になるからである。仮定から $\langle z-z',u_j\rangle$ はこの整数から $1/M_j$ 未満にある。従って全ての成分が等しく、さらに $|\langle v,u_j\rangle|<1$ と基底性から $v=0$ となる。

## 2　有限の個数比較

**命題。** 次は $x\in\Lambda,\ Cx\ne0,\ \|x\|_2\le B_n$ の十分条件である。

$$
 \boxed{\quad
 \#K_{\Lambda_0^*}(2\eta)
    < \left(\prod_{j=0}^{a-1}M_j\right)\#K_{\Lambda^*}(\eta).
 \quad}                                                              \tag{P4}
$$

**証明。** そのような解がないとする。$\Lambda^*$ の上で整数値を取る $E$ 内のベクトルは $\Lambda$ の元である。長さが $B_n$ 以下のものは全て $W$ に入り、全ての $z\in\mathcal T$ と直交する。従って [OAI の TransferLaws.euclidean](../lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transfer.lean#L35-L44) に $\Lambda^*,z,B_n$ を入れると、各 $z$ に対し $v_z\in\Lambda^*$ で $\|v_z-z\|_2\le\eta$ となるものがある。

次の写像を作る。

$$
 \mathcal T\times K_{\Lambda^*}(\eta)
   \longrightarrow K_{\Lambda_0^*}(2\eta),\qquad
 (z,k)\longmapsto\pi(v_z+k).
$$

$\pi\Lambda^*\subseteq\Lambda_0^*$ かつ $\pi z=0$ なので右辺に入る。像が一致すれば $v=(v_z+k)-(v_{z'}+k')$ は $\pi v=0$ を満たし、$z-z'$ から距離 $4\eta$ 以内にある。(P3) から $z=z',\ v=0$、従って $k=k'$。単射が得られ、(P4) に反する。$\square$

[DualPacking.lean](DualPacking.lean) は (P3) の内積による判定、単射による個数比較、OAI の転移定理を呼ぶ対偶を証明する。そこでは $\Lambda$ を $\Lambda^*$ 上で整数値を取るベクトルで表す。

**有限計算。** $L$ の整数基底 $b_i$ の直交化後の長さを $d_i$、階数を $l>0$ とすると

$$
 \prod_i\left(2\left\lfloor\frac{b}{l\|b_i\|_2}\right\rfloor+1\right)
 \ \le\ \#K_L(b)\ \le\
 \prod_i\left(\left\lfloor\frac{2b}{d_i}\right\rfloor+1\right).
$$

左は各整数係数を独立に選ぶ。右は [Alpöge 氏らの babai](../alpoge/rh-grh/lean/src/ReciprocityTheory/ReducedBases/LatticeReduction.lean#L79-L122) と同じ順で最後から係数を決める。後の係数が固定されると、次の係数は長さ $2b/d_i$ の区間に入る。階数 0 では 1 とする。従って (P4) の左側に上界、右側に下界を入れる検査には、二つの格子を別々に簡約して使える。

## 3　全ての長さにわたる階数の差

対数の底は $\phi$ とする。$L$ の逐次極小を $\lambda_i(L)$ とし、

$$
 s_L(t)=\dim_{\mathbb R}\operatorname{span}K_L(\phi^{-tn^2}),\qquad
 s_0(t)=s_{\Lambda_0^*}(t),\qquad s(t)=s_{\Lambda^*}(t).
$$

この節の $s(t)$ は **射影する前** の次元である。$T=9p/16+8$ と置くと、十分大きい $n$ について $s_0(t)=s(t)=0$ $(t\ge T)$ となる。[整数化の章 (B13)](cubic_lift.md) の実基底のどれかと非零の整数値を取るため、非零の双対ベクトルの長さは $\phi^{-Tn^2}$ より大きい。全格子の実基底には (B1) も使う。

**個数から面積へ。** [OAI の GoN.card_le と le_card](../lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Count.lean#L172-L228) の形を使う。任意の階数 $l$ の格子で

$$
 \prod_{i=1}^l\max(1,b/((l+1)\lambda_i(L)))\le\#K_L(b)
 \le\prod_{i=1}^l\max(1,4b/\lambda_i(L)).
$$

下界では逐次極小を実現する独立なベクトルの非負整数倍を足す。上界では点対の差が長さ $2b$ 以下であることから始める。差の属する長さ $2b$ 以下の格子点で生成される群の階数を $d$ とする。一点を原点に移してこの群の 2 倍を法に分けると高々 $2^d$ 組となる。各組で差を半分にし、同様に続ける。$\lambda_i$ が寄与する段数は $2b\ge\lambda_i$ なら $1+\lfloor\log_2(2b/\lambda_i)\rfloor$、他は零である。

格子の階数は $O_p(n)$、$\log\eta=-hn^2+O_p(\log(2n))$ である。$b=\eta,2\eta$ のどちらでも

$$
 \log\#K_L(b)
   =\sum_i\max(0,-hn^2-\log\lambda_i(L))+O_p(n\log(2n))
   = n^2\int_h^\infty s_L(t)\,dt +O_p(n\log(2n)).                       \tag{P5}
$$

$M_j=\lfloor1/(8\eta L_j)\rfloor$ とすれば (P2) より

$$
 \begin{aligned}
 \log\prod_j M_j
   &\ge ahn^2-O_p(n^{5/2})\\
   &=c_* n^3-O_p(n^{5/2}),\qquad
 c_*=\delta h>0 .
 \end{aligned}                                                        \tag{P6}
$$

(P4)–(P6) から、固定 $\epsilon>0$ に対して

$$
 \boxed{\quad
 \frac1n\int_h^T (s_0(t)-s(t))\,dt\le c_*-\epsilon
 \quad}                                                              \tag{P7}
$$

ならば十分大きい $n$ で短い解の $Cx$ を非零にできる。$p=\nu=64$ では $T=44,\ c_*>3587/10^{15}$ となり (P1) を得る。

**どの延長が必要か。** $S(t)=\operatorname{span}K_{\Lambda^*}(\phi^{-tn^2})$ とする。$\pi S(t)$ は補正側の同じ長さの短いベクトルの線形包に入るので

$$
 s_0(t)-s(t)\le s_0(t)-\dim\pi S(t).
$$

右辺が各固定 $h<t<T$ で $o(n)$ なら、$s_0(t)/n\le2R$ と優収束から (P7) が従う。大きな係数の線形結合によって初めて張れる場合もよい。[別の判定 (D5)](dual_chain.md) は、比較する半径に差を付けて一つの長さでの不足を検出する。

## 4　有限個の階数比較に替える

格子の階数をそのまま使ってもよいが、行ごとの分母による上界を使えば比較する点を減らせる。$A_p=9+9p/8$ と書く。$i=0,1$ に対し $L_0=\Lambda_0^*,\ L_1=\Lambda^*$ とすると

$$
 \int_0^\infty s_{L_i}(t)\,dt\le (A_p+o(1))n.                          \tag{P8}
$$

実際、整数核は飽和しているので、標準基底をその実線形包に射影したベクトルは双対格子に入り、全体を張る。従って全ての逐次極小は 1 以下である。逐次極小を実現する独立なベクトルの体積から $\prod_j\lambda_j(L_i)\ge\det L_i$。また、原点条件の整数行列から独立な行を極大に選ぶと、行格子の飽和の共体積は整数核の共体積に等しい。これは直交補空間の原始プリュッカー座標が、符号と添字の補集合を除いて一致するためである。未飽和の行の長さの積はその上界である。補正側では初めから目標列を除く。[高さの章 §6](cubic_window.md) の $D_k$ を使えば各行の長さは $D_k\, n^{O_p(1)}$ 以下。二成分を合わせ、$\log(1/\det L_i)\le A_p n^3+O_p(n^2+n\log(2n))$ が従う。これを $n^2$ で割ればよい。

$\xi=c_*/(8A_p)$ と置き、$t_0=h,\ t_{i+1}=\min(T,(1+\xi)t_i)$ として $t_m=T$ で止める。$m$ は非常に大きくなりうるが $n$ に依存しない。次も十分条件である。

$$
 \boxed{\qquad
 s_0(t_{i+1})-s(t_i)\le\frac{c_* n}{2(T-h)}
           \quad(0\le i<m).
 \qquad}                                                             \tag{P9}
$$

$S(t_i)$ の代わりに $\pi S(t_i)$ の次元を引いてもよい。補正側の短いベクトルに対し、全格子側では $\phi^{(t_{i+1}-t_i)n^2}$ 倍まで長いものを数えられる。

**証明。** 任意の非増加な非負関数 $b$ について、$\Delta_i=t_{i+1}-t_i$ とすれば

$$
 \sum_i\Delta_i(b(t_i)-b(t_{i+1}))
 \le \xi\sum_i t_i(b(t_i)-b(t_{i+1}))
 \le \xi\int_0^T b(t)\,dt .
$$

最後の不等式は和を展開し、$h b(h)+\sum_{i=1}^{m-1}\Delta_{i-1} b(t_i)$ で抑えればよい。従って (P7) の積分は
$\sum_i\Delta_i(s_0(t_{i+1})-s(t_i))$ に両関数のこの誤差を加えた値以下である。(P8), (P9) より $c_*n/2+c_*n/4+o(n)$ 以下となり、(P7) を得る。$\square$

逆に $S$ が代数的なら、(W3) の区間の全ての対象 $n$ で、少なくとも一つの $i$ に対し (P9) の逆の狭義不等式が必要になる。$i$ は $n$ ごとに違ってもよい。

## 5　偶数の半径指数で実際に消せる分

[混合三次項の章 §6](cubic_mixed.md) のトレースを、$Y$ の極の同じ半径にある **全ての偏角** に適用する。複素根を一つずつ数体に加える代わりに、有限フーリエ変換で $2p$ 個の $\mathbb Z[\phi]$ 係数に戻す。[OAI の根の単位円上での補間](../lean/OAI/NumberTheory/Transcendence/Tensor/Dual/TorusInterpolation.lean) を参考にした。

$1\le j\le J_0=\lfloor n/(9\ell)\rfloor,\ b=2j,\ \zeta^{2p}=1,\ \gamma=\phi^b\zeta$ とする。関数 $T$ の規格化した極の係数を
$R_b(T;\zeta)=(2p/\sqrt5)\lim_{z\to\gamma}(1-z/\gamma)T(z)$ とする。
$U_i,V_i$ の極の半径の対数は奇数を $i$ で割った数なので、ここでは正則である。他の関数については次が成り立つ。

- $Y_{A,B,s}$ では $b\equiv B\bmod\nu$ なら $\zeta^{2[s-b]_p}$、$b\equiv A\bmod\nu$ なら $-\zeta^{2[s-b]_p}$、他では零である。(W2) の片方の添字を $b$ に固定した幾何級数だけが極を持つ。
- $M_i$ では
  $$
   R_b(M_i;\zeta)
    =\frac pi(1-\phi^{4ib})\zeta^{2i}\mathbf1_{\zeta^{4i}=1}
    =2(1-\phi^{4ib})\zeta^{2i}\sum_{v=0}^{p/(2i)-1}\zeta^{4iv}.
  $$
  実際、$L(z^i)$ の極は偶数の添字 $ib$ から来る
  $\sqrt5\,r^{ib}z^{2i}/(1-r^{2ib}z^{4i})$ の項だけである。

$P_3$ を関数変数についての総次数 3 の部分とし、
$P_3(\phi^b Z,(R_b(T;Z))_T)$ を $Z^{2p}-1$ で割った余りを
$\sum_{v<2p} A_{b,v}(x)Z^v$ とする。ここで $T$ は各関数変数を走り、上の式の $\zeta$ を $Z$ に替える。整数入力なら $A_{b,v}(x)\in\mathbb Z[\phi]$。係数を共役にした実線形形式を $A'_{b,v}$ とする。$\phi^b$ は $\phi^{-b}$ に移るので
$|A'_{b,v}(x)|\ll_p(n+1)\|x\|_2$ である。

一方、$\nu u=2n/(3\ell)+O_p(1)$ として (W6) の円板を使う。$b\le 2n/(9\ell)<\nu u$。$E_u$ は $\gamma$ に単純零点を持つ。実際、(W5) の第一の積で該当する一段の一因子だけが消え、第二の積からは $8$ の倍数の添字を外してある。$E_u/(1-z/\gamma)$ の $\gamma$ での絶対値は一様に正定数以上である。同じ半径では相異なる偏角の有限集合を使い、異なる半径での損失は $\prod_{j\ge1}(1-\phi^{-j/4})^{O_p(1)}>0$ で抑えられる。

(W6) の最大値原理を $\|x\|_2$ に比例する形で使い、$\gamma$ で三重極の係数を取ると、$x\in E$ に対して

$$
 \left|\sum_{v<2p} A_{b,v}(x)\zeta^v\right|
   \le\|x\|_2\,\phi^{-2n^2/(3\ell)+3nb+O_p(n)} .
$$

全ての $\zeta$ で成り立つので、逆変換で各 $A_{b,v}$ も同じ上界を満たす。
$d_j=1/(3\ell)-3j/n,\ k_j=\lfloor d_j n^2\rfloor$ とし

$$
 \lambda_{j,v}=\phi^{k_j}A_{2j,v}+(1-\phi)^{k_j}A'_{2j,v}
$$

と置く。これは整数入力で整数値を取る。$E$ に制限したノルムは $\phi^{-d_j n^2+O_p(n)}$ 以下であり、$W$ に制限しても同じ上界を使える。

**制限後の独立性。** 各 $b$ について $R_b(Y;Z)$ が符号付き単項式になる $Y$ を一つ取れる。$b\bmod\nu$ と異なる偶数類を選んで組にすればよい。$P_3=D(z)Y^3$ とする。全ての $b'=2,4,\ldots,2J_0$ と $\zeta^{2p}=1$ に対して $\phi^{\pm b'}\zeta$ は相異なる $4pJ_0\le n$ 個の点である。$\phi^b\zeta$ で $D(\phi^b\zeta)R_b(Y;\zeta)^3$ を任意の実係数の次数 $2p$ 未満の多項式の $\zeta$ での値にし、他の全ての点で $D$ を零とする。複素共役に対する整合性から実係数の補間多項式 $D$ が得られる。このとき $A'$ 側は全て零になる。原点の二成分は [丸めの章 §4](cubic_rounding.md) の $1,U_1,V_1,\mathcal H,\mathcal H U_1,\mathcal H V_1$ で補正できる。総次数は 2 以下なので $P_3$ は変わらない。従って $W$ 上で全ての $\lambda_{j,v}$ が独立である。

以上から $h\le t\le T$ で一様に

$$
 \min(s_0(t),s(t))\ge
       \frac{2pn}{3}\left(\frac1{3\ell}-t\right)_+-O_p(1).
$$

(P7) の両方の階数から全く同じ本数を引ける。この共通部分が $n$ で割った積分に占める量は少なくとも

$$
 \boxed{\ \frac p3\left(\frac1{3\ell}-h\right)^2-o(1).\ }              \tag{P10}
$$

$p=\nu=64$ なら主項は $1203409/7350750000$ となり、許容差 $c_*$ の **4500 万倍を超える**。全方向を一方だけで数えると失敗する理由がこれで分かる。差を取った後の他の方向の上界はここからは出ない。

## 6　個別の延長では捉えにくい例

$Q$ を偶数とし、平面内で
$\Lambda=\{(z,Q(v-z/2)):z,v\in\mathbb Z\},\ C(z,y)=z$ とする。$W$ は縦軸で、$\Lambda_0^*=(1/Q)\mathbb Z$、
$\Lambda^*=\{(a+b/2,b/Q):a,b\in\mathbb Z\}$。
$u_0=(1,0)$ を使える。$0<\eta<1/2$ では

$$
 \#K_{\Lambda_0^*}(2\eta)=2\lfloor 2Q\eta\rfloor+1,\qquad
 \#K_{\Lambda^*}(\eta)=2\lfloor Q\eta/2\rfloor+1.
$$

$B\ge256,\ Q=B^3$、$B$ は 2 のべきとし、$\eta=4/B,\ M_0=B/32$ とすれば (P4) が成立する。実際 $(2,0)$ が短い解である。ところが $1/Q$ を延長する水平成分の絶対値は最低でも $1/2$ になる。

$a$ 個の直交直和でも、[丸めの章 (E)](cubic_rounding.md) の水平成分の上限が $1/2$ 未満で $e_i/Q$ が検査範囲に入る場合、例外空間の次元は少なくとも $a$ である。各 $e_i/Q$ から引く例外ベクトル $v_i$ は $Qv_i\equiv e_i\bmod 2$ を満たす必要があり、これらは独立だからである。一方、$2e_i/Q$ は全て延長でき、(P5) では 2 倍の差しか生じない。この例は (E) の例外空間を小さくする方法と、長さを変えて本数を比べる方法の違いを示す。

## 7　合同による別の帰結

[丸めの章 (R10)](cubic_rounding.md) の記号で、補正列と目標列の行列を $A_{\rm c},A_{\rm t}$ とする。$N_{\rm col}=R(n+1)+a$ と置く。短い解に $Cx\ne0$ のものがなければ、任意の $\beta\in(\mathbb R/\mathbb Z)^a$ に対して

$$
 \begin{gathered}
 \exists\lambda,\qquad
 \operatorname{dist}_2(A_{\rm c}^{\mathsf T}\lambda,\mathbb Z^{N_{\rm col}-a})
        \le N_{\rm col}^2/B_n,\qquad
 \|N_n A_{\rm t}^{\mathsf T}\lambda-\beta\|_{(\mathbb R/\mathbb Z)^a,\infty}
        \le N_n N_{\rm col}^2/B_n .
 \end{gathered}                                                       \tag{P11}
$$

実際、行ベクトルの実線形包と $\mathbb Z^{N_{\rm col}}$ の和に、§2 と同じ転移定理を使う。双対は $\Lambda$ である。$\beta$ の実代表を取り、目標成分が $\beta/N_n$、他が零の点に適用すればよい。$r_0\ge R(n+1)-6n$ と $R\ge354$ より $N_{\rm col}^2\le2r_0^2$。

従って $0<\sigma<h$、$Q=\lfloor\phi^{\sigma n^2}\rfloor,\ \tau=1/(16aQ)$ とすると、(R11) の分離条件を満たす族を

$$
 k=a\lfloor\log_2(4aQ)\rfloor
     =\frac{\delta\sigma}{\log_\phi 2}n^3+o(n^3)                          \tag{P12}
$$

本取れる。$\beta=2^{-i}e_j$ $(1\le i\le\lfloor\log_2(4aQ)\rfloor,\ 0\le j<a)$ を全て使う。符号付き非自明和は少なくとも一成分で整数から $1/(4aQ)=4\tau$ 以上離れる。近似後の誤差は合計でも $kN_nN_{\rm col}^2/B_n=o(\tau)$。ここで $\log N_n=O(n^{3/2})$ を使った。全ての包含極大な族についても、(P11) と極大性から半径 $\tau+N_n N_{\rm col}^2/B_n$ の $3^k$ 個の立方体で単位トーラスを覆えるので $k\gg n^3$ である。

従来の $n^3/\log n$ の下界から対数の損失が消える。逆に (P11) の精度で近似できない $\beta$ が一つでもあれば、短い解がある。(P11) は転移の帰結であり、実際のテイラー係数の行列でそのような $\beta$ を見つける段階は残る。

**検算範囲。** [check_dual_packing.py](check_dual_packing.py) は §2 の単射、§5 の規格化した極の係数とフーリエ変換、§6 の指数 2 の例、§7 の二進格子を有限の例で確認する。漸近評価と超越性への適用は Lean の検証範囲に含めていない。
