# 混合三次項の係数を保ったまま整数解に戻す

[混合三次項の構成](cubic_mixed.md) の格子を扱う。[第7稿 §6 の (8)](../FibonacciSeven/residue_pairs.md) は、直交射影で得た一つの点を、核の全方向で丸める。ここでは多数の射影点の差を取る。さらに、丸めが必要な方向を短い双対ベクトルの張る空間に限定する。

§6 の (R7) は双対ベクトルの延長、§§8–9 の (R10)–(R12) はテイラー係数の合同を使う。**短い双対ベクトルが多数あっても、小さいまま全格子に延長できる方向は、個別の丸めの費用から除ける。** (R6) は途中の比較であり、§5 で述べる極の障害がある。(R7) の評価を必要な頻度で満たす証明は得ていない。旧構成の純三乗には[実数上の共体積による障害](cubic_volume.md)があるため、応用は混合三次項に限る。

## 1　係数空間と二つの格子

$p\ge112$ は 8 の倍数、$n$ は 4 の正の倍数とし、$p$ を固定する。$U,V$ は $f(z),f(-z)$、$U_j,V_j$ は $f(z^j),f(-z^j)$ $(j=2,4)$ に対応する。$Y_{ab}$ は $1\le a<b\le p$ がともに偶数のときの [第7稿の $h_{ab}$](../FibonacciSeven/residue_pairs.md) に対応する。[混合三次項の構成](cubic_mixed.md) の有理係数の三関数 $M_i$ $(i=1,2,4)$ も含める。総次数上限は 3、$V,V_2,V_4$ の合計次数が 3 の項には $VV_2V_4$ だけを許す。この項に対しては

$$
 g(z)=\prod_{i\in\{1,2,4\}}(1-z^{4i}),\qquad g(z)z^u VV_2V_4
$$

をそれぞれ一つの入力座標とする。$C$ はこの座標、すなわち $[VV_2V_4]P/g$ の $z^u$ 係数を取り出す写像であり、

$$
 w=\lfloor\delta n\rfloor,\qquad 0<\delta<1/2,\qquad
 0\le u\le w,\qquad a=w+1
$$

とする。他の許された単項式の $z$ 次数上限は $n$ であり、十分大きい $n$ では $w+28\le n$ である。$m=\binom{p/2}2,\ R=\binom{m+12}3-10$ とすると、目標列以外の単項式数は $R$ となる。原点での $3n$ 次以上の消滅条件を基底 $1,\phi$ で二成分に分ける。行ごとに分母を払った整数行列を $A$、その列数を $N=R(n+1)+a$ として

$$
 \Lambda=\ker A\cap\mathbb Z^N,\quad \Lambda_0=\Lambda\cap\ker C,\quad
 W=\operatorname{span}_{\mathbb R}\Lambda_0,\quad r_0=\dim W,\quad
 \mathcal V=(\operatorname{span}_{\mathbb R}\Lambda)\cap W^\perp .
$$

$\operatorname{pr}$ は直交射影、格子の行列式はその張る空間内の共体積とする。§4 の補間により $C\Lambda$ は階数 $a$ である。$\Lambda_0$ は $\Lambda$ で飽和しており、[共体積の式 (V1)](cubic_volume.md) と同じ基底の分解から

$$
 \Gamma=\operatorname{pr}_{\mathcal V}\Lambda,\qquad
 q_0=\det\Gamma=\frac{\det\Lambda}{\det\Lambda_0}
     =I J,\qquad I=[\mathbb Z^a:C\Lambda],\quad
 J=|\det(C|_{\mathcal V})|^{-1}.                                      \tag{R1}
$$

$B>0$ とする。以下では $Cx\ne0,\ \|x\|_2\le B$ となる $x\in\Lambda$ を求める。入力座標の最大絶対値は $B$ 以下、$g$ を展開した後の最大絶対値は $8B$ 以下になる。$r_0=0$ なら $\Gamma=\Lambda$ に直接ミンコフスキーの定理を使えるので、以下 $r_0>0$ とする。対数の底は $\phi=(1+\sqrt5)/2$ とする。

## 2　一つの大きな直交成分の費用を対数にする

$\Lambda_0$ の任意の整数基底のグラム・シュミット直交化の長さを $d_i$ とする。次は十分条件である。

$$
 \boxed{\displaystyle
 q_0\prod_{i=1}^{r_0}
   \left\lceil\frac{2\sqrt{r_0}\,d_i}{B}\right\rceil
     < \left(\frac{B}{2\sqrt a}\right)^a .}                          \tag{R2}
$$

**証明。** $\mathcal V$ 内の一辺 $B/(2\sqrt a)$ の立方体の平行移動に含まれる $\Gamma$ の点数は、基本領域で平均すると立方体の体積を $q_0$ で割ったものに等しい。従って (R2) なら、天井関数の積より多くの点を同時に取れる。

各点を $\Lambda$ に持ち上げ、[Alpöge 氏らの babai](../alpoge/rh-grh/lean/src/ReciprocityTheory/ReducedBases/LatticeReduction.lean#L79-L122) と同じ順に後ろから整数倍を引く。$W$ の各正規直交成分が $[-d_i/2,d_i/2]$ に入る。各区間を (R2) の対応する天井関数個の小区間に分けると、同じ小箱に二点入る。その差は $\mathcal V$ 成分が非零で長さが $B/2$ 以下、$W$ 成分も長さが $B/2$ 以下である。従って所要の解である。$\square$

特に $\log^+x=\max(0,\log x)$ として、左辺の対数は

$$
 \log q_0+\sum_i\log^+(d_i/B)+O(N\log(2N))
$$

である。主項は $\log\det\Lambda-\sum_i\log\min(d_i,B)$ とも書ける。長い方向が一つあるときも、その超過分だけを見積もればよい。

## 3　短い双対ベクトルだけを使う

$\Lambda_0^*=\{u\in W:\langle u,\Lambda_0\rangle\subset\mathbb Z\}$ とする。

$$
 H_*=\frac{2r_0^2}{B},\qquad
 \mathcal K=\{u\in\Lambda_0^*:\|u\|_2\le H_*\},\qquad
 S_0=\operatorname{span}_{\mathbb R}\mathcal K,\quad t_0=\dim S_0,\quad
 L=\operatorname{pr}_{S_0}\Lambda_0,\qquad \epsilon=\frac1{8H_*}.
$$

$S_0$ は有理部分空間であり、$L$ は $S_0$ の格子となる。$\gamma\in\Gamma$ の任意の持ち上げ $x\in\Lambda$ に対し

$$
 \chi(\gamma)=\operatorname{pr}_{S_0}x\bmod L
$$

は持ち上げによらない。$S_0/L$ の距離にはユークリッド商距離を使う。

**双対判定。** $y\in W$ とする。[OAI の TransferLaws.euclidean](../lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transfer.lean#L35-L44) と[その証明](../lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transference.lean#L410-L430)を $W,\Lambda_0,H_*$ に使うと

$$
 \left(\forall u\in\mathcal K,\quad
   \|\langle u,y\rangle\|_{\mathbb R/\mathbb Z}\le1/8\right)
 \Longrightarrow \operatorname{dist}_2(y,\Lambda_0)\le B/2 .         \tag{R3}
$$

これは $S_0$ に射影した $y$ が $L$ から距離 $\epsilon$ 以内なら成立する。逆に、ある $u\in\Lambda_0^*$ で
$\|\langle u,y\rangle\|_{\mathbb R/\mathbb Z}>b\|u\|_2$ なら $\operatorname{dist}_2(y,\Lambda_0)>b$ である。従って $\|\gamma\|\le B/2$ の非零点で $y=\operatorname{pr}_W x$ が持ち上げに失敗するなら、必ず長さ $H_*$ 以下で $1/8$ を超えるずれを検出する双対ベクトルが一つある。

**使う方向をさらに選べる。** 有理線形写像 $F:\mathcal V\to S_0$ を一つ取り、

$$
 P_F=L+(\operatorname{pr}_{S_0}-F\operatorname{pr}_{\mathcal V})\Lambda,
 \qquad I_F=[P_F:L],\qquad
 J_F=\sqrt{\det(1+F^*F)},\qquad
 K_F=\#\{u\in P_F:\|u\|_2\le\epsilon/2\}.
$$

有理性から $I_F$ は有限である。$F=0$ でもよい。次の十分条件を得る。

$$
 \boxed{\displaystyle q_0 J_F\,\frac{I_F}{K_F}
    <\left(\frac{B}{2\sqrt a}\right)^a .}                           \tag{R4}
$$

**証明。** $\Gamma$ のグラフ格子 $\{(\gamma,F\gamma)\}$ の共体積は $q_0J_F$ である。§2 の平均をこのグラフの張る空間で取ると、直径 $B/2$ の立方体に $I_F/K_F$ より多い点が入る。それぞれに $\chi(\gamma)-F\gamma\bmod L$ を対応させる。$L$ の非零ベクトルは長さが $1/H_*$ 以上である。実際、$\mathcal K$ の少なくとも一つとの内積が非零整数になる。従って $K_F$ 個の点は法 $L$ で相異なる。各対応先にこれらを加えると $P_F/L$ 内で二つの集合が重なる。

差を取り直した $\gamma$ は非零で $\|(\gamma,F\gamma)\|_2\le B/2$、対応先は法 $L$ で長さが $\epsilon$ 以下となる。持ち上げ $x$ に対し $y=\operatorname{pr}_W x-F\gamma$ に (R3) を使う。ある $\lambda\in\Lambda_0$ で

$$
 \|x-\lambda\|_2\le\|\gamma+F\gamma\|_2+\|y-\lambda\|_2\le B .
$$

$C(x-\lambda)\ne0$ も従う。$\square$

$S_0$ に含まれ $P_F$ の元で張られる次元 $j>0$ の任意の空間 $T$ に、§2 の平均を適用して一点を引けば

$$
 K_F\ge
 \frac{(\epsilon/(2\sqrt j))^j}{\det(P_F\cap T)} .
$$

従って $I_F/K_F$ は $I_F$ と $I_F(2\sqrt j/\epsilon)^j\det(P_F\cap T)$ の小さい方で抑えられる。$T=S_0$ なら $I_F\det P_F=\det L$ であり、整数の指数が相殺する。$t_0=0$ の場合には $I_F=J_F=K_F=1$ である。

**計算に使う式。** $A=(A_0,A_1)$ とし、最後の $a$ 列が目標の列、$x=(v,z)$ とする。従属な行を除き、$A_0$ を行フルランクに取る。$D=A_0^{\mathsf T}(A_0A_0^{\mathsf T})^{-1}A_1$ とすると $\gamma=(-Dz,z)$、$y_0=\operatorname{pr}_W x=(v+Dz,0)$ である。$u\in\Lambda_0^*$ は整数ベクトル $(m,0)$ の $W$ への射影として書ける。実際、飽和部分格子上の整数値線形形式は整数基底の延長で全空間に伸びる。[OAI の extend_integer](../lean/OAI/NumberTheory/Transcendence/Tensor/Dual/Separation.lean#L139-L176) も同じ延長を扱う。従って

$$
 \langle u,y_0-F\gamma\rangle
 \equiv m^{\mathsf T}Dz-\langle u,F\gamma\rangle\pmod{\mathbb Z}.
$$

右辺は整数の持ち上げ $v$ を先に構成しなくても計算できる。$\Lambda_0^*\cap S_0$ は $L$ の双対格子なので、この格子の基底について右辺を並べ、$z\in C\Lambda$ を動かした像の位数が $I_F$ になる。

**(R2) と (R4) の違い。** 一例として、偶数 $Q\ge10^6$、$B=100$ とし、$x=(z,v,Qv+Qz/2)$、$z,v\in\mathbb Z$、$Cx=z$ とする。核の基底は $b=(0,1,Q)$、$d=\|b\|$、$S_0=W$ で、(R2) は成立しない。$z=1,v=0$ の射影を $\gamma_1$ とすると $q_0=\|\gamma_1\|=\sqrt{1+Q^2/(4d^2)}$、$\chi(\gamma_1)=Q^2 b/(2d^2)\bmod L$ である。この位数は $d^2$ である。一方、$F\gamma_1=-b/(2d^2)$ とすると $I_F=2$、$q_0J_F=\sqrt{1+Q^2/(4d^2)+1/(4d^2)}=\sqrt5/2$ なので (R4) が成立する。実際 $z=2,v=-1$ で $(2,-1,0)$ を得る。これは格子の違いを見る例であり、混合三次項の漸近評価には使わない。

## 4　この系の核を張る整数ベクトルの明示的な高さ

$W$ の実基底を $\Lambda_0$ の元で構成し、その全てのベクトルに対し

$$
 \boxed{\log\|b\|_2\le \kappa_p n^2+O_p(n+\log(2n)),\qquad
 \kappa_p=9p/2+66}                                                  \tag{R5}
$$

を満たすように取れる。整数基底であることは要求しない。以下 $n\ge4$ とする。

**二成分を分ける。** $[X]_\phi$ を $X\in\mathbb Q(\sqrt5)$ の基底 $1,\phi$ に関する第二成分とする。$h_{ba}=-h_{ab}$ と定めて

$$
 \mathcal H=\sum_{\substack{1\le a,b\le p\\a\equiv2\ (4),\ b\equiv0\ (4)}} h_{ab}
$$

とすると、これは周期 4 の $h_{2,4}$ そのものであり、

$$
 [\mathcal H]_\phi=-\frac{z^4}{1-z^8}.
$$

実際、$z^{2k}$ 係数は $k\equiv2\bmod4$ で $\phi^{-4k}/F_{4k}$、$k\equiv0\bmod4$ で $-1/F_{4k}$、他は零である。$\phi^{-4k}=F_{4k+1}-F_{4k}\phi$ が使える。従って、$z^4$ から始まる第二成分の補間は $-(1-z^8)z^{-4}$ 倍だけで通常の有理係数の補間に移る。この変換は新たな分母を導入しない。各入力の第二成分は $z^4$ で割れる。これは全ての $h_{ab}$ の位数が 4 以上であり、他の関数が有理係数であることによる。

**有理係数の補間。** $T=3n$ または $3n-4$ とする。任意の有理係数列 $b_0,\ldots,b_{T-1}$ に対して

$$
 D_0(z)+D_+(z)f(z)+D_-(z)f(-z)\equiv \sum_{k<T}b_kz^k\pmod {z^T},
 \qquad \deg D_0,\deg D_\pm\le n
$$

を解く。[第7稿 §6](../FibonacciSeven/residue_pairs.md) と同じく、$n<k<T$ を偶奇に分け、各組の行数を $s$ とする。$s\le n$ であり、$u=0,\ldots,s-1$ として $z^u(U\pm(-1)^uV)/2$ の一方ずつを用いる。対象となる正方行列は

$$
 M_{ku}=\frac1{F_{k-u}}
       =\frac{\sqrt5\,\phi^{-k+u}}{1-x_k y_u},\qquad x_k=(-\phi^{-2})^k,\quad y_u=(-\phi^{-2})^{-u}.
$$

$L_n=\prod_{j=1}^{3n}F_j$ と置く。逆行列の成分の分母は $L_n^4$ で払え、絶対値は $\phi^{6n^2+O(n)}$ 以下である。実際、$1/(1-x_k y_u)$ の行列の逆の $(u,k)$ 成分は

$$
 \frac{\prod_v(1-x_k y_v)\prod_{l\ne k}(1-x_l y_u)}
      {\prod_{l\ne k}(x_k-x_l)\prod_{v\ne u}(y_u-y_v)} .
$$

これは $\prod_v(1-X y_v)$ を掛けて $X=x_l$ で補間し、$X=1/y_u$ で評価すると分かる。分子の各因子は絶対値が 2 以下であり、分母の各差の絶対値は、$x$ 側では $(1-\phi^{-2})\phi^{-6n}$ 以上、$y$ 側では $1-\phi^{-2}$ 以上である。$M$ に戻す行列の対角因子の費用は対数で $O(n)$。

分母については、各差は単数と $\sqrt5\,F_{|k-l|}$ または $\sqrt5\,F_{|u-v|}$ の積であり、分子の各因子も単数と対応する $\sqrt5\,F_{k-v}$ または $\sqrt5\,F_{l-u}$ の積である。$\sqrt5$ は $M$ に戻す $1/\sqrt5$ と合わせて相殺する。各差の正の添字は $3n$ 以下で、同じ添字は $x,y$ の両側を合わせて高々四回出る。従って $L_n^4$ 倍した逆行列の成分は代数的整数かつ有理数であり整数である。最後に $D_0$ で低次を消す。偶奇分離の 2 とこの低次の $L_n$ を加え、入力の共通分母が $D$ なら出力の分母は $2L_n^5D$ で払える。入力から出力への最大絶対値の倍率は $\phi^{6n^2+O(n+\log(2n))}$ 以下である。

**二回の補間と分母。** $C_j(n)=\prod_{k=1}^{3n}F_{jk}$ と書く。入力の各列は最初の $3n$ 係数について $C_p(n)$ で分母を払える。[第7稿 §2 の整除](../FibonacciSeven/residue_pairs.md) により、各 $z^k$ 係数を分母が $F_{pd}$ を割る項 $(1\le d\le k)$ の和に分ければ、積でも同じ共通分母を使える。$M_i$ の $z^{4i}$ 倍の部分では、移動前の添字を使う。定数項には分母はない。両成分の絶対値は $O_p(n^{O(1)})$ 以下である。

任意の一列の第二成分を $-(1-z^8)z^{-4}$ 倍して $T=3n-4$ の補間を使い、得た式に $\mathcal H$ を掛ける。使用する $\mathcal H,\mathcal H U,\mathcal H V$ の各項はいずれも許されている。差し引くと第二成分が消える。この補正の入力座標の分母は $2L_n^5 C_p(n)$ で払える。$\mathcal H,\mathcal H U,\mathcal H V$ の級数側の分母は $C_2(n)$ で払える。実際、$\mathcal H$ の $z^{2k}$ 係数の分母は $F_{4k}$ を割る。

残った第一成分には $T=3n$ の補間を使う。これで補正座標の共通分母は全体で

$$
 4L_n^{10} C_p(n) C_2(n)
$$

となり、その対数は $(45+9p/2+9)n^2+O_p(n)$ 以下である。補間二回による絶対値の倍率は対数で $12n^2+O_p(n+\log(2n))$ 以下である。この二つを加えると (R5) の定数が出る。

**線形包の確認。** 第一成分の $3n$ 個と、$z^4$ 以降の第二成分の $3n-4$ 個をデータに取る。上の補間はデータから $C=0$ の入力への有理線形な右逆写像 $T_0$ を与える。ここでは分母を払う前の係数行列を $\widetilde A$ とする。従って任意の目標列も有理数上で補正でき、$C\Lambda$ は全階数である。また $C=0$ の各単位座標 $e_i$ に対し $e_i-T_0\widetilde A e_i$ を取ると、これらは $W$ を張る。実際、この写像は $W$ 上で恒等写像である。上の共通分母を掛け、独立なものだけを残せば (R5) になる。

## 5　全ての短い方向を数えた場合の限界

[混合三次項の構成](cubic_mixed.md) に合わせ、代数的次数の上限 $D$ に対し

$$
 H=\frac1{8\cdot256^2\cdot81 D^4p^3},\quad
 H_0=\frac{32p}{R}\le H/2,\quad
 \delta^2<H,\quad B=\phi^{Hn^2}/8
$$

とする。ここでは同構成の実数上の上界 $\log J\le a(w^2/3+O_p(n))$ を用いる。次は、ある固定した $\eta_0>0$ について十分大きい $n$ で所要の解を与える十分条件である。

$$
 \boxed{\displaystyle
 \frac{\log I}{a n^2}+\frac{t_0}{a}(\kappa_p-H)
      \le H-\delta^2/3-\eta_0 .}                                     \tag{R6}
$$

**証明。** (R5) のベクトルの長さの上界を $D_n$ とする。これらを $S_0$ に射影して独立な $t_0$ 本を取れば、$L$ の部分格子の基底となる。各 $\chi(\gamma)$ の代表元はこの基底で係数が $[0,1)$ の平行多面体に取れる。各区間を $\lceil t_0D_n/\epsilon\rceil$ 分割すれば、同じ小箱に入る二点の距離は $\epsilon$ 以下である。$t_0=0$ なら一箱でよい。$r_0,t_0=O_p(n)$、$\epsilon=B/(16r_0^2)$ だから、必要な小箱の数の対数は

$$
 \le t_0(\kappa_p-H)n^2+O_p(n^2+n\log(2n)).
$$

一方、§2 の立方体の体積を $q_0$ で割ったものの対数は

$$
 \ge a(H-\delta^2/3)n^2-\log I-O_p(n^2+n\log(2n)).
$$

(R6) ならこの差は $\eta_0 a n^2-O_p(n^2+n\log(2n))>0$ である。小箱が一致する二点の差に (R3) を使えば、$\|x\|_2\le B,\ Cx\ne0$ の整数解が得られる。$\square$

(R6) は全ての短い双対ベクトルを一括して数える。[混合三次項の章 §6](cubic_mixed.md) の極から得る $t_0\ge\lfloor n/(100p)\rfloor$ により、(R6) の左辺の下極限は少なくとも $(\kappa_p-H)/(100p\delta)>H$ である。次はそれぞれが全格子にどう延長されるかを使う。

## 6　全格子に小さく延長できる方向を除く

$\Lambda^*$ は $\operatorname{span}_{\mathbb R}\Lambda$ 内の双対格子とする。$u\in\Lambda_0^*$ の延長とは

$$
 u+\omega\in\Lambda^*,\qquad\omega\in\mathcal V
$$

を満たす元である。$\Lambda_0$ は飽和しているため延長は存在し、$\omega$ の取り方の差は $\Gamma^*$ に属する。§3 の $x=(v,z),\ \gamma=(-Dz,z),\ u=\operatorname{pr}_W(m,0)$ を使えば、延長の条件は

$$
 m^{\mathsf T}Dz+\langle\omega,(-Dz,z)\rangle\in\mathbb Z
 \quad\text{for all }z\in C\Lambda
$$

である。特に全格子で既に小さい双対ベクトルを見つけたときは、その $W$ 成分と $\mathcal V$ 成分を比較すればよい。

**命題。** $L_*\ge1$ は $n$ とともに動いてよく、$\log L_*=o(n^2)$ とする。ある有理部分空間 $T\subseteq W$ と $b=\dim T$ について、次を仮定する。

$$
 \begin{gathered}
 \forall u\in\mathcal K,\quad
 \exists\,v\in\Lambda_0^*\cap T,\quad\exists\,\omega\in\mathcal V,\qquad
 u-v+\omega\in\Lambda^*,\\
 \|v\|_2\le L_* H_*,\qquad \|\omega\|_2\le L_* H_* .
 \end{gathered}                                                    \tag{E}
$$

$H_*=2r_0^2/B$ は §3 の双対側の上限である。例えば小さな延長のある $u$ には $v=0$、そうでないものには $v=u,\ \omega=0$ とすれば、後者だけを張る空間 $T$ が使える。小さい延長を持つベクトルに $T$ の元を足したものも (E) で扱えるので、該当する $u$ 全てを個別に $T$ に入れる必要はない。

このとき固定した $\eta_0>0$ に対し

$$
 \boxed{\displaystyle
 \frac{\log I}{a n^2}+\frac{b}{a}(\kappa_p-H)
 \le H-\delta^2/3-\eta_0}                                            \tag{R7}
$$

であれば、十分大きい $n$ で目標係数の非零な解がある。特に[整数の指数の評価 (I1)](cubic_index.md) により $a^{-1}\log I=O(n^{3/2})$、従って第一項は $O(n^{-1/2})$ となる。$b=o(n)$ なら十分であり、$b/n$ が $\delta(H-\delta^2/3)/(\kappa_p-H)$ より一定の正の幅だけ小さい場合も使える。$T=\{0\}$ なら全ての短い $u$ に小さい延長があるという条件だけになる。

**証明。** §5 の立方体の直径を
$\rho=1/(16 L_* H_*)=B/(32r_0^2L_*)$ に変更する。各 $\gamma$ に対し、持ち上げ $x$ の $T$ 成分を $\operatorname{pr}_T\Lambda_0$ を法として測る。§5 で $S_0,t_0,\epsilon$ を $T,b,\rho$ に替えると、小箱の数の対数は

$$
 \le b(\kappa_p-H)n^2+o(n^3)
$$

となる。$b=0$ なら一箱とする。一方、立方体の体積を $q_0$ で割ったものの対数は $a(H-\delta^2/3)n^2-\log I-o(n^3)$ 以上である。(R7) により同じ小箱に入る二点を取れる。

その差を改めて $\gamma,x$ とし、$y=\operatorname{pr}_W x$ と書く。$\gamma\ne0,\ \|\gamma\|_2\le\rho$ であり、ある $\lambda\in\Lambda_0$ で $\|\operatorname{pr}_T(y-\lambda)\|_2\le\rho$ となる。任意の $u\in\mathcal K$ について (E) の $v,\omega$ を取ると

$$
 \langle u,y\rangle\equiv
 \langle v,\operatorname{pr}_T(y-\lambda)\rangle
 -\langle\omega,\gamma\rangle\pmod{\mathbb Z}.
$$

右辺の絶対値は $2L_*H_*\rho=1/8$ 以下である。従って (R3) で $W$ 成分を $B/2$ 以下にでき、$\rho\le B/2$ から結論を得る。$\square$

この証明で必要なのは各 $u$ の分解の存在だけである。全ての $u$ に対し、分解を同じ線形写像で選ぶ必要も、$\|u\|_2$ に対する延長の相対的な大きさを抑える必要もない。

**許容する延長をさらに大きくする。** $\delta^2/3<H'<H$ を固定し、この段落では $L_*=\phi^{(H-H')n^2}$ とする。(E) の二つの長さの上限は $16 r_0^2\phi^{-H'n^2}$ に緩む。一方、調べる集合 $\mathcal K$ は元の $H_*$ のままである。上の証明では $\rho=\phi^{H'n^2}/(256 r_0^2)$ となるから、(R7) の $H$ を二箇所とも $H'$ に置き換えればよい。特に (I1) の下で $b=o(n)$ ならこの形でも十分である。

## 7　双対基底だけを調べる別の十分条件

$\Lambda_0^*$ の整数基底 $b_1,\ldots,b_{r_0}$ に [Alpöge 氏らの IsRed](../alpoge/rh-grh/lean/src/ReciprocityTheory/ReducedBases/LatticeReduction.lean#L13-L18) の条件を課す。すなわち直交化後の長さ $d_i$ と係数 $\mu_{ji}$ が $d_i^2\le2d_{i+1}^2,\ |\mu_{ji}|\le1/2$ $(j>i)$ を満たすものを取る。以下 $r=r_0$ と略記する。$\mathcal K$ の全ての元について

$$
 u=\sum_i m_i b_i
 \quad\Longrightarrow\quad
 |m_i|\le E_i=\left\lfloor\frac{8^r H_*}{\|b_i\|_2}\right\rfloor .
$$

実際、直交座標から $|m_i|\le H_*/d_i+\frac12\sum_{j>i}|m_j|$。固定した $i$ に対し全 $j\ge i$ で $H_*/d_j\le2^{r/2}H_*/d_i$ であるから、後ろから代入すると $|m_i|\le(3/2)^r2^{r/2}H_*/d_i$ となる。$\|b_i\|_2\le2^{r/2}d_i$ を合わせれば十分である。

$F:\mathcal V\to S_0$ は §3 と同様に取り、$F=0$ も許す。$L_*\ge1$ を定める。$E_i>0$ の添字のうち、次の不等式を満たす延長が**一つもない**添字だけを $\mathcal B$ に入れる。

$$
 \|\omega_i+F^* b_i\|_2\le L_*\|b_i\|_2,\qquad
 b_i+\omega_i\in\Lambda^*.                                       \tag{E′}
$$

ここでは $F$ を $W$ への写像とみなして随伴を取る。各添字を別々に調べればよい。次は十分条件である。

$$
 \boxed{\displaystyle
 q_0 J_F\prod_{i\in\mathcal B}16rE_i
  <\left(\frac{B}{64r^3\,8^r L_*\sqrt a}\right)^a .}                \tag{R8}
$$

**証明。** (R4) と同じグラフ格子で、右辺の括弧内を一辺とする立方体を平行移動する。各点の持ち上げ $x$ に対し、$\mathcal B$ の各 $i$ について

$$
 \langle b_i,\operatorname{pr}_W x-F\gamma\rangle\bmod\mathbb Z
$$

を $[0,1)$ に取り、$16rE_i$ 等分した区間を記録する。持ち上げは任意でよい。(R8) より、全ての記録が一致する相異なる二点が存在する。差を取り直して $y=\operatorname{pr}_W x-F\gamma$ とすると $\gamma\ne0$ かつ

$$
 \|\gamma+F\gamma\|_2\le B/(64r^3\,8^r L_*).
$$

任意の $u=\sum_i m_i b_i\in\mathcal K$ について、$\mathcal B$ の項が $\langle u,y\rangle$ の整数からの距離に寄与する量は合計で高々 $\sum_{i\in\mathcal B} E_i/(16rE_i)\le1/16$。残りの $E_i>0$ の項は (E′) を使えば

$$
 \langle b_i,y\rangle\equiv
  -\langle\omega_i+F^*b_i,\gamma\rangle\pmod{\mathbb Z}.
$$

従ってこれらの寄与の合計は、$H_*=2r^2/B$ を使い

$$
 \le r\,8^r H_* L_*\|\gamma\|_2\le 1/32 .
$$

これで (R3) の仮定が成立し、(R4) と同じく目的の解を得る。$\square$

**漸近形。** $\log L_*=o(n^2),\ \log J_F=o(n^3)$ とする。$r=O_p(n)$ だから、$8^r$ による右辺の対数の損失は $O_p(n^2)$ に収まる。(R5) のベクトルは $W$ を張るので、そのうち一つと $b_i$ との内積が非零整数である。従って $\|b_i\|_2\ge1/D_n$ であり、$\log E_i\le(\kappa_p-H)n^2+O_p(n+\log(2n))$ が $E_i>0$ で成り立つ。よって (R6) の $t_0$ を $|\mathcal B|$ に替えた

$$
 \frac{\log I}{a n^2}+\frac{|\mathcal B|}{a}(\kappa_p-H)
 \le H-\delta^2/3-\eta_0                                             \tag{R9}
$$

で十分である。例えば (I1) の下で $|\mathcal B|=o(n)$ なら、全体の $t_0$ が $n$ に比例していても (R9) が使える。実際には (R8) で $E_i$ を個別に使える。

**未解決の点。** 一つの小さな延長を見つければ、その方向について (E′) を確認できる。多数の小さな延長が一次独立でも、簡約基底の各元への変換で係数が大きくなる可能性がある。従って (E′) の成立する本数を、単なる線形包の次元から結論することはできない。[混合三次項の章](cubic_mixed.md) の区間条件に合う頻度で (R4), (R7), (R8) のいずれかの費用を抑える問題が残る。ここでの補間と丸めは紙上の議論であり、リンクした Lean ファイルが (R1)–(R9) 全体を検証するものではない。

[検算用スクリプト](check_cubic_rounding.py) は §3 のグラフの 3 例、§4 の周期 4 への合成、逆行列、分母、二成分の単位出力の補間を有理数で検算する。リポジトリのルートで `python3 FibonacciEight/check_cubic_rounding.py` を実行する。$p=112,\ n=4,8,12$ は補間だけの有限例である。

## 8　補正列と目標列の合同だけを調べる

(R7) では短い双対ベクトルの延長を使った。別の方法として、**原点でのテイラー係数の行列から、丸めの成否をほぼ同じ精度の二つの合同条件で挟む**ことができる。[整数指数の章](cubic_index.md) の共通倍率 $N_n$ と[混合三次項の章](cubic_mixed.md) の実数上の補間を両方使う。ここでは $N_n\mathbb Z^a$ に射影を制限する。

分母を払う前の行列を $\widetilde A=(A_{\rm c},A_{\rm t})$ と書く。添字は補正列と目標列を表し、$A_{\rm t}$ の第 $j$ 列は $z^jg(z)V_1V_2V_4$ の係数である。第二成分が恒等的に零の行は落としてよい。行数を $m_0$ とし、$\lambda\in\mathbb R^{m_0}$ に対し

$$
 \Delta(\lambda)=\operatorname{dist}_2
    (A_{\rm c}^{\mathsf T}\lambda,\mathbb Z^{N-a}),\qquad
 \theta(\lambda)=N_n A_{\rm t}^{\mathsf T}\lambda\bmod\mathbb Z^a,\qquad
 \mathcal P(h)=\{\theta(\lambda):\Delta(\lambda)\le h\}
$$

と置く。$\theta$ の各成分は $\mathbb R/\mathbb Z$ の元である。以下 $\|t\|_{\mathbb R/\mathbb Z}$ は最も近い整数までの距離を表す。

$0<\sigma<H-\delta^2$ を固定し、$Q=\lfloor\phi^{\sigma n^2}\rfloor$ とする。整数ベクトル $z\ne0,\ \|z\|_\infty\le Q$ を一つ取る。ここでの $z$ は係数ベクトルである。十分大きい $n$ で、次の含意が成り立つ。

$$
\begin{aligned}
 &\forall\theta\in\mathcal P(2r_0^2/B),\quad
   \|\langle z,\theta\rangle\|_{\mathbb R/\mathbb Z}\le1/8\\
 &\qquad\Longrightarrow\quad
 \exists x\in\Lambda,\quad Cx=N_n z,\quad\|x\|_2\le B\\
 &\qquad\Longrightarrow\quad
 \forall\theta\in\mathcal P(1/(8B)),\quad
   \|\langle z,\theta\rangle\|_{\mathbb R/\mathbb Z}\le1/8 .
\end{aligned}                                                        \tag{R10}
$$

二つの検査の精度の比は $16r_0^2=O_p(n^2)$ である。特に $z=(1,0,\ldots,0)$ を試す場合、目標側で検査するのは **$gV_1V_2V_4$ 一列だけ** でよい。この場合は (M7) で $u=0$ なので、第一座標を $1$ から $\lfloor\phi^{\sigma n^2}\rfloor$ まで動かしても任意の $\sigma<H$ が使える。

**証明。** (I1) により $x_0=(v,N_nz)\in\Lambda$ が存在する。$x_0$ の $\mathcal V$ 成分は、同じ射影を持つ実数解のうち最短のものである。(M7) の単位座標の解の線形結合を取り、(I1) を使うと

$$
 \|\operatorname{pr}_{\mathcal V}x_0\|_2
 \le a Q N_n\phi^{w^2+O_p(n)}
 \le \phi^{(\sigma+\delta^2)n^2+O_p(n^{3/2})}=o(B).
$$

$u\in\mathcal K$ を任意に取る。§3 の飽和性から、整数ベクトル $m$ で $u=\operatorname{pr}_W(m,0)$ と書ける。$W=\ker A_{\rm c}\times\{0\}$ なので、ある $\lambda$ により $u=(m-A_{\rm c}^{\mathsf T}\lambda,0)$ である。従って $\Delta(\lambda)\le H_*$ であり、

$$
 \langle u,\operatorname{pr}_W x_0\rangle
  =m^{\mathsf T}v-\lambda^{\mathsf T} A_{\rm c}v
  \equiv \langle z,\theta(\lambda)\rangle\pmod{\mathbb Z}.
$$

第一の仮定から (R3) によって $\Lambda_0$ の元を引き、$W$ 成分を $B/2$ 以下にできる。これで最初の含意を得る。逆向きの検査には、長さ $B$ 以下の解 $x=(v',N_nz)$ と、$A_{\rm c}^{\mathsf T}\lambda$ に最も近い整数ベクトル $m$ を使う。剰余類の距離は $|(m-A_{\rm c}^{\mathsf T}\lambda)^{\mathsf T}v'|\le \Delta(\lambda)B$ 以下である。$\square$

**二種類の分母による制約。** [整数指数の章 §2](cubic_index.md) の二つの積を各目標列に使い、出力行列を

$$
 D_{\rm e}=N_n(A_{\rm t}+A_{\rm c}B_{\rm e}),\qquad
 D_{\rm o}=N_n(A_{\rm t}+A_{\rm c}B_{\rm o})
$$

とする。$B_{\rm e},B_{\rm o}$ は補正係数の整数行列であり、列ごとの長さは定数以下である。$D_{\rm e}$ の分母に残るのは $d_\ell$ が奇数の素数だけ、$D_{\rm o}$ では偶数の素数だけである。実際、$d_\ell\le4\sqrt n$ では各積の各係数の分母の付値は高々 $3B_\ell$ で、(I7) の倍率で消える。残りは (I2) を用いた偶奇別の整性による。特に二つの行列それぞれの最小共通分母は互いに素である。一方、$\Delta(\lambda)\le H_*$ なら、$i={\rm e},{\rm o}$ の双方で

$$
 \max_j\| (D_i^{\mathsf T}\lambda)_j-\theta_j(\lambda)\|_{\mathbb R/\mathbb Z}
 \ll N_n H_*=\phi^{-Hn^2+O_p(n^{3/2})}.
$$

右辺は $1/(aQ)$ よりも小さい。両方の行列で同じ剰余類をこの精度で近似することが、(R10) の集合への追加の制約である。$\lambda$ は実数ベクトルなので、分母の互いに素性だけから剰余類が零に近いとはいえない。

## 9　代数性が強制する多数の独立な合同条件

(R10) から、例外部分空間の次元を測らずに済む判定も得られる。$\mathcal P=\mathcal P(2r_0^2/B)$、$\tau=1/(16aQ)$ とする。$\theta_1,\ldots,\theta_k\in\mathcal P$ に対し、条件

$$
 \max_{1\le j\le a}
 \left\|\sum_{i=1}^k c_i(\theta_i)_j\right\|_{\mathbb R/\mathbb Z}>\tau
 \quad\text{for all }0\ne c\in\{-1,0,1\}^k                         \tag{R11}
$$

を課す。これは整数を法とする部分和の分離条件であり、$k$ が $a$ を超えることもある。包含に関して極大な族を一つ取る。存在するのは、全ての部分和 $2^k$ 個が互いに距離 $\tau$ より離れ、有限個の小箱に一つずつしか入らないからである。

**十分条件。** この族に対し

$$
 (16\max(1,k))^k<(Q+1)^a                                             \tag{R12}
$$

なら、$Cx\ne0,\ \|x\|_2\le B$ となる整数解がある。実際、極大性から全ての $\theta\in\mathcal P$ は、$\sum_i c_i\theta_i,\ c_i\in\{-1,0,1\}$ のどれかと各座標で距離 $\tau$ 以内にある。$z\in\{0,\ldots,Q\}^a$ ごとに $k$ 個の $\langle z,\theta_i\rangle\bmod1$ を各々 $16\max(1,k)$ 等分した区間に記録する。(R12) から記録が同じ相異なる二点がある。差を改めて $z$ と書けば、任意の $\theta\in\mathcal P$ で

$$
 \|\langle z,\theta\rangle\|_{\mathbb R/\mathbb Z}
 \le \frac{k}{16\max(1,k)}+aQ\tau\le 1/8 .
$$

従って (R10) が使える。$\square$

特に $S$ が次数 $D$ 以下の代数的数なら、(M2) の無限に多くの区間で全ての対象 $n$ に対し、(R11) の極大な族は必ず

$$
 k\log_\phi(16\max(1,k))\ge a\log_\phi(Q+1),
 \qquad k\gg_{\delta,\sigma} n^3/\log(2n)
$$

を満たす。最後の不等式は、部分和の箱の数から $2^k\le\lceil1/\tau\rceil^a$、従って $k=O(n^3)$ であることも使った。これが丸めの障害から引き出せる、$S$ を含まない必要条件である。次に調べるべき点は、§8 の二通りの近似を同時に持つ剰余類が、これほど多数の符号付き和を分離できるかである。この個数の上界を改善して (R12) を実現する段階は未解決である。

**検算範囲。** [check_cubic_rounding.py](check_cubic_rounding.py) で §3 の例を (R10) からも確認し、二座標の有限集合で (R11)–(R12) の小箱の比較を検算した。[check_cubic_index.py](check_cubic_index.py) の $n=32,80$ では、二つの積の最小共通分母が倍率を掛ける前から互いに素であることを確認した。
