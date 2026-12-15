# 第14稿　双対距離の上下界と法5での非消滅

> [第11稿の別稿](../FibonacciEleven/dual.md) → [第12稿](../FibonacciTwelve/README.md) → [第13稿の別稿](../FibonacciThirteen/position.md) の式番号を引き継ぐ。続きは [第15稿](../FibonacciFifteen/README.md)。

2026年12月16日　研究ノート・未査読

対象は [tsukasachandesu/math の 61a6b82](https://github.com/tsukasachandesu/math/tree/61a6b826aa94bc9518218c30bc9f47d88e90db4b)。式 (19) は第11稿、(25), (29), (38) は第12稿、(55), (56) は第13稿を指す。以下の評価は紙上の証明である。

**結果の範囲。** 式 (19) の双対距離は、一度の格子簡約で対数の主要項まで決まる。式 (56) を全ての $D$ で示す問題からは、補助変数 $b,T$ と高階微分の条件を除去できる。さらに原点での消滅条件を課した整数核の共体積を評価し、任意の固定した $e\ge256$、十分大きい全ての $n$ で、固定した評価点と法5に対して
$$
 \Delta_5(c_{0,0,0})\ \ge\ 2^{-100000\,n^2/e}
$$
を示す。指数の定数を任意に小さくできることが未証明である。従って全ての $D$ に対する (19) と全項逆数和の超越性も未証明である。

## 1　元の双対距離を一度の格子簡約で測る

$F_1=F_2=1$, $F_{i+2}=F_{i+1}+F_i$, $f(z)=\sum_{i\ge1}z^i/F_i$, $\phi=(1+\sqrt5)/2$, $t=\phi^{-1}$, $q=-t^2$ とする。正整数 $n,e$ に対し $N=(n+1)(e+1)$ とし、二次数が $(n,e)$ 以下の多項式 $P$ を係数列 $x$ と同一視して $H(P)=\|x\|_\infty$ と置く。整数 $\sigma=2,4$ について
$$
 A^{(\sigma)}_{a,(i,j)}=[z^a]z^if(z)^j\quad(0\le a\le\sigma n),
 \qquad \Lambda^{(\sigma)}=\ker A^{(\sigma)}\cap\mathbb Z^N.
$$
第11稿 (19) の行列は $A^{(2)}$。素数 $p$ に対し $u$ を $q$ の還元の乗法位数とする。$p=5$ で $u=1$、$p=2$ で $u=3$。$M\ge1$ に対し目標行と法は
$$
 c_{a,j,s}x=\sum_{i\equiv a\bmod u}\binom{\lfloor i/u\rfloor}{s}x_{ij},
 \qquad m=p^{M-s},\quad 0\le a<u,\quad 0\le j\le e,\quad 0\le s<M.
$$
特に $p=5$, $M=1$ では $c_{0,0,0}x=P(1,0)$ である。

**定理1。** 一般の有理行列 $A$、整数行 $c$、整数 $m\ge2$ に対して
$$
 \Delta_m(c)=\operatorname{dist}_\infty(c,\operatorname{row}_{\mathbb R} A+m\mathbb Z^N)
$$
とする。$\Lambda=\ker A\cap\mathbb Z^N$ の **整数基底** $P_1,\ldots,P_l$ をとる。グラム・シュミット直交化を $P_i^*$、その長さを $\rho_i$ とし、
$$
 P_i=P_i^*+\sum_{j<i}\mu_{ij}P_j^*,\qquad
 |\mu_{ij}|\le\tfrac12,\qquad \rho_i^2\le2\rho_{i+1}^2
$$
を仮定する。これは LLL 簡約で実現できる。$m\nmid cP_i$ となる最初の添字を $k$ とする。そのような添字がなければ $\Delta_m(c)=0$。あれば
$$
 \boxed{
 \frac{\operatorname{dist}(cP_k,m\mathbb Z)}{\|P_k\|_1}
 \le\Delta_m(c)\le
 \frac m2\left(\sum_{i=k}^l\rho_i^{-2}\right)^{1/2}
 \le \frac{m\sqrt{2^{l-k+1}-1}}{2\rho_k}.} \tag{58}
$$
左端は $1/(\sqrt{N(2^k-1)}\,\rho_k)$ 以上である。

**証明。** 下界は $P_k$ との内積を取ればよい。$\|P_k\|_2^2\le\sum_{j\le k}\rho_j^2\le(2^k-1)\rho_k^2$ を使った。上界では $w_0=0$ から順に
$$
 t_i=cP_i-\langle w_{i-1},P_i\rangle,\quad
 d_i=t_i-m\operatorname{round}(t_i/m),\quad
 w_i=w_{i-1}+d_i P_i^*/\rho_i^2
$$
と置く。各段階で $\langle w_i,P_j\rangle\equiv cP_j\bmod m\mathbb Z$ が $j\le i$ で成立する。$i<k$ では $w_i=0$、以後 $|d_i|\le m/2$ である。

整数核は飽和しているため、その整数基底を $\mathbb Z^N$ の基底に延ばせる。従って $(cP_i-\langle w_l,P_i\rangle)/m$ を全ての $P_i$ 上で値に持つ整数行 $y$ がある。すると $c-my-w_l$ は核全体に直交し、行空間に属する。よって $\Delta_m(c)\le\|w_l\|_\infty\le\|w_l\|_2$。直交性と $\rho_i^{-2}\le2^{i-k}\rho_k^{-2}$ で (58) を得る。該当する $k$ がない場合は $w_l=0$ となる。□

**同じ基底による最小の高さ。** $m\nmid cP$ となる格子点の最小の高さを $h_m(c)$ とすれば
$$
 \frac{2^{-(l-k)/2}}{\sqrt N}\rho_k\le h_m(c)
 \le H(P_k)\le\sqrt{2^k-1}\rho_k. \tag{59}
$$
実際、その点を整数基底で展開したとき最後に現れる添字 $j$ は $k$ 以上で、$P_j^*$ の方向への射影の長さは $\rho_j$ 以上である。該当する $k$ がなければ $h_m(c)=+\infty$ とする。$G_i$ を先頭 $i$ 本のグラム行列とすると $\rho_k^2=\det G_k/\det G_{k-1}$、$\det G_0=1$ である。

**式 (19) の量化。** $A=A^{(2)}$ で、どれか一つの目標行が対応する法で非零になる最初の $k$ を使う。存在しないとき $\rho_k=+\infty$ と約束する。これは $P_k\notin(p,z^u-1)^M$ となる最初の添字である。各行に (58) を適用し、後の添字 $j\ge k$ に対して $\rho_j\ge2^{-(j-k)/2}\rho_k$ を使うと、有限の場合
$$
 \log_2\max_{a,j,s}\frac{\Delta_{p^{M-s}}(c_{a,j,s})}{p^{M-s}}
 =-\log_2\rho_k+O(l+\log N+M\log p).
$$
従って、全ての正整数 $D$ に対して第11稿 (19) が成り立つための必要十分条件は
$$
 \boxed{\inf_{p,e,M}\liminf_{n\to\infty}\frac e{n^2}\log_2\rho_k=0.} \tag{60}
$$
必要性では $n\ge Der$, $1\le e\le E$ であり、無限部分列で $e$ を固定し $er^2\le n^2/(D^2e)$ を使う。左辺の各下極限は (59) と $h_m(c)\ge1$ から非負である。十分性では下極限が $1/D^2$ より真に小さい $p,e,M$ を固定し、余裕のある無限列で $r=\lfloor n/(De)\rfloor$ とする。対数誤差と $3\log_2N$ は $o(n^2)$ なので厳密不等式が従う。簡約基底の選び方には依存しない。

## 2　Alpöge 氏らと OpenAI の Lean で使える部分

[Alpöge 氏らの LatticeReduction.lean](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/alpoge/rh-grh/lean/src/ReciprocityTheory/ReducedBases/LatticeReduction.lean#L12-L159) の IsRed、nu_top、sum_gs_le は (59) の直交成分の評価に対応する。(58) の上界では双対側で内積を順に丸めた。飽和した整数核の基底を使うので、短い解の中から合同条件を満たすものを事前に選ぶ必要はない。

[OpenAI の LatticeCuts.lean](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Pair/LatticeCuts.lean#L119-L135) の Lin.dens_prime は、素数を法として非零の値が既にあるとき、合同条件による部分格子の密度を与える。同ファイルの [Regular.level](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Pair/LatticeCuts.lean#L281-L337) には原始性と [最後の逐次最小値](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Pair/LatticeCounts.lean#L169-L186) などの仮定がある。今回の格子に合わせ、次元が増える場合の数え上げを直接証明する。

**命題2。** $e$ を固定し、$\Lambda=\Lambda^{(\sigma)}$, $cP=P(1,0)$ とする。$H>0$ とし、$C(H)$ は高さ $H$ 以下の格子点の個数、$C_0(H)$ はそのうち $5\mid cP$ となる個数とする。原点も数える。$\log$ は自然対数とする。$\log H$ の全長が高々 $2l\sqrt n$ の例外集合を除き、十分大きい $n$ で次の二つのいずれかが成立する。
$$
 C_0(H)=C(H),\qquad
 \frac{C_0(H)}{C(H)}=\frac15\left(1+O_e(n^{5/2}\exp(-\sqrt n))\right). \tag{61}
$$

**証明。** $\|\cdot\|_\infty$ に関する各逐次最小値の対数の前後 $\sqrt n$ を除く。$K=\exp(\sqrt n)$ と置くと、高さ $H/K$ 以下の点が張る実空間 $U$ に高さ $H$ 以下の全点が入る。$d=\dim U$ とし、$\Gamma=\Lambda\cap U$, $\Gamma_0=\{P\in\Gamma:5\mid cP\}$ とする。指数は1または5。1なら第一の場合になる。

指数5なら、長さが最大ノルムで $H/K$ 以下の独立な $d$ 本の5倍を使って実係数を丸められるため、両格子のユークリッド被覆半径は $\eta H=5d\sqrt N H/(2K)$ 以下。ボロノイ領域を付けると、両方の格子点数は $U$ の単位立方体切断の $d$ 次元体積に $H^d$ を掛け、共体積で割ったものの $(1\pm\eta)^d$ 倍の間にある。$d\eta=O_e(n^{5/2}/K)$ であり、(61) を得る。□

この議論で残る問いは、$U$ 上の指数がどちらになるかである。例えば $A_0$ を大きい正整数とし、$\mathbb Z^3$ の二つの飽和格子
$$
 \langle e_1,e_2+A_0e_3\rangle,\qquad
 \langle e_2,e_1+A_0e_3\rangle
$$
を比較する。$e_i$ は標準基底である。両者は座標交換で移り合い、全空間での $c(x)=x_1$ の法5の像はいずれも全体である。一方、$1\le H<A_0$ での短い点の張る空間では指数が順に5と1になる。実際、対応する双対距離は順に $1$ と $1/(1+A_0)$ である。後者は $(1,0,A_0)$ と内積1を持つ $(1,0,1)/(1+A_0)$ で上界が達成される。従って一般格子の逐次最小値だけでは (60) を決められない。これはフィボナッチ核への反例ではない。

## 3　原点での消滅を課した核の共体積

$B_i(P)=[Y^i]P(z,f(z)+Y)$ とし、整数 $w_0\ge w_1\ge\cdots\ge w_e\ge0$, $w_0=O_e(n)$ に対し、$\operatorname{ord}_0B_i(P)\ge w_i$ を課す。$\operatorname{ord}_0(0)=+\infty$ とする。$b_0=\sum_i w_i$ とし、この $b_0$ 行の行列を $A$、$a=(w_0-n-1)_+$ と置く。$x_+=\max(x,0)$ とする。

**定理3。** $e$ を固定し、$A$ の各行は一次独立であるとする。$\Lambda=\ker A\cap\mathbb Z^N$、$d_X$ は高さ $X>1$ 以下の格子点の有理線形包の次元とする。このとき
$$
\begin{aligned}
 (N-b_0-d_X)\log_\phi X
 &\le\log_\phi\operatorname{covol}\Lambda+O_e(n\log(2n))\\
 &\le\frac1{\pi^2}\sum_{i<j}\frac{(w_i-w_j)^3}{(j-i)^2}
 -a^3\left(\frac1{3e}+\frac1{\pi^2e^2}\right)+o_e(n^3).
\end{aligned} \tag{62}
$$
特に $w_0=4n+1$ なら第12稿 (25) の右辺から $n^3(9/e+27/(\pi^2e^2))$ を引ける。

**証明。** $\Gamma'=A\mathbb Z^N$ とすると
$$
 \operatorname{covol}\Lambda
 =\frac{\sqrt{\det(AA^{\mathsf T})}}{\operatorname{covol}\Gamma'} .
$$
実際、整数核の基底を全整数格子の基底に延ばす。追加したベクトルを核の直交補空間へ射影した体積は $1/\operatorname{covol}\Lambda$、その部分での $A$ の体積倍率は分子である。最初の不等式はユークリッド単位球に対するミンコフスキーの第二定理から従う。全ての逐次最小値は1以上で、そのうち少なくとも $N-b_0-d_X$ 本は $X$ を超える。

**実素点。** まず $B_0$ に対応する行を $k=0,\ldots,w_0-1$ の順に直交化する。第 $k$ 行を先行行の直交補空間に射影した長さは、$H(P)\le1$ で $B_0(P)$ の先行係数が消える実係数多項式についての $|[z^k]B_0(P)|$ の上限以下である。[第7稿 lower.md §1](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciSeven/lower.md) の最大値原理は実係数にも使える。$v$ を $(k-n)_+/e$ の最近接非負整数、$D_v(z)=\prod_{\nu=0}^{v-1}(1-tq^\nu z)$ とする。
$$
 f(z)=\sqrt5\sum_{\nu\ge0}\frac{tq^\nu z}{1-tq^\nu z}
$$
より $D_v^eB_0(P)/z^k$ は $|z|\le\phi^{2v}$ で正則である。円周上で $|f|=O(v+1)$, $\log_\phi|D_v|\le v^2+O(1)$。従って
$$
 \log_\phi|[z^k]B_0(P)|
 \le ev^2-2v(k-n)+O_e(\log(2n))
 \le-\frac{(k-n)_+^2}{e}+O_e(\log(2n)).
$$
他の行は各成分が $O_e(1)$ である。これは $f$ の係数の絶対和が有限なためである。直交化後の長さの積を取ると
$$
 \log_\phi\sqrt{\det(AA^{\mathsf T})}
 \le-\frac{a^3}{3e}+O_e(n^2).
$$

**有限素点。** $z$ 次数を $V_0-1=\max(n,w_0-1)$ まで許した像を $\Gamma$ とする。第12稿 §3 の分母評価は
$$
 -\log_\phi\operatorname{covol}\Gamma\le
 \frac1{\pi^2}\sum_{i<j}\frac{(w_i-w_j)^3}{(j-i)^2}+o_e(n^3).
$$
ここに次数制限による指数 $[\Gamma:\Gamma']$ を入れる。$\ell\ne2,5$ を素数、$u$ を $\ell\mid F_u$ となる最小の正整数、$h=v_\ell(F_u)$ とする。$u>4(e+1)\sqrt{V_0}$ の場合、第12稿 §3 より切断内で
$$
 f=f_0+z^u U/F_u,\qquad f_0,U\in\mathbb Z_\ell[[z]],\quad U(0)=1 .
$$
$F_u^e B_0(P)$ を $\ell^h$ で還元すると $z^{eu}U^e P_e(z)$ だけが残る。ただし $P_e=[Y^e]P$。$R=(w_0-eu)_+$ とすると、$eu$ 次から $R$ 個の係数を取ることで、$\Gamma\otimes\mathbb Z_\ell$ は $(\mathbb Z/\ell^h)^R$ に全射する。$\Gamma'$ の像は $P_e$ の高々 $n+1$ 個の係数だけで決まる。ゆえに
$$
 v_\ell[\Gamma:\Gamma']\ge h(a-eu)_+ .
$$
第12稿 §3 と同じ初出添字の集計により、オイラー関数を $\varphi$ と書けば
$$
 \log_\phi[\Gamma:\Gamma']\ge
 \sum_{u\ge1}\varphi(u)(a-eu)_++o_e(n^3)
 =\frac{a^3}{\pi^2e^2}+o_e(n^3).
$$
小さい $u=O_e(\sqrt n)$ の省略は $O_e(n^2)$ である。$\operatorname{covol}\Gamma'=[\Gamma:\Gamma']\operatorname{covol}\Gamma$ なので両素点の寄与を合わせて (62) を得る。□

**行の一次独立性の確認。** 第13稿の重みでは $T\ge10$, $e\ge\lceil T^2\exp T\rceil$ で正の重みは高々 $\lceil\exp T\rceil$ 本、最大値は $4n+1$。従って $m_0=\lfloor b_0/(e+1)\rfloor$ は十分大きい $n$ で $m_0+e^2\le n$ を満たす。未知数の個数から二次数 $(m_0,e)$ 以下の非零の有理解 $P$ がある。実際の $Y$ 次数を $d$ とする。
$$
 D_d^d P(q^j z,Y-T_j(z))\quad(0\le j\le d),\qquad
 Y^iP\quad(1\le i\le e-d),\quad
 T_j(z)=f(z)-f(q^jz)
$$
は同じ条件を満たす。前半は代入で、後半は重みの単調性で分かる。前半は第7稿 lower.md §1 の極の議論で $\mathbb Q(\sqrt5)(z)$ 上独立、後半は $Y$ 次数が順に増えるため、合わせて $e+1$ 本が独立である。これらを $Q_i$ とする。任意の入力を $\sum r_i(z)Q_i$ と表示し、各 $r_i$ の無限遠での多項式部分を引く。残りは同じ出力を持つ多項式で、$z$ 次数は高々 $m_0+e^2-1$。次数制限を外せば $z^kY^i$ による単三角行列があるので全射であり、制限後も全射である。体の拡大は階数を変えない。

## 4　法5での条件を保ったまま消滅次数を補う

以下、$\|P\|_1$ は係数絶対値の総和とする。第12稿定理6の証明から、用いる箇所を明記する。

**補題4。** $J=\lfloor n/((e+1)D^2)\rfloor$, $K=J-\lceil\sqrt J\rceil$, $B=5^{b+1}$, $b\ge0$, $(e+2)B\le K$ とする。$T_bP=P(z,5^{-b}y)$ と置き、全係数の5進付値の最小値が0になるよう $T_bP$ に5の整数冪を掛けたものを $U$ とする。$P$ は非零整数係数で二次数は $(n,e)$ 以下、$\operatorname{ord}_{z=1}(\bar U)<B$ とする。$e,D$ 固定、$n$ が十分大きければ、次を満たす整数係数多項式 $R$ がある。
$$
\begin{gathered}
 5\nmid R(1,0),\quad \deg_z R\le n+\Delta,\quad
 \Delta=eJ+K\le n/D^2,\quad \deg_YR\le e,\\
 \operatorname{ord}_0 R(z,f(z))\ge\operatorname{ord}_0 P(z,f(z)),\\
 \log_2\|R\|_1\le\log_2 H(P)+(2Jn+eJ^2)\log_2\phi+O_e(J+\log n).
\end{gathered} \tag{63}
$$

**根拠。** 第12稿 §§6.1–6.5 では変数を拡大してから、対数級数への代入とラグランジュ補間で、局所体上の整係数多項式で $(1,0)$ で単元となるものを作る。§6.5 の二半径の計算に入力の実絶対値の制限はない。ここではその多項式が次の族の局所線形包に入ることを使う。
$$
 z^{K-a}(\phi-z)^a D_J(z)^e P(q^iz,Y-T_i(z)),
 \qquad 0\le a<K,\quad 0\le i<J .
$$
各項の $z$ 次数は $n+eJ+K$ 以下。$Y=f(z)$ とすると $P(q^iz,f(q^iz))$ が現れ、入力が持つ消滅次数を全て保存する。各項を $1,\phi$ で分けた整数成分にも同じことが言える。第12稿 §6.3 の飽和と丸めによって単元の条件を整数係数に降ろせる。(38) 第一行は $H(P)$ を残したまま成立し、これが (63) である。第12稿で入力の高さ制限を使うのは (38) 第二行である。□

**丸めについて。** 有理部分空間 $W$ に対し $r_b(W)$ を、$T_b W\cap\mathbb Z^N$ を法5で還元してさらに $(z-1)^B$ で割った像の次元とする。$V\subseteq W$ なら
$$
 0\le r_b(W)-r_b(V)\le\dim W-\dim V. \tag{64}
$$
両整数格子が飽和しているため還元時に次元は落ちず、その後の射影は次元差を増やさない。$V$ が高さ $X$ 以下の整数点で張られ $r_b(V)>0$ なら、(63) の入力条件を満たす $P\in V$ が $H(P)\le(5/2)N5^{be}X$ で取れる。実際、射影が非零な整数点を、高さ $X$ 以下の有理基底 $P_i$ による $5^{be}T_bP_i$ の線形結合で表す。倍率を5の整数倍だけ変えて絶対値 $5/2$ 以下にし、$T_b^{-1}$ で戻せばよい。

**補題5。** $L=5^s$ が十分大きければ、整数係数多項式 $Q_L$ で次を満たすものがある。
$$
 \boxed{\begin{gathered}
 \deg_z Q_L\le9L/8,\qquad \deg_Y Q_L\le4,\qquad
 \operatorname{ord}_0 Q_L(z,f(z))\ge5L,\\
 5\nmid Q_L(1,0),\qquad \log_2\|Q_L\|_1\le5401 L^2 .
 \end{gathered}} \tag{65}
$$

**証明。** $Z_L=5^sf(z)\bmod z^{5L}$ とする。$v_5(F_k)=v_5(k)$ なので $Z_L$ は $\mathbb Z_{(5)}$ 係数で、法5での先頭次数は $L$ である。この付値公式は第7稿 origin.md §2 のビネの公式の展開でも得られる。従って
$$
 z^i Z_L^j,\qquad 0\le i<L,\quad 0\le j<5
$$
は法5で先頭次数 $0,\ldots,5L-1$ をちょうど一度ずつ持つ。行列式が5進単元なので、これらは $\mathbb Z_{(5)}[z]/(z^{5L})$ の基底である。$z^L$ をこの基底で展開し、係数を $a_{ij}$ とすると
$$
 P_0=z^L-\sum_{i,j}a_{ij}z^i(5^sY)^j,\qquad
 \operatorname{ord}_0 P_0(z,f(z))\ge5L .
$$
法5で $j=0$ の係数 $a_{i0}$ は全て消える。5と素な分母を払えば、どの $0\le b<s$ でも $T_bP_0$ の還元は $z^L$ の非零定数倍になる。

$b=s-5$, $B=L/625$, $n_0=L+B-1$, $e=4$ と取り、$\deg_z\le n_0$ で $w_0=5L$, $w_i=0$ ($i>0$) を課した有理核を $W$ とする。先の基底により行数 $5L$ の行列の行は一次独立である。$\dim W=5B$ である。$z^iP_0$ ($0\le i<B$) の還元像は $z^L$ が $(z-1)^B$ を法として可逆なので独立であり、$r_b(W)\ge B$ である。

$X=2^{5400 L^2}$ として高さ $X$ 以下の整数解の有理線形包を $V$ とする。(62) に $a=4L-B$ を入れると
$$
 \limsup_{s\to\infty}\frac{\dim W-\dim V}{B}
 \le\frac{625\log_2\phi}{5400}
 \left\{\frac{125}{\pi^2}\sum_{j=1}^4\frac1{j^2}
 -\left(4-\frac1{625}\right)^3
 \left(\frac1{12}+\frac1{16\pi^2}\right)\right\}<1.
$$
右辺は約 $0.9882$。厳密不等式には $\sum j^{-2}=205/144$（和は1から4まで）、$\pi>3.14$、$\log_2\phi<0.695$ で足りる。従って (64) より $r_b(V)>0$。丸めにより $\log_2 H(P)\le5400 L^2+O(\log L)$ で (63) の入力が得られる。

(63) に $D=4$, $n=n_0$ を使う。$K/L\to(1+1/625)/80>6/625$ なので $6B\le K$。出力の $z$ 次数は高々 $17n_0/16<9L/8$ である。$2Jn_0+4J^2$ による対数高さの増加は $L^2$ より真に小さい割合であり、(65) を得る。□

定数に関心がなければ、(62) の改良項を捨てても第12稿 (25) だけから (65) の $5401$ を $8001$ に替えた主張が従う。したがって次節の同値性は (62) の改良項に依存しない。

**系6。** $e\ge256$ を固定すれば、全ての十分大きい $n$ で
$$
 \exists P\in\Lambda^{(4)},\quad 5\nmid P(1,0),\quad
 \log_2\|P\|_1\le100000\, n^2/e . \tag{66}
$$
実際、$L$ を $4n/e$ 以上の最小の5の冪、$k=\lceil(4n+1)/(5L)\rceil$ とし $P=Q_L^k$ とする。$4n/e\le L<20n/e$ なので $k\le e/5+1+1/(5L)\le e/4$。また
$$
 kL\le (4n+1)/5+L\le(4/5+20/e)n+1/5 <8n/9 .
$$
従って次数は収まる。$5401 kL^2<5401(8/9)20 n^2/e<100000 n^2/e$ である。(66) は $\Lambda^{(2)}$ でも有効で、(58) の下界と同じ内積の議論により冒頭の双対距離の下界が従う。

## 5　第13稿 (56) の補助条件を除去する

最小値は空集合で $+\infty$ とする。次の量には補助的な微分の条件は一つもない。
$$
 m_e(n)=\min_{\substack{P\in\Lambda^{(4)}\\5\nmid P(1,0)}} H(P),\qquad
 \gamma_{4,e}=\liminf_{n\to\infty}\frac e{n^2}\log_2 m_e(n),
 \qquad \gamma_4=\inf_{e\ge1}\gamma_{4,e}.
$$
$m^Y_e(n),\gamma^Y_{4,e},\gamma^Y_4$ は条件を $P(1,Y)\not\equiv0\bmod5$ に緩めたものとする。

**第13稿の条件の再掲。** 各正整数 $D$ に対して $T\ge10$, $e\ge\lceil T^2\exp T\rceil$ を固定し、
$$
 w_i=\left\lceil(4n+1)(1-\log(i+1)/T)_+\right\rceil
$$
と置く。$W$ をこれらの消滅条件の有理核、$V_x$ を高さ $x$ 以下の整数解の有理線形包とする。$J,K,b,B$ は補題4のとおりで、$b$ は $n$ に依存してよい。$X_*(n,b)=\min\{x:r_b(V_x)>0\}$ とする。第13稿 (55) から $X_*$ と同稿の $H_*$ は同時に有限または無限で、有限のとき
$$
 |\log_2 X_*-\log_2 H_*|=O_e(\log n).
$$
従って (56) は次と同じである。
$$
 \liminf_{n\to\infty}\frac e{n^2}\log_2\min_b X_*(n,b)
 <\frac1{10D^2}. \tag{67}
$$

**定理7。** 次の四条件は同値である。

1. 全ての正整数 $D$ に対して第13稿 (56) が成立する。
2. 全ての正整数 $D$ に対して $T=10$, $b=0$ と固定して (67) が成立する。$e\ge\lceil100\exp(10)\rceil$ は $D$ に応じて固定する。
3. $\gamma_4=0$。
4. $\gamma^Y_4=0$。

**証明。** 2から1、3から4は直ちに従う。

**4から2。** $\kappa=3/\pi^2$, $a=\lceil\exp(10)\rceil$ とする。$e$ を固定し、$\lambda=\gamma^Y_{4,e}$ が有限のとき、その下極限を実現する部分列を取る。さらに実際の $Y$ 次数 $d\le e$ を固定し、第12稿 (29) により
$$
 x_i=\lim \operatorname{ord}_0 B_i(P)/n,\qquad
 h=\lim\log_\phi H(P)/n^2=\lambda\log_\phi 2/e
$$
を取れる。$x_0\ge4$, $x_d\le1$ である。(29) の $i=d$ の行と、$1\le i\le d$ の和から
$$
 h\ge9\kappa/d^2,\qquad
 \kappa\sum_{i=1}^d\frac{(x_0-x_i)_+^2}{i^2}\le dh .
$$
和では添字がともに1以上の対は相殺し、非負の項を捨てた。特に
$$
 \lambda\ge9\kappa\log_2\phi/e,\qquad
 x_i\ge4-i\sqrt{\lambda\log_\phi 2/\kappa}.
$$
従って $\lambda$ を十分小さく取れば $e$ は指定の下限を超え、かつ
$$
 \lambda<\min\left\{\frac1{10D^2},
 \frac{\kappa}{\log_\phi2}\left(\frac{4\log 2}{10a}\right)^2\right\}
$$
となる。$1\le i\le\min(d,a)$ の全てで $x_i>4(1-\log(i+1)/10)_+$。厳密な余裕があるため天井関数も吸収できる。$i>d$ は $B_i=0$、$i>a$ は $w_i=0$、$i=0$ は定義から既に成立する。従って部分列上で十分先の $P$ は $W$ に属する。$b=0$ はやがて許容され、$P(1,Y)$ の条件から $r_0(V_{H(P)})>0$。これで2を得る。

**1から3。** $D$ ごとに $e,T$ を固定し、(67) の真の余裕が残る無限列を取る。§4 の丸めの対数損失は $O_e(\log n)$ なので、$\log_2 H(P)\le n^2/(10eD^2)$ で補題4を使える。出力 $R$ は $5\nmid R(1,0)$ を満たし、
$$
 \deg_zR\le n+\Delta,\quad \deg_YR\le e,\quad
 \operatorname{ord}_0R(z,f(z))\ge4n+1,\quad
 \log_2\|R\|_1\le(3.1+o(1))\frac{n^2}{eD^2}.
$$
ここで $4n+1$ は $4(n+\Delta)+1$ には足りない。この差を (65) で補う。$L$ を $8\Delta/e$ 以上の最小の5の冪とし
$$
 P'=R Q_L^e,\qquad n'=n+\Delta+e\lfloor9L/8\rfloor,\qquad e'=5e .
$$
固定した $D,e$ で $\Delta$ は $n$ に比例して増え、$L\to\infty$。$eL/2\ge4\Delta$ より
$$
 \operatorname{ord}_0 P'(z,f(z))\ge4n+1+5eL\ge4n'+1,\qquad
 5\nmid P'(1,0).
$$
$L<40\Delta/e$, $\Delta\le n/D^2$ かつ $n'\ge n$ より
$$
 \gamma_{4,5e}\le
 5\left(\frac{3.1}{D^2}+\frac{1600\cdot5401}{D^4}\right).
$$
この段階で初めて $D\to\infty$ とすれば3を得る。$n$ とともに $e$ を動かす操作はない。□

**下限と極限。** さらに $\lim_{E\to\infty}\gamma_{4,E}=\gamma_4$ である。実際、固定した $e$ に対し $E=ke+r$, $0\le r<e$, $k\ge1$ と書き、$P^k$ を次数上限 $(kn,E)$ で使えば
$$
 \gamma_{4,E}\le\frac E{ke}\gamma_{4,e}.
$$
ここで $\|P^k\|_\infty\le(NH(P))^k$ を使い、先に $n\to\infty$ とした。$E\to\infty$ の上極限を取り、その後 $e$ に関する下限を取ればよい。特に各固定 $e$ で正の下界があることと、$e$ に関する下限が0であることは矛盾しない。

## 6　何がまだ必要か

**必要な次数の大きさ。** (56) が $D\to\infty$ の列で成立すれば
$$
 \liminf_{D\to\infty}\frac{\log e(D)}D
 \ge3\sqrt{10}\sqrt{\frac{18\zeta(3)\log_2\phi}{\pi^2}}
 =11.70376\ldots . \tag{68}
$$
実際、(67) から消滅次数 $4n+1$ 以上、$h\le(\log_\phi2)/(10eD^2)$ の非零解列が取れる。第13稿 (50) の証明で $20$ を $10$ に変更すればよい。具体的には実次数 $d$ について $dh\to0$ なので、第12稿 (29) より各固定 $i$ で $x_i\ge4-o(1)$、全体で $\sum_i(x_i-1)_+=o(d)$。第12稿 §5 の対数に関する積分で両端の差が $3\log R-o(1)$ となり、$\liminf dh(\log d)^2\ge9\cdot6\kappa\zeta(3)$ を得る。これに $d\le e$ を使う。特定の小さい $D$ における数値下界と解釈することはできない。

**証明すべき上界。** 例えば、ある絶対定数 $C$ と $\alpha>0$ が存在し、任意に大きい固定した $e$ に対して無限に多くの $n$ で
$$
 \log_2 m_e(n)\le \frac{C n^2}{e(\log e)^\alpha} \tag{69}
$$
と示せば十分である。定理7により $\gamma_4=0$ となり、$\Lambda^{(4)}\subseteq\Lambda^{(2)}$ と (58) の内積の評価で $p=5,M=1$ の (19) が従う。実際、$e\log_2 H(P)/n^2$ が $1/D^2$ より固定した正の差だけ小さければ $r=\lfloor n/(De)\rfloor$ に対し $1/(NH(P))>5N^3 2^{-er^2}$ がやがて成り立つ。

(69) は一つの十分条件であり、特定の対数冪の速度が必要とは限らない。(66) の定数は $e$ を大きくしても減らない。定理7の同値性は第13稿 (56) 全体に対するものである。より一般の (19) から $\gamma_4=0$ への逆向きや、超越性から (19) への逆向きは示していない。

[OpenAI の polynomial_approximation](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L66-L87) は対象の超越性を仮定している。$f(1)$ の超越性を導くために、その仮定を $f(1)$ に対して無証明で置けば循環する。(58)–(68) ではこの仮定を使っていない。有限判定の同値変形には論理的循環はないが、(60) の下限を独立に評価する仕事が残る。

**ランベルト級数の照合。** [OpenAI の LambertData.lean](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/LambertData.lean#L6-L36) にはさらに近い関数が現れる。$A_q(u)=\sum_{\nu\ge0}u q^\nu/(1-uq^\nu)$ と置けば、$f(1)=\sqrt5 A_q(t)$ である。ファイルにある $R,S$ の漸化式と解析性から
$$
 R(q,u)=A_q'(u),\qquad S(q,u)=(uA_q'(u))'
$$
となる。実際、$A_q(u)=u/(1-u)+A_q(qu)$ を微分すれば各漸化式が得られ、差は反復により $q^j$ 倍の原点近傍で有界な関数になるので消える。従って $f(1)=\sqrt5\int_0^t R(q,u)\,du$。ここで必要なのは積分値についての算術的な評価である。微分した関数の漸化式から、この積分値の超越性や (69) はまだ導けない。

## 7　有限例と検算

付属の check_fibonacci_fourteen.py は Python 3.12、SymPy 1.14.0 で検査した。既定では $\sigma=4$, $1\le n\le6$, $e=3,4,5$ の18例について、消滅条件、自由変数の整数格子の指数、簡約条件、グラム行列式の比を検査する。整数核の計算では各従属座標が整数となる合同条件を順次課し、各段階の指数を掛ける。最後の基底の自由座標の行列式の絶対値がその積に等しいことを確かめる。表示用の対数以外は整数・有理数演算である。

| $n$ | $e$ | 核の階数 | 最初の $k$ | 得られた $H(P_k)$ |
|---:|---:|---:|---:|---:|
| 1 | 3 | 3 | 3 | 6 |
| 3 | 3 | 3 | 2 | 19504154700 |
| 4 | 3 | 3 | なし | 該当点なし |
| 4 | 4 | 8 | 2 | 5375263926 |
| 3 | 5 | 11 | 3 | 360 |

$H(P_k)$ は上界であり、最小値と主張していない。さらに $\sigma=2$, $1\le n,e\le3$, $M=2$, $p=2,5$ の全216行のうち124行は核上で対応する法について非零であった。これらに対し (58) で構成した $w_l$ の合同と長さの評価を検査した。残りの92行は全ての基底ベクトルで合同が零となる。

**$n=4,e=3$ の例の直接証明。** $Z=5f\bmod z^{20}$ とし、$Z_0$ はそのうち指数が5の倍数の項だけを残したものとする。代入に対応する二つの係数行列
$$
 M:(b_{ij})\longmapsto\sum_{i=0}^4\sum_{j=0}^3 b_{ij}z^iZ^j\bmod z^{20},
 \qquad M_0:\ Z\text{ を } Z_0\text{ に替えたもの}
$$
を考える。入力の重みを $\min_{i,j}(i+5j+4v_5(b_{ij}))$、出力の重みを $\min_k(k+4v_5(a_k))$ とする。$Z$ の各項は重み5以上なので $M$ は重みを下げない。$Z_0$ は $z^5$ から始まり先頭係数1、従って $M_0$ は添字 $i+5j$ 順で下三角、対角1である。$M_0^{-1}$ も整数環係数の下三角行列なので重みを下げない。

$E=M_0^{-1}(M-M_0)$ は全係数が5の倍数で、重みを下げない。従って $M^{-1}=\sum_{\nu\ge0}(-E)^\nu M_0^{-1}$ は5進収束し、重みを下げない。$P=\sum x_{ij}z^iY^j\in\Lambda^{(4)}$ について $b_{ij}=5^{-j}x_{ij}$ と置くと、出力は17次未満が零で、全係数の付値は $-3$ 以上。よって出力の重みは $17-12=5$ 以上。逆写像を使うと $i+4v_5(x_{i0})\ge5$ が $i\le4$ で成り立つ。従って $P(z,0)$ の全係数が5の倍数である。これは低次数で実際に起こる合同の障害であり、大きな固定次数の無限列に関する否定的な結論は出ない。

### 関連文献と検証範囲

- A. K. Lenstra, H. W. Lenstra Jr., L. Lovász, [Factoring polynomials with rational coefficients](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf), 1982, §1。簡約基底の最後の非零成分を使う評価。
- M. Henk, C. Thiel, [Restricted Successive Minima](https://arxiv.org/abs/1302.1407), 2014。指定した部分格子を避ける逐次最小値の一般論。
- L. A. Medina, E. Rowland, [p-regularity of the p-adic valuation of the Fibonacci sequence](https://ericrowland.github.io/papers/p-regularity_of_the_p-adic_valuation_of_the_Fibonacci_sequence.pdf)。フィボナッチ数の素数別の付値。
- [第7稿 origin.md](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciSeven/origin.md) と [第7稿 lower.md](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciSeven/lower.md)。本稿の補題5では一つの5の冪を選ぶことで、一般の多点補間を回避した。

本稿は既存の第7稿、第11稿から第13稿の明記した結果に依存している。Lean ソースとの対応は §2 と §6 に示した。新しい主張の Lean 形式検証は行っていない。
