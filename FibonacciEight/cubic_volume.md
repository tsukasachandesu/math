# 三乗の係数を取り出す射影の共体積

[剰余類の対を使う構成](../FibonacciSeven/residue_pairs.md)のうち、添字が **偶数だけ** の場合を扱う。
三乗の係数への射影が有理数上で全射でも、実数上の体積の変化だけで同稿 §6 の十分条件 (8) は成立しなくなる。
原因は $f(z)$ の極で三重極を作れる項が $U^3$ だけであり、$f(-z)$ の極でも同じことが $V^3$ に起きる点にある。
以下は紙上の証明である。

## 1　整数の指数と実数上の行列式

$e=3$、$p$ は 4 の正の倍数、$I=\{2,4,\ldots,p\}$ とし、
$d=p+1,\ \phi=(1+\sqrt5)/2,\ t=\phi^{-1},\ q=-t^2,\ \rho=\phi^{-p}$ と置く。
対数は底 $\phi$ とする。原点条件は

$$
\operatorname{ord}_0 P(z,\mathbf f(z))\ge 3n,\qquad
\mathbf f(z)=(f(z),f(-z),(h_{ab}(z))_{a<b}),\qquad
f(z)=\sum_{k\ge1}z^k/F_k
$$

である。$h_{ab}$ は[同稿 §1](../FibonacciSeven/residue_pairs.md)の二重和である。
$z$ 次数が $n$ 以下で、残る変数の総次数が 3 以下の整数解の格子を $\Lambda$ とする。
各係数を一つの直交座標とし、

$$
A_+(z)=[U^3]P,\qquad A_-(z)=[V^3]P,\qquad
CP=(A_+,A_-),\qquad a=2(n+1)
$$

と書く。右辺の二多項式は係数を並べて $\mathbb R^a$ の元とみなす。
$\Lambda_0=\Lambda\cap\ker C,\ W=\operatorname{span}_{\mathbb R}\Lambda_0$、
$\mathcal V=(\operatorname{span}_{\mathbb R}\Lambda)\cap W^\perp$ とする。
同稿 §6 の偶奇分離により $C\Lambda$ は階数 $a$ である。
整数行列の核はその整数解で実線形に張られるため $C|_{\mathcal V}$ は同型である。

各格子の行列式をその張る空間内の共体積、線形写像の行列式を正規直交基底に関するものとすると

$$
 \boxed{\displaystyle
 \frac{\det\Lambda}{\det\Lambda_0}
 =\frac{[\mathbb Z^a:C\Lambda]}{|\det(C|_{\mathcal V})|}.}       \tag{V1}
$$

実際、$\Lambda_0$ は $\Lambda$ の飽和部分格子なので基底を延長できる。
追加した基底ベクトルを $\mathcal V$ に直交射影すると、その共体積は左辺に等しい。
射影しても $C$ による像は変わらず、これらの像は $C\Lambda$ の基底となる。
以下では指数について $[\mathbb Z^a:C\Lambda]\ge1$ だけを使う。

## 2　二つの極での評価

$$
 u=\left\lceil\frac{2n}{3pd}\right\rceil,\qquad
 J=\left\lfloor\frac{n}{3d}\right\rfloor,\qquad
 \alpha_j=(tq^j)^{-1},\qquad \beta_j=-\alpha_j,\qquad s_j=2j+1 .
$$

$0\le j<J$ では $\log|\alpha_j|=\log|\beta_j|=s_j<pu$ である。
任意の $P\in\operatorname{span}_{\mathbb R}\Lambda$ に対し、
$(\gamma,A)=(\alpha_j,A_+),(\beta_j,A_-)$ の双方で一様に

$$
\boxed{\displaystyle
 |\gamma^{-n}A(\gamma)|
 \le \|P\|_2\,\phi^{-2n^2/(3d)+2ns_j-3d s_j^2/2+O_p(n)}.}       \tag{V2}
$$

**証明。** [同稿 §§3–4](../FibonacciSeven/residue_pairs.md)の分母の積は

$$
 E_u(z)=\prod_{\substack{1\le l\le pu\\l\ \mathrm{odd}}}
 (1-\phi^{-2l}z^2)
 \prod_{\substack{1\le l\le pu\\l\ \mathrm{even}}}
 (1-\phi^{-2pl}z^{2p}).
$$

$P$ は実線形結合でも原点条件を満たす。
$G_P(z)=E_u(z)^3 P(z,\mathbf f(z))/z^{3n}$ は半径 $\phi^{pu+1/2}$ の閉円板の近傍で正則である。
境界での各関数は差分式を $u$ 回戻して $O_p(1+u)$ となり、
$\log|E_u|\le p^2d\,u^2/2+O_p(u)$ である。
$z$ 次数の上限と係数の絶対値和 $\le\sqrt{R(n+1)}\,\|P\|_2$ を使う。
ここで $R$ は $z$ 以外の単項式の個数である。最大値原理から円板内で

$$
 |G_P(z)|\le\|P\|_2\,\phi^{3p^2d\,u^2/2-2pnu+O_p(n)}
          =\|P\|_2\,\phi^{-2n^2/(3d)+O_p(n)}.
$$

$D_\gamma=(E_u(z)/(1-z/\gamma))|_{z=\gamma}$ と書く。
ビネの公式から得られる
$f(z)=\sqrt5\sum_{i\ge0}tq^iz/(1-tq^iz)$ により、
$\gamma=\alpha_j$ では $(1-z/\gamma)f(z)$ の極限が $\sqrt5$ となる。
$f(-z)$ と $h_{ab}(z)$ はそこで正則である。
$\gamma=\beta_j$ では逆に $(1-z/\gamma)f(-z)$ の極限が $\sqrt5$ であり、
$f(z)$ と $h_{ab}(z)$ は正則である。
実際、$h_{ab}$ の極の半径の対数は全て偶数である。
混合項 $U^2V,UV^2$ などはどちらでも極の位数が 2 以下なので

$$
 G_P(\gamma)=(\sqrt5D_\gamma)^3\gamma^{-3n}A(\gamma)
$$

を得る。$\mu_l$ を奇数 $l$ で 2、偶数 $l$ で $2p$ とすると

$$
 \log|D_\gamma|=\sum_{l<s_j,\ l\ge1}\mu_l(s_j-l)+O_p(1)
               =\frac d2s_j^2+O_p(n).
$$

実際、$l=s_j$ の因子からは 2 が残り、他の因子での対数の誤差は
$-2\sum_{k\ge1}\log(1-\phi^{-2k})$ 以下である。
最後の等号は $\mu_l$ の二項ごとの平均が $d$ であることによる。
これで (V2) が従う。$\square$

## 3　評価点をまとめて体積を測る

各 $A_\pm$ の上位 $J$ 係数をそれぞれ (V2) の $J$ 個の評価値に置き換え、
下位の係数をそのまま残す写像を $M:\mathbb R^a\to\mathbb R^a$ とする。
上位係数を降べき順に取れば、二つの対角ブロックは節点 $tq^j$ と $-tq^j$ のヴァンデルモンド行列である。
$i<j$ のとき $|tq^i-tq^j|=\phi^{-s_i}|1-q^{j-i}|$ なので

$$
 \log|\det M|=-2\sum_{i=0}^{J-1}(J-1-i)s_i+O(J^2)
             =-\frac{2J^3}{3}+O(J^2).
$$

$MC|_{\mathcal V}$ にアダマールの行列式不等式を使う。
下位係数の行のノルムは 1 以下、残る行では (V2) が行ノルムを抑える。
従って

$$
\begin{aligned}
 -\log|\det(C|_{\mathcal V})|
 &\ge 2\sum_{j<J}\left(\frac{2n^2}{3d}-2ns_j+\frac{3d}{2}s_j^2\right)
       -\frac{2J^3}{3}-O_p(n^2).
\end{aligned}
$$

ここで $\sum_{j<J}s_j=J^2,\ \sum_{j<J}s_j^2=(4J^3-J)/3$ を用い、
$J=n/(3d)+O(1)$ を代入する。(V1) と合わせると

$$
 \boxed{\displaystyle
 \liminf_{n\to\infty}\frac{\log(\det\Lambda/\det\Lambda_0)}{a n^2}
 \ \ge\ \liminf_{n\to\infty}\frac{-\log|\det(C|_{\mathcal V})|}{a n^2}
 \ \ge\ \frac{2}{27d^2}-\frac{1}{81d^3}.}                         \tag{V3}
$$

[同稿 (1)](../FibonacciSeven/residue_pairs.md) の下では
$H_0=32p/R<1/(4\cdot256^2p^3)$ である。
$d=p+1\le2p$ より (V3) の右辺は $5/(324p^2)$ 以上なので、
十分大きい $n$ で同稿 (8) の左辺の第一項だけで許容値を超える。
体積の下界だけでは、特定の方向に短い解があるかは決まらない。

**参照した形式化。** 円板上の境界評価には [OAI の analytic_disk_bound](../lean/OAI/NumberTheory/Transcendence/Schanuel/Leakage/Radial.lean#L59-L68)、
評価行列の分解には [OAI の vander_eq_vandermonde](../lean/OAI/NumberTheory/Transcendence/Shared/Grid/Vandermonde.lean#L31-L51)
と [Alpöge 氏らの det_freeMat](../alpoge/rh-grh/lean/src/ReciprocityTheory/DualLattices/ColengthSqBlockVandermonde.lean#L53-L82)
を参照した。二つ目のブロックで節点の符号を変える効果は、列ごとに符号を掛けるだけである。
このノートの格子、極の計算、漸近評価は Lean では未検証である。

## 4　有限の行列で指数と実数上の費用を分離する

[検算スクリプト](check_cubic_volume.py) は、原点の条件を $1,\sqrt5$ の二成分に分け、各行で分母を払う。独立な行を残し、取り出す $a$ 列を最後に並べた整数行列を $A=[A_0\ B]$ とする。列数を $N$、行数を $s$ とし、$A_0$ も階数 $s$ とする。$L=A\mathbb Z^N,\ L_0=A_0\mathbb Z^{N-a}$ とすれば

$$
 \boxed{\displaystyle
 I=[\mathbb Z^a:C\Lambda]
   =\frac{[\mathbb Z^s:L_0]}{[\mathbb Z^s:L]},\qquad
 J_{\rm real}^2=|\det(C|_{\mathcal V})|^{-2}
   =\frac{\det(AA^\top)}{\det(A_0A_0^\top)}.}                    \tag{V4}
$$

実際、$\mathbb Z^a\to L/L_0,\ y\mapsto By+L_0$ は全射で、核は $C\Lambda$ である。
一方、$\ker_{\mathbb R} A$ への直交射影は $1-A^\top(AA^\top)^{-1}A$ だから、
$T=C|_{\mathcal V}$ とすると $TT^\ast=1-B^\top(AA^\top)^{-1}B$。
この射影を $\mathcal V$ に制限してよいのは $C$ が $W$ 上で零になるからである。
$\det(1-XY)=\det(1-YX)$ と $AA^\top-BB^\top=A_0A_0^\top$ から実行列式の式を得る。
従って (V1) の比の二乗は $I^2 J_{\rm real}^2$ となる。

指数の計算では、共通の可逆な有理行変形で $A_0$ に対角部分を作る。これで $[L:L_0]$ は変わらない。
両行列について列の整数基本変形で先頭行の成分を最大公約数一つと零にし、零の列だけを使って次の行を処理する。
このとき後の行の対角列を使って剰余を取れる。得られた三角行列の対角成分の絶対値の積が各指数である。
実数側は行変形前のグラム行列を整数のまま計算する。取り出す列以外の零列を捨てても (V4) は変わらない。

$p\in\{4,8\},\ n\in\{3,4,5,6\}$ で、純三乗と二種類の小さな混合例を調べた。
混合例の変数は $U_i=f(z^i),\ V_i=f(-z^i)$ $(i=1,2,4)$ と同じ偶数添字の $h_{ab}$ である。
総次数は 3 以下、三つの $V_i$ の合計次数が 3 の単項式には $V_1V_2V_4$ だけを許す。
取り出す列は $z^jV_1V_2V_4$ $(0\le j\le m,\ m=0,1)$ とし、他の単項式の $z$ 次数上限は $n$ とする。
ここでは計算を小さくするため、[混合三次項の構成](cubic_mixed.md)の追加変数 $M_i$ と因子 $g(z)$ を省いた。

全 24 例で $I=1$ であり、純三乗の 8 例では $J_{\rm real}^2>10^4$、
簡略化した混合の 16 例では $1<J_{\rm real}^2<11/10$ を有理数で確認した。
射影する次元も変わるので、次表では $p=8,\ n=6$ での一座標当たりの対数を示す。

| 取り出す項 | $a$ | $I$ | $\log_\phi(IJ_{\rm real})/(a n^2)$ の近似値 |
|---|---:|---:|---:|
| $U^3,V^3$ | 14 | 1 | 0.059221577 |
| $V_1V_2V_4,\ m=0$ | 1 | 1 | 0.001421196 |
| $V_1V_2V_4,\ m=1$ | 2 | 1 | 0.001349791 |

$I=1$ なら取り出す整数係数は任意に指定できる。補正する係数の高さは別に評価する必要がある。
この有限計算から、一般の $p,n$ での全射性や、追加変数と因子を含む構成の高さ評価は導けない。

## 5　元の構成では一つの短い解も条件を破れない

ここでは [第7稿の剰余類の対](../FibonacciSeven/residue_pairs.md) の (1) を仮定し、総次数 $e=3$ を使う。
**十分大きい全ての $n$ に対し、同稿 (2) の全ての整数解で $A_+=A_-=0$ である。$S$ の代数性は使わない。**
従って同稿で提案した「純三乗の係数を残す」という十分条件は実現できない。
同稿の有理数上の全射性と矛盾しない。以下は (V3) とは別の、個々の整数解についての証明である。

$J'=\lfloor n/(24d)\rfloor,\ 1\le j\le J'$ とし、(V2) を使う。
$\|P\|_2\le\sqrt{R(n+1)}\,H(P)$ と $s_j\le n/(12d)+1$ より

$$
 \log|A(\gamma)|\le
 \left(H_0-\frac{2}{3d}+\frac1{4d}\right)n^2+O_p(n).
$$

$\gamma=\pm\phi^{2j+1}$ は代数的整数であり、非自明な共役の絶対値は 1 未満である。
従って共役での値は $(n+1)H(P)$ 以下。$2H_0<5/(12d)$ より、ノルムの絶対値が 1 未満となるから $A(\gamma)=0$ である。

もし $A\ne0$ なら、根 $\gamma$ を一つずつ除く。$A=(z-\gamma)B$ とすると、
$B$ の最大絶対値を取る係数 $b_k$ に注目して
$H(A)\ge |b_{k-1}-\gamma b_k|\ge(|\gamma|-1)H(B)$ となる。ここで $b_{-1}=0$ とする。
根は相異なり、最高次係数の絶対値は最後まで 1 以上なので

$$
 H(P)\ge H(A)\ge\prod_{j=1}^{J'}(\phi^{2j+1}-1)
       \ge\phi^{J'(J'+1)} .
$$

ところが $H_0<1/(4\cdot256^2 p^3)<1/(576d^2)$。矛盾である。
従って二つの純三乗の係数はいずれも零である。$\square$

[CubicNorm.lean](CubicNorm.lean) の **height_of_small_values** は、符号付きのべきでの絶対値の上界と係数絶対値和の積が 1 未満であることを入力に、整数ノルムと組立除法からこの高さ下界を証明する。円板の解析的評価と漸近的な定数比較は紙上で扱う。
[混合三次項の構成](cubic_mixed.md)では三つの異なる極の集合を使い、射影先の単項式が三重極を持たないようにする。
