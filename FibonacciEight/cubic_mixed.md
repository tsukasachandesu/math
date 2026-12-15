# 極の重ならない三次項による高さ判定

[第7稿の総次数 3 の判定](../FibonacciSeven/residue_pairs.md)には、係数を短くすると目標の純三乗が必ず消えるという[障害](cubic_volume.md)がある。そこで、$z=1$ では同じ値を取り、複素平面では互いに異なる半径に極を持つ三つの関数を掛ける。

$$
 \boxed{f(-z) f(-z^2) f(-z^4)},\qquad f(z)=\sum_{j\ge1}\frac{z^j}{F_j}.
$$

この積は単純極しか持たない。以下では、変更後の格子で **共体積の比による費用が許容高さに収まる** ことを示す。実数上では極ごとに補間を分け、有限素点ではフィボナッチ数を初めて割る添字の偶奇に応じて補正項を変える。二つの評価がそれぞれ存在しても、両方を満たす同じ持ち上げが得られるとは限らない。最後に残るのは[丸めにおける双対ベクトルの延長](cubic_rounding.md)である。**全項和の超越性は未証明である。**

## 1　入力と結論

$F_1=F_2=1,\ F_{j+2}=F_{j+1}+F_j$、
$S=f(1),\ S_-=f(-1),\ \phi=(1+\sqrt5)/2,\ t=\phi^{-1},\ r=t^2,\ q=-r$ と置く。対数の底は $\phi$ とする。正整数 $D$ を固定し、$p\ge112$ を 8 の倍数とする。$I=\{2,4,\ldots,p\},\ m=\binom{p/2}2$ とし、[第7稿](../FibonacciSeven/residue_pairs.md)の偶数添字の $m$ 個の級数

$$
 h_{ab}(z)=\sqrt5\!\!\sum_{\substack{k,l\ge1\\k\equiv a,\ l\equiv b\ (p)}} r^{kl}(z^{2k}-z^{2l})
 \qquad(a,b\in I,\ a<b)
$$

を使う。さらに $i\in\mathcal I=\{1,2,4\}$ について

$$
\begin{aligned}
 U_i(z)&=f(z^i),& V_i(z)&=f(-z^i),\\
 L(z)&=\sqrt5\sum_{\substack{k,l\ge1\\ k\ {\rm odd},\ l\ {\rm even}}}
              r^{kl}(z^{2k}-z^{2l}),&
 M_i(z)&=2(1-z^{4i})L(z^i)+\sqrt5 z^{2i},\\
 g(z)&=\prod_{i\in\mathcal I}(1-z^{4i})
\end{aligned}
$$

と置く。$U_i,V_i,M_i$ は変数名にも使う。$h_{ab}$ の変数を $Y_{ab}$ とし、代入する級数全体を $\mathbf f$ と書く。
$h_{ab}(1)=L(1)=0$ であり、$M_i(1)=\sqrt5$ となる。$M_i$ の係数が全て有理数であることと、この補正項の意味は[整数指数の章 §2](cubic_index.md)で示す。

$z$ 以外の総次数 3 以下の単項式のうち、$V_1,V_2,V_4$ の合計次数が 2 以下のものを補正に使う。その個数と定数を

$$
 R=\binom{m+12}3-10,\qquad
 H_0=\frac{32p}{R},\qquad H=\frac{1}{8\cdot256^2\cdot81D^4p^3}
$$

とする。$H_0\le H/2$ となるよう $p$ を十分大きく取り、$0<\delta<1/2,\ \delta^2<H$ を固定する。$R\sim p^6/3072$ なので選べる。例えば $D=4,\ p=10^8$ が使える。次に $n$ を 4 の倍数として大きくし、$w=\lfloor\delta n\rfloor,\ a=w+1,\ w+28\le n$ とする。

補正単項式を $T$ と書き、入力を

$$
 P=\sum_T A_T(z)T + g(z)c(z)V_1V_2V_4,\qquad
 \deg A_T\le n,\quad\deg c\le w                                           \tag{M1}
$$

とする。整数係数の $A_T,c$ を並べたベクトルを $x$ とし、$Cx$ は $c$ の係数ベクトルである。
$\operatorname{ord}_0P(z,\mathbf f(z))\ge3n$ を課した整数格子を $\Lambda$、$Cx=0$ を追加したものを $\Lambda_0$ とする。級数の係数を基底 $1,\phi$ に分けて二行ずつ取り、行ごとに分母を払う。共体積には **$g$ を展開する前** の入力座標でのユークリッド計量を使う。

**命題 1。** $S$ が次数 $D$ 以下の代数的数なら、無限に多くの $N$ で、区間 $[N,2N]$ 内の全ての 4 の倍数 $n$ について

$$
 x\in\Lambda,\quad \|x\|_2\le B=\phi^{Hn^2}/8
 \quad\Longrightarrow\quad Cx=0.                                        \tag{M2}
$$

従って、任意に大きい $D$ ごとに上の定数を選び、十分大きい **全ての区間** $[N,2N]$ で少なくとも一つの 4 の倍数 $n$ に対して $\|x\|_2\le B,\ Cx\ne0$ を満たす $x\in\Lambda$ を作れば、$S$ の超越性が従う。単に無限に多くの $n$ で作るだけでは、この推論には足りない。

**命題 2。** $S$ の代数性を仮定せず、十分大きい全ての対象 $n$ で $C\Lambda$ は階数 $a$ であり、

$$
 \boxed{\displaystyle
 \frac{\log(\det\Lambda/\det\Lambda_0)}{a n^2}
 \le \delta^2/3+o(1)<H .}                                                  \tag{M3}
$$

従って元の式 (8) の第一項に相当する $a(\det\Lambda/\det\Lambda_0)^{2/a}$ は $o(B^2)$ になる。§6 で示すように第二項をそのまま足すと大きすぎる。これが[丸めの章](cubic_rounding.md)で多数の射影点を比較する理由である。

## 2　小さい入力から一変数の恒等式へ

$Cx=0$ を許せば短い非零入力は存在する。実際、補正単項式だけで[第7稿 §2](../FibonacciSeven/residue_pairs.md)の鳩の巣原理を使える。$M_i$ の $z^{2ik}$ 係数は分母が $F_{2k}$ または $F_{2(k-2)}$ を割る項の和であり、正の添字だけを使えばよい。これは $[z^{2k}]L=r^k/F_{2k}$（奇数 $k$）、$-1/F_{2k}$（偶数 $k$）から従う。その他も合わせ、正の次数 $j$ に対して分母が $F_{pd}$ を割る項（$1\le d\le j$）に分けられる。両実埋め込みで係数は有界で、$\prod_{d=1}^{3n}F_{pd}$ で全て払える。従って入力の各係数を 0 から $\lfloor\phi^{31pn^2/R}\rfloor$ まで動かすと同一出力の二入力があり、差の長さは十分大きい $n$ で $B$ 以下である。

$\rho=\phi^{-p}=q^{p/2}$ とする。$M_i$ を一旦 $L(z^i)$ で書いてから移動する。$f$ の移動は [OAI の H_rec](../lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/Theta.lean#L147-L158) と同じく
$f(z)-f(qz)=\sqrt5\,tz/(1-tz)$、$h_{ab}$ には[第7稿 (4)](../FibonacciSeven/residue_pairs.md)を使う。$L(z^i)-L((\rho z)^i)$ は二重和の一方の添字を $pi$ だけ動かすことで

$$
 \sqrt5\left(
 \sum_{\substack{1\le b\le pi\\2\mid b}}\frac{r^b z^{2i}}{1-r^{2b}z^{4i}}
 -
 \sum_{\substack{1\le b\le pi\\2\nmid b}}\frac{r^{2b} z^{4i}}{1-r^{2b}z^{4i}}
 \right).
$$

従って一段の共通分母に

$$
 E(z)=\prod_{b\in I}(1-r^{bp}z^{2p})
 \prod_{i\in\mathcal I}\left(
 \prod_{j=0}^{pi/2-1}(1-t^2q^{2j}z^{2i})
 \prod_{b=1}^{pi}(1-r^{2b}z^{4i})\right),\qquad
 E_u(z)=\prod_{l=0}^{u-1} E(\rho^lz)
$$

を使える。重複を許して $L_0=\deg E=p^2+105p\le2p^2$。分母を払った有理式は $\mathbb Z[\phi]$ 係数である。

$u$ を $2n/(3L_0)$ に最も近い整数とする。$|z|=\phi^{pu+1/8}$ では極の半径の対数が $1/4$ の整数倍なので、移動の各有理項は一様有界である。$\rho^uz$ は元の級数の収束円内にあり、差を戻すと各関数は $O_p(1+u)$、ただし $M_i$ にはさらに $O_p(1+|z|^{16})$ の因子を許す。$\log |E_u|\le L_0pu^2/2+O_p(u)$ であり、(M2) の長さなら展開後も係数は $\phi^{Hn^2}$ 以下である。最大値原理から円板内で

$$
 \log\left|\frac{E_u(z)^3P(z,\mathbf f(z))}{z^{3n}}\right|
 \le Hn^2+\tfrac32 L_0pu^2-2pnu+O_p(n+\log(2n))
 \le (H-1/(3p))n^2+O_p(n+\log(2n)).                               \tag{M4}
$$

非負整数 $j$ について $E_u(\rho^j)$ は一様に正定数以上である。

$S$ の代数性を仮定し、$K'=\mathbb Q(\sqrt5,S),\ \ell=[K':\mathbb Q]\le2D$ とする。$S_-=S-2\sum_{k\ge0}1/F_{2k+1}$ は[奇数項和の超越性](curve.md)から超越的である。$z=1$ での値のうち $V_i(1)=S_-$ の三つだけを同じ変数 $Z$ に替えて $j$ 段動かした組を $\Phi_j(Z)$ とする。$V_i$ の各成分は $Z$ に定数を加えたもの、残りは $K'$ の元である。$bS$ が整になる正整数 $b$ と

$$
 J=\left\lfloor\frac n{256\cdot9D^2p^2}\right\rfloor,\qquad
 T_{j,P}(Z)=b^3 E_j(1)^3 P(\rho^j,\Phi_j(Z))\quad(0\le j\le J)
$$

を取る。各 $T_{j,P}$ は整数環上の次数 3 以下の多項式である。両実埋め込みで移動の有理項は有界であり、$M_i$ の外の因子は対数に $O_p(j+1)$ を加える。共役側での $E_j(1)$ の対数は $L_0pj^2/2+O_p(j)$ 以下である。従って各埋め込みでの対数高さは

$$
 Hn^2+pjn+3L_0pj^2/2+O_{p,S}(n+\log(2n))
 < \frac{n^2}{128\cdot9D^2p}.
$$

実際、主項を $n^2/(9D^2p)$ で割ると $1/(8\cdot256^2)+1/256+1/256^2$ 以下になる。
$T_{j,P}\ne0$ なら全埋め込みの積を取った非零整数多項式は、次数 $d\le3\ell$、対数高さ $\le C_0n^2$、$S_-$ での対数絶対値 $\le-A_0n^2$ を満たす。ここで
$C_0=\ell/(128\cdot9D^2p),\ A_0=1/(3p)-C_0>18\ell C_0$。
指定した埋め込みには (M4) を使い、他には高さの上界を使った。

[曲線の章 §3](curve.md) の判別式・終結式の議論により、無限に多くの区間 $[N,2N]$ では対象の全ての $n,x,j$ について $T_{j,P}\equiv0$ である。実際、全ての十分大きい区間に一つでも違反があれば、違反の $n$ の隣接比は高々 $2+o(1)$ となる。4 の倍数に限定してもこの含意は変わらない。

$Z^3$ 係数を取れば $1\le j\le J$ で $g(\rho^j)c(\rho^j)=0$ となる。$g(1)=0$ のため $j=0$ は使わない。他では $g(\rho^j)\ne0$。$c\ne0$ なら整数係数なので共役 $\rho^{-j}$ も根である。マハラー測度により
$pJ(J+1)/2\le Hn^2+O(\log(2n))$ が必要だが、左の二次係数は $4H$ である。これで命題 1 が従う。

## 3　混合項のテイラー係数を極ごとに分ける

目標の一座標を指定し、原点条件を満たす実数解を小さく取る。ここでは $h_{ab}$ と $M_i$ は使わない。従って全て有理係数の系列であり、$1,\phi$ の二成分のうち第二成分は自動的に零になる。

$\mathcal F(z)=V_1(z)V_2(z)V_4(z)$ とする。$V_i$ の極は
$\alpha^i=-(tq^j)^{-1},\ j\ge0$ であり、半径の対数は $(2j+1)/i$。$i=1,2,4$ ではこの三集合は互いに素である。各極で
$\lim_{z\to\alpha}(1-z/\alpha)V_i(z)=\sqrt5/i$ となる。$k>v\ge0$ に対して

$$
 [z^k]z^v\mathcal F(z)=
 \sum_{i\in\mathcal I}\sum_{j\ge0}
 \sum_{\alpha^i=-(tq^j)^{-1}}
 \frac{\sqrt5}{i}\prod_{b\in\mathcal I\setminus\{i\}}V_b(\alpha)\,\alpha^{v-k}.
                                                                         \tag{M5}
$$

実際、$\log|z|=h+1/8$（$h$ は正整数）の円周では各 $V_i=O(h+1)$。$z^{v-k-1}\mathcal F(z)$ の外周積分は零に収束するので、留数定理から従う。他の二関数はこの極で $O(j+1)$ である。これは他の極の半径の対数との距離が最低 $1/4$ あり、$f$ の幾何級数表示の最初の $O(j+1)$ 項が有界で残りは幾何級数で抑えられるからである。従って (M5) は絶対収束する。

$i$ と $0\le b<i$ を固定し、$k=b+iK$ とする。(M5) の $i$ 成分は

$$
 (-t)^K G(q^K),\qquad
 G(x)=\sum_{j\ge0}b_j x^j,\quad
 b_j=\sum_{\alpha^i=-(tq^j)^{-1}}
 \frac{\sqrt5}{i}\prod_{l\ne i,\ l\in\mathcal I}V_l(\alpha)\,\alpha^{v-b}.
$$

複素共役で根の集合が保たれるので $b_j$ は実数である。
$\theta=|q|$ とすれば $|b_j|\ll(j+1)^2\phi^{v/i}\theta^{-jv/i}$ となる。

## 4　補間の費用を目標の次数で抑える

$n<k<3n$ に限り、さらに $K$ の偶奇 $\epsilon$ を固定する。
各組の行数 $s$ は $n/i$ 以下である。実際、$b=0$ では $n/i<K<3n/i$、$b>0$ では $n/i\le K<3n/i$ となる。空の組は除く。
$0\le l<s$ に対する列

$$
 z^{b+il}\big(U_i+(-1)^{\epsilon-l}V_i\big)/2
$$

は指定した組だけに寄与し、$k$ 行の値は $1/F_{K-l}$ である。$b+i(s-1)\le n$ である。$(M5)$ の $i$ 成分をこれらの列で再現するには、節点 $x_K=q^K$ で

$$
 \sum_{l=0}^{s-1}\frac{d_l}{1-x_Kq^{-l}}=G(x_K)
$$

を解けばよい。実際、列に掛ける係数を $(-1)^\epsilon t^l d_l/\sqrt5$ とすれば、ビネの公式から所要の値になる。

$D_s(x)=\prod_{l<s}(1-xq^{-l}),\ \omega(x)=\prod_K(x-x_K)$ とする。$D_sG$ の補間多項式を $N_s$、その次数を $s$ 未満とすれば

$$
 d_l=\frac{N_s(q^l)}{\prod_{h<s,\ h\ne l}(1-q^{l-h})}.
$$

ここで $v\le w+28$ とし、$\lambda=\lceil v/i\rceil+1/2$ と置く。
十分大きい $n$ で $\lambda<s$、全節点が $|x|=\theta^\lambda$ の内側にある。
$D_s(q^l)=0$ を使うと、$q^l$ が円の内外いずれにあっても

$$
 N_s(q^l)=\frac{\omega(q^l)}{2\pi\mathrm i}
 \int_{|x|=\theta^\lambda}
 \frac{D_s(x)G(x)}{(q^l-x)\omega(x)}\,dx .                          \tag{M6}
$$

$q^l$ が円内なら $D_s(q^l)=0$ によりそこでの特異点は可除であり、円外なら留数に寄与しない。各節点の留数の和に外の因子を掛けるとラグランジュ補間になる。

円周上で $|G|\ll\phi^{v/i}$ である。各因子の絶対値を評価すると

$$
\begin{aligned}
 |D_s(x)|&\le 2^s \theta^{-(s-\lambda)^2/2+O(s)},&
 |\omega(x)|&\ge (1-\sqrt\theta)^s\theta^{\lambda s},\\
 |\omega(q^l)|&\le 2^s\theta^{ls},&
 \left|\prod_{h<s,\ h\ne l}(1-q^{l-h})\right|
 &\ge (1-\theta)^{s-1}\theta^{-(s-l)(s-l-1)/2}.
\end{aligned}
$$

最初は $\sum_{h<s}(h-\lambda)_+=(s-\lambda)^2/2+O(s)$ から従う。$\lambda$ が半整数なので $|q^l-x|\ge (1-\sqrt\theta)|x|$ である。よって $\theta^{-1}=\phi^2$ を使うと

$$
\begin{aligned}
 \log|d_l| &\le
  2\left(\tfrac12(s-\lambda)^2+(\lambda-l)s-\tfrac12(s-l)^2\right)+O(n)\\
 &=\lambda^2-l^2+O(n)\le(v/i)^2+O(n).
\end{aligned}                                                          \tag{M7}
$$

行数の二乗の項が相殺された点が重要である。低次 $0\le k\le n$ は定数単項式の $z$ 多項式で補正できる。元の級数の係数は有界で、畳み込みは多項式個の項なので対数の増加は $O(\log(2n))$ である。最後に $z^u g(z)$ の高々 8 項を合わせ、目標単位座標 $0\le u\le w$ の各々に対して実数解の長さは

$$
 \le\phi^{(u+28)^2+O(n)}=\phi^{u^2+O(n)}
$$

となる。実数上の解で十分なのは、ここでは実数の体積だけを測るからである。

## 5　実数側と有限素点側を合わせる

$W=\operatorname{span}_{\mathbb R}\Lambda_0,\ \mathcal V=(\operatorname{span}_{\mathbb R}\Lambda)\cap W^\perp$ とする。原点条件は有理行列で与えられるから、前節の実数解は $\operatorname{span}_{\mathbb R}\Lambda$ に入る。特に $C\Lambda$ は全階数である。前節の各解を $\mathcal V$ に直交射影すれば、長さを増やさずに $(C|_{\mathcal V})^{-1}$ の各列が得られる。アダマールの不等式より

$$
 \frac1a\log|\det(C|_{\mathcal V})|^{-1}\le \frac1{w+1}\sum_{u=0}^{w}u^2+O(n)=w^2/3+O(n).
$$

一方、[整数指数の章 (I1)](cubic_index.md) で示すように

$$
 \frac1a\log[\mathbb Z^a:C\Lambda]=O(n^{3/2}).
$$

従って[共体積の分解 (V1)](cubic_volume.md)から (M3) を得る。この結果に丸めの成功は仮定していない。$\square$

## 6　丸めの全方向を数えると、なお大きすぎる

[丸めの章](cubic_rounding.md) に現れる $\Lambda_0^*$ の短いベクトルの張る次元を $t_0$ とする。ここで双対は $W$ 内で取り、短さの閾値は $2(\dim W)^2/B$ とする。
**この次元自体は少なくとも $\lfloor n/(100p)\rfloor$ である。** 以下では、これらの方向が $\Lambda$ 上にも短く延長できることを同時に示す。

$P_3$ は関数変数の総次数 3 の部分とする。そこに $U_4=2,\ M_4=-(1-z^{16})$ を入れ、他の関数変数は零とした多項式を $A(z)$ とし、$A(z)=\sum_{b=0}^3 z^b A_b(z^4)$ と書く。添字 $1\le j\le J_0=\lfloor n/(100p)\rfloor$ とし、$s=4j+1,\ X=\phi^s,\ \gamma^4=X$ とする。四つの $\gamma$ で極を持つのは $U_4,M_4$ だけである。実際、他の関数の極の半径の対数は $1/2$ の整数倍で、$V_4$ は $z^4=-X$ の側で極を持つ。
局所変数 $1-z^4/X$ を掛けた極限はそれぞれ $\sqrt5,\ -\sqrt5(1-\gamma^{16})/2$ である。後者は $L(x)$ の極 $x=X$ を作る項が
$-\sqrt5(r^s x^2)^2/(1-(r^s x^2)^2)$ であることから従う。

(M4) の分母 $E_u$ に $\gamma$ が重複するときは $1-z/\gamma$ を一つ残して余分な同じ因子を除く。積の各根の半径の対数は $1/4$ の整数倍、偏角は $p$ に依存する有限集合に入る。従って $\gamma$ での残りの因子の絶対値の積は、より小さい半径の因子も含め一様に正定数以上である。実際、同じ半径では相異なる偏角の有限個の差を使い、異なる半径からの損失は $\prod_{k\ge1}(1-\phi^{-k/4})^{O_p(1)}>0$ で抑えられる。十分大きい $n$ では $\log|\gamma|=s/4\le n/(100p)+1/4<n/(3p)-p/2\le pu$ なので、外周では除く因子の絶対値は 1 以上であり、境界上界は保たれる。
(M4) を長さ $\|x\|_2$ に比例させて四つの極で評価し、四乗根の直交性で $A_0$ を取り出すと、実線形包全体で

$$
 |A_0(X)|\le \|x\|_2\,\phi^{-n^2/(3p)+3ns/4+O_p(n)}
 \le\|x\|_2\,\phi^{-n^2/(4p)} .
$$

ここで $1-z^4/X$ と $1-z/\gamma$ の比の極限は 4 であり、定数に吸収した。
$k=\lfloor n^2/(10p)\rfloor$ と置き、各 $j$ に対して実線形形式

$$
 \lambda_j(x)=\phi^k A_0(\phi^s)+(1-\phi)^k A_0((1-\phi)^s)
$$

を取る。整数入力での値はトレースなので整数である。第二項の評価には $|1-\phi|=\phi^{-1}$ と $A_0$ の係数絶対値和 $\ll_p(n+1)\|x\|_2$ を使える。従って $\operatorname{span}_{\mathbb R}\Lambda$ 上のノルムは十分大きい $n$ で $\phi^{-n^2/(12p)}$ 以下である。

これらは $W$ 上でも独立である。実際、$P$ の $U_4^3$ に任意の $D(z^4)$、$\deg D\le n/4$ を掛け、原点条件は[第7稿 §6 の補間](../FibonacciSeven/residue_pairs.md)で $1,U_1,V_1$ だけを使って補正できる。従って $A_0=8D$ は自由である。$2J_0$ 個の正負の節点 $\phi^s,(1-\phi)^s$ は全て相異なるから補間で独立性が従う。

よって旧式 (8) の第二項もこの格子では小さくできない。任意の整数基底のうち、ある非零の $\lambda_j$ が初めて非零になる基底ベクトルを取ると、その直交化後の長さは少なくとも $1/\|\lambda_j|_W\|$ である。しかし $\lambda_j$ 自体は既に全格子に延長されている。この例は、**短い双対ベクトルを全て丸めの費用に入れると過大評価する**ことを示す。[丸めの章](cubic_rounding.md)では、短い延長で吸収できない成分に限って費用を課す。

**有限検算。** [check_cubic_mixed.py](check_cubic_mixed.py) は (M5) の各関数を有限個の極で打ち切り、三つの例で積の係数と留数の和を $\mathbb Q(\sqrt5)$ 上で比較する。さらに、補間と低次の補正、(M7) の二次項の相殺、定数の選択を検算する。無限級数への移行と漸近評価は紙上の証明による。
