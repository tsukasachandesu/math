# 代数的次数を固定せずに使える混合三次項の高さ

[混合三次項の構成](cubic_mixed.md) の (M2) では、仮定する代数的次数の上限 $D$ を増やすと、許容高さの指数は $D^{-4}$ に比例して小さくなる。ここでは **一組の格子列と、一つの正の高さ定数** に帰着する。例えば $p=\nu=64$ なら、許すユークリッド長は

$$
 B_n=\phi^{n^2/132000}/8,\qquad
 a=2\left\lfloor\frac{n}{4224000}\right\rfloor
$$

で、$a$ 個の目標座標のどれか一つが非零ならよい。なお、目標を指定しない短い非零解はこの半分の対数高さでも存在する。目標を保って全係数を同時にこの長さに収めるための[双対格子の個数比較](cubic_profile.md)は、必要な頻度ではまだ証明できていない。

主な変更は三つある。

1. $h_{ab}$ の一部を添字の和で束ね、移動幅を $p$ の約数 $\nu$ にする。
2. 目標多項式の次数を移動点とその共役の個数より小さく取る。マハラー測度による根の費用を課す必要がなくなる。
3. $S$ の全共役にわたって積を取る前に、二つの三次式から片方の変数を消す。残る式の次数は高々 9 で、部分空間定理の次元は高々 20 である。重根と共通根は平行移動した終結式で処理する。

## 1　格子と命題

$F_1=F_2=1,\ F_{k+2}=F_{k+1}+F_k$ とし、

$$
 \phi=(1+\sqrt5)/2,\quad t=\phi^{-1},\quad r=t^2,\quad q=-r,\quad
 K=\mathbb Q(\sqrt5),\quad f(z)=\sum_{j\ge1}z^j/F_j,\quad
 S=f(1),\quad S_-=f(-1)
$$

と置く。対数の底は $\phi$ とする。$8\mid p,\ 4\mid\nu,\ \nu\mid p$ を満たす正整数 $p,\nu$ を一度固定する。以下の定数と列を使う。

$$
 \begin{gathered}
 \ell=p+56,\quad \rho=\phi^{-\nu},\quad h=\frac1{1100\ell},\quad
 \delta=\frac1{275\nu\ell},\quad B_n=\phi^{hn^2}/8,\\
 J=\left\lfloor\frac{n}{550\nu\ell}\right\rfloor,\qquad
 a=2J,\qquad w=a-1,\qquad W_n=\frac{n^2}{540\ell}.
 \end{gathered}                                                     \tag{W1}
$$

$n$ は十分大きい 4 の倍数とする。$J\ge1,\ w+28\le n$ である。[混合三次項の章 §1](cubic_mixed.md) と同じ九つの変数と多項式 $g$ を使う。すなわち $i\in\{1,2,4\}$ について

$$
 \begin{aligned}
 U_i&=f(z^i),\quad V_i=f(-z^i),\quad
 g(z)=\prod_i(1-z^{4i}),\\
 L(z)&=\sqrt5\sum_{k\ {\rm odd},\,l\ {\rm even}}r^{kl}(z^{2k}-z^{2l}),
 \qquad M_i=2(1-z^{4i})L(z^i)+\sqrt5 z^{2i}.
 \end{aligned}
$$

二重和の添字は常に正とする。さらに偶数 $2\le A<B\le\nu$ と $s\bmod p,\ s\equiv A+B\bmod\nu$ に対し

$$
 Y_{A,B,s}(z)=\sqrt5
 \sum_{\substack{k\equiv A,\ l\equiv B\ (\nu)\\k+l\equiv s\ (p)}}
 r^{kl}(z^{2k}-z^{2l}) .                                             \tag{W2}
$$

これは $h_{ba}=-h_{ab}$ として、対応する剰余類の対の $h_{ab}$ を足したものである。$\nu=p$ では元の全ての対を使う。$Y$ の個数は $m=(p/\nu)\binom{\nu/2}2$。代入する関数の組を $\mathbf f$ と書く。

補正単項式 $T$ はこれら $m+9$ 変数で総次数 3 以下、$V_1,V_2,V_4$ の合計次数 2 以下とする。定数も含めて $R=\binom{m+12}3-10$ 個ある。

$$
 P=\sum_T A_T(z)T+g(z)c(z)V_1V_2V_4,\quad
 A_T,c\in\mathbb Z[z],\quad \deg A_T\le n,\quad \deg c\le w.
$$

入力 $x$ は $g$ を展開する前の $A_T,c$ の全係数、$Cx$ は $c$ の係数である。$\Lambda$ は $\operatorname{ord}_0 P(z,\mathbf f(z))\ge3n$ を満たす入力の格子、$\Lambda_0=\Lambda\cap\ker C$ とする。

**命題。** $S$ が代数的なら、無限に多くの正整数 $N$ で、$[N,2N]$ 内の全ての 4 の倍数 $n$ に対し

$$
 \boxed{\quad x\in\Lambda,\quad \|x\|_2\le B_n
                 \quad\Longrightarrow\quad Cx=0 .\quad}             \tag{W3}
$$

従って **ある一組** の $p,\nu$ で、十分大きい **全ての区間** $[N,2N]$ のどこかの 4 の倍数において短い解の $Cx$ を非零にできれば、全項和 $S$ の超越性が従う。次数の上限を動かす必要はない。どこから「十分大きい」かは仮定した代数的数に依存してよい。

## 2　移動の幅と分母

$[c]_p\in\{1,\ldots,p\}$ を正の代表元とし、$R_{b,c}(z)=(r^b z^2)^{[c]_p}/(1-r^{bp}z^{2p})$ と置く。(W2) の第一項で $l$ を、第二項で $k$ を $\nu$ だけ増やせば

$$
 Y_{A,B,s}(\rho z)=Y_{A,B,s+\nu}(z)
       -\sqrt5 R_{B,s+\nu-B}(z)+\sqrt5 R_{A,s+\nu-A}(z).
                                                                       \tag{W4}
$$

実際、新しい和から抜けるのは第一項の $l=B$ と第二項の $k=A$ である。$Y_{A,B,s}(1)=L(1)=0$ なので、添字 $s$ が置換されても新たな特殊値は要らない。

$U_i,V_i$ には [OAI の H_rec](../lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/Theta.lean#L147-L158) と同じ $f(z)-f(qz)=\sqrt5\,tz/(1-tz)$ を $\nu i/2$ 回使う。$L(z^i)$ の移動には[混合三次項の章 §2](cubic_mixed.md) の式で $p$ を $\nu$ とすればよい。$M_i$ は最後に $L$ から戻す。一段の共通分母には

$$
 E(z)=\prod_{\substack{1\le b\le\nu\\2\mid b}}(1-r^{bp}z^{2p})
       \prod_{\substack{1\le k\le4\nu\\8\nmid k}}(1-r^{2k}z^{16}),
 \qquad E_j(z)=\prod_{l=0}^{j-1}E(\rho^lz)
                                                                       \tag{W5}
$$

が使える。$U_i,V_i$ の正負を合わせた因子 $1-r^{2v+1}z^{2i}$ は $1-r^{2(2v+1)}z^{4i}$ を割る。$L(z^i)$ も含め、$1-r^{2b}z^{4i}$ $(1\le b\le\nu i)$ は $k=4b/i$ とすれば $1-r^{2k}z^{16}$ を割る。$k=8j$ の場合は $p/8$ 乗の差を取れば第一の積の $b=2j$ の因子に入る。各移動は有理項の和なので、同じ因子を足し合わせる回数だけ掛ける必要はない。分母を払った係数は $\mathbb Z[\phi]$ に属する。

この結果 $\deg E=\nu p+16(4\nu-\nu/2)=\nu\ell$。各一次因子を $1-z/\gamma$ とすると、$\log|\gamma|$ は $1/4$ の整数倍で $0<\log|\gamma|\le\nu$ である。

## 3　両埋め込みで三次式を小さく保つ

$\|x\|_2\le B_n$ とする。$g$ は符号付きの 8 項なので、展開後も最大係数は $\phi^{hn^2}$ 以下である。$u$ を $2n/(3\nu\ell)$ の最近接整数とする。円周 $|z|=\phi^{\nu u+1/8}$ で $\rho^u z$ はどの級数の収束円にも入る。各移動の有理項は極の半径から対数で $1/8$ 以上離れ、分子の次数が分母以下なので一様有界である。従って $U_i,V_i,L(z^i),Y_{A,B,s}$ は $O_{p,\nu}(1+u)$、$M_i$ はこれに $O(1+|z|^{16})$ を掛けた範囲に入る。

$E_u^3 P(z,\mathbf f(z))/z^{3n}$ は円板上で正則であり、円周では $\log|E_u|\le \nu^2\ell u^2/2+O_{p,\nu}(u)$。また $E_u(\rho^j)$ は $j\ge0$ で一様に正定数以上である。各因子は正で、$E_u(1)$ の無限積が正の下界を与える。最大値原理を使うと

$$
 \begin{aligned}
 \log|P(\rho^j,\mathbf f(\rho^j))|
 &\le hn^2+\tfrac32\nu^2\ell u^2-2\nu n u-3\nu jn+O_{p,\nu}(n+\log(2n))\\
 &\le (h-2/(3\ell))n^2-3\nu jn+O_{p,\nu}(n+\log(2n)).
 \end{aligned}                                                        \tag{W6}
$$

$z=1$ での $U_i,V_i$ の値だけをそれぞれ同じ不定元 $X,Z$ に替えて $j$ 段移動した組を $\Phi_j(X,Z)$ とする。$U_i,V_i$ の移動は平行移動で、他の成分は $X,Z$ を含まない。$1\le j\le J$ に対し

$$
 d_j=\nu j n+\tfrac32\nu^2\ell j^2,\qquad
 T_{j,P}(X,Z)=\phi^{\lfloor d_j/2\rfloor} E_j(1)^3
                      P(\rho^j,\Phi_j(X,Z))\in\mathbb Z[\phi][X,Z].
$$

これは総次数 3 以下である。$Z^3$ の係数は
$\phi^{\lfloor d_j/2\rfloor} E_j(1)^3 g(\rho^j)c(\rho^j)$ で $X$ を含まない。$Cx\ne0$ ならこれが非零になる $j$ がある。実際 $g(\rho^j)\ne0$ であり、全て零なら $c$ は $\rho^j$ とその共役 $\rho^{-j}$ の計 $2J$ 個の相異なる根を持つ。$\deg c\le2J-1$ に反する。

$\mathcal H$ を係数の二つの実埋め込みでの絶対値の最大とする。単数 $\phi^{\lfloor d_j/2\rfloor}$ を掛ける前の対数高さは元の埋め込みで $hn^2+O_{p,\nu}(n+\log(2n))$、共役でこれに $d_j$ を加えた値以下である。実際、共役では $z^n$ の寄与が $\nu j n$、$E_j(1)^3$ の寄与が $\tfrac32\nu^2\ell j^2+O_{p,\nu}(j)$。移動の各有理項は共役で分母のべきの絶対値が 1 より大きく、分子の次数が分母以下なので有界である。$M_i$ の外の因子は対数で $O_\nu(j)$ を加える。

単数で二つの上界を均等にすると、ある固定 $\epsilon_0>0$ について十分大きい $n$ で

$$
 \boxed{\quad \log\mathcal H(T_{j,P})\le(1-\epsilon_0)W_n,\qquad
      \log|T_{j,P}(S,S_-)|\le-359W_n .\quad}                            \tag{W7}
$$

実際、第一式の主項 $hn^2+d_j/2$ を $n^2/\ell$ で割れば
$1/1100+1/1100+3/(4\cdot550^2)<1/540$。
第二式は $E_j(1)\le1,\ d_j/2\le3\nu jn$ と (W6) から従う。
$540(2/3-1/1100)>359$ である。

## 4　部分空間定理を使う次元を 20 以下にする

ここから $S$ を代数的と仮定する。以下は古典的な Schmidt の部分空間定理の帰結で十分である。[Alpöge 氏らの超平面の定式化](../alpoge/arithmetic/Arithmetic/project-11/src/Statements/EffectiveSubspace.lean#L59-L73) と [OAI の integer_subspace](../lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L186-L199) を参照した。後者で有限素点を空にし、代数的係数に限った形を使う。前者の有効定数や、曲線の周期への拡張は必要としない。

$A\in\mathbb Z[\phi][X],\ \deg A\le d,\ A(S)\ne0$ なら、任意の $\epsilon>0$ に対して

$$
 |A(S)|\gg_{S,d,\epsilon}\mathcal H(A)^{-(2d+1+\epsilon)} .              \tag{W8}
$$

**理由。** $S^i,\phi S^i$ $(0\le i\le d)$ の有理線形包の基底 $\xi_1,\ldots,\xi_b$ を固定する。$b\le2(d+1)$ である。二つの埋め込みから各係数の $1,\phi$ 成分は $O(\mathcal H(A))$。固定分母を払えば $A(S)$ の固定整数倍は $\sum u_i\xi_i$ であり、$u_i$ は $O_{S,d}(\mathcal H(A))$ の整数である。

独立な代数的数 $\xi_i$ に対し、非零整数ベクトル $u$ 上で $|\sum u_i\xi_i|\gg\|u\|_\infty^{-(b-1+\epsilon)}$。実際、この下界を定数 1 で破る点には当該一次式と座標 $2,\ldots,b$ の計 $b$ 本を使う。行列式は $\xi_1\ne0$、積は $\|u\|_\infty^{-\epsilon}$ 以下なので、有限個の真の有理部分空間に入る。各部分空間でその整数点の格子基底を使えば、制限した一次式の係数は再び有理線形独立で、座標の大きさは固定倍以内である。次元について帰納すればよい。次元 1 では直ちに成立する。これで (W8) を得る。$S$ の次数が小さいときも零となる式を下から評価してはいない。

### 平行移動した終結式

(W7) を満たし $Z^3$ の係数が非零の二式 $T,U$ を、添字 $n,n'$ から一つずつ取る。同じ式を二回使ってもよい。$T(S,Z)$ の相異なる根を $\alpha_i$、重複度を $g_i$、最高次係数を $a_T$ とし、$U(S,Z)$ では $\beta_j,h_j,a_U$ と書く。

$$
 \mathscr R(X,Y)=\operatorname{Res}_Z(T(X,Z),U(X,Z+Y))
                =\sum_{v=0}^9 A_v(X)Y^v .
$$

$\mathscr R$ の $X,Y$ に関する総次数は 9 以下である。シルベスター行列の各項は両式から三因子ずつ取る。$Z^k$ の係数の次数は $3-k$ 以下で、選んだ六つの $k$ の和は列番号の和 $0+\cdots+5$ から二組の移動量 $0+1+2$ を引いた 9 である。よって $\deg A_v\le9-v$ かつ

$$
 \log\mathcal H(A_v)\le3(1-\epsilon_0)(W_n+W_{n'})+O(1).
$$

$X=S$ を入れた後、$Y$ の最小非零次数を $v$ とする。根の積公式により

$$
 v=\sum_{\alpha_i=\beta_j}g_i h_j,\qquad
 |A_v(S)|=|a_Ta_U|^3
       \prod_{\alpha_i\ne\beta_j}|\alpha_i-\beta_j|^{g_i h_j}.            \tag{W9}
$$

通常の終結式 $A_0(S)$ が零の場合もこの等式が使える。$T=U$ では $v=\sum g_i^2\ge3$ である。

## 5　最近根の一致と区間の量化

$S-S_-=2\sum_{k\ge0}1/F_{2k+1}$ は[奇数項和の既知の結果](../FibonacciSeven/scope.md)により超越的なので、仮定の下では $S_-$ も超越的である。
$u_i=\max(0,-\log|S_--\alpha_i|)$、$v_j'=\max(0,-\log|S_--\beta_j|)$ は有限である。$a_T\in\mathbb Z[\phi]\setminus\{0\}$ よりノルムを使って $\log |a_T|\ge-W_n$。従って (W7) から

$$
 \sum_i g_i u_i\ge358W_n.                                              \tag{W10}
$$

不一致の根の対に対して
$|\alpha_i-\beta_j|\le2\max(1,|\alpha_i|)\max(1,|\beta_j|)\phi^{-\min(u_i,v_j')}$。
(W9) に代入し、マハラー測度を $\mathcal M$ とすれば、対数上界は

$$
 3\log\mathcal M(T(S,Z))+3\log\mathcal M(U(S,Z))
     -\sum_{\alpha_i\ne\beta_j}g_i h_j\min(u_i,v_j')+O(1).
$$

$\mathcal M(T(S,Z))\ll_S\mathcal H(T)$ である。これを (W8) の $d=9-v$ による下界と比較すると

$$
 \sum_{\alpha_i\ne\beta_j}g_i h_j\min(u_i,v_j')
 \le 3(20-2v)(W_n+W_{n'}).                                           \tag{W11}
$$

実際 $(20-2v+\epsilon)(1-\epsilon_0)<20-2v$ となるように $\epsilon>0$ を一度小さく取れば、有限個の $v$ の全てで定数項を吸収できる。

$T=U$ の順序付き和は高々 $84W_n$。$u_k$ を最大とすると、$i\ne k$ の各項 $g_i u_i$ は $(i,k),(k,i)$ の双方で少なくとも一度ずつ数えられる。従って
$g_k u_k\ge(358-42)W_n=316W_n$。$U$ 側の最大を $v_l'$ とする。$W_n\le W_{n'}\le17W_n/4$ で $\alpha_k\ne\beta_l$ なら、(W11) の左辺の一項だけで $316W_n$ 以上、右辺は $60(1+17/4)W_n=315W_n$ 以下となる。ゆえに最近根は同じである。

(W3) が偽なら、十分大きい全ての区間 $[N,2N]$ に違反する 4 の倍数がある。その全ての違反する添字を昇順に並べると、次の添字は $n'\le2(n+1)$ を満たす。各添字で §3 の $Z^3$ 係数が非零になる式を一つ取る。やがて $(n'/n)^2\le17/4$ なので最近根は一定となる。$g_k\le3$ と $g_k u_k\ge316W_n$ により、その根は $S_-$ に等しい。根が代数的であることと矛盾する。これで (W3) が従う。$\square$

## 6　目標を指定しない短い解との比較

高さの大きさを確かめるため、行ごとに分母を払う。出力の $z^k$ 係数には

$$
 D_k=\prod_{j=1}^k F_j\ \prod_{j=1}^{\lfloor k/4\rfloor}F_{2pj},\qquad
 \log D_k\le(1/2+p/16)k^2+O_p(k+1)
$$

が使える。$Y$ の $z^{4j}$ 係数の分母は $F_{2pj}$ を割り、他の関数の正の次数 $l$ では $F_i$ $(1\le i\le l)$ を分母とする項に分けられる。[第7稿 §2 の整除](../FibonacciSeven/residue_pairs.md) を二つの積に別々に使う。両埋め込みで各係数は一様有界なので、入力の各座標を $0$ から $\lfloor\phi^{H_1 n^2}\rfloor$ まで動かすと、二成分の整数出力の個数の対数は

$$
 \le(9+9p/8+6H_1)n^3+O_p(n^2+n\log(2n)).
$$

従って $(R-6)H_1>9+9p/8$ なら、補正列だけで同一出力の二点が得られる。例えば $p=\nu=64$ では $R=21720546$ で $H_1=h/2$ が使える。差の長さは $\phi^{H_1n^2+O_p(\log n)}=o(B_n)$ である。これは $Cx=0$ の短い解であり、(W3) を破るためにはさらに[目標の分離](cubic_profile.md)が必要である。

**検証範囲。** [CubicSeparation.lean](CubicSeparation.lean) は (W10) と (W11) の数値的な仮定から最近根を一致させる比較を、重複度付きの有限和で証明する。[check_cubic_window.py](check_cubic_window.py) は束ねた移動、分母、終結式の次数と重根の例、定数を有限の範囲で検算する。解析的評価、部分空間定理の適用、(W3) 全体は紙上の証明である。
