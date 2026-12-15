# 総次数 3 で全項和を調べる方法

$f(z)=\sum_{j\ge1}z^j/F_j$、$S=f(1)$ とする。$F_1=F_2=1$ から始める。
**補助多項式の総次数を 3 に固定して、$f(z)^3$ または $f(-z)^3$ の係数一本を調べる十分条件**を与える。仮定する代数的次数の上限に応じて変数の数を増やす。補助級数は二重和の添字を交換して作り、いずれも $1$ と $-1$ で零になる。

[五変数の曲線](../FibonacciEight/curve.md)で使った「特殊値の数を増やさずに変数を増やす」方法を、任意の個数に拡張する。証明は紙上のもの。**指定した係数が非零の短い解の存在は未解決であり、$S$ の超越性は結論していない。**

## 1　判定条件

$\pi_5=\sqrt5,\ \phi=(1+\pi_5)/2,\ t=\phi^{-1},\ r=t^2,\ q=-r,\ K=\mathbb Q(\pi_5)$ とする。対数の底は $\phi$ とする。正整数 $D$ と整数 $e\ge3$ を固定し、4 の倍数 $p\ge4$ を選ぶ。$p$ は素数を表さない。

$$
 I=\{2,4,\ldots,p\},\qquad m=\binom{p/2}{2},\qquad
 R=\binom{e+m+2}{e},\qquad B=\binom{e-3+m+1}{e-3}.
$$

以下の不等式を課す。

$$
 \boxed{R>128\cdot256^2 D^4 e^4 p^4 B.} \tag{1}
$$

固定した $e$ で $R/B\sim p^6/(8^3 e(e-1)(e-2))$ なので選べる。例えば $D=4,\ e=3$ では $p=10^8$ が使える。変数は $m+2$ 個に達するため、これは定数の検算例である。

$a,b\in I,\ a<b$ に対し、正の添字だけを使って

$$
 h_{ab}(z)=\pi_5
 \sum_{\substack{k,l\ge1\\k\equiv a,\ l\equiv b\pmod p}}
 r^{kl}(z^{2k}-z^{2l}),\qquad
 \mathbf f(z)=(f(z),f(-z),(h_{ab}(z))_{a<b})
$$

と置く。$P\in\mathbb Z[z,U,V,(Y_{ab})_{a<b}]$ の係数絶対値の最大を $H(P)$ とする。正整数 $n$ ごとに

$$
 \begin{gathered}
 P\ne0,\qquad \deg_zP\le n,\qquad \deg_{U,V,\mathbf Y}^{\rm total} P\le e,\\
 \operatorname{ord}_0 P(z,\mathbf f(z))\ge3n,\qquad
 \log H(P)\le H_0 n^2,\quad H_0=32p/R                                      \tag{2}
 \end{gathered}
$$

を満たす整数多項式を考える。

**命題。** 十分大きい全ての $n$ で (2) の解がある。もし $S$ が次数 $D$ 以下の代数的数なら、無限に多くの正整数 $N$ について、全ての $n\in[N,2N]$ と (2) の全ての解で

$$
 \boxed{\deg_U P\le2,\qquad \deg_V P\le2.}                              \tag{3}
$$

特に $e=3$ では、$[U^3]P$ と $[V^3]P$ はともに $z$ の零多項式になる。従って任意に大きい $D$ ごとに (1) を満たす $p$ を一つ固定し、十分大きい**各区間** $[N,2N]$ のどこかで、(2) を満たし $[U^3]P\ne0$ となる解を一つ作れれば $S$ は超越的である。$[V^3]P$ でもよい。$e=3$ の証明では §5 の一般の行列式は要らない。

## 2　原点での分母を一列で払う

$h_{ab}$ は原点を含む $|z|<\phi^2$ で絶対収束し、偶関数で $h_{ab}(\pm1)=0$ である。$z^{2k}$ 係数は

$$
 \frac{\pi_5}{1-r^{pk}}
 \left({\bf1}_{k\equiv a}\,r^{bk}-{\bf1}_{k\equiv b}\,r^{ak}\right).
$$

両実埋め込みで一様有界であり、$1-r^{pk}=\pi_5\phi^{-pk} F_{pk}$ だから分母を $F_{pk}$ で払える。$f(\pm z)$ の $j$ 次係数の分母 $F_j$ も $F_{pj}$ を割る。

最初の $3n$ 係数の共通分母に

$$
 C_n=\prod_{a=1}^{3n} F_{pa},\qquad
 \log C_n\le (9/2)pn^2+O_p(n)
$$

が使える。実際、正整数 $k_i$ の和が $3n$ 以下なら $\prod_i F_{pk_i}\mid C_n$ である。素数冪 $\ell^v$ ごとに $F_j$ を割る最小の正添字 $d$ を取る。該当する添字がなければ寄与はない。$\gcd(F_i,F_j)=F_{\gcd(i,j)}$ より $\ell^v\mid F_{pk}$ は $d/\gcd(d,p)\mid k$ と同値である。この倍数である $k_i$ の個数は $1,\ldots,3n$ に含まれる倍数の個数以下。$v$ について足せばよい。この取り方で対数の主項を $p$ に比例させられる。

$R(n+1)$ 個の入力係数を $0$ から $\lfloor\phi^{31pn^2/R}\rfloor$ まで動かす。入力数の対数は $31pn^3$ 以上である。$C_n$ を掛けた各出力を $\mathbb Z[\phi]$ の二成分で書くと、畳み込みの項数は $p,e$ 固定で $n$ の多項式以下だから、出力数の対数は

$$
 [6(9/2+31/R)+o(1)]pn^3 <31pn^3 .
$$

(1) から $R>47$ である。二入力の差が (2) を満たす。

## 3　同じ比で移動する

$\rho=\phi^{-p}=q^{p/2}$ と書く。$\mathbf f(\rho z)=\mathbf f(z)-\mathbf c(z)$ となる。最初の二成分は [OAI の H_rec](../lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/Theta.lean#L147-L158) と同じ幾何級数の移動であり、残りは $l$ または $k$ を $p$ だけ増やすと最初の一列だけ残る。

$$
 c_\pm(z)=\pi_5\sum_{j=0}^{p/2-1}
             \frac{\pm tq^jz}{1\mp tq^jz},\qquad
 c_{ab}(z)=\pi_5\left(
 \frac{(r^bz^2)^a}{1-(r^bz^2)^p}-
 \frac{(r^az^2)^b}{1-(r^az^2)^p}\right).                           \tag{4}
$$

分母とその積を

$$
 E(z)=\prod_{j<p/2,\ j\ge0}(1-t^2 q^{2j}z^2)
       \prod_{b\in I}(1-r^{bp}z^{2p}),\qquad
 E_u(z)=\prod_{j=0}^{u-1}E(\rho^jz),\qquad L=\deg E=p^2+p
$$

とする。$E\mathbf c$ は $\mathbb Z[\phi]$ 係数である。零点は単純で、絶対値の対数は最初の積で $1,3,\ldots,p-1$、後の積で $2,4,\ldots,p$ となる。

**独立性。** $K$ 係数の線形結合 $\mathbf a\cdot\mathbf c(z)$ が $g(\rho z)-g(z)$、$g\in K(z)$ なら $\mathbf a=0$ である。(4) の極の候補はそれぞれ異なる $\rho^\mathbb Z$ 軌道に属する。右辺が $\mathbb C^\times$ の一軌道に極を持てば、$g$ の両端から少なくとも二つの極が出る。従って各候補で左辺の極は消える。奇数の半径指数で $c_\pm$ の係数がそれぞれ零になる。偶数の指数 $b$ ごとに $x=r^bz^2$ と置くと、分母 $1-x^p$ の分子は $\sum_{a\in I,\ a\ne b} d_a x^a$ である。全ての $p$ 乗根で消え、次数が $p$ 以下で定数項がないため零多項式である。これで全ての $c_{ab}$ の係数も零となる。この極の議論は $K$ を $\mathbb C$ に替えても成立する。[関数の独立性の証明](comparison.md)の次数降下を使えば、$\mathbf f$ の成分自体も $\mathbb C(z)$ 上代数的独立である。

## 4　代数性が強制する一変数の恒等式

$u$ を $2n/(eL)$ に最も近い整数とし、$|z|=\phi^{pu+1/2}$ で評価する。$\rho^u z$ は元の収束円内にあり、(4) を戻すと境界で各有理項が一様有界なので $\mathbf f(z)=O_p(1+u)$。内部の極は $E_u^e$ で払える。境界上で

$$
 \log|E_u(z)|\le Lp\,u(u+1)/2+O_p(u).
$$

実際、各 $j$ の因子について $\log|\rho^j z|=p(u-j)+1/2$ である。$E_u(\rho^i)$ は全ての $i\ge0$ で一様に正定数以上。$E_u^eP(z,\mathbf f(z))/z^{3n}$ に最大値原理を使うと、$z$ 次数が高々 $n$ なので

$$
 \log|P(\rho^i,\mathbf f(\rho^i))|
 \le H_0n^2+eLp\,u^2/2-2pnu+o(n^2)
 =\left(H_0-\frac2{e(p+1)}\right)n^2+o(n^2).                    \tag{5}
$$

以下、$S$ の次数を $D$ 以下と仮定し、$S_-=f(-1)$ と書く。$S-S_-=2\sum_{j\ge0}1/F_{2j+1}$ と[奇数項和の既知の超越性](../FibonacciEight/curve.md)から $S_-$ は超越的である。
$K'=K(S),\ \ell=[K':\mathbb Q]\le2D$ とし、$bS$ が整になる正整数 $b$ を取る。

$$
 M=\left\lfloor\frac{n}{256D^2 e^2 p^2}\right\rfloor,\qquad
 \mathbf T_i=\sum_{j=0}^{i-1}\mathbf c(\rho^j),\qquad
 A_{i,P}(Z)=b^e E_i(1)^e P(\rho^i,(S,Z,\mathbf0)-\mathbf T_i).
$$

$0\le i\le M$ で $A_{i,P}\in\mathcal O_{K'}[Z]$、次数は高々 $e$。各埋め込みで $\mathbf T_i=O_p(1+i)$ である。共役側では $\rho$ が $\rho^{-1}$ に移り、各分母の中のべきの絶対値は 1 より大きく、分子の次数は分母以下である。従って各埋め込みの対数高さは

$$
 H_0n^2+pin+eLp\,i^2/2+O_{p,e,S}(i+\log(2n))
 < \frac{n^2}{128D^2e^2 p}.                                      \tag{6}
$$

実際、主項を $n^2/(D^2e^2p)$ で割ると (1) と $L\le2p^2$ により
$1/(4\cdot256^2)+1/256+1/256^2$ 以下となる。

$A_{i,P}\ne0$ なら全埋め込みでの積は非零整数多項式 $J_n$ である。指定した埋め込みで $Z=S_-$ として (5) を使い、他では (6) を使う。$E_i(1)\le1$ かつ $2p/(p+1)>1$ だから十分大きい $n$ で

$$
 \deg J_n\le d=e\ell,\quad
 \log H(J_n)\le Cn^2,\quad \log|J_n(S_-)|\le-An^2,\quad
 C=\frac{\ell}{128D^2 e^2 p},\quad A=\frac1{pe}-C>6dC .
$$

[曲線の章 §3](../FibonacciEight/curve.md)の固定次数の判別式・終結式の議論がこのまま使える。全ての十分大きい区間 $[N,2N]$ に違反があれば、違反する $n$ を順に並べた隣接比は高々 $2+o(1)$。$A>6dC$ より最近根がやがて一定になり、$S_-$ が代数的になる。従って無限に多くの $N$ で、区間内の全ての $n,P$ と $0\le i\le M$ について

$$
 P(\rho^i,(S,Z,\mathbf0)-\mathbf T_i)\equiv0.                       \tag{7}
$$

## 5　三乗以上の係数を取り出す

**$e=3$ の場合。** (7) の $Z^3$ 係数を取るだけで $a(z)=[V^3]P$ が全ての $\rho^i$ で消える。$a\ne0$ なら共役の $\rho^{-i}$ も根なので、マハラー測度から
$pM(M+1)/2\le H_0 n^2+O(\log(2n))$。これは (1) に反する。

**一般の場合。** $v=\deg_V P\ge3$ と仮定し、$F=[V^v]P$ と置く。$F$ は残り $m+1$ 変数で総次数 $e-3$ 以下、その単項式数は高々 $B$ である。(7) の $Z^v$ 係数を取ると $F(\rho^i,\mathbf y_i)=0$。ここで $\mathbf y_i$ は $(S,0,\mathbf0)-\mathbf T_i$ から第 2 成分を除いたもの、$\mathbf c'$ も同様に第 2 成分を除いたものとする。

$$
 \mathcal D F(z,\mathbf y)=F(\rho z,\mathbf y-\mathbf c'(z)).
$$

[有限移動の補題](../FibonacciEight/defect.md)の証明を §3 の独立性に適用する。すなわち、全非負移動の $K(z)$ 線形包で次数付き辞書式順序の先頭が最小の非零元を首一にする。$\mathcal D$ との差は先頭が落ちるから零。最高斉次部は定数係数になり、その一段下の比較で各偏微分が零となるため、標数零からこの元は $1$ である。従って最初の $B$ 行の線形包が $1$ を含む。次元の増加が一度止まれば以後一定になることは [ShiftSpan.lean](../FibonacciEight/ShiftSpan.lean) の通りである。

分母を払った移動行から独立な行を取り、非零の極大小行列式 $\Delta(z)\in\mathbb Z[\phi][z]$ を取る。クラメルの公式で $\Delta$ 倍した定数行がこれらの整係数結合になる。従って $0\le i\le M-B+1$ で $\Delta(\rho^i)=0$。$B,p,e$ は固定なので各行の係数絶対値和は両埋め込みで対数が $H_0n^2+O_{p,e}(n+\log(2n))$ 以下。$\Delta$ と係数共役の積は非零整数多項式であり、そのマハラー測度を評価すると

$$
 pM^2/2-O_{p,e}(M+1)\le2BH_0n^2+o(n^2).
$$

$n^2$ で割ると (1) に反する。以上から $\deg_V P\le2$。最後に $P(-z,V,U,\mathbf Y)$ も (2) の解である。これは全ての $h_{ab}$ が偶関数だからで、同じ区間の結論をこの解に使うと $\deg_U P\le2$ も従う。$\square$

## 6　解を探すときの二つの格子

$e=3$ に戻る。原点の条件を $K$ の二成分に分けた整数行列を $A$ とし、列は (2) の全単項式で添字付ける。$\Lambda=\ker A\cap\mathbb Z^{R(n+1)}$ とする。$U^3,V^3$ の $z$ 係数を全て取り出す射影を $C$ とし、$\Lambda_0=\Lambda\cap\ker C$ と置く。$W=\operatorname{span}_{\mathbb R}\Lambda_0$、$a=\operatorname{rank}\Lambda-\operatorname{rank}\Lambda_0$ とする。以下の行列式は各格子が張る空間内での共体積である。

**射影は有理数上で全射になる。** 全ての $n\ge1$ で $a=2(n+1)$ である。実際、$z$ 次数 $n$ 以下の二つの有理係数多項式 $c,d$ を任意に取る。

$$
 P=c(z)U^3+d(z)V^3+A_+(z)U+A_-(z)V+A_0(z)
$$

の形で原点条件を解く。$k=n+1,\ldots,3n-1$ について、$z^k$ 係数への $z^u U,z^u V$ の寄与はそれぞれ $1/F_{k-u},\ (-1)^{k-u}/F_{k-u}$ である。列 $z^u(U+(-1)^u V)/2$ と $z^u(U-(-1)^u V)/2$ に取り替えると、偶数行と奇数行を独立に扱える。各組の行数を $s$ とすると $s\le n$ であり、$u=0,\ldots,s-1$ の正方部分は

$$
 \left(\frac1{F_{k-u}}\right)_{k,u}
 =\left(\frac{\pi_5\phi^{-k}\phi^u}{1-q^kq^{-u}}\right)_{k,u}
$$

となる。これが正則なのは、列の一次結合が零なら $\sum_{u<s} b_u/(1-xq^{-u})$ が相異なる $s$ 点 $x=q^k$ で消え、通分した次数 $s-1$ 以下の分子が恒等零になるからである。極が異なるため $b_u=0$。空の組は無視する。行列自体は有理係数なので $A_\pm$ が有理数上で取れ、残る $0,\ldots,n$ 次は $A_0$ で消せる。分母を払えば $C(\Lambda)$ は全階数である。**この操作で $c,d$ に掛ける整数や解の高さを (2) の範囲に抑えられるかが問題になる。**

$\Lambda_0$ の整数基底のグラム・シュミット直交化を $b_i^*$ とすると

$$
 a\left(\frac{\det\Lambda}{\det\Lambda_0}\right)^{2/a}
 +\frac14\sum_i\|b_i^*\|_2^2\ \le\ \phi^{2H_0n^2}                \tag{8}
$$

は (3) を破る十分条件である。実際、$\Lambda_0$ は $\Lambda$ で飽和しているから基底を延長できる。直交射影 $\operatorname{pr}_{W^\perp}\Lambda$ は階数 $a$ の格子で、その共体積は直交分解から二つの共体積の比になる。ミンコフスキーの定理をこの格子の実線形包の立方体に使うと、第一項以下の長さの二乗を持つ非零ベクトルがある。これを $\Lambda$ に持ち上げ、$W$ 成分に [Alpöge 氏らの babai](../alpoge/rh-grh/lean/src/ReciprocityTheory/ReducedBases/LatticeReduction.lean#L79-L122) と同じ後ろからの丸めを使う。すなわち、最後の直交座標から順に最寄り整数倍の基底ベクトルを引く。処理済みの座標は変わらず、残る $W$ 成分の長さの二乗は第二項以下となる。二成分は直交し、射影は非零のままだから、得た整数解は (2) を満たし $C$ の像は非零である。

一方、[OAI の実転移定理](../lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transfer.lean)を使う[双対距離の判定 (L2)](../FibonacciEight/lattice.md)では、$C$ の一行に対して距離を下から評価してもよい。(8) は特定の一行を指定せず、二つの格子の共体積と丸めの誤差を別々に測る。どちらの評価も十分な頻度では得られていない。特に §2 の鳩の巣原理だけでは $C$ の像が零の解しか得られない可能性が残る。

[有限検算](check_residue_pairs.py)では剰余類の差分式、共通分母、(1) と定数の比較に加え、上の偶奇分離で三乗の全ての単位座標を有理数上で持ち上げる。係数から直接級数を再計算して零位数を検査する。高さを満たす解の構成は含まない。
