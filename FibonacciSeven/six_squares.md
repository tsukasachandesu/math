# 六平方・八平方公式で補助多項式に二変数を加える

全項和 $S=\sum_{j\ge1}1/F_j$ が代数的なら、一定の区間では短い整数解の高い重みの係数が一斉に消える。[五変数の方法](../FibonacciEight/defect.md)では、消滅を保証する重みの幅は次数上限 $e$ の $3/8$ 乗の規模だった。本稿では **別の七変数の問題で、幅を $e$ の $7/12$ 乗の規模にできる**。追加する関数は奇数項の和の三乗と四乗を与え、特殊値の未知数を増やさない。曲線に沿った最高係数を取ると、四乗を与える関数の移動量が消える。

これは紙上の十分条件である。条件を破る係数を持つ短い整数解の存在、全項和の超越性、[第7稿の高さ定数](README.md) $\gamma=0$ はいずれも未証明である。

## 1　七つの関数が同じ曲線上に乗る理由

$F_1=F_2=1,\ F_{j+2}=F_{j+1}+F_j$ とする。[五関数の定義と特殊値](../FibonacciEight/curve.md)に合わせ、

$$
 \pi_5=\sqrt5,\quad \phi=(1+\pi_5)/2,\quad t=\phi^{-1},\quad
 r=t^2,\quad q=-r,\quad Q=r^2,\quad \mathbb K=\mathbb Q(\pi_5),\quad
 \eta=\sum_{j\ge0}\frac1{F_{2j+1}}
$$

と書く。対数の底は $\phi$ とする。最初の五関数は

$$
\begin{aligned}
 G(z)&=\sum_{j\ge1}\frac{z^j}{F_{2j}},&
 K(z)&=\sum_{j\ge1,\ j\ \mathrm{odd}}\frac{jz^j}{F_{2j}},&
 J(z)&=\sum_{j\ge0}\frac{z^j}{F_{2j+1}},\\
 G^*(z)&=\pi_5\sum_{j\ge0}\frac{rQ^jz^j}{1-rQ^j},&
 J^*(z)&=\pi_5\sum_{j\ge0}\frac{(-1)^j t r^j z^j}{1-rQ^j}.
\end{aligned}
$$

$\delta=z\,d/dz$ とし、第六の関数を

$$
 H(z)=(2\delta+1)^2(J(z)-J^*(z)),\qquad c=16/\pi_5^2
$$

と置く。狙いは次の式である。

$$
 \boxed{H(1)=c\eta^3.} \tag{1}
$$

**証明。** $\chi$ を法 4 の非自明な指標、$r_b(m)$ を符号と順序を区別した $b$ 平方表現数とする。ビネの公式と二平方定理から、$\xi=\eta/\pi_5$ は

$$
 \xi=\sum_{d\ge1,\ d\ \mathrm{odd}}\frac{t^d}{1+t^{2d}}
    =\frac14\sum_{m\ge1,\ m\ \mathrm{odd}}r_2(m)t^m .
$$

ここで $t$ を一時的に級数の変数として係数を比較する。奇数の二平方表現は奇座標がちょうど一つなので、$\xi^3$ は $m\equiv3\bmod4$ の項だけを持つ。そのような $m$ の六平方表現は、奇座標がちょうど三つである。三組の各組に奇座標が一つずつという配置の割合は $2^3/\binom63$ であり、各配置の個数は座標の置換で等しい。従って $[t^m]\xi^3=r_6(m)/160$。ここで[六平方公式 (42) と指標の定義 (44)](https://mathworld.wolfram.com/SumofSquaresFunction.html#eqn42)を使う。

$$
 r_6(m)=16\sum_{ad=m}\chi(a)d^2-4\sum_{ad=m}\chi(d)d^2 .
$$

$m\equiv3\bmod4$ なら $\chi(a)=-\chi(d)$、$m\equiv1\bmod4$ なら $\chi(a)=\chi(d)$。これより

$$
 16\xi^3=\sum_{a,d\ge1,\ a,d\ \mathrm{odd}}(\chi(a)-\chi(d))d^2t^{ad}
 =\sum_{d\ge1,\ d\ \mathrm{odd}} d^2t^d
   \left(\frac1{1+t^{2d}}-\frac{\chi(d)}{1-t^{2d}}\right).
$$

$t=\phi^{-1}$ では絶対収束する。$d=2j+1$ とすると $t^d=tr^j,\ t^{2d}=rQ^j,\ \chi(d)=(-1)^j$ である。最終式は $H(1)/\pi_5$ に等しく、(1) が従う。$\square$

**第七の関数。** さらに

$$
 L_4(z)=\sum_{a\ge1}\frac{a^3 z^{2a}}{F_{4a}}
       =\frac1{16}\delta^3(G(z)+G(-z))
$$

と置く。次の式を導く。

$$
 \boxed{L_4(1)=\eta^4/\pi_5^3.} \tag{1a}
$$

$N_j(u)$ を $u$ の八平方表現で奇座標がちょうど $j$ 個のものの数とする。上と同じ対称性から、$\xi^4$ の指数は 4 の倍数に限られ、

$$
 [t^{4n}]\xi^4=\frac{2^4}{4^4\binom84}N_4(4n)=\frac{N_4(4n)}{1120}.
$$

$N_0(4n)=r_8(n)$ である。$N_8(4n)$ は、四つの奇数対のそれぞれに $(u,v)\mapsto((u+v)/2,(u-v)/2)$ を施すと、和が $2n$ になる八平方表現で各対に奇座標が一つずつのものと一対一に対応する。従って $N_8(4n)=\tfrac8{35}N_4(2n)$ であり、$n$ が奇数なら零である。

$n=2^b m$、$m$ は奇数と書く。[八平方公式 (43)](https://mathworld.wolfram.com/SumofSquaresFunction.html#eqn43) $r_8(u)=16\sum_{d\mid u}(-1)^{u+d}d^3$ から

$$
 r_8(4n)-r_8(n)=
 \begin{cases}
 1120\,\sigma_3(m)&(b=0),\\
 1152\cdot 8^b\sigma_3(m)&(b\ge1),
 \end{cases}
 \qquad \sigma_3(m)=\sum_{d\mid m}d^3 .
$$

左辺は $N_4(4n)+N_8(4n)$ に等しい。$b$ に関する帰納法で $N_4(4n)=1120\cdot8^b\sigma_3(m)$ を得る。実際 $b\ge1$ で差し引く項は $\tfrac8{35}\cdot1120\cdot8^{b-1}\sigma_3(m)=32\cdot8^b\sigma_3(m)$。ゆえに

$$
 \xi^4=\sum_{a\ge1}\frac{a^3 t^{4a}}{1-t^{8a}}=\frac{L_4(1)}{\pi_5}.
$$

第一の等式は $4n$ 次の係数が $\sum_{a\mid n,\ n/a\ \mathrm{odd}} a^3=8^b\sigma_3(m)$ であることから、第二はビネの公式から従う。これで (1a) が示された。

[五関数の章 §1](../FibonacciEight/curve.md)の $G(1)=G^*(1)=S-\eta,\ J(1)=J^*(1)=\eta,\ K(1)=\eta^2/\pi_5$ と合わせると

$$
 \mathbf f=(G,K,J,G^*,J^*,H,L_4),\quad
 \mathcal C_x(Z)=(x-Z,Z^2/\pi_5,Z,x-Z,Z,cZ^3,Z^4/\pi_5^3),\quad
 \mathbf f(1)=\mathcal C_S(\eta).
$$

## 2　二段ずつ移動する

[Theta.lean の H_rec, R_rec, S_rec](../lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/Theta.lean#L123-L177) では、積の対数微分の差分式をオイラー微分で二回微分している。ここでも引数の定数倍と $\delta$ が可換であることを使う。そこに現れる有理関数 $x/(1-x)^2,\ x(1+x)/(1-x)^3$ を使うと

$$
 A(x)=(2x\,d/dx+1)^2\frac1{1-x}
 =\frac1{1-x}+\frac{4x}{(1-x)^2}+\frac{4x(1+x)}{(1-x)^3}
 =\frac{1+6x+x^2}{(1-x)^3}.
$$

[五関数の章の (1)](../FibonacciEight/curve.md) で $J,J^*$ の一段の乗数は $q^{-1},r^{-1}$ と異なる。二段では $q^{-2}=r^{-2}$ になるため、両式を二回使って差を取り、微分すると

$$
 H(Q^2z)=r^{-2}\bigl(H(z)-\pi_5 t
 [A(rz)+qA(rQz)-A(-rz)-rA(-rQz)]\bigr).                    \tag{2}
$$

一方、$L_4$ の係数を比較すると

$$
 L_4(Qz)=L_4(z)-\pi_5\frac{(rz)^2(1+4(rz)^2+(rz)^4)}{(1-(rz)^2)^4}.   \tag{2a}
$$

非負の偶数 $m$ について、$z=1$ から $Q^m$ まで最初の五関数の移動と (2), (2a) を合成したアフィン写像を $\Phi_m$ とする。$X_m=r^m$ と書くと線形部分は
$\operatorname{diag}(1,1,X_m^{-1},X_m^{-1},X_m^{-1},X_m^{-1},1)$。
以下は偶数移動だけを使う。$H$ の係数共役は $(2\delta+1)^2(J+J^*)$ になるため、五関数の章の入力 $P^\#$ は使わない。

## 3　係数の消滅条件

正整数 $D$ に対し整数 $e\ge10^{12}D^4,\ 1\le s\le\sqrt e$ を固定する。整数 $k\ge1$ を

$$
 B(k)=\sum_{\substack{j,l\ge0\\2j+3l<k}}\binom{k+3-2j-3l}{4},
 \qquad
 \boxed{4\cdot2001\cdot8192^2 D^4 B(k)<s e^3}                \tag{3}
$$

となるように固定する。$n$ に対し

$$
 n_z=\lfloor n/s\rfloor,\quad M=\left\lfloor\frac{sn}{8192D^2e^2}\right\rfloor,
 \qquad H_0=2001s/e^7
$$

とする。$\mathbf U=(U,V,W,R,T,Y,B),\ w=(1,2,1,1,1,3,4)$ とし、$H(P)$ は係数の絶対値の最大値を表す。以下の条件を満たす非零の $P\in\mathbb Z[z,\mathbf U]$ を考える。

$$
 \deg_z P\le n_z,\quad \deg_{U_i}P\le e\ (1\le i\le7),\quad
 \log H(P)\le H_0 n^2,\quad \operatorname{ord}_0 P(z,\mathbf f(z))\ge3n . \tag{4}
$$

**命題。** 十分大きい全ての $n$ に対して (4) の解がある。$S$ が次数 $D$ 以下の代数的数なら、無限に多くの正整数 $N$ に対し、**全ての** $n\in[N,2N]$ と (4) の全ての解で

$$
 \boxed{[\mathbf U^\alpha]P=0\quad\text{if}\quad 13e-w\cdot\alpha<k} .  \tag{5}
$$

左辺は $z$ の多項式である。$B(k)$ は重み $(1,2,1,1,1,3)$ で $k$ 未満の単項式数である。従って

$$
 B(k)=[x^{k-1}]\frac1{(1-x)^5(1-x^2)(1-x^3)}
      =\frac{k^6}{4320}+O(k^5).
$$

実際 $x=1$ での主部の最高項は $1/(6(1-x)^7)$、その他の極は単純極である。$s=\lfloor\sqrt e\rfloor$ なら、(3) の最大の $k$ は $e^{7/12}/D^{2/3}$ の規模になる。例えば $D=4,\ e=10^{16},\ s=10^8$ で $k=38270084$ まで取れ、重みの差 $0,\ldots,38270083$ が消える。[五変数の例](../FibonacciEight/defect.md)は同じ $D,e,s$ で差 $0,\ldots,1287$ である。今回は変数を二つ増やし、対数高さの上限も $1/e^2$ 倍にしたので、同じ解の集合での比較にはならない。

## 4　原点から曲線上の恒等式へ

[五関数の章 §§2–3](../FibonacciEight/curve.md)の整数解と区間の議論を適用するため、変更した定数を確認する。

**整数解。** $v=2j+1,\ \mathcal L_v=\phi^v-t^v$ とすると、$H$ の $j$ 次係数は
$v^2(1/F_v-(-1)^j\pi_5/\mathcal L_v)$ である。$j=0$ では代数的整数、$j\ge1$ では $F_{2v}=F_v\mathcal L_v,\ 2v\le6j$ なので分母を $F_{2v}$ で払える。両実埋め込みで係数は一様有界である。$L_4$ の $j=2a$ 次係数の分母は $F_{2j}$ で払える。他の五関数も同じ添字上界で扱える。添字の和が $L$ 以下のフィボナッチ数の積は $F_L!=\prod_{j=1}^L F_j$ を割るため、最初の $3n$ 個の出力の分母は $F_{18n}!$ で払え、$\log F_{18n}!\le162n^2$。

各入力係数を $0$ から $\lfloor\phi^{2000s n^2/e^7}\rfloor$ まで動かす。入力数の対数は $(n_z+1)(e+1)^7\,2000s n^2/e^7\ge2000n^3$。固定 $e$ で畳み込みの項数は $n$ の多項式で抑えられるから、分母を払った出力の $\mathbb Z[\phi]$ の二成分は対数で $(162+2000s/e^7)n^2+O_e(\log(2n))$ 以下。出力数の対数は $[6(162+2000s/e^7)+o(1)]n^3<2000n^3$ である。同じ出力の二入力の差が (4) を満たす。

**解析的評価。** $u$ を $2n/(23e)$ に最も近い偶数とし、

$$
 E_u(z)=\prod_{j=0}^{u-1}(1-(rQ^jz)^2)^{11}(1-Q^{j+1}z),\qquad
 \mathcal R=\phi^{4u+1}.
$$

$|z|\le\mathcal R$ では $|Q^uz|\le\phi$ で元の七級数が収束する。五関数の極の位数の合計は $rQ^jz=\pm1$ で高々 4、(2) で高々 3、(2a) で高々 4 増える。$Q^{j+1}z=1$ では $G^*$ の単純極だけである。よって $E_u(z)^e P(z,\mathbf f(z))/z^{3n}$ はこの円板上で正則である。

境界上で有理項は一様有界で、差分式を戻す乗数の絶対値は 1 以下だから各関数は $O(1+u)$。また $|rQ^jz|=\phi^{4(u-j)-1},\ |Q^{j+1}z|=\phi^{4(u-j)-3}$ より $\log|E_u(z)|\le46u^2+21u+O(1)$。$E_u(Q^m)$ は正の定数で一様に下から抑えられる。最大値原理と $n_z\le n$ から、全ての非負偶数 $m$ に対し

$$
 \log|P(Q^m,\mathbf f(Q^m))|
 \le H_0 n^2+46eu^2-8un+O_e(n+\log(2n))
 \le (H_0-8/(23e))n^2+o(n^2).                             \tag{6}
$$

**数体上の評価。** $S$ が次数 $D$ 以下の代数的数と仮定する。$L=\mathbb K(S),\ \ell=[L:\mathbb Q]\le2D$ とし、$bS,b/\pi_5,b/\pi_5^3,bc$ が代数的整数になる正整数 $b$ を選ぶ。$0\le m\le M$ の偶数について

$$
 R_{m,P}(Z)=b^{7e}E_m(1)^e P(Q^m,\Phi_m(\mathcal C_S(Z)))\in\mathcal O_L[Z],
 \qquad \deg R_{m,P}\le13e .
$$

実際、各極の分母は上記の位数で払え、$r,Q,q,t$ は単数である。$\tau$ を $\mathbb K$ の非自明な共役とすると、共役側で $\log|E_m(1)^\tau|\le46m^2+2m+O(1)$。移動の有理項は両埋め込みで有界であり、合成したアフィン写像の係数は高々指数的に増える。従って各埋め込みで係数の対数絶対値は

$$
 H_0n^2+4mn_z+46em^2+O_{e,S}(m+\log(2n))
 \le 0.0006 n^2/(D^2e^2)
$$

となる。実際、主項を $n^2/(D^2e^2)$ で割ると $2001sD^2/e^5+4/8192+46s^2/(8192^2D^2e)<0.0006$。

$R_{m,P}\ne0$ の場合、全埋め込みでの積は非零の整数係数多項式 $I_n$ になる。元の埋め込みで $Z=\eta$ とし (6) を用い、残りで係数評価を用いる。$E_m(1)\le1$ かつ $H_0<1/(69e)$ なので、十分大きい $n$ で

$$
 \deg I_n\le d=13e\ell,\quad \log H(I_n)\le C_0 n^2,\quad
 \log|I_n(\eta)|\le-A_0 n^2,\quad
 C_0=0.0006\ell/(D^2e^2),\quad A_0=1/(3e)-C_0 .
$$

$e(C_0+6dC_0)=0.0006\ell/(D^2e)+0.0468\ell^2/D^2<1/3$ より $A_0>6dC_0$。従って[五関数の章 §3 の判別式・終結式の議論](../FibonacciEight/curve.md)が適用できる。もし全ての十分大きい区間 $[N,2N]$ でこのような $I_n$ が取れれば、隣接比が $2+o(1)$ 以下の列で最近根がやがて一定になり、[奇数項の和 $\eta$ の超越性](https://www.impan.pl/shop/en/publication/transaction/download/product/83465)に反する。従って無限に多くの $N$ で

$$
 P(Q^m,\Phi_m(\mathcal C_S(Z)))\equiv0
 \quad(N\le n\le2N,\ P\text{ は (4) の解},\ 0\le m\le M,\ 2\mid m).   \tag{7}
$$

## 5　曲線に沿った最高係数から第七の移動量を消す

(7) の区間の $n,P$ を一つ取る。$X$ は不定元とし、$\mathbb K(X)$ 上で

$$
 P_*(\mathbf U)=P(X^2,U,V,W/X,R/X,T/X,Y/X,B),\quad
 a=(-1,1/\pi_5,1,-1,1,c,1/\pi_5^3)
$$

と置く。$P_*$ の最高重みを $h$、重み $h$ の部分を $P_h$ とする。$Z$ と七つの独立な平行移動量 $\mathbf y$ を使い

$$
 \mathcal F(Z,\mathbf y)=P_*\big((a_iZ^{w_i}+y_i)_{i=1}^7\big)
 =\sum_{j=0}^{b_0}\mathcal A_j(X;\mathbf y) Z^j,\qquad \mathcal A_{b_0}\ne0
$$

と展開する。$Z=0$ で $P_*(\mathbf y)$ だから非零である。連鎖律により

$$
 \partial_Z\mathcal F=\sum_{i=1}^7 w_i a_i Z^{w_i-1}\partial_{y_i}\mathcal F.
$$

**最大重み 4 は第七変数だけに現れる。** $Z^{b_0+3}$ の係数から $4a_7\partial_{y_7}\mathcal A_{b_0}=0$ となり、標数零なので $\mathcal A_{b_0}$ は $y_7$ を含まない。$Z$ の重みを 1 にすると $\mathcal A_{b_0}$ の残る六変数の重みは高々 $h-b_0$ である。

例えば $v=Z^2+a',\ w'=Z+b',\ y=Z^3+d',\ l=Z^4+u'$ と正規化すると、四次までの相殺が起こる式

$$
 6l-8yw'+2(w')^4-3((w')^2-v)^2
 =(-4(b')^3+12a'b'-8d')Z+6u'-8b'd'+2(b')^4-3((b')^2-a')^2
$$

の $Z$ 係数には $u'$ が現れない。これは $a',b',d',u'$ を独立にしたときの最高係数についての主張であり、代入後に $Z$ 係数が零になることはある。

(7) において $X=X_m$ とすると、$\Phi_m(\mathcal C_S(Z))$ は上記の代入で各 $y_i$ にある定数を入れた形になる。最初の六成分を $\mathbf y_m$ と書く。初期値は $(S,0,0,S,0,0)$ であり、$\mathcal A_{b_0}(X_m;\mathbf y_m)=0$。また

$$
 \mathbf y_{m+2}=\mathbf y_m+p(X_m),\qquad X_{m+2}=QX_m .
$$

最初の五成分は、$D_2(x)=x(1+x^2)/(1-x^2)^2$ と書けば

$$
\begin{aligned}
 v(X)&=-\pi_5\left(\frac{rX^2}{1-rX^2},\,D_2(rX^2),\,
 \frac{tX}{1-rX^2},\,\frac{rX}{1-QX^2},\,\frac{tX}{1+rX^2}\right),\\
 (p_1,\ldots,p_5)(X)&=v(X)+\operatorname{diag}(1,1,-1,1,1)v(rX).
\end{aligned}
$$

途中の奇数段で $J$ の乗数の符号が変わる。第六成分は (2) によって

$$
 p_6(X)=-\pi_5 tX[A(rX^2)+qA(rQX^2)-A(-rX^2)-rA(-rQX^2)].
$$

**差分の独立性。** $u_i\in\mathbb K,\ g\in\mathbb K(X)$ に対し

$$
 \sum_{i=1}^6 u_i p_i(X)=g(QX)-g(X)
 \quad\Longrightarrow\quad u_1=\cdots=u_6=0.                 \tag{8}
$$

実際、極の候補は $\pm t^{-1},\ \pm\mathrm i t^{-1},\ \pm r^{-1}$ とこれらを $r$ で割った点である。絶対値の対数は $1,2,3,4$ のいずれかで、同じ絶対値なら偏角で区別できるため、各点は別の $Q^{\mathbb Z}$ 軌道にある。右辺にある軌道上の極があれば、$g$ のその軌道上の極の両端から少なくとも二点が現れる。従って左辺の極は全て可除である。$X=t^{-1}$ で三重極を持つのは $p_6$ だけ、これを除けば二重極を持つのは $p_2$ だけである。従って $u_6=u_2=0$。次いで $r^{-1},\mathrm i t^{-1}$ から $u_4=u_5=0$、$\pm t^{-1}$ から $u_1\pm u_3=0$ を得る。

## 6　六変数の小行列式で重みの差を評価する

$h-b_0<k$ と仮定する。重み $(1,2,1,1,1,3)$ で $k$ 未満の六変数多項式全体は $\mathbb K(X)$ 上の次元が (3) の $B(k)$ であり、

$$
 \mathcal D f(X;\mathbf y)=f(QX;\mathbf y+p(X))
$$

で閉じている。$f=\pi_5^{6e}X^{4e}\mathcal A_{b_0}$ とする。$V,Y,B$ の定数 $1/\pi_5,16/\pi_5^2,1/\pi_5^3$ の分母が全て払われるので、$f$ の係数は $\mathbb Z[\phi][X]$ に入り、$X$ 次数は高々 $2n_z+4e$、両埋め込みで対数高さは $H_0n^2+O_e(1)$ 以下である。

最初の $B(k)$ 本の $f,\mathcal D f,\ldots$ の線形包は定数多項式 $1$ を含む。実際、全ての非負移動の線形包で、通常の次数付き辞書式順序で先頭単項式が最小の非零元 $f_0$ を取り、先頭係数を 1 にする。$\mathcal D f_0-f_0$ は先頭が落ちるので零である。通常の最高斉次部分 $J_0$ の係数は $X\mapsto QX$ で不変だから、原点のローラン展開により定数である。次数が正なら、一つ下の次数の比較で $\sum_i p_i\partial_{y_i}J_0$ の各係数は有理関数の差分になる。(8) により $J_0$ の全偏微分が零となり矛盾する。従って $f_0=1$。移動を順に加え、次元が一度増えなければ半線形性により以後も増えないから、最初の $B(k)$ 本で足りる。

各移動の係数行の分母を払う。移動回数は $n$ に依存しないため、必要な分母は固定個の $p_i(Q^jX)$ の分母の積のべきであり、使用点で非零である。各行は $\mathbb Z[\phi][X]$ 上に取れ、両埋め込みで係数絶対値和の対数は $H_0n^2+O_{e,k}(n+\log(2n))$ 以下である。ここでは $X$ 次数が $O_e(n)$ なので $X\mapsto Q^jX$ の費用も $O_{e,k}(n)$ で済む。

行列の階数と同じ大きさの非零小行列式を $\Delta(X)$ とする。選んだ行が行空間の基底になり、選んだ列でクラメルの公式を使ってから全列に戻すと、定数行の $\Delta$ 倍をこれらの行の $\mathbb Z[\phi][X]$ 線形結合で表せる。$0\le m\le M-2(B(k)-1)$ の偶数では全行が $(X_m,\mathbf y_m)$ で零になる。ゆえに $\Delta(X_m)=0$。

$\Delta\Delta^\tau$ は非零整数係数多項式であり、共役側の根 $\phi^{2m}$ を持つ。マハラー測度 $\mathcal M$ に対し

$$
 \frac{M^2}2-O_{e,k}(M+1)
 \le\sum_{\substack{0\le m\le M-2(B(k)-1)\\2\mid m}}2m
 \le\log\mathcal M(\Delta\Delta^\tau)
 \le2 B(k)H_0 n^2+O_{e,k}(n+\log(2n)).
$$

最後の上界は行列式を展開し、係数絶対値和を用いた。$n^2$ で割れば、左の主項は $s^2/(2\cdot8192^2D^4 e^4)$ であり、(3) に反する。これで $h-b_0\ge k$ を得た。

## 7　重みを保って係数に戻る

$P_h(a+\mathbf y)$ の $\mathbf y^\beta$ の係数は、$\mathcal F$ の $Z^{h-w\cdot\beta}\mathbf y^\beta$ の係数に等しい。実際、この項は重みが $h$ であり、他の重みの部分は寄与しない。従って $w\cdot\beta<k$ なら $h-w\cdot\beta>b_0$ となり、係数が消える。

各座標が非零であることを使い、

$$
 P^\vee(\mathbf U)=\left(\prod_i U_i^e\right)P_h(U_1^{-1},\ldots,U_7^{-1})
$$

と置く。$P^\vee(a^{-1}+\mathbf y)$ でも重み $k$ 未満の係数は消える。各 $(a_i^{-1}+y_i)^{-1}-a_i$ の形式級数は $y_i$ の倍数であるから、代入で重みは下がらず、前の積を掛けても同じである。一方、$P^\vee$ は重み $13e-h$ の非零斉次多項式であり、平行移動しても最高重み部分は変わらない。従って $13e-h\ge k$ となり、(5) が従う。$\square$

逆数化に使う $e$ をそれぞれ $P_h$ の実次数 $d_i$ に替えれば、さらに $\sum_i w_i d_i-h\ge k$ が必要である。例えば最高重み部分が単項式一本なら、元の重みがいくら低くてもこの不等式に反する。

**単項式の本数だけを使う判定。** $P_h$ の相異なる単項式の本数を $m_h$ とする。係数は $\mathbb K(X)$ の元として数える。このとき

$$
 \boxed{3(m_h-1)\ge k} .                                      \tag{9}
$$

実際、重みが $h$ なので第七変数の指数は残る六指数から決まる。$E=\sum_{i=1}^6 (e+1)^{i-1}U_i\partial_{U_i}$ とすれば、各単項式に対する固有値は六指数の $(e+1)$ 進表示で互いに異なる。$E^j P_h(a)$ を計算する際に使う偏微分は、通常の階数が高々 $j$、第一から第六変数だけを使うため重みが高々 $3j$ である。よって $3j<k$ なら §7 冒頭の消滅から $E^j P_h(a)=0$。もし $3(m_h-1)<k$ なら $j=0,\ldots,m_h-1$ での式の係数行列は固有値のヴァンデルモンド行列になり、各単項式の $a$ での値にその係数を掛けたものが全て零になる。$a$ の全成分が非零だから矛盾する。§3 の数値例なら、最高重みの単項式が $12\,756\,695$ 本以下の解でこの条件を破れる。

さらに、元の整数係数から来る偶奇も使える。単項式の指数を $\alpha$ として

$$
 (\alpha_2+\alpha_7,\ \alpha_3+\alpha_4+\alpha_5+\alpha_6)\pmod 2
$$

の各組に分ける。$E^jP_h(a)$ に対する一つの組 $(\epsilon,\rho)$ の寄与は $\pi_5^\epsilon X^\rho\mathbb Q(X^2)$ に入る。これは $c=16/5$ が有理数で、$a_2,a_7$ のみが $\pi_5$ の奇数べきを含むことによる。この四つの空間の和は直和なので、各組で別々に同じヴァンデルモンド行列の議論ができる。従って **空でない各組の本数** についても (9) が必要である。

**残る一歩。** 任意に大きい $D$ ごとに $e,s,k$ を一組ずつ固定し、十分大きい全ての $N$ に対し $[N,2N]$ のどこかで (4) を満たし (5) または (9) に反する解が一つ取れれば、全項和の超越性が従う。鳩の巣原理は指定した係数の非消滅を保証しない。[格子による判定](../FibonacciEight/lattice.md)で指定する座標を (5) の範囲から取れる。間隔の制限のない無限列では (7) の区間を全て外す可能性がある。

**検証範囲。** [有限計算](check_six_squares.py)はリポジトリのルートで `python3 FibonacciSeven/check_six_squares.py` を実行する。平方表現数と級数の係数を $t^{511}$ まで、(2), (2a) を $z^{64}$ まで比較し、§5 の例 625 組と §3 の数値例を調べる。Lean では [有限移動の線形包](../FibonacciEight/ShiftSpan.lean) の `finite_shift_certificate`、[階数と小行列式](../lean/OAI/NumberTheory/Transcendence/Shared/Rank.lean#L76-L104) の `exists_submatrix_det_ne_zero`、[平行移動とハッセ微分](../lean/OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Hasse.lean#L369-L409) の `coeff_translate` が §§6–7 の線形代数や係数比較に対応する。重み付きの議論、平方表現数の公式の適用、解析的評価と (5) はこのノートでの紙上の証明である。
