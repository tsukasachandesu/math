# 第13稿　式 (43) の論理と短い解の位置

> [第13稿の各章](README.md) と区別するための別稿。特にこの文書の (56) は [第14稿 §5](../FibonacciFourteen/README.md) で再掲する同値判定の出発点である。

2026年12月16日　研究ノート・未査読

**結論。** 第12稿 (43) は有限次元の同値判定である。左辺の成立を仮定するだけでは、求める短い解の存在と同じ困難が残る。本稿では原点で強制される追加の消滅を証明し、全解空間との次元比較でも足りないことを示す。次に、短い解の基底を入力に用いず、二つの格子の部分格子の共体積を比較する方法を与える。必要な厳密不等式の無限回成立および全項逆数和の超越性は未証明である。

参照するリポジトリは [tsukasachandesu/math の版 61a6b82](https://github.com/tsukasachandesu/math/tree/61a6b826aa94bc9518218c30bc9f47d88e90db4b) である。式 (19) は第11稿、(24)–(43) は第12稿の番号である。添字のない対数は自然対数とする。

## 1　どの空間が分かればよいか

フィボナッチ数を $F_1=F_2=1,\ F_{i+2}=F_{i+1}+F_i$ とし、$f(z)=\sum_{i\ge1}z^i/F_i$ とする。正整数 $D$ を取り、実数 $T\ge10$ を固定する。$a=\lceil\exp T\rceil$ とし、整数 $e\ge\lceil T^2\exp T\rceil$ を固定して $n\to\infty$ とする。第12稿の標準の選択は等号の場合である。以下 $u_+=\max(u,0)$ とする。

$$
 \begin{aligned}
 N&=(n+1)(e+1),\qquad X=2^{n^2/(20eD^2)},\\
 w_i&=\left\lceil(4n+1)(1-\log(i+1)/T)_+\right\rceil,\\
 B_i(P)&=[Y^i]P(z,f(z)+Y).
 \end{aligned}
$$

二次数が $(n,e)$ 以下の有理係数多項式を係数列と同一視する。$W$ は全ての $i$ で $\operatorname{ord}_0 B_i(P)\ge w_i$ を課した有理空間とする。$\operatorname{ord}_0 0=+\infty$ とする。高さの上限 $h>0$ について

$$
 V_h=\operatorname{span}_{\mathbb Q}
 \{P\in W\cap\mathbb Z^N:\|P\|_\infty\le h\},\qquad V=V_X .
$$

$V$ 自体の全ての元に高さ上限があるわけではない。

第12稿 §6.5 の範囲で $b$ を選ぶ。すなわち

$$
 J=\left\lfloor n/((e+1)D^2)\right\rfloor,\quad K_0=J-\lceil\sqrt J\rceil,\quad
 b\ge0,\quad B=5^{b+1},\quad (e+2)B\le K_0.
$$

最大の $b$ を使う場合と任意の許容 $b$ を使う場合を区別する。$T_bP=P(z,5^{-b}y)$ とし、$\mathcal J_B$ は $z=1+Z$ として $Z^i y^j$ の $0\le i<B$ の係数を取り出す写像とする。係数が整数なら法5に還元する。列の集合を $L$ とし、任意の有理部分空間 $U\subseteq W$ に対して

$$
 r_L(U)=\dim_{\mathbb F_5}\mathcal J_B(T_bU\cap\mathbb Z^N)
$$

と定める。ここでは必ず有理空間を作ってから整数格子と交わる。$T_bU$ の整数基底を選ぶときの飽和が要点である。$U\subseteq U'$ なら

$$
 0\le r_L(U')-r_L(U)\le\dim U'-\dim U . \tag{44}
$$

実際、飽和格子の法5での像は有理次元と同じ次元を持ち、包含を保つ。射影後の次元の増加は射影前の増加以下である。

### (43) の正確な意味

$C$ を第12稿 (43) の整数行列、$C_*$ をその有理行空間の飽和格子の基底行列とする。$d=\dim V>0$ とし、$\nu$ は全ての $d$ 次小行列式の5進付値の最小値、$\nu_L$ は $L$ 内の列を少なくとも一本使うときの最小値である。$v_5(0)=+\infty$ とする。

$$
 \boxed{\nu_L=\nu\iff r_L(V)>0.} \tag{45}
$$

$C=AC_*$ と書けば $\nu=v_5(\det A)$ である。$\bar C_*$ の列は $\mathbb F_5^d$ を張るため、$L$ 内に非零列があればその列を含む基底に拡張できる。逆も成り立つ。$d=0$ の場合は $r_L(V)=0$ として判定を失敗とする。

この議論は代数性も超越性も用いない。従って (45) の証明は循環しない。ただし、短い解の存在を示すために、目的の解を含むと仮定して $C$ を作り、(45) を使うのは循環する。全ての短い解の張る空間を独立に決定できた場合でも、各 $n$ での有限計算から無限回の成立は従わない。

また $s_b<B$ は (19) への十分条件である。第12稿 (42) はその中のさらに強い数値条件である。これらの逆向きや、超越性から (43) への逆向きは示されていない。

## 2　短い解に強制される追加の消滅

**命題1。** 上記の全ての固定した $D,T,e$ に対し、十分大きい $n$ で

$$
 V\subseteq W^+:=\left\{P\in W:
 \operatorname{ord}_0 B_i(P)\ge m\ \ (0\le i\le\lfloor5a/2\rfloor)\right\},
 \qquad m=\left\lceil\frac{n}{70T}\right\rceil. \tag{46}
$$

特に、もとの $w_i$ が零である多数の $i$ でも消滅が必要である。

**証明。** $V$ の生成元のうちの反例が無限にあると仮定する。実際の $Y$ 次数 $d'$ と違反する添字を部分列で固定する。$i>d'$ なら $B_i=0$ なので違反は $i\le d'$ である。第12稿 (29) の根拠である [第7稿 lower.md §1](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciSeven/lower.md) を使う。$\phi=(1+\sqrt5)/2,\ \kappa=3/\pi^2$ とし、必要ならさらに部分列を取ると、$x_i=\lim\operatorname{ord}_0B_i(P)/n$ は有限である。同節の不等式から非負な無限素点の項を落とすと

$$
 \begin{aligned}
 x_i&\ge4(1-\log(i+1)/T)_+,\\
 \kappa\left(\sum_{j<i}\frac{(x_j-x_i)_+^2}{(i-j)^2}
 -\sum_{i<j\le d'}\frac{(x_i-x_j)_+^2}{(j-i)^2}\right)
 &\le \frac{\log_\phi 2}{20eD^2}
 <\frac{0.073}{aT^2}. \tag{47}
 \end{aligned}
$$

最後は $a/\exp T\le1+\exp(-10)$ による。比較する数列を

$$
 y_i=\frac{(1-i/(3a))_+}{10T}
$$

とする。$x_i-y_i$ の最小値が負であるとして、最小点を $i$ とする。$x_i\ge0$ より $i<3a$。$j+1\le\lfloor a/4\rfloor$ の範囲では $x_j\ge4\log(3)/T$ なのでこの範囲は全て $j<i$ にあり、$x_j-x_i>4/T$ である。そのような $j$ は少なくとも $a/5$ 個ある。従って (47) の正の和は $16/(45aT^2)$ 以上である。

他方、最小点での比較から $x_i-x_j\le y_i-y_j$ なので、差し引く和は

$$
 \sum_{k\ge1}\min\left\{\frac{1}{30aT},\frac{1}{10Tk}\right\}^2
 \le\frac{2}{300aT^2}
$$

以下である。ここでは $k=3a$ で分けて尾部を積分で抑えた。
$\kappa(16/45-2/300)>0.10$ は (47) に矛盾する。従って $x_i\ge y_i$。$i\le5a/2$ ならば $y_i\ge1/(60T)>1/(70T)$ であり、反例列は存在しない。最後に、係数の消滅は線形条件なので生成元から $V$ 全体に延びる。□

**命題2。** 同じ量化のもとで

$$
 \boxed{\dim W-\dim V\ \ge\
 (\lfloor a/2\rfloor+1)\left\lceil\frac{n}{70T}\right\rceil
 \ >\ (e+1)B.} \tag{48}
$$

**証明。** $l=\lfloor n/2\rfloor$ とする。二次数 $(l,2a)$ 以下の非零の $Q_0$ で、$0\le i<a$ において $\operatorname{ord}_0 B_i(Q_0)\ge w_i+l$ を満たす有理係数解が取れる。実際、未知数の個数は $(l+1)(2a+1)$ で、条件数は

$$
 al+\sum_{i<a}w_i\le al+(4n+1)\exp(T)/T+a
$$

以下である。これは $\sum_{j=1}^\infty(1-\log j/T)_+\le\exp(T)/T$ による。$T\ge10$ なので十分大きい $n$ で未知数が多い。

全係数に共通の $z$ のべきを全部除いた多項式を $Q$ とする。失う消滅次数は高々 $l$ で $Q\in W$、かつ $Q(0,Y)\ne0$。$j_0=\operatorname{ord}_{Y=0}Q(0,Y)\le2a$ とする。

$2a\le i\le\lfloor5a/2\rfloor,\ 0\le k<m$ に対して
$z^kY^{i-j_0}Q$ を取る。$w_i$ は非増加であるため $Y$ の乗算は原点条件を保つ。$B_{-1}=0$ とすれば、移動後には $f(z)+Y$ を掛けるので $B_j$ は $fB_j+B_{j-1}$ に変わる。$z$ 次数は $l+m-1\le n$、$Y$ 次数は $9a/2<e$ 以下である。

これらの多項式から、同じ添字集合の $[z^k]B_i$ を取り出す。$k$、次いで $i$ を昇順に並べれば、$f(0)=0$ より行列は三角で対角成分は全て $[Y^{j_0}]Q(0,Y)\ne0$。従って $W$ からこの係数集合への射影は全射である。命題1より $V$ 上では零なので最初の不等式を得る。最後は $(e+1)B\le n/((e+2)D^2)$ と $a/(140T)>1$ を使う。□

**解釈。** 全空間では $L$ の座標は高々 $(e+1)B$ 個である。たとえ $W$ 上で全て独立でも、$\dim W-\dim V<r_L(W)$ を十分条件とする証明は (48) により成立しない。失われることが確定した自由度は原点での係数であり、$z=1$ の係数が失われたという結論は出ない。従って (48) は (43) の反例ではない。

## 3　追加消滅を課しても高さを外せば法5の成分は残る

**命題3。** [第7稿 origin.md §§2,5,6 の原点補間](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciSeven/origin.md) を用いると、ある許容 $b=b(n)$ で $B\asymp_{D,T,e} n$ かつ

$$
 r_L(W^+)\ \ge\ B(e-69a+1)>0 . \tag{49}
$$

特に $V$ を $W^+$ に置き換えた (43) はその $b$ で成立する。ここでは $b$ が許容範囲で最大とは限らない。

**証明。** $w_i$ を $i\le\lfloor5a/2\rfloor$ で $\max(w_i,m)$ に引き上げ、他を変えずに得る列を $w_i^+$ と書く。これは非増加で、正の成分数は高々 $3a$。第7稿の記号で $W_0=4n+1,\ e_0=3a,\ \epsilon=1/5$ とし、原点の枝一つについて $H_k(Y)=Y^{\#\{i:w_i^+>k\}}$ とする。次数の和は高々 $e_0W_0$ で、条件は $W^+$ を定めるものと一致する。

$s=\lfloor\log_5 W_0\rfloor$ とする。同稿 (11) は中心0の一つの円板だけの場合、有限拡大上で次の形の局所解を与える。

$$
 Q=A(z)-5^sY R(z,5^sY),\quad
 \bar A=z^q,\quad \|R\|_5\le C(a),\quad
 \deg_z Q\le W_0/5,\quad \deg_Y Q\le69a .
$$

ここで $q$ は非負整数、$\|R\|_5$ は係数絶対値の最大値で、上限は $n$ によらない。還元後の $Q$ の形だけから係数を拡大することはできないので、同稿の証明中の一様上限が必要である。

整数 $c$ を十分大きく固定し $b=s-c$ とする。$5^c>C(a)$ および $5^{c-1}>5(e+1)(e+2)D^2$ とすれば、十分大きな $n$ で $b\ge0,\ (e+2)5^{b+1}\le K_0$ である。実際 $B\le W_0/5^{c-1}$、$K_0/n\to1/((e+1)D^2)$ であり、$B>W_0/5^c$ でもある。よって $T_bQ$ は整係数で還元が $z^q$ となる。

$Q$ に $z^i(5^bY)^j$ を掛ける。$0\le i<B,\ 0\le j\le e-69a$ なら二次数の余裕があり、原点の条件も保たれる。$T_b$ を施して還元すると $z^{q+i}y^j$ となり、$z^q$ は $\mathbb F_5[z]/(z-1)^B$ の単元なので全て独立である。$T_bW^+\cap\mathbb Z^N$ の飽和基底は全整数格子の基底に延長でき、局所体に拡大してから整数環と交わっても同じ基底が使える。剰余体の拡大で階数は変わらない。よって (49) を得る。□

これで確認したのは高さを外した場合である。$V$ 上で $r_L>0$ となるかどうかには、(49) に加えて大きさの制約が効く。第12稿 (19) そのものを狙うなら、定理6は任意の許容 $b$ を使える。

### 必要な次数について

第12稿 §5 の証明を $V_X\ne0$ に使うと、(43) をこの高さで達成できる次数には一層強い制限がある。$D\to\infty$ の列に沿って、各 $D$ で $V_X\ne0$ が無限回成立するなら

$$
 \liminf_{D\to\infty}\frac{\log e(D)}D
 \ \ge\ 3\sqrt{20}\sqrt{\frac{18\zeta(3)\log_2\phi}{\pi^2}}
 =16.5516\ldots . \tag{50}
$$

実際、第12稿 (29) の $h$ はここでは $\log_\phi 2/(20eD^2)$ 以下で、$x_0\ge4$ となる。$d'$ を実次数とすれば最後の行から $d'\to\infty$、最初の固定個数の $x_i$ は $4-o(1)$ 以上、全体では $\sum_i(x_i-1)_+=o(d')$ となる。同稿 §5 の単位区間上の階段関数を $X_0$、$L_0=d'+2$ とすると、固定した $1+\eta\le R\le R_0$ で

$$
 \int_A^{L_0/R}(X_0(s)-X_0(Rs))\,\frac{ds}{s}
 \ge 3\log R-o(1).
$$

これは両端の積分を引き算したときに $4-1=3$ が残るためである。二乗積分に移して
$\liminf d'h(\log d')^2\ge 9\cdot6\kappa\zeta(3)$ となる。$d'\le e$ を使えば (50) が従う。この評価は $D\to\infty$ の必要条件に限られ、特定の小さい $D$ への数値下界ではない。また第11稿 (19) の全ての証明方法に対する下界でもない。

## 4　短い解の空間を入力にしない二つの格子

ここからは各 $n$ について有限次元で論じる。原点の線形方程式と指定された合同条件から、次の格子を作る。

$$
 \Lambda_0=\{P\in W:T_bP\in\mathbb Z^N\},\qquad
 \Lambda_1=\{P\in\Lambda_0:\mathcal J_B(T_bP)=0\}.
$$

$5^{be}(W\cap\mathbb Z^N)\subseteq\Lambda_0\subseteq W\cap\mathbb Z^N$ かつ $5\Lambda_0\subseteq\Lambda_1\subseteq\Lambda_0$ である。共体積はもとの $P$ の係数のユークリッド空間で測る。$U\subseteq W$ を有理部分空間とし、$c_i(U)=\operatorname{covol}(\Lambda_i\cap U)$、$c_i(0)=1$ とする。$T_b$ による同型と準同型定理から

$$
 \frac{c_1(U)}{c_0(U)}=[\Lambda_0\cap U:\Lambda_1\cap U]=5^{r_L(U)}. \tag{51}
$$

各格子で次の最大値を比較する。

$$
 M_i(H)=\max_{U\subseteq W}\big\{(\dim U)\log H-\log c_i(U)\big\},\qquad
 G(H)=M_0(H)-M_1(H),\qquad H>0. \tag{52}
$$

$U$ は有理部分空間を全て走る。最大値は存在する。零空間以上の値を取る候補では格子基底の外積はノルム $H^{\dim U}$ 以下の整数ベクトルであり、そのような外積は有限個である。式 (52) は格子の階数と共体積の対数から作る凸包を調べる方法である。[Reis–Rothvoss, Propositions 20–21](https://arxiv.org/pdf/2303.14605#page=9) に標準的なフィルトレーションの記述がある。

**定理4。** $R(x)=r_L(V_x)$ とし、$C_N=N$ とする。全ての $H>0$ について

$$
 \boxed{R\!\left(\frac{H}{5^{be+1}\sqrt N}\right)
 \le \frac{G(H)}{\log5}\le R(C_N H).} \tag{53}
$$

特に、$G(X/N)>0$ なら第12稿の (43) が成立し、逆に (43) なら $G(5^{be+1}\sqrt N X)\ge\log5$ となる。高さの対数のずれは $O_e(\log n)$ である。

**右側の証明。** $M_0(H)$ の最大空間を一つ $U$ とする。同じ $U$ を $M_1$ に代入すると $G(H)\le r_L(U)\log5$ である。$\Gamma=U\cap\Lambda_0$ と置く。$S\subset U$ が有理部分空間で $k=\dim U-\dim S$ なら、最大性から直交射影格子の共体積は

$$
 \operatorname{covol}(\operatorname{pr}_{S^\perp}\Gamma)
 =c_0(U)/c_0(S)\le H^k .
$$

既に選んだベクトルの張る空間を $S$ として、射影格子から最短非零ベクトルを逐次取る。ミンコフスキーの定理からその長さは $\sqrt{k}H$ 以下である。元の格子への持ち上げは、既に選んだベクトルの整数倍を逆順に引いて、グラム・シュミット直交化後の各先行係数を絶対値 $1/2$ 以下にできる。従って各持ち上げの長さは、最大でも直交する $N$ 成分が長さ $\sqrt{N}H$ 以下なので $NH$ 以下である。これらが $U$ を張る。ゆえに $U\subseteq V_{NH}$ で、(44) より結論を得る。

**左側の証明。** $x=H/(5^{be+1}\sqrt N)$ とし、今度は $M_1(H)$ の最大空間を $U$ とする。$U'=U+V_x,\ k=\dim U'-\dim U$ と置く。$V_x$ の生成元のうち $k$ 本を $U$ を法として独立に取る。それぞれに $5^{be}$ を掛けると $\Lambda_0$ に属し、ユークリッド長は $H/5$ 以下である。順に追加してから飽和すれば

$$
 c_0(U')\le c_0(U)(H/5)^k .
$$

従って $M_0(H)$ に $U'$ を代入すると、(51) と (44) から

$$
 G(H)\ge (k+r_L(U))\log5\ge r_L(U')\log5\ge R(x)\log5 .
$$

これで両側が示された。□

### 高さの損失を小さくする文献上の補強

[Letwin–Reis–Rothvoss, Strongly log-concave measures and lattices, Theorem 1.2](https://arxiv.org/pdf/2610.29238#page=4) のプレプリントの結果を使うなら、(53) の右側で

$$
 C_N=4\sqrt{\frac{\exp(1)\log(2N)}{\pi}}
$$

も使える。上の初等的な $C_N=N$ の証明はこの結果に依存しない。

実際、右側の証明で $\Gamma/H$ の任意の有理部分空間による射影格子は共体積が1以下なので、その双対の任意の部分格子は共体積が1以上である。これは射影格子の双対が直交補との共通部分になり、飽和を外すと共体積が増えるためである。$K=U_{\mathbb R}\cap[-1,1]^N$ とすると、同定理により $\Gamma/H$ の $K$ に関する被覆半径は $\sqrt{2\exp(1)/\pi}\,\mathbb E\|g\|_\infty$ 以下である。$g$ は $U_{\mathbb R}$ 上の標準正規ベクトルで、各座標の分散は高々1である。従って指数モーメントを使うと $\mathbb E\|g\|_\infty\le\sqrt{2\log(2N)}$ となる。被覆半径をわずかに広げれば開集合の被覆となり、任意の二つの格子点を交わりを持つ平行移動の鎖で結べる。隣接する中心の差のノルムは半径の2倍以下なので、この長さで格子を張れる。離散性により極限を取れる。零次元は自明で、一次元は直接従う。

## 5　どの高さから法5の条件が効くか

$H$ の関数として $G$ は非減少である。証明のため、$F_i(U)=(\dim U)\log H-\log c_i(U)$ と書く。部分空間 $A,C$ について

$$
 c_i(A+C)c_i(A\cap C)\le c_i(A)c_i(C)
$$

である。共通部分の格子の基底を両方の格子の基底に延ばし、共通部分を除いた二組のベクトルが張る体積をその二組の体積の積で上から抑え、最後に飽和すればよい。従って $F_i(A+C)+F_i(A\cap C)\ge F_i(A)+F_i(C)$ である。各 $i$ で最大空間は和と交わりで閉じる。

$A$ を $F_0$ の最大化空間のうち包含関係で最大のもの、$C$ を $F_1$ の任意の最大化空間とする。$F_1(C)\ge F_1(A\cap C)$ と (44), (51) から $F_0(C)\ge F_0(A\cap C)$。従って $F_0(A+C)\ge F_0(A)$ であり $C\subseteq A$ となる。両方の最大値は $\log H$ の連続区分線形関数で、折れ点の間の傾きは最大化空間の次元である。よって $G$ は非減少である。

$\Lambda_0$ の標準的なフィルトレーションを与える有理空間を $0=U_0\subsetneq U_1\subsetneq\cdots\subsetneq U_q=W$ とする。すなわち、$\log H$ を増やすときに $M_0(H)$ の折れ点の間で順に最大化する空間である。$H_2>H_1$ なら高さ $H_1$ の最大化空間は高さ $H_2$ の最大化空間に含まれる。実際、上の和と交わりの不等式で、$H_1$ において交わりから元の空間へ拡大する利得が非負なら、次元が真に増す場合に $H_2$ での利得は正になる。和を取って $H_2$ 側の空間を増やせば、この正の増分以上に値が増すため最大性に反する。折れ点では直前の空間が包含関係で最小の最大化空間になる。

$r_L(U_j)>0$ となる最初の $j$ について

$$
 H_*=\left(\frac{c_0(U_j)}{c_0(U_{j-1})}\right)^{
     1/(\dim U_j-\dim U_{j-1})}
$$

と定める。該当する $j$ がなければ $H_*=+\infty$ とする。(51) により $G(H)=0$ は $M_0(H)$ を最大化する空間のうち少なくとも一つが $r_L=0$ となることと同値である。従って

$$
 \boxed{G(H)>0\quad\Longleftrightarrow\quad H>H_* .} \tag{54}
$$

特に $H=H_*$ では直前の空間も最大化するので、等号は成功に含めない。$X_*=\inf\{x:R(x)>0\}$ とすると (53) から

$$
 \frac{H_*}{5^{be+1}\sqrt N}\le X_*\le C_NH_* . \tag{55}
$$

$X_*$ が有限なら整数の高さなので下限は達成される。$e$ を固定して $b$ を許容範囲で動かすと、二つの臨界値の対数は $O_e(\log n)$ の誤差で一致する。

**第11稿 (19) への応用。** 各 $D$ に対して $T,e$ を固定し、各 $n$ では許容 $b$ の中で $H_*$ を最小にしてよい。次は十分条件である。

$$
 \boxed{\displaystyle
 \liminf_{n\to\infty}\frac{e}{n^2}\log_2\min_b H_*(n,b)
 <\frac{1}{10D^2}.} \tag{56}
$$

実際、正の余裕を保った無限列を取り、(55) で $r_L(V_{x})>0$ となる高さ上限 $x$ を取る。$x$ の対数の増加は $O_e(\log n)$ で済む。第12稿 §7 の丸めを明記すると、$T_bV_x\cap\mathbb Z^N$ の中から法5の射影が非零な元を選び、高さ $x$ 以下の整数係数の有理基底 $P_i$ を使い $5^{be}T_b P_i$ の線形結合で表す。各倍率を5の整数倍だけ変えて絶対値を $5/2$ 以下にしてから $T_b^{-1}$ で戻す。整数係数で高さ $(5/2)N5^{be}x$ 以下、$s_b<B$ の解が得られる。これは十分大きい $n$ で第12稿 (31) の第一行を満たす。従って同稿の定理6により $p=5,\ M=1,\ n'=2n,\ r=\lfloor 2n/(De)\rfloor$ として (19) に進める。

(56) には短い解で選んだ基底の小行列式は現れない。ただし (55) が示すように、これも大きさの主要項では同じ問題を測っている。(56) は独立に調べられる十分条件であり、難しさが解消したと主張するものではない。特に (49) から分かるのは、ある $b$ で $H_*<\infty$ であることまでで、閾値の上界は別に必要である。

## 6　Lean ソースから使えることと使えないこと

### OpenAI の重み付き階数と行列式

* [Rank.lean の Tests.Spans.cost_binary](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Geometry/Rank.lean#L47-L76) と [Greedy.lean の Spans.exists_optimal](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Geometry/Greedy.lean#L195-L206) は、飽和行列を還元した後に適用できる。体を $\mathbb F_5$、一次形式を $\bar C_*$ の列、重みを $L$ で1、他で0とすると、基底での重み和の最大値は $r_L(V)$ になる。
* [NFLaws.lean の IsGauge.logDet_weighted](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/Arith/Gauge/NFLaws.lean#L183-L248) は、有限素点で適切な一次形式の組を取ると重み付き行列式を正確に測れる。列の重みを $t\log5$ と0に取り、重み付き絶対値が最大の小行列式を選ぶ。クラメルの公式から、全列の重み付き最大値が選んだ列のみの最大値と等しくなり、同補題の上側の誤差を0にできる。
* [Slopes.lean の BoxData.Conclusions.span_of_max](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Geometry/Slopes.lean#L296-L316) は固定したデータに対する最大化空間と短い点の関係を扱う。$n$ ごとに行列と次元が変わる今回、各行列で「十分大きい高さから」と分かっても、指定した $X$ に到達済みとは言えない。§4 の有限次元の比較はこの量化の問題を避けるために記した。

有限素点で必要な精度は次の初等式で明確になる。

$$
 F(t)=\max_{|I|=d}\{t|I\cap L|-v_5(\det C_I)\},\qquad
 \boxed{F(t)=-\nu+t\,r_L(V)\quad(0\le t\le1).} \tag{57}
$$

実際、$k=|I\cap L|$ とすると $\bar C_{*,I}$ の階数は $d-(k-r_L(V))_+$ 以下である。単因子標準形より $v_5(\det C_I)\ge\nu+(k-r_L(V))_+$。一方、$L$ 内の独立な $r_L(V)$ 本を法5の基底に延ばせば上界を達成できる。従って (43) は $F(1)>F(0)$ と同値である。

[Minimum.lean の Tests.Spans.logDet_cost](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Geometry/Minimum.lean#L38-L60) の大きな重みにおける漸近的な傾きだけでは、この最初の増加は検出できない。例えば $L=\{2\}$ で $C_*=(1,5)$ なら $F(t)=\max(0,t-1)$、$C_*=(1,1)$ なら $F(t)=\max(0,t)$ である。大きな $t$ での傾きは同じだが (43) は後者だけが通る。この例は線形代数上の相違を示すためのもので、フィボナッチ核の反例ではない。

### Alpöge 氏らの部分空間定理と格子簡約

[EffectiveSubspace.lean](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/alpoge/arithmetic/Arithmetic/project-11/src/Statements/EffectiveSubspace.lean#L46-L77) の公開命題と [MIT の検証記録](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#EffectiveSubspaceProved) を参照した。入力次元を $r$ とすると、定理は局所一次形式の独立性と評価積の上限に加え、入力ベクトルの対数的射影高さについて少なくとも

$$
 h(x)>2^{(16r)^{3r+70}}
$$

を要求する。もとの短い係数列は $r=N$ で高さが $O_{D,e}(n^2)$ である。全ての $d$ 次小行列式を並べる場合でも、成分の絶対値は

$$
 d!\big((n+1)2^n5^{be}X\big)^d
$$

以下なので対数的高さは $O_{D,e}(n^3)$ である。$1\le d<N$ で入力次元 $\binom Nd\ge N$ となり、この直接適用は高さの仮定で失敗する。全体をスカラー倍しても射影高さは変わらない。さらに、定理の結論は入力点を通る低い超平面の存在で、指定した列の還元の非零性は別に必要である。

[格子簡約の babai](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/alpoge/rh-grh/lean/src/ReciprocityTheory/ReducedBases/LatticeReduction.lean#L79-L122) は §4 の丸めに有用である。指定した剰余類を得た後、その代表を短くできる。剰余類の存在はその補題の結論に含まれない。

### 循環が実際に生じる適用

[ApproximationAndSubspace.lean の polynomial_approximation](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L66-L87) は対象実数が曲線の周期体に属することに加え、明示的にその超越性を要求する。ここに全項逆数和をそのまま代入して超越性を導くなら、結論を仮定している。また [OpenAI の形式化範囲](https://github.com/openai/math/blob/main/lean/docs/382.md) によると、一般のテンソル評価やホッジ・フィルトレーションのアデール比較の全体が Comparator の検証命題に含まれるわけではない。

## 7　結論と検証範囲

(43) そのものに形式的な循環はない。この経路で進むには、左辺を短い解の選択から独立に示す論証が必要である。現状では、(48) によりもとの全核と短い解の次元だけを比較する方法は除外できる。(49) で法5の条件が原点条件と両立することまで確認できる。二つの格子の共体積を比べるなら、全階数での差は (51) から既知である。新たに必要なのは (54) の最初の変化が (56) の高さ以前に生じると示すことである。

このノートは紙上の論証である。第7稿の不等式と原点補間、第12稿の定理6をそれぞれ明記した箇所で用いた。新たな主張の Lean による形式検証は行っていない。第11稿の一般の (19) を証明したとは主張しない。
