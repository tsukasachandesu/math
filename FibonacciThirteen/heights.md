# 最初に法 5 の条件を満たす高さ

[第12稿](../FibonacciTwelve/README.md) §7 の (43) が初めて成立する高さを、双対距離と部分格子の共体積で評価する。どちらの方法でも、指定した座標がどの段階で現れるかが問題になる。§4 で見積もるのは非零解が初めて現れる高さである。判定に必要な高さへの上界は §7 の (56) で与えるが、その右辺が必要な大きさになることは未証明である。

以下は紙上の証明である。高さの対数は $\log_2$、添字のない $\log$ は自然対数である。

## 1　高さの異なる三つの最小値

正整数 $D$、実数 $T\ge24$ を固定し、

$$
 m=\lceil\exp T\rceil,\qquad e=\lceil T^2\exp T\rceil,\qquad
 v_i=(1-\log(i+1)/T)_+,\qquad w_i=\lceil(4n+1)v_i\rceil
 \quad(0\le i\le e)
$$

と置く。$N=(n+1)(e+1)$ とする。$f(z)=\sum_{k\ge1}z^k/F_k$ とし、$\deg_zP\le n,\ \deg_Y P\le e$ の多項式を係数ベクトルと同一視する。$H(P)=\|P\|_\infty$ とする。

$$
 K_n=\{P\in\mathbb Q^N:[z^kY^i]P(z,f(z)+Y)=0\quad(0\le i\le e,\ 0\le k<w_i)\},
 \quad r=\dim K_n,\quad \Lambda_n=K_n\cap\mathbb Z^N.
$$

$J=\lfloor n/((e+1)D^2)\rfloor$, $K_0=J-\lceil\sqrt J\rceil$ とする。$n$ は十分大きいとし、$b$ は $B=5^{b+1}$ が $(e+2)B\le K_0$ を満たす非負整数とする。特に断らない限り、その最大の $b$ を使う。

$T_bP=P(z,5^{-b}y)$、$\Gamma_b=T_bK_n\cap\mathbb Z^N$ と置く。非零の整数係数 $P$ について、$T_bP$ を 5 のべき倍して整数係数とし、少なくとも一係数が 5 進単元になるようにしたものを $U_P$ とする。この正規化は第12稿 (41) のものであり、

$$
 s_b(P)=\operatorname{ord}_{X=0}\overline{U_P}(1+X,y)
$$

とする。上線は法 5 の還元を表す。

有理部分空間 $W\subseteq K_n$ が**判定を通る**とは、$T_bW\cap\mathbb Z^N$ に、還元後に $(z-1)^B$ で割り切れない元が存在することとする。以下で $\mathrm{Bad}(W)$ は判定を通らないことを表す。通るという条件は空間を拡大しても保たれる。

$$
 \begin{aligned}
 V(H)&=\operatorname{span}_{\mathbb Q}\{P\in\Lambda_n:H(P)\le H\},\\
 H_0&=\min\{H:V(H)\ne0\},\\
 H_*&=\min\{H:V(H)\text{ が判定を通る}\},\\
 H_{\rm good}&=\min\{H(P):0\ne P\in\Lambda_n,\ s_b(P)<B\}.
 \end{aligned}
$$

最小値の対象が空なら $+\infty$ とする。$V(H)$ での条件は第12稿 (43) と同値である。第12稿 §7 が指定するのは $H=2^{n^2/(20eD^2)}$ である。

**高さの比較**　次が成り立つ。

$$
 \boxed{H_0\le H_*\le H_{\rm good}\le \tfrac52 N\,5^{be}H_* .} \tag{45}
$$

最初の二つは定義から従う。$H_*<\infty$ とし、$V(H_*)$ の基底として高さ $H_*$ 以下の整数解 $P_1,\ldots,P_d$ を選ぶ。判定を通る元 $U_0\in T_bV(H_*)\cap\mathbb Z^N$ を取り、

$$
 U_0=\sum_{\ell=1}^d a_\ell\,5^{be}T_bP_\ell
$$

と書く。各 $a_\ell$ から最も近い 5 の整数倍を引く。得られる $U$ は整数係数で還元は変わらない。各倍率は絶対値が $5/2$ 以下なので

$$
 H(U)\le\tfrac52 d\,5^{be}H_*,\qquad
 H(T_b^{-1}U)\le\tfrac52 d\,5^{be}H_*.
$$

後者には $T_b^{-1}(5^{be}T_bP_\ell)=5^{be}P_\ell$ を使う。$P=T_b^{-1}U=U(z,5^bY)$ は整数解で $U_P=U$ だから (45) が従う。飽和と丸めの対象は、特殊化前の全係数である。

## 2　双対距離による上下界

$K_n$ の定義で $f$ を $5^bf$ に置き換えた有理行列を $A_b$ とする。すなわち行 $(i,k)$ は $[z^ky^i]U(z,5^bf(z)+y)$ を読む。従って $\ker_{\mathbb Q} A_b=T_bK_n$ である。目標行を

$$
 c_{a,j}U=\sum_{0\le l\le n,\ l\equiv a\bmod B}[z^l y^j]U,
 \qquad 0\le a<B,\quad 0\le j\le e
$$

で定め、

$$
 \Delta_b=\max_{a,j}\operatorname{dist}_\infty
 \big(c_{a,j},\operatorname{row}_{\mathbb R}A_b+5\mathbb Z^N\big)
$$

とする。法 5 では $z^B-1=(z-1)^B$ だから、これらの行がすべて消えることと、還元後に $(z-1)^B$ で割り切れることが同値になる。これは第12稿 (19) に現れる元の行列と目標行とは異なる。

**距離の比較**　$\Delta_b=0$ のときは $H_*=+\infty$ である。$\Delta_b>0$ のとき

$$
 \boxed{\frac{2}{5N^2 5^{be}\Delta_b}\le H_*
 \le\frac{10N^2 5^{be}}{\Delta_b}.} \tag{46}
$$

実際、$\Gamma_b$ のうち一つでも目標行が法 5 で非零になる元の最小高さを $\mu$ とする。$c_{a,j}U$ が法 5 で非零なら、$c_{a,j}$ から行空間の元と 5 の整数倍のベクトルを引いても $U$ との内積は非零整数である。したがって $\Delta_b\ge1/(N\mu)$。逆に $\Delta_b>0$ なら [第8稿 (L1)](../FibonacciEight/lattice.md) に半径 $10N^2/\Delta_b$ と法 5 を使えば $\mu\le10N^2/\Delta_b$ を得る。ここで用いたのは [OAI の実転移定理](../lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transference.lean) である。

§1 の丸めより $\mu\le(5/2)N5^{be}H_*$。一方、最小高さ $\mu$ の元を $T_b^{-1}$ で戻せば $H_*\le5^{be}\mu$ である。この二つが (46) を与える。有限の場合、絶対定数による誤差で

$$
 \boxed{-\log_2\Delta_b=\log_2 H_*+O(be+\log N).} \tag{47}
$$

特に $T,D$ を固定し $n\to\infty$ とすると $b=O(\log n)$ なので、$e/n^2$ を掛けた後の誤差は 0 に収束する。

## 3　小さい指数に必要な極限の順序

$\phi=(1+\sqrt5)/2$、$\kappa=3/\pi^2$ とする。$e$ を固定したとき

$$
 \boxed{\liminf_{n\to\infty}\frac{-e\log_2\Delta_b}{n^2}
 \ge\frac{27\log_2\phi}{\pi^2 e}.} \tag{48}
$$

ここでは $-\log_2 0=+\infty$ とする。

実際、(45) と (47) により $H_0$ の下界で足りる。有限の下極限を与える非零整数解の列を取り、部分列上で実際の $Y$ 次数を $d$ に固定する。$w_0=4n+1$ から $1\le d\le e$ である。[第7稿の必要不等式](../FibonacciSeven/lower.md) を実次数 $d$ に適用した第12稿 (29) で、$x_0\ge4$, $x_d\le1$ を使う。$i=d$ の行の $j=0$ の寄与だけで $\lim n^{-2}\log_\phi H_0\ge9\kappa/d^2$ となる。これで (48) が従う。

従って、固定した $e$ について無限部分列を選ぶだけでは $\Delta_b\ge2^{-o(n^2/e)}$ には届かない。ここで調べる十分条件は、各正整数 $D$ について

$$
 \boxed{\liminf_{T\to\infty}\ \liminf_{n\to\infty}
              \frac{-e\log_2\Delta_b}{n^2}=0.} \tag{49}
$$

これなら $D$ に応じて $T$ を一つ固定し、内側の下極限を $1/(20D^2)$ 未満にできる。よって (47) から無限に多くの $n$ で (43) が通る。(49) は十分条件であり、指定した各 $D$ で (43) を一度ずつ通すこととの同値性を主張しない。$T$ と $n$ を同時に動かす列から (49) への推論にも、一様な評価が要る。

## 4　最初の非零解の高さ

$\eta_T=\liminf_{n\to\infty}e\log_2 H_0/n^2$ とし、

$$
 \mathcal E_T=\frac{64\log_2\phi}{\pi^2}
       \sum_{0\le i<j\le e}\frac{(v_i-v_j)^3}{(j-i)^2}
$$

と置く。非零性だけなら次の範囲に収まる。

$$
 \boxed{
 \frac{162\zeta(3)\log_2\phi}{\pi^2}
 \le\liminf_{T\to\infty} T^2\eta_T
 \le\limsup_{T\to\infty} T^2\eta_T
 \le\frac{384\zeta(3)\log_2\phi}{\pi^2}.} \tag{50}
$$

両端はそれぞれ $13.6978096\ldots$ と $32.4688820\ldots$ である。

**下界**　[次数の評価 (D1)](degree.md) を高さの上限を置かずに使う。各 $T$ で下極限を実現する部分列を取り、その実次数を $d\le e$、$h=\eta_T/(e\log_2\phi)$ とする。$d$ が有界な部分列では (48) の証明から $T^2\eta_T$ は無限大に向かう。$d\to\infty$ なら同章 §2 より

$$
 \liminf d\,h\log^2 d\ge9\kappa\cdot6\zeta(3).
$$

$d\le e$、$\log e=T+2\log T+o(1)$ より下界が従う。

**上界**　$w=\sum_i w_i$ とし、$X=2^{\alpha n^2/e}$、$d_X=\dim V(X)$ とする。第12稿 (25) を底 2 に直すと、固定した $\alpha>0,T$ について

$$
 N-d_X\le w+\frac{e}{\alpha}\mathcal E_T n+o_{T,\alpha}(n).
$$

$w/n\to4\sum_i v_i$ なので、$\alpha>e\mathcal E_T/(e+1-4\sum_i v_i)$ なら十分大きい全ての $n$ で $d_X>0$ である。第12稿 §4 の和の評価

$$
 \sum_i v_i\le \frac{\exp T}{T},\qquad
 \sum_{i<j}\frac{(v_i-v_j)^3}{(j-i)^2}
       \le \frac{6\zeta(3)+o(1)}{T^2}
$$

から上界を得る。ここでの次元評価には指定した剰余の情報が含まれていない。

[局所計算の章](local.md) (51)–(54) では、高さを外したときの像の次元と、そこから得られる高さの上界を扱う。次の §7 では、部分空間の位置も使う。

## 7　共体積の増分による最初の高さの決定

$\mathcal H(W)$ を $W$ の実線形包の中での $W\cap\mathbb Z^N$ のユークリッド共体積とし、$\mathcal H(0)=1$ とする。整数基底を行に並べた行列を $C$ とすれば $\mathcal H(W)^2=\det(CC^{\mathsf t})$ である。有理基底を単に整数化した行を使う場合は、共体積を飽和指数で割る。この指数は非零の極大小行列式の絶対値の最大公約数である。

ここで使う共体積は $T_b$ を施す前の空間のものである。$T_b$ は $\mathrm{Bad}$ の検査に使う。すべての部分空間を有理数上で取り、次を定める。

$$
 \boxed{
 \theta_{n,b}=\sup_{\substack{W\subseteq K_n\\ \mathrm{Bad}(W)}}
 \ \inf_{W\subsetneq U\subseteq K_n}
 \frac{\log_2\mathcal H(U)-\log_2\mathcal H(W)}
      {\dim U-\dim W}.} \tag{55}
$$

$\mathrm{Bad}(K_n)$ ならば内側の空の下限は $+\infty$ となり、$H_*=+\infty$ と一致する。以下では $K_n$ が判定を通るとする。従って $r\ge1$ である。

**定理8**　次の評価が成り立つ。

$$
 \boxed{\frac{2^{\theta_{n,b}}}{\sqrt N}\le H_*\le r\,2^{\theta_{n,b}}.} \tag{56}
$$

**直交射影**　$W\subsetneq U$ について $U$ の整数格子を $W^\perp$ に直交射影する。$W\cap\mathbb Z^N$ の基底は $U\cap\mathbb Z^N$ の基底に延長できる。追加した基底ベクトルの射影が射影格子の基底になるので、射影格子の共体積は $\mathcal H(U)/\mathcal H(W)$ である。従って射影した $\Lambda_n$ の非零最短長を $\rho(W)$ とすれば、

$$
 \rho(W)=\min_{\substack{W\subset U\subseteq K_n\\\dim U=\dim W+1}}
           \frac{\mathcal H(U)}{\mathcal H(W)} .
$$

実際、最短ベクトルは射影格子で原始的である。その持ち上げを $W$ に加えて右辺の等号を達成できる。

**下界**　$\mathrm{Bad}(W)$ ならば $V(H_*)$ の生成元の少なくとも一つは $W$ の外にある。その直交射影の長さは $\sqrt N H_*$ 以下である。従って (55) の内側の下限は $\log_2(\sqrt N H_*)$ 以下となる。

**上界**　$W$ を任意の判定を通らない空間とする。$k=\dim U-\dim W$ とし、上の射影格子に正規直交座標を入れる。ミンコフスキーの第一定理を立方体に使うと

$$
 \rho(W)\le\sqrt k\left(\frac{\mathcal H(U)}{\mathcal H(W)}\right)^{1/k}
$$

となる。$U$ について下限を取ると $\rho(W)\le\sqrt r\,2^{\theta_{n,b}}$ が得られる。

$W=0$ から出発し、判定を通らない間は、射影格子の最短ベクトルを一つ持ち上げて $W$ を 1 次元拡大する。最長でも $r$ 段で判定を通る。各段の持ち上げを $u_i$、グラム・シュミット直交化した列を $g_i$ とすれば、各 $g_i$ の長さは $\sqrt r\,2^{\theta_{n,b}}$ 以下である。$u_j$ から $i=j-1,\ldots,1$ の順に $u_i$ の整数倍を引き、各 $g_i$ の係数の絶対値を $1/2$ 以下にする。この操作は既に調整した $g_k$ 成分 $(k>i)$ を変えない。[Alpöge 氏らの最近平面法](../alpoge/rh-grh/lean/src/ReciprocityTheory/ReducedBases/LatticeReduction.lean#L79-L121) と同じ丸めである。調整後は

$$
 \|u_j\|_2^2\le \|g_j\|_2^2+\tfrac14\sum_{i<j}\|g_i\|_2^2
 \le r(1+(j-1)/4)\,2^{2\theta_{n,b}}\le r^2\,2^{2\theta_{n,b}} .
$$

判定を通った時点の全ベクトルはこの高さの範囲に入り、その有理線形包は変わらない。これで (56) を得る。□

(47) と (56) は次の式を与える。

$$
 \boxed{-\log_2\Delta_b=\theta_{n,b}+O(be+\log N).} \tag{57}
$$

従って $be+\log N=o(n^2/e)$ となる任意の列上で

$$
 \boxed{\frac{-e\log_2\Delta_b}{n^2}\longrightarrow0
 \quad\Longleftrightarrow\quad
 \theta_{n,b}=o(n^2/e).} \tag{58}
$$

ここでは有限な値の列を考える。$K_n$ 自体が判定を通らない無限部分列があれば、どちらも成立しない。特に (49) の二重の下極限では、固定した $T,D$ ごとに (57) の誤差が消える。

### 共体積の下側凸包から同じ量を読む

(55) で全ての $W$ を調べる代わりに、次元ごとに共体積を最小にする空間から定まる一列の部分空間を使える。$t\in\mathbb R$ とし、

$$
 F_t(W)=\log_2\mathcal H(W)-t\dim W
$$

を最小にする空間のうち、包含関係で最大のものを $W_t$ と書く。この空間は一意で、$t$ とともに拡大する。さらに

$$
 \boxed{\theta_{n,b}\le t\quad\Longleftrightarrow\quad W_t\text{ が判定を通る}.}
$$

**証明**　各次元で $\mathcal H(W)^2$ は正整数なので最小値は存在する。二つの空間 $U,W$ に対し

$$
 \mathcal H(U+W)\mathcal H(U\cap W)
 \le \mathcal H(U)\mathcal H(W).
$$

実際、共通部分の整数基底を両空間で延長する。共通部分を除いて二組のベクトルを合わせると、片方に直交する方向へ射影することで他方の体積は増えない。最後に和格子を飽和させても共体積は増えない。これが上の不等式を与える。

従って同じ $t$ における最小化空間の和と交わりも最小化空間であり、最大次元のものが全てを含む。$s<t$、$U$ が $F_s$ の、$W$ が $F_t$ の最小化空間なら

$$
 0\le F_s(U\cap W)-F_s(U)+F_t(U+W)-F_t(W)
 \le -(t-s)\big(\dim U-\dim(U\cap W)\big).
$$

よって $U\subseteq W$ である。

$W_t$ が判定を通らなければ、その全ての真の拡大で (55) の比は $t$ より大きい。等号なら最大の最小化空間の定義に反する。しかも $W_t$ を含む空間の各次元で共体積の最小値は達成されるから、(55) の内側の下限も $t$ を超える。逆に $W_t$ が判定を通れば、任意の $\mathrm{Bad}(W)$ に対し $W+W_t$ は $W$ を真に含む。共体積の不等式と $F_t(W_t)\le F_t(W\cap W_t)$ により $F_t(W+W_t)\le F_t(W)$ が得られる。従って (55) の下限は $t$ 以下である。両方向を合わせて主張を得る。□

特に [目標 (61)](quotient.md) は、指定された $T,n,b,C$ ごとに $t=Cn^2/(eT)$ でただ一つの $W_t$ が判定を通ることと同値である。通る場合は全ての不合格な $W$ に対して $U=W+W_t$ を取れる。通らない場合は $W=W_t$ 自身には所要の拡大がない。

各次元 $k$ に対し $(k,\min_{\dim W=k}\log_2\mathcal H(W))$ を取ると、$W_t$ の次元は下側凸包への傾き $t$ の支持直線が接する最大の横座標である。同じ頂点の数値でも、どの法 5 の成分が現れるかは空間の位置による。これも数値化するには、$R_B$ を $z^B-1$ で割った余りを取る写像として

$$
 d_b(W)=\dim_{\mathbb F_5}\big(R_B(T_bW\cap\mathbb Z^N)\bmod5\big)
$$

と置けばよい。$\min_W F_t(W)$ と $\min_W(F_t(W)+d_b(W)\log_2 5)$ を比較すると、両者が初めて異なる $t$ の下限が $\theta_{n,b}$ である。実際、閾値より下では最大の最小化空間が判定を通らず、閾値より上では全ての最小化空間がそれ以前の判定を通った空間を含む。加重後も最小値は次元と $d_b(W)$ ごとに存在する。閾値そのものでは同点があり得る。

## 8　判定を通らない空間のうち残る余次元

$T,D$ と $\varepsilon>0$ を固定する。(55) の内側の下限が $\varepsilon n^2/e$ を超えるために、十分大きい $n$ で判定を通らない $W$ が満たす必要のある範囲は

$$
 \boxed{(e+1-256m)B\ \le\ r-\dim W\
       <\frac{2\mathcal E_T e n}{\varepsilon}.} \tag{59}
$$

**左辺**　[局所計算](local.md) の法 5 の像の下界 $d_b(K_n)\ge(e+1-256m)B$ を使う。$T_bW\cap\mathbb Z^N$ は $\Gamma_b$ の飽和部分格子なので、その法 5 の像の次元は $\dim W$ である。$\mathrm{Bad}(W)$ ならこの像は $R_B$ の核に入る。次元定理より左辺が従う。

**右辺**　原点の条件は独立で、$r=N-\sum_i w_i$ であることが [局所計算の章 §4](local.md) で示されている。§4 の個数評価で $\alpha=3\varepsilon/4$ とする。$X=2^{\alpha n^2/e}$ と置くと、十分大きい $n$ では

$$
 r-\dim V(X)\le\frac{4\mathcal E_T e n}{3\varepsilon}+o_{T,\varepsilon}(n)
 <\frac{2\mathcal E_T e n}{\varepsilon}.
$$

従って (59) の右辺を満たさない $W$ は $V(X)$ 全体を含めない。高さ $X$ 以下の整数解で $W$ の外にあるものを一つ取り、$W$ に加えた部分空間を $U$ とする。その共体積の比は射影の長さ以下だから、(55) の比は $\log_2(\sqrt N X)<\varepsilon n^2/e$ となる。□

以上より、(49) に向けては、各 $D$ と任意の $\varepsilon>0$ に対して任意に大きい $T$ を取り、その $T$ を固定した後の無限個の $n$ で、(59) の全ての $\mathrm{Bad}(W)$ に対し (55) の内側の下限が $\varepsilon n^2/e$ 以下になることを示せばよい。これは十分条件であり、(59) の幅を求めただけではこの条件は導けない。

### 有限例の検算

[check_heights.py](check_heights.py) は、実際のフィボナッチ級数を使う一次式の 60 例を調べる。第12稿 (22) の一次元核を使い、距離が正の 54 例で (46) と (56) を検査する。さらに

$$
 P=a+(ua+vc)z^B+\big(c+(sa+tc)z^B\big)Y,\qquad a,c\in\mathbb Z
$$

という階数 2 の格子を $u,v,s,t\in\{-2,-1,0,1,2\}$、$b=0,1$ の計 1,250 例について調べる。判定を通る 1,244 例で (45)、(55) と下側凸包の一致、(56) を検査した。$H_0<H_*$ が 80 例、$H_*<H_{\rm good}$ が 4 例ある。いずれも整数・有理数演算を使い、次数や消滅条件は §1 と異なる。これらの計算から漸近的な存在は導いていない。
