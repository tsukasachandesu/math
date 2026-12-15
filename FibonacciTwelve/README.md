# フィボナッチ逆数和の双対距離に対する下界と次数の制約

2026年12月16日　研究ノート・未査読

本稿は草稿 `FibonacciTwelve.md` の収録版である。式番号を保ち、参照先と検算の案内を補った。[第11稿の固定素数での判定](fixed-prime.md)から、[第13稿の商格子の高さ評価](../FibonacciThirteen/README.md)へ続く。

[tsukasachandesu/math のマージ後の版](https://github.com/tsukasachandesu/math/tree/61a6b826aa94bc9518218c30bc9f47d88e90db4b) と[第11稿の式 (19)](fixed-prime.md) を用いる。式 (19) の全ての量化条件を満たす証明は未完である。本稿では次の範囲を証明する。

| 範囲 | 結論 |
|---|---|
| $D=1$ | $p=2,\ E=M=1$ を固定し、全ての $n=r\ge14$ で (19) が成立する。距離も厳密に求まる |
| 任意の固定した $D$ | $p=2$, $e$ 固定で、$M$ を $n$ とともに増やすことを許せば、全ての十分大きい $n=Der$ で (19) が成立する。$M/n$ の上界は $e$ を大きくしていくらでも小さくできる |
| 元の条件の必要条件 | どのような解列でも $D\to\infty$ で $\liminf (\log E(D))/D\ge 1.23368\ldots$ |
| 固定した $M$ への十分条件 | §6.5 で、変数変換後の法5の消滅次数が $n$ に比例する明示的な上限未満なら $p=5,M=1$ が使えることを示す。その上限を達成する解の存在は未証明 |

## 1　量化条件と双対距離

$F_1=F_2=1$, $F_{i+2}=F_{i+1}+F_i$, $\phi=(1+\sqrt5)/2$, $t=1/\phi$, $q=-t^2$ とする。$f(z)=\sum_{i\ge1}z^i/F_i$、$S=f(1)$、$K=\mathbb Q(\sqrt5)$ とする。添字のない $\log$ は自然対数である。

$N=(n+1)(e+1)$ とする。$x$ を $P(z,Y)=\sum_{i=0}^n\sum_{j=0}^e x_{ij}z^iY^j$ の係数列とし、

$$
 A_{a,(i,j)}=[z^a]z^i f(z)^j\quad(0\le a\le2n),\qquad
 \Lambda=\ker A\cap\mathbb Z^N,\qquad H(P)=\|x\|_\infty
$$

とする。素数 $p$ に対し $u$ は $q$ の還元の乗法位数、$W=z^u-1$ と置く。$p=2$ では $u=3$、$p=5$ では $u=1$ である。目標行を

$$
 c_{k,j,s}x=\sum_{i\equiv k\bmod u}\binom{\lfloor i/u\rfloor}{s}x_{ij}
 \quad(0\le k<u,\ 0\le j\le e,\ 0\le s<M)
$$

とする。$z^i=z^k(1+W)^{\lfloor i/u\rfloor}$ の展開から、$P\in(p,W)^M$ は全ての行で $p^{M-s}\mid c_{k,j,s}x$ と同値である。

$$
 \Delta_m(c)=\operatorname{dist}_\infty(c,\operatorname{row}_{\mathbb R} A+m\mathbb Z^N).
$$

**目標 (19)。** 任意の正整数 $D$ に対し、素数 $p$ と正整数 $E,M$ を固定し、任意に大きな正整数 $r$ について $1\le e\le E$, $n\ge Der$ とある $k,j,s$ を選んで

$$
 \Delta_m(c_{k,j,s})>m N^3 2^{-er^2},\qquad m=p^{M-s}. \tag{19}
$$

この順序では、$r$ によって $p,E,M$ を変更できない。$e$ と目標行は有限通りなので、無限部分列ではそれらも固定できる。

**基本的な評価。** $x\in\Lambda$ で $m\nmid cx$ なら

$$
 \Delta_m(c)\ge\frac{\operatorname{dist}(cx,m\mathbb Z)}{\|x\|_1}\ge\frac1{\|x\|_1}. \tag{20}
$$

実際、任意の行空間の元 $a$ と整数列 $b$ に対し、$(c-a-mb)x=cx-mbx$ を使う。逆向きには [第8稿 (L1)](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciEight/lattice.md) に $B=2^{er^2}/N$ を適用でき、(19) なら $x\in\Lambda$, $\|x\|_1\le2^{er^2}$, $m\nmid cx$ を得る。

従って、全ての $D$ に対する (19) は、次の下極限が $e,p,M$ について下限0を持つことと同値である。

$$
 \lambda(e,p,M)=\liminf_{n\to\infty}\;
 \min_{0\ne x\in\Lambda,\ P\notin(p,W)^M}
 \frac{e\log_2 H(P)}{n^2}. \tag{21}
$$

空集合での最小値は $+\infty$ とする。必要性は $n\ge Der$ による。十分性では $\lambda<1/D^2$ となる一組を取り、$r=\lfloor n/(De)\rfloor$ と置く。固定した正の余裕で $e\log_2 H(P)/n^2<1/D^2$ となる無限列上で、$er^2=n^2/(D^2e)+O_D(n)$、$\|x\|_1\le NH(P)$ と (20) を使えばよい。

## 2　$D=1$ の固定合同条件を全ての十分大きい次数で満たす構成

**定理1。** $n=r$, $e=E=M=1$, $p=2$, $k_0=n\bmod3$, $(k,j,s)=(k_0,0,0)$ とする。全ての $n\ge14$ について

$$
 \Delta_2(c_{k_0,0,0})>2[2(n+1)]^3\,2^{-n^2}.
$$

**証明。** [第9稿の長方形パデ近似 §2](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciNine/rectangular.md) の対角の場合を使う。$F_b!=\prod_{i=1}^b F_i$, $F_0!=1$, $L_n=\operatorname{lcm}(F_1,\ldots,F_n)$ とし、

$$
 C_k=(-1)^{k(k+1)/2}\frac{F_{2n-k}!}{F_{n-k}!^2F_k!},\quad
 Q=\sum_{k=0}^n C_kz^k,\quad B=[Qf]_{\le n},\quad
 P=\frac{L_n}{2}(QY-B). \tag{22}
$$

$C_k$ の絶対値はフィボナッチ二項係数 $\binom nk_F\binom{2n-k}n_F$ である。任意の素数冪の初出添字を $d$ とすると、出現する添字は $d$ の倍数全体なので、階乗の中での出現回数を数えれば二項係数の整数性が従う。

$g_j=\prod_{i=1}^j(1-q^i)$ とする。ビネの公式を使うと

$$
 t^{n^2}C_k=(-t)^k q^{k(k-1)/2}
 \frac{g_{2n-k}}{g_{n-k}^2g_k}.
$$

従って

$$
 \sum_{k=0}^n\frac{t^{n^2-k} C_k}{1-Tq^{-k}}
 =(-1)^n q^{-n(n+1)/2}
   \frac{\prod_{j=n+1}^{2n}(T-q^j)}
        {\prod_{k=0}^n(1-Tq^{-k})}.
$$

両辺に $1-Tq^{-k}$ を掛けて $T=q^k$ で比較し、無限遠で両辺とも消えることを使えばよい。$n<l\le2n$ で $T=q^l$ とすれば、$1/F_{l-k}=\sqrt5\, t^{l-k}/(1-q^{l-k})$ により $[z^l]Qf=0$。従って $\operatorname{ord}_0P(z,f(z))\ge2n+1$ である。

**法2の計算。** $v_2(F_b)$ は、$3\nmid b$ では0、$b\equiv3\pmod6$ では1、$6\mid b$ では $v_2(b)+2$ である。$n\ge6$ として $d=3\cdot2^a\le n<2d$ となる $a\ge1$ を取り $b=n-d$ と置く。すると $h=v_2(L_n)=a+2$、$1\le j\le n$ で $v_2(F_j)=h$ となるのは $j=d$ だけである。

$C_k$ の $n$ への依存を $C_k(n)$ と書く。$2^j$ の初出添字は順に $3,6,6,12,24,\ldots$ で、$d$ 以下のものは全て $d$ の約数である。$0\le k\le b$ なら

$$
 v_2(C_k(n))=1+v_2(C_k(b)).
$$

実際、初出添字 $l$ に対する床関数差
$\lfloor(2n-k)/l\rfloor-2\lfloor(n-k)/l\rfloor-\lfloor k/l\rfloor$
は $l\mid d$ の場合 $n$ を $b$ に替えても等しい。$l=2d$ では1、それより大きい初出添字では0である。$b=0$ では $C_0(0)=1$ とする。

$C_k(b)$ が奇数となるのは $k=b$、および $b\equiv1\pmod3$ のときの $k=b-1$ だけである。実際、$v=b-k\ge2$ なら $v<l\le2v$ となる初出添字 $l$ があり、分子の階乗の添字が $2v+k$ なので上の床関数差は正になる。$v=1$ なら $F_{2v+k}!$ と $F_k!$ の比は $F_{k+1}F_{k+2}$ であり、奇数となるのは $3\mid k$ の場合だけである。

$[z^l]L_n B/2$ は $k<l\le n$ に対する $C_k(n)L_n/(2F_{l-k})$ の和である。$l-k=d$ では $k\le b$ なので上の計算により各項は整数になり、奇数の寄与があるのは $l=n$ と、$n\equiv1\pmod3$ のときの $l=n-1$ に限られる。$v_2(F_{l-k})\le h-2$ の場合は偶数である。

残りは $v_2(F_{l-k})=h-1$ の場合である。$h=3$ では該当がない。$h\ge4$ では $l-k$ は $d/2$ の奇数倍なので $k\le b+d/2$ である。$k\le b$ では $C_k(n)$ が偶数である。$k=b+\delta$, $1\le\delta\le d/2$ の場合も、初出添字 $d$ での床関数差が
$\lfloor(2d+b-\delta)/d\rfloor-\lfloor(b+\delta)/d\rfloor\ge1$
なので偶数である。この場合も和への寄与は偶数となる。

$L_n Q/2$ の全係数は偶数である。結局

$$
 P\in\mathbb Z[z,Y],\qquad \overline P=z^n+\mathbf1_{n\equiv1\ (3)}z^{n-1}
       \quad\text{in }\mathbb F_2[z,Y].
$$

二項の指数は法3で異なるから、常に $c_{k_0,0,0}x$ は奇数である。

**有効な高さ評価。** $|q|=t^2$ なので

$$
 4/5<1-\sum_{i\ge1}|q|^{2i}\le g_j
 \le\exp\left(\sum_{i\ge1}|q|^i\right)=\exp(t)<2.
$$

最後の比較は例えば $t<2/3<\log 2$ による。従って $|C_k|<4\phi^{n^2-k^2}$ である。$\sum_{k\ge0}t^{k^2}\le 1/(1-t)<3$ および $F_i\ge\phi^{i-2}$ による $\sum_{i\ge1}1/F_i\le\phi^3<5$ から

$$
 \|x\|_1\le36L_n\phi^{n^2}.
$$

$1\le i\le n/2$ の添字を必要な回数だけ2倍すると、$(n/2,n]$ の添字 $j$ で $F_i\mid F_j$ となる。$F_j\le\phi^{j-1}$ より

$$
 L_n\le\prod_{n/2<j\le n} F_j
 \le\phi^{3n^2/8},\qquad
 \|x\|_1\le36\phi^{11n^2/8}<36\cdot2^{77n^2/80}.
$$

最後に $\phi^{10}=55\phi+34<128$ を使った。$n\ge25$ で

$$
 576(n+1)^3<2^{3n^2/80}
$$

が成り立つ。初期値は $(576\cdot26^3)^{80}<2^{1875}$ であり、一段ごとの右辺の比は2を超え、左辺の比は2未満である。これで (20) から $n\ge25$ での結論を得る。以下で $14\le n\le24$ も確認する。

**距離の正確な値。** $e=1$ のとき、$A$ の核は一次元である。実際、行 $n+1,\ldots,2n$ と $Y$ の一次の列 $(0,1),\ldots,(n-1,1)$ の小行列は $1/F_{l-k}$ であり、行と列の非零定数倍を除いて $1/(q^k-q^l)$ のコーシー行列である。低次の $n+1$ 行は定数部分を決める。$x_*=x/\gcd(x)$ を原始ベクトルとすると、$c_{k_0,0,0}x_*$ も奇数である。$\operatorname{row}_{\mathbb R} A=x_*^\perp$ であり、$b x_*$ は $b\in\mathbb Z^N$ にわたり全整数を走る。超平面までの最大値ノルムでの距離は内積の絶対値を $\|x_*\|_1$ で割ったものなので

$$
 \boxed{\Delta_2(c_{k_0,0,0})=1/\|x_*\|_1.} \tag{23}
$$

$14\le n\le24$ の有限部分は (22) の係数列を作り、全係数の最大公約数で割って得る。再現用の計算は[検算コード](check_twelve.py)の関数 `certificate` に記した。次表の $b$ は $2^{b-1}\le\|x_*\|_1<2^b$ となる整数である。

| $n$ | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $b$ | 180 | 206 | 233 | 266 | 295 | 333 | 363 | 400 | 437 | 483 | 520 |

表の全ての $n$ で $16(n+1)^3\cdot 2^b<2^{n^2}$ となるので (23) から主張が従う。□

逆に任意の $n$ で整数核の非零元の高さは $|C_0|\asymp\phi^{n^2}$ 以上である。実際、$C_n=\pm1$ なので $Q$ のスカラー倍が整数係数なら倍率は整数である。よって $D\ge2$ では $e=1$ による (19) は、どの素数・べきでも十分大きい $r$ で不可能である。

**一次式の指数の最適性。** $QY-B$ の最小の正の整数倍率を $d_n$ とする。全ての $n$ について

$$
 \log_\phi d_n=(3/\pi^2+o(1))n^2.
$$

実際 $d_n\mid L_n$ である。逆向きに、$\ell\ne2,5$ の初出添字を $u$ とし $2\sqrt n<u\le n$, $h=v_\ell(F_u)$ とする。$\ell\ge u-1$ なので $\ell u>2n$ であり、$j\le2n$ では $v_\ell(F_j!)=h\lfloor j/u\rfloor$。$n=au+b$, $0\le b<u$ として $k=\max(0,2b-u+1)$ と選べば $0\le k\le b$ で $v_\ell(C_k)/h=\lfloor(2b-k)/u\rfloor=0$ である。$l=u+k\le n$ かつ $l<2u$ なので $[z^l]B$ で分母に $\ell$ が現れる項は $C_k/F_u$ 一つである。従って $\ell^h\mid d_n$。小さい初出添字と追加の付値は §3 の計算と同じく対数で $O(n\log(2n))$ に収まる。従って $\log_\phi d_n=\log_\phi L_n+O(n\log(2n))$ であり、Guy–Matiyasevich の最小公倍数の漸近式を使えばよい。原始ベクトルは符号を除いて $d_n(QY-B)$ の係数列なので、(23) について

$$
 \lim_{n\to\infty}\frac{-\log_2\Delta_2(c_{k_0,0,0})}{n^2}
 =(1+3/\pi^2)\log_2\phi=0.90526615\ldots .
$$

## 3　像格子の共体積と短い解の次元

この節は [第7稿の個数評価の適用](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciSeven/bridge.md) に関連する。次数を一様に扱うため、必要な数え上げを記す。

$e$ を固定し、非負整数 $w_i=O_e(n)$（$0\le i\le e$）を選ぶ。$w_0\ge2n+1$ とする。$b=\sum_i w_i$、$X>1$ として

$$
 [z^kY^i]P(z,f(z)+Y)=0\quad(0\le k<w_i),\qquad H(P)\le X \tag{24}
$$

を満たす全整数解の張る有理線形空間を $V$ とし、$d=\dim V$ とする。$\log_\phi X\asymp_e n^2$ と仮定する。

**補題2。** 次の評価が成り立つ。

$$
 (N-d)\log_\phi X\le
 b\log_\phi X+\frac{1}{\pi^2}\sum_{i<j}
       \frac{(w_i-w_j)_+^3}{(j-i)^2}+o_e(n^3). \tag{25}
$$

ここで $x_+=\max(x,0)$ である。

**証明。** $z$ 次数を $\max(n,\max_i w_i-1)$ まで拡大した整数入力に対して (24) の左辺を並べた像格子を $\Gamma\subset\mathbb Q^b$ とする。各出力行 $(i,k)$ に対応する入力単項式 $z^kY^i$ だけを取ると、対角が1の三角行列になる。列の成分は $O_e(1)$ である。よって $\Gamma$ は階数 $b$ で、ユークリッド距離による被覆半径は高々 $O_e(b^{3/2})$ である。三角行列の他の成分には分母があるので、$\Gamma$ が標準格子を含むという仮定は置かない。

まず、共体積の逆数の対数を評価する。非零の $b$ 次小行列式全体の有理数としての最大公約数の絶対値が共体積である。これは分母を払ってスミス標準形を使えば分かる。素数 $\ell\ne2,5$ に対し初出添字を $u$、$h_\ell=v_\ell(F_u)$ とする。$u$ が大きいとき、必要な切断次数 $V_0=O_e(n)$ まで

$$
 f=f_0+z^u U/F_u,\qquad f_0,U\in\mathbb Z_\ell[[z]],\quad U(0)=1
$$

と書ける。実際 $u>4(e+1)\sqrt{V_0}$ なら $u\mid \ell\pm1$ と $v_\ell(F_{mu})=h_\ell+v_\ell(m)$ から従う。ここでは $V_0$ を $\max(n+1,\max_i w_i)$ に取る。

各 $i$ の出力に $U^i$ を掛けると、切断行列は単三角である。入力を $P(z,f_0+UY)$ に変える操作も $z^{V_0}$ を法として整数環上可逆である。従って平行移動 $Y\mapsto Y+z^u/F_u$ を調べればよい。$l=k+iu$ ごとに行を分けると、

$$
 I_l=\{i:0\le i\le e,\ 0\le l-iu<w_i\},\quad
 J_l=\{j:0\le j\le e,\ 0\le l-ju<V_0\}
$$

が行と列の添字になり、成分は $\binom ji F_u^{i-j}$ である。$I_l\subseteq J_l$ であり、零でない全階数の小行列式は各ブロックで $|I_l|$ 列を使う。分母の最大指数は、$J_l$ の大きい方から $|I_l|$ 列を使った場合の添字和と $I_l$ の添字和の差に $h_\ell$ を掛けた値以下である。$J_l$ は連続した整数区間なので、その差は $i\in I_l$, $j\in J_l\setminus I_l$, $i<j$ の対の個数である。$l$ で足せば分母の指数は

$$
 h_\ell\sum_{i<j}(w_i-w_j-(j-i)u)_+
$$

以下になる。

初出添字 $u$ ごとの $\sum h_\ell\log_\phi\ell$ は $\varphi(u)+O(\log(2u))$ である。これはビネの公式にメビウス反転を用い、初出後の付値の増加分を除くと得られる。実際、初出後に反転和へ残るのは $u$ が初出添字と同じ素数の正のべきの積になる場合で、寄与は各素数につき $\log_\phi\ell$ である。2と5の寄与も付値公式で処理できる。小さい $u=O_e(\sqrt n)$ の素数については、初出部分の対数の和が $O_e(n)$、追加付値の総和は $V_0!$ を使い $O_e(n\log n)$ である。各成分で $e$ 回、行列式で $b$ 回まで用いても $o_e(n^3)$ である。

$\sum_{u\le x}\varphi(u)=3x^2/\pi^2+O(x\log(2x))$ を積分すると、固定した $j-i>0$ と $L=O_e(n)$, $L\ge0$ について

$$
 \sum_{u\ge1}\varphi(u)(L-(j-i)u)_+
 =\frac{L^3}{\pi^2(j-i)^2}+O_e(n^2\log(2n)).
$$

よって $-\log_\phi\operatorname{covol}(\Gamma)$ は (25) の三乗和の項と $o_e(n^3)$ の和以下になる。

元の $N$ 座標を $0,\ldots,\lfloor X\rfloor$ で走らせる。出力の各成分は $O_e(n X)$ である。各像格子点に基本領域としてボロノイ領域を付けると、被覆半径の評価から出力の個数は $(O_e(n^2 X))^b/\operatorname{covol}(\Gamma)$ 以下である。最も多くの入力を持つ一つの出力について、その入力の一つを他の全てから引くと (24) の相異なる解になる。一方、$V$ は $d$ 個の座標への射影で単射になるので、そのような解は $(2\lfloor X\rfloor+1)^d$ 個以下である。両方を比べると (25) が従う。□

## 4　任意の $D$ で証明できる距離の下界

**定理3。** 任意の正整数 $D$、素数 $p$、$0<\varepsilon<1$ を固定する。十分大きい整数 $e$ を固定すれば、全ての十分大きい $r$ に対し、$n=Der$,

$$
 M_n=\lceil\varepsilon n/u\rceil
$$

で式 (19) が成立する。ここで $E=e$ でよい。違いは $M_n$ が $r$ に依存する一点である。実際、対応する目標行は整数解に対して法 $p$ ですでに非零となる。

**証明。** 大きい実数 $T$ を取り、$e=\lceil T^2\exp T\rceil$, $0<\theta<1$ として

$$
 v_i=(1-\log(i+1)/T)_+,\quad w_i=\lceil(2n+1)v_i\rceil,\quad
 X=2^{\theta er^2}
$$

と置く。単調性と積分比較から $\sum v_i\le\exp(T)/T$ である。また

$$
 \sum_{i<j}\frac{(v_i-v_j)^3}{(j-i)^2}
 \le \frac{6\zeta(3)+o(1)}{T^2}\qquad(T\to\infty).
$$

実際、$x=i+1\le\exp T$, $k=j-i$ として差を $\log(1+k/x)/T$ で抑える。$g(y)=\log^3(1+y)/y^2$ に対し

$$
 \sum_{k\ge1}\frac{\log^3(1+k/x)}{k^2}
 =\frac{1}{x}\left(\int_0^\infty g(y)\,dy+o(1)\right).
$$

これはリーマン和で、無限遠では単調減少する可積分関数なので尾部も制御できる。$1+y=\exp t$ として $\exp t/(\exp t-1)^2=\sum_{k\ge1}k\exp(-kt)$ を使えば積分は $6\zeta(3)$ である。$x$ についての調和和を取ればよい。

補題2を用いると、$T$ を固定してから $r\to\infty$ としたとき

$$
 \limsup_{r\to\infty}\frac{N-d}{N}
 \le\frac{2}{T^3}+
 \left(\frac{48\zeta(3)\log_2\phi}{\pi^2\theta}+o_{T\to\infty}(1)\right)
 \frac{D^2}{T^2}. \tag{26}
$$

右辺を $\varepsilon/2$ 未満にできる。$V\cap\mathbb Z^N$ は飽和した部分格子なので、その法 $p$ の像は次元 $d$ を持つ。一方、$\mathbb F_p[z,Y]$ で全 $Y$ 係数が $W^{M_n}$ で割れる部分空間の余次元は $(e+1)\min(uM_n,n+1)$ である。これは $(N-d)$ より大きい。従ってある $y\in V\cap\mathbb Z^N$ と $s<M_n$ を含む一つの目標行 $c$ に対し $p\nmid cy$ となる。

$V$ の基底を (24) の解 $b_1,\ldots,b_d$ から選び、$y=\sum_i a_i b_i$ と書く。各 $a_i$ に最も近い $p$ の整数倍を引き、その新しい線形結合を $x$ とする。$x$ は整数ベクトルで、$x\equiv y\pmod p$, $Ax=0$, $\|x\|_1\le pNdX/2$ である。従って任意の $m=p^{M_n-s}$ で

$$
 \Delta_m(c)\ge\frac{2}{pN^2 X}>mN^3\,2^{-er^2}. \tag{27}
$$

最後は $(1-\theta)er^2$ が $M_n\log_2 p+O(\log n)$ を超えるからである。□

**量化上の注意。** (26) の左辺の次元を用いた議論だけでは、固定した $M$ についてこの手法が要求する $N-d<(e+1)uM$ は得られない。実際 $V\subseteq\ker A$ であり、§2 のコーシー行列から $\operatorname{rank}A=2n+1$ である。従って $N-d\ge2n+1$ で、固定した $e,u,M$ なら上記の次元の十分条件はやがて偽になる。これは (19) が偽という主張ではない。次元のみに依存するこの証明には限界がある。

## 5　必要な $Y$ 次数の指数的増大

**定理4。** $D\to\infty$ の任意の列で (19) が元の量化条件のもとで成立しているとする。このとき

$$
 \boxed{\liminf_{D\to\infty}\frac{\log E(D)}{D}
 \ge\sqrt{\frac{18\zeta(3)}{\pi^2}\log_2\phi}
 =1.233685\ldots .} \tag{28}
$$

この結論は、各 $D$ について $r$ の無限列上で短い非零解が取れるだけでも成り立つ。

**証明。** $D$ を一つ固定し、(19) と §1 の転移で $P$ を取る。部分列で次数上限 $e$、実際の $Y$ 次数 $d$ を固定できる。$d\ge1$ である。さらに部分列を取って

$$
 h=\lim\frac{\log_\phi H(P)}{n^2}\le\frac{\log_\phi 2}{D^2e},\quad
 x_i=\lim\frac{\operatorname{ord}_0[Y^i]P(z,f(z)+Y)}{n}\quad(0\le i\le d)
$$

と置く。ここでは $d$ は §3 の空間の次元とは別の記号である。$\kappa=3/\pi^2$ とする。[第7稿 lower.md §1](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciSeven/lower.md) の実次数 $d$ を用いた不等式は

$$
 \begin{aligned}
 &x_0\ge2,\quad x_d\le1,\quad x_i\ge0,\quad\sum_{i=0}^d x_i\le d+1,\\
 &\kappa\left(\sum_{j<i}\frac{(x_j-x_i)_+^2}{(i-j)^2}
    -\sum_{j>i}\frac{(x_i-x_j)_+^2}{(j-i)^2}\right)+b_i\le h,
 \qquad b_i=\frac{(x_i-1)_+^2}{d-i}\ (i<d),\quad b_d=0 .
 \end{aligned} \tag{29}
$$

ここで必要なのは整数係数と原点の条件だけである。第7稿のこの評価は、$q$ による $d+1$ 行の移動の行列式で次数の総和を抑え、初出添字ごとの二項係数の小行列式で有限素点の寄与を、極を払った最大値原理で $b_i$ を与えるものである。

(29) の最後の行で $i=d$ を使うと $h\ge\kappa/d^2$。従って $D\to\infty$ では $d\to\infty$ である。全行の和、次に $i\ge1$ の和を使うと

$$
 \sum_{i<d}(x_i-1)_+^2\le d(d+1)h,\qquad
 \kappa\sum_{j=1}^d\frac{(x_0-x_j)_+^2}{j^2}\le dh.
$$

$dh\to0$ なので、最初の固定個数の $x_j$ は全て $2-o(1)$ 以上となり、全体では $\sum_i(x_i-1)_+=o(d)$ となる。

(29) の各行に $\log(i+1)$ を掛けて足すと、$L=d+2$ として

$$
 (d+1)h\log L\ge\kappa\sum_{0\le i<j\le d}
 \frac{\log((j+1)/(i+1))}{(j-i)^2}(x_i-x_j)_+^2 .
$$

この和の対数スケールでの下界を求める。$1\le s<L$ で $X(s)=x_{\lfloor s\rfloor-1}$ とする。$1+\eta<B$ を満たす $\eta>0, B>1$ と大きい $A>1/\eta+2$ を固定する。右辺の和から $\kappa$ を除いたものは、少なくとも

$$
 (1-O_\eta(A^{-1}))\int_{1+\eta}^{B}\frac{\log R}{(R-1)^2}
 \int_A^{L/R}(X(s)-X(Rs))_+^2\frac{ds}{s}\,dR
$$

である。実際、$t=Rs$ とすると積分核は $\log(t/s)/(t-s)^2$ である。$s\in[i+1,i+2)$, $t\in[j+1,j+2)$ で $t-s\ge\eta s$、$s\ge A$ なので、核の左端での値との相対誤差は $O_\eta(A^{-1})$ である。各単位正方形のうち対象となる部分の面積は高々1で、対角の正方形は現れない。

また一様に

$$
 \int_A^{L/R}(X(s)-X(Rs))\frac{ds}{s}
 =\int_A^{AR}X(s)\frac{ds}{s}-\int_{L/R}^{L}X(s)\frac{ds}{s}
 \ge \log R-o(1).
$$

最初の積分には固定個数の成分しか使わず、最後の積分における1からの超過は $B\sum_i(x_i-1)_+/L=o(1)$ である。コーシー・シュワルツの不等式から二乗の積分は $(\log R-o(1))^2/\log L$ 以上である。まず $d\to\infty$、次に $A\to\infty$, $\eta\downarrow0$, $B\to\infty$ として

$$
 \liminf d h (\log d)^2\ge
 \kappa\int_1^\infty\frac{\log^3 R}{(R-1)^2}\,dR
 =6\kappa\zeta(3).
$$

$d\le e\le E(D)$ および $dh\le(\log_\phi 2)/D^2$ から (28) が従う。□

### パデ近似の積を足し合わせる構成の制約

$U_k(z,Y)$ を §2 の $QY-B$ の次数 $k$ のものとする。各積で $\sum_{i=1}^e k_i=n$、$0\le k_i\le Cn/e$ とし、$\prod_i U_{k_i}$ の任意の有理線形結合を整数化して得た非零の $P$ を考える。ここで $C\ge1$ は固定とする。係数の相殺や全係数の最大公約数による割り算を許す。$[Y^j]P(z,f+Y)$ の各項は少なくとも $2(n-Cjn/e)+e-j$ 次未満で消える。

$s=\lfloor e/(3C)\rfloor+1$, $N_0=d+1$ とする。$\mu_l=\sum_{i<l}x_i/l$ について $\mu_{N_0}\le1$ なので $N_0>s$ であり、$\mu_s\ge2-C(s-1)/e\ge5/3$ である。(29) の $i\ge s$ の行を足すと

$$
 \sum_{j<s\le i<N_0}\frac{(x_j-x_i)_+^2}{(i-j)^2}
 \le (N_0-s)h/\kappa .
$$

$\mu_s-\mu_{N_0}=\sum_{j<s\le i<N_0}(x_j-x_i)/(sN_0)$ と
$\sum_{j<s\le i<N_0}(i-j)^2\le s(N_0-s)N_0^2/3$ を使えば

$$
 (2/3)^2\le(\mu_s-\mu_{N_0})^2\le (N_0-s)^2h/(3\kappa s).
$$

従って $e h\ge4\kappa/(9C)$ である。$C$ が固定されたこの形の積和で (20) に必要な小さい高さを全ての $D$ について実現することはできない。これは一般の整数核に対する制約ではない。

## 6　二つの半径での評価と法 5 の消滅次数

この節では第11稿 (19) の $p=5$, $M=1$ の場合を扱う。$K=\mathbb Q(\sqrt5)$, $\phi=(1+\sqrt5)/2$, $t=1/\phi$, $q=-t^2$, $f(z)=\sum_{k\ge1}z^k/F_k$ とする。$H(P)$ は整数係数の絶対値の最大値とする。

**定理5。** 正整数 $D,e$ を固定する。$n$ に応じて

$$
 J=\left\lfloor\frac{n}{(e+1)D^2}\right\rfloor,\qquad
 K_0=J-\lceil\sqrt J\rceil,\qquad
 n'=2n,\qquad r=\left\lfloor\frac{2n}{De}\right\rfloor
 \tag{30}
$$

と置く。$P\in\mathbb Z[z,Y]$ で

$$
 \begin{gathered}
 \deg_z P\le n,\qquad \deg_Y P\le e,\qquad
 \operatorname{ord}_0 P(z,f(z))\ge4n+1,\qquad
 e\log_2 H(P)\le\frac{n^2}{10D^2},\\
 s=\operatorname{ord}_{z=1}(P\bmod 5)
    <\frac{K_0}{40e\log_5 K_0}
 \end{gathered}
 \tag{31}
$$

を満たすものがあれば、十分大きい $n$ で、次数上限 $(n',e)$ と (30) の $r$ に対する第11稿 (19) が $p=5$, $M=1$ で成立する。ここで $s$ は $P(1+X,Y)$ の $X^s$ 係数が $\mathbb F_5[Y]$ で非零になる最小の指数であり、還元が零多項式のときは $+\infty$ とする。

従って各 $D$ に対し $e$ を固定でき、無限に多くの $n$ で (31) が満たされれば (19) の量化を満たす。$s$ の許容範囲は $n/\log n$ に比例して広がる。以下の証明はこの範囲への帰着であり、(31) を満たす整数解の存在は仮定している。

### 6.1　対数級数を代入した後の係数からの復元

$K_5=\mathbb Q_5(\sqrt5)$, $\pi=\sqrt5$, $v(5)=1$, $|a|_5=5^{-v(a)}$ とし、$\mathcal O$ をその整数環とする。付値群は $\frac12\mathbb Z$、極大イデアルは $\pi\mathcal O$ である。$L(u)=\log(1-u)$ と置く。$G\in\mathcal O[[u]][V]$, $\deg_VG\le e$ とし、

$$
 H(u)=G(u,L(u)),\qquad
 \rho=\frac{4e\log_5 K_0}{K_0},\qquad
 \left\|\sum a_k u^k\right\|_\eta=\sup_k |a_k|_5\,5^{-\eta k}
$$

と定める。以下の級数では $\eta>0$ のとき重みを掛けた係数の絶対値は零に収束する。このノルムは積について乗法的である。各因子で最大値を取る最小の指数を選ぶと、その和の指数では対応する積だけが最大値を取るからである。

**補題。** $K_0$ が $e$ に応じて十分大きいとする。$5\rho m<1/2$, $0\le j\le e$ ならば $G$ によらない $\alpha_a\in\mathcal O$ が存在して

$$
 [u^mV^j]G\equiv
 \sum_{a=0}^{K_0-1}\alpha_a [u^a]H\pmod{\pi\mathcal O}.
 \tag{32}
$$

右辺の各項が整であることは要求しない。和と左辺との差が $\pi\mathcal O$ に入るという主張である。

**証明。** まず $a<K_0$ の全ての $[u^a]H$ が $\pi\mathcal O$ に入るとする。$k\ge1$ ならば $|[u^k]H|_5\le k^e$ である。実際、$L$ の $l$ 次係数の絶対値は $5^{v(l)}\le l$ で、積に現れる正の指数は全て $k$ 以下である。$k\ge K_0$ では $(\log_5 k)/k$ の単調性から

$$
 k^e5^{-\rho k}\le k^{-3e}.
$$

従って $\|H\|_\rho\le5^{-1/2}$ となる。一方、

$$
 \|L\|_\rho=\max_{b\ge0} 5^{b-\rho 5^b},\qquad
 \|L\|_{5\rho}=\|L\|_\rho/5.
 \tag{33}
$$

最初の等号は付値が等しい正整数のうち最小のものを取った結果である。$\rho\to0$ で最大値は無限大に向かい、十分小さい $\rho$ では $b=0$ を除いてよいので後の等号も成立する。

$G=\sum_j G_jV^j$ として

$$
 G-H=(V-L)B,\qquad B=\sum_{j=0}^{e-1}B_j V^j
$$

と割り算する。$B_j$ は $G_i$ と $L$ の冪の積の有限和なので、両半径でノルムが有限である。$G_0-H=-LB_0$ および $G_j=B_{j-1}-LB_j$ から、乗法性と $\|G_j\|_\rho\le1$ により順に

$$
 \|B_j\|_\rho\le\|L\|_\rho^{-1}\qquad(0\le j<e)
$$

を得る。半径を小さくすると $\|B_j\|_{5\rho}\le\|B_j\|_\rho$ である。従って十分大きな $K_0$ で $\|L\|_\rho^{-1}\le5^{-1/2}$ となり、(33) より $\|LB_j\|_{5\rho}\le1/5$ となり、$G=H+(V-L)B$ に戻せば全ての $j$ で $\|G_j\|_{5\rho}\le5^{-1/2}$ である。よって $5\rho m<1/2$ なら $|[u^m]G_j|_5<1$ となる。

最後にこの含意を合同式に直す。$u^{K_0}$ で切った $G$ の係数を長さ $d=K_0(e+1)$ の列 $x$ とし、$H$ の先頭 $K_0$ 個の係数を与える行列を $U$、左辺の係数を取り出す行を $c$ とする。標準行と $U/\pi$ の行で生成される $\mathcal O$ 格子の双対は

$$
 \{x\in\mathcal O^d\mid Ux\in\pi\mathcal O^{K_0}\}.
$$

示した含意により $c/\pi$ はこの双対上で整値を取る。格子の基底と双対基底を使えば二重双対は元の格子である。従って $c$ は $U$ の行の $\mathcal O$ 線形結合と $\pi\mathcal O^d$ の元との和であり、(32) を得る。□

### 6.2　フィボナッチ数の母関数と有限個の移動

第7稿 [origin.md §2](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciSeven/origin.md) の分解を、余項の還元まで記しておく。$q-1=-\pi t$ なので $\xi=\log q$ の付値は $1/2$ であり、$C=\pi/\xi$ は単元である。ビネの公式と指数級数より

$$
 f(z)=C\log(1-tz)+R(z),\qquad R(z)\in\pi\mathcal O[[z]].
 \tag{34}
$$

実際、$(\exp(\xi X)-1)/(\xi X)$ の $i$ 次係数の付値は $v((i+1)!)\le i/4$ から $i/4$ 以上であり、定数項は 1 なので逆級数にも同じ評価が成り立つ。従って $\pi X/(1-\exp(\xi X))=-C+\sum_{i\ge1}a_i X^i$ で $v(a_i)\ge i/4$ である。各正整数 $k$ を代入し $t^k/k$ を掛けると $1/F_k$ となる。定数項以外の寄与は $t^k\sum_{i\ge1}a_i k^{i-1}\in\pi\mathcal O$ なので (34) が従う。

以下の移動と分母を用いる。

$$
 T_i(z)=f(z)-f(q^iz)=\pi\sum_{l=0}^{i-1}\frac{tq^lz}{1-tq^lz},\qquad
 D_i(z)=\prod_{l=0}^{i-1}(1-tq^lz)\qquad(i\ge0).
$$

等号は $1/F_k=\pi t^k/(1-q^k)$ から従う。$A_0=\phi-z$, $B_0=z/A_0$, $x_i=q^i-1$ とし、

$$
 G(u,V)=P\big(z+A_0u,\ Y+CV+R(z+A_0u)-R(z)\big),\qquad
 h_a=[u^a]G(u,L(u))
$$

と置く。各 $z,Y$ 係数について補題を適用できる。$1-t(z+A_0u)=(1-tz)(1-u)$ より

$$
 \sum_{k\ge0} h_k B_0^k x_i^k=P(q^iz,Y-T_i(z)).
 \tag{35}
$$

これは $z$ の形式級数として成り立つ。$B_0$ の定数項は零である。

(31) より $5\rho s<1/2$ なので、(32) で $m=s$, $j=0$ を選ぶ。(34) と合わせると

$$
 \sum_{a<K_0}\alpha_a h_a\equiv
 A_0^s\partial_z^{[s]}P(z,Y)\pmod\pi,\qquad
 \partial_z^{[s]}P(z,Y)=[X^s]P(z+X,Y).
 \tag{36}
$$

この合同を第7稿 [bridge.md §3](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciSeven/bridge.md) の補間で多項式に移す。相異なる節点 $x_0,\ldots,x_{J-1}$ に対し、ラグランジュ補間の $i$ 番目の基底多項式の $X^a$ 係数を $l_{a,i}$ とする。$k<J$ では $\sum_i l_{a,i}x_i^k=\mathbf1_{a=k}$ である。$k\ge J$ ではこの和は $X^k$ を $\prod_i(X-x_i)$ で割った余りの $X^a$ 係数であり、節点に関する次数 $k-a$ の整数係数斉次式である。これは首一式による除法で $X$ と各 $x_i$ の合計次数が保たれることから分かる。$v(x_i)\ge1/2$ だから

$$
 v\left(\sum_i l_{a,i}x_i^k\right)\ge(k-a)/2\qquad(k\ge J).
$$

(35) に $l_{a,i}$ を掛けて $i$ で足し、$B_0^{-a}$ を掛ける。$k\ge J$, $a<K_0$ から来る項では $B_0^{k-a}$ は整係数、$h_k$ の各係数の絶対値は $k^e$ 以下である。従って誤差の係数の付値は少なくとも $(k-a)/2-e\log_5 k\ge\sqrt k/2-e\log_5 k\ge1$ である。ここで $k-J+\sqrt J\ge\sqrt k$ を使い、$n$ を十分大きく取った。よって

$$
 \begin{aligned}
 Q(z,Y)&=z^{K_0}D_J(z)^e
    \sum_{a<K_0,\ i<J}\alpha_a l_{a,i}B_0^{-a}
           P(q^iz,Y-T_i(z)),\\
 Q(z,Y)&\equiv z^{K_0}D_J(z)^e A_0^s\partial_z^{[s]}P(z,Y)
               \pmod\pi .
 \end{aligned}
 \tag{37}
$$

$z^{K_0}B_0^{-a}=z^{K_0-a}A_0^a$ は多項式で、$D_J$ は全ての分母を払う。このため $Q$ は多項式であり、形式級数での合同 (37) から全係数が $\mathcal O$ に入る。$z$ 次数は $n+eJ+K_0\le2n$、$Y$ 次数は $e$ 以下である。$\bar q=1$, $\bar t=2$, $\bar\phi=3$ なので $D_J(1)$ と $A_0(1)$ は単元である。従って $s$ の定義から $Q(1,Y)\not\equiv0\pmod\pi$ となる。

### 6.3　整数係数への降下と高さ

(37) の和で $\alpha_a l_{a,i}$ を除いた多項式を

$$
 V_{a,i}=z^{K_0-a}A_0^a D_J^e P(q^iz,Y-T_i(z))
          \in\mathbb Z[\phi][z,Y]
$$

と置く。$Y=f(z)$ とすると $P(q^iz,f(q^iz))$ が現れるので、各 $V_{a,i}$ はこの代入後に原点で $4n+1$ 次以上消える。$V_{a,i}$ を基底 $1,\phi$ で二つの整数係数多項式に分けると、$f$ が有理係数なので各成分にもこの消滅が成り立つ。

これらの成分の有理線形包を $W\subset\mathbb Q^{N_c}$, $N_c=(2n+1)(e+1)$ とする。$W\cap\mathbb Z^{N_c}$ は飽和している。すなわち整数ベクトルの正整数倍がこの格子に入れば元のベクトルも入る。従って単因子標準形により格子の基底を $\mathbb Z^{N_c}$ の基底に拡張できる。$Q$ は $W$ の $K_5$ 上の線形包に属し、係数は全て整なので、その格子基底の $\mathcal O$ 線形結合である。$Q(1,Y)$ の還元が非零だから、ある格子基底元 $R_0$ は $R_0(1,Y)\not\equiv0\pmod5$ を満たす。ここで $\pi\mathcal O\cap\mathbb Z=5\mathbb Z$ を使った。

もとの整数成分から $W$ の有理基底 $W_l$ を選び、$R_0=\sum_l b_l W_l$ と書く。

$$
 R_* = R_0-5\sum_l \lfloor b_l/5\rfloor W_l.
$$

$R_*$ は整数係数であり、$R_0$ の還元を保ち、各 $W_l$ の倍率は $0$ 以上 $5$ 未満となる。以下 $\|\cdot\|_1$ は係数絶対値の和を表す。両実埋め込みで $|tq^l|\le\phi^{2l+1}$ なので

$$
 \|D_J\|_1\le 2^J\phi^{J^2},\qquad
 \|D_J T_i\|_1\le\sqrt5 J\,2^J\phi^{J^2}.
$$

後の式は和の各項で一因子を $tq^lz$ に置き換えることで従う。$D_J^e(Y-T_i)^j=D_J^{e-j}(D_J Y-D_J T_i)^j$、$|q^i|^n\le\phi^{2Jn}$ および $\|A_0^a\|_1\le(1+\phi)^{K_0}$ を用いる。二つの実埋め込みから $1,\phi$ 成分への変換は固定行列であり、$W_l$ の個数は $N_c$ 以下なので

$$
 \begin{aligned}
 \log_2\|R_*\|_1
 &\le\log_2 H(P)+(2Jn+eJ^2)\log_2\phi+O_e(J+\log n)\\
 &\le\left(\frac1{10}+2+1+o(1)\right)
          \frac{n^2}{eD^2}.
 \end{aligned}
 \tag{38}
$$

$D,e$ は固定で $er^2=(4+o(1))n^2/(eD^2)$ だから、十分大きい $n$ で $\|R_*\|_1<2^{er^2}/(5N_c^3)$ となる。

最後に $A_{m,(i,j)}=[z^m]z^if(z)^j$ を $0\le m\le4n$, $0\le i\le2n$, $0\le j\le e$ で取る。$p=5$ のとき第11稿 §10 で用いる $u$ は $\bar q$ の乗法位数であり、$u=1$ である。従って $c_{0,j,0}$ は $Y^j$ の係数を $z=1$ で評価する行である。$R_*$ の係数ベクトル $x$ は $Ax=0$ を満たし、ある $j$ で $5\nmid c_{0,j,0}\cdot x$ となる。従って任意の $y\in\operatorname{row}_{\mathbb R}A+5\mathbb Z^{N_c}$ に対し $(c_{0,j,0}-y)\cdot x$ は非零整数である。ゆえに

$$
 \operatorname{dist}_\infty(c_{0,j,0},\operatorname{row}_{\mathbb R}A+5\mathbb Z^{N_c})
 \ge\|R_*\|_1^{-1}>5N_c^3\,2^{-er^2}.
 \tag{39}
$$

$n'\ge Der$ であり、これで命題が示された。□

### 6.4　補題で復元できる次数の限界

(32) のように任意の整係数 $G$ に共通する復元では、$K_0/\log K_0$ の対数を一律に取り除けない。実際、正整数 $b$ に対し $N=5^b$, $K_0=4bN$, $w=1-(1-u)^N$ と置き、

$$
 A_*(X)=\frac{X}{\log(1-X)},\qquad
 G(u,V)=w-V\big(N A_*(w)\bmod u^{K_0}\big)
 \tag{40}
$$

とする。括弧は $K_0$ 次未満への切断である。$v_5(j+1)\le j/4$ より、$\log(1-X)/X$ の逆級数の再帰式から $v([X^j]A_*)\ge-j/4$ を得る。$w\equiv u^N\pmod5$ なので $\eta=1/(4N)$ では $\|w\|_\eta\le5^{-1/4}$ であり、$v([u^k]N A_*(w))\ge b-k/(4N)$ となる。この評価は各係数が有限和であることから従う。よって (40) は整係数である。

一方、$\log(1-w)=N L(u)$ なので $G(u,L(u))\equiv0\pmod{u^{K_0}}$ であるが、$[u^N V^0]G$ は単元である。$N\sim K_0/(4\log_5 K_0)$ だから、補題の次数の上限は固定 $e$ の下で定数倍を除き最良である。この例は (32) の限界を示す。原点の消滅と高さも課した (31) の整数解の存在については結論を与えない。


### 6.5　変数を拡大して、消滅次数の許容範囲を線形にする

[第7稿 bridge.md §3](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciSeven/bridge.md) の変数変換を使う。ここでは $u$ の正次数も取り出し、$Y$ の最高次係数に関する仮定を置かず、直接 (19) を得る。

**定理6。** (30) と (31) の第一行を仮定し、$P\ne0$ とする。非負整数 $b$ を

$$
 B=5^{b+1},\qquad (e+2)B\le K_0
$$

の範囲で選ぶ。$P_j(z)=[Y^j]P(z,Y)$ とし、$v_G$ は多項式の係数の5進付値の最小値とする。$v_G(0)=+\infty$ とする。

$$
 \mu_b=\min_{0\le j\le e}(v_G(P_j)-bj),\quad
 U(z,y)=5^{-\mu_b}P(z,5^{-b}y),\quad
 s_b=\operatorname{ord}_{z=1}(\bar U).
$$

$U$ の全係数は整数で、少なくとも一つが5進単元である。次の条件で定理5と同じ結論が得られる。

$$
 \boxed{s_b<B.} \tag{41}
$$

最大の $b$ を取れば $K_0/(5(e+2))<B\le K_0/(e+2)$ である。従って $D,e$ を固定すれば許される消滅次数は $n$ に比例する。ここで還元するのは、係数を次数ごとに変えた $U$ である。

**証明。** $\Psi=5^bL$,

$$
 \rho_0=\frac1{4B},\qquad
 \rho=\frac{1-1/(4(e+2))}{B}
$$

とする。級数に対し $v_\eta=-\log_5\|\cdot\|_\eta$ を使う。$V$ の次数には重みを与えず、係数多項式の全ての係数で最小値を取る。零級数では $v_\eta(0)=+\infty$ とする。非零の級数でこの値を実現する最小の $u$ 次数を $\ell_\eta$ とする。$v_\eta$ と $\ell_\eta$ はともに積について加法的である。実際、最小の $u$ 次数の和の位置で、最小値を与える二つの係数多項式の積の還元は、各係数多項式を規格化した後で非零である。

項 $u^k$ について $b-v(k)+\eta k$ を最小化するには $k=5^a$ のみを比べればよい。隣り合う値の差は $-1+4\eta 5^a$ である。従って

$$
 v_{\rho_0}(\Psi)=-3/4,\quad
 v_\rho(\Psi)=-1/(4(e+2)),\quad
 \ell_\rho(V-\Psi)=B.
$$

§6.1 と同じ $G\in\mathcal O[[u]][V]$ に対し $H=G(u,\Psi)$ とする。$[u^a]H\in5\mathcal O$ が $a<K_0$ で成立すると仮定する。$v_{\rho_0}(H)\ge-3e/4$ より、$K_0$ 次以降の項の重み付き付値は

$$
 -3e/4+(\rho-\rho_0)K_0\ge5/4
$$

以上で、従って $v_\rho(H)\ge1$ である。$m<B$ で $[u^mV^j]G$ が単元なら $v_\rho(G)\le\rho m<1$ かつ $\ell_\rho(G)<B$ である。この二つの性質は $G-H$ にも保たれる。しかし $G-H$ は $V-\Psi$ の倍数で、商は非負の $u$ 次数しか持たず、この半径で収束する。$\ell_\rho$ の加法性に反する。

§6.1 の双対格子で $H$ の先頭係数に対する法を $\pi$ から $5$ に変えると、$m<B$ に対して

$$
 [u^mV^j]G\equiv\sum_{a<K_0}\alpha_a[u^a]H\pmod{\pi\mathcal O},
 \qquad v(\alpha_a)\ge-1/2
$$

が従う。実際、係数を取り出す行を $c$、$H$ の切断を与える行列を $D_0$ とすると、$c/\pi$ は標準行と $D_0/5$ の行で生成される格子に入る。

ここで

$$
 G=U\big(z+A_0u,\ y+CV+5^b(R(z+A_0u)-R(z))\big)
$$

に上の合同式を $z,y$ の係数ごとに適用する。$m=s_b$ とし、$[X^m y^j]U(1+X,y)$ が単元となる $j$ を選ぶ。$\bar R=0$ であり、まず $[u^mV^j]G$ を係数ごとに還元する。結果は多項式なので $(z,y)=(1,0)$ を代入でき、値は

$$
 \overline{A_0(1)}^m\bar C^j\,[X^m y^j]\bar U(1+X,y)\ne0
$$

となる。$H$ に $u=B_0x_i$ を代入すれば $5^{-\mu_b}P(q^iz,5^{-b}y-T_i(z))$ である。補間誤差の付値は §6.2 と同じく十分大きな $n$ で1以上に取れ、$\alpha_a$ の付値が $-1/2$ でも合同が保たれる。従って (37) と同じ操作の後に $y=5^bY$ とすると、整係数の局所多項式で $(1,0)$ で単元となるものを得る。ここで $z^{K_0}D_J^e$ は $z=1$ で単元である。

この多項式は §6.3 の $V_{a,i}$ の $K_5$ 線形結合である。$5^{-\mu_b}$ は局所体上の係数にしか現れない。同節と同じ飽和と丸めを使えるので、高さの上界 (38) はそのまま成り立つ。しかも定数項を選べるため、(39) の目標行は $c_{0,0,0}$ でよい。□


## 7　必要な消滅次数と現時点で得られる範囲

定理5の (31) の第一行だけなら、任意の $D$ について実現できる。さらに、任意に小さい定数 $0<\delta<1$ を指定して $s<\delta n$ まで同時に達成できる。ここで $e$ は $D,\delta$ に応じて固定する。

実際、§4 で $p=5$, $w_i=\lceil(4n+1)v_i\rceil$, $X=2^{n^2/(20eD^2)}$ に替え、(25) を使うと

$$
 \limsup_{n\to\infty}\frac{N-d}{N}
 \le\frac4{T^3}+
 \left(\frac{1280\cdot6\zeta(3)\log_2\phi}{\pi^2}+o_{T\to\infty}(1)\right)
 \frac{D^2}{T^2}.
$$

右辺を $\delta/2$ より小さく取れる。法5で $(z-1)^{\lceil\delta n\rceil}$ が全 $Y$ 係数を割り切る部分空間の余次元は $(e+1)\lceil\delta n\rceil$ である。§4 と同じ飽和と丸めにより、$H(P)\le5NX/2$ でこの部分空間の外にある整数解を得る。$e\log_2(5NX/2)<n^2/(10D^2)$ が十分大きい $n$ で成立し、$s<\lceil\delta n\rceil$ より $s<\delta n$ である。

一方、定理5で固定した $M=1$ に戻すために得た十分条件は

$$
 \frac{s}{n}<\frac{K_0}{40en\log_5 K_0}
 \sim\frac{1}{40e(e+1)D^2\log_5 n}.
$$

この右辺は $e$ を固定して $n$ を増やしたとき0へ行く。先に $\delta$ を固定して得た上界とは量化の順序が違う。$\delta$ に依存して選んだ $e$ を $n$ とともに変えると (19) の固定上限 $E$ を失う。したがって、この二つの命題だけで (19) は証明できない。定理5の消滅次数の条件は十分条件であり、他の方法でも同じ条件が必要と主張しているわけではない。

### 変数を拡大した判定に対する次元評価

定理6の $s_b$ についても、任意の $0<\delta<1$ に対し、$e$ を $D,\delta$ に応じて十分大きく固定すれば、(31) の第一行と $s_b<\delta n$ を同時に満たせる。$b$ は $n$ ごとに許された範囲で指定できる。

実際、§3 の定義で上記の $w_i,X$ を用いた空間 $V$ に対し $T_b(P)=P(z,5^{-b}y)$ と置く。$T_b V$ も次元 $d$ の有理空間である。$T_b V\cap\mathbb Z^N$ の法5での像は次元 $d$ なので、$(z-1)^{\lceil\delta n\rceil}$ で割れない還元を持つ元 $U_0$ を取れる。$V$ の基底を高さ $X$ 以下の解 $P_i$ から取り、$U_0$ を整数係数の有理基底 $5^{be}T_b P_i$ の有理係数の線形結合で表す。各倍率を5の整数倍だけ変えて絶対値を $5/2$ 以下にする。結果 $U_*$ は整数係数で $U_0$ の還元を保つ。

$$
 P=T_b^{-1}U_*=U_*(z,5^bY)\in V\cap\mathbb Z^N,\qquad
 H(P)\le(5/2)d\,5^{be}X.
$$

$5^b\le n$ なので高さの対数の増加は $O_e(\log n)$ に収まる。$T_bP=U_*$ の還元は非零なので $\mu_b=0$ で、$s_b<\delta n$ が得られる。

一方、最大の $b$ に対し、定理6の判定には

$$
 s_b<B,\qquad
 \frac{K_0}{5(e+2)n}<\frac Bn\le\frac{K_0}{(e+2)n}
 \le\frac1{(e+1)(e+2)D^2}
$$

が必要になる。例えば各 $D$ につき一つの固定 $e$ で、無限に多くの $n$ について (31) の第一行と

$$
 \boxed{\displaystyle s_b<\frac{n}{6(e+1)(e+2)D^2}} \tag{42}
$$

を同時に満たす解があれば十分である。$K_0/n\to1/((e+1)D^2)$ を使った。$s_b=o(n)$ まで示す必要はない。

次元比較により $s_b<B$ を結論できる十分条件は $N-d<(e+1)B$ である。しかし $(e+1)B\le n/((e+2)D^2)$ に対し $N-d\ge2n+1$ であり、$e$ をどれだけ大きくしてもこの比較では足りない。従って対数の損失を取り除いた後も、$e$ に関する依存性と部分空間の位置が問題になる。(42) の解の存在、一般の (19)、全項逆数和の超越性は本稿では未証明である。

### 有限次元での判定

上の次元比較の代わりに、指定した成分の位置も使う判定を書いておく。$d>0$ とする。$5^{be}T_bP_i(1+X,y)$ の係数列を行に並べた整数行列を $C$ とする。列集合 $L$ を $X$ の次数が $B$ 未満の列全体とする。ここでは $X$ は局所変数である。$d$ 列ずつ取って

$$
 \nu=\min_{|I|=d}v_5(\det C_I),\qquad
 \nu_L=\min_{\substack{|I|=d\\ I\cap L\ne\varnothing}}v_5(\det C_I)
$$

とする。$\nu<\infty$ であり、次が同値である。

$$
 \boxed{\ \nu_L=\nu
 \quad\Longleftrightarrow\quad
 \exists P\in V\cap\mathbb Z^N\setminus\{0\},\quad s_b(P)<B.\ } \tag{43}
$$

さらに左辺が成立すれば、右辺の $P$ は上と同じ $H(P)\le(5/2)d\,5^{be}X_{\rm ht}$ で取れる。ここで $X_{\rm ht}=2^{n^2/(20eD^2)}$ は、変数 $X$ と区別した基底の高さ上限である。

実際、$z=1+X$ は整数格子の可逆変換である。$C$ の有理行空間と整数格子の交わりの基底行列を $C_*$ とすると、$C=AC_*$ となる整数正方行列 $A$ がある。$\bar C_*$ は法5で行階数 $d$ を持つので $\nu=v_5(\det A)$ である。$\nu_L=\nu$ は、$\bar C_*$ の $L$ 内の列で非零のものが存在することと同値である。そのような列は列空間の基底に拡張でき、逆も明らかだからである。従って、この飽和格子のある元の還元が $L$ で非零となる。前段の丸めにより所要の高さで $P$ が得られる。逆に右辺の $P$ から定理6の $U(1+X,y)$ を取れば、飽和格子に属し、還元が $L$ で非零である。□

小行列式を全て列挙する必要はない。例えば $\nu$ を実現する列集合 $I$ を一つ取れば、クラメルの公式から $C_I^{-1}C$ は5進整係数であり、法5で行階数 $d$ を持つ。その $L$ 列部分が法5で非零かどうかを調べればよい。[検算コード](check_twelve.py)の関数 `unit_column` は各段階で現在の行の非零成分のうち5進付値の最小のものをピボットに取る。行をピボットで割って他の行からその列を消去する操作を続けると、最終行列は5進整で、選んだ列では単位行列になる。従って選んだ小行列式の付値は最小であり、ピボットの付値の和に等しい。

(43) は選んだ短い解の張る空間に関する厳密な判定である。全ての $D$ について無限に多くの $n$ でこの判定が通ることは示せていない。

## 8　資料と検算

* [Lengyel, The order of the Fibonacci and Lucas numbers](https://www.fq.math.ca/Scanned/33-3/lengyel.pdf) の付値公式、および [Sanna, On the l.c.m. of shifted Fibonacci numbers](https://arxiv.org/pdf/2007.13330) の冒頭の最小公倍数の漸近式を用いた。
* [Henk–Thiel, Restricted Successive Minima](https://arxiv.org/pdf/1302.1407) の問題設定では、避けたいのは $\Lambda\cap(p,W)^M$ に対応する有限指数の部分格子である。本稿は §1 の実転移と整数解の構成を使う。平均の高さだけから指定した合同条件を結論していない。
* [実転移の定式化](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transfer.lean)、[その実装](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transference.lean)、[第8稿での距離への適用](https://github.com/tsukasachandesu/math/blob/61a6b826aa94bc9518218c30bc9f47d88e90db4b/FibonacciEight/OrbitTransfer.lean) を参照した。本稿で新たに展開した全体の論証は Lean 未検証である。
* [原稿に付属する検算](check_fibonacci_twelve.py) は §2 の整数計算に加え、分母の評価、対数級数の切断、法 5 のピボット選択などを検査する。[check_twelve.py](check_twelve.py) は本文の式から独立に作成した。リポジトリのルートから Python 3.10 以降で次を実行する。標準ライブラリの整数・有理数演算で §2 の表と不等式を再現し、§7 の (43) を小行列式の全列挙と比較する。漸近的な主張や一般の (19)、超越性はこの有限計算の検証範囲に含まれない。

```sh
python3 -B FibonacciTwelve/check_twelve.py
python3 -B FibonacciTwelve/check_fibonacci_twelve.py
```
