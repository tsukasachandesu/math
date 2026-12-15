# 一つの長さで整数化後の高さを測る

[高さの章 (W3)](cubic_window.md) の目標座標を一つでも残す最小の長さを $\mu$ とする。[OAI の転移定理](../lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transference.lean#L410-L430) を、同じ方向を順に半分にした点に適用する。すると **一つの長さで生成される整数部分群** から $\log_\phi\mu$ が $O_p(\log n)$ の誤差で求まる。個々の双対ベクトルを選んで小さく延長する必要はない。

## 1　目標の線形形式を短いベクトルの整数和にできるか

[双対格子の章 §1](cubic_profile.md) と同じく、$E=\operatorname{span}_{\mathbb R}\Lambda,\ W=\operatorname{span}_{\mathbb R}\Lambda_0,\ \mathcal V=E\cap W^\perp,\ r=\dim E$ とする。$C:\Lambda\to\mathbb Z^a$ は全階数で、$r>0$。$e_j$ を入力空間の目標座標の単位ベクトルとし、$z_j=\operatorname{pr}_E e_j$ とする。$z_j$ は $\Lambda^*$ に属し、$\mathcal V$ の実基底になる。以下は一般の整数核と全階数の座標射影でも成り立つ。

$$
 \begin{gathered}
 \mu=\min_{x\in\Lambda,\ Cx\ne0}\|x\|_2,\qquad
 G_b=\operatorname{span}_{\mathbb Z}\{v\in\Lambda^*:\|v\|_2\le b\},\\
 \tau=\min\{b>0:\ z_j\in G_b\ \text{for all }j\}.
 \end{gathered}
$$

$\tau$ は $0<\tau\le1$ である。有限な球の中の格子点だけを使うので最小値がある。

**命題。**
$$
                     \boxed{1\le\mu\tau\le3r^2 .}                    \tag{D1}
$$
左辺は、長さ $\mu$ の解と長さ $1/\mu$ 未満の双対ベクトルの内積が整数で絶対値 1 未満となることによる。全ての $z_j$ がそのようなベクトルの整数和なら $Cx=0$ になってしまう。

右辺のため $0<B<\mu,\ \eta=r^2/B$ と置く。全ての長さ $B$ 以下の $\Lambda$ の元は $\mathcal V$ と直交する。従って [TransferLaws.euclidean](../lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transfer.lean#L35-L44) に $\Lambda^*$ を入れると、$\mathcal V$ の任意の点から距離 $\eta$ 以内に $\Lambda^*$ の元がある。

$z\in\Lambda^*\cap\mathcal V$ に対し $\|z\|_2\le2^k\eta$ となる $k\ge1$ を取る。$v_0=z,\ v_k=0$ とし、$0<i<k$ では $\|v_i-2^{-i}z\|_2\le\eta$ となる $v_i\in\Lambda^*$ を取る。すると

$$
 \|v_i-2v_{i+1}\|_2\le3\eta,\qquad
 z=\sum_{i=0}^{k-1}2^i(v_i-2v_{i+1})\in G_{3\eta}.                    \tag{D2}
$$

特に $\tau\le3r^2/B$。$B$ を $\mu$ に近づけて (D1) が従う。$\square$

整数線形包を実線形包に替えた $\tau_{\mathbb R}$ にも左辺の証明がそのまま使える。従って
$1/\mu\le\tau_{\mathbb R}\le\tau\le3r^2/\mu$。
特に (W1) の $B_n$ で $G_{3r^2/B_n}$ から一つでも $z_j$ が漏れれば、所要の短い解が存在する。$\eta$ が小さければ全ての $z_j$ 自身は長すぎるが、長い整数和になれるかが問題である。

## 2　行列と合同だけを使う判定

$A$ を原点条件の分母を払った整数行列、$N_{\rm col}$ を入力の次元、$U$ を $A$ の行ベクトルの実線形包とする。以下の合同は元のテイラー係数の行列だけから定められる。

$$
 \begin{aligned}
 \mathcal M_b&=\{m\in\mathbb Z^{N_{\rm col}}:\operatorname{dist}_2(m,U)\le b\},\\
 \mathcal D_b&=\operatorname{span}_{\mathbb Z}\mathcal M_b .
 \end{aligned}
$$

$\Lambda$ は整数核なので飽和しており、整数値の線形形式は周囲の整数格子に延長できる。[OAI の points_retract と extend_integer](../lean/OAI/NumberTheory/Transcendence/Tensor/Dual/Separation.lean#L139-L176) と同じ分裂である。このため $\operatorname{pr}_E\mathbb Z^{N_{\rm col}}=\Lambda^*$、また $U\cap\mathbb Z^{N_{\rm col}}\subseteq\mathcal M_b$ より
$$
                         z_j\in G_b\iff e_j\in\mathcal D_b .          \tag{D3}
$$

**有限性。** $U\cap\mathbb Z^{N_{\rm col}}$ の整数基底 $u_i$ を取る。これらを生成元に入れた上では、$\sum t_i u_i,\ 0\le t_i\le1$ から距離 $b$ 以内にある整数点だけを検査すればよい。各 $m$ をその直交射影の基底係数の整数部分だけ移せばよいからである。例えば全座標が絶対値 $b+\sum\|u_i\|_2$ 以下の整数点を取り、$U$ への距離の二乗を有理行列で計算できる。これは有限性の説明であり、大きな $n$ での高速な列挙を保証しない。

正の整数 $M$ とベクトル $w\in(\mathbb Z/M\mathbb Z)^{N_{\rm col}}$ を使う。$B\ge1$ とする。

$$
 \boxed{\begin{aligned}
 &Cw\ne0\pmod M,\qquad
   \langle w,m\rangle=0\pmod M\quad(\forall m\in\mathcal M_{3r^2/B})\\
 &\hspace{35mm}\Longrightarrow\quad
   \exists x\in\Lambda,\quad Cx\ne0,\quad\|x\|_2\le B .
 \end{aligned}}                                                      \tag{D4}
$$

実際、$Cw$ の非零成分を $j$ とすれば $e_j\notin\mathcal D_{3r^2/B}$ なので (D1) が使える。逆に長さ $B$ 以下の所要の解があるなら、$b=1/(2B)$ において同じ合同を満たす $w$ が **2 のべき** を法として必ずある。$(Cx)_j\ne0$ を選び、$M=2^{1+v_2((Cx)_j)}\le2B,\ w=x\bmod M$ とすればよい。全ての $m\in\mathcal M_b$ と $x$ の内積は絶対値 $1/2$ 以下の整数である。

さらに、(D3) で一つでも包含が破れれば、ある素数べきを法とする証明書が存在する。有限生成アーベル群 $\mathbb Z^{N_{\rm col}}/\mathcal D_b$ の非零元をスミス標準形で一つの巡回成分に写し、そこで零にならない素数べきを選べばよい。ここで $Aw=0\bmod M$ だけでは足りない。飽和した行格子と、その近くの整数点の双方を検査する。

## 3　一つの長さでの階数比較

$\pi=\operatorname{pr}_W|_E$ とし、
$$
 R(b)=\dim_{\mathbb R}\operatorname{span}K_{\Lambda^*}(b),\qquad
 R_0(b)=\dim_{\mathbb R}\operatorname{span}K_{\Lambda_0^*}(b)
$$
と書く。[OAI の lowSpan](../lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Minima.lean#L22-L37) の次元である。任意の $b$ について
$R(b)\le R_0(b)+a$。実際、射影後の次元は $R_0(b)$ 以下で、射影の核の次元は $a$ である。

$\eta=r^2/B$ とすると、どれか **一つの** $b\ge2\eta$ で
$$
                         R(b+\eta)<R_0(b)+a                          \tag{D5}
$$
ならば長さ $B$ 以下で目標を残せる。特に $b=2\eta$ を試せる。

**証明。** $\mu>B$ なら、(D2) により半径 $3\eta$ で全格子の双対が張る空間には $\mathcal V$ が入る。さらに $\pi\Lambda^*=\Lambda_0^*$ である。これは $\Lambda_0$ が $\Lambda$ で飽和していることによる。

長さ $b$ 以下の $\Lambda_0^*$ の元 $y$ を $y+z\in\Lambda^*,\ z\in\mathcal V$ に延長する。$z$ 自体が双対格子に属するとは限らないので、$i=0$ も含めて $2^{-i}z$ から距離 $\eta$ 以内の $v_i\in\Lambda^*$ を取り、十分大きい $k$ で $v_k=0$ とする。(D2) の望遠和を今度は $v_0$ に使うと

$$
 v_0=\sum_{i=0}^{k-1}2^i(v_i-2v_{i+1})\in G_{3\eta},\qquad
 \|y+z-v_0\|_2\le b+\eta .
$$

$3\eta\le b+\eta$ より $v_0$ と $y+z-v_0$ はともに $G_{b+\eta}$ に入る。従ってその和 $y+z$ も入り、これを射影すれば $y$ を得る。ゆえに $\operatorname{span}_{\mathbb R}G_{b+\eta}$ は核に $\mathcal V$ を含み、射影像の次元は $R_0(b)$ 以上である。次元定理から $R(b+\eta)\ge R_0(b)+a$ となり、(D5) に反する。$\square$

### 全長さの比較とどこでつながるか

[双対格子の章 (P7)](cubic_profile.md) の階数 $s_0(t),s(t)$ に対し

$$
 d_n(t)=a+s_0(t)-s(t)\ge0,\qquad
 \boxed{\quad
 \frac1n\int_h^T(s_0(t)-s(t))\,dt
     =\delta h-\frac1n\int_0^h d_n(t)\,dt+O_p(n^{-1/2}) .
 \quad}                                                              \tag{D6}
$$

従って (P7) の右辺で $\epsilon$ を引く前の上界は無条件に成り立つ（$o(1)$ の誤差を許す）。必要なのは正の幅の改善である。

実際、両格子の双対 $L$ の逐次極小は全て 1 以下である。(P5) と同じく半径 1 の球で数えると
$$
 n^2\int_0^\infty s_L(t)\,dt=\log_\phi(1/\det L)+O_p(n\log(2n)).
$$
上界は $\det L\le\prod\lambda_i(L)$ による。下界は半径 $1/2$ の球を格子の基本領域で平行移動して平均し、一点を引く。次元 $l$ のこの球の体積は $l^{-l/2}$ 以上である。$t\ge T$ では両方の階数が零である。補正側は [整数化の章 (B13)](cubic_lift.md)、全格子側はその実基底に (B1) の各列を加えれば分かる。従って (E2) により $\int_0^T(s-s_0)=O_p(\sqrt n)$。$a=\delta n+O(1)$ と合わせて (D6) を得る。

(D5) は一つの長さで一方向が不足するだけでも使える。その代わり比較する半径に $\eta$ の差を付ける必要がある。(P7) は広い範囲で積分するので、同じ半径で比較できる。

**検証範囲。** [DualChain.lean](DualChain.lean) は (D2) の半減による整数部分群への包含、転移定理から短い解を取り出す部分、逆方向の内積消滅を証明する。(D3)–(D6) の格子への適用は紙上の議論である。
