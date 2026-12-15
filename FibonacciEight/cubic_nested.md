# 二段の補間で最大の分母を削る

[一段の構成 (B1)](cubic_lift.md) で一番大きい分母は、$Q_1$ の添字が $2m+O(1)$ に届くために生じた。そこで、$Q_1$ を掛ける前に $Q_2,Q_4$ の二因子だけでもう一度補間する。内側では係数和を零に指定して、定数項を含む行列をルーカス数の逆数の行列に替える。

**命題。** $n=4m\ge48,\ 0\le w\le n-28$ とする。[混合三次項の格子 (M1)](cubic_mixed.md) で、$n$ のみで決まる正整数 $H'_m$ と整数線形写像 $\mathcal B':\mathbb Z^{w+1}\to\Lambda$ があり、全ての $c\ne0$ に対し
$$
 \boxed{\quad C\mathcal B'(c)=H'_m c,\qquad
 \log_\phi\|\mathcal B'(c)\|_2
   \le \log_\phi\|c\|_1+\beta' n^2+O(n\log n) .\quad}                  \tag{N1}
$$
ここで $\theta=3/10$ として
$$
 \begin{aligned}
 \beta'&=\frac1{16}\left(3+\frac23+\frac{16}3\theta^2+
        \frac2{\pi^2}\left(1+\left(\frac{14}5\right)^2+
        \left(\frac{26}{15}\right)^2+\left(\frac67\right)^2+
        \left(\frac35\right)^2\right)\right)\\
       &=0.4230427679\ldots .
 \end{aligned}
$$
これは (B1) の $0.4762950071\ldots$ を下げる。$H'_m$ の対数も二次の大きさであり、[小さい倍率を指定する (B11)](cubic_lift.md) とは違う条件である。

## 1　内側の補間

[一段の構成 (B2)](cubic_lift.md) と同じく、$\mathcal L_j$ をルーカス数、
$a_j=5F_{2j+1}/\mathcal L_{2j+1},\ a_{-1}=0,\ d_j=a_j-a_{j-1}$ とし、
$A(y)=\sum_{j\ge0}a_j y^j$ と書く。$Q_i=(1-z^{4i})(U_i+V_i)+M_i$ である。$y=z^8$ とすれば、代入後は $Q_2=z^4(1-y)A(y),\ Q_4=z^8\sum_{l\ge0}d_l y^{2l}$ となる。

$0\le u\le w$ ごとに
$$
 H=\left\lfloor\frac{n-u-20}8\right\rfloor,\quad
 L=\lfloor H/2\rfloor+1,\quad r=\lfloor\theta m\rfloor,\quad
 C_2(y)=\sum_{v=0}^r c_v y^{H-r+v},\qquad \sum_{v=0}^r c_v=0
$$
と置く。$C_2$ は負べきも許す。$H\ge1,\ 2L>H$ である。次のローラン級数の $H,\ldots,H+r-1$ 次を消す。
$$
        A(y)\left(\sum_{l\ge L}d_l y^{2l}+C_2(y)\right).             \tag{N2}
$$
$c_r=-\sum_{v<r} c_v$ を使い、行 $k=r,\ldots,2r-1$、列 $v=0,\ldots,r-1$ の係数行列を作る。行 $k$ は次数 $H-r+k$ に対応する。ビネの公式で
$$
 B_{k,v}=a_{k-v}-a_{k-r}=
 -\frac{10 F_{2(r-v)}}{\mathcal L_{2(k-v)+1}\mathcal L_{2(k-r)+1}}.   \tag{N3}
$$

(N2) の $H$ 次未満の部分の符号を変えたものを $C_0(y)$ とする。台は $H-r,\ldots,H-1$ の範囲に入る。元の変数での入力は
$$
 z^u Q_1\left[
   Q_2\left(Q_4-z^8\sum_{0\le l<L}d_l y^{2l}+z^8 C_2(y)\right)
                 +z^{12}(1-y)C_0(y)\right].                          \tag{N4}
$$
$V$ の合計次数 3 の項は $z^u gV_1V_2V_4$ のみである。最小のシフトは負べきがある場合でも $u+8+8(H-r)\ge n-19-8r\ge0$、最大次数は $\max(u+28,u+20+8H)\le n$ である。従って (N4) は多項式である。代入後の角括弧は $z^{12}(1-y)$ に (N2) と $C_0$ の和を掛けたもので、$y$ の $H+r$ 次からしか残らない。

## 2　内側の逆行列の整除

行集合を $J=\{r,\ldots,2r-1\}$、列集合を $I=\{0,\ldots,r-1\}$、$I^+=I\cup\{r\}$ とする。(N3) の逆は
$$
 |(B^{-1})_{v,k}|=
 \frac{\prod_{b\in J}\mathcal L_{2(b-v)+1}
       \prod_{b\in I^+\setminus\{v\}}\mathcal L_{2(k-b)+1}}
      {10\cdot5^{r-1}
       \prod_{b\in J\setminus\{k\}} F_{2|b-k|}
       \prod_{b\in I^+\setminus\{v\}}F_{2|b-v|}}.                     \tag{N5}
$$

**行列式。** 正方部分行列 $1/\mathcal L_{2(k-v)+1}$ に対して
$X_k=\phi^{-4k-2},\ Y_v=\phi^{4v}$ とすると、各成分は
$\phi^{-(2k-2v+1)}/(1-X_k Y_v)$ である。コーシーの行列式公式で、$l$ 行 $l$ 列の小行列式の絶対値は
$$
 5^{l(l-1)/2}
 \frac{\prod_{k<k'}F_{2(k'-k)}\prod_{v<v'}F_{2(v'-v)}}
      {\prod_{k,v}\mathcal L_{2(k-v)+1}} .
$$
各差をビネの公式で書くと $\phi$ のべきが相殺する。特に正則である。余因子を行列式で割り、(N3) の行と列の倍率を戻すと (N5) を得る。

**算術の費用。** $\widetilde{\mathcal L}_j$ を $\mathcal L_j$ の奇数部分、$j_{\rm odd}$ を $j$ の奇数部分とする。
$$
 T_l=\prod_{j=1}^l \frac{F_{2j}}{\widetilde{\mathcal L}_{j_{\rm odd}}},
 \qquad M_r=10\cdot5^{r-1}T_{r-1}T_r.
$$
各分数は整数である。さらに
$$
                  M_r B^{-1}\in\operatorname{Mat}_{r}(\mathbb Z),
       \qquad \log_\phi M_r=\tfrac43 r^2+O(r).                       \tag{N6}
$$

実際、(B6) と同じく素数べきごとに、初めて $F_d$ を割る正添字 $d$ を使う。奇素数のべきで $d=2e,\ e$ が奇数なら、$F_{2j}$ と $\widetilde{\mathcal L}_{j_{\rm odd}}$ への寄与はいずれも $e\mid j$ のとき 1 である。そこで (N5) の分子を使う。最初の積の奇数添字は刻み 2 で $r$ 項あるから、$e$ の倍数は $\lfloor r/e\rfloor$ 個以上。分母の最初の積で必要な $\lfloor(r-1)/e\rfloor$ 個以下を払える。二つ目の積は $b<v,\ b>v$ に分ける。それぞれ $v,\ r-v$ 項の奇数添字から、必要な $\lfloor v/e\rfloor,\ \lfloor(r-v)/e\rfloor$ 個を得る。

それ以外の素数べきは $\widetilde{\mathcal L}_{j_{\rm odd}}$ に寄与しないため、分母の二つの積を $T_{r-1},T_r$ で払える。ここでも各方向の長さを $d/\gcd(2,d)$ で割った床の和を使う。これで整数性を得る。奇数添字で $v_2(\mathcal L_j)\le2$、$\sum_{j\le l}j_{\rm odd}=l^2/3+O(l)$ なので $\log_\phi T_l=2l^2/3+O(l)$ が従う。

**実数の費用。** (N5) の添字を足す。$X=(k-r)/r,\ Y=v/r$ とすれば
$$
 \log_\phi |(B^{-1})_{v,k}|
       =\big(4-2(1-X)^2-2Y^2\big)r^2+O(r)\le4r^2+O(r).
$$
二つの分子の対数の二次係数は $3-2Y,\ 1+2X$、二つの分母では $X^2+(1-X)^2,\ Y^2+(1-Y)^2$ である。右辺は有界な数の積の和なので $C_2,C_0$ の最大係数も $\phi^{4r^2+O(r+\log n)}$ 以下である。

## 3　内外の分母をまとめる

$D(x)=\operatorname{lcm}_{1\le j\le x,\ j\ {\rm odd}}\mathcal L_j$ とし、
$$
 D'_m=M_r D(4(m-r)+7)D(4(m+r)/3+3)D(6m/7+1)D(2r+1).                 \tag{N7}
$$
これは $u$ に依存しない。(N4) の入力と、代入後の $3n$ 次未満の出力の分母をともに払える。

まず (N2) の右辺の各項は $a_j d_l$ で $j+2l\le H+r-1,\ 2l>H$。よって $j<r$ であり、(N6) より $C_2$ の分母は $M_rD(H+r+1)D(2r+1)$ で払える。$H+r+1\le6m/7+1$ なので (N7) の最後の二つの最小公倍数で足りる。$C_0$ の入力に追加される $a_j$ は $j<r$ なので初めの因子にも収まる。打ち切った $d_l$ の分母も収まる。

出力では $u+14=4s+b,\ 0\le b<4$ とする。$s+2H\ge m-4$ である。$z^{4k+b},\ k<3m$ の係数を取るとき、(N2) と $C_0$ の和で $y^{h}$ に残るのは $h\ge H+r$ のみ。この範囲には $C_0$ が現れない。$Q_1$ の添字を $l_1$ とすれば、外の $1-y$ のどちらの項でも
$$
 l_1+2h\le 3m-1-s,\qquad l_1\le2m+3-2r.
$$

- (N2) で $a_jd_l$ を取ったときは $h=j+2l,\ 2l>H$。従って $l_1+2j\le2m+3,\ l_1+2j+4l\le3m-1$。三つの添字 $l_1,j,l$ は大きい順に $2(m-r)+3,\ 2(m+r)/3+1,\ 3m/7$ 以下である。二つ以上が $v$ 以上なら $3v\le2m+3$ または $5v\le3m-1$、全てなら $7v\le3m-1$ と数えた。初めの三つの最小公倍数を使う。
- $a_j c_v$ を取ったときは $h=j+H-r+v$。従って $l_1+2j\le2m+3+2r$。$3r\le m$ より $j\le2(m-r)+3$ でもある。$l_1,j$ の小さい方は $2(m+r)/3+1$ 以下。初めの二つの最小公倍数で足り、残る二つを $c_v$ の分母に使える。

これで (N7) の主張が従う。右辺のための $D(H+r+1)$ を別途掛けずに済んだ点が重要である。

## 4　外側の補間と高さ

残る出力は $z^{4k+b}$ の一組に限られる。[一段の構成 §3](cubic_lift.md) の $1,U_4,V_4$ を用いると、(B6) が低次補正にも適用できる。従って
$$
                        H'_m=2E_m D'_m
$$
を掛けると全入力が整数になる。$E_m$ は (B5) の直後の倍率である。各 $u$ について得られた入力の整数線形結合を $\mathcal B'$ とする。

対数高さには、外側の逆行列から $3m^2$、内側から $4r^2$、$M_r$ から $4r^2/3$、$E_m$ から $(2/3+2/\pi^2)m^2$ が主項として入る。残る四つの最小公倍数は (B8) で評価する。各添字の上限を $m$ で割った極限は順に $4(1-\theta),4(1+\theta)/3,6/7,2\theta$ である。$m=n/4$ を代入して (N1) を得る。$\square$

**検算。** [check_cubic_nested.py](check_cubic_nested.py) は $r=1,\ldots,24$ で (N3)–(N6) の行列と整除を確認する。$n=48,52,56,64,72,80,100$ では $0\le u\le n-28$ の全 283 本について (N4) を展開して内側の消滅、(N7)、外側の補正の整数性と全 $3n$ 行を有理数上で調べる。$H<r$ の場合も含む。漸近定数の証明は紙上の議論である。

## 5　二段の構成で使った列だけではどこまで下げられるか

最後に、分母を一斉に払う順番を変えても残る下界を示す。$\mathbf T_i=(U_i,V_i,M_i)$ と書き、(W1) の入力のうち次の形をしたものを考える。
$$
 \begin{aligned}
 P&=R_0(z,\mathbf T_2,\mathbf T_4)+Q_1 A,\\
 A&=R_1(z,\mathbf T_4)+Q_2 B,\qquad
 B=R_2(z)+c(z)Q_4 .
 \end{aligned}                                                       \tag{N8}
$$
$R_j$ は整数係数、$\mathbf T_i$ に関する総次数は $R_0$ で 3 以下、$R_1$ で 2 以下とし、展開後は元の次数制限を満たすものとする。(B1) と (N1) で作った整数解はこの形に入る。$R_0$ は $\mathbf T_1$ を含まない部分、$R_1$ は $M_1$ の係数で $\mathbf T_2$ を含まない部分、$R_2$ は $M_1M_2$ の係数で $\mathbf T_4$ を含まない部分から読み取れる。このため各係数は入力の長さ $\|x\|_2$ 以下である。

**下界。** 十分大きい $n$ で
$$
 \boxed{\quad x\in\Lambda,\quad P\ \text{が (N8) の形},\quad
      c\ne0,\quad\deg c\le n/10000
      \ \Longrightarrow\ \log_\phi\|x\|_2>0.00095\,n^2 .\quad}        \tag{N9}
$$
これは $p=\nu=64$ の [許容指数 $1/132000$](cubic_window.md) の 125 倍を超える。**(N9) は補正列を制限した結果である。** 例えば $U_1$ と $V_1$ の係数を独立に選ぶ一般の補正には適用できない。

**初めて分母に現れる素数。** 奇数 $d$ について、初めて $F_{2d}$ を割る奇素数 $\ell\ne5$ の $\ell^{v_\ell(F_{2d})}$ を全て掛けたものを $J_d$ とする。$\kappa=2/\pi^2$ と置くと
$$
 \sum_{\substack{d\le X\\d\ {\rm odd}}}\log_\phi J_d
       =\kappa X^2+O(X\log(2X)).                                     \tag{N10}
$$
実際、[一段の構成 (B8)](cubic_lift.md) の $D(X)$ で各奇素数が最初に現れたときの寄与がこの積である。追加の付値は [整数指数の章 §6](cubic_index.md) より $d$ の倍数 $ds$ に対して $v_\ell(s)$ であり、従って追加分の積は $\operatorname{lcm}(1,\ldots,\lfloor X\rfloor)$ を割る。2 の寄与は有界で、5 は奇数添字のルーカス数を割らない。

$\ell\mid J_d,\ e=v_\ell(F_{2d})$ とする。(B2) より $Q_i$ が初めて $\ell$ 進非整となるのは $z^{2id}$ の係数で、その付値は $-e$ である。実際、$\mathcal L_d$ に含まれる $\ell^e$ は $5F_d$ と互いに素で、ひとつ前の項は整である。$U_i,V_i,M_i$ も $2id$ 次未満では全て整である。

**第一段。** $\log_\phi\|x\|_2\le0.00095\,n^2$ と仮定する。以下の係数は全て級数を代入した後に取る。$\alpha=5/4,\ \gamma=11/20$ とする。$A$ の最初の非零係数 $A_j$ が $j\le\alpha n$ にあれば、
$$
                \alpha n/2<d<(3-\alpha)n/2
$$
で $2d+j<\min(3n,4d)$ となる。この次数の $P$ の係数は零、$R_0$ と $A$ はこの次数まで整である。$Q_1$ の $2d$ 次より後の項には $A$ の消えた係数が掛かる。従って $A_j$ の分子は $J_d$ で割れる。

一方、$F(X)=\operatorname{lcm}_{1\le k\le X}F_k$ とすると $A_j$ の分母は
$$
              F(j/4)F(j/8)D(j/4)D(j/8)
$$
を割る。空の積は 1 とする。実際、$M_4$ は $Q_4$ と $U_4,V_4$ を使って展開できる。$R_1$ の二因子の小さい方の次数は $j/2$ 以下で、$Q_2Q_4$ のルーカス数の添字はそれぞれ $j/4,j/8$ 以下である。各級数の係数は一様有界なので $|A_j|\ll n^{O(1)}\|x\|_2$。$\log_\phi F(X)=3X^2/\pi^2+O(X\log(2X))$ と (B8), (N10) から
$$
 \frac{\log_\phi\|x\|_2}{n^2}\ge
 \kappa\left(\frac{(3-\alpha)^2-\alpha^2}{4}
                       -\frac{25\alpha^2}{128}\right)+o(1)>0.014 .
$$
矛盾なので $A$ は $\alpha n$ 次まで消える。

**第二段。** $B$ の最初の非零係数 $B_j$ が $j\le\gamma n$ にあれば、
$\gamma n/4<d<(\alpha-\gamma)n/4$ で $4d+j<\min(\alpha n,8d)$。$A$ のこの行で $R_1,B$ は整なので同様に $B_j$ の分子は $J_d$ で割れる。分母は $D(j/8)$ を割り、
$$
 \frac{\log_\phi\|x\|_2}{n^2}\ge
 \kappa\left(\frac{(\alpha-\gamma)^2-\gamma^2}{16}
                           -\frac{\gamma^2}{64}\right)+o(1)>0.0014 .
$$
従って $B$ は $\gamma n$ 次まで消える。

最後に $c$ の最初の非零係数を $c_u$ とする。$8d+u\le\gamma n$ の行では $R_2$ が整なので $J_d\mid c_u$。異なる $d$ の $J_d$ は互いに素である。従って
$$
 \frac{\log_\phi |c_u|}{n^2}\ge
 \kappa\left(\frac{\gamma-1/10000}{8}\right)^2+o(1)>0.00095 .
$$
これが最後の矛盾である。$\square$

ここでの比較は、最初の非零係数を順に取り出せることを使った。混合三次項を残したまま (N9) の下界を避けるには、(N8) の外にある補正列を使い、最初の非整係数が現れる行で別の項との相殺を許す必要がある。
