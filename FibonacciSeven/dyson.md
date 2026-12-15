# 対角パデ近似の多重和と補助多項式の高さ

## 1　結果

$F_1=F_2=1,\ F_{j+2}=F_{j+1}+F_j$ とし、

$$
 \phi=(1+\sqrt5)/2,\qquad t=\phi^{-1},\qquad q=-t^2,\qquad
 f(z)=\sum_{j\ge1}z^j/F_j,\qquad \kappa=3/\pi^2
$$

とする。本稿では対数の底を $\phi$ とする。整数係数多項式の係数絶対値の最大値を $H$ とする。第6稿の $\lambda_e$ は

$$
 \deg_z P\le n,\quad\deg_Y P\le e,\quad
 \operatorname{ord}_0 P(z,f(z))\ge 2n+1,\quad
 P(1,Y)\not\equiv 0\pmod 5
 \tag{1}
$$

を満たす多項式について $e\log H(P)/n^2$ の最小値を取り、$e$ を固定して $n\to\infty$ としたときの下極限である。

**定理 1.** $e\ge2$ と正整数 $c$ を固定し、$x=(e-1)5^{-c}\le2/3$ とする。次の値が (1) を満たす明示的な列の正規化した対数高さの極限として実現される。

$$
 \begin{aligned}
 B_e(x)&=1+\kappa-(1/2-\kappa)x+C_e x^2,\\
 C_e&=\frac{1}{e-1}\left(\frac{2e+1}{8}+
                 \frac{e+1}{3}+\frac{\kappa(2e-1)}6\right).
 \end{aligned}\tag{2}
$$

従って $\lambda_e\le B_e(x)$ である。さらに

$$
 \boxed{\limsup_{e\to\infty}\lambda_e
 \le B_*:=1+\kappa-\frac{(1/2-\kappa)^2}{4(7/12+\kappa/3)}
 <1.289931.}\tag{3}
$$

一方、(2) で構成する列の極限値に限れば、全ての許される $(e,c)$ にわたる下限は **ちょうど** $B_*$ である。ここで定める共通分母とトレースを使った多項式そのものについての結論であり、原始化や別の係数の選び方まで含む下界は主張しない。

各次数で異なる組合せを作る。パデ近似の添字の変動をローラン多項式の指数とし、任意の二つの展開次数が近ければその項が消えるようにする。対称性により $e!$ で割れることが、$e\ge5$ のときの合同式に必要になる。二つの実埋め込みの一方で相殺を起こし、二次体の単数で両者の大きさを調整する。

## 2　パデ近似と展開の誤差

$F_j!=\prod_{i=1}^j F_i,\ D_k=\operatorname{lcm}_{1\le j\le k}F_j$ とし、空積と $D_0$ を 1 とする。

$$
 \begin{aligned}
 A_k(z)&=\sum_{j=0}^k (-1)^{j(j+1)/2}
        \frac{F_{2k-j}!}{F_j!\,F_{k-j}!^2}z^j,\\
 B_k^{\rm P}(z)&=(A_k(z)f(z))_{\le k},\qquad
 U_k(z,Y)=A_k(z)Y-B_k^{\rm P}(z).
 \end{aligned}
$$

第6稿第2章第4節および付属の [FibonacciSix.zip](../FibonacciSix.zip) 内の previous/fifth_primitive.md 第2、4節から次を使う。

$$
 A_k\in\mathbb Z[z],\quad D_kU_k\in\mathbb Z[z,Y],\quad
 \log D_k=\kappa k^2+O(k\log(2k)),\quad
 \operatorname{ord}_0 U_k(z,f(z))=2k+1.
 \tag{4}
$$

また $|z|=1$ 上で $\phi^{-k^2}|U_k(z,f(z))|\ll\phi^{-2k^2}$ である。実際、第6稿にある部分分数展開では $\ell\ge 2k+1$ の係数は正規化後 $O(t^\ell |q|^{k^2})$ で抑えられる。

**補題 2.** $k$ に依存しない関数 $C_i(z)$ が存在し、$1\le L\le 2k$ で、$|z|=|Y|=1$ 上一様に

$$
 \begin{aligned}
 \phi^{-k^2}U_k(z,Y)
   &=(Y-f(z))\sum_{i=0}^{L-1} C_i(z)q^{ik}
        +O\!\left((k+1)^2\phi^{-2kL+L^2/2}\right),\\
 |C_i(z)|&\ll(i+1)^2\phi^{i^2/2}.
 \end{aligned}\tag{5}
$$

第6稿第2章 (10) の誤差指数の $L^2$ を $L^2/2$ に改善した形である。

**証明.** $(a;q)_j=\prod_{l=0}^{j-1}(1-aq^l)$ とする。第6稿と同じく

$$
 E_j(X)=\frac{(-1)^jt^j q^{j(j-1)/2}}{(q;q)_j(q;q)_\infty}
        \frac{(Xq^{1-j};q)_\infty^2}{(X^2q^{1-j};q)_\infty}
$$

と置く。$0\le j\le k$ ではビネの公式より $[z^j]\phi^{-k^2}A_k(z)=E_j(q^k)$ である。$k<j\le2k$ でも右辺は分子に零因子を持ち、分母は非零なので等式は続く。

二つの分子の積から合計次数 $u$、分母の逆数から次数 $2v$ を選び、$i=u+2v$ とする。次の二つのべき級数展開を用いる。

$$
 (w;q)_\infty=\sum_{l\ge0}\frac{(-1)^l q^{l(l-1)/2}w^l}{(q;q)_l},
 \qquad
 (w;q)_\infty^{-1}=\sum_{l\ge0}\frac{w^l}{(q;q)_l}\quad(|w|<1).
$$

両式はそれぞれ $w$ を $qw$ に替えて最初の因子を比較すれば従う。$|(q;q)_l|$ は上下から正定数で抑えられる。分子の二次数 $p,r$ に対し $p+r=u,\ p^2+r^2\ge u^2/2$ を使うと、$[X^i]E_j$ への一つの寄与の絶対値は定数倍を除いて

$$
 \phi^{-j^2+(i+u)j-u^2/2-i}
 =\phi^{-(j-(i+u)/2)^2+i^2/2-(i-u)^2/4-i}
 \tag{6}
$$

以下となる。従って $C_i(z)=\sum_{j\ge0}([X^i]E_j)z^j$ は単位円上で絶対収束し、(5) の第2式が従う。

$j\le2k$ のとき $X=q^k$ で展開は収束する。$i\ge L$ の項は、(6) の指数から $2ki$ を引いたもののうち $-i$ を除く部分が

$$
 -j^2+uj-u^2/2-(2k-j)i
 \le -j^2+uj-u^2/2-(2k-j)\max(L,u)
$$

となる。$u\le L$ なら右辺は $(L+u)^2/4-u^2/2-2kL\le L^2/2-2kL$ 以下である。$L\le u\le2k$ なら $u^2/2-2ku\le L^2/2-2kL$ 以下である。$u\ge2k$ なら $j=2k$ で最大となり $-2k^2-(u-2k)^2/2$ で抑えられる。残した $\phi^{-i}$ により次数分割の個数も含めて総和を取れる。

$j>2k$ で $i<L$ の有限和側だけに現れる項では、$u\le i<2k$ なので、同じ指数は $-(j-2k)^2-2k^2$ 以下である。実際 $j=2k$ で $-4k^2+2ku-u^2/2\le-2k^2$ となり、そこからの一次の項も非正である。最後に (4) の下で述べた誤差を加えると (5) を得る。□

なお $z=0$ で $A_k(0)$ だけを扱うときには

$$
 \phi^{-k^2}A_k(0)=E_0(q^k),\qquad
 0<c_1\le E_0(q^k)\le c_2.
$$

$E_0$ は $|X|\le1$ の近傍で正則なので、そのテイラー係数は有界、$L$ 項後の誤差は $O(\phi^{-2kL})$ である。

## 3　対称な重みと法 5 での非消滅

$s=5^b,\ m=5^{b+c},\ L=(e-1)s,\ n=em$ と置き、$b\to\infty$ とする。$L\le 2m/3$ である。次のローラン多項式を使う。まず $Q$ を不定元として

$$
 \begin{aligned}
 F_s^{\rm L}(X;Q)
 &=Q^{-s(s-1)/2}\prod_{h=0}^{s-1}(1-Q^h X)(1-Q^h/X),\\
 \mathcal B(\boldsymbol X;Q)&=\prod_{1\le i<j\le e}
 F_s^{\rm L}(X_i/X_j;Q)
 =\sum_{\boldsymbol a} b_{\boldsymbol a}(Q)\boldsymbol X^{\boldsymbol a}.
 \end{aligned}\tag{7}
$$

$Q$ を $Q^{-1}$ に替えても各因子が不変である。よって $b_{\boldsymbol a}(q)$ は有理整数である。実際、$q$ は代数的単数で、非自明な共役は $q^{-1}$ である。各単項式の指数は辺ごとに選ぶ整数 $-s\le v_{ij}\le s$ を用いて

$$
 a_i=\sum_{j>i}v_{ij}-\sum_{j<i}v_{ji}
$$

と表せる。特に $\sum a_i=0,\ |a_i|\le L$ である。大きい順に並べたものを $a_{[1]},\ldots,a_{[e]}$ とすると、上位 $j$ 個の和は外側との $j(e-j)$ 組しか寄与しないので $a_{[j]}\le(e-j)s$ である。従って

$$
 \mathcal D=\prod_{l=0}^{e-1}D_{m+ls}
$$

は全ての $\prod_i U_{m+a_i}$ の共通分母を払う。

**補題 3.** $G_{\boldsymbol a}$ を $\boldsymbol a$ を固定する置換の群とすると

$$
 b_{\boldsymbol a}(Q)/|G_{\boldsymbol a}|\in\mathbb Z[Q,Q^{-1}],
 \qquad 5\nmid b_{\boldsymbol0}(q)/e!.
 \tag{8}
$$

**証明.** $h=0$ の因子全体は単項式と符号を除き $\Delta^2$、$\Delta=\prod_{i<j}(X_i-X_j)$ である。従って $\mathcal B=\Delta A$ で $A$ は整数ローラン係数の交代式である。$\Delta$ を置換で展開して $\boldsymbol X^{\boldsymbol a}$ の係数を取る。$G_{\boldsymbol a}$ はこの展開の置換に自由に作用し、符号変化は $A$ の交代性で相殺される。各軌道上で寄与は等しく、第1式が従う。

$\sqrt5$ を法として $q\equiv1$ なので、**割った後のローラン多項式**を $Q=1$ で評価すればよい。ダイソンの定数項恒等式から

$$
 b_{\boldsymbol0}(1)/e!=\frac{(es)!}{e!(s!)^e}.
$$

ここで必要な恒等式は短く証明できる。非負整数 $r_i$ に対し $\prod_i\prod_{j\ne i}(1-X_i/X_j)^{r_i}$ の定数項を考える。全ての $r_i>0$ なら、ラグランジュ補間を定数 1 に使って得る $\sum_i\prod_{j\ne i}(1-X_i/X_j)^{-1}=1$ により、$r_i$ を一つだけ 1 減らした定数項の和に等しい。$r_i=0$ の場合、$X_i$ の定数項を取るとその変数を除去できる。この漸化式と境界値は多項係数のものと一致する。最後に $s=5^b$ なので、ルジャンドルの公式より $v_5((es)!)=e\,v_5(s!)+v_5(e!)$。有理整数の $\sqrt5$ を法とする還元は法 5 の還元と同じであり、(8) が従う。□

$K=\mathbb Q(\sqrt5)$ とし、$A(\boldsymbol a)=\sum_i a_i^2$ と置く。次の多項式と整数 $h$ を用いる。

$$
 \begin{aligned}
 R&=\frac{\mathcal D}{e!}\sum_{\boldsymbol a} b_{\boldsymbol a}(q)
      \phi^{-A(\boldsymbol a)}\prod_{i=1}^e U_{m+a_i},\\
 J_+&=-me(e-1)s+\frac{e(e-1)(2e+1)}4s^2,\qquad
 J_-=\frac{2e(e^2-1)}3s^2,\\
 h&=\left\lfloor (J_--J_+)/2+1/2\right\rfloor,\qquad
 P=\operatorname{Tr}_{K/\mathbb Q}(\phi^h R).
 \end{aligned}\tag{9}
$$

トレースは各係数に適用する。添字を置換の軌道ごとにまとめると、$b_{\boldsymbol a}/e!$ は各代表あたり $b_{\boldsymbol a}/|G_{\boldsymbol a}|$ になる。よって $R$ は $\mathbb Z[\phi]$ 係数であり $P$ は整数係数である。$z$ 次数は $em$ 以下、$Y$ 次数は $e$ 以下である。代入後の零位数は (4) と $\sum a_i=0$ から少なくとも $2em+e$ である。

$0<k<2m$ では $v_5(D_k)\le b+c$ で、$k<m$ なら不等号は厳密である。これは $v_5(F_k)=v_5(k)$ による。$\boldsymbol a\ne0$ なら負の成分が少なくとも一つあり、$v_5(\mathcal D)=e(b+c)$ なので、その軌道の寄与は法 5 で消える。中央の項については

$$
 D_m B_m^{\rm P}(1)\equiv \frac{D_m}{F_m} A_m(0)\not\equiv0\pmod5.
$$

実際、分母で最高の付値を持つ添字は $m$ だけで、$v_5(A_m(0))=v_5\binom{2m}{m}=0$ である。$\mathcal D/D_m^e$ は 5 進単元であり、$\operatorname{Tr}(\phi^h)\equiv2\cdot3^h\pmod5$ も単元である。補題 3 と合わせて $P(1,0)\not\equiv0\pmod5$ を得る。

## 4　第一の実埋め込みでの相殺

$f_v=[X^v]F_s^{\rm L}(X;q)$ と書く。絶対定数 $C$ で

$$
 f_s=f_{-s}=(-1)^s,\qquad |f_v|\le C\phi^{s^2-v^2}\quad(|v|\le s).
 \tag{10}
$$

実際、$\prod_{h<s}(1-q^h X)$ の $k$ 次係数は定数倍を除き $|q|^{k(k-1)/2}$ 以下である。添字 $h_1<\cdots<h_k$ から $0,\ldots,k-1$ を引くと、残りの和に対する母関数は $\prod_{l\ge1}(1-|q|^l)^{-1}$ で抑えられる。$v\ge0$ とし、二つの積から $l+v,l$ 次を取る。$|q|^{l(l-1)+lv}$ の和は有界で、残りは $\phi^{s(s-1)-v(v-1)}\le\phi^{s^2-v^2}$ である。負の $v$ は対称性による。

$R/\mathcal D$ を最初の実埋め込みで考える。各 $k_i=m+a_i$ に対して $L\le 2k_i$ なので (5) を用いることができる。$\sum k_i^2=em^2+A(\boldsymbol a)$ より、正規化因子を除いて $\phi^{em^2}$ が共通に残る。各位置の有限和の添字を $u_i\in\{0,\ldots,L-1\}$ とし、誤差を選んだ位置は $u_i=L$ と記す。

**相殺の条件.** 二つの有限和の添字に $|u_i-u_j|<s$ があれば、その選び方の寄与は零となる。実際、辺の指数 $v_{ij}$ を最後に足すと、他の辺を固定したまま $F_s^{\rm L}(q^{u_i-u_j};q)=0$ を得る。誤差を選んだ位置の $a_l$ はこの辺に依存しない。このため誤差を含む項にも同じ相殺を使える。

残る項では $u_i$ を小さい順に並べ直すと $u_i\ge(i-1)s$ である。各辺の (10) と因子 $q^{a_i u_i}$ を合わせるため

$$
 g(d)=\max_{|v|\le s}(s^2-v^2+2vd)
      =2sd+(s-d)_+^2\qquad(d\ge0)
$$

とする。最大は実数 $v$ で取った。$g$ はリプシッツ定数 $2s$ を持つ。共通因子 $\phi^{em^2}$ を除いた項の対数絶対値は、$O_e(\log(2m))$ を除き

$$
 \mathcal J(\boldsymbol u)=-2m\sum_i u_i+\tfrac12\sum_i u_i^2+
             \sum_{i<j}g(|u_i-u_j|)
$$

以下となる。各座標を $[0,L]$ で増やすとき、増加量あたりの上界は $-2m+L+2(e-1)s\le0$ である。従って $(0,s,\ldots,(e-1)s)$ での値 $J_+$ が上界になる。項数は固定した $e$ で $m$ の多項式程度なので、単位多重円周での上界とコーシーの評価より

$$
 \log H(R/\mathcal D)\le em^2+J_++O_e(\log(2m)).
 \tag{11}
$$

ここで $H$ は指定した実埋め込みで測っている。特に $[z^0Y^e]$ だけならば、補題 2 の後で述べた $E_0$ の評価を使って $\sum u_i^2/2$ を除ける。従って (11) の右辺からさらに

$$
 \tfrac12 s^2\sum_{i=0}^{e-1} i^2=\frac{e(e-1)(2e-1)}{12}s^2
 \tag{12}
$$

を引ける。

## 5　第二の実埋め込みとこの列での下界

共役をプライムで表す。$U_k$ は有理係数であり、$|\phi'|=\phi^{-1}$ である。辺の選び方を固定すると、(10) および $\phi^{-k^2}U_k=O(1)$ より、$R'/\mathcal D$ の各項の大きさは定数倍を除いて $\phi^{em^2+\mathcal S}$ 以下となる。ただし

$$
 \mathcal S(\boldsymbol v)=2A(\boldsymbol a)+
             \sum_{i<j}(s^2-v_{ij}^2).
$$

各辺の値を、独立に、平均 $v_{ij}$ の確率変数 $V_{ij}\in\{-s,s\}$ で置き換える。各分散は二つの端点の二乗に一回ずつ入るため

$$
 \mathbb E\,\mathcal S(\boldsymbol V)=\mathcal S(\boldsymbol v)
                  +3\sum_{i<j}(s^2-v_{ij}^2).
$$

従って最大は全辺が端の値を取る場合にある。正の寄与を受ける頂点から他方へ辺を向け、頂点 $i$ から出る辺の数を $d_i$ とすると $a_i=(2d_i-e+1)s$ である。$\sum_i\binom{d_i}2$ は三頂点のうち一つから他の二つに辺が向かう組の数で、$\binom e3$ 以下である。等号は三角形の有向閉路がないとき、すなわち向きが全順序を与えるときに限る。このとき $d_i$ は $0,\ldots,e-1$ の置換となる。$\sum d_i$ は一定であるから、$\mathcal S$ の最大値は

$$
 2s^2\sum_{l=0}^{e-1}(2l-e+1)^2=J_- .
$$

端以外の整数を使えば最大値との差は少なくとも $3(2s-1)$、端だけを使っても全順序でなければ少なくとも $16s^2$ である。

$[z^0Y^e]$ を取る。最大値を与える $e!$ 個の項は $f_{\pm s}=(-1)^s$ で、$A(\boldsymbol a)$ は一定、$\prod_i A_{m+a_i}(0)$ も同じなので、全て同符号である。補題 2 の後の正の下界により、その和を $e!$ で割った絶対値は $\phi^{em^2+J_-}$ の正定数倍以上である。他の項は高々 $(2s+1)^{\binom e2}$ 個で、上の指数差によって相対的に零に収束する。従って

$$
 \begin{aligned}
 \log H(R'/\mathcal D)&\le em^2+J_-+O_e(\log(2m)),\\
 \log |[z^0Y^e](R'/\mathcal D)|&=em^2+J_-+O_e(1).
 \end{aligned}\tag{13}
$$

トレースの両項の上界は (9) の $h$ により対数で 1 以内にそろう。$[z^0Y^e]$ においては (12) の分だけ第一の項が小さいので、第二の項との相殺で主項は失われない。これで上界と下界が一致し、

$$
 \log H(P)=\log\mathcal D+em^2+\frac{J_++J_-}{2}
                      +O_e(\log(2m)).
 \tag{14}
$$

(4) により

$$
 \log\mathcal D=
 \kappa\left(em^2+e(e-1)ms+\frac{e(e-1)(2e-1)}6s^2\right)
        +O_e(m\log(2m)).
$$

(14) を $em^2$ で割ると (2) を得る。

## 6　全次数への移行

$C_\infty=7/12+\kappa/3$ とすると $C_e>C_\infty$ かつ $C_e\to C_\infty$。従って $B_e(x)\ge B_*$ である。$x_*=(1/2-\kappa)/(2C_\infty)=0.1431645\ldots$ とし、$c\to\infty$ に対して $e=1+\lfloor5^c x_*\rfloor$ と取れば $B_e(x)\to B_*$ である。これにより、この族の極限値の下限が決まる。

任意の一組 $(e,c)$ をここで固定する。別の次数 $E=le+r$、$0\le r<e$ に対し、**同じ** $m=5^{b+c}$ で $P^l(D_mU_m)^r$ を用いる。これは $n=Em$ として (1) を満たす。高さは係数絶対値の和の劣乗法性で評価できる。まず $E$ を固定して $b\to\infty$ とすれば

$$
 \lambda_E\le\frac{le}{E}B_e(x)+\frac rE(1+\kappa).
$$

次に $E\to\infty$ とし、最後に組 $(e,c)$ を動かして (3) を得る。この順序で、$e$ が増加する列に固定次数の誤差評価を直接使う必要がなくなる。$B_*=1.289930820399\ldots$ の不等式の方向は [check_dyson.py](check_dyson.py) でも有理数演算で確認する。

| $e$ | $c$ | $x$ | この列の高さの極限（概数） |
|---:|---:|---:|---:|
| 2 | 2 | 0.04 | 1.298965264 |
| 3 | 2 | 0.08 | 1.296157871 |
| 4 | 2 | 0.12 | 1.295541373 |
| 19 | 3 | 0.144 | 1.291189659 |
| 448 | 5 | 0.14304 | 1.289980830 |

## 参考文献

- [第6稿](../FibonacciSix.pdf) 第2、4、12章と [付属資料](../FibonacciSix.zip) の previous/fifth_primitive.md および previous/fifth_target.md。
- I. M. Gessel, L. Lv, G. Xin, Y. Zhou, [A unified elementary approach to the Dyson, Morris, Aomoto, and Forrester constant term identities](https://people.brandeis.edu/~gessel/homepage/papers/forrester.pdf), Theorem 1.1。第3節では通常のダイソンの定数項恒等式を使い、その漸化式も記した。式 (7) は両向きに同じ範囲の積を使うので、標準の $q$ 版と積の添字が異なる。
