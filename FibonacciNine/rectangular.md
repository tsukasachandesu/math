# 二つの次数を別々に選んだパデ近似と部分和の分母

$F_0=0,\ F_1=1,\ F_{r+2}=F_{r+1}+F_r$,
$S_m=\sum_{j=1}^m 1/F_j$, $S=\lim S_m$ と置く。
[第7稿の対角パデ近似](../FibonacciSeven/dyson.md)を長方形の次数に拡張し、
部分和を引いたときの分母の主項を求める。分母の主項は、**隣接する二つの有理数の共通分母**についてのものである。
以下は未査読の紙上の論証である。

## 1　結論

$\phi=(1+\sqrt5)/2,\ t=1/\phi,\ q=-t^2,\ \kappa=3/\pi^2$ とし、対数の底を $\phi$ とする。
$F_k!=\prod_{j=1}^k F_j,\ D_k=\operatorname{lcm}(F_1,\ldots,F_k)$, $F_0!=D_0=1$ とする。
$m\ge n\ge1$ に対し

$$
 \begin{aligned}
 C_{m,n,k}&=(-1)^{k(k+1)/2}
    \frac{F_{m+n-k}!}{F_{m-k}!\,F_{n-k}!\,F_k!},\\
 a_{m,n}&=\sum_{k=0}^n C_{m,n,k},
 & b_{m,n}&=\sum_{k=0}^n C_{m,n,k} S_{m-k},\\
 c_{m,n}&=b_{m,n}-S_m a_{m,n},
 & d_{m,n}&=b_{m,n}-(S_m+S_n)a_{m,n}
 \end{aligned}
$$

と定める。$x=b,c,d$ に対し $L(x)$ は $x_{m,n}$ と $x_{m+1,n}$ をともに整数にする最小の正整数とする。

**定理 1.** $a_{m,n}$ は整数であり、

$$
 a_{m,n} b_{m+1,n}-a_{m+1,n} b_{m,n}=\frac{(-1)^{mn}}{F_{m+1}} .
 \tag{1}
$$

$m>n$ のとき、左辺の $(m+1,n)$ を $(m,n+1)$ に替えれば右辺は $(-1)^{mn}/F_{n+1}$ になる。
$m\ge n\to\infty$ において一様に

$$
 a_{m,n}\sim \frac{\prod_{j\ge0}(1-tq^j)}{\prod_{j\ge1}(1-q^j)}
                  \phi^{mn},\qquad
 |a_{m,n}S-b_{m,n}|\asymp \phi^{-mn-m-n}.
 \tag{2}
$$

**定理 2.** $L(b)\mid D_{m+1}$, $L(c)\mid D_n$, $L(d)\mid D_n$ であり、全ての $m\ge n\ge1$ で

| 共通分母 | 対数 |
|---|---|
| $L(b)$ | $\kappa m^2+O(m\log(2m))$ |
| $L(c)$ | $\kappa n^2+O(m\log(2m))$ |
| $L(d)$ | $\tfrac56\kappa n^2+O(m\log(2m))$ |

特に $m/n$ が有界なら、部分和をもう一つ引くことによる対数の節約は
$n^2/(2\pi^2)+O(m\log(2m))$ である。$c,d$ で近似する対象はそれぞれ $S-S_m$, $S-S_m-S_n$ になる。
元の $S$ に戻す段階で部分和の分母が現れる。従って、表の最終行をそのまま $S$ の有理近似の改善に使うことはできない。

## 2　部分分数と隣接行列式

$\gcd(F_i,F_j)=F_{\gcd(i,j)}$ を使う。これは加法公式と $\gcd(F_i,F_{i+1})=1$ から従う。
従って任意の素数冪を初めて含む添字を $u$ とすると、その素数冪を含む添字の集合は正の $u$ の倍数全体である。
各素数冪の出現回数を数えると、フィボナッチ数の二項係数

$$
 {m\brack k}_F=F_m!/(F_k!\,F_{m-k}!)
$$

は整数である。$|C_{m,n,k}|={m\brack k}_F{m+n-k\brack m}_F$ だから $a$ の整数性と $L(b)$ の整除が従う。
さらに $m-k<i\le m$ とする。$F_i$ を割り $D_k$ を割らない素数冪の初出添字 $u$ は $k$ より大きく、

$$
 \lfloor m/u\rfloor-\lfloor(m-k)/u\rfloor-\lfloor k/u\rfloor=1 .
$$

よって $F_i\mid D_k{m\brack k}_F$。$S_{m-k}-S_m$ に出る全ての分母にこれを用いると $L(c)\mid D_n$ が分かる。
$L(d)$ の整除も従う。

$g_j=\prod_{l=1}^j(1-q^l)$, $g_0=1$ と置く。ビネの公式より

$$
 t^{mn} C_{m,n,k}=(-t)^k q^{k(k-1)/2}
       \frac{g_{m+n-k}}{g_{m-k}g_{n-k}g_k}.
 \tag{3}
$$

従って次の恒等式が成り立つ。

$$
 \sum_{k=0}^n\frac{t^{mn-k} C_{m,n,k}}{1-Tq^{-k}}
 =(-1)^n q^{-n(n+1)/2}
   \frac{\prod_{j=m+1}^{m+n}(T-q^j)}
        {\prod_{k=0}^n(1-Tq^{-k})}=:R(T).
 \tag{4}
$$

実際、両辺に $1-Tq^{-k}$ を掛けて $T=q^k$ と置くと (3) の $t^{-k}$ 倍になる。両辺は無限遠で消える。

$A_{m,n}(z)=\sum_k C_{m,n,k}z^k$, $B_{m,n}(z)=(A_{m,n}(z)f(z))_{\le m}$,
$f(z)=\sum_{i\ge1} z^i/F_i$ とする。$A(1)=a,\ B(1)=b$ である。
$U_{m,n}=A_{m,n}f-B_{m,n}$ とすると、$r>m$ で $[z^r]U_{m,n}=\sqrt5\,t^{r-mn}R(q^r)$ である。
従って $r=m+1,\ldots,m+n$ で消え、

$$
 [z^{m+n+1}]U_{m,n}
   =\sqrt5\,t^{m+n+1-mn} q^{mn}g_m g_n/g_{m+n+1}.
$$

$A_{m,n}B_{m+1,n}-A_{m+1,n}B_{m,n}=A_{m+1,n}U_{m,n}-A_{m,n}U_{m+1,n}$
は次数が高々 $m+n+1$ である。最後の表示からこの次数未満の係数が零になり、この次数の係数は
$A_{m+1,n}(0)[z^{m+n+1}]U_{m,n}=(-1)^{mn}/F_{m+1}$ となる。
$z=1$ と置けば (1) である。$(m,n+1)$ でも同じ計算でよい。

全ての $g_j$ は正で上下から正の絶対定数で抑えられる。
(3) で項ごとに極限を取り、オイラーの積展開を使えば (2) の最初の式を得る。
実際、各項は定数倍を除き $t^{k^2}$ 以下であり、極限の和は
$g_\infty^{-1}\sum_{k\ge0}(-t)^k q^{k(k-1)/2}/g_k$ である。
$r>m+n$ で $R(q^r)/q^{mn}$ は正であり、(4) で分子から各 $-q^j$ を取り出せば
この比も上下から正の絶対定数で抑えられる。残りの係数を足すと (2) の後半を得る。

## 3　古典的な対数の近似

$A\ge B\ge0$ とし、ここでは通常の整数の二項係数と調和数を使う。
$H_j(Z)=\sum_{v=1}^j Z^v/v$ と置く。

$$
 \begin{aligned}
 h_l&=(-1)^l\binom Bl\binom{A+B-l}B,\\
 J(Z)&=\sum_{l=0}^B h_l Z^l,\qquad
 K(Z)=\sum_{l=0}^B h_l Z^l H_{A-l}(Z).
 \end{aligned}
$$

**補題.** $A\ge1$, $\zeta^4=1$ とする。$J(\zeta)$ と $K(\zeta)$ は零でない。
$B\ge1$ なら

$$
 K(\zeta)-J(\zeta)H_A(\zeta)\ne0,\qquad
 K(\zeta)-J(\zeta)(H_A(\zeta)+H_B(\zeta))=0
       \ \Longleftrightarrow\ \zeta=1.
 \tag{5}
$$

この補題は[第6稿付属資料](../FibonacciSix.zip)の previous/fourth_alpoge.md で使われた対角の場合の
ガウス求積の議論を拡張し、差も評価する。

まず $J(1)=1$ と $K(1)=H_A(1)+H_B(1)$ を確かめる。
不定元 $x$ について

$$
 \begin{aligned}
 \sum_l(-1)^l\binom Bl\binom{A+B-l+x}B&=1,\\
 \sum_l(-1)^l\binom Bl\binom{A+B-l+x}{A-l}&=\binom{A+x}A.
 \end{aligned}
$$

第1式は $B$ 次差分である。第2式は $(1-Z)^B(1-Z)^{-B-x-1}$ の $Z^A$ の係数比較である。
$x=0$ で第1式から $J(1)=1$ を得る。両式を微分して $x=0$ と置いた後、第2式から第1式を引くと
$K(1)-H_B(1)J(1)=H_A(1)$ を得る。

$\zeta=-1,\pm\mathrm i$ とする。$|H_j(\zeta)|\ge1/2$ が全ての $j\ge1$ で成立する。
$-1$ では交代和、$\pm\mathrm i$ では虚部の交代和を使えばよい。
$B=0$ なら $J=1$, $K=H_A$ なので、以下 $B\ge1$ とする。

$$
 X^B J(1/X)=\frac{X^{B-A}}{B!}
      \left(\frac{d}{dX}\right)^B(X^A(X-1)^B)
$$

は区間 $[0,1]$ の測度 $X^{A-B}dX$ で次数 $B$ 未満の多項式と直交する。部分積分を $B$ 回行えばよい。
従って相異なる $B$ 個の根 $x_j\in(0,1)$ を持つ。実際、区間内で符号が変わる根だけの一次因子の積が
次数 $B$ 未満なら、これとの積分が非零になってしまう。特に $J(\zeta)\ne0$ である。

$x_j$ に対するラグランジュ基底の積分を $w_j$ と置く。次数 $2B-1$ 以下の多項式は
直交多項式で割った余りを積分すればよいので、積分は $\sum_j w_j P(x_j)$ になる。
ラグランジュ基底の二乗に適用すると $w_j>0$ である。
形式級数 $\sum_{v\ge1}Z^v/v$ は

$$
 H_{A-B}(Z)+ Z^{A-B+1}\int_0^1\frac{X^{A-B}}{1-ZX}\,dX
$$

に等しい。積分をこの求積公式で置き換えると、次数 $A+B$ まで一致する。
置き換えた有理式に $J$ を掛けると次数 $A$ 以下の多項式になる。
次数 $A$ までの係数を照合すればそれは $K$ である。従って

$$
 K(\zeta)/J(\zeta)-H_A(\zeta)
   =\zeta^{A+1}\sum_j\frac{w_j x_j^B}{1-\zeta x_j}.
$$

和の実部は正である。また $|1-\zeta x_j|>1$ なので右辺の絶対値は
$\sum_j w_j x_j^B=1/(A+1)\le1/2$ より小さい。これで残りの主張も従う。

## 4　初出添字ごとの合同式

$p\ne2,5$ を素数、$u$ を $p\mid F_u$ となる最小の正整数、$h=v_p(F_u)$ とする。
$p$ の上の局所体に移り、付値を $v_p(p)=1$ で規格化する。
$q$ の剰余体での位数は $u$ である。共役が $q$ を逆元に移すため $u\mid p\pm1$ である。
$q^u\equiv1\bmod p^h$ より $t^u$ と法 $p^h$ で合同な 4 乗根 $\zeta$ がある。
必要なら $\mathrm i$ を添加しておく。$u$ が奇数なら $\zeta^2=-1$ である。
$u$ が偶数なら $q^{u/2}\equiv-1\bmod p^h$ より $\zeta=(-1)^{u/2+1}$ である。
特に

$$
 \zeta=1\quad\Longleftrightarrow\quad u\equiv2\bmod4.
 \tag{6}
$$

ここでは $2\sqrt{m+1}<u\le m+1$, $u\nmid m+1$ とする。
$m=Au+r,\ n=Bu+s,\ 0\le r,s<u$ と書く。$A+B<p$ が成立し、$A\ge1$ である。
$J,K$ は第3節でこの $A,B$ を使ったものとする。次の合同式を得る。

$$
 \begin{aligned}
 t^{mn}a_{m,n}&\equiv J(\zeta)U,\\
 t^{mn}F_u b_{m,n}&\equiv \zeta^{-1}K(\zeta)U
       \pmod {p^h},
 \end{aligned}
 \qquad
 U=\sum_{\substack{0\le c\le\min(r,s)\\r+s-c<u}}
   (-t)^c q^{c(c-1)/2}
          \frac{g_{r+s-c}}{g_{r-c}g_{s-c}g_c}.
 \tag{7}
$$

実際、$k=lu+c,\ 0\le c<u$ と書く。(3) の $g$ の比において、$u$ の倍数に対応する因子が分母より分子に多ければ
法 $p^h$ で消える。各因子 $1-q^{ju}$ は $1\le j\le \lfloor(m+n)/u\rfloor<p$ の範囲でちょうど付値 $h$ を持つからである。
倍数の個数が等しいのは、$m-k,n-k,k$ の下位の桁の加法に繰り上がりがないときであり、
これは (7) の $c$ の条件と同値である。そのとき $0\le l\le B$ の全てが使える。
完全な $u$ 項の組ごとに、倍数以外の因子の積は $g_{u-1}$ と合同で打ち消し合う。
倍数の因子は $(1-q^{ju})/(1-q^u)\equiv j$ を使うと
$\binom Bl\binom{A+B-l}B$ を残す。$k$ を $u$ 増すごとに
$(-t)^k q^{k(k-1)/2}$ は法 $p^h$ で $-\zeta$ 倍される。
また $F_u/F_{ju}\equiv\zeta^{j-1}/j$ だから、$F_u S_{m-k}\equiv\zeta^{-1}H_{A-l}(\zeta)$ となる。
以上で (7) を得る。

$F_u c$ と $F_u d$ では (7) の $K$ をそれぞれ
$K-J H_A$, $K-J(H_A+H_B)$ に替えればよい。
$m+1$ でも $A,B$ は変わらない。二つの $U$ の少なくとも一つは単元である。
実際、(7) の二つの列をそれぞれ共通の列
$(J,\zeta^{-1}K)^{\mathsf t}$ の $U$ 倍と $p^h$ 倍の誤差に分ける。
共通の列の倍同士の行列式は厳密に零であるから、両方の $U$ が $p$ で消えれば行列式の付値は $h+1$ 以上になる。
これは (1) よりその付値が $v_p(F_u/F_{m+1})=h$ であることに反する。

## 5　分母の集計

$\rho_u=D_u/D_{u-1}$ と置く。第2節の素数冪の数え上げから $F_j=\prod_{u\mid j}\rho_u$ なので、
メビウス反転と $\log F_j=j+O(1)$ により
$\log\rho_u=\varphi(u)+O(\tau(u))$ である。
ここで $\varphi$ はオイラー関数、$\tau$ は約数の個数を表す。従って

$$
 \log D_N=\kappa N^2+O(N\log(2N)),\qquad
 \sum_{\substack{u\le N\\u\equiv2\bmod4}}\log\rho_u
   =\frac{\kappa}{6}N^2+O(N\log(2N)).
 \tag{8}
$$

第2式は $\varphi(2v)=\varphi(v)$（$v$ は奇数）と
$\sum_{v\le X,\ v\ \mathrm{odd}}\varphi(v)=2X^2/\pi^2+O(X\log(2X))$ による。
後者は $\varphi(v)=\sum_{d\mid v}\mu(d)v/d$ を代入し、奇数の和と
$\sum_{d\ \mathrm{odd}}\mu(d)/d^2=8/\pi^2$ を使えば得られる。

以下で除外する素数の $D_{m+1}$ への対数寄与は合計 $O(m\log(2m))$ である。

* $2,5$ は $\log F_j=O(m)$ だけで十分である。
* $u\le 2\sqrt{m+1}$ なら、初出のべきまでの寄与は $\sum_{u\le 2\sqrt{m+1}}\log F_u=O(m)$ である。
  それを超える部分は $v_p(F_{ju})=h+v_p(j)$ より、各素数で $O(\log(2m))$ である。
  この等式は $1-q^{ju}$ に対する奇素数での付値の持ち上げから従う。
  この範囲の素数の個数は $\log\prod_{u\le 2\sqrt{m+1}}F_u=O(m)$ で抑えられる。
* それ以外で $u\mid m+1$ なら、寄与は $\log F_{m+1}=O(m)$ 以下である。

残りの範囲では $D_{m+1}$ の $p$ の指数は $h$ である。$L(b)$ には (7) と単元となる $U$ により
少なくとも $h-\min(h,v_p(K(\zeta)))$ 回の $p$ が現れる。$L(c),L(d)$ では $u\le n$ に限って考え、
$K$ を第4節の差に替える。$L(d)$ のときに限り、(5), (6) により $u\equiv2\bmod4$ の場合は $p$ の指数が零になる。

各非零の場合について、$h$ から失う指数の対数寄与を $u$ ごとに足すと $O(A+B)$ である。
実際、評価に使う非零の値に $\operatorname{lcm}(1,\ldots,A)$ を掛けるとガウス整数になり、
その絶対値の対数の上界は二項係数の評価とチェビシェフの評価から $O(A+B)$ となる。
各 4 乗根に対するこれらの非零ガウス整数のノルムの積が、損失分の積の倍数になる。
$\sum_{u\le m+1}(A+B)=O(m\log(2m))$ だから、(8) から定理 2 を得る。□

[有理数による検算](check_rectangular.py)では行列式、差の分母、(5) と (7) の比の合同式を有限範囲で確認する。
漸近式の証明は上記の評価による。
