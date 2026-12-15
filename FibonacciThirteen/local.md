# 原点の補間と、合同条件を初めて満たす高さの上界

[高さと双対距離](heights.md) の (45)–(50) の記号を用いる。まず高さを制限しない整数核について、変数変換後の低次係数への射影の階数を求める。次に、短い解が張る空間と整数核の**次元の差**を評価する。この二つを比べると、[第12稿](../FibonacciTwelve/README.md) の (43) を通る高さの上界が得られる。

## 1　低次係数への射影

$T\ge24$ を固定し、以下では $n$ を十分大きく取る。

$$
 m=\lceil\exp T\rceil,\qquad e=\lceil T^2\exp T\rceil,\qquad
 W=4n+1,\qquad d=256m,
$$

$$
 v_i=(1-\log(i+1)/T)_+,\qquad w_i=\lceil Wv_i\rceil
 \quad(0\le i\le e).
$$

ここで $2d<e$ である。実際 $\exp T>8$ より $m<(9/8)\exp T$ であり、$512\cdot9/8=24^2$ である。$K_n$ は $\deg_z P\le n$, $\deg_Y P\le e$ の有理係数多項式で

$$
 [z^kY^i]P(z,f(z)+Y)=0\qquad (0\le k<w_i)
$$

を満たすものの空間とする。$N=(n+1)(e+1)$, $r=\dim K_n$, $\Lambda_n=K_n\cap\mathbb Z^N$ とする。$b\ge0$ は整数で

$$
 B=5^{b+1}\le\frac{n}{(e+1)(e+2)},\qquad
 T_bP(z,y)=P(z,5^{-b}y),\qquad \Gamma_b=T_bK_n\cap\mathbb Z^N
$$

と置く。$U\in\Gamma_b$ の $U(1+X,y)$ から、$0\le s<B$, $0\le j\le e$ に対する $[X^sy^j]$ を取り出す。これらの成分を法 5 で還元した写像の階数を $R_b$ とする。法 5 では $z^B-1=(z-1)^B$ なので、$z^B-1$ による剰余の係数を使う [高さと双対距離 §2](heights.md) の目標行と、ここでの係数は可逆な基底変換で移り合う。

**定理7**　上の全ての $b$ に対し、次が成り立つ。

$$
 \boxed{R_b\ge(e+1-256m)B.} \tag{51}
$$

さらに $z$ 次数の上限だけを $\lfloor3n/4\rfloor$ に下げ、その空間で飽和格子を取り直しても同じ下界が成り立つ。$W,w_i,B$ は元の $n$ によるものを使う。両方の空間で、原点の条件の階数は $\sum_i w_i$ である。

証明には [第7稿の原点の補間](../FibonacciSeven/origin.md) と同様に、対数級数に対して右逆を作り、フィボナッチ数の母関数に移す方法を使う。ここでは指数級数を使って $z$ 次数を下げ、変数変換後の誤差も評価する。

## 2　原点での二つの代入

$K=\mathbb Q_5(\sqrt5)$, $\pi=\sqrt5$ とし、$\mathcal O$ をその整数環とする。$|5|_5=1/5$ として、有限個の係数の絶対値の最大をノルムとする。上線は $\pi\mathcal O$ を法とした還元を表す。$\phi=(1+\sqrt5)/2$, $t=1/\phi$, $q=-t^2$ とする。[第12稿 (34)](../FibonacciTwelve/README.md) より

$$
 C=\pi/\log q\in\mathcal O^\times,\qquad
 f(z)=C\log(1-tz)+R(z),\qquad R(z)\in\pi\mathcal O[[z]].
$$

$n/(2m)$ 以下で最大の 5 のべきを $h$ とする。$n/(10m)<h\le n/(2m)$ と $(e+1)(e+2)>10m$ より $W/h\le50m$ かつ $h\ge B$ である。次の変数と級数を使う。

$$
 x=1-tz,\qquad u=hY/C,\qquad g_0=h\log x,\qquad g=hf(z)/C.
$$

$\mathcal A=K[z,v]/(z^W,v^m)$ とし、$a=g_0,g$ について

$$
 \Phi_a(P)=P(z,a(z)+v)\bmod (z^W,v^m)
$$

と置く。$P$ は $z,u$ の多項式である。$a(z)+v$ は商環で冪零なので、$u$ の形式級数にも代入できる。商環では $z$ 次数が $W$ 未満、$v$ 次数が $m$ 未満の代表を使う。積でノルムは両因子のノルムの積以下である。

$z^W$ を法として $\|g-g_0\|\le1/h$ である。$k\ge1$ に対し

$$
 \|g_0^k\|\le\left(\frac{W}{hk}\right)^k
             \le\left(\frac{50m}{k}\right)^k.
$$

実際、各項は正整数 $a_1,\ldots,a_k$ で $\sum a_i<W$ となるものから生じ、絶対値は $h^{-k}\prod a_i$ 以下である。ここで $|h|_5=1/h$, $|1/a_i|_5\le a_i$ と相加相乗平均を用いた。特に $0\le k\le m$ では $\|g_0^k\|\le50^m$ となる。$k>0$ で $k\log(50m/k)$ がこの範囲で増加するためである。

## 3　指数級数で次数を下げる

$E(u)=\exp u$ とする。$\Phi_{g_0}(E)=x^h\exp v$ より、$\Phi_{g_0}((x^h-E)^m)=0$ である。非負整数 $i$ を $i=ah+c$、$0\le c<h$ と書き、$x^i$ を

$$
 D_i(x,u)=x^c\sum_{l=0}^{\min(a,m-1)}
    \binom al(x^h-E(u))^l E(u)^{a-l}
$$

に置き換える。二項展開で省いた項は全て $(x^h-E)^m$ の倍数なので、$\Phi_{g_0}(D_i)=x^i$ である。$D_i$ の $z$ 次数は $mh-1$ 以下である。

$[\ ]_{\le d}$ を $u$ 次数 $d$ 以下への切断とする。$A\in\mathcal A$ に対し、まず

$$
 A(z,u-g_0(z))\bmod z^W=\sum_{i<W,\ j<m} a_{ij}x^i u^j
$$

を作る。$z$ と $x$ の変換は両方向とも整係数であるから、$\max|a_{ij}|_5\le50^m\|A\|$ である。次に

$$
 L(A)=\sum_{i<W,\ j<m}a_{ij}[D_i(x,u)u^j]_{\le d},
 \qquad Q=[(1-x^h\exp(-u))^m]_{\le d}
$$

とする。切断前の $\Phi_{g_0}$ による像はそれぞれ $A$ と $0$ である。後者は $1-\exp(-v)$ が $v$ の倍数であることによる。$L(A)$ と $Q$ の次数上限は共に $(mh,d)$ である。

### 切断による誤差

$D_i u^j$ および $(1-x^h\exp(-u))^m$ は $x^k u^j\exp(au)$、$a\in\mathbb Z$, $0\le j<m$ の整数係数線形結合である。従って $u^\ell$ の係数のノルムは $5^{\ell/4}$ 以下である。これは $\ell\ge j$ なら $v_5((\ell-j)!)\le(\ell-j)/4$ であり、$\|x^k\|\le1$ だからである。

$\ell>d$ の項に $u=g_0+v$ を代入して $v^r$、$0\le r<m$ を取る。$k=\ell-r>255m$ なので各項のノルムは

$$
 5^{\ell/4}\|g_0^k\|
 \le5^{m/4}\left(\frac{50\cdot5^{1/4}m}{k}\right)^k
 \le \tau,\qquad
 \tau=5^{m/4}\left(\frac{75}{255}\right)^{255m}.
$$

$5^{1/4}<3/2$ と $75(75/255)^{255}<1$ から $50^m\tau<1$ である。従って

$$
 \|\Phi_{g_0}L-I\|\le50^m\tau,\qquad
 \|\Phi_{g_0}Q\|\le\tau.
$$

### $g$ への移行と変数変換後の還元

$u$ 次数 $d$ 以下では、冪の差を因数分解すると

$$
 \|\Phi_g-\Phi_{g_0}\|\le h^{-1}(50m)^{d-1}.
$$

切断後は $\|L\|\le50^m5^{d/4}$, $\|Q\|\le5^{d/4}$ である。$T$ を固定すれば $h\to\infty$ なので、

$$
 \eta=\max\{\tau,\ 5^{d/4}h^{-1}(50m)^{d-1}\},\qquad
 \|\Phi_g L-I\|\le50^m\eta<1,\qquad \|\Phi_g Q\|\le\eta
$$

が十分大きい $n$ で成立する。等比級数から $(\Phi_g L)^{-1}$ は存在し、ノルムは1以下である。よって

$$
 Q_* = Q-L(\Phi_g L)^{-1}\Phi_g Q
$$

は $\Phi_g(Q_*)=0$ を満たす。同じ計算で $\Phi_g$ は次数上限 $(mh,d)$ の多項式から $\mathcal A$ への全射である。

$u=h5^{-b}y/C$ とした後のノルムを $\|\ \|_b$ と書く。$|h5^{-b}/C|_5=5^b/h\le1/5$ なので、上記の $5^{\ell/4}$ の評価から、切断した各 $D_i u^j$ と $Q$ のノルムはこの変換後には1以下であり、正の $u$ 次数からの項は全て還元で消える。ゆえに

$$
 \|L(A)\|_b\le50^m\|A\|,\qquad
 \|Q_*-Q\|_b\le50^m\eta<1.
$$

従って $U_*(z,y)=Q_*(z,h5^{-b}y/C)$ は整係数で、

$$
 \overline{U_*}=(1-(1-\bar t z)^h)^m=\bar t^{hm}z^{hm}.
$$

最後の等式には $h$ が 5 のべきであることを使った。特に $z=1$ での値は非零である。

## 4　有理係数の核に戻す

$Q_*(z,hY/C)$ に $Y=f(z)+Y'$ を代入したものは $(z^W,(Y')^m)$ に入る。$w_i\le W$ かつ $i\ge m$ では $w_i=0$ なので、要求した原点の条件を全て満たす。この包含は多項式を掛けても保たれる。

従って

$$
 (z-1)^s y^j U_*(z,y),\qquad 0\le s<B,\quad 0\le j\le e-d
$$

は変換後の有理核 $T_bK_n$ を $K$ に拡大した空間に入る。$z$ 次数は $mh+B-1\le\lfloor3n/4\rfloor$ である。$z=1+X$ での還元を $X^B$ で切ると、$X^sy^j$ 全体に共通の単元 $\bar t^{hm}(1+X)^{hm}$ を掛けたものだから、これらは一次独立である。

$\Gamma_b$ は飽和格子で、その整数基底は $\mathbb Z^N$ の基底に延長できる。従って $T_bK_n$ の $K$ への拡大に入る整係数ベクトルは $\Gamma_b$ の基底の $\mathcal O$ 線形結合である。$\mathcal O/\pi\mathcal O=\mathbb F_5$ なので、上の独立な還元は整数格子の法 5 の像に入る。これで (51) が従う。次数を下げた場合にも同じ基底の議論をその空間で適用できる。

また $\Phi_g$ の全射性は、$u=hY/C$, $v=hY'/C$ という可逆な変数変換によって、原点での $0\le k<W$, $0\le i<m$ の係数を全て指定できることを意味する。その一部だけを出力に残せば $w_i$ の条件についても全射である。係数行列は有理数上定義されているので、体の拡大で階数が変わらないことから $r=N-\sum_i w_i$ を得る。次数を下げた場合にも列数を置き換えればよい。

## 5　高さの上界

$V(H)$ を $\Lambda_n$ のうち高さ $H$ 以下の解が張る有理空間とする。$H_*$ は、この空間に対して [第12稿 (43)](../FibonacciTwelve/README.md) が初めて成立する高さである。$H_{\rm good}$ は非零整数解 $P$ で $s_b(P)<B$ を満たすものの最小高さとする。ここからは $z$ 次数の上限を $n$ に戻す。

$$
 \mathcal E_T=
 \frac{64\log_2\phi}{\pi^2}
 \sum_{0\le i<j\le e}\frac{(v_i-v_j)^3}{(j-i)^2}.
$$

$\log H\asymp n^2$ のとき、[第12稿 (25)](../FibonacciTwelve/README.md) で両辺から $(\sum_i w_i)\log_2 H$ に対応する項を引けば

$$
 \boxed{(r-\dim V(H))\log_2 H\le\mathcal E_T n^3+o_e(n^3).} \tag{52}
$$

ここで $w_i=4nv_i+O(1)$ と、前節で示した原点条件の正確な階数を用いた。

$T_bV(H)\cap\mathbb Z^N$ の法 5 での像は次元 $\dim V(H)$ であり、$\Gamma_b$ の法 5 での像に含まれる。後者の中で低次係数が全て零となる部分空間の次元は $r-R_b$ である。従って $r-\dim V(H)<R_b$ なら $H_*\le H$ となる。

正整数 $D$ を固定する。[第12稿 (30), (41)](../FibonacciTwelve/README.md) に従い

$$
 J=\left\lfloor\frac{n}{(e+1)D^2}\right\rfloor,\qquad
 K_0=J-\lceil\sqrt J\rceil
$$

と置き、$(e+2)5^{b+1}\le K_0$ を満たす最大の $b\ge0$ を選ぶ。このとき $B>K_0/(5(e+2))$ であるから

$$
 \boxed{\limsup_{n\to\infty}\frac{e\log_2 H_*}{n^2}
 \le\frac{5e(e+1)(e+2)D^2}{e+1-256m}\,\mathcal E_T.} \tag{53}
$$

実際、右辺より大きい任意の定数 $a$ について $H=2^{a n^2/e}$ を取る。(52) から $\limsup (r-\dim V(H))/n\le e\mathcal E_T/a$ である。一方 (51) から $\liminf R_b/n\ge(e+1-256m)/(5(e+1)(e+2)D^2)$ であり、前者は後者より小さい。

[高さと双対距離](heights.md) で示す丸めによる倍率 $(5/2)N5^{be}$ の対数は $O_e(\log n)$ である。よって (53) は $H_{\rm good}$ に対しても成り立つ。他方、[第12稿 (29)](../FibonacciTwelve/README.md) を実際の $Y$ 次数 $d'\le e$ の最終行に使えば、$x_0\ge4$, $x_{d'}\le1$ より $\liminf \log_2 H_{\rm good}/n^2\ge 27\log_2\phi/(\pi^2 e^2)>0$ となる。実際、下極限を実現する列から $d'$ が一定の部分列を取ればよい。以上と変換後の双対距離 $\Delta_b$ との比較から、最大の $b$ について

$$
 \boxed{H_{\rm good}=2^{\Theta_{e,D}(n^2)},\qquad
 \Delta_b=2^{-\Theta_{e,D}(n^2)}.} \tag{54}
$$

(51) は許容範囲の全ての $b$ に使えるが、(53) の導出は $B/n$ の正の下界に依存する。小さい $b$ を含む評価は [移動を使う議論](diagonal.md) で扱う。固定した $e,D$ での (54) から、$e$ を大きくしたときの $o(n^2/e)$ は従わない。

## 検算

[check_contact.py](check_contact.py) は、商環での指数級数の恒等式と単項式の置換 361 件を有理数演算で確かめ、切断誤差と次数に使う数値定数を検査する。右逆の存在と漸近評価は上の議論による。
