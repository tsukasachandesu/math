# 固定因子の異なる根を同時に使う合同条件

添付 A『FibonacciSeven_research.md』§5 の原始素因子による検査では、同じ剰余類への訪問を $n=\lceil 2e/M\rceil$ 回取る。この節では固定因子の次数を $d$ とし、異なる訪問の間で因子が還元後に重なる可能性を終結式で評価する。**$n=\lceil 2e/(dM)\rceil$ 回の訪問で指数 $\lceil M/2\rceil$ を確保でき、失う法の対数は周期 $u$ 当たり $O(\log u)$ 以下**となる。ここで $d,e,M$ と固定因子は $u$ に依存しない。以下は紙上の証明である。

## 1　仮定と結論

$F_1=F_2=1,\ F_{j+2}=F_{j+1}+F_j$ とする。$\phi=(1+\sqrt5)/2,\ t=\phi^{-1},\ q=-t^2,\ K=\mathbb Q(\sqrt5)$ とし、$T_0=0$ と

$$
 T_{i+1}-T_i=\sqrt5\,\frac{tq^i}{1-tq^i}\qquad (i\in\mathbb Z)
$$

で $T_i$ を定める。整数多項式 $P(z,Y)$ の $Y$ 次数を高々 $e$ とする。$G\in\mathbb Q[Y]$ は次数 $d\ge1$ の固定した首一多項式である。正整数 $M$、非負整数 $J$ を取り、全ての $|i|\le J$ と $0\le k<M$ について

$$
 G(Y+T_i)^{M-k}\mid (D_z^{[k]}P)(q^i,Y)
       \quad\text{in } K[Y] \tag{C1}
$$

を仮定する。$D_z^{[k]}P(z,Y)=[V^k]P(z+V,Y)$ はハッセ微分である。根の分離性は仮定しない。添付 A の式 (6) で $Y$ 微分を零階とした場合が (C1) である。**$k=0$ の固定因子条件だけでは、以下の帰納に必要な $k>0$ の仮定は得られない。**

$u$ に対し、$F_u$ で初めてフィボナッチ数を割る素数 $\ell\ne2,5$ の全てを、$F_u$ を割る冪まで集めた正整数を $B_u$ とする。空積は $1$ とする。訪問回数 $n$ は正整数とし

$$
 s=\left\lceil M-\frac{e}{nd}\right\rceil>0,\qquad
 u\not\equiv2\pmod4,\qquad nu\le 2J+1 \tag{C2}
$$

とする。$s$ を上式より小さい正整数に替えてもよい。

**命題。** $G,n,M$ のみで決まる非零多項式 $R\in\mathbb Z[X]$ が存在する。十分大きい全ての $u$ について (C1)–(C2) の下で

$$
 B'_u=\frac{B_u}{\gcd(B_u,|R(u)|)},\qquad
 \boxed{P\in(B'_u,z^u-1)^s\quad\text{in }\mathbb Z[z,Y].} \tag{C3}
$$

特に $\log(B_u/B'_u)=O_{G,n,M}(\log(2u))$ である。$R(u)$ が素因子 $\ell$ で割れても、$F_u$ に含まれる $\ell$ の冪のうち余った部分は使える。

## 2　移動を素数冪で比較する

$\ell\mid B_u$ とし、$h=v_\ell(F_u)$ とする。$E=K(\mathrm i),\ \mathrm i^2=-1$ の $\ell$ 上の素点で完備化し、整数環を $\mathcal O$、付値を $v(\ell)=1$ で規格化する。$\ell\ne2,5$ では非分岐である。ビネの公式 $F_k=\phi^k(1-q^k)/\sqrt5$ より、剰余体での $q$ の位数は $u$、$v(q^u-1)=h$ である。$K$ の共役は $q$ を $q^{-1}$ に移すため $u\mid\ell-1$ または $u\mid\ell+1$ である。従って $\ell\ge u-1$ であり、$u$ を十分大きく取れば $G$ の係数と、以下で現れる固定した分母は全て $\ell$ 進整または単元として扱える。

法 $\ell^h\mathcal O$ で $q^u=1$ である。$4\mid u$ の場合には $q^{u/2}\equiv-1$ であり、$t^u=(-q)^{u/2}\equiv-1$ となる。$u$ が奇数の場合には $t^{2u}\equiv-1$ なので $t^u\equiv\mathrm i$ または $-\mathrm i$ となる。いずれも二つの候補の差が単元であるため、剰余体で選んだ根が法 $\ell^h$ でも使える。従って

$$
 t^u\equiv \xi,\qquad \xi\in\{-1,\mathrm i,-\mathrm i\},\qquad
 c_\xi=\sqrt5\,\frac{\xi}{1-\xi}.
$$

$\xi-1$ は単元なので全ての移動の分母も単元である。$q^j$ の $u$ 個の剰余類は互いの差が単元であり、$\prod_{j=0}^{u-1}(1-q^j X)\equiv1-X^u$ が法 $\ell^h$ で成立する。対数微分を取り $X=tq^r$ とすれば、全整数 $r$ と $j\ge0$ について

$$
 T_{r+ju}-T_r\equiv j c_\xi u\pmod{\ell^h\mathcal O}. \tag{C4}
$$

## 3　終結式が測る精度の損失

各 $0\le j<j'<n$ と各 $\xi$ について

$$
 Q_{\xi,j,j'}(X)=
  \operatorname{Res}_Y\!\big(G(Y),G(Y+(j'-j)c_\xi X)\big)\in E[X]
$$

とする。二つの多項式が共通根を持つには $(j'-j)c_\xi X$ が $G$ の根の差の一つに等しくなければならない。従って $Q_{\xi,j,j'}$ は零多項式ではない。固定正整数 $C$ を選んで分母を払い、

$$
 R(X)=C\prod_{\xi\in\{-1,\mathrm i,-\mathrm i\}}
          \prod_{0\le j<j'<n}
          \prod_{\sigma:E\hookrightarrow\mathbb C}
          \big(\sigma Q_{\xi,j,j'}(X)\big)^{M^2}\ \in\mathbb Z[X]
$$

とする。$\sigma$ は係数に作用する。$n=1$ なら $R=1$ と取れる。以下では $R(u)\ne0$ で、$C$ と全ての固定分母が $\ell$ 進単元になるほど $u$ が大きいとする。$E/\mathbb Q$ はガロア拡大なので、この積は選んだ局所体の中で計算できる。

$[-J,J]$ の一つの剰余類に含まれる最初の $n$ 個の添字を $r+ju,\ 0\le j<n$ とする。(C2) によりどの剰余類でも取れる。$k<s$ に対して

$$
 C_j(Y)=G(Y+T_{r+ju})^{M-k},\qquad N_k=nd(M-k)
$$

とする。次数 $<N_k$ の多項式を各 $C_j$ による剰余に送る写像を、単項式基底で正方行列 $A_k$ にする。このとき

$$
 \det A_k=\pm\prod_{0\le j<j'<n}\operatorname{Res}(C_j,C_{j'}).
$$

実際、定義域の基底を $\big(\prod_{j<i} C_j\big)Y^l,\ 0\le i<n,\ 0\le l<\deg C_i$ に替える。首一性により基底変換は単位三角形である。剰余写像はブロック三角形になり、対角ブロックは $\mathcal O[Y]/(C_i)$ 上での $\prod_{j<i}C_j$ の乗算となる。その行列式は首一多項式に対する終結式の積である。

$L_\ell=v_\ell(R(u))$ と書く。$L_\ell\ge h$ なら (C3) の法にこの素数は残らないため、$L_\ell<h$ の場合だけ考える。(C4) と終結式の平行移動不変性により

$$
 \det A_k\equiv\pm\prod_{j<j'}Q_{\xi,j,j'}(u)^{(M-k)^2}
                  \pmod{\ell^h\mathcal O}.
$$

右辺の付値は $L_\ell$ 以下である。実際、右辺に現れる因子は全て $R(u)$ の積に含まれ、他の因子も整である。よって $\det A_k\ne0,\ v(\det A_k)\le L_\ell$ となる。余因子行列の成分は整なので、全ての剰余が $\ell^a$ で割れるなら、入力の各係数は少なくとも $a-L_\ell$ の付値を持つ。

## 4　微分次数についての降下

$\gamma=q^r,\ \gamma_j=q^{r+ju}$ と書き、

$$
 P(\gamma+V,Y)=\sum_{a\ge0}P_a(Y)V^a,\qquad P_a\in\mathcal O[Y]
$$

と展開する。$\gamma_j-\gamma$ は $\ell^h$ で割れる。$k=s-1,\ldots,0$ の順に

$$
 v(P_k)\ge (s-k)(h-L_\ell) \tag{C5}
$$

を示す。多項式の付値は係数の最小付値で、零多項式では $+\infty$ とする。ハッセ微分の式

$$
 (D_z^{[k]}P)(\gamma_j,Y)
  =P_k(Y)+\sum_{a>k}\binom ak(\gamma_j-\gamma)^{a-k}P_a(Y)
$$

で、左辺は (C1) により $C_j$ で割れる。右辺の和の各項の付値は

$$
 (a-k)h+\max(s-a,0)(h-L_\ell)
 \ \ge\ (s-k)(h-L_\ell)+L_\ell
$$

以上である。ここでは $a<s$ の項に帰納仮定を用いた。首一整多項式による剰余は係数付値を下げない。従って $P_k$ の全剰余についても同じ下界が成り立つ。$k<s$ より $k<M-e/(nd)$ であるから $\deg P_k\le e<N_k$ となる。前節の余因子評価で $L_\ell$ だけ失い (C5) が従う。

これで $P\in(\ell^{h-L_\ell},z-q^r)^s$ が各剰余類で成立した。異なる剰余類のイデアルは互いに素で、法 $\ell^{h-L_\ell}$ で $\prod_r(z-q^r)\equiv z^u-1$ である。中国剰余定理を適用して $P\in(\ell^{h-L_\ell},z^u-1)^s$ を得る。最後に $z^u-1$ での反復除法により、各係数が所定の素数冪で割れる条件として整数環に戻せる。全ての $\ell$ について合わせると (C3) である。□

## 5　未知の固定因子に依存しない検査

$P=\sum a_{ij}z^iY^j$ と書く。整数 $0\le k<s,\ 0\le r<u,\ 0\le j\le e$ に対し

$$
 A_{k,r,j}=\sum_{b\ge k}\binom bk\,a_{bu+r,j}
$$

と置くと (C3) は $(B'_u)^{s-k}\mid A_{k,r,j}$ が全て成り立つことと同値である。これは $z^{bu+r}=z^r(1+(z^u-1))^b$ と展開し、$z$ 次数が $u$ 未満の係数ごとに調べればよい。$G$ が未知でも

$$
 D_{k,r,j}=\frac{B_u^{\,s-k}}{\gcd(B_u^{\,s-k},|A_{k,r,j}|)}
      \le |R(u)|^{s-k}
$$

が必要になる。よって $d\ge4$ だけを使う場合、

$$
 n=\left\lceil\frac{e}{2M}\right\rceil,\qquad
 s=\lceil M/2\rceil,\qquad nu\le2J+1
$$

と共通に選べる。このとき $e,M$ を固定して $u\to\infty$ とし、どれか一つの $\log D_{k,r,j}/\log u$ が非有界となる列を作れれば、同じ固定因子による (C1) を排除できる。添字と $P$ は列の各段階で変えてよい。単に $D_{k,r,j}>1$ となる例だけでは、未知の $R(u)$ による損失を除外できない。

## 6　高さに直したときの効果と限界

例として $J=\lfloor\delta W/e\rfloor,\ \delta>0$、$\deg_z P=O(W)$、$P(1,Y)\ne0$ とし、$G,n,M,e,\delta$ を固定する。$U=\lfloor(2J+1)/n\rfloor$ とする。原始素因子の積について

$$
 \sum_{\substack{u\le U\\u\not\equiv2\pmod4}}\log_\phi B_u
 =\frac{5}{2\pi^2}U^2+O(U\log^2(2U)).
$$

この式は次のように確かめられる。$u>1$ に対して $\prod_{j\mid u}F_j^{\mu(u/j)}=\phi^{\varphi(u)}\Phi_u(q)$ であり、$\mu$ はメビウス関数、$\varphi$ はオイラー関数、$\Phi_u$ は円分多項式である。$|q|<1$ より $\log_\phi|\Phi_u(q)|=O(1)$ である。$\ell\ne2,5$ で $F_j$ を初めて割る添字を $j_0$ とすれば、二項展開より $v_\ell(F_{j_0 b})=v_\ell(F_{j_0})+v_\ell(b)$ である。従って上の積で $j_0=u$ 以外に寄与するのは $u/j_0$ が $\ell$ の正冪のときだけで、その付値は $1$ である。この寄与の対数は合計 $O(\log(2u))$ である。$2,5$ は $v_\ell(F_j)=O(\log(2j))$ で足りる。実際、剰余体における $q$ の位数の倍数について、固定回数だけ $\ell$ 乗して $v_\ell(q^k-1)>1/(\ell-1)$ に入れば、その後は $\ell$ 乗ごとに付値が $1$ 増える。従って $2,5$ の誤差の総和は $\sum_{u\le U}\sum_{j\mid u}O(\log(2j))=O(U\log^2(2U))$ である。最後に $\sum_{u\le U}\varphi(u)\sim3U^2/\pi^2$ から $u=2v,\ v$ 奇数の寄与を引く。$\varphi(2v)=\varphi(v)$ と $\sum_{v\le X,\ v\ {\rm odd}}\varphi(v)=2X^2/\pi^2+O(X\log(2X))$ を使う。どちらの和も $\varphi(v)=\sum_{a\mid v}\mu(a)v/a$ を足せば誤差 $O(X\log(2X))$ で得られる。

異なる $u$ の $B_u$ は互いに素で、除いた法の対数の総和は $O_{G,n,M}(U\log(2U))$ である。$P(1,Y)$ の一つの非零係数には十分大きい全ての対象 $u\le U$ の $(B'_u)^s$ が入る。この係数の絶対値は $(1+\deg_zP)H(P)$ 以下なので

$$
 \frac{e\log_\phi H(P)}{W^2}
 \ \ge\ \frac{10s\delta^2}{\pi^2 n^2e}-o(1).
$$

$d$ を使える場合、$n=\lceil2e/(dM)\rceil,\ s=\lceil M/2\rceil$ とすると、$dM\le e$ の範囲で下界の規模は $d^2\delta^2(M/e)^3$ となる。添付 A §5 の選択 $n=\lceil2e/M\rceil,\ s=\lceil dM/2\rceil$ では $d\delta^2(M/e)^3$ である。新しい評価は訪問回数を減らして使える周期を広げる。依然として $M/e$ が指数的に小さい設定ではこの高さ下界は弱い。原点の消滅条件と所定の高さを両立する多項式で、上記の非有界な違反を実現することが残る。
