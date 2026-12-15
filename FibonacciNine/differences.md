# 階乗で割った差分による次数制限の除去

[有限体上の一周期を使う判定](criterion.md)の条件 (1) から $e<p$ を外せる。
素数の標数以上の次数を扱うため、実数で差分を計算し、階乗の因子を消してから還元する。

**条件 $\mathcal O$**　任意の正整数 $D,L$ に対して、素数 $p>\max(5,L)$、
$p\mid F_u$ となる最小の正整数 $u$、正整数 $E$ を一組固定する。
$u$ は奇数または 4 の倍数とする。任意に大きな正整数 $r$ について
ある $n,e$ と二次数が高々 $(n,e)$ の $P\in\mathbb Z[z,Y]$ が存在し、

$$
 \begin{gathered}
 1\le e\le E,\qquad n\ge Der,\qquad \sum_{i,j}|c_{ij}|\le 2^{er^2},\\
 \operatorname{ord}_0 P(z,f(z))\ge 2n+1,\qquad P\notin(p,z^u-1)
 \end{gathered}
$$

を満たす。$p$ と $E$ の大小は問わない。最後の条件は
[係数を指数の剰余類ごとに足す検査](criterion.md#1有限計算で確かめる条件)である。

**条件付き定理**　$\mathcal O$ ならば $S$ は超越数である。
[GeneralCriterion.lean](GeneralCriterion.lean) の transcendental_of_orbitTest に対応する。
$\mathcal O$ を満たす多項式の存在は未証明である。

## 1　剰余体に移せる数

$S$ が代数的と仮定し、[前章第3節](criterion.md#3代数性が強制する厳密な零点)の
$K,D,D_0$ を選ぶ。$L=D_0$ とし、素数 $p$ の上の素イデアルを一つ固定する。
その剰余体を $k$、還元を $\rho$ とする。
$K$ の整数環の元 $b,d$ で $\rho(d)\ne0$ となるものの商 $b/d$ 全体を $R$ と書く。
$R$ 上の還元 $\overline{b/d}=\rho(b)/\rho(d)$ は表示によらない。
[LocalValues.lean](LocalValues.lean) では実数と $k$ の元との関係 Red として扱う。

$0\le l<u$ ごとに、非負整数 $j$ に対して

$$
 U_j=q^{(j+1)u+l},\qquad V_j=f(U_j)
$$

と置く。前章と同じ $a=\bar t$, $z=\bar q$, $C=T_u\ne0$ を使うと

$$
 U_j,V_j\in R,\qquad \bar U_j=z^l,\qquad \bar V_{j+1}-\bar V_j=-C.
$$

十分に大きな $r$ に対して、前章のノルム評価は $0\le j\le E$ の全点で
$P(U_j,V_j)=0$ を与える。$u$ と $E$ はあらかじめ固定したので、ここで使う点は有限個である。

## 2　差分は何回まで還元できるか

$\Delta H(j)=H(j+1)-H(j)$、$D_n H=\Delta^n H/n!$ とする。特に $D_0 H=H$ である。
[Differences.lean](Differences.lean) は、帰納法により

$$
 D_n(FG)(j)=\sum_{i=0}^n D_i F(j)\,D_{n-i}G(j+i)
 \tag{1}
$$

を示す。添字が $j+i$ にずれる点が重要である。

$1-q^u=t^u(2t+1)F_u$ だから $q^u=1+p\lambda$, $\lambda\in R$ と書ける。
従って $U_{j+1}=(1+p\lambda)U_j$ である。また

$$
 \Delta V(j)=-\sum_{s=0}^{u-1}\frac{\sqrt5\,tq^s U_j}{1-tq^s U_j}.
$$

各分母は還元後も非零である。$R$ の定数列と $U$ から、和・積・符号反転および
各項が単元の列の逆数で生成される列の族を考える。この族は $\Delta/p$ で閉じる。
実際、$U$ の場合は $\Delta U/p=\lambda U$、積には (1) の $n=1$ を使える。
添字を一つ進めた列も同じ族に属し、逆数については

$$
 \frac{\Delta(1/H)(j)}p=
 -\frac{\Delta H(j)/p}{H(j)H(j+1)}
$$

を使えばよい。よって $\Delta^n U(j)\in p^n R$、
$n\ge1$ で $\Delta^n V(j)\in p^{n-1}R$ となる。

Legendre の公式により $n\ge1$ で $(p-1)v_p(n!)<n$ である。
特に $p>5$ だから $n\ge2$ なら $v_p(n!)<n-1$ である。
これで $D_nU,D_nV$ はすべて $R$ に値を取り、

$$
 \begin{aligned}
 \overline{D_0 U(j)}&=z^l,&
 \overline{D_n U(j)}&=0 &&(n\ge1),\\
 \overline{D_1 V(j)}&=-C,&
 \overline{D_n V(j)}&=0 &&(n\ge2)
 \end{aligned}\tag{2}
$$

を得る。$p\mid n!$ でも正当な計算である。
[RegularOrbit.lean](RegularOrbit.lean), [LocalFactorial.lean](LocalFactorial.lean),
[Progression.lean](Progression.lean) がここまでを扱う。

## 3　最高次の非零係数を検出する

$P(X,Y)=\sum_{i=0}^e P_i(X)Y^i$ と書く。ある $i$ で $\bar P_i(z^l)\ne0$ と仮定し、
そのような最大の添字を $d$ とする。(1), (2) を繰り返すと

$$
 \overline{D_d(P(U,V))(0)}=\bar P_d(z^l)(-C)^d\ne0. \tag{3}
$$

$i<d$ では $V^i$ の $i$ 階を超える正規化差分が還元後にすべて消え、
$P_i(U)$ も 1 階以上では消える。$i>d$ では $P_i(U)$ が 0 階を含む全階で消える。
$i=d$ で残るのは、$P_d(U)$ に 0 階、$d$ 個の $V$ の各因子に 1 階を割り当てた項だけである。

ところが $d\le E$ なので、$P(U_j,V_j)=0$ が $j=0,\ldots,d$ で成立する。
これらの値の差分である (3) の左辺は零であり、矛盾する。
よって $l$ ごとに $\bar P(z^l,Y)$ は零多項式である。
$z^l$ は $u$ 個の相異なる $u$ 乗根をすべて走るため、$P\in(p,X^u-1)$ となり条件に反する。□

[DifferenceDegree.lean](DifferenceDegree.lean) は (2) 型の性質が積でどう移るかを、
[DifferenceLine.lean](DifferenceLine.lean) は (3) による排除を、
[GeneralCriterion.lean](GeneralCriterion.lean) は代数性の仮定からの全体の含意を検証する。
