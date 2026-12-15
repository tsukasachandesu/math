# 法3で固定因子の候補を絞る

添付『FibonacciSeven_research.md』§§3–5 の移動と『Fibonacci_research.md』§2 の階数判定を合わせる。固定因子の次数が法3で下がる場合、特に定数まで下がる場合を含めて扱う。以下の $G$ は最小多項式であり、[曲線の章](curve.md)の偶数項級数とは別の記号である。

## 1　なぜ三つの移動を取るのか

[重複度の章](barrier.md)の (9) を満たすパラメータを固定する。$S$ の次数が $d\le D$ であると仮定し、整数係数の原始最小多項式を $G$ とする。[第7稿の三次以下の近似評価](../FibonacciSeven/cubic.md)を使うと $d\ge4$ である。これを使わずに以下で $4$ を $1$ としてもよい。$b=M_B$ と置く。第7稿の弱い指数 $b=p$ と [同稿の命題4](../FibonacciSeven/orbit_length.md)だけから出発することもできる。

$P\in\mathcal P(a)$、$r=\deg_Y P$、$m=\lfloor\delta W/e\rfloor$ とする。全次数 $<b$ の微分が同じ中心で消えるので、$0\le j<b,\ |i|\le m$ で

$$
 G(Y)^{b-j}\ \mid\ (D_z^{[j]}P)(q^i,Y-T_i(1))\quad
 \text{in }\mathbb Q(\sqrt5)[Y]. \tag{1}
$$

ここで $D_z^{[j]}P=[v^j]P(z+v,Y)$。$\mathbb Q(\sqrt5)$ 上の最小多項式の根での消滅に加え、共役が $q^i,T_i(1)$ を $q^{-i},T_{-i}(1)$ に移すことと区間の対称性を使う。従って $\mathbb Q$ 上の最小多項式の全ての根が対象になる。

$3$ は $\mathbb Q(\sqrt5)$ で惰性素数で、剰余体は $\mathbb F_9=\mathbb F_3[\omega]$, $\omega=\overline{\sqrt5}$, $\omega^2=-1$ である。$t=\phi^{-1}$、$q=-t^2$ は $1-\omega,-\omega$ に還元される。$q$ の像の位数は 4 で、$t^4\equiv-1$ だからどの移動にも極はない。一周期の和は

$$
 \overline{T_4(1)}=\omega\sum_{j=0}^3\frac{\bar t\bar q^j}{1-\bar t\bar q^j}
 =\omega\frac{4\bar t^4}{1-\bar t^4}=\omega .
$$

中央の等式は $1-X^4=\prod_{j=0}^3(1-\bar q^j X)$ の対数微分による。$m\ge4$ なら $i=0,\pm4$ が使える。$A_j=\overline{(D_z^{[j]}P)(1,Y)}$ と置くと

$$
 \bar G^{b-j}\mid A_j(Y),\ A_j(Y+\omega),\ A_j(Y-\omega). \tag{2}
$$

$G$ は首一とは限らないが、係数のガウスノルムは 1 である。乗法性から (1) の商は3進整で、還元しても (2) が成立する。特に中心 $i=0$ の商 $Q_j$ は還元後も $A_j=\bar G^{b-j}Q_j$ を満たし、非零なら $\deg Q_j\le r-d(b-j)$ である。$\deg\bar G=d$ は使っていない。

## 2　次数低下を含む必要条件

任意の $A\in\mathbb F_3[Y]$ に対して $Z=Y^3+Y$ とし、

$$
 A(Y)=C_0(Z)+YC_1(Z)+Y^2C_2(Z)
$$

と書く。$Y^3=Z-Y$ で次数を下げられ、三項の次数が法3で異なるので一意である。$Y\mapsto Y\pm\omega$ は $Z$ を変えない。$1,Y,Y^2$ の三点での評価行列は行列式が非零定数のヴァンデルモンド行列である。従って三移動が生成するイデアルは三成分が生成するイデアルと同じであり、その首一最大公約式は

$$
 \gcd(A(Y),A(Y+\omega),A(Y-\omega))=
 \big(\gcd(C_0,C_1,C_2)\big)(Y^3+Y).
$$

右辺は三成分のベズー等式に代入すればよい。全て零なら双方零とする。重根や標数を超える冪にもこの議論は有効である。

異なる $W$ も含む有限個の $P_i$ から $A_i=\overline{P_i(1,Y)}$ を作り、零でないものを少なくとも一つ含むとする。$H$ は全ての三成分 $C_{i,j}$ の首一最大公約式、$r_i=\deg_Y P_i$ とする。(2) の $j=0$ と商の次数から

$$
 \boxed{\quad db\le \min_{A_i\ne0}(r_i-\deg A_i)+3\deg H .\quad} \tag{3}
$$

実際、$b\deg\bar G\le 3\deg H$ であり、各非零行で $b(d-\deg\bar G)\le r_i-\deg A_i$。例えば $H=1$ でも全行の次数が大きく落ちる場合はこの検査だけでは足りない。

全ての $C_{i,j}$ の係数行を零で埋めてそろえた行列の $\mathbb F_3$ 階数を $\rho$ とする。最大次数を $L$ とすれば $\rho\le L-\deg H+1$ であり、$\max\deg A_i\ge3L$。従って

$$
 \boxed{\qquad 3(\rho-1)+db\le e .\qquad} \tag{4}
$$

特に一つの $W$ で高い階数を得る必要はない。$e,b$ を固定して、任意の下限 $W_0$ に対し $W\ge W_0$ の有限個の行で (3) か (4) の $d=4$ を破れば十分である。小さい $W$ に固定した行が必要な場合は使えない。

## 3　一回の検査に一つの線形形式で足りる

未知の $\bar G$ を候補に含めず、次の有限リストを使える。

- **次数が全て失われる場合。** $\deg\bar G=0$ なら、全ての $A_0$ の $Y^\ell$ 係数が $\ell>e-4b$ で零となる。いずれかを非零にすればよい。
- **次数が残る場合。** $\bar G$ の根を $\alpha$ とし、$\beta=\alpha^3+\alpha$ の $\mathbb F_3$ 上の首一最小多項式を $J$ とする。$\deg J\le d\le D$ である。(2) より各 $A_j$ の三成分全てが $J^{b-j}$ の倍数となる。実際、$Y^3+Y-\beta=(Y-\alpha)((Y-\alpha)^2+1)$ で第二因子は $\alpha$ で単元である。従って各成分が $\beta$ で少なくとも $b-j$ 重消える。有限体上の既約式は分離的であるから主張が従う。

従って、次数 $1,\ldots,D$ の各首一既約式 $J\in\mathbb F_3[Z]$ に対して、一つでも $0\le j<b$ の成分を選び、$J^{b-j}$ で割った余りの一係数を非零にすれば、その候補は排除される。$j=0$ だけに限定しても十分条件である。各余り係数は **もとの整数係数に関して法3で線形** である。前者の次数検査と後者の全候補のそれぞれで、任意に大きな $W$ で成功すれば、次数 $D$ 以下の代数性を排除できる。成功する $W$ や $P$ は候補ごとに違ってよい。これに向けた短い解の問題を[格子の章](lattice.md)で扱う。

例えば $A=Y^3+Y$ では $H=Z$ で、三移動を全てとっても因子が残る。$A'=Y(Y^3+Y+1)$ は単独では $H'=Z+1$ が残る。二行を合わせると共通の圧縮した因子は 1 となる。これらは還元後の例で、原点条件を課した解の存在例ではない。

## 4　検証した範囲

[OrbitThree.lean](OrbitThree.lean) の `invariant3`, `triple_test`, `compress_order`, `ternary_bound` が平行移動、点での位数と一行の不等式を扱う。[TernaryGCD.lean](TernaryGCD.lean) の `ternaryEquiv`, `ternary_gcd_test`, `ternary_family_test`, `ternary_family_bound` は三成分の座標変換、最大公約式に関する同値と (3) の任意の基準行に対応する。体に $\omega$ がある場合の定理なので $\mathbb F_9$ で使い、三成分と首一最大公約式は $\mathbb F_3$ からの拡大で不変である。(1) から (2) への数論的移行、階数評価、必要な解の存在は紙上の部分である。[check_three.py](check_three.py) は有限体で直接検算する。
