# 関連する定理の仮定と全項和との関係

[第6稿](../FibonacciSix.pdf) と [付属資料](../FibonacciSix.zip) に加え、[論文目録](../CONTENTS.md)、[形式化の一覧](../lean/formalization.yaml)、[Alpöge 氏らの公開資料](../alpoge/README.md) から、この問題に関連する命題と証明の範囲を調べた。以下の最近のプレプリントで主張されている新しい定理は、今回の各補題の仮定に含めていない。

## 1　全項和と部分列

$F_1=F_2=1,\ F_{n+2}=F_{n+1}+F_n$ とし、$S=\sum_{n\ge1}1/F_n$ と置く。[Duverney, Suzuki, Tachiya, Remark 1.1](https://arxiv.org/pdf/1908.07290#page=3) は André-Jeannin による無理性と Bundschuh、Väänänen による $S\notin\mathbb Q(\sqrt5)$ を整理している。これらは一般の有限次数を排除する主張ではない。

[Elsner, Shimomura, Shiokawa の序論](https://www.impan.pl/shop/en/publication/transaction/download/product/83465) にある全添字の偶数べき、奇数添字の任意の正整数べきについての超越性は、全添字の一乗を含まない。また [Nguyen の定理](https://arxiv.org/abs/2009.02446) の応用例では $n_{k+1}/n_k\ge c>2$ を仮定する。$n_k=k$ では比が 1 に収束する。

## 2　テータ関数の対数微分

[Theta.lean](../lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/Theta.lean#L123-L158) の定義と H_rec に対応する式は

$$
 P(q,X)=\prod_{a\ge0}(1-Xq^a),\qquad
 H(q,X)=-X\partial_X\log P(q,X)
       =\frac{X}{1-X}+H(q,qX).
$$

$q=-\phi^{-2},\ t=\phi^{-1}$ では $f(z)=\sqrt5 H(q,tz)$ である。この関係は今回もパデ近似の移動に使える。一方、[Adelic comparison for tensors and Hodge filtrations の積表示](../preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L11400-L11416) に現れる $X$ 依存の両側積は $P(q,X)P(q,q/X)$ である。これに $-X\partial_X\log$ を施すと

$$
 H(q,X)-H(q,q/X)
$$

となる。$q/t=-t$ なので $X=t$ で $\sqrt5$ 倍すると

$$
 S-f(-1)=2\sum_{j\ge1}\frac1{F_{2j-1}}.
$$

従ってこの対数微分の超越性を使っても、$S$ だけの超越性は導けない。$S$ が代数的なら $f(-1)$ は超越的である、という含意までは得られる。

[Arithmetic tensor geometry の小行列式の評価](../preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L432-L482) は、実数側の誤差と整除性を同時に使う第6稿第5章の発想と関わる。[第382系列の形式化範囲](../lean/docs/382.md) には一般のテンソル評価やモノドロミー定理が Comparator の命題に含まれない旨が明記されている。また [シャニュエル予想の命題](../lean/ComparatorChallenges/Schanuel.lean#L40-L41) は有限個の数とその指数関数値の関係を扱う。上の片側無限積の対数微分がその有限個の関係から得られるという追加の論証は見つからなかった。

## 3　有効部分空間定理

[EffectiveSubspace.lean](../alpoge/arithmetic/Arithmetic/project-11/src/Statements/EffectiveSubspace.lean) の exists_hyperplane_of_singleBound は、各素点における一次独立性、局所積の不等式、明示的な高さの閾値を満たす一つの非零ベクトル $x$ に対して、高さを抑えた非零ベクトル $y$ で $y\cdot x=0$ となるものを与える。[公開検証記録](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html) とも照合した。

第5稿の previous/fifth_alpoge.md では評価点ごとに超平面を替える降下を調べている。今回の [共通零点の問題](bridge.md) は、次数と高さの上限を満たす**全ての解を同時に**扱う。個々の $x$ に対する超平面があるだけでは、全ての小さい解に共通する軌道の排除や、同稿 (9) に反する上位係数の存在は従わない。

## 4　スコーレム問題への帰着を妨げる事実

[SkolemProblem.lean](../alpoge/arithmetic/Arithmetic/project-03/src/Statements/SkolemProblem.lean) の対象には定係数線形漸化式が現れる。ここでは軌道上の値の列そのものにその定理を使えない理由を示す。

**命題.** $R(z,Y)\in\mathbb C(z,Y)$ が $Y$ に依存し、$\alpha\in\mathbb C$ とする。$T_m=f(1)-f(q^m)$ とすれば、十分大きい $m$ で定義される

$$
 u_m=R(q^m,\alpha-T_m)
$$

は、非自明な多項式係数線形漸化式を満たさない。任意の無限等差部分列でも同じである。

**証明.** $f(z)=\sqrt5\sum_{a\ge0}tq^az/(1-tq^az)$ は相異なる単純極を無限個持つので $\mathbb C(z)$ 上超越的である。したがって $g(z)=R(z,\alpha-S+f(z))$ の分母は恒等的に零にならず、$g$ は原点で有理型である。$g$ が有理関数なら分母を払って $f$ の非自明な代数方程式を得るので不可能である。特にローラン展開 $\sum_{k\ge k_0}c_kz^k$ の非零係数は無限個ある。

$\sum_{i=0}^l a_i(m)u_{m+i}=0$ と仮定し、$A(X,U)=\sum_i a_i(X)U^i$ を非零の多項式とする。$A(X,q^k)$ が $X$ の多項式として零になる $k$ は有限個しかない。よって $c_k A(X,q^k)$ が非零となる最小の $k$ が存在する。漸化式にローラン展開を入れて $q^{mk}$ で割ると

$$
 c_k A(m,q^k)=O\big((1+m)^{\deg_X A}|q|^m\big).
$$

右辺の評価は原点の十分小さい固定半径での絶対収束から従う。左辺は非零多項式であり矛盾する。等差部分列 $m=m_0+hj$ では $q$ を $q^h$、$g(z)$ を $g(q^{m_0}z)$ に替える。□

この命題は、異なる多項式 $R$ を次数ごとに選べる場合の有限な連続零点の長さを制限しない。有限の軌道には別に [既約因子の鎖による評価](orbit_count.md) を用いる。
