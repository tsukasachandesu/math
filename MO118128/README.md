# 指数関数と正接の準周期連分数

[MathOverflow 118128](https://mathoverflow.net/questions/118128)（Wolfgang）・[Left to Solve](https://lefttosolve.com/p/mo-118128)　｜　未査読の研究ノート

**主張**　有理数 $r\ne 0$ に対し、$e^r$ の正則連分数が準周期的になるための必要十分条件は $2/r\in\mathbb Z$ である。

例えば $e^{2/3}$ は条件を満たし、$e^{3/2}$ と $e^3$ は満たさない。必要性の鍵は、同じ実数を近似する二つの行列積を比較して、片方の有理成分の分母を多項式で抑えることにある。$2/r$ の既約分母が素因数 $\ell$ を持つとき、Lambert 展開の第 $\ell^h$ 段でこの上界に反する。

## 定義と各節の結論

正則連分数 $x=[a_0;a_1,a_2,\ldots]$ が**準周期的**であるとは、ある $N\ge 0$ と $p\ge 1$ に対し、整数 $b_i$ と非負整数 $s_i$ が存在して

```math
a_{N+kp+i}=b_i+ks_i
\qquad(k\ge 0,\ 0\le i<p)
```

となることをいう。$p$ を準周期、$s_i$ を増分と呼ぶ。定数ブロックは、正の増分を持つ項から次に正の増分を持つ項までの間に並ぶ、増分ゼロの項全体を指す。周期の境界をまたいでも一つと数える。

| 節 | 主張 |
|---|---|
| [有理指数の必要性（H3）](exponents.md) | $e^r$ の準周期性から $2/r\in\mathbb Z$ を導く。逆向きは H1 と逆数の操作で従う。 |
| [一次分数変換（H1・H2）](transforms.md) | $e^{2/n}$ の変換では定数ブロックは偶数長で、正の増分の比は有理数の平方になる。$\tan(1/n)$ の変換では定数ブロックは奇数長になる。 |
| [有理数倍の $e$（H4）](multiples.md) | 互いに素な正整数 $u,v$ に対し $(u/v)e$ の最短準周期が偶数であることと $u+v$ が奇数であることは同値。最大定数項は $2uv-1$ である。 |

H1・H2 では $n$ は正整数、変換は $x\mapsto (ax+b)/(cx+d)$ で、$a,b,c,d$ は整数、$ad-bc\ne0$ とする。どちらにも正の増分を持つ項がある。

## 出典と検証の範囲

[命題の定義](https://github.com/lefttosolve2/open-math-agents/blob/680acc0a819fe31e88db1f39dd839f50c430f5d4/statements/mo-118128.lean)と[四つの部分問題への帰着](https://github.com/lefttosolve2/open-math-agents/blob/680acc0a819fe31e88db1f39dd839f50c430f5d4/reductions/mo-118128.R1.lean)に沿って整理した。[H1](https://github.com/lefttosolve2/open-math-agents/blob/680acc0a819fe31e88db1f39dd839f50c430f5d4/proofs/mo-118128.R1.H1.lean)、[H2](https://github.com/lefttosolve2/open-math-agents/blob/680acc0a819fe31e88db1f39dd839f50c430f5d4/proofs/mo-118128.R1.H2.lean)、[H4](https://github.com/lefttosolve2/open-math-agents/blob/680acc0a819fe31e88db1f39dd839f50c430f5d4/proofs/mo-118128.R1.H4.lean) については、Open Math Agents で公開された Lean 証明を参考にし、ここでは行列と合同式による議論を記す。H3 の比較行列による論証は本稿で提示する証明案であり、独立した査読と Lean による形式検証は済んでいない。

同じリポジトリの [Alpöge らの有効 Roth 定理の定式化](../alpoge/arithmetic/Arithmetic/project-11/src/Statements/EffectiveRoth.lean) と [円周率の無理数度に関する原稿](../preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/build/main.tex) も参照した。本稿の比較では、同じ超越数に向かう二つの有理近似から行列式を作る。両資料の結論は仮定しない。

### 有限範囲の検算

このディレクトリで Python 3.10 以降を使い、次を実行する。外部パッケージは不要である。

```sh
python3 check.py
```

[検算コード](check.py) は Lambert 展開の係数と素数冪での付値、二種類の符号に対する行列の分解、$1\le u,v\le 32$ の互いに素な 647 組についての最大定数項と周期の偶奇を調べる。最短準周期の検算では、一周期の長さを $L$ とし、位置 $i+tL$ での部分商を $b_i+t s_i$ と書く。絶対位置を変数にして一次式を表すと、傾きと切片の $L$ 倍は $(s_i,Lb_i-i s_i)$ となる。この組の列の最短周期を求める。一般の場合の証明は各節に記す。

## 補足　Fermat の最終定理との関係

原質問にある $x^r+y^r+z^r=0$ は、通常の実数べきでは $r=2$ に非自明な実数解がない。この式と区別して、**正の有理数** $x,y,z$ に対する $x^r+y^r=z^r$ を考える。これは上の四命題の範囲外だが、同じ条件 $2/r\in\mathbb Z$ が現れる。

負の指数は逆数で処理できるので、$r=p/q>0$ を既約分数とする。$A=x/z,\ B=y/z$ と置くと $\alpha=A^{p/q},\ \beta=B^{p/q}$ は正で $\alpha+\beta=1$ である。$\mathbb Q(\alpha,\beta)$ の任意の複素埋め込み $\sigma$ について $|\sigma(\alpha)|=\alpha,\ |\sigma(\beta)|=\beta$ であり、和が 1 であるから三角不等式の等号条件により両者は正の実数のまま固定される。従って $\alpha,\beta$ は有理数である。

$\gcd(p,q)=1$ なので各素数で付値を取れば $A,B$ は有理数の $q$ 乗である。分母を払うと正整数解 $a^p+b^p=c^p$ を得る。逆にこの解から $x=a^q,y=b^q,z=c^q$ を取れる。$p=1,2$ にはそれぞれ $(1,1,2),(3,4,5)$ があり、$p\ge3$ には Fermat の最終定理により解がない。従って条件は $p\mid 2$、すなわち $2/r\in\mathbb Z$ となる。
