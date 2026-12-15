# 第16稿　短い整数解の法 5 での位置

2026年12月16日　研究ノート・未査読

**第15稿 (85) の所定の量化条件での同時成立、従ってこの方法によるフィボナッチ数の全項逆数和の超越性の証明は未完である。** 本稿では、短い解を実際に使った法 5 の階数下界、解の存在に必要な次数の制約、(85) と同値な双対距離の極限、共通零点を許す十分条件を示す。

## 問題と新しい評価

$F_1=F_2=1$, $F_{j+2}=F_{j+1}+F_j$, $f(z)=\sum_{j\ge1}z^j/F_j$, $B_i(P)=[Y^i]P(z,f(z)+Y)$ とする。$H(P)$ は最大係数絶対値である。[第15稿 §5](../FibonacciFifteen/README.md) では、任意に小さい $0<\tau\le1/40$ に対して整数 $1\le p\le e$ を**固定**し、無限に多くの $n$ で二次数 $(n,e)$ 以下の同じ非零整数係数多項式 $P$ に
$$
 \operatorname{ord}_0 B_i(P)\ge5n\quad (0\le i<p),\qquad
 \frac{e\log_2H(P)}{n^2}\le\tau,
 \qquad \frac{s_b(P)}n<\frac{\tau}{50}(p/e)^2 \tag{85}
$$
を課したい。ここで $J=\lfloor\tau n/e\rfloor$, $h=\lceil p/2\rceil$ とし、$5^{b+1}$ は
$((p-h+1)J-\lceil\sqrt{pJ}\rceil)/(e+1)$ 以下で最大の 5 の冪である。$s_b$ は $P(z,5^{-b}y)$ を 5 の冪倍して最小付値を 0 とし、法 5 に還元した後の $z=1$ における位数で、全ての $y$ 係数の最小値を取る。

$T=\log((e+1)/p)$, $c=\zeta(3)\log_2\phi/\pi^2$ とする。$\log$ は自然対数である。最初の二つの制約の下で $s_b$ を最小化した値を $S_n$ とする。

| 結果 | 何を制御したか |
|---|---|
| [原点補間 (87)–(88)](local.md) | 高さを外すと、$e\ge51p$ で指定された $b$ のまま $s_b=0$ が可能。幅 $k\le n/2$ の像の次元は $(e-51p+3)k$ 以上 |
| [短い解の階数 (89)–(90)](bounds.md) | 各 $\tau,e,p$ を固定して $n$ の上極限を取り、次に $\tau T^2\to\infty$ とすると $\limsup_n S_n/n\le(384c+o(1))/(\tau T^2)$ |
| [必要条件 (91)–(93)](bounds.md) | 高さの条件だけでも、$\tau\to0$ で $\liminf\tau T^2\ge288c$ が必要 |
| [量化条件と双対距離 (94)](normal.md) | (85) は $p=1$、変数変換後の整係数性、$5\nmid P(1,0)$ まで要求しても同値。さらに一つの行についての極限に同値 |
| [有理階数と還元の差](example.md) | 同じ接触条件と高さを満たす解の部分族で、次元と有理階数がほぼ最大で共通因子がなくても、飽和後の法 5 の像が零になる例 |
| [共通零点の局所環](orbits.md) | 軌道ごとの冪零指数が (L) を満たす場合、同じ解で (85) の両条件を $s_b=0$ として達成できる。固定したパラメータでの (L) の無限回成立は未証明 |

(90) からは、独立に指定した $\varepsilon>0$ に対し $s_b/n<\varepsilon$ となる固定した $e$ を選べる。ところが (85) の右辺はその $e$ に依存し、$T$ に関して指数関数的に小さくなる。この差が残っている。

## 双対格子での目標

$n\ge5e^2$ で $b_*=\lfloor\log_5(n/e^2)\rfloor-1$ とし、
$$
 A^*_{a,(i,j)}=[z^a]z^i(5^{b_*} f(z))^j,\qquad
 c^*_{ij}=\mathbf1_{j=0}
 \quad(0\le a<5n,\ 0\le i\le n,\ 0\le j\le e).
$$
$N=(n+1)(e+1)$ とする。[式 (94)](normal.md) により、残る目標は
$$
 \lim_{e\to\infty}\liminf_{n\to\infty}\frac{-e}{n^2}
 \log_2\operatorname{dist}_\infty
 (c^*,\operatorname{row}_{\mathbb R} A^*+5\mathbb Z^N)=0 .
$$
左辺の存在と有限性まで示した。行、法、切断位置は指定されており、短い解の基底を入力に使わない。先に $n\to\infty$ とする順序が必要である。これが零なら (85)、[第15稿 (80)](../FibonacciFifteen/README.md)、[第14稿の定理7](../FibonacciFourteen/README.md)、[第11稿の別稿 (19)](../FibonacciEleven/dual.md) の順に全項逆数和の超越性が従う。超越性から (85) への逆向きは主張しない。

## Lean の補題と格子の文献

- [Alpöge 氏らの LatticeReduction.lean](../alpoge/rh-grh/lean/src/ReciprocityTheory/ReducedBases/LatticeReduction.lean) の `babai` はグラム・シュミット係数を順に丸める。[第14稿 (58)](../FibonacciFourteen/README.md) では双対ベクトルを制御する。[式 (90)](bounds.md) では短い生成元が既にあるので、5 の倍数を引く係数ごとの丸めで十分である。
- [OpenAI の Rank.lean](../lean/OAI/NumberTheory/Transcendence/CurvePeriods/Geometry/Rank.lean) の `Optimal.finrank_flag`、`Spans.cost_binary` は重み付き基底と階数を結ぶ。[Slopes.lean](../lean/OAI/NumberTheory/Transcendence/CurvePeriods/Geometry/Slopes.lean) の `score_max`、`span_of_max` は傾きと最大化空間を扱う。飽和後の還元における階数の値そのものは別途必要である。[第13稿の別稿 §6](../FibonacciThirteen/position.md) に小行列式による定式化がある。
- [Henk–Thiel, Restricted Successive Minima, Theorem 1.2](https://arxiv.org/abs/1302.1407) は有限指数の部分格子を避ける問題を扱う。[Reis–Rothvoss, Propositions 20–21](https://arxiv.org/abs/2303.14605) は共体積と階数から得られるフィルトレーションを記述する。[第13稿の商格子 (68)–(70)](../FibonacciThirteen/quotient.md) と本稿の [部分族の例](example.md) を併せると、有理数体上の階数の情報と還元後の情報を区別する必要が分かる。

## 検算と原稿の対応

第11稿の別稿と第13稿の別稿は、それぞれ [dual.md](../FibonacciEleven/dual.md) と [position.md](../FibonacciThirteen/position.md) として収録した。既存の [第12稿](../FibonacciTwelve/README.md) は同じ式番号を保っている。第14・15稿が参照する (55)–(56) は第13稿の別稿の番号である。

リポジトリのルートから次を実行する。Python 3.12 と SymPy 1.14.0 で検査した。SymPy は第14稿のみ必要である。

~~~sh
python3 -B FibonacciEleven/check_fibonacci_eleven.py
python3 -B FibonacciTwelve/check_fibonacci_twelve.py
python3 -B FibonacciFourteen/check_fibonacci_fourteen.py
python3 -B FibonacciFifteen/check_fibonacci_fifteen.py
python3 -B FibonacciSixteen/check_sixteen.py
~~~

[第16稿の検算](check_sixteen.py) は二項係数行列 8,901 件、実際のフィボナッチ数を用いた有理連立方程式 5 件、二つの首一式による剰余のパラメータ 325 組を扱う。漸近評価および (85) の無限回成立は検査していない。新しい論証は Lean で形式検証していない。
