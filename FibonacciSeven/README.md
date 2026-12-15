# フィボナッチ数の逆数和と補助多項式の高さ

2026年12月15日　[第6稿](../FibonacciSix.pdf) の続稿・研究ノート（未査読）

> [続稿の研究ノート](../FibonacciEight/README.md)では、固定共通因子と動く共通零点の判定、5変数の補助多項式を使う別の十分条件、Lean で検証した補題をまとめた。

**全項の逆数和 $S=\sum_{j\ge1}1/F_j$ の超越性および $\gamma=\inf_e\lambda_e=0$ は未証明である。** $\gamma>0$ の場合に必要な共通零点の位置と長さを絞った。上位係数に関する仮定を外し、両方向の移動を可能にした。別の構成から $\gamma<1.260582$ を得た。三次以下の代数的数による近似にも一様な下界を与える。以下は紙上の証明で、5 進付値に関する一部の補題を Lean で検証した。

## 今回の結果

| 問題 | 結果 | 証明 |
|---|---|---|
| 共通零点の位置 | $\gamma>0$ なら必ず $5\mid g(1)$。射影次数だけが大きい場合を排除 | [gauss_orbit.md](gauss_orbit.md) |
| 共通軌道の長さ | $T$ に依存しない $c_\gamma>0$ で $N\ge2\lfloor c_\gamma W/e\rfloor+1$。無限遠の局所環、代数性から必要になる共通因子も評価 | [orbit_length.md](orbit_length.md) |
| 高さの上界 | フィボナッチ数の階乗と最小公倍数の増分を使い、$\gamma<1.260582$ | [dyson_refinement.md](dyson_refinement.md) |
| 三次以下の近似 | 次数が高々 3 の代数的数 $\alpha$ とそのマハラー測度 $M(\alpha)$ に対して $\lvert S-\alpha\rvert\gg M(\alpha)^{-108}$ | [cubic.md](cubic.md) |
| 関数と特殊値 | $f(z),f(-z)$ とそれらの導関数の代数的独立性、指定された論文と Lean 命題の仮定を確認 | [comparison.md](comparison.md) |
| Lean 4.34.1 | フィボナッチ数とその階乗の 5 進付値、中央項の一意性と単元判定 | [DysonDigits.lean](DysonDigits.lean) |

## 前提とする第7稿の結果

| 問題 | 結果 | 証明 |
|---|---|---|
| 原点を含む円板の補間 | 枝の距離の仮定を取り除き、還元を単項式 $z^d$ にできる。高さの制限は別に扱う | [origin.md](origin.md) |
| 小さい整数解への移行 | $\gamma>0$ なら、指定範囲の全解に共通する原点以外の零点軌道が必要。さらに上位係数の 5 進付値による条件を導出 | [bridge.md](bridge.md) |
| 高次の相殺 | 任意の $e\ge2$ でパデ近似の積の多重和を構成。$\lambda_2<1.298966$、$\lim_{e\to\infty}\lambda_e<1.289931$。この具体的な族の限界も計算 | [dyson.md](dyson.md) |
| 固定次数の下界 | 第6稿第5章の下界を各 $e\ge3$ で厳密に改善。$3\le e\le15$ の数値下界を有理数で検証 | [lower.md](lower.md) |
| 連続する零点 | 二次数 $(r,d)$ で $N\le3rd+d^2+r+d$。調和和の有限体上の補間に必要な点数を $13J^2$ に削減 | [orbit_count.md](orbit_count.md) |
| 既存の定理との関係 | テータ関数の積の対数微分、有効部分空間定理、スコーレム問題の仮定を照合 | [scope.md](scope.md) |

## 高さ判定

$F_1=F_2=1,\ F_{j+2}=F_{j+1}+F_j,\ \phi=(1+\sqrt5)/2$ とし、$f(z)=\sum_{j\ge1}z^j/F_j$ と置く。整数係数多項式 $P$ の係数の絶対値の最大値を $H(P)$ とし、

$$
 \deg_zP\le n,\qquad \deg_YP\le e,\qquad
 \operatorname{ord}_0P(z,f(z))\ge2n+1,\qquad
 P(1,Y)\not\equiv0\pmod5
$$

の下で $e\log_\phi H(P)/n^2$ の最小値を取る。その $n\to\infty$ での下極限を $\lambda_e$ とし、$\gamma=\inf_{e\ge1}\lambda_e$ と書く。第5稿の高さ判定（[付属資料](../FibonacciSix.zip) の previous/fifth_target.md）は

$$
 [\mathbb Q(S):\mathbb Q]=d<\infty\quad\Longrightarrow\quad
 \lambda_e\ge1/d\quad(e\ge1)
$$

である。従って $\gamma=0$ は超越性の十分条件となる。逆向きの含意は使わない。

この下限は実は極限である。$r$ を固定し $E=kr+s,\ k\ge1,\ 0\le s<r$ とする。$\lambda_r$ の下極限を実現する列の $k$ 乗を、次数上限 $(kn,E)$ で使える。$P(1,Y)$ の法 5 の像は積で非零のまま、零位数は $k(2n+1)$ 以上である。また $H(P^k)\le((r+1)(n+1)H(P))^k$ なので $\lambda_E\le E\lambda_r/(kr)$ となる。先に $E\to\infty$ とし、次に $r$ について下限を取れば $\limsup_E\lambda_E\le\gamma$ となる。

## 残る零点軌道

$T$ を十分大きく固定し、次に $e$ を十分大きく固定してから $W$ を大きくする。[bridge.md](bridge.md) の (1) の集合を $\mathcal P$ とし、$t=\phi^{-1},\ q=-t^2$ とする。$T_0(x)=0$ とし、$T_{i+1}(x)-T_i(x)=\sqrt5\,tq^i x/(1-tq^i x)$ と置く。

$\gamma>0$ なら $c_\gamma=\min(1/32,\gamma/4)$ として、$|x-1|_5<1$ となる点 $(x,\beta)$ が各 $W$ に対し存在し、**全ての** $P\in\mathcal P$ が

$$
 (q^i x,\beta-T_i(x)),\qquad |i|\le\lfloor c_\gamma W/e\rfloor
$$

でそれぞれ重複度 $p=\lfloor(e+1)\exp(-T)\rfloor$ 以上の零点を持つ。$\beta=\infty$ も含む。従来の $M=\lfloor W/(40Te)\rfloor$ については、$2M+1$ 点に制限すると、有限の $\beta$ がない場合に無限遠の局所環が満たすべき条件をさらに強くできる。[証明と量化の順序](orbit_length.md) を参照されたい。

同稿の命題 4 により、$S$ が次数 $D$ 以下の代数的数ならば $(1,S)$ を通る共通軌道が必要である。$D\ge4,\ T\ge20\sqrt D$ のとき、少なくとも $|i|\le\lfloor W/(De)\rfloor$ で、$W$ を変えても同じ最小多項式の $p$ 乗が各移動後の特殊化を割る。こうした共通因子を全ての有限次数で排除する証明は得ていない。

同稿第4–5節では $z$ 次数を小さくし、高さの上限を緩めた族 $\mathcal P(a)$ も扱う。$a=1/(10\sqrt D),\ T\ge20D^{3/4}$ では共通因子が必要な範囲が少なくとも $|i|\le\lfloor13W/(20e\sqrt D)\rfloor$ となる。$a=2/T$ では $\gamma>0$ から、正負両方向への移動幅の下界 $\lfloor\min(1/10,\sqrt\gamma/5)W/e\rfloor$ を得る。

## 高次の構成が与える値

$\kappa=3/\pi^2$ とする。[dyson.md](dyson.md) の対称な積は、距離が $s$ 未満の二つの展開次数がある項を消す。このときの分母とトレースを固定した具体的な族では、極限値の下限は $1+\kappa-(1/2-\kappa)^2/(4(7/12+\kappa/3))=1.289930820399\ldots$ であった。

[新しい重み](dyson_refinement.md) では、一次式にフィボナッチ数の階乗を掛けた後、共通因子を取り除く。法 5 で残る項を一つにするため、中心の添字を $2\cdot5^{b+c}-1$ に変更した。同稿の (2) の関数 $B$ によって

$$
 0\le\gamma=\lim_{e\to\infty}\lambda_e
 \le B(287776/10^6)<1.260582
$$

となる。この上界は $\gamma$ が正である可能性を残す。

## 検算方法

リポジトリのルートで次を実行する。Python 3.10 以上の標準ライブラリだけを使う。整数演算の検査に assert を用いるので最適化を有効にしない。

```bash
set -eu
cd FibonacciSeven
python3 check_origin.py
python3 check_dyson.py
python3 check_lower.py
python3 check_orbit_count.py
python3 check_gauss_orbit.py
python3 check_dyson_refinement.py
python3 check_cubic.py
```

- [check_origin.py](check_origin.py) は有理数行列で 5 例を検算する。同じ長さ 47 の条件でも次数上限 $(10,7)$ では単項式還元が存在せず、$(15,5)$ では $z^{15}$ を得る例を含む。一様定理は十分大きい $W$ に対する主張である。
- [check_dyson.py](check_dyson.py) は $2\le e\le5$ の 5 例、合計 115 組の相殺条件、整係数性、法 5 の単元、初めて非零となる係数を検査する。$e=5,s=1,m=25$ の例では $P(1,0)\equiv4$、零位数は 255 である。漸近上界の丸めも有理数で確認する。
- [check_lower.py](check_lower.py) は 13 個の有理数による下界を検証する。
- [check_orbit_count.py](check_orbit_count.py) は有限体上で 400 例の列の一次独立性を調べる。
- [check_gauss_orbit.py](check_gauss_orbit.py) は差商の積と合成の公式、付値とローラン係数、余因子表示で次数を下げる計算、軌道の長さに関する定数比較を検算する。
- [check_dyson_refinement.py](check_dyson_refinement.py) は新しい重みの 6 例と 121 組の相殺条件、数値上界の丸めを確認する。
- [check_cubic.py](check_cubic.py) は区分積分、定数比較、奇数 $h\le501$ での丸めと、有限の 5 例での整係数性を確認する。

[DysonDigits.lean](DysonDigits.lean) は Lean 4.34.1 の `Init` だけを使用する。リポジトリのルートで同版を選んで次を実行できる。

```bash
lean -DwarningAsError=true FibonacciSeven/DysonDigits.lean
```

`central_product_unit` は整数商の存在と分母の付値、`central_coefficient_unit` は整数商の存在を仮定する。それらを与える共通因子の構成、解析的評価、共通零点の定理は形式化に含まない。

有限計算は各証明の補助であり、漸近的な主張の根拠は各章の論証にある。第6稿の定義や引用箇所はリポジトリ直下の PDF と ZIP に対応する。
