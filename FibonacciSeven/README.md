# フィボナッチ数の逆数和と補助多項式の高さ

2026年12月15日　[第6稿](../FibonacciSix.pdf) の続稿・研究ノート（未査読）

**全項の逆数和 $S=\sum_{j\ge1}1/F_j$ の超越性、および $\inf_e\lambda_e=0$ は未証明である。** 今回は、原点で要求される 5 進非消滅を示し、次数とともに相殺の条件を増やせる補助多項式を構成した。小さい高さを持つ全解に共通する長い零点軌道の排除は残る。本稿は紙上の証明と有限計算からなり、Lean による形式検証は行っていない。

## 到達点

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

## 高次の構成が与える値

$\kappa=3/\pi^2$ として、今回の結果は

$$
 0\le\gamma=\lim_{e\to\infty}\lambda_e
 \le 1+\kappa-\frac{(1/2-\kappa)^2}{4(7/12+\kappa/3)}
 =1.289930820399\ldots
$$

である。第6稿第4章から得る極限の上界は $1+\kappa-0.0012=1.302763550927\ldots$ だった。今回の構成では $e$ 個の添字の全ての対に積因子を置く。距離が $s$ 未満の二つの展開次数があればその項が消え、有限和の添字を小さい順に並べると $0,s,\ldots,(e-1)s$ 以上となる。一方で共役側の最大項は同符号で残る。このため、今回の分母とトレースを採用した族では右辺がそのまま極限値の下限になる。これを $\gamma$ の下界と解釈することはできない。

## 残る零点軌道

$T$ を大きく固定し、$e$ を十分大きく固定してから $W$ を大きくする。[bridge.md](bridge.md) の (1) の全解に対し、$\gamma>0$ ならば少なくとも

$$
 1+\left\lfloor W/(40Te)\right\rfloor
$$

個の連続する共通零点があり、各点での重複度は $\lfloor(e+1)\exp(-T)\rfloor$ 以上となる。原点上の枝だけを理由にこの結論を免れる場合はなくなった。上位係数が同稿 (9) の整除性を一つでも破れば、$|z-1|_5<1$ にある共通軌道が必要となる。この軌道の排除が未解決である。零点数の上界が $W$ に比例するだけでは、上の必要条件と両立する。

## 検算方法

リポジトリのルートで次を実行する。Python 3.10 以上の標準ライブラリだけを使う。整数演算の検査に assert を用いるので最適化を有効にしない。

```bash
set -eu
cd FibonacciSeven
python3 check_origin.py
python3 check_dyson.py
python3 check_lower.py
python3 check_orbit_count.py
```

- [check_origin.py](check_origin.py) は有理数行列で 5 例を検算する。同じ長さ 47 の条件でも次数上限 $(10,7)$ では単項式還元が存在せず、$(15,5)$ では $z^{15}$ を得る例を含む。一様定理は十分大きい $W$ に対する主張である。
- [check_dyson.py](check_dyson.py) は $2\le e\le5$ の 5 例、合計 115 組の相殺条件、整係数性、法 5 の単元、初めて非零となる係数を検査する。$e=5,s=1,m=25$ の例では $P(1,0)\equiv4$、零位数は 255 である。漸近上界の丸めも有理数で確認する。
- [check_lower.py](check_lower.py) は 13 個の有理数による下界を検証する。
- [check_orbit_count.py](check_orbit_count.py) は有限体上で 400 例の列の一次独立性を調べる。

有限計算は各証明の補助であり、漸近的な主張の根拠は各章の論証にある。第6稿の定義や引用箇所はリポジトリ直下の PDF と ZIP に対応する。
