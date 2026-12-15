# フィボナッチ数の全項逆数和と三次の混合項

[第8稿の双対格子](../FibonacciEight/dual_chain.md)と[第9稿の必要条件](../FibonacciNine/obstruction.md)を引き継ぐ第10稿。未査読の研究ノートである。
$F_1=F_2=1$, $F_{k+2}=F_{k+1}+F_k$ とし、最初の二つの $1$ をともに含む
$S=\sum_{k\ge1}1/F_k$ を扱う。**全項和 $S$ の超越性は未証明である。**

## 三次項について分かったこと

[第8稿 (W1)–(W3)](../FibonacciEight/cubic_window.md) の主例 $p=\nu=64$ で、
$U_i,V_i,M_i$（$i=1,2,4$）を基本変数、496 個の $Y$ を補助変数と呼ぶ。
目標は $g(z)c(z)V_1V_2V_4$ の係数を指定する $c(z)$ であり、$Cx$ はその係数ベクトルである。
$\phi=(1+\sqrt5)/2$ とする。

**[定理 4](one_y.md)**　十分大きな $4$ の倍数 $n$ に対し、
格子の解 $x$ が $\|x\|_\infty\le\phi^{n^2/132000}$ かつ $Cx\ne0$ を満たせば、
**基本変数一つと補助変数二つの積**に非零の係数がある。同じ補助変数の二乗もこの型に含む。
基本変数二つと補助変数一つの積をすべて許しても、前者の型を除くと目標係数はすべて消える。
この必要条件は $S$ の代数性を仮定しない。

**[定理 1](cubic.md)**　三次の補正をすべて許した場合にも、次の範囲では $Cx=0$ である。

| パラメータ | $\log_\phi\|x\|_\infty$ の上限 |
|---|---:|
| $p=\nu=8$ | $n^2/70400$ |
| $\nu=4$, $p=8,16,32,64,128,256,512,1024$ | $n^2/(1100(p+56))$ |
| $p=\nu=16,32,64$ | 順に $n^2/220000$, $n^2/1400000$, $n^2/10000000$ |

最後の行の上限は (W1) より小さい。特に $p=\nu=64$ の全格子について
$n^2/132000$ で結論が成り立つかは、この二定理では決まらない。

## 双対格子と残る問題

定理ごとに対象の格子を $\Lambda$、その階数を $r$ とする。上表または定理 4 の上限を $hn^2$ とし、
$B=\phi^{hn^2}/8$ と置く。各定理の範囲では、各目標座標を実線形包に直交射影したベクトルは
長さ $3r^2/B$ 以下の双対格子ベクトルの**整数結合**になる。
[第8稿の転送](../FibonacciEight/DualChain.lean)からこの向きの含意を取り出したのが
[DualConsequence.lean](DualConsequence.lean) である。
第8稿の超越性判定に必要な分離を得るには、対象とする一組のパラメータで十分大きな各区間
$[N,2N]$ のどこかに、目標を残す短い解を証明する必要がある。

## 検証した範囲

| ファイル | 検証対象 |
|---|---|
| [CubicConstants.lean](CubicConstants.lean) | 定理 1 で使う 12 組の有理数の比較 |
| [OrderTransfer.lean](OrderTransfer.lean) | 三段、二段の次数の比較、二次項の順序と奇数群の連立評価 |
| [OneAuxiliary.lean](OneAuxiliary.lean) | 定理 4 の六つの区間、分母と最終段の有理数の比較 |
| [DualConsequence.lean](DualConsequence.lean) | 短い解による消滅を仮定した双対格子での含意 |
| [check_cubic.py](check_cubic.py)・[check_one_y.py](check_one_y.py) | 有理数の比較、方向の数、有限体上の階数の検算 |

素数ごとの級数展開、ノルムによる分母の評価、定理 1 と定理 4 の全体は紙上の論証である。
有限体での検算だけから標数零での主張や漸近式は導いていない。

リポジトリのルートから Python 3.10 以降の標準ライブラリで次を実行できる。

```sh
python3 -B FibonacciTen/check_cubic.py
python3 -B FibonacciTen/check_one_y.py
```

Lean 4.34.1、Mathlib のコミット `d13f23b723b8a846827a245b89c10fc7d3f11612` を使った。
対応する Mathlib のビルドまたはキャッシュがある環境で、リポジトリのルートから次を実行する。

```sh
repo="$(pwd)"
cd /path/to/mathlib4
lake env python3 "$repo/FibonacciTen/verify_lean.py"
```

検査スクリプトは一時ディレクトリで OAI の
[Transfer](../lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transfer.lean) と
[Transference](../lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Transference.lean)、
第8稿の DualChain、第10稿の四ファイルを順にコンパイルする。
警告をエラーとして扱い、DualChain と第10稿の `#print axioms` の対象と公理を照合する。
