# 一次分数変換と定数ブロック（H1・H2）

[目次](README.md) · [有理指数の必要性](exponents.md) · [有理数倍の e](multiples.md)

**命題**　$n$ を正整数、$M$ を行列式が零でない $2\times2$ 整数行列とし、$M\cdot t=(at+b)/(ct+d)$ をその一次分数変換とする。$M\cdot e^{2/n}$ と $M\cdot\tan(1/n)$ はともに準周期的で、少なくとも一つの増分が正である。前者では定数ブロックが偶数長で、正の増分の比は有理数の平方である。後者では定数ブロックが奇数長である。

## 1. 二つの Lambert 展開

$\varepsilon=1$ では $z>0$、$\varepsilon=-1$ では $0<z\le1$ とし、空積を 1 として次を定める。

```math
G_k(z)=
\sum_{j\ge0}
\frac{\varepsilon^jz^{2j}}
 {2^j j!\prod_{i=0}^{j-1}(2k+2i+1)},\qquad
t_k=\frac{(2k+1)G_k(z)}{zG_{k+1}(z)}.
```

正符号なら各項が正、負符号なら絶対値の減少する交代級数なので $G_k(z)>0$ である。$|G_k(z)-1|\le\exp(z^2/(2(2k+1)))-1$ より $t_k\sim(2k+1)/z$。係数を比較すると

```math
G_k-G_{k+1}=\frac{\varepsilon z^2G_{k+2}}{(2k+1)(2k+3)},
\qquad
t_k=\frac{2k+1}{z}+\frac{\varepsilon}{t_{k+1}}.
\tag{1}
```

$G_0,G_1$ は正符号では $\cosh z,\sinh(z)/z$、負符号では $\cos z,\sin(z)/z$ である。従って

```math
\begin{array}{c|c|c}
\varepsilon & t_0 & \text{identity}\\ \hline
+1 & \coth z & e^{2z}=(t_0+1)/(t_0-1)\\
-1 & \cot z  & \tan z=1/t_0
\end{array}
```

を得る。以下 $z=1/n$ とし $c_k=(2k+1)n$ と書く。上の変換を $M$ に合成すれば、元の数を $M_0\cdot t_0$ と書ける。ここで $M_0$ は非退化な整数行列である。$e^{2/n}$ と $e^{2i/n}$ の超越性および $\tan z=(e^{2iz}-1)/(i(e^{2iz}+1))$ から、いずれの $t_0$ も無理数であり、一次分数変換の分母は零にならない。

## 2. 一段から得る正則連分数のブロック

```math
S_\varepsilon(c)=\begin{pmatrix}c&\varepsilon\\1&0\end{pmatrix},
\quad S(c)=S_{+1}(c),\quad
M_k=M_0\prod_{i=0}^{k-1}S_\varepsilon(c_i),\quad K=|\det M_0|.
```

(1) より $M_k\cdot t_k=M_0\cdot t_0$ である。十分大きい $k$ から始め、整数基本行変形で

```math
\begin{gathered}
M_k=U_k H_k,\qquad
U_k\in\mathrm{GL}_2(\mathbb Z),\qquad
H_k=\begin{pmatrix}A&B\\0&D\end{pmatrix},\\
A,D>0,\quad AD=K,\quad -D<B\le0
\end{gathered}
```

を取る。これは行 Hermite 標準形で剰余の代表を選び直したものである。Serret の定理により、$\mathrm{GL}_2(\mathbb Z)$ で移り合う無理数の正則連分数は有限個の初項を除いて一致する。従って $z_k=H_k\cdot t_k$ の展開を求めればよい。

$(Ac_k+B)/D=P/Q$ を既約とし $Q>0$ とする。二通りの有限正則連分数表示のうち

```math
\begin{gathered}
P/Q=[q;b_1,\ldots,b_l],\qquad \det W=(-1)^{l+1}=-\varepsilon,\\
W=S(q)S(b_1)\cdots S(b_l)
  =\begin{pmatrix}P&P'\\Q&Q'\end{pmatrix}
\end{gathered}
\tag{2}
```

となる方を選ぶ。末尾の $d\ge2$ を $d-1,1$ に変える操作で長さの偶奇を選べる。整数 $R$ なら正符号で $[R]$、負符号で $[R-1;1]$ を取る。

第一列が $(D/Q)(P,Q)^{\mathsf T}$ であることと (2) から、行列の積は

```math
W^{-1}H_kS_\varepsilon(c_k)
=\begin{pmatrix}D/Q&-AQ'\\0&AQ\end{pmatrix}
=:H_{k+1}.
\tag{3}
```

よって $M_{k+1}=U_k W H_{k+1}$、$z_k=W\cdot z_{k+1}$ となる。$Q\mid D$、$0\le Q'\le Q$ なので新しい対角成分は正整数で積は $K$、新しい $B$ は $-D\le B\le0$ の範囲に収まる。正符号のときは $Q'<Q$ で、常に $-D<B\le0$ が保たれる。

これらの一様な範囲から $z_j\ge t_j/K-1$、$(A c_j+B)/D\ge c_j/K-1$ が従う。従って開始時刻を十分に大きく取ると、以後 $q\ge1$ かつ $z_{j+1}>1$ であり、(3) は正則連分数の実際の部分商列 $q,b_1,\ldots,b_l$ を順に与える。

## 3. 有限個の状態と増分の公式

状態 $(A,B,D,k\bmod K)$ の候補は有限個である。$D\mid K$ なので状態から $(Ac_k+B)/D$ の小数部分が分かる。この小数部分と符号から、(2) で選んだ $b_1,\ldots,b_l$ および $Q,Q'$ が一意に定まる。従って (3) は状態だけから次の状態を決め、状態列はある時刻以降、周期 $T$ で繰り返す。

$T$ 段だけ進むと $b_1,\ldots,b_l$ はそのままで、先頭の $q$ は

```math
\Delta q=\frac{2nTA}{D}=\frac{2nT}{K}A^2
\tag{4}
```

だけ増加する。$K\mid T$ なのでこれは正整数である。$T$ 段の出力長の和を取れば準周期が得られ、正の増分同士の比は $(A_i/A_j)^2$ になる。

最後に (2) より、正符号なら $l$ は偶数、負符号なら奇数である。次の段は必ず正の増分を持つ項から始まるので、各非空の定数ブロックはちょうどこの長さを持つ。これで H1 と H2 が従う。$\square$
