# 素数対の指数和による係数の拡張と最適な順序

[多次元版のノート第7節](MULTIDIMENSIONAL.md)と同じ素数対、倍率、鎖の距離 $0,k$ を使い、増加する $k$ 項等比数列を含まない集合の上密度の上限 $\alpha_k$ を評価する。各欄は厳密な上界である。

| $k$ | 第7.3節 | 指数和を使い、昇順を維持 | 指数和を使い、順序を最適化 |
|---:|---:|---:|---:|
| 3 | 0.769488898 | 0.768942991 | **0.768932912** |
| 4 | 0.917529194 | 0.917407312 | **0.917404225** |
| 5 | 0.964379605 | 0.964369876 | **0.964369817** |
| 6 | 0.982943151 | 0.982942382 | **0.982942381** |

## 係数を増やしても列が交わらない理由

$d=k-1$ とする。$M$ を割らない相異なる素数から対 $(p_i,q_i)$ を作り、$p_i<q_i$ とする。倍率と孤立の閾値の組 $(v,h)\in V$ ごとに

$$
a v p_i^{d-j}q_i^j \quad (0\le j\le d),\qquad
\frac{n}{p_i^d h}<a\le\frac{n}{q_i^d v}
$$

を考える。$m_i=M\prod_{u<i}p_u q_u$ とおく。従来は $a$ と $m_i$ を互いに素にした。今回は

$$
a=sb,\qquad s=\prod_{u<i}p_u^{x_u}q_u^{y_u},\qquad
x_u,y_u\ge0,\quad x_u+y_u<d,\qquad \gcd(b,m_i)=1
$$

を許す。例えば三項で $(11,13)$ の次の対を扱うとき、$s=1,11,13$ が使える。

任意の項 $z$ から、$\nu_{p_u}(z)+\nu_{q_u}(z)\ge d$ となる最初の $u$ を探せば $i$ が分かる。それより前の全指数から $s$ が、$M$ を割る素数の指数から $v$ が分かる。従って $(i,s,v)$ が異なる列は交わらない。固定した組の中では上限を $\lfloor n/s\rfloor$ として第7.1節の鎖の充填を使う。

## 順序を決める交換則

対 $i$ に対して次の量を定義する。$T$ は鎖から取る距離 $0,k,\ldots,(T-1)k$ の個数である。

$$
\begin{aligned}
C_{ij}(v,h)&=\left(\frac1{q_i^{d+j}v}-\frac1{p_i^{d+j}h}\right)_+,\\
G_i&=\sum_{(v,h)\in V}\sum_{t<T}
  (C_{i,kt}(v,h)-C_{i,kt+1}(v,h)),\\
D_i&=(1-1/p_i)(1-1/q_i)\sum_{x+y<d\,;\ x,y\ge0} p_i^{-x}q_i^{-y}.
\end{aligned}
$$

$s$ ごとの寄与は $1/s$ 倍になる。全指数について足すと和は各対の積に分解でき、互いに素な条件の係数 $\varphi(m_i)/m_i$ と合わせて、ブロック間で保証できる欠落の密度は

$$
\frac{\varphi(M)}{M}\sum_i G_i\prod_{u<i}D_u
$$

となる。これをブロック内の欠落の下界に加えた。表の中央と右の列では、鎖の寄与を有理数のまま計算した。

隣接する対 $a,b$ をこの順に置くと $G_a+D_a G_b$、逆順なら $G_b+D_b G_a$ になる。後続の係数はどちらも $D_aD_b$ を含む。指数和の範囲を $0\le x,y<d$ に広げると $0\le D_i\le (1-p_i^{-d})(1-q_i^{-d})<1$ なので、前者が有利になる条件は

$$
\frac{G_a}{1-D_a}\ge\frac{G_b}{1-D_b}
$$

である。逆転を順に解消すれば、この比の降順が最適になる。最適性の範囲は、指数和の条件、素数対の組合せ、$V,T$ を固定したときの上式の最大化である。素数の組合せ自体の最適化は残る。

## 検証

[Lean の証明](../GeometricProgressions/anc/ChapterOne/Simplex/Chains/)は名前空間 `MasterThesis.Simplex.Chains.Lift` にある。

- `LiftCount.lean` の `finite` と `LiftLimit.lean` の `boost` が有限区間での加算と密度への移行を示す。
- `LiftOrder.lean` の `identify` と `Optimal.lean` の `maximal` が積の公式と交換則を結びつける。同ファイルの `optimal3`〜`optimal6` は表の順序の最適性を、`same_large` と `same_pairs` は従来と同じ対を使ったことを示す。
- `LiftBounds.lean` の `ascending3`〜`ascending6` と `alpha3`〜`alpha6` が表の中央と右の列を証明する。

リポジトリ直下から次のように検証できる。Python は有限の例と有理数計算を独立に検算し、Lean の数値証明書を照合する。

```sh
cd GeometricProgressions/anc
lake build ChapterOne.Simplex
python3 -B ../../MixedVanDerWaerdenNumbers/check_lift.py
```
