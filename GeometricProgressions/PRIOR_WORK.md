# 等比数列を含まない集合の上密度と先行研究

2026年12月18日調査。[英語原稿](main.tex) の主定理と [Lean 証明](anc/ChapterOne/Section1_3/1_4.lean) を対象とした。正整数の集合で、公比が $1$ より大きい有理数の $k$ 項等比数列をすべて禁止する。比較する量は上漸近密度である。

**独自性の候補は、奇数からなる等比数列の二つの族を、指数の被覆による評価と同時に使える点にある。** 最小頂点被覆数が初めて増える長さは、混合ファン・デル・ヴェルデン数の既知の値から決まる。$k=3$ の数値では McNew の方が強い。

## 主定理のどこまでが既知か

原稿の記号で $d=k-1$、$q$ は $k$ の最小素因数、$p_m$ は第 $m$ 素数、$D_j=\prod_{i=1}^j(1-1/p_i)$ とする。比較する上界は

$$
V_k-\sum_{m\ge5}R_m-E_k-G_k
$$

である。

| 部分 | 調査結果 |
|---|---|
| $U_k$ | [Nathanson–O'Bryant（2013）定理1](https://math.colgate.edu/~integers/n73/n73.pdf#page=2) が公比 $2,5/3,7/5$ を組み合わせた。 |
| $V_k$ | [改訂修論](../MasterThesis/papers/Master-Thesis.tex) の定理1.4が $U_k$ に連続素数比 $p_m/p_{m-1}$ の族を追加した。今回の比較の基準とした。 |
| $R_m$ | 隣の族との交わりを避けるために除外した範囲 $n/(2p_{m-1})^d<a\le n/p_{m+1}^d$ で、従来の互いに素という条件を満たす $p_m$ の倍数を戻す。同じ補正 $D_{m-1}(p_{m+1}^{-d}-(2p_{m-1})^{-d})/p_m$ を使う先行例は見つからなかった。 |
| $E_k$ | 公比 $9/7$ の族に $n/11^d<a\le n/10^d$、$\gcd(a,70)=1$ を課す。$3$ の倍数も許して $\frac{12}{35}(10^{-d}-11^{-d})$ を引く構成を上記の族と併用した先行例は見つからなかった。 |
| $G_k$ | 指数の等差数列を使う方法も、最初の閾値も既知。原稿の閉じた式そのものは確認できなかったが、既知の閾値を使って導ける。 |
| 全体 | すべての $k\ge3$ について三つの補正を同時に引く同一の式は確認できなかった。各 $k$ で最良の上界かどうかは別に比較する必要がある。 |

[修論の記録](../MasterThesis/README.md) によると提出日は2014年1月30日である。比較したのは2026年の改訂版であり、個々の式がいつ得られたかはこの版からは確定できない。

## 最小頂点被覆数と混合ファン・デル・ヴェルデン数

$\tau_k(t)$ を $0,\ldots,t-1$ の中のすべての $k$ 項等差数列と交わる集合の最小サイズとする。混合ファン・デル・ヴェルデン数 $w_2(k;r)=w(2,\ldots,2,k;r)$ は、$\tau_k(t)\ge r$ となる最小の $t$ に等しい。

この対応は彩色で読める。禁止された単色等差数列を避けるとき、最初の $r-1$ 色はそれぞれ高々1回しか使えない。この色を塗った点の集合はすべての $k$ 項等差数列と交わる。逆に、$r-1$ 点以下の被覆があれば、その各点に別々の色を割り当て、残りを最後の色で塗れる。

| 範囲 | 既知の値 | 典拠 |
|---|---|---|
| $2\le r<q$ | $w_2(k;r)=rk$ | [Landman–Robertson–Culver（2005）§3、定理 I](https://math.colgate.edu/~integers/a10int2003/a10int2003.pdf#page=7) |
| $r=q<k$ | $w_2(k;q)=q(k-1)+1$ | [同定理 II(ii)](https://math.colgate.edu/~integers/a10int2003/a10int2003.pdf#page=7) |
| $r=q=k$ | $w_2(k;k)=k(k-1)+1$ | [Maran ほか（2018）系2.6(i)](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=9) |

2005年の定理は $k>r$ を仮定するため、素数 $k$ の最後の行に2018年の結果を使う。以上を合わせると、$T=q(k-1)+1$ より前は $\tau_k(t)=\lfloor t/k\rfloor$ で、$\tau_k(T)=q$ となる。最初の1個の欠落には $k$ 項を要し、点を1個増やしたとき被覆数は高々1しか増えない。[Cover.lean](anc/ChapterOne/Section1_3/1_4/Cover.lean) の `first_improvement` と `threshold_exact` はこの事実を直接証明している。

## 密度上界への応用と McNew との比較

- [Nathanson–O'Bryant（2014）定理1](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2014-154.pdf#page=5) は、公比を固定整数 $s$ の正のべきに限定したときの有限区間での最大割合の極限を、等差数列を含まない集合の最大サイズ $r_k(t)=t-\tau_k(t)$ で表した。[プレプリント](https://arxiv.org/abs/1307.8135) は2013年に出ている。原稿で奇数 $a$ ごとに $2^ia$ を調べる部分は $s=2$ に当たる。
- [O'Bryant（2015）§3.1](https://cs.uwaterloo.ca/journals/JIS/VOL18/OBryant/obr3.pdf#page=4) は連続ブロックによる評価が最初に改善する長さを論じた。[§3.4、系4](https://cs.uwaterloo.ca/journals/JIS/VOL18/OBryant/obr3.pdf#page=8) には複数の素数の指数を扱う一般の $k$ に対する評価もある。一般の $k$ を扱うことだけでは独自性を主張できない。
- 原稿では $j\ge q$ のとき $T+(j-q)k$ 項あれば $j$ 個以上の欠落があることを使う。既知の $T$ とその後の長さ $k$ のブロックを使って得られる補正が $G_k=(2^{q-1}-1)/(2^{(q-1)k}(2^k-1))$ である。これは指数の被覆から得られる改善の一部である。
- [McNew（2015）定理4.3](https://www.nathanmcnew.com/GPFsets.pdf#page=11) は $k=3$ で素因数を $2,3,5,7$ に限った整数の集合を使い、上密度 $<0.772059$ を得た。[初稿の公開](https://arxiv.org/abs/1310.2277) は2013年10月8日である。原稿の $M=1000$ での上界は切り上げて $0.840475403$ で、[打ち切り誤差](IDEAS.md) は $0.000000025$ 未満である。McNew の評価も $2$ のべきの公比を含むので、そこからさらに $G_3$ を引くと同じ欠落を重複して数えるおそれがある。

## 次に Lean で検証する候補

[Maran ほか（2018）系2.6(ii)](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=9) は奇素数 $k$ について $w_2(k;k+1)=k(k-1)+2=T+1$ も与えている。現稿で $k+1$ 個目の欠落に使う十分な長さは $T+k$ である。

| $k$ | 必要な欠落数 | 現稿の十分な長さ | 既知の最短の長さ |
|---|---|---|---|
| 3 | 4 | 10 | 8 |
| 5 | 6 | 26 | 22 |
| 7 | 8 | 50 | 44 |

次はこの短縮と後続のブロックを Lean で検証し、密度の補正を再計算する。この変更は現稿の主定理には含めていない。

## 調査範囲と限界

2013年以降の公刊論文、arXiv、著者の論文一覧、関連論文の参考文献を調べ、閾値については2005年まで遡った。検索語は「等比数列 上密度」、`geometric progression free`、`upper density`、`consecutive primes`、`9/7`、`11/7`、`mixed van der Waerden numbers`、`hitting arithmetic progressions` など。次の研究は比較対象の違いに注意した。

- [Nathanson–O'Bryant（2014年初稿）](https://arxiv.org/abs/1408.2880) と [Cao–Fang–McNew（2022）](https://math.colgate.edu/~integers/w45/w45.pdf) は整数公比と区間 $(0,1]$ 上の貪欲構成を扱う。[He（2015年初稿）](https://arxiv.org/abs/1501.04121) と [McNew（2018年初稿）](https://arxiv.org/abs/1809.08355) は集合の隣接項の間隔を扱う。
- [Korsky（2026年初稿）](https://arxiv.org/abs/2606.01780) は等差数列の被覆数を $N=k^2$ の規模で漸近的に評価している。[Sim–Tan–Wong（2021）](https://www.kci.go.kr/kciportal/ci/sereArticleSearch/ciSereArtiView.kci?sereArticleSearchBean.artiId=ART002778307) は $2\le r\le k$ を扱うが、今回確認できたのは抄録までである。

有料の文献データベースを使った引用の網羅調査は行っていない。同じ式が見つからなかった部分にも、別の表記による同値な結果や、より強い評価が存在する可能性が残る。
