# 等比数列を含まない集合の上密度と先行研究

[現在の原稿](main.tex) の主題は、長さ $k$ の等比数列を含まない自然数の部分集合の上密度である。定理1は任意の $k\ge3$ で Nathanson と O'Bryant の上界を厳密に改善する。[指数格子の研究ノート](../MixedVanDerWaerdenNumbers/MULTIDIMENSIONAL.md) の第2節の構成を使い、混合数から得る上界と第4節の格子の上界をともに下げた。定理2は三項で [McNew の定理4.3](https://www.nathanmcnew.com/GPFsets.pdf#page=11) の $0.772059$ を $0.764756328$ に下げ、四項から六項にも個別の評価を与える。[上密度の Lean 証明](anc/ChapterOne/Smooth/UpperDensity.lean) と [計算の内訳](IDEAS.md) を参照。

[McNew の定理5.1](https://www.nathanmcnew.com/GPFsets.pdf#page=12) は三項で小さい素数から順に加えた場合の収束を扱う。第6節の定理9は $k\ge3$ と任意の素数集合に対する収束を扱い、全素数の場合の誤差を未採用の素数の $-(k-1)$ 乗の和で抑える。[混合数と極限の Lean 証明](anc/ChapterOne/Smooth/MixedLimit.lean) を参照。

[指数格子の研究ノート第4節](../MixedVanDerWaerdenNumbers/MULTIDIMENSIONAL.md) では、先頭の二項を除いた残差を $O(4^{-d})$ で抑えた。[定理10](anc/ChapterOne/Third/Expansion.lean) では $4^{-d}$ の係数を明示し、[偶奇によって分かれる二つの区間](anc/ChapterOne/Third/Parity.lean) を得た。公比を整数に限った場合と有理数全体の場合の差は $o(4^{-d})$ である。

2026年12月23日に一般の長さに関する [Nathanson と O'Bryant の論文](https://math.colgate.edu/~integers/n73/n73.pdf) と三項の [McNew の論文](https://arxiv.org/abs/1310.2277) を起点に、上密度、整数公比、長さに関する漸近評価を検索した。確認した範囲では、定理10と同じ第3項の評価は見つからなかった。優先権については判断を保留する。

以下は2026年12月18日調査の記録である。「原稿」は一般の $k$ を扱った旧稿（コミット `224e3d6`）を指す。[一般の長さに対する Lean 証明](anc/ChapterOne/Section1_3/1_4.lean) も参照。正整数の集合で、公比が $1$ より大きい有理数の $k$ 項等比数列をすべて禁止する。比較する量は上漸近密度である。

**独自性の候補は、奇数からなる等比数列の二つの族を、指数の被覆による評価と同時に使える点にある。** 最小頂点被覆数が初めて増える長さは、混合ファン・デル・ヴェルデン数の既知の値から決まる。35族を使った初期の三項の証明 では、McNew の上界を $0.772059$ から $0.769986$ に改善した。

## 主定理のどこまでが既知か

原稿の記号で $d=k-1$、$q$ は $k$ の最小素因数、$p_m$ は第 $m$ 素数、$D_j=\prod_{i=1}^j(1-1/p_i)$ とする。今回の改訂前の上界は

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
- 改訂前の原稿では $j\ge q$ のとき $T+(j-q)k$ 項あれば $j$ 個以上の欠落があることを使う。既知の $T$ とその後の長さ $k$ のブロックを使って得られる補正が $G_k=(2^{q-1}-1)/(2^{(q-1)k}(2^k-1))$ である。これは指数の被覆から得られる改善の一部である。
- [McNew（2015）定理4.3](https://www.nathanmcnew.com/GPFsets.pdf#page=11) は $k=3$ で素因数を $2,3,5,7$ に限った整数の集合を使い、上密度 $<0.772059$ を得た。[初稿の公開](https://arxiv.org/abs/1310.2277) は2013年10月8日である。一般の $k$ に対する定理で $M=1000$、$r\le16$ での上界は切り上げて $0.837087798$ で、[打ち切り誤差](IDEAS.md) は $0.000000025$ 未満である。McNew の評価も $2$ のべきの公比を含むので、そこからさらに $G_3$ を引くと同じ欠落を重複して数えるおそれがある。
- [McNew の表1と式 (3)、(5)](https://www.nathanmcnew.com/GPFsets.pdf#page=9) から順に30件、30件、26件を取り、7以下の素数を使う表に $160,175,192,196$ を加えた。[検証済みの表](anc/ChapterOne/Smooth/Combined.lean) が保証するのは、それぞれの時点で必要な欠落数の下界である。各値が最小の閾値であることは仮定しない。
- 三項の初期の評価では35族を使い、次に6族を追加して $0.769934916$ を得た。[60族の寄与](anc/ChapterOne/Smooth/Bonus.lean) をまとめると $0.769882651$ となる。[鎖による選択](anc/ChapterOne/Simplex/Chains/MinMax.lean) を21組の素数対に適用すると $0.769488898$ となる。現稿では [係数の指数和と素数対の順序](anc/ChapterOne/Simplex/Chains/LiftBounds.lean) も使い、さらに上界を下げた。有限区間ごとに欠落の重複を除いたので、McNew の極値の数値評価を仮定する [Seven.lean](anc/ChapterOne/Section1_3/1_4/Seven.lean) の三項版とは独立に証明できる。比較対象は McNew の定理4.3であり、その後の文献全体での最良性は未確認である。

## 混合ファン・デル・ヴェルデン数を使った改訂

[Lean の一般定理](anc/ChapterOne/Section1_3/1_4.lean) `density_mixed` では、奇数部分が同じ整数の列で $r$ 個目の欠落を数える。$w_r=w_2(k;r)$ とおき、$w_1=k$ とする。前稿で使った十分な長さを $t_r=rk$（$r<q$）、$t_r=rk-(q-1)$（$r\ge q$）と書く。今度は前稿の上界からさらに

$$
H_k=\sum_{r\ge1}(2^{-w_r}-2^{-t_r})
$$

を引く。全項が非負で、$w_{2q}\le2w_q=2T<t_{2q}$ だから $H_k>0$ である。指数だけを扱う級数は [Nathanson–O'Bryant（2014）](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2014-154.pdf#page=5) の結果と関連する。ここでは奇数からなる別の等比数列族と併用する。

`density_savings` は、有限個の $r$ について上界 $u_r\ge w_r$ が分かれば、それぞれ $2^{-u_r}-2^{-t_r}$ を引けることを保証する。$w_r$ が未確定でも使える。[Mixed.lean](anc/ChapterOne/Section1_3/1_4/Mixed.lean) の `mixed k l` は $w_{l+1}-1$ を表す。`mixed_add` によって $w_{r+s}\le w_r+w_s$ も使える。

### どの値を使ったか

[Maran ほか（2018）定理2.3、系2.6(ii)](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=9) にある奇数 $k$ での上界 $w_{k+1}\le k(k-1)+2$ と、奇素数での等号を [Gaps.lean](anc/ChapterOne/Section1_3/1_4/Gaps.lean) の `odd_next`、`prime_next` で直接証明した。たとえば $k=3$ の4個目は10項から8項に、$k=5$ の6個目は26項から22項に短縮できる。

数値表では各 $r$ について $t_r$、この奇数の場合の評価、後述の約数による上界、すでに得た $u_i+u_{r-i}$ のうち適用できるものの最小を使った。論文の計算表をそのまま取り込むことは避け、Lean で証明した評価だけを使った。旧稿の数値は `python3 check_bounds.py --general` で再計算できる。旧稿の表の小数表示は Lean の証明対象には含めていない。

### 5色の場合と2005年の定理との比較

`gap_bound` は、$g<u\le k$ の各整数 $u$ が $2$ 以上 $b$ 以下の約数を持つときに

$$
w_2(k;b+1)\le\max\{bk,2k+(b-1)g\}
$$

を与える。`gap_exact` は、$1\le k-g\le g$、$bk\le2k+(b-1)g\le(b+1)(k-1)+1$、かつ $g$ が $1,\ldots,b$ の全てと互いに素なら等号が成り立つことを示す。これは [Landman–Robertson–Culver（2005）§3](https://math.colgate.edu/~integers/a10int2003/a10int2003.pdf#page=7) の剰余類を使う議論に基づく。

$b=4$、$k=6t+10$、$g=k-3$ とすると、`five_colours` により全ての整数 $t\ge0$ について $w_2(k;5)=5k-9$ となる。2005年の定理 IV では、$k,k-1,k-2$ はそれぞれ $2,3,2$ の倍数で、$k-3$ は $6$ と互いに素だから $m=3$ である。同定理 IV(iii) で等号が保証される条件は $k\ge\pi(5)^3(5-2)=81$ となる。今回の条件は $10,16,\ldots,76$ の12例にも適用できる。これは同定理の明記された十分条件との比較である。後続研究による解決の有無は未確定であり、12例が新しいとは主張しない。

## 調査範囲と限界

2013年以降の公刊論文、arXiv、著者の論文一覧、関連論文の参考文献を調べ、閾値については2005年まで遡った。検索語は「等比数列 上密度」、`geometric progression free`、`upper density`、`consecutive primes`、`9/7`、`11/7`、`mixed van der Waerden numbers`、`hitting arithmetic progressions` など。次の研究は比較対象の違いに注意した。

- [Nathanson–O'Bryant（2014年初稿）](https://arxiv.org/abs/1408.2880) と [Cao–Fang–McNew（2022）](https://math.colgate.edu/~integers/w45/w45.pdf) は整数公比と区間 $(0,1]$ 上の貪欲構成を扱う。[He（2015年初稿）](https://arxiv.org/abs/1501.04121) と [McNew（2018年初稿）](https://arxiv.org/abs/1809.08355) は集合の隣接項の間隔を扱う。
- [Korsky（2026年初稿）](https://arxiv.org/abs/2606.01780) は等差数列の被覆数を $N=k^2$ の規模で漸近的に評価している。[Sim–Tan–Wong（2021）](https://www.kci.go.kr/kciportal/ci/sereArticleSearch/ciSereArtiView.kci?sereArticleSearchBean.artiId=ART002778307) は $2\le r\le k$ を扱うが、今回確認できたのは抄録までである。

有料の文献データベースを使った引用の網羅調査は行っていない。同じ式が見つからなかった部分にも、別の表記による同値な結果や、より強い評価が存在する可能性が残る。
