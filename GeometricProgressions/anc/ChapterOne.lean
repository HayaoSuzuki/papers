module

-- 指数格子上の混合数、上密度の第2項、有限被覆の証明書
public import ChapterOne.Simplex

-- §1.2 Two Lemmas
-- pp. 5–6  補題1.5  素数の積の評価と対数による証明
public import ChapterOne.Section1_2.«1_5»
-- p. 3  補題1.6  n 以下の素数の積の上界
public import ChapterOne.Section1_2.«1_6»
-- p. 3  補題1.7  中央二項係数を割り切らない素数の範囲
public import ChapterOne.Section1_2.«1_7»
-- pp. 3–4  補題1.8  ルジャンドルの公式
public import ChapterOne.Section1_2.«1_8»
-- p. 4  補題1.9  中央二項係数の下界
public import ChapterOne.Section1_2.«1_9»

-- §1.2.2 A Second Lemma
-- p. 6  補題1.11  r で割り切れない正の整数の個数
public import ChapterOne.Section1_2.«1_11»

-- §1.3 Proof of the Theorem
-- 指数の等差数列の最小被覆とその閾値 first_improvement
public import ChapterOne.Section1_3.«1_4».Cover
-- 混合ファン・デル・ヴェルデン数の上界と等号条件
public import ChapterOne.Section1_3.«1_4».Gaps
-- 定理1.4 の改良 density_mixed、上界の比較 mixedBound_lt
public import ChapterOne.Section1_3.«1_4»
-- 7-smooth 公比に対する有限極値からの移行。McNew の数値評価は triples の仮定。
public import ChapterOne.Section1_3.«1_4».Seven

-- 3 項の場合の無条件の上界
public import ChapterOne.Smooth.Density

-- 有限素数集合の混合数による密度公式と無限集合への移行
public import ChapterOne.Smooth.MixedLimit
public import ChapterOne.Smooth.UpperDensity
