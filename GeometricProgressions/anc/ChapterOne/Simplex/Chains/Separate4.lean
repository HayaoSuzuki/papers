module
public import ChapterOne.Simplex.Chains.Partition

/-! Two orders for the same length, independently checked. -/
@[expose] public section
noncomputable section
namespace MasterThesis.Simplex.Chains.Lift.Separate
open Across

def high4 (i : Fin 69) : ℕ × ℕ :=
  [(617,619),(599,601),(461,463),(431,433),(419,421),(739,743),(347,349),
   (643,647),(269,271),(751,757),(499,503),(727,733),(487,491),(677,683),
   (227,229),(653,659),(439,443),(607,613),(587,593),(761,769),(571,577),
   (197,199),(379,383),(563,569),(191,193),(179,181),(313,317),(307,311),
   (149,151),(709,719),(691,701),(277,281),(797,809),(137,139),(631,641),
   (367,373),(353,359),(449,457),(773,787),(661,673),(331,337),(547,557),
   (401,409),(389,397),(257,263),(509,521),(467,479),(233,239),(127,131),
   (523,541),(59,61),(283,293),(167,173),(109,113),(157,163),(103,107),
   (241,251),(97,101),(41,43),(211,223),(67,71),(83,89),(73,79),
   (17,19),(47,53),(11,13),(31,37),(23,29),(5,7)].get i

set_option maxHeartbeats 30000000 in
theorem high4_ok : Schedule 6 (plan 6 high4) :=
  schedule_of (by decide +kernel) (plan_order _ _)

theorem high4_primes : ∀ i, (high4 i).1.Prime ∧ (high4 i).2.Prime :=
  by decide +kernel

def low4 (i : Fin 69) : ℕ × ℕ :=
  [(809,811),(659,661),(641,643),(569,571),(521,523),(769,773),(757,761),
   (673,677),(311,313),(613,617),(281,283),(733,739),(239,241),(463,467),
   (457,461),(647,653),(601,607),(593,599),(397,401),(743,751),(557,563),
   (541,547),(719,727),(701,709),(349,353),(683,691),(503,509),(787,797),
   (443,449),(433,439),(383,389),(373,379),(491,499),(479,487),(577,587),
   (229,233),(223,227),(107,109),(619,631),(101,103),(193,197),(271,277),
   (359,367),(263,269),(421,431),(251,257),(409,419),(163,167),(71,73),
   (337,347),(173,179),(151,157),(317,331),(131,137),(293,307),(79,83),
   (181,191),(199,211),(29,31),(139,149),(89,97),(43,47),(61,67),
   (37,41),(53,59),(17,19),(113,127),(11,13),(5,7)].get i

set_option maxHeartbeats 30000000 in
theorem low4_ok : Schedule 6 (plan 6 low4) :=
  schedule_of (by decide +kernel) (plan_order _ _)

theorem low4_primes : ∀ i, (low4 i).1.Prime ∧ (low4 i).2.Prime :=
  by decide +kernel

def reward4 : ℚ :=
  rewardQ 3 2 (wide 3 labels4) (List.ofFn (plan 6 high4)) +
  rewardQ 3 2 (narrow 3 labels4) (List.ofFn (plan 6 low4))

theorem credit4 : Credit 6 3 labels4 reward4 :=
  split_credit points4 high4_ok high4_primes low4_ok low4_primes 2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem units4 : (130943986814 : ℚ)/10^14 ≤ 1/3 * reward4 := by decide +kernel

end MasterThesis.Simplex.Chains.Lift.Separate
