import Joint.Supports
import Proj91.Common

/-! Five simultaneous supporting lines for the two projected norms. -/
noncomputable section
namespace Proj91
open BFProj
set_option maxHeartbeats 3200000

theorem line0 (m v L : ℝ) (data : Data m v L) :
    m+0.025*v ≤ 1.734934-0.289574*L := by
  apply Joint91.support m v L 1.734934 0.289574 0.025
    (288319/500000) (187774456251/216866750000)
    (681686726086817/2347180703137500) (23471807031375/10906987617389072) data <;> try norm_num
  intro q g h
  linarith only [common0 q g h,sq_nonneg g]

theorem line1 (m v L : ℝ) (data : Data m v L) :
    m+0.05*v ≤ 1.74351-0.292234*L := by
  apply Joint91.support m v L 1.74351 0.292234 0.05
    (287287/500000) (18859855201/21793875000)
    (1394245054171619/4714963800250000) (11787409500625/1394245054171619) data <;> try norm_num
  intro q g h
  linarith only [common1 q g h,sq_nonneg g]

theorem line2 (m v L : ℝ) (data : Data m v L) :
    m+0.09*v ≤ 1.76812-0.299871*L := by
  apply Joint91.support m v L 1.76812 0.299871 0.09
    (142159/250000) (38188114921/44203000000)
    (11866661544643329/38188114921000000) (103107910286700/3955553848214443) data <;> try norm_num
  intro q g h
  linarith only [common2 q g h,sq_nonneg g]

theorem line3 (m v L : ℝ) (data : Data m v L) :
    m+0.17*v ≤ 1.850995-0.325162*L := by
  apply Joint91.support m v L 1.850995 0.325162 0.17
    (550347/1000000) (318332556291/370199000000)
    (115523319363165403/318332556291000000) (9199810876809900/115523319363165403) data <;> try norm_num
  intro q g h
  linarith only [common3 q g h,sq_nonneg g]

theorem line4 (m v L : ℝ) (data : Data m v L) :
    m+0.32*v ≤ 2.10445-0.399172*L := by
  apply Joint91.support m v L 2.10445 0.399172 0.32
    (253881/500000) (18061972563/21044500000)
    (4878092224143757/9030986281500000) (924772995225600/4878092224143757) data <;> try norm_num
  intro q g h
  linarith only [common4 q g h,sq_nonneg g]

end Proj91
#print axioms Proj91.line0
#print axioms Proj91.line1
#print axioms Proj91.line2
#print axioms Proj91.line3
#print axioms Proj91.line4
