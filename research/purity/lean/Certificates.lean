import ColumnCost
noncomputable section
namespace Columns
set_option maxHeartbeats 6000000
theorem cert00 : Valid (2999/2000) (245/1399) (1799/2000) (6957/25000) (197403/1000000) (4787/100000) := by
  intro a ha hb
  unfold poly
  dsimp only
  have b := sub_nonneg.mpr hb
  have s := sq_nonneg (a-(250581/500000))
  linarith only [ha,b,mul_nonneg ha s,mul_nonneg b s,mul_nonneg (mul_nonneg ha b) s]
#print axioms cert00
theorem cert01 : Valid (2999/2000) (245/1399) (1739/2000) (6957/25000) (98751/500000) (4787/100000) := by
  intro a ha hb
  unfold poly
  dsimp only
  have b := sub_nonneg.mpr hb
  have s := sq_nonneg (a-(499079/1000000))
  linarith only [ha,b,mul_nonneg ha s,mul_nonneg b s,mul_nonneg (mul_nonneg ha b) s]
#print axioms cert01
theorem cert02 : Valid (2999/2000) (245/1399) (1399/2000) (54371/50000) (3459/100000) (4787/100000) := by
  intro a ha hb
  unfold poly
  dsimp only
  have b := sub_nonneg.mpr hb
  linarith only [sq_nonneg (a^2),mul_nonneg (pow_nonneg ha 3) b,
    sq_nonneg (a*(1-a)),mul_nonneg ha (pow_nonneg b 3),sq_nonneg ((1-a)^2)]
#print axioms cert02
theorem cert10 : Valid (2999/2000) (245/1399) (1859/2000) (25851/100000) (51389/250000) (191/4000) := by
  intro a ha hb
  unfold poly
  dsimp only
  have b := sub_nonneg.mpr hb
  have s := sq_nonneg (a-(345171/1000000))
  linarith only [ha,b,mul_nonneg ha s,mul_nonneg b s,mul_nonneg (mul_nonneg ha b) s]
#print axioms cert10
theorem cert11 : Valid (2999/2000) (245/1399) (1399/2000) (6083/20000) (94187/500000) (191/4000) := by
  intro a ha hb
  unfold poly
  dsimp only
  have b := sub_nonneg.mpr hb
  have s := sq_nonneg (a-(36703/62500))
  linarith only [ha,b,mul_nonneg ha s,mul_nonneg b s,mul_nonneg (mul_nonneg ha b) s]
#print axioms cert11
theorem cert12 : Valid (2999/2000) (245/1399) (1399/2000) (54639/50000) (8529/250000) (191/4000) := by
  intro a ha hb
  unfold poly
  dsimp only
  have b := sub_nonneg.mpr hb
  linarith only [sq_nonneg (a^2),mul_nonneg (pow_nonneg ha 3) b,
    sq_nonneg (a*(1-a)),mul_nonneg ha (pow_nonneg b 3),sq_nonneg ((1-a)^2)]
#print axioms cert12
theorem cert20 : Valid (30003/20000) (2450/14003) (9/10) (5/18) (24719/125000) (59/1250) := by
  intro a ha hb
  unfold poly
  dsimp only
  have b := sub_nonneg.mpr hb
  have s := sq_nonneg (a-(609361/1000000))
  linarith only [ha,b,mul_nonneg ha s,mul_nonneg b s,mul_nonneg (mul_nonneg ha b) s]
#print axioms cert20
theorem cert21 : Valid (30003/20000) (2450/14003) (7/10) (5/18) (198581/1000000) (59/1250) := by
  intro a ha hb
  unfold poly
  dsimp only
  have b := sub_nonneg.mpr hb
  have s := sq_nonneg (a-(533391/1000000))
  linarith only [ha,b,mul_nonneg ha s,mul_nonneg b s,mul_nonneg (mul_nonneg ha b) s]
#print axioms cert21
theorem cert22 : Valid (30003/20000) (2450/14003) (7/10) (10/9) (16197/500000) (59/1250) := by
  intro a ha hb
  unfold poly
  dsimp only
  have b := sub_nonneg.mpr hb
  linarith only [sq_nonneg (a^2),mul_nonneg (pow_nonneg ha 3) b,
    sq_nonneg (a*(1-a)),mul_nonneg ha (pow_nonneg b 3),sq_nonneg ((1-a)^2)]
#print axioms cert22
end Columns
