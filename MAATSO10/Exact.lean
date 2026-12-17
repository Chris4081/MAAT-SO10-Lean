import MAATSO10.Tables
namespace MAAT
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
theorem phiRows_valid : validTable cayleyCoeff phiRows = true := by decide +kernel
theorem unitRows_valid : validTable simpleCoeff unitRows = true := by decide +kernel
theorem phiN : nZ cayleyCoeff = 336 := by rw [total_n]; decide +kernel
theorem phiC : cZ cayleyCoeff = 1344 := by rw [total_c phiRows_valid]; decide +kernel
theorem phiT : tZ cayleyCoeff = 9408 := by rw [total_t phiRows_valid]; decide +kernel
theorem unitN : nZ simpleCoeff = 24 := by rw [total_n]; decide +kernel
theorem unitC : cZ simpleCoeff = 0 := by rw [total_c unitRows_valid]; decide +kernel
theorem unitT : tZ simpleCoeff = 96 := by rw [total_t unitRows_valid]; decide +kernel
def diagCheck := test fun i j =>
  dotRow (unitRows i) (qZ simpleCoeff j) * sgn4 i.1 i.2 j.1 j.2 == 0
theorem diagCheck_valid : diagCheck = true := by decide +kernel
theorem unit_diag (i j : PairIx) :
    squareZ simpleCoeff i j * sgn4 i.1 i.2 j.1 j.2 = 0 := by
  rw [gram_ok unitRows_valid]
  exact eq_of_beq (test_ok diagCheck_valid i j)
end MAAT
