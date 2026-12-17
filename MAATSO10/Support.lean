import MAATSO10.Tables
namespace MAAT
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
def diagonal := test fun i j =>
  (i == j) || (i == j.swap) || (dotRow (unitRows i) (qZ simpleCoeff j) == 0)
theorem diagonal_checked : diagonal = true := by decide +kernel
theorem diagonal_support (i j : PairIx) (h : i ≠ j) (hs : i ≠ j.swap) :
    dotRow (unitRows i) (qZ simpleCoeff j) = 0 := by
  have p := test_ok (f := fun i j => (i == j) || (i == j.swap) ||
    (dotRow (unitRows i) (qZ simpleCoeff j) == 0)) diagonal_checked i j
  simpa [h, hs] using p
end MAAT
