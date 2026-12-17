import MAATSO10.Values
namespace MAAT
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
def rReff (k : ℕ) : ℤ := if k = 15 then 1 else 0
def rRefQ (i : PairIx) : Row :=
  match i.1.val * 10 + i.2.val with
  | 1 => [((2,3),1), ((3,2),-1)]
  | 2 => [((1,3),-1), ((3,1),1)]
  | 3 => [((1,2),1), ((2,1),-1)]
  | 10 => [((2,3),-1), ((3,2),1)]
  | 12 => [((0,3),1), ((3,0),-1)]
  | 13 => [((0,2),-1), ((2,0),1)]
  | 20 => [((1,3),1), ((3,1),-1)]
  | 21 => [((0,3),-1), ((3,0),1)]
  | 23 => [((0,1),1), ((1,0),-1)]
  | 30 => [((1,2),-1), ((2,1),1)]
  | 31 => [((0,2),1), ((2,0),-1)]
  | 32 => [((0,1),-1), ((1,0),1)]
  | _ => []
def rRefG (i : PairIx) : Row :=
  match i.1.val * 10 + i.2.val with
  | 1 => [((0,1),2), ((1,0),-2)]
  | 2 => [((0,2),2), ((2,0),-2)]
  | 3 => [((0,3),2), ((3,0),-2)]
  | 10 => [((0,1),-2), ((1,0),2)]
  | 12 => [((1,2),2), ((2,1),-2)]
  | 13 => [((1,3),2), ((3,1),-2)]
  | 20 => [((0,2),-2), ((2,0),2)]
  | 21 => [((1,2),-2), ((2,1),2)]
  | 23 => [((2,3),2), ((3,2),-2)]
  | 30 => [((0,3),-2), ((3,0),2)]
  | 31 => [((1,3),-2), ((3,1),2)]
  | 32 => [((2,3),-2), ((3,2),2)]
  | _ => []
theorem rRefq : validTable rReff rRefQ = true := by decide +kernel
theorem rRefg : gtest rReff rRefQ rRefG = true := by decide +kernel
theorem rRefcalc : invZ rReff rRefG = (24, 0, 96, 144, 48) := by decide +kernel
theorem rRefdata : data4 (integerForm rReff) = (1, 0, 0, 0, 0) := by
  rw [data4_cert rRefq rRefg, rRefcalc]; norm_num [decode]

end MAAT
