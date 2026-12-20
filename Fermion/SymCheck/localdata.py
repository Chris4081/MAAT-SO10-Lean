from pathlib import Path
import json

base = Path(__file__).parent
C = json.loads((base / "cert.json").read_text())["center"]
src = [
    """import SymCheck.PairModel
noncomputable section
namespace PairBox
set_option maxHeartbeats 6000000
def gap (x : PairAmp) : Prop :=
  0.5 < degree x 0 ∧ 0.5 < degree x 1 ∧ degree x 2 < 0.5 ∧
  degree x 3 < 0.5 ∧ degree x 4 < 0.5
def value (x : PairAmp) := (W x+58/27)/36
lemma euler (x : PairAmp) (a b c L : ℝ) (adm : admissible x L) (crit : normal x a b c=0) :
    W x = 2*a+(56/27)*b+c*L := by
  have t : W x = 2*(∑i,x i*normal x a b c i)+2*a*(∑i,x i^2)
      +2*b*(∑i,degree x i^2)+2*c*(degree x 0+degree x 1) := by
    simp [W,normal,haf,degree,Fin.sum_univ_succ]
    ring
  obtain ⟨n,d,l⟩ := adm
  rw [crit,n,show (∑i,degree x i^2)=28/27 by linarith only [d],← l] at t ⊢
  simp at t
  linarith only [t]
theorem localized :
    ∃ z : X, Valid z ∧ gap (minus z) ∧ gap (plus z) ∧
      0.08879461406121816 < value (minus z) ∧ value (minus z) < 0.08879461406121817 ∧
      value (minus z)=value (plus z) ∧
      2.56204556485920824162892578 < z 18 ∧ z 18 < 2.56204556485920824162892580 ∧
      0 < z 9/18 ∧ z 9/18 < z 17/18 ∧ 0.7 < degree (minus z) 0 ∧ degree (plus z) 0 < 0.65 ∧
      (∀ i, 0 < minus z i) ∧ (∀ i, 0 < plus z i) := by
  obtain ⟨u,h,v⟩ := rawRoot
  have ev := from_eq (actual u) v
  have e := euler _ _ _ _ _ ev.1 ev.2.2.1
  have b (i : Fin 19) : -1 ≤ u i ∧ u i ≤ 1 := by
    exact abs_le.mp (by simpa using (norm_le_pi_norm u i).trans h)""".replace(
        "by linarith only [d],← l] at t ⊢", "by linarith only [d]] at t\n  rw [← l]"
    )
]
for i in list(range(10)) + [10, 11, 12, 13, 14, 17, 18]:
    N = 10**22
    a = C[i] // (10**14) - 1
    lo = f"({a}/{N}:ℝ)"
    hi = f"({a + 3}/{N}:ℝ)"
    for sg, name, num in [("≤", f"l{i}", lo), ("≥", f"r{i}", hi)]:
        src.append(
            f"  have {name} : {num} {sg} actual u {i} := by norm_num [actual,show center {i} = {C[i]} by rfl];linarith only [(b {i}).1,(b {i}).2]"
        )
    if i < 7 or 10 <= i <= 14:
        src.append(f"  have ll{i} := pow_le_pow_left₀ (by norm_num : 0 ≤ {lo}) l{i} 2")
        src.append(
            f"  have rr{i} := pow_le_pow_left₀ (show 0 ≤ actual u {i} by linarith only [l{i}]) r{i} 2"
        )
src += ["  refine ⟨actual u,ev,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩"]
for name, ids in [("minus", range(7)), ("plus", range(10, 15))]:
    src.append(
        f"  · refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [degree,{name}] <;> linarith only ["
        + ", ".join(f"ll{i},rr{i}" for i in ids)
        + "]"
    )
src += [
    """  · rw [value,e]
    linarith only [l7,l8,mul_le_mul l9 l18 (by norm_num) (by linarith only [l9])]
  · rw [value,e]
    linarith only [r7,r8,mul_le_mul r9 r18 (by linarith only [l18]) (by norm_num)]
  · rw [value,value,ev.2.2.2.2]
  · norm_num [actual,show center 18 = """
    + str(C[18])
    + """ by rfl];linarith only [(b 18).1]
  · norm_num [actual,show center 18 = """
    + str(C[18])
    + """ by rfl];linarith only [(b 18).2]
  · linarith only [l9]
  · linarith only [l17,r9]
  · simp [degree,minus];linarith only [ll0,ll1,ll2]
  · simp [degree,plus];linarith only [rr10,rr11,rr12]
  · intro j; fin_cases j <;> simp [minus] <;> linarith only [l0,l1,l2,l3,l4,l5,l6]
  · intro j; fin_cases j <;> simp [plus] <;> linarith only [l10,l11,l12,l13,l14]
end PairBox
#print axioms PairBox.localized"""
]
(base / "LocalData.lean").write_text("\n".join(src) + "\n")
