"""Generate individual interval certificates for the even sector."""
from pathlib import Path
import ast
root=Path(__file__).parent
rows=[ast.literal_eval(s) for s in (root/'mesh.txt').read_text().splitlines()]
out="""import Cost
noncomputable section
namespace VZero
set_option maxHeartbeats 6000000

theorem center (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0.44*(2/3+D/2) ≤ c) (hi : c ≤ 0.56*(2/3+D/2)) : W ≤ 31/27 := by
  obtain ⟨p,u,H,g,hc,hu,hp,he,pp,hh,cost,w⟩ := data
  have l := sub_nonneg.mpr lo
  have r := sub_nonneg.mpr hi
  have kc : 0.9*c ≤ p := by
    by_contra! h
    linarith only [pp,mul_pos (sub_pos.mpr h) (show 0 < 0.9*c+p by linarith),
      mul_nonneg r (sub_nonneg.mpr du),mul_nonneg r d0,mul_nonneg r l,
      mul_nonneg d0 (sub_nonneg.mpr du),d0,sub_nonneg.mpr du,r]
  have z := drop p u c H 1.90 (by linarith) hu hc (by linarith) hh
  have ch := pay _ _ _ _ _ 1.90 1.27 cost (by linarith) (by linarith) (by linarith)
    (by linarith only [mul_nonneg l r,sq_nonneg (c-0.44*(2/3+D/2)),sq_nonneg (0.56*(2/3+D/2)-c)])
  have pc : 2*p ≤ 5/3+D/2-2*c := by
    by_contra! h
    linarith only [pp,sq_nonneg ((2/3-D/4-c/2)-3*(1/3+D/4-c/2)),
      mul_pos (sub_pos.mpr h) (show 0 < 2*p+(5/3+D/2-2*c) by linarith)]
  have g1 := pow_le_pow_left₀ (add_nonneg hp hc)
    (show p+c ≤ (5/3+D/2)/2 by linarith only [pc]) 2
  linarith only [z,ch,g1,w,d0,mul_nonneg d0 (sub_nonneg.mpr du),sq_nonneg (c-(1/3+D/4))]
#print axioms center

"""
def eq(r):return f'{r}*(2/3+D/2)'
for i,(l,r,k,m) in enumerate(rows):
 out+=f"""
theorem cell{i} (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : {eq(l)} ≤ c) (hi : c ≤ {eq(r)}) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c {k} {m} data (by linarith) (by linarith) (by linarith)
"""
 if i==0:out+='  · exact Or.inl rfl\n'
 else:out+=f"""  · right
    refine ⟨by linarith only [d0,lo],?_⟩
    linarith only [mul_nonneg a b,sq_nonneg (c-{eq(l)}),sq_nonneg ({eq(r)}-c)]
"""
 out+="""  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]
"""
out+="""
theorem even (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31) :
    W ≤ 31/27 := by
  have low : 0*(2/3+D/2) ≤ c ∧ c ≤ 1*(2/3+D/2) := by
    obtain ⟨p,u,H,g,hc,_,_,he,_⟩ := data
    constructor <;> linarith
"""
last='low.1'
for i,(l,r,k,m) in enumerate(rows):
 if l==.56:
  out+=f"""  by_cases z : c ≤ {eq(l)}
  · exact center _ _ _ data d0 du {last} z
"""
  last='(le_of_not_ge z)'
 if r==1:
  out+=f'  exact cell{i} _ _ _ data d0 du {last} (by linarith only [low.2])\n'
 else:
  out+=f"""  by_cases z{i} : c ≤ {eq(r)}
  · exact cell{i} _ _ _ data d0 du {last} z{i}
"""
  last=f'(le_of_not_ge z{i})'
out+='#print axioms even\nend VZero\n'
(root/'Cells.lean').write_text(out)
