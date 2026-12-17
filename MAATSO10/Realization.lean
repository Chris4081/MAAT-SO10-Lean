import MAATSO10.Measure
noncomputable section
namespace MAAT

def pack (R : A4) : Four := fun s =>
  let f := s.val.orderEmbOfFin s.property
  R (f 0) (f 1) (f 2) (f 3)

theorem e_pack_sorted (R : A4) (a b c d : Axis) (p : a < b) (q : b < c) (r : c < d) :
    e (pack R) a b c d = R a b c d := by
  have u := lt_trans p q
  have v := lt_trans q r
  have w := lt_trans p v
  have hs : ({a,b,c,d} : Finset Axis).card = 4 := by
    simp [p.ne,q.ne,r.ne,u.ne,v.ne,w.ne]
  let f : Fin 4 → Axis := ![a,b,c,d]
  have h : f = ({a,b,c,d} : Finset Axis).orderEmbOfFin hs := by
    apply Finset.orderEmbOfFin_unique
    · intro i; fin_cases i <;> simp [f]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact p | exact q | exact r | exact u | exact v | exact w | contradiction
  simp only [e,pick,dif_pos hs,pack,← h,sgn4]
  simp [cmp,p,q,r,u,v,w,f]

theorem e_pack (R : A4) (h : alt R) (a b c d : Axis) : e (pack R) a b c d = R a b c d := by
  let weight (i j k l : Axis) := i.val*1000+j.val*100+k.val*10+l.val
  generalize he : weight a b c d = n
  induction n using Nat.strong_induction_on generalizing a b c d with
  | h n ih =>
    subst n
    rcases lt_trichotomy a b with p|p|p
    · rcases lt_trichotomy b c with q|q|q
      · rcases lt_trichotomy c d with r|r|r
        · exact e_pack_sorted R a b c d p q r
        · subst d; linarith only [flip₃ (pack R) a b c c,h.2.2 a b c c]
        · rw [flip₃ _ a b d c, h.2.2 a b d c, ih _ (by show a.val*1000+b.val*100+d.val*10+c.val < a.val*1000+b.val*100+c.val*10+d.val; have hh : d.val < c.val := r; omega) a b d c rfl]
      · subst c; linarith only [flip₂ (pack R) a b b d,h.2.1 a b b d]
      · rw [flip₂ _ a c b d,h.2.1 a c b d,ih _ (by show a.val*1000+c.val*100+b.val*10+d.val < a.val*1000+b.val*100+c.val*10+d.val; have hh : c.val < b.val := q; omega) a c b d rfl]
    · subst b; linarith only [flip₁ (pack R) a a c d,h.1 a a c d]
    · rw [flip₁ _ b a c d,h.1 b a c d,ih _ (by show b.val*1000+a.val*100+c.val*10+d.val < a.val*1000+b.val*100+c.val*10+d.val; have hh : b.val < a.val := p; omega) b a c d rfl]
theorem pack_e (X : Four) : pack (e X) = X := by
  funext s
  obtain ⟨s,hs⟩ := s
  obtain ⟨a,b,c,d,p,q,r,u,v,w,eq⟩ := Finset.card_eq_four.mp hs
  subst s
  have he := e_pack _ (e_alt X) a b c d
  simp only [e,pick,dif_pos hs] at he
  have hu : (sgn4 a b c d : ℝ)^2 = 1 := by exact_mod_cast sign_unit a b c d hs
  exact mul_left_cancel₀ (by intro h; rw [h] at hu; norm_num at hu) he
end MAAT
