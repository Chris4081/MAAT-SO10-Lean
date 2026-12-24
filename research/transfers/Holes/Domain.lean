import Holes.Intervals
/-! Exact feasible intervals for the defect in every sector through nine orbitals. -/
noncomputable section
namespace ParticleHole
open Fock16 Finset
set_option maxHeartbeats 3200000
variable {d n m : ℕ}

def feasible (d n : ℕ) (D : ℝ) :=
  ∃ x : H (Fin d), grade n x ∧ ‖x‖^2=1 ∧ delta n x = D

def cap (d k : ℕ) : ℝ :=
  if k ≤ 1 then 0 else if k=2 then 2-2/((d/2:ℕ):ℝ)
  else if k=3 then 3-9/(d:ℝ) else if d=8 then 2 else 20/9

theorem dual_feasible (hd : d=n+m) (D : ℝ) :
    feasible d n D ↔ feasible d m D := by
  have move {a b : ℕ} (e : d=a+b) (f : feasible d a D) : feasible d b D := by
    obtain ⟨x,hx,hu,rfl⟩ := f
    have g : Fintype.card (Fin d) = a+b := by rw [Fintype.card_fin,e]
    exact ⟨dual x,dual_grade x hx g,dual_unit x hu,dual_delta x hx hu g⟩
  exact ⟨move hd,move (by omega)⟩

theorem feasible_p (hn : 0 < n) (p : ℝ) :
    (fibre (Fin d) n p).Nonempty ↔ feasible d n ((n:ℝ)-n^2*p) := by
  constructor
  · rintro ⟨_,x,hx,hu,rfl,_⟩
    exact ⟨x,hx,hu,delta_purity x hn⟩
  rintro ⟨x,hx,hu,e⟩
  rw [delta_purity _ hn] at e
  exact ⟨_,x,hx,hu,mul_left_cancel₀ (by positivity : (n:ℝ)^2≠0)
    (by linarith only [e] : (n:ℝ)^2*purity1 n x = (n:ℝ)^2*p),rfl⟩

theorem interval_of_p (hn : 0<n) (L U : ℝ)
    (u : U=(n:ℝ)-(n:ℝ)^2*L)
    (e : ∀ p : ℝ, (fibre (Fin d) n p).Nonempty ↔ p ∈ Set.Icc L (1/n)) (D : ℝ) :
    feasible d n D ↔ D ∈ Set.Icc (0:ℝ) U := by
  have h := e (((n:ℝ)-D)/n^2)
  rw [feasible_p hn,mul_div_cancel₀ _ (by positivity),sub_sub_cancel,
    Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)] at h
  have q : (1/(n:ℝ))*n^2=n := by field_simp
  rw [h,q,u,Set.mem_Icc]
  constructor <;> intro t <;> constructor <;> linarith only [t.1,t.2]

theorem tiny (hn : n≤1) (hd : n≤d) (D : ℝ) : feasible d n D ↔ D=0 := by
  have nil (x : H (Fin d)) (hx : grade n x) (hu : ‖x‖^2=1) : delta n x=0 := by
    have e := small x hx hu (by omega)
    interval_cases n
    · simp [delta,S,one,take_vac _ hx]
    · have h (i j : Fin d) : take j (take i x) = 0 := take_vac _ (take_grade x hx i) j
      norm_num [residual,count2,Q,two,h] at e
      linarith only [e]
  constructor
  · rintro ⟨x,hx,hu,rfl⟩
    exact nil _ hx hu
  rintro rfl
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show n ≤ (univ : Finset (Fin d)).card by simpa using hd)
  let x : H (Fin d) := EuclideanSpace.single s 1
  have hx : grade n x := by
    intro u ne
    simp [x,EuclideanSpace.single_apply,show u ≠ s from fun h => ne (h ▸ hs)]
  have hu : ‖x‖^2=1 := by simp [x]
  exact ⟨x,hx,hu,nil _ hx hu⟩

theorem domain_small (hd : d ≤ 9) (hn : 2*n ≤ d) (D : ℝ) :
    feasible d n D ↔ D ∈ Set.Icc (0:ℝ) (cap d n) := by
  by_cases a : n ≤ 1
  · rw [tiny a (by omega),cap,if_pos a,Set.mem_Icc]
    exact ⟨fun h => ⟨h.ge,h.le⟩,fun h => le_antisymm h.2 h.1⟩
  have b : n≥2 := by omega
  have c : n≤4 := by omega
  interval_cases n
  · refine interval_of_p (by decide) (1/(↑(2*(d/2):ℕ):ℝ)) _ ?_ (fun p => ?_) D
    · change cap d 2 = 2 - (2:ℝ)^2 * (1/(↑(2*(d/2):ℕ):ℝ))
      norm_num [cap]
      ring
    · simpa only [Nat.cast_ofNat] using Low.domain2 (d:=d) hn hd p
  · refine interval_of_p (by decide) (1/d) _ ?_ (fun p => ?_) D
    · norm_num [cap]
      ring
    · simpa only [Nat.cast_ofNat] using Low.domain3 (d:=d) hn hd p
  · rcases (by omega : d=8 ∨ d=9) with rfl|rfl
    · refine interval_of_p (by decide) (1/8) _ (by norm_num [cap]) (fun p => ?_) D
      simpa only [Nat.cast_ofNat] using domain8 p
    · refine interval_of_p (by decide) (1/9) _ (by norm_num [cap]) (fun p => ?_) D
      simpa only [Nat.cast_ofNat] using domain9 p

theorem domain_all (hn : 2 ≤ n) (h : n ≤ d) (hd : d ≤ 9) (p : ℝ) :
    (fibre (Fin d) n p).Nonempty ↔
      (n:ℝ)-n^2*p ∈ Set.Icc (0:ℝ) (cap d (min n (d-n))) := by
  rw [feasible_p (by omega : 0<n)]
  rcases le_total n (d-n) with l|l
  · rw [min_eq_left l]
    exact domain_small hd (by omega) _
  rw [min_eq_right l,dual_feasible (show d=n+(d-n) by omega)]
  exact domain_small hd (by omega) _

#print axioms domain_all
end ParticleHole
