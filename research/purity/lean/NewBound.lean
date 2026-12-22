import Bound
import NewCuts
import NewTop
import NewProducts
noncomputable section
namespace Sharper
open SharedR
set_option maxHeartbeats 6200000

theorem extremes (W a j : ℝ) (hw : 94/75 ≤ W) (h : High W a) (l : Low W j) :
    a ≤ 0.71616 ∧ 0.09 ≤ j := by
  obtain ⟨R,P,c,G,prod,gain,cs,scaled⟩ := h
  obtain ⟨r,k,p,nn,hi,h9,h10,hs⟩ := l
  constructor
  · by_contra! big
    linarith only [big,hw,prod,gain,cs,scaled,sq_nonneg (G-400*(1-a)/351),sq_nonneg (a-0.71616)]
  · by_contra! bad
    linarith only [hw,nn,bad,hi,h9,h10,hs,mul_nonneg nn (sub_nonneg.mpr bad.le),sq_nonneg j]

theorem scalar_cap (W a b c d e f g h i j P Q4 : ℝ)
    (ord : b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ e ≤ d ∧ f ≤ e ∧ g ≤ f ∧ h ≤ g ∧ i ≤ h ∧ j ≤ i)
    (tr : a+b+c+d+e+f+g+h+i+j=4)
    (sqtr : a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2=56/27)
    (hh : High W a) (ll : Low W j)
    (common : ∃ R : ℝ, W-R ≤ 6*j*(1-j) ∧ Sharper.First W j h R ∧ Sharper.Second W j h R ∧ Sharper.Nested W j h f R)
    (h3 : Top3 W (a+b+c) P) (u3 : Delete3 a b c P)
    (h4 : Top4 W (a+b+c+d) Q4) (u4 : Delete4 a b c d Q4) :
    W < 94/75 ∧ (W+58/27)/36 < 9184/97200 ∧ (W+58/27)/36 < 91885/972000 := by
  suffices q : W < 94/75 by exact ⟨q,by linarith only [q],by linarith only [q]⟩
  by_contra! hW
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := ord
  obtain ⟨am,jm⟩ := Sharper.extremes W a j hW hh ll
  obtain ⟨R,floor,t1,t2,t3⟩ := common
  have th := Sharper.first_cut W j h R hW jm floor t1
  have ti := Sharper.second_cut W j h R hW jm floor t2
  have tf := Sharper.nested_cut W j h f R hW jm (by linarith) (by linarith) floor t3
  have q3 := balanced3 _ _ _ _ o1 o2 u3
  have q4 := balanced4 _ _ _ _ _ u4
  have T3 : Top3 W (a+b+c) ((3-(a+b+c))^2/3) := by
    obtain ⟨A,B,C,E,x,y,h1,h2,h3a,h4a,h5,h6,h7,h8,h9,h10,h11⟩ := h3
    exact ⟨A,B,C,E,x,y,h1,h2,h3a,h4a,h5,h6,h7,h8,h9,h10,by linarith only [q3,h11]⟩
  have tm := Sharper.three W a b c hW am o1 o2 T3
  have L : 2.5905 ≤ a+b+c+d := by
    by_contra! bad
    have z := Sharper.spectrum a b c d e f g h i j tr (sub_nonneg.mpr o1) (sub_nonneg.mpr o2)
      (sub_nonneg.mpr o3) (sub_nonneg.mpr o4) (sub_nonneg.mpr o5) (sub_nonneg.mpr o6)
      (sub_nonneg.mpr o7) (sub_nonneg.mpr o8) (sub_nonneg.mpr o9)
      (by linarith only [am]) (by linarith only [jm]) (by linarith only [bad])
      (by linarith only [tm]) (by linarith only [th]) (by linarith only [ti]) (by linarith only [tf])
    linarith only [z,sqtr]
  exact (not_lt.mpr hW) (Sharper.finish _ _ _ L (by linarith only [am,o1,o2,o3])
    (by
      have aux := pow_le_pow_left₀ (show 0 ≤ 4-(a+b+c+d) by linarith only [am,o1,o2,o3])
        (show 4-(a+b+c+d) ≤ 4-2.5905 by linarith only [L]) 2
      linarith only [q4,aux]) h4)
#print axioms extremes
#print axioms scalar_cap
end Sharper
