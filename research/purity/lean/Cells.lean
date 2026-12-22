import Cost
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


theorem cell0 (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0*(2/3+D/2) ≤ c) (hi : c ≤ 0.1226*(2/3+D/2)) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c 10 0 data (by linarith) (by linarith) (by linarith)
  · exact Or.inl rfl
  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]

theorem cell1 (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0.1226*(2/3+D/2) ≤ c) (hi : c ≤ 0.1693*(2/3+D/2)) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c 6.4423 0.2151 data (by linarith) (by linarith) (by linarith)
  · right
    refine ⟨by linarith only [d0,lo],?_⟩
    linarith only [mul_nonneg a b,sq_nonneg (c-0.1226*(2/3+D/2)),sq_nonneg (0.1693*(2/3+D/2)-c)]
  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]

theorem cell2 (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0.1693*(2/3+D/2) ≤ c) (hi : c ≤ 0.2001*(2/3+D/2)) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c 5.4422 0.3489 data (by linarith) (by linarith) (by linarith)
  · right
    refine ⟨by linarith only [d0,lo],?_⟩
    linarith only [mul_nonneg a b,sq_nonneg (c-0.1693*(2/3+D/2)),sq_nonneg (0.2001*(2/3+D/2)-c)]
  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]

theorem cell3 (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0.2001*(2/3+D/2) ≤ c) (hi : c ≤ 0.2245*(2/3+D/2)) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c 4.8376 0.4497 data (by linarith) (by linarith) (by linarith)
  · right
    refine ⟨by linarith only [d0,lo],?_⟩
    linarith only [mul_nonneg a b,sq_nonneg (c-0.2001*(2/3+D/2)),sq_nonneg (0.2245*(2/3+D/2)-c)]
  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]

theorem cell4 (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0.2245*(2/3+D/2) ≤ c) (hi : c ≤ 0.247*(2/3+D/2)) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c 4.3863 0.537 data (by linarith) (by linarith) (by linarith)
  · right
    refine ⟨by linarith only [d0,lo],?_⟩
    linarith only [mul_nonneg a b,sq_nonneg (c-0.2245*(2/3+D/2)),sq_nonneg (0.247*(2/3+D/2)-c)]
  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]

theorem cell5 (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0.247*(2/3+D/2) ≤ c) (hi : c ≤ 0.2706*(2/3+D/2)) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c 3.9956 0.6233 data (by linarith) (by linarith) (by linarith)
  · right
    refine ⟨by linarith only [d0,lo],?_⟩
    linarith only [mul_nonneg a b,sq_nonneg (c-0.247*(2/3+D/2)),sq_nonneg (0.2706*(2/3+D/2)-c)]
  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]

theorem cell6 (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0.2706*(2/3+D/2) ≤ c) (hi : c ≤ 0.2993*(2/3+D/2)) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c 3.607 0.7197 data (by linarith) (by linarith) (by linarith)
  · right
    refine ⟨by linarith only [d0,lo],?_⟩
    linarith only [mul_nonneg a b,sq_nonneg (c-0.2706*(2/3+D/2)),sq_nonneg (0.2993*(2/3+D/2)-c)]
  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]

theorem cell7 (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0.2993*(2/3+D/2) ≤ c) (hi : c ≤ 0.3415*(2/3+D/2)) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c 3.1607 0.8441 data (by linarith) (by linarith) (by linarith)
  · right
    refine ⟨by linarith only [d0,lo],?_⟩
    linarith only [mul_nonneg a b,sq_nonneg (c-0.2993*(2/3+D/2)),sq_nonneg (0.3415*(2/3+D/2)-c)]
  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]

theorem cell8 (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0.3415*(2/3+D/2) ≤ c) (hi : c ≤ 0.4176*(2/3+D/2)) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c 2.8117 1.0313 data (by linarith) (by linarith) (by linarith)
  · right
    refine ⟨by linarith only [d0,lo],?_⟩
    linarith only [mul_nonneg a b,sq_nonneg (c-0.3415*(2/3+D/2)),sq_nonneg (0.4176*(2/3+D/2)-c)]
  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]

theorem cell9 (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0.4176*(2/3+D/2) ≤ c) (hi : c ≤ 0.44*(2/3+D/2)) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c 2.8396 1.1286 data (by linarith) (by linarith) (by linarith)
  · right
    refine ⟨by linarith only [d0,lo],?_⟩
    linarith only [mul_nonneg a b,sq_nonneg (c-0.4176*(2/3+D/2)),sq_nonneg (0.44*(2/3+D/2)-c)]
  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]

theorem cell10 (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0.56*(2/3+D/2) ≤ c) (hi : c ≤ 0.6514*(2/3+D/2)) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c 2.0866 1.3168 data (by linarith) (by linarith) (by linarith)
  · right
    refine ⟨by linarith only [d0,lo],?_⟩
    linarith only [mul_nonneg a b,sq_nonneg (c-0.56*(2/3+D/2)),sq_nonneg (0.6514*(2/3+D/2)-c)]
  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]

theorem cell11 (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0.6514*(2/3+D/2) ≤ c) (hi : c ≤ 0.7433*(2/3+D/2)) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c 1.7394 1.0897 data (by linarith) (by linarith) (by linarith)
  · right
    refine ⟨by linarith only [d0,lo],?_⟩
    linarith only [mul_nonneg a b,sq_nonneg (c-0.6514*(2/3+D/2)),sq_nonneg (0.7433*(2/3+D/2)-c)]
  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]

theorem cell12 (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0.7433*(2/3+D/2) ≤ c) (hi : c ≤ 0.8775*(2/3+D/2)) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c 1.575 0.9386 data (by linarith) (by linarith) (by linarith)
  · right
    refine ⟨by linarith only [d0,lo],?_⟩
    linarith only [mul_nonneg a b,sq_nonneg (c-0.7433*(2/3+D/2)),sq_nonneg (0.8775*(2/3+D/2)-c)]
  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]

theorem cell13 (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31)
    (lo : 0.8775*(2/3+D/2) ≤ c) (hi : c ≤ 1.0*(2/3+D/2)) : W ≤ 31/27 := by
  have a := sub_nonneg.mpr lo
  have b := sub_nonneg.mpr hi
  have g := sub_nonneg.mpr du
  apply interval W D c 1.2871 0.5891 data (by linarith) (by linarith) (by linarith)
  · right
    refine ⟨by linarith only [d0,lo],?_⟩
    linarith only [mul_nonneg a b,sq_nonneg (c-0.8775*(2/3+D/2)),sq_nonneg (1.0*(2/3+D/2)-c)]
  · linarith only [mul_nonneg a b,mul_nonneg a d0,mul_nonneg b d0,
      mul_nonneg a g,mul_nonneg b g,mul_nonneg g d0,sq_nonneg (0.31-D),sq_nonneg D,
      a,b,d0,g]

theorem even (W D c : ℝ) (data : EvenData W D c) (d0 : 0 ≤ D) (du : D ≤ 0.31) :
    W ≤ 31/27 := by
  have low : 0*(2/3+D/2) ≤ c ∧ c ≤ 1*(2/3+D/2) := by
    obtain ⟨p,u,H,g,hc,_,_,he,_⟩ := data
    constructor <;> linarith
  by_cases z0 : c ≤ 0.1226*(2/3+D/2)
  · exact cell0 _ _ _ data d0 du low.1 z0
  by_cases z1 : c ≤ 0.1693*(2/3+D/2)
  · exact cell1 _ _ _ data d0 du (le_of_not_ge z0) z1
  by_cases z2 : c ≤ 0.2001*(2/3+D/2)
  · exact cell2 _ _ _ data d0 du (le_of_not_ge z1) z2
  by_cases z3 : c ≤ 0.2245*(2/3+D/2)
  · exact cell3 _ _ _ data d0 du (le_of_not_ge z2) z3
  by_cases z4 : c ≤ 0.247*(2/3+D/2)
  · exact cell4 _ _ _ data d0 du (le_of_not_ge z3) z4
  by_cases z5 : c ≤ 0.2706*(2/3+D/2)
  · exact cell5 _ _ _ data d0 du (le_of_not_ge z4) z5
  by_cases z6 : c ≤ 0.2993*(2/3+D/2)
  · exact cell6 _ _ _ data d0 du (le_of_not_ge z5) z6
  by_cases z7 : c ≤ 0.3415*(2/3+D/2)
  · exact cell7 _ _ _ data d0 du (le_of_not_ge z6) z7
  by_cases z8 : c ≤ 0.4176*(2/3+D/2)
  · exact cell8 _ _ _ data d0 du (le_of_not_ge z7) z8
  by_cases z9 : c ≤ 0.44*(2/3+D/2)
  · exact cell9 _ _ _ data d0 du (le_of_not_ge z8) z9
  by_cases z : c ≤ 0.56*(2/3+D/2)
  · exact center _ _ _ data d0 du (le_of_not_ge z9) z
  by_cases z10 : c ≤ 0.6514*(2/3+D/2)
  · exact cell10 _ _ _ data d0 du (le_of_not_ge z) z10
  by_cases z11 : c ≤ 0.7433*(2/3+D/2)
  · exact cell11 _ _ _ data d0 du (le_of_not_ge z10) z11
  by_cases z12 : c ≤ 0.8775*(2/3+D/2)
  · exact cell12 _ _ _ data d0 du (le_of_not_ge z11) z12
  exact cell13 _ _ _ data d0 du (le_of_not_ge z12) (by linarith only [low.2])
#print axioms even
end VZero
