import MAATSO10.OccupancyFive
/-! Exact rational certificates in ten ordered eigenvalues. A numerical
linear program suggested the multipliers. Lean checks the identities. -/
noncomputable section
namespace MAAT.Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem spectral_quarter (n a b c d e f g h i j : ℝ)
    (ht : a+b+c+d+e+f+g+h+i+j = 4*n)
    (u : a ≤ n) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (de : e ≤ d)
    (ef : f ≤ e) (fg : g ≤ f) (gh : h ≤ g) (hi : i ≤ h) (ij : j ≤ i) (lo : 0 ≤ j)
    (s : a+b+c ≤ 9/4*n) (v : a+b+c+d+e ≤ 13/4*n) :
    11/8*n^2 ≤ 4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2) := by
  have h0 := sub_nonneg.mpr ab
  have h1 := sub_nonneg.mpr bc
  have h2 := sub_nonneg.mpr cd
  have h3 := sub_nonneg.mpr de
  have h4 := sub_nonneg.mpr ef
  have h5 := sub_nonneg.mpr fg
  have h6 := sub_nonneg.mpr gh
  have h7 := sub_nonneg.mpr hi
  have h8 := sub_nonneg.mpr ij
  have h10 := sub_nonneg.mpr u
  have h11 := sub_nonneg.mpr s
  have h12 := sub_nonneg.mpr v
  have hn : n = (a+b+c+d+e+f+g+h+i+j)/4 := by linarith only [ht]
  rw [hn] at h10 h11 h12 ⊢
  linear_combination
    (41/90) * (mul_nonneg h0 h2) +
    (1/20) * (mul_nonneg h0 h3) +
    (4/9) * (mul_nonneg h0 h4) +
    (2/5) * (mul_nonneg h0 h8) +
    (47/180) * (mul_nonneg h0 lo) +
    (41/36) * (mul_nonneg h0 h10) +
    (1/3) * (mul_nonneg h0 h12) +
    (221/180) * (mul_nonneg h1 h2) +
    (11/30) * (mul_nonneg h1 h3) +
    (19/120) * (mul_nonneg h1 h7) +
    (31/60) * (mul_nonneg h1 h8) +
    (88/135) * (mul_nonneg h1 lo) +
    (5/18) * (mul_nonneg h1 h10) +
    (5/3) * (mul_nonneg h1 h11) +
    (17/90) * (mul_nonneg h2 h4) +
    (19/60) * (mul_nonneg h2 h5) +
    (5/54) * (mul_nonneg h2 lo) +
    (11/10) * (mul_nonneg h2 h10) +
    (71/90) * (mul_nonneg h2 h11) +
    (13/10) * (mul_nonneg h2 h12) +
    (197/180) * (mul_nonneg h3 h4) +
    (13/10) * (mul_nonneg h3 h5) +
    (17/60) * (mul_nonneg h3 h6) +
    (83/240) * (mul_nonneg h3 h7) +
    (28/45) * (mul_nonneg h3 h10) +
    (7/3) * (mul_nonneg h3 h12) +
    (32/27) * (mul_nonneg h4 h5) +
    (10/27) * (mul_nonneg h4 h6) +
    (503/360) * (mul_nonneg h4 h7) +
    (217/135) * (mul_nonneg h4 h8) +
    (29/12) * (mul_nonneg h4 lo) +
    (5/4) * (mul_nonneg h4 h10) +
    (37/27) * (mul_nonneg h4 h12) +
    (101/180) * (mul_nonneg h5 h7) +
    (13/20) * (mul_nonneg h5 h8) +
    (161/135) * (mul_nonneg h5 lo) +
    (17/54) * (mul_nonneg h5 h10) +
    (5/3) * (mul_nonneg h5 h12) +
    (461/360) * (mul_nonneg h6 h7) +
    (73/30) * (mul_nonneg h6 h8) +
    (701/180) * (mul_nonneg h6 lo) +
    (29/108) * (mul_nonneg h6 h10) +
    (1/3) * (mul_nonneg h6 h11) +
    (337/360) * (mul_nonneg h7 h8) +
    (1099/540) * (mul_nonneg h7 lo) +
    (23/360) * (mul_nonneg h7 h10) +
    (1/16) * (mul_nonneg h7 h11) +
    (271/720) * (mul_nonneg h7 h12) +
    (146/135) * (mul_nonneg h8 lo) +
    (62/135) * (mul_nonneg h8 h10) +
    (1/45) * (mul_nonneg lo h12) +
    (5/27) * (mul_nonneg h10 h12) +
    (2/3) * (mul_nonneg h11 h12)

theorem spectral_three_tenths (n a b c d e f g h i j : ℝ)
    (ht : a+b+c+d+e+f+g+h+i+j = 4*n)
    (u : a ≤ n) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (de : e ≤ d)
    (ef : f ≤ e) (fg : g ≤ f) (gh : h ≤ g) (hi : i ≤ h) (ij : j ≤ i) (lo : 0 ≤ j)
    (s : a+b+c ≤ 23/10*n) (v : a+b+c+d+e ≤ 33/10*n) :
    33/25*n^2 ≤ 4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2) := by
  have h0 := sub_nonneg.mpr ab
  have h1 := sub_nonneg.mpr bc
  have h2 := sub_nonneg.mpr cd
  have h3 := sub_nonneg.mpr de
  have h4 := sub_nonneg.mpr ef
  have h5 := sub_nonneg.mpr fg
  have h6 := sub_nonneg.mpr gh
  have h7 := sub_nonneg.mpr hi
  have h8 := sub_nonneg.mpr ij
  have h10 := sub_nonneg.mpr u
  have h11 := sub_nonneg.mpr s
  have h12 := sub_nonneg.mpr v
  have hn : n = (a+b+c+d+e+f+g+h+i+j)/4 := by linarith only [ht]
  rw [hn] at h10 h11 h12 ⊢
  linear_combination
    (20591/47096) * (mul_nonneg h0 h2) +
    (1556/2755) * (mul_nonneg h0 h4) +
    (417/377) * (mul_nonneg h0 h10) +
    (3/5) * (mul_nonneg h0 h12) +
    (114783/94192) * (mul_nonneg h1 h2) +
    (23596/79895) * (mul_nonneg h1 h3) +
    (390789/2556640) * (mul_nonneg h1 h7) +
    (7499/22040) * (mul_nonneg h1 h8) +
    (52/95) * (mul_nonneg h1 lo) +
    (80/377) * (mul_nonneg h1 h10) +
    (4716/2755) * (mul_nonneg h1 h11) +
    (20282/79895) * (mul_nonneg h2 h4) +
    (567401/1278320) * (mul_nonneg h2 h5) +
    (44153/639160) * (mul_nonneg h2 h6) +
    (531/13456) * (mul_nonneg h2 lo) +
    (1192809/1224496) * (mul_nonneg h2 h10) +
    (74945/94192) * (mul_nonneg h2 h11) +
    (1513671/1278320) * (mul_nonneg h2 h12) +
    (18/841) * (mul_nonneg h3 h3) +
    (93456/79895) * (mul_nonneg h3 h4) +
    (114344/79895) * (mul_nonneg h3 h5) +
    (345/841) * (mul_nonneg h3 h6) +
    (142589/430592) * (mul_nonneg h3 h7) +
    (1123/6728) * (mul_nonneg h3 h8) +
    (4562/10933) * (mul_nonneg h3 h10) +
    (179898/79895) * (mul_nonneg h3 h12) +
    (24438/19285) * (mul_nonneg h4 h5) +
    (10306/19285) * (mul_nonneg h4 h6) +
    (197526789/143171840) * (mul_nonneg h4 h7) +
    (76581/38570) * (mul_nonneg h4 h8) +
    (9822/3857) * (mul_nonneg h4 lo) +
    (8857/7163) * (mul_nonneg h4 h10) +
    (4687/3857) * (mul_nonneg h4 h12) +
    (3940913/10226560) * (mul_nonneg h5 h7) +
    (15153/22040) * (mul_nonneg h5 h8) +
    (92/95) * (mul_nonneg h5 lo) +
    (6984/35815) * (mul_nonneg h5 h10) +
    (44/551) * (mul_nonneg h5 h11) +
    (8/5) * (mul_nonneg h5 h12) +
    (24394033/20453120) * (mul_nonneg h6 h7) +
    (27091/11020) * (mul_nonneg h6 h8) +
    (354/95) * (mul_nonneg h6 lo) +
    (10139/35815) * (mul_nonneg h6 h10) +
    (861/2755) * (mul_nonneg h6 h11) +
    (223153/215296) * (mul_nonneg h7 h8) +
    (225937/107648) * (mul_nonneg h7 lo) +
    (76385/349856) * (mul_nonneg h7 h10) +
    (26643/430592) * (mul_nonneg h7 h11) +
    (9361317/40906240) * (mul_nonneg h7 h12) +
    (235/232) * (mul_nonneg h8 lo) +
    (359/3016) * (mul_nonneg h8 h10) +
    (1623/11020) * (mul_nonneg h8 h12) +
    (3626/7163) * (mul_nonneg h10 h12) +
    (264/551) * (mul_nonneg h11 h12)

end MAAT.Cone
