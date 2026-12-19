import MAATSO10.ErasedAxis
/-! Exact positive combinations for the two spectral ranges.
R is the square of the maximum simple overlap. -/
noncomputable section
namespace MAAT.Cone
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

theorem erased_low (n a b c d e f g h i j R W : ℝ)
    (ht : a+b+c+d+e+f+g+h+i+j = 4*n)
    (u : a ≤ n) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (de : e ≤ d)
    (ef : f ≤ e) (fg : g ≤ f) (gh : h ≤ g) (hi : i ≤ h) (ij : j ≤ i) (lo : 0 ≤ j)
    (s : a+b+c ≤ 2*n+R) (v : a+b+c+d+e ≤ 3*n+R)
    (low : 0*n ≤ R) (high : R ≤ 0.29*n)
    (cap : W ≤ 6*a*(n-a)+(n-a)^2)
    (tail6 : 2*W ≤ 6*(g*(n-g)+h*(n-h)+i*(n-i)+j*(n-j)))
    (dim9 : 2*W ≤ (4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))+(4*n+6*a-8*j)*j)
    (sharp : 4*W ≤ 3*(4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))) :
    1.81*n^2 ≤ 2*(4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))-W := by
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
  have h13 := sub_nonneg.mpr low
  have h14 := sub_nonneg.mpr high
  have hn : n = (a+b+c+d+e+f+g+h+i+j)/4 := by linarith only [ht]
  rw [hn] at h10 h11 h12 h13 h14 cap tail6 dim9 sharp ⊢
  linear_combination
    (831251298077/141347259066175) * (sq_nonneg ((a+b+c+d+e+f+g+h+i+j)/4)) +
    (4650161817325/5653890362647) * (mul_nonneg h0 h1) +
    (728966672300/16961671087941) * (mul_nonneg h0 h2) +
    (3310976777925/5653890362647) * (mul_nonneg h0 h3) +
    (628172042400/5653890362647) * (mul_nonneg h0 h4) +
    (90748247500/5653890362647) * (mul_nonneg h0 h5) +
    (174730692825/5653890362647) * (mul_nonneg h0 h6) +
    (946540943625/5653890362647) * (mul_nonneg h0 h7) +
    (1718351194425/5653890362647) * (mul_nonneg h0 h8) +
    (4688313612375/5653890362647) * (mul_nonneg h0 h10) +
    (234808312078500/163962820516763) * (mul_nonneg h0 h13) +
    (140305854176400/163962820516763) * (mul_nonneg h0 h14) +
    (12292564686250/16961671087941) * (mul_nonneg h1 h2) +
    (9243246044850/5653890362647) * (mul_nonneg h1 h3) +
    (2887385282250/5653890362647) * (mul_nonneg h1 h4) +
    (822286400900/5653890362647) * (mul_nonneg h1 h5) +
    (553369210050/5653890362647) * (mul_nonneg h1 h7) +
    (1106738420100/5653890362647) * (mul_nonneg h1 h8) +
    (7149144305750/5653890362647) * (mul_nonneg h1 h10) +
    (6752974401000/5653890362647) * (mul_nonneg h1 h11) +
    (235563511200/5653890362647) * (mul_nonneg h1 h14) +
    (22690194211525/11307780725294) * (mul_nonneg h2 h3) +
    (5437816343475/5653890362647) * (mul_nonneg h2 h4) +
    (1786798811400/5653890362647) * (mul_nonneg h2 h5) +
    (276684605025/5653890362647) * (mul_nonneg h2 h7) +
    (553369210050/5653890362647) * (mul_nonneg h2 h8) +
    (59621718179125/33923342175882) * (mul_nonneg h2 h11) +
    (8359759183325/11307780725294) * (mul_nonneg h2 h12) +
    (574818779125300/491888461550289) * (mul_nonneg h2 h13) +
    (952461096078350/491888461550289) * (mul_nonneg h2 h14) +
    (2751311221900/5653890362647) * (mul_nonneg h3 h5) +
    (17510545081500/5653890362647) * (mul_nonneg h3 h11) +
    (8771885570400/5653890362647) * (mul_nonneg h3 h14) +
    (8066076707180/5653890362647) * (mul_nonneg h4 h5) +
    (3262689806085/5653890362647) * (mul_nonneg h4 h6) +
    (1898441932365/5653890362647) * (mul_nonneg h4 h7) +
    (534194058645/5653890362647) * (mul_nonneg h4 h8) +
    (7988247404700/5653890362647) * (mul_nonneg h4 h11) +
    (8252780782795/5653890362647) * (mul_nonneg h4 h12) +
    (68032532387145/163962820516763) * (mul_nonneg h4 h13) +
    (315687471887000/163962820516763) * (mul_nonneg h4 h14) +
    (1344545772825/5653890362647) * (mul_nonneg h5 h6) +
    (1256637265850/5653890362647) * (mul_nonneg h5 h7) +
    (810615188925/5653890362647) * (mul_nonneg h5 h8) +
    (12634025890000/5653890362647) * (mul_nonneg h5 h12) +
    (6473063740000/5653890362647) * (mul_nonneg h5 h14) +
    (6216139080000/5653890362647) * (mul_nonneg h6 h7) +
    (11716051020100/5653890362647) * (mul_nonneg h6 h8) +
    (15656722921125/5653890362647) * (mul_nonneg h6 lo) +
    (4620721612500/5653890362647) * (mul_nonneg h6 h12) +
    (6574252649950/5653890362647) * (mul_nonneg h7 h8) +
    (10394618333750/5653890362647) * (mul_nonneg h7 lo) +
    (2166838447650/5653890362647) * (mul_nonneg h7 h12) +
    (119587776808150/163962820516763) * (mul_nonneg h7 h13) +
    (93092140615000/163962820516763) * (mul_nonneg h7 h14) +
    (3341945896625/5653890362647) * (mul_nonneg h8 lo) +
    (71068852750/5653890362647) * (mul_nonneg h8 h12) +
    (264601617082750/163962820516763) * (mul_nonneg h8 h13) +
    (221995638225000/163962820516763) * (mul_nonneg h8 h14) +
    (148143526500/194961736643) * (mul_nonneg h11 h12) +
    (3793378554600/5653890362647) * (mul_nonneg h12 h14) +
    (533140786359600/163962820516763) * (mul_nonneg h13 h14) +
    (518560058656500/163962820516763) * (mul_nonneg h14 h14) +
    (1144914262880/5653890362647) * cap +
    (564607571375/11307780725294) * tail6 +
    (553369210050/5653890362647) * dim9 +
    (709407527073/5653890362647) * sharp

theorem erased_mid (n a b c d e f g h i j R W : ℝ)
    (ht : a+b+c+d+e+f+g+h+i+j = 4*n)
    (u : a ≤ n) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (de : e ≤ d)
    (ef : f ≤ e) (fg : g ≤ f) (gh : h ≤ g) (hi : i ≤ h) (ij : j ≤ i) (lo : 0 ≤ j)
    (s : a+b+c ≤ 2*n+R) (v : a+b+c+d+e ≤ 3*n+R)
    (low : 0.29*n ≤ R) (high : R ≤ 0.36*n)
    (cap : W ≤ 6*a*(n-a)+(n-a)^2)
    (tail6 : 2*W ≤ 6*(g*(n-g)+h*(n-h)+i*(n-i)+j*(n-j)))
    (dim9 : 2*W ≤ (4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))+(4*n+6*a-8*j)*j)
    (sharp : 4*W ≤ 3*(4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2)))
    (defect : W ≤ 7*(2*(4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))-W-8*R*(n-R))) :
    1.81*n^2 ≤ 2*(4*n^2-(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2+j^2))-W := by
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
  have h13 := sub_nonneg.mpr low
  have h14 := sub_nonneg.mpr high
  have hn : n = (a+b+c+d+e+f+g+h+i+j)/4 := by linarith only [ht]
  rw [hn] at h10 h11 h12 h13 h14 cap tail6 dim9 sharp defect ⊢
  linear_combination
    (34944013443223/137301053981782900) * (sq_nonneg ((a+b+c+d+e+f+g+h+i+j)/4)) +
    (683573787146775/1373010539817829) * (mul_nonneg h0 h1) +
    (35719366942700/1373010539817829) * (mul_nonneg h0 h2) +
    (486713586354975/1373010539817829) * (mul_nonneg h0 h3) +
    (92341290232800/1373010539817829) * (mul_nonneg h0 h4) +
    (13339992382500/1373010539817829) * (mul_nonneg h0 h5) +
    (25685411845275/1373010539817829) * (mul_nonneg h0 h6) +
    (139141518712875/1373010539817829) * (mul_nonneg h0 h7) +
    (14858683857675/80765325871637) * (mul_nonneg h0 h8) +
    (689182101019125/1373010539817829) * (mul_nonneg h0 h10) +
    (5756567421510500/1373010539817829) * (mul_nonneg h0 h13) +
    (4930974553648500/1373010539817829) * (mul_nonneg h0 h14) +
    (31701877348750/72263712621991) * (mul_nonneg h1 h2) +
    (1358757168592950/1373010539817829) * (mul_nonneg h1 h3) +
    (424445636490750/1373010539817829) * (mul_nonneg h1 h4) +
    (120876100932300/1373010539817829) * (mul_nonneg h1 h5) +
    (81345273877350/1373010539817829) * (mul_nonneg h1 h7) +
    (162690547754700/1373010539817829) * (mul_nonneg h1 h8) +
    (1050924212945250/1373010539817829) * (mul_nonneg h1 h10) +
    (992687236947000/1373010539817829) * (mul_nonneg h1 h11) +
    (658498498777000/1373010539817829) * (mul_nonneg h1 h13) +
    (175550449952325/144527425243982) * (mul_nonneg h2 h3) +
    (799359002490825/1373010539817829) * (mul_nonneg h2 h4) +
    (262659425275800/1373010539817829) * (mul_nonneg h2 h5) +
    (40672636938675/1373010539817829) * (mul_nonneg h2 h7) +
    (81345273877350/1373010539817829) * (mul_nonneg h2 h8) +
    (2921464190777125/2746021079635658) * (mul_nonneg h2 h11) +
    (111716781813525/249638279966878) * (mul_nonneg h2 h12) +
    (4425335662100150/1373010539817829) * (mul_nonneg h2 h13) +
    (4023731453877100/1373010539817829) * (mul_nonneg h2 h14) +
    (404442749619300/1373010539817829) * (mul_nonneg h3 h5) +
    (2574050126980500/1373010539817829) * (mul_nonneg h3 h11) +
    (1185713275955460/1373010539817829) * (mul_nonneg h4 h5) +
    (479615401494495/1373010539817829) * (mul_nonneg h4 h6) +
    (1492358096565/7342302351967) * (mul_nonneg h4 h7) +
    (78526526620815/1373010539817829) * (mul_nonneg h4 h8) +
    (1174272368490900/1373010539817829) * (mul_nonneg h4 h11) +
    (63850461845835/72263712621991) * (mul_nonneg h4 h12) +
    (1712573686943280/1373010539817829) * (mul_nonneg h4 h13) +
    (1428683180130045/1373010539817829) * (mul_nonneg h4 h14) +
    (197648228605275/1373010539817829) * (mul_nonneg h5 h6) +
    (184725678079950/1373010539817829) * (mul_nonneg h5 h7) +
    (119160432771975/1373010539817829) * (mul_nonneg h5 h8) +
    (1857201805830000/1373010539817829) * (mul_nonneg h5 h12) +
    (279855514470000/1373010539817829) * (mul_nonneg h5 h13) +
    (53751320280000/80765325871637) * (mul_nonneg h6 h7) +
    (1722259499954700/1373010539817829) * (mul_nonneg h6 h8) +
    (209230751764125/124819139983439) * (mul_nonneg h6 lo) +
    (679246077037500/1373010539817829) * (mul_nonneg h6 h12) +
    (923546913187500/1373010539817829) * (mul_nonneg h6 h13) +
    (966415139542650/1373010539817829) * (mul_nonneg h7 h8) +
    (1528008895061250/1373010539817829) * (mul_nonneg h7 lo) +
    (318525251804550/1373010539817829) * (mul_nonneg h7 h12) +
    (24895776498600/10480996487159) * (mul_nonneg h7 h13) +
    (2511343312971150/1373010539817829) * (mul_nonneg h7 h14) +
    (491266046803875/1373010539817829) * (mul_nonneg h8 lo) +
    (614536550250/80765325871637) * (mul_nonneg h8 h12) +
    (6080451167458500/1373010539817829) * (mul_nonneg h8 h13) +
    (5556633958737750/1373010539817829) * (mul_nonneg h8 h14) +
    (21777098395500/47345191028201) * (mul_nonneg h11 h12) +
    (96785490998000/1373010539817829) * (mul_nonneg h11 h13) +
    (5469847088918800/1373010539817829) * (mul_nonneg h13 h14) +
    (168302396643360/1373010539817829) * cap +
    (82997312992125/2746021079635658) * tail6 +
    (5839317419275/94690382056402) * defect +
    (81345273877350/1373010539817829) * dim9 +
    (70414865447936/1373010539817829) * sharp

end MAAT.Cone
