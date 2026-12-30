import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Layers

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Cover.Lengths

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Fintype ι] [Fintype κ] {U V R : Set Site} {s θ Θ D γ γ' ε e c μ ν k ξ : ℝ}

theorem act_eq_comap (φ : K.Map ι κ) : (ball Θ ⊔ sub (φ.pair (scalarMap Θ)).range).comap .inl = ball Θ ⊔ φ.act (ball 0) := by
  have b v : sub.onMap (scalarMap Θ : K.Map ι ι) v ∈ ball Θ ↔ v ∈ ball 0 := by
    rw [← mem_preact, show (ball Θ : K.Mod ι) = (scalarMap Θ).act (ball 0) by simp, preact_act,
      show (scalarMap Θ : K.Map ι ι).ker = ⊥ by ext; simp [map_eq_zero_iff _ (scalarMap_bijective Θ).1]]; simp
  ext x; rw [Lin.Sub.mem_comap, ← act_sub, ← ball_prod]
  constructor
  · intro h
    obtain ⟨z, a, _, m, e⟩ := mem_sup.1 h
    obtain ⟨v, -, rfl⟩ := (mem_act _).1 m
    refine mem_sup.2 ⟨_, (mem_prod.1 a).1, _, (mem_act _).2 ⟨v, (b v).1 ?_, rfl⟩, funext fun i => by simpa using congrFun e (.inl i)⟩
    convert neg_mem (mem_prod.1 a).2; exact funext fun i => eq_neg_of_add_eq_zero_right (by simpa using congrFun e (.inr i))
  · intro h
    obtain ⟨z, a, _, m, rfl⟩ := mem_sup.1 h
    obtain ⟨v, i, rfl⟩ := (mem_act _).1 m
    exact mem_sup.2 ⟨Sum.elim z _, mem_prod.2 ⟨a, neg_mem ((b v).2 i)⟩, _, (mem_act _).2 ⟨v, by simp, rfl⟩, by ext (i | i) <;> simp⟩

theorem comap_inl_sup (C : K.Sub (κ ⊕ ι)) (B : K.Sub κ) : (ball Θ ⊔ sub (C ⊔ B.map .inl)).comap .inl = (ball Θ ⊔ sub C).comap .inl ⊔ sub B := by
  simpa [sup_comm, sup_left_comm, sup_assoc] using Cover.Rational.preact_sup_act (.ofMat .inl) (sub B) (ball Θ ⊔ sub C)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {E : Filling.Divisor n} {A Z : Y.Pt → K.Sub Unit} {Q Γ A' Z' : K.Sub Unit} {B : Y.Pt → K.Sub κ} {B' : K.Sub κ}
  {X : K.Sub (Fin (Y.dim E))} {X' : K.Mod (Fin (Y.dim E))} {S N : K.Mod κ}

variable (Y E) in
theorem on_jets : On Y.sites (Y.gauss.jets E) := Class.HasMap.image (Y.gauss.on_jet E E) (Class.top _)

theorem sees_sup (b : Reads Y B B') (i : N ≤ ball 0) (o : Lies Y.sitesᶜ N) : Sees Y Θ (fun y => ball Θ ⊔ N ⊔ sub (B y)) (ball Θ ⊔ N ⊔ sub B') := by
  obtain ⟨φ, -, oφ, -, -, -, rfl⟩ := exists_basis κ i.within (rk_le_card _) Y.countable o
  have r := Reads.const (Y := Y) (X := (φ.pair (scalarMap Θ)).range) (Class.HasMap.image (Class.HasMap.pair oφ (on_scalarMap ..)) (Class.top _))
  simpa only [preact_mat, comap_inl_sup, act_eq_comap] using ((r.sup (b.map .inl)).sees Θ).sees_preact (.ofMat .inl)

theorem len_le_window (b : Reads Y B B') (pθ : 0 < θ) (pD : 0 ≤ D) (iS : S ≤ ball 0) (iN : N ≤ ball 0) (oS : Lies Y.sitesᶜ S) (oN : Lies Y.sitesᶜ N) {M}
    (l : M ≤ S ⊡ lat (Y.gauss.jets E)) : len M ((ball (D + θ) ⊔ sub B').left _) ≤ len M ((ball (D + θ) ⊔ twist θ (S ⊔ N) ⊔ sub B').left _) +
      rk (Y.frame E) * ((Y.gauss.mean fun y => len S (ball D ⊔ sub (B y))) + θ * Y.gauss.mean fun y => gens N (ball D ⊔ sub (B y))) := by
  obtain ⟨f, -, of, -, -, -, e⟩ := exists_basis κ iS.within (rk_le_card _) Y.countable oS
  have v := Valued.const (e.trans_le iS) of
  have oJ := on_jets Y E
  have len_eq {I J} (h : Sees Y (D + θ) I (J : K.Mod κ)) (i : ∀ y, ball (D + θ) ≤ I y) : len (S ⊡ lat (Y.gauss.jets E)) (J.left _) = rk (Y.frame E) * Y.gauss.mean fun y => len S (I y) := by
    have w := within_left (product_le_ball iS (lat_le_ball (Y.gauss.jets E))) (h.len_eq (by positivity) E).1
    rw [← e, ← act_product (U := Y.sites) f _ _ (by sites)] at w ⊢
    rw [len_image _ _ _ w, preact_left, ball_product, twist_zero, ((h.sees_preact v).len_eq (by positivity) E).2]
    congr 2; funext y; rw [len_image _ _ _ (torsion (e.trans_le iS) (i y)), sup_eq_left.2 (act_le_iff.1 ((act_ball_le (e.trans_le iS) _).trans (i y)))]
  have a := len_le_add_lost l (left_mono (sup_le_sup_right (le_sup_left (a := ball (D + θ)) (b := twist θ (S ⊔ N))) (sub B')))
    (within_left (product_le_ball iS (lat_le_ball _)) le_sup_left)
  rw [len_eq (b.sees _) fun _ => le_sup_left, len_eq (sees_sup b ((twist_le _ pθ.le).trans (sup_le iS iN)) (by sites)) (by intro; order)] at a
  have b₁ : Bdd fun y => len S (ball (D + θ) ⊔ twist θ (S ⊔ N) ⊔ sub (B y)) := bdd_len (D + θ)
  have b₂ : Bdd fun y => len S (ball D ⊔ sub (B y)) := bdd_len D
  have m := Y.gauss.mean.mono (f := fun y => len S (ball (D + θ) ⊔ sub (B y))) (g := fun y => len S (ball (D + θ) ⊔ twist θ (S ⊔ N) ⊔ sub (B y)) +
    (len S (ball D ⊔ sub (B y)) + θ * gens N (ball D ⊔ sub (B y)))) (fun y => ?_) (bdd_len (D + θ))
  · rw [Weight.map_add, Weight.map_add, Weight.const_mul] at m
    have := rk_nonneg (Y.frame E); linear_combination a + rk (Y.frame E) * m
  have w {M : K.Mod κ} (i : M ≤ ball 0) : M ≲ ball D ⊔ sub (B y) := torsion i le_sup_left
  rw [sup_right_comm, show ball (D + θ) ⊔ sub (B y) = twist θ (ball D ⊔ sub (B y)) by simp [add_comm], ← Hom.map_sup]
  generalize ball D ⊔ sub (B y) = J at w
  have u : S ≲ twist θ J := (w iS).trans (within_twist ..)
  have z : S ≲ twist θ (J ⊔ S) := ⟨θ, (twist θ).mono le_sup_right⟩
  have t {M : K.Mod κ} {J} (h : M ≲ J) : twist θ (J ⊔ M) ≲ twist θ J := (twist_within ..).trans ((sup_within_iff.2 ⟨.rfl, h⟩).trans (within_twist ..))
  rw [len_eq_of_le_right S ((twist θ).mono (le_sup_left : J ≤ J ⊔ S)) u, len_eq_of_le_right S ((twist θ).mono (le_sup_left : J ⊔ S ≤ _ ⊔ N)) z, ← sup_assoc]
  have x := len_mono_left (inf_le_right (a := S)) _ (t (w iS))
  have y := layer_mono pθ.le (inf_le_right (a := S)) (t ((w iN).trans_le (le_sup_left (b := S))))
  rw [len_twist θ _ _ (sup_within_iff.2 ⟨.rfl, w iS⟩), sup_comm J S, len_sup] at x
  rw [layer, (sup_eq_left (a := twist θ (J ⊔ S))).2 ((twist θ).mono (inf_le_of_left_le le_sup_right))] at y
  grw [layer_le_gens pθ.le, gens_twist, sup_comm _ N, gens_sup, gens_anti N (le_sup_left : J ≤ J ⊔ S)] at y
  rw [sup_comm N] at y; rw [sup_comm S] at x; linarith

variable [Y.gauss.mean.IsMeanExchangeable A]

set_option maxHeartbeats 600000 in
theorem Balanced.window {m : ℕ} (h : Balanced Y.gauss.mean U Q A μ θ e) (a : Reads Y A A') (dY : Disjoint Y.sites U) (x : X ≤ Y.gauss.jets E) (oX : On Y.sites X)
    (l : X' ≤ lat X) (wX : lat X ≲ X') (oX' : Lies Y.sites X') (few : len ((lat X).right Unit) ((ball θ ⊔ sub A').left _) ≤ θ * μ * (1 + γ') * rk X) (g' : 0 < γ')
    (b : Reads Y B B') (z : Reads Y Z Z') (cV : V.Countable) (cR : R.Countable) (d : Disjoint U V) (dR : Disjoint R (U ∪ V)) (sR : Y.sites ⊆ R) (oZ : ∀ y, On V (Z y))
    (oB : ∀ y, On R (B y)) (oΓ : On (V ∪ U) Γ) (oS : Lies (Y.sites ∪ U)ᶜ S) (oN : Lies (R \ Y.sites ∪ U) N) (rZ : ∀ y, exc ⊤ (Z y) = ν)
    (box : ∀ᶠ y in Y.gauss.mean.ae, Γ ≤ A y ⊔ Z y) (pν : 0 < ν) (r : exc Q Γ ≤ (1 + γ ^ 2) * ν * rk Q) (g : 0 < γ) (g₁ : γ ≤ 1) (small : 2 * ν ≤ 1 ∧ k * ν ≤ 1)
    (ms : m * s = θ) (ps : 0 < s) (sθ : s ≤ γ * θ) (pD : 0 ≤ D) (e₁ : e * θ ≤ γ ^ 2 * s) (e₂ : e ≤ γ * ν) (iS : S ≤ ball 0) (iN : N ≤ ball 0) (wN : (lat Q).pow κ ≲ N)
    (rS : rk (span S) ≤ k * ν) (rB : (Y.gauss.mean fun y => max (exc ⊤ (B y) - 1) 0) ≤ γ)
    (ins : (Y.gauss.mean fun y => len S (ball D ⊔ sub (B y ⊔ (Z y).pow κ))) ≤ γ * s * ν) (pc : 0 ≤ c)
    (out : (Y.gauss.mean fun y => layer s N (ball D ⊔ sub (B y ⊔ (A y).pow κ))) ≤ s * (μ * ξ))
    (opt : ∀ M ≤ (lat Q).pow κ, layer s M N ≤ rk Q * (c / μ * (Y.gauss.mean fun y => layer s M (ball D ⊔ sub (B y ⊔ (A y).pow κ))) + γ * s * ν)) :
    μ * len (S ⊡ lat X) ((ball (D + θ) ⊔ sub (B' ⊔ Z'.pow κ)).left _) ≤
      ν * ((1 + γ) * len (twist s N ⊡ X') ((ball (D + θ) ⊔ twist θ (twist s N) ⊔ sub (B' ⊔ A'.pow κ)).left _) +
        μ * (k * len (lat X) X' + θ * rk (Y.frame E) * (γ' * k + ξ + γ * (4 * k + 9 * c + 6)))) := by
  obtain ⟨pμ, pθ, pQ, pe⟩ := h.pos
  have oA := h.on; have oQ := h.on_space; have oA' := a.on h.countable oA; have oB' := b.on cR oB; have oZ' := z.on cV oZ
  have oJ := on_jets Y E; have pE := rk_nonneg (Y.frame E); have iX := l.trans (lat_le_ball X)
  have le := sθ.trans (mul_le_of_le_one_left pθ.le g₁)
  obtain ⟨W, M, oW, rW, iM, near, inside⟩ := (h.mono ps le e₁).exists_layer (Θ := D + θ) (D := D) cV d oZ rZ box pν cR oΓ r g g₁ small.1 le_rfl dR iS (by sites) oB rB
    ⟨by linarith, by linarith⟩
  have lM := iM.trans (pow_mono (lat_mono inf_le_left))
  have far := opt M lM
  grw [inside, ins] at far
  have iQ : lat Q • S ≤ ball 0 := (smul_le_self (lat_le_ball _)).trans iS
  have co : layer θ (lat Q • S) (lat W • twist s N ⊔ (ball (D + θ) ⊔ sub (Γ.pow κ))) / rk Q ≤ γ * θ * ν * (4 * k + 9 * c + 2) := by
    have i : M ≤ ball 0 := by grw [iM, lat_le_ball, ball_pow]
    have w : lat Q • S ⊔ M ≲ lat W • N ⊔ (ball (D + θ) ⊔ sub (Γ.pow κ)) := torsion (sup_le iQ i) (le_sup_of_le_right le_sup_left)
    generalize ball (D + θ) ⊔ sub (Γ.pow κ) = J at w near
    have u := layer_triangle ps.le w
    have y : layer s M (lat W • N) = layer s M N := by
      have m : M ≤ (sub W).pow κ := iM.trans (pow_mono ((lat_mono inf_le_right).trans (lat_le_sub W)))
      rw [layer, layer, lat_smul, sup_comm, ← sup_inf_assoc_of_le _ ((twist_le _ ps.le).trans m), len_inf_of_le m, sup_comm]
    grw [layer_anti (sup_le_sup_left le_sup_right M), layer_anti (M := M) le_sup_left, y, far, near, rS] at u
    have v := layer_mul ps.le (le_sup_left.trans_within w) m
    have t := len_eq_of_le_right (lat Q • S) (show lat W • twist s N ⊔ J ⊔ twist θ (lat Q • S) ≤ lat W • N ⊔ J ⊔ twist θ (lat Q • S) by
      grw [smul_le_right (twist_le N ps.le)]) ⟨θ, le_sup_right⟩
    have q : len (lat Q • S ⊓ (lat W • N ⊔ J ⊔ twist θ (lat Q • S))) (lat W • twist s N ⊔ J ⊔ twist θ (lat Q • S)) ≤ s * (rk Q * (k * ν)) := by
      grw [len_le_mul_gens ps.le (by grw [inf_le_right, Hom.map_sup, Hom.map_sup, twist_le J ps.le, twist_le (twist θ _) ps.le, smul_twist]), gens_le_rk, inf_le_left, ← rS,
        span_smul, span_lat, rk_inf_pow (by sites), mul_comm (rk _)]
    have := (rk_nonneg _).trans rS
    rw [ms] at v; rw [← layer, ← layer] at t; rw [div_le_iff₀ pQ]; field_simp at u
    linear_combination t + v + q + (m : ℝ) * u + rk Q * (k * ν) * sθ + γ * ν * rk Q * (3 * k + 9 * c + 2) * ms
  replace out : (Y.gauss.mean fun y => gens (twist s N) (ball D ⊔ sub (B y ⊔ (Z y).pow κ ⊔ (A y).pow κ))) ≤ ν * (μ * ξ) := by
    have := bdd_layer ps.le (fun _ => N) fun y => ball D ⊔ sub (B y ⊔ (A y).pow κ)
    refine le_of_mul_le_mul_left ?_ ps
    grw [mul_left_comm, ← out, ← Weight.const_mul, ← Weight.const_mul]
    refine Y.gauss.mean.mono fun y => (gens_le_layer ps.le (torsion iN le_sup_left)).trans_eq ?_
    rw [layer, layer, ← rZ y, ← len_sup_pow (U := Vᶜ) N _ (Z y) (by sites) (w := ⟨s, le_sup_right⟩)]; congr 1; simp only [Hom.map_sup]; order
  replace iN := (twist_le N ps.le).trans iN
  replace oN : Lies (R \ Y.sites ∪ U) (twist s N) := by sites
  clear far opt inside near wN iM lM
  generalize twist s N = N at *
  obtain ⟨f, C, of, oC, rC, f₁, f₂⟩ := exists_basis Unit iS.within (by simpa using rS.trans small.2) (Y.countable.union h.countable) oS
  have im : f.act (lat (Q ⊓ C)) = lat Q • S := by rw [← f₁, ← act_times (U := U) f (lat C) (lat Q) (by sites), lat_smul_lat, pow_unit, inf_comm]
  unfold layer at co
  set H : K.Mod κ := lat W • N ⊔ (ball (D + θ) ⊔ sub (Γ.pow κ)) ⊔ twist θ (lat Q • S) with eH
  set J : K.Mod κ := ball (D + θ) ⊔ twist θ (S ⊔ N) ⊔ sub (B' ⊔ Z'.pow κ ⊔ A'.pow κ) with eJ
  have bJ : ball (D + θ) ≤ J := by order
  have oH : Lies Y.sitesᶜ H := by rw [eH]; sites
  have oF : Lies Y.sitesᶜ (f.submodulePreimage H) := lies_preact
  have iW : lat W • N ≤ ball 0 := (smul_le_self (lat_le_ball _)).trans iN
  have fill := h.fill a dY x oX l wX oX' few g' (S := lat (Q ⊓ C) ⊓ f.submodulePreimage H) oC (by sites)
    (le_inf (twist_le _ pθ.le) (act_le_iff.1 (by rw [act_twist, im]; exact le_sup_right))) inf_le_left (mul_pos g pν)
  have pl := len_nonneg (lat X) X'
  rw [len_self_inf, ← len_image f _ H (im ▸ ⟨θ, le_sup_right⟩), im] at fill
  grw [co, rC, rS, e₂] at fill
  have Γ' : Γ ≤ A' ⊔ Z' := (Reads.const (Y := Y) (X := Γ) (by sites)).le_of_tendsto (a.sup z) (tendsto_nhds_of_eventually_eq (box.mono fun _ => excess_eq_zero₂.2))
  have a₁ : len ((lat Q • S) ⊡ lat X) ((lat W • N) ⊡ X' ⊔ J.left _) ≤ len (lat (Q ⊓ C) ⊡ lat X) ((lat (Q ⊓ C) ⊓ f.submodulePreimage H) ⊡ X' ⊔ (ball θ ⊔ sub A').left _) := by
    have w := (within_left (product_le_ball iQ (lat_le_ball X)) bJ).trans_le (le_sup_right (a := (lat W • N) ⊡ X'))
    rw [← im, ← act_product (U := Y.sites) f _ _ (by sites)] at w ⊢
    rw [len_image _ _ _ w]
    refine len_mono_right _ (act_le_iff.1 ?_) ((within_left (product_le_ball (lat_le_ball _) (lat_le_ball X)) le_sup_left).trans_le le_sup_right)
    rw [act_sup, act_left, act_product f _ _ oX']
    refine sup_le ((product_mono_left (Y' := H) (act_le_iff.2 inf_le_right)).trans ?_) (le_sup_of_le_right (left_mono ?_))
    · rw [eH, sup_assoc, sup_product]; refine sup_le_sup_left ((product_mono_right iX).trans ?_) _
      rw [product_ball, twist_zero, eJ]; refine left_mono ?_; grw [Γ', pow_sup, smul_le_self (lat_le_ball Q)]; simp only [Hom.map_sup]; order
    · grw [act_sup, act_ball, f₂, show f.act (sub A') ≤ sub (A'.pow κ) by simpa using act_pow_le f A', eJ]; simp only [Hom.map_sup]; order
  have w : (lat Q • S) ⊡ lat X ⊔ (lat W • N) ⊡ X' ≲ J.left _ := within_left (sup_le (product_le_ball iQ (lat_le_ball X)) (product_le_ball iW iX)) bJ
  have a₂ := (len_mono_left le_sup_left _ w).trans_eq (len_sup_eq _ _ _ w)
  have a₃ := len_mono_right ((lat W • N) ⊡ X') (left_mono (show ball (D + θ) ⊔ twist θ N ⊔ sub (B' ⊔ A'.pow κ) ≤ J by rw [eJ]; gcongr <;> simp))
    (within_left (product_le_ball iW iX) (le_sup_of_le_left le_sup_left))
  conv_rhs at a₃ => rw [lat_smul_product W N X' oW, len_lat_smul W (N ⊡ X') _ oW (by sites) (by sites) (within_left (product_le_ball iN iX) (le_sup_of_le_left le_sup_left)), rW]
  obtain ⟨T, sT, cT, oT⟩ := Lies.exists_countable oS
  obtain ⟨δ, pδ, tiny⟩ := exists_pos_mul_lt (show 0 < θ * (γ * μ * ν) by positivity) (Fintype.card κ * (D + θ))
  obtain ⟨G, oG, sat, rG, cok⟩ := exists_section (w := Y.gauss.mean) (X := lat Q) (θ := D + θ) A h.countable ((cR.union cV).union cT) (by sites) oA (by sites) (lat_le_ball _)
    pμ.le (by simpa using h.le_rk) (by simp [h.excess_space₂]) (by positivity) pδ
  have a₄ := le_len_basis (U := (R ∪ V ∪ T)ᶜ) (W := span G) (θ := D + θ) a (b.sup z.pow) (by positivity) (lat_mono x) iS (by sites) (by sites) (by sites) (by simp [rG, h.exc_eq])
    (by sites) (by sites)
  have le : span G ≤ Q := by simpa using span.mono (sat.ge.trans inf_le_left)
  have eG : lat (span G) = G := by rwa [lat, inf_right_comm, ← Hom.map_inf, inf_eq_right.2 le] at sat
  have a₅ := (len_mono_left (product_mono_left (Z := lat X) (smul_le_left (Y := S) (lat_mono le))) _ (within_left (product_le_ball iQ (lat_le_ball X)) le_sup_left)).trans
    (len_le_window ((b.sup z.pow).sup a.pow) pθ pD iS iN (by sites) (by sites) (product_mono (smul_le_self (lat_le_ball Q)) (lat_mono x)))
  have c y : len (ball 0) (G ⊔ (ball (D + θ) ⊔ sub (A y))) = len (lat Q) (G ⊔ (ball (D + θ) ⊔ sub (A y))) := by
    rw [len_eq_of_le_left (lat_le_ball Q) _, len_of_le ((h.onto y).trans (by order)), zero_add]
  have e y : len S (ball D ⊔ sub (B y ⊔ (Z y).pow κ ⊔ (A y).pow κ)) = μ * len S (ball D ⊔ sub (B y ⊔ (Z y).pow κ)) := by
    rw [Hom.map_sup, ← sup_assoc, len_sup_pow (U := Uᶜ) S _ (A y) (by sites), h.exc_eq]
  simp only [eG, c, rG, e] at a₄ a₅
  have : Bdd fun y => len S (ball D ⊔ sub (B y ⊔ (Z y).pow κ)) := bdd_len D
  grw [Weight.const_mul, ins, out] at a₅
  linear_combination a₁ + a₂ + a₃ + a₄ + a₅ + fill + rk (Y.frame E) * ((Fintype.card κ : ℝ) * cok + tiny.le + μ * γ * ν * (sθ + θ * g₁))

end SteinbergForms.Canonical
