import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Statement

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Middle
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Set
open scoped ENNReal NNReal Grand.Volume
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Blur.ModuleRanks.Setup Ω n) {P : Type} [Divisors P] {d : ℕ} (X : Summit.Model P d)
  [Variety.Consts (Legs c) X.self.Fn]

def Joins : Prop := ∃ (A : ℕ) (C : ℝ), ∀ ⦃N : ℕ⦄ ⦃τ u : ℚ⦄ ⦃ε : ℝ⦄ ⦃cell : Set c.𝔾⦄ (K : ℝ), 0 < N → N < τ → 0 < u → 0 < ε → cell ∈ 𝓝 1 →
  ∃ w > 0, ∀ᶠ v in 𝓝[>] (0 : ℚ), ∀ δ₁ > (0 : ℝ), ∃ δ > 0, ∃ count, ∃ 𝓣 : Finset ℚ, ↑𝓣 ⊆ Ioc 0 τ ∧ ∀ a ∈ Icc 0 v, ∀ m, ∀ T ∈ Icc 0 (w / 2), ∀ w₂ > 0, ∀ τ₂, ∀ δ₂ > 0, ∃ K₂, ∃ η > 0, ∀ 𝓐,
  ∃ F : Set (Ratio c), F.Finite ∧ F.ncard ≤ count ∧ (∀ p ∈ F, p.src ∈ 𝓣 ∧ p.tgt ∈ 𝓣 ∧ p.e ∈ Ioo 0 w₂ ∧ 1 - w₂ ≤ ‖p.den‖ ∧ p.IsShared) ∧ ∃ r > (0 : ℝ), ∃ ν > 0,
  ∀ {far} (E : Scene c X N far) (D : Input E T m), (∀ j, D.IsInner j K w τ (A * v) a) → ∃ (S : D.Sheet) (B : Bool → Formal c.R S.k), letI mod := S.reading.mod E.terms
    S.IsBuilt ∧ S.IsSound ∧ (∀ j, (B j).Fits (sections _) u ∧ (∀ x ∈ (B j).gen, x.src = none) ∧ Ranks.IsFit E.T.𝒰 N (mod (B j)) ∧
      ∀ (σ : Bool → _) (s : Bool → ℝ), (∀ i, Ranks.IsRank E.T.𝒰 N (σ i)) → s true + s false ≤ ε →
      (∀ g ∈ cell, ∀ M, S.Alike M ν j g a w₂ τ₂ δ₂ K₂ η 𝓐 → ∀ e ∈ Icc 0 u, ∀ i, letI M' : Formal _ S.k := ⟨e - a, M.gen, M.rel⟩
        |ν * σ i (Subs.sp (S.reading.top M') (S.reading.bot M')) - s i| ≤ ε) → ∀ i, σ i (mod (B j)) ≤ r * (s i + C * ε)) ∧
    (D.IsLinked a F 𝓣 δ → ∀ σ, Ranks.IsRank E.T.𝒰 N σ → |σ (mod (B true)) - σ (mod (B false))| ≤ r * δ₁)

theorem norm_shared {R : Type} [Blur.Sections R] (g : Laurent.Sym) (s : R) : ‖shared (g • s)‖ = ‖s‖ := by simp only [shared, Variety.norm_hom]; exact rank_smul ..

variable {c} in
set_option maxHeartbeats 1000000 in
theorem joins (h : DoubleSmoothing c) : Joins c X := by
  classical
  obtain ⟨A, C, h⟩ := h
  refine ⟨A, 1 + 3 * C, fun N τ u ε cell K pN high pu pε near => ?_⟩
  obtain ⟨w, pw, h⟩ := h (𝓓 := (Finset.Icc 1 N).image (↑)) (τ := τ) (ε := 3 * ε / N) K ((Finset.nonempty_Icc.2 pN).image _)
    (Finset.forall_mem_image.2 fun t m => (Finset.mem_Icc.1 m).imp Nat.cast_pos.2 fun l => (Nat.cast_le.2 l).trans_lt high) pu (div_pos (mul_pos three_pos pε) (Nat.cast_pos.2 pN)) near
  refine ⟨w, pw, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul (A : ℚ)).tendsto 0).eventually_le_const ((mul_zero _).trans_lt (half_pos pw)))]
    with v h (pv : 0 < v) (narrow : A * v ≤ w / 2)
  intro δ₁ pδ₁
  obtain ⟨F, sub, fin, ends, δ, pδ, scale, ps, r, pr, h⟩ := h _ (div_pos pδ₁ (Nat.cast_pos.2 pN))
  obtain ⟨𝓣, pos, mem⟩ : ∃ 𝓣 : Finset ℚ, ↑𝓣 ⊆ Ioc 0 τ ∧ ∀ p ∈ F, p.src ∈ 𝓣 ∧ p.tgt ∈ 𝓣 := by
    obtain ⟨𝓣, e⟩ := ((fin.image Letter.src).union (fin.image Letter.tgt)).exists_finset_coe
    exact ⟨𝓣, e ▸ (union_subset (r := Ioc 0 (τ - v)) (forall_mem_image.2 fun p m => (ends p m).1) (forall_mem_image.2 fun p m => (ends p m).2)).trans (Ioc_subset_Ioc_right (sub_le_self _ pv.le)),
      fun p m => ⟨e.ge (.inl ⟨p, m, rfl⟩), e.ge (.inr ⟨p, m, rfl⟩)⟩⟩
  refine ⟨δ / 2, half_pos pδ, F.ncard, 𝓣, pos, fun a ma m T pT w₂ pw₂ τ₂ δ₂ pδ₂ => ?_⟩
  obtain ⟨x, px, x₁, x₂, x₃⟩ := ((eventually_le_nhds (half_pos pw)).and ((eventually_le_nhds pw₂).and (𝓣.eventually_all.2 fun t m => eventually_le_nhds (pos m).1))).exists_gt
  obtain ⟨y, py, y₁, y₂, y₃, y₄⟩ : ∃ y > (0 : ℝ), y ≤ δ / 8 ∧ y ≤ δ₂ / 4 ∧ y ≤ 1 / 8 ∧ y ≤ w / 16 :=
    Filter.Eventually.exists_gt (by clear h; refine .and ?_ (.and ?_ (.and ?_ ?_)) <;> exact eventually_le_nhds (by positivity))
  obtain ⟨z, z₁, z₂, z₃⟩ : ∃ z, T ≤ z ∧ τ + a ≤ z ∧ τ₂ + a ≤ z := ⟨T ⊔ ((τ + a) ⊔ (τ₂ + a)), le_sup_left, le_sup_of_le_right le_sup_left, le_sup_of_le_right le_sup_right⟩
  have top : τ ≤ z := (le_add_of_nonneg_right ma.1).trans z₂
  let p : Range c := ⟨m, N, 𝓣, {a, A * v + a}, T, x, z, y, F⟩
  have inside : ↑p.𝓓 ⊆ Icc x z := fun t m => ⟨x₃ t m, (pos m).2.trans top⟩
  have pA : 0 ≤ A * v := mul_nonneg A.cast_nonneg pv.le
  have pB : ∀ b ∈ p.𝓑, 0 ≤ b := (Finset.forall_mem_insert ..).2 ⟨ma.1, fun _ m => (add_nonneg pA ma.1).trans (Finset.mem_singleton.1 m).ge⟩
  have first : a ∈ p.𝓑 := Finset.mem_insert_self ..
  obtain ⟨K₂, η₀, pη₀, plans⟩ := exists_plan p ⟨pT.1, z₁⟩ inside pB px py sub fin mem one_pos
  refine ⟨K₂, η₀, pη₀, fun 𝓐 => ?_⟩
  obtain ⟨_, _, _, s, ν, pν, -, plans⟩ := plans 𝓐
  obtain ⟨η, pη, h⟩ := h a ma (ν * (p.M * (c.Y.G (c.Y.Γ p.w) ⊥).toNNReal)) s.K
  obtain ⟨Y⟩ := plans η pη
  obtain ⟨μ, -, j, i, ⟨charts, has, letters⟩, -, copies, link⟩ := exists_scale ps pν (Y.charts.and ((Y.slow.eventually z).and
    (fin.eventually_all.2 fun p m => scaledLengthModels_ring (X := c.M.X) (Graded.eventually_mem (sub m)))))
  obtain ⟨χ, ⟨deg, big⟩, works⟩ := charts j copies
  have serves : Y.Serves μ χ := ⟨has, copies, ⟨py.le, pB⟩, works⟩
  obtain ⟨ζ⟩ := χ.nonempty_shared (X := Y.toScheme) fin (big · · |>.2)
  refine ⟨ζ.ratio (Y := Y) '' F, fin.image _, ncard_image_le fin, forall_mem_image.2 fun p m => ⟨(mem p m).1, (mem p m).2, ⟨deg.1, deg.2.trans_le x₂⟩,
    ((sub_le_sub_left (Rat.cast_le.2 x₂) _).trans (big p m).1).trans (norm_shared ..).ge, _, Blur.Image.copy_mem _ (χ.mem p).1, _, Blur.Image.copy_mem _ (χ.mem p).2, rfl, rfl⟩,
    _, div_pos pr (Nat.cast_pos.2 pν), ν, pν,
    fun {_} E D inner => ?_⟩
  change Input E p.T p.m at D
  obtain ⟨B⟩ : Nonempty (D.Built Y.slow s) := inferInstance
  have slow := serves.isSlow (w := w) D le_rfl pT.1 ((add_le_add pT.2 x₁).trans (add_halves w).le)
  replace inner (j) := serves.isInner D le_rfl (inner j) pA first (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ((add_le_add x₁ narrow).trans (add_halves w).le) z₂
    ⟨show 8 * y ≤ _ by linarith only [y₃], show 16 * y ≤ _ by linarith only [y₄]⟩
  replace h := h (times E.T.G ν) ((Input.Built.total D Y.slow).present s) fun j => ⟨slow j, inner j⟩
  obtain ⟨Q, blur, linked⟩ := h
  refine ⟨B.sheet, Q, ⟨B⟩, B.isSound, fun j => ⟨(blur j).1, (blur j).2.1, ?_, ?_⟩, fun given => ?_⟩
  · exact ((B.hasFormalLengths_presentation j).subquotient_fit_lift B.sheet.reading (blur j).1).isFit
  · exact rank_le (Y := Y) B pν pN pr.le pu.le (mem_of_mem_nhds near) pT.1 ma.1 first x₂ z₃ py.le (show 3 * y < _ by linarith only [y₂, pδ₂]) (blur j).2.2
  have links := serves.mixes (z := ζ) D le_rfl (δ := δ - 4 * y) (given.mono (by linarith only [y₁])) (by linarith only [y₁, pδ]) link inside first
    (fun t m => (add_le_add (pos m).2 le_rfl).trans z₂) fun p m => ⟨letters p m, mem p m⟩
  rw [show δ - 4 * y + 4 * p.δ = δ from sub_add_cancel ..] at links
  exact rank_near (Y := Y) B pν pN (linked links)

end FormsAsCovers.Summit.Robustness.Middle
