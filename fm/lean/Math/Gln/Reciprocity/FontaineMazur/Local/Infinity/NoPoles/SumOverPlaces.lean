import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.RandomMatrices

noncomputable section

open Real NumberField Filter MeasureTheory CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Boxes FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : Rep T B ι} {σ : InfinitePlace B.E} {bad : Finset ℕ}

open Scale Principle Set

section

variable {T : Sites K Λ} {A Z : Type} [Finite A] [Nonempty A] [Finite Z] [Nonempty Z] {𝒲 : Set T.Place}

variable (G T) in
abbrev onPlaces (u : ℝ) (𝒲 : Set T.Place) : G.points.Pairing := G.pairingAt (exp u • T.depth 𝒲)

theorem real_mul_pair (m : MeasurableSet 𝒲) (fin : volume 𝒲 ≠ ⊤) (u : ℝ) (t y : G.points.Point A) :
    volume.real 𝒲 * (onPlaces G T u 𝒲).pair t y = pairing (exp u • T.depth 𝒲) t.filt y.filt / exp u := by
  by_cases zero : volume 𝒲 = 0
  · have : T.depth 𝒲 = 0 := (T.chart.congr_ae (integrable_zero ..) (indicator_meas_zero zero).symm).symm.trans T.chart.map_zero
    simp [Measure.real, zero, this, pairing_zero_depth]
  have band : IsBand 𝒲 := ⟨m, ENNReal.toReal_pos zero fin⟩
  have := band.pos
  rw [Ground.pairingAt_pair (smul_depth_pos (exp_pos u) band.depth_pos), size_smul, band.size_depth]; field_simp

theorem isAdditive_pair (u : ℝ) (t y : G.points.Point A) : IsAdditive fun 𝒲 => volume.real 𝒲 * (onPlaces G T u 𝒲).pair t y := fun m fin mU => by
  obtain ⟨sum, apart⟩ := smul_depth_split m fin mU (exp_nonneg u)
  beta_reduce
  rw [real_mul_pair m fin, real_mul_pair (m.inter mU) (measure_ne_top_of_subset inter_subset_left fin),
    real_mul_pair (m.diff mU) (measure_ne_top_of_subset diff_subset fin), sum, pairing_add_depth apart, add_div]

variable (T) in
def lost (u : ℝ) (y : G.points.Point (A × Z)) (𝒲 : Set T.Place) : ℝ := volume.real 𝒲 * slack (onPlaces G T u 𝒲) y

theorem isAdditive_lost (u : ℝ) (y : G.points.Point (A × Z)) : IsAdditive (lost T u y) := fun m fin mU => by
  unfold lost slack
  linear_combination isAdditive_pair u (vertical A Z _) y m fin mU + log (Nat.card A) * isAdditive_volume m fin mU

theorem sum_fibres {F : Set T.Place → ℝ} (add : IsAdditive F) (band : IsBand 𝒲) {J : Type} [Fintype J] (part : SimpleFunc T.Place J) :
    ∑ j, F (𝒲 ∩ part ⁻¹' {j}) = F 𝒲 := by
  have zero : F ∅ = 0 := by simpa using add .empty (by simp) .empty
  rw [add.sum band (u := .univ) (B := fun j => 𝒲 ∩ part ⁻¹' {j}) ((pairwiseDisjoint_fiber part _).mono fun _ => inter_subset_right)
    fun j _ => ⟨band.measurable.inter (part.measurableSet_fiber j), inter_subset_left⟩, diff_eq_empty.2 fun v m => by simp [m], zero, add_zero]

end

section

variable {W Z : Type} [Fintype W] [Finite Z] [Nonempty Z] {n g u l e} {C : Probe T.toSites W}

theorem IsSpanningTraceSystem.slack_nonneg (h : IsSpanningTraceSystem V bad n g u l e C) (β) (a : Z → Matrix ι ι ℂ) : 0 ≤ slack β (graph V σ n C a) :=
  h.areForms.slack_nonneg _ (fun _ z => reading V σ _ _ (a z)) β

theorem IsSpanningTraceSystem.slack_le (h : IsSpanningTraceSystem V bad n g u l e C) (β) (a : Z → Matrix ι ι ℂ) :
    slack β (graph V σ n C a) ≤ (Fintype.card (ι × ι) + 2) * Fintype.card (ι × ι) * B.unit * n := by
  have norm : ‖graph V σ n C a‖ ^ 2 ≤ _ := norm_upper_sq_le ..
  have vert := norm_vertical_sq (Y := Matrix ι ι (Res B n)) (Z := Z) (P := G.points)
  rw [slack]
  rw [h.areForms.card] at vert ⊢
  rw [log_card_res] at norm vert ⊢
  have le := β.pair_le (vertical ..) (graph V σ n C a)
  generalize ‖graph V σ n C a‖ = p at norm le
  generalize ‖vertical (Matrix ι ι (Res B n)) Z G.points‖ = q at vert le
  linarith [sq_nonneg (p - q), sq_nonneg p, sq_nonneg q]

end

variable (V σ bad) in
def HasGraphs (𝒱 : Set T.Place) (c : ℕ) : Prop :=
  ∀ {I : Type} {S : Scale I} {n h : I → ℕ} {u l e : I → ℝ} {W U J : I → Type} [∀ i, Fintype (W i)] [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
    [∀ i, Fintype (J i)] [S.Moderate fun i => Res B (n i)] [S.Moderate U] {C : ∀ i, Probe T.toSites (W i)} {a : ℝ}
    (part : ∀ i, SimpleFunc T.Place (J i)) (b : ∀ i, J i → U i → Matrix ι ι ℂ), (∀ i, n i ≤ h i) → (∀ i, log (Nat.card (U i)) ≤ h i) →
    (∀ i, u i ≤ l i) → (S.Small fun i => log (h i + 2)) → S.Small e → (∀ i, IsSpanningTraceSystem V bad (n i) (fineGauge V c (h i)) (u i) (l i) (e i) (C i)) →
    (∀ i j u p q, ‖b i j u p q‖ ≤ a * 2 ^ h i) → (∀ i, ∀ v ∈ 𝒱, IsFixed V v a (b i (part i v))) →
    S.Small fun i => ∑ j, lost T.toSites (u i) (graph V σ (n i) (C i) (b i j)) (𝒱 ∩ part i ⁻¹' {j})

theorem log_card_marking {U : Type} [Finite U] [Nonempty U] {n h : ℕ} (le : n ≤ h) (hU : log (Nat.card U) ≤ h) :
    log (Nat.card (Matrix ι ι (Res B n) × Matrix ι ι (RealDigits (2 ^ h)) × U)) ≤ (Fintype.card ι ^ 2 * (B.unit + 2 * log 2) + 1) * h := by
  have mat (X : Type) : log (Nat.card (Matrix ι ι X)) = Fintype.card ι ^ 2 * log (Nat.card X) := by
    rw [show Nat.card (Matrix ι ι X) = Nat.card (ι → ι → X) from rfl, Nat.card_fun, Nat.card_fun]; simp; ring
  have := B.unit_pos
  grw [Nat.card_prod, log_natCast_mul_le, Nat.card_prod, log_natCast_mul_le, mat, mat, log_card_res, Nat.card_prod, log_natCast_mul_le, hU, le]
  simp; linarith

theorem IsWeightZero.eventually_hasGraphs (hV : IsWeightZero V σ bad) {𝒱 : Set T.Place} (band : IsBand 𝒱) {m : ℝ} (pos : 0 < m)
    (spread : ∀ v ∈ 𝒱, Principle.IsSpread (V.sub.comap T.gal) m v) : ∀ᶠ c in atTop, HasGraphs V σ bad 𝒱 c := by
  filter_upwards [hV.eventually_isTight, hV.eventually_hasProbes_of_isWeightZero, hV.eventually_hasOrbits band pos spread, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Fintype.card ι ^ 2 * (B.unit + 2 * log 2) + 1)] with c tight ⟨a₀, probes⟩ ⟨a₁, orbits⟩ c0 large
  intro I S n h u l e W U J _ _ _ _ mR mU C a part b le card ul sh se high size fixed
  classical
  have vol := band.pos
  have unit := B.unit_pos
  have times (a : ℝ) : S.Small fun i => a * log (h i + 2) := (sh.const_mul |a|).mono fun i =>
    mul_le_mul_of_nonneg_right (le_abs_self a) (log_nonneg (by norm_cast; omega))
  have se' := (se.max (times a₀)).max (times a₁)
  choose W₀ _ C₀ low using fun i => probes (n i) (h i) (u i) (u i) (le i) le_rfl
  choose X t 𝒲 apart each most using fun i => orbits (n i) (h i) (u i) (l i) (le i) (ul i) _
    ((log_card_marking (le i) (card i)).trans (by gcongr; simp)) (marking V σ (U i) (n i) (h i)) (part i)
  choose bands sub v mem const k hk descends using fun i (x : t i) => each i x x.2
  have split i {F} (add : IsAdditive F) : F 𝒱 = ∑ x : t i, F (𝒲 i x) + F (𝒱 \ ⋃ x ∈ t i, 𝒲 i x) := by
    rw [Finset.sum_coe_sort _ fun x => F (𝒲 i x)]; exact add.sum band (apart i) fun x m => ⟨(bands i ⟨x, m⟩).measurable, sub i ⟨x, m⟩⟩
  let S' := S.mean (fun i (x : t i) => volume.real (𝒲 i x) / volume.real 𝒱) (fun _ _ => by positivity) fun i => by
    rw [← Finset.sum_div, div_le_one vol, split i isAdditive_volume]; simp
  have whole := (tight le sh (times a₀) low low).2 (fun i => exp (u i) • T.depth 𝒱) <| (S.small_const (-log (volume.real 𝒱))).mono fun i => by
    rw [size_smul, band.size_depth, log_mul (exp_ne_zero _) vol.ne', log_exp]; simp
  have good : S'.Small fun j => slack (onPlaces G T.toSites (u j.1) (𝒲 j.1 j.2)) (graph V σ (n j.1) (C₀ j.1) (cube ι (h j.1))) :=
    Small.mean_of_sum (whole.mono fun i => by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, div_le_iff₀' vol]
      exact (le_add_of_nonneg_right (mul_nonneg measureReal_nonneg ((low i).slack_nonneg ..))).trans (split i (isAdditive_lost (u i) (graph V σ (n i) (C₀ i) (cube ι (h i))))).ge)
      (small_of_nonpos fun j => neg_nonpos.2 ((low j.1).slack_nonneg ..))
  have : S'.Moderate fun j => Res B (n j.1) := mR.mean
  have : S'.Moderate fun j => U j.1 := mU.mean
  have key := IsTight.small_slack (S := S') tight c0 (fun j => le j.1) sh.mean se'.mean (fun _ => le_max_right ..)
    (fun j => (high j.1).mono (by simp)) (fun j => (low j.1).mono (by simp)) good (fun j => size j.1 _)
    (fun j => fixed j.1 _ (sub _ _ (mem j.1 j.2))) (fun j => hk j.1 j.2) fun j => descends j.1 j.2
  refine ((key.sum_mul.const_mul (volume.real 𝒱)).add (S.small_const ((Fintype.card (ι × ι) + 2) * Fintype.card (ι × ι) * B.unit))).mono fun i => ?_
  rw [split i (F := fun 𝒲 => ∑ j, lost T.toSites (u i) (graph V σ (n i) (C i) (b i j)) (𝒲 ∩ part i ⁻¹' {j})) fun m fin mU => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inter_right_comm, ← diff_inter_right_comm]
    exact isAdditive_lost _ _ (m.inter ((part i).measurableSet_fiber j)) (measure_ne_top_of_subset inter_subset_left fin) mU, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun x _ => ?_) ?_
  · rw [Fintype.sum_eq_single (part i (v i x)) fun j ne => by
      rw [eq_empty_of_forall_notMem (s := 𝒲 i x ∩ _) fun y m => ne (m.2.symm.trans (const i x y m.1))]; simp [lost],
      inter_eq_left.2 (show 𝒲 i x ⊆ part i ⁻¹' {part i (v i x)} from const i x), ← mul_assoc, mul_div_cancel₀ _ vol.ne']; rfl
  have rest : volume.real (𝒱 \ ⋃ x ∈ t i, 𝒲 i x) ≤ (h i + 1 : ℝ)⁻¹ := by
    linarith [split i isAdditive_volume, most i, Finset.sum_coe_sort (t i) fun x => volume.real (𝒲 i x)]
  have : IsFiniteMeasure (volume.restrict (𝒱 \ ⋃ x ∈ t i, 𝒲 i x)) := isFiniteMeasure_restrict.2 (measure_ne_top_of_subset diff_subset band.ne_top)
  generalize 𝒱 \ ⋃ x ∈ t i, 𝒲 i x = R at rest this ⊢
  have total : ∑ j, volume.real (R ∩ part i ⁻¹' {j}) = volume.real R := by
    simpa [measureReal_restrict_apply ((part i).measurableSet_fiber _), inter_comm] using
      sum_measureReal_preimage_singleton (μ := volume.restrict R) .univ fun j _ => (part i).measurableSet_fiber j
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((high i).slack_le ..) measureReal_nonneg).trans ?_
  grw [← Finset.sum_mul, total, rest, inv_mul_le_iff₀' (by positivity), le i]
  gcongr; simp

end FontaineMazurTheory.Local.Infinity.NoPoles
