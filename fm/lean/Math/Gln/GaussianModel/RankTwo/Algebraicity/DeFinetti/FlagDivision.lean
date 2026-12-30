import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.Points
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.DivisionByFlag

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.DeFinettiTheory Maass Equiv GaussianFoundations.Flag Real Finset

variable {P : Shape} {K L : Lin} [Tensor K] [Tensor L] {q : ℝ} {R : Set Site} {s : RankOneConstantFlag L}

abbrev ground (j : SitedFieldEmbedding K L) : Chart j (.id L) := ⟨L, .id L, .id L, fun _ => rfl, Filter.hyperfilter ℕ, (MatrixExtension.scalar _).comp (udiag _ L), fun _ => rfl⟩

theorem has_ground {j : SitedFieldEmbedding K L} (h : ∃ y, img j.toEmb y = s) (t) : (ground j).has (s t) := let ⟨y, e⟩ := h; e ▸ (ground j).has_const (y t)

variable [Complete K] [Complete L] [IsRich K] [IsRich L]

theorem exists_quotients_over (j : SitedFieldEmbedding K L) {Θ : L.Sub (Unit ⊕ Unit)} (pk : IsPacking Θ)
    (r : R.Countable) (d : Disjoint R (P.sites {0})) (pos : Pos s) (os : ∀ t, On R (s t)) {z : Option ℕ → RankOneConstantFlag L}
    (oz : ∀ o t, On (R ∪ P.sites (.Iio (o.getD 0))) (z o t)) (lo : ∀ o, (2 * P.lo o) • s ≤ z o) (hi : ∀ o, 0 ≤ P.hi o ∧ z o ≤ P.hi o • s)
    (rel : ∀ {o o' c}, P.Rel o o' c → z o ≤ c • z o') (sh : IsShadow (On (P.sites {0})ᶜ ·) (z (some 1)).meanOn s) (q1 : 1 < q) (q2 : q ≤ 2)
    (ks : ∃ y, img j.toEmb y = s) (kz : ∃ y, img j.toEmb y = z (some 1)) (off : On Rᶜ Θ) (old : ∀ t, On (P.sites {0})ᶜ (turn Θ (z (some 1) t))) :
    ∃ (E : (Model P L → ℝ) →ₗ[ℝ] ℝ) (B : Option ℕ → ℝ), (∀ f, (∀ M, Over j Θ M → f M = 0) → E f = 0) ∧ Monotone E ∧ E 1 ∈ Set.Icc s.mean (q * s.mean) ∧
      (∀ o, E (fun M => (M.y o).mean) = (z o).mean) ∧ (∀ o, E (fun M => entropy (M.y o)) = entropy (z o) + B o) ∧
      (∀ o o' (g : Perm Site), (∀ s ∈ R, g s = s) → cross (z o) (img (perm g) (z o')) - B o ≤ E fun M => cross (M.y o) (img (perm g) (M.y o'))) ∧
      (∀ o (C : RankOneConstantFlag L), (∀ t, On Rᶜ (C t)) → pair (z o) C ≤ E fun M => pair (M.y o) (img M.i.toEmb C)) ∧
      ∀ o o', (z o).mean = (z o').mean → (∀ t, (z o).meanOn (s t) ≤ (z o').meanOn (s t)) → B o ≤ B o' := by
  obtain ⟨ι, _, Q, c, h, sum⟩ := pos.exists_layers q1
  choose c0 bot top using h
  have q0 := one_pos.trans q1
  choose p part using fun i => exists_piece j (.refl L) r (Q i) (bot i ▸ os _) (top i ▸ os _)
  have rχ i X : (Q i).size * rk ((p i).χ X) = rk (X ⊓ (Q i).top) - rk (X ⊓ (Q i).bot) := by simpa using (p i).rk_χ X
  have G : Grades univ (fun i => (Q i).size) fun i => (p i).χ :=
    ⟨fun i => (Q i).size_pos.le, fun X => by simp only [rχ, (sum fun Z => rk (X ⊓ Z)).1]; simp⟩
  have ss i : ((c i)⁻¹ • s.map (p i).χ).LawSupportedIn (.Icc q⁻¹ 1) := by
    suffices (s.map (p i).χ).LawSupportedIn (.Icc (c i / q) (c i)) by simpa [div_eq_mul_inv, (c0 i).ne'] using lawSupportedIn_const_smul this (inv_pos.2 (c0 i)).le
    refine lawSupportedIn_Icc_iff.2 ⟨eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left ?_ (Q i).size_pos), fun t l => ?_⟩
    · rw [Flag.map_apply, rχ, ← top, inf_eq_right.2 (Q i).lt.le]; simp [Subquot.size]
    · have l := bot i ▸ s.antitone l.le
      simpa [inf_eq_left.2 l, inf_eq_left.2 (l.trans (Q i).lt.le), (Q i).size_pos.ne'] using rχ i (s t)
  have comm i (a : ℝ) (y : RankOneConstantFlag L) : (c i)⁻¹ • (a • y).map (p i).χ = a • (c i)⁻¹ • y.map (p i).χ := by
    rw [Flag.map_smul]; simp only [Flag.smul_def, comp_comp, mul_left_comm]
  have mono i {y w : RankOneConstantFlag L} (l : y ≤ w) := smul_mono (c i)⁻¹ (Flag.map_mono (p i).χ l)
  have pz o : Pos (z o) := let ⟨a, a0, _, k⟩ := pos; have := P.pos o
    ⟨2 * P.lo o * a, by positivity, _, lawSupportedIn_of_le_of_le (lawSupportedIn_const_smul k (by positivity)) (lawSupportedIn_const_smul k (hi o).1) (lo o) (hi o).2⟩
  let M i : Model P L := by
    let y o := (c i)⁻¹ • (z o).map (p i).χ
    refine ⟨(p i).N, (p i).i, (p i).flat, y, (y ·), fun o _ _ l => ⟨(y o).antitone l.le, (y o).antitone l.le⟩,
      fun o => In.smul (y := (z o).map (p i).χ) (fun t => (p i).on (oz o t)) (isLat_class (On _)) _, fun o => ?_,
      fun k => (mono i (rel k)).trans (comm ..).le, fun Y off => ?_⟩
    · have := P.pos o
      refine (lawSupportedIn_of_le_of_le (lawSupportedIn_const_smul (ss i) (by positivity)) (lawSupportedIn_const_smul (ss i) (hi o).1) ((comm ..).ge.trans (mono i (lo o)))
        ((mono i (hi o).2).trans (comm ..).le)).mono (Set.Icc_subset_Icc ?_ (by simp))
      rw [le_mul_inv_iff₀ q0]; nlinarith
    rw [← pair_ind, pair_smul_left _ _ (inv_pos.2 (c0 i)).le, pair_ind, inv_mul_le_iff₀ (c0 i)]
    refine (p i).meanOn_le (P.countable_sites _) d (by simpa [show Set.Iio 1 = {0} by grind] using oz (some 1)) (fun Z o l _ => ?_) off
    rw [weight_unit, weight_unit]; rw [bot] at l ⊢
    linarith [sh.le o, sh.eq (c i), Shadow.meanOn_sub_le_mul (y := s) (s := c i) l fun t k => inf_le_of_left_le (s.antitone k.le)]
  obtain ⟨E, e⟩ : ∃ E : (Model P L → ℝ) →ₗ[ℝ] ℝ, ∀ f, E f = ∑ i, (Q i).size * (c i * f (M i)) :=
    ⟨∑ i, (Q i).size • c i • LinearMap.proj (M i), by simp⟩
  have e₁ i (y : RankOneConstantFlag L) : c i * ((c i)⁻¹ • y.map (p i).χ).mean = (y.map (p i).χ).mean := by
    rw [mean_smul _ (inv_pos.2 (c0 i)).le, mul_inv_cancel_left₀ (c0 i).ne']
  have e₂ i {y w : RankOneConstantFlag (p i).N} (h : Pos y) (k : Pos w) : c i * cross ((c i)⁻¹ • y) ((c i)⁻¹ • w) = cross y w - log (c i) * y.mean := by
    rw [k.cross_smul h (inv_pos.2 (c0 i)), mul_inv_cancel_left₀ (c0 i).ne', log_inv]; ring
  have le {f g : ι → ℝ} (l : ∀ i, f i ≤ g i) := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (l i) (Q i).size_pos.le
  refine ⟨E, fun o => ∑ i, (Q i).size * (log (c i) * ((z o).map (p i).χ).mean), fun f k => ?_, fun f g l => ?_, ⟨?_, ?_⟩, fun o => ?_, fun o => ?_,
    fun o o' g f => ?_, fun o C k => ?_, fun o o' m k => ?_⟩
  · rw [e]; refine sum_eq_zero fun i _ => ?_
    obtain ⟨⟨V, v⟩, w⟩ := part i (ground j) (bot i ▸ has_ground ks _) (top i ▸ has_ground ks _)
    rw [k (M i) ⟨Chart.low (M := M i) V (In.smul (y := (z (some 1)).map (p i).χ) (fun t => v _ (has_ground kz t)) (isLat_class V.has) _),
      fun t => by simp only [M, Flag.smul_apply _ (inv_pos.2 (c0 i))]; exact w (has_ground kz _) pk off (old _)⟩, mul_zero, mul_zero]
  · rw [e, e]; exact le fun i => mul_le_mul_of_nonneg_left (l _) (c0 i).le
  · rw [e, ← G.mean]; exact le fun i => (e₁ i s).ge.trans (mul_le_mul_of_nonneg_left (by simpa using (ss i).mean_mem.2) (c0 i).le)
  · rw [e, ← G.mean, mul_sum]; simp only [← e₁ _ s, mul_left_comm q]
    exact le fun i => mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀' q0).1 (by simpa using (ss i).mean_mem.1)) (c0 i).le
  · rw [e, ← G.mean]; exact sum_congr rfl fun i _ => congrArg _ (e₁ i _)
  · rw [e, entropy, ← G.integral _ ((pz o).isWeight.choose_spec.integrable continuous_negMulLog), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : c i * cross ((M i).y o) ((M i).y o) = _ := e₂ i ((pz o).map _) ((pz o).map _)
    simp only [Nullstellensatz.DeFinettiTheory.cross_self, entropy] at this ⊢; linear_combination -(Q i).size * this
  · have k := (pz o').map (.ofEmb (perm g))
    rw [e, k.cross_eq, sub_le_iff_le_add, ← sum_add_distrib]; simp only [← mul_add]
    refine (G.pair_le ..).trans (le fun i => ?_)
    have : img (perm g) ((M i).y o') = (c i)⁻¹ • (img (perm g) (z o')).map (p i).χ :=
      (Flag.map_smul ..).trans (congrArg _ (GaussianFoundations.Flag.ext fun t => ((p i).χ_perm _ f).symm))
    rw [this, ← k.logFlag_map, ← (k.map _).cross_eq, ← sub_le_iff_le_add]; exact (e₂ i ((pz o).map _) (k.map _)).ge
  · rw [e]; refine (G.pair_le ..).trans (le fun i => ?_)
    have : C.map (p i).χ = img (p i).i.toEmb C := GaussianFoundations.Flag.ext fun t => ((p i).off (k t)).trans ((p i).const _)
    rw [this, ← inv_mul_le_iff₀ (c0 i)]; exact (pair_smul_left _ _ (inv_pos.2 (c0 i)).le).ge
  simp only [mul_left_comm (Q _).size, mean_map_eq (rχ _)]
  rw [← sub_nonneg, ← sum_sub_distrib]
  exact ((sum fun X => (z o').meanOn X - (z o).meanOn X).2 (by simp [m]) (by simp) (by simpa using k)).trans_eq (sum_congr rfl fun _ _ => by ring)

end RankTwoForms.Algebraicity₂.DeFinettiTheory
