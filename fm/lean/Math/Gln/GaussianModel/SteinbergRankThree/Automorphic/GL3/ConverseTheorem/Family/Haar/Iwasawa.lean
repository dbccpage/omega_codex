import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Iwasawa.Local

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory IwasawaMeasure
open scoped ENNReal NNReal

theorem IwasawaMeasure.hasSum_count {X : Type} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X] {f : X → ℂ}
    (h : Integrable f .count) : HasSum f (∫ x, f x ∂.count) := by
  simpa [integral_countable h] using (integrable_count_iff.1 h).of_norm.hasSum

variable {k : Type} [Field k] [NumberField k] {n r : ℕ} {H C : Set (G k n)} {μ : Measure (G k n)} [IsImaginaryQuadratic k]

variable (k n) in
theorem unimodular_univ : Unimodular (.univ : Set (G k n)) :=
  isOver_univ.unimodular_self (by simp) (by simp) fun g _ =>
    let ⟨u, hu, t, κ, hκ, e, _⟩ := iwasawa g
    ⟨u, ⟨hu, trivial⟩, t, κ, ⟨hκ, trivial⟩, e⟩
variable (k n) in
theorem unimodular_real : Unimodular (real k n : Set (G k n)) :=
  isOver_real.unimodular_self (fun _ => transp_mem_real) (fun _ ha _ hg => (real k n).mul_mem (mul_mem ha hg) (inv_mem ha))
    fun g hg => let ⟨u, hu, _, e⟩ := isCoordinates_real.dec g hg; ⟨u, hu, _, e⟩
omit [IsImaginaryQuadratic k] in
variable (k n) in
theorem unimodular_unipotent : Unimodular (unipotent k n) := by
  simpa using (isOver_univ (k := k) (n := n)).unimodular isClosed_univ
variable (k n) in
theorem unimodular_unipotent_real : Unimodular (unipotent k n ∩ real k n) := isOver_real.unimodular isClosed_realAdeles
omit [IsImaginaryQuadratic k] in
variable (k n r) in
theorem unimodular_radical : Unimodular (radical k n r) :=
  (IsClosedSub.of _ isClosed_Rad).unimodular_of_comm fun _ ha _ hb => commute_of_mem_Rad ha hb
omit [IsImaginaryQuadratic k] in
variable (n) in
theorem isQuot_kirillov (T : Set (Option (Place k))) :
    IsQuot (unipotent k n ∩ (corner k n ∩ atPlaces n T)) (corner k n ∩ atPlaces n T) (kirillov (atPlaces n T)) :=
  isQuot_of_over (isClosed_fixedBy _) (atPlaces · T) (fun _ => isOver_atPlaces T) (fun _ => toCorner_mem_atPlaces) n
variable (n) in
theorem isQuot_kirillov_real (T : Set (Option (Place k))) :
    IsQuot (unipotent k n ∩ (corner k n ∩ (real k n ∩ atPlaces n T))) (corner k n ∩ (real k n ∩ atPlaces n T))
      (kirillov (real k n ∩ atPlaces n T)) :=
  isQuot_of_over (A := (realAdeles k).toNonUnitalSubring ⊓ fixedBy (idem T)) (isClosed_realAdeles.inter (isClosed_fixedBy _))
    (fun n => real k n ∩ atPlaces n T) (fun _ => isOver_real.inter (isOver_atPlaces T)) (fun _ => toCorner_mem_real) n

theorem IsQuot.exists_flickerIntegral₂ (h : IsQuot (unipotent k n ∩ real k n) (real k n) μ) : ∃ c : ℝ≥0, 0 < c ∧
    (∀ F : G k n → ℝ≥0∞, Measurable F → LeftInv (unipotent k n ∩ real k n) F →
      (∀ κ ∈ real k n ⊓ Kmax k n, ∀ g, F (g * κ) = F g) →
      ∫⁻ g, F g ∂μ = c * ∑' d : Fin n → {d : ℚ // 0 < d}, ∫⁻ x : Fin n → ℝ, F (torus fun i => realUnit k (x i) (d i)) *
        .ofReal (∏ i, (Real.exp (x i) / (d i).1) ^ (2 * i.1 + 1 - n : ℤ))) ∧
    ∀ F : G k n → ℂ, Measurable F → LeftInv (unipotent k n ∩ real k n) F →
      Fixed (real k n ⊓ Kmax k n : Subgroup (G k n)) F → Integrable F μ → ∫ g, F g ∂μ = c * flickerIntegral₂ F := by
  have co := isCoordinates_real (k := k) (n := n)
  obtain ⟨c, pos, h₁, h₂⟩ := co.exists_integral_fixed (unimodular_real k n) isOver_real isAddHaar_real h
  refine ⟨c, pos, fun F hF inv fix => ?_, fun F hF inv fix int => ?_⟩
  · rw [h₁ F hF inv fun κ hκ => fix κ ⟨hκ.2, hκ.1⟩, lintegral_prod, lintegral_count]
    exacts [rfl, ((hF.comp co.measurable).mul co.measurable_weight.ennreal_ofReal).aemeasurable]
  · obtain ⟨i, e⟩ := h₂ F hF inv (fun κ hκ => fix κ ⟨hκ.2, hκ.1⟩) int
    rw [e, integral_prod _ i, ← (hasSum_count i.integral_prod_left).tsum_eq]
    rfl

theorem exists_integral_periodMeasure {p : ℕ} (hp : p.Prime) (ϖ : (Adele k)ˣ)
    (hϖ : ϖ.1 = 1 + idem {v | under v = p} * ((p : Adele k) - 1)) (m : ℕ) : ∃ c : ℝ≥0, 0 < c ∧
    ∀ F : G k (m + 1) → ℂ, Measurable F →
      LeftInv (unipotent k (m + 1) ∩ (corner k (m + 1) ∩ (real k (m + 1) ∩ atPlaces (m + 1) {v | under v = p}))) F →
      Fixed (Kmax k (m + 1) ∩ (real k (m + 1) ∩ atPlaces (m + 1) {v | under v = p})) F → 
      Integrable F (kirillov (real k (m + 1) ∩ atPlaces (m + 1) {v | under v = p})) →
      HasSum (fun l : Fin m → ℤ => c * (F (torus (Fin.snoc (fun i => ϖ ^ l i) 1)) * ∏ i, (p : ℂ) ^ (l i * (m - 1 - 2 * i.1))))
        (∫ g, F g ∂kirillov (real k (m + 1) ∩ atPlaces (m + 1) {v | under v = p})) := by
  obtain ⟨ν, hν, co⟩ := exists_coordinates_local (n := m) hp hϖ
  have ov := (isOver_real (k := k) (n := m)).inter (isOver_atPlaces {v | under v = p})
  have h := (ov.unimodular hν.closed).isQuot ov.sub Set.inter_subset_right
  obtain ⟨c, pos, -, h₂⟩ := co.exists_integral_fixed (unimodular_local hp hϖ) ov hν h
  obtain ⟨d, pos', same⟩ := (isQuot_kirillov_real (m + 1) _).unique
    (isQuot_corner toCorner_mem_real (isClosed_real.inter (isClosed_At _)) h)
  refine ⟨d * c, mul_pos pos' pos, fun F hF inv fix int => ?_⟩
  have me : Measurable (toCorner : G k m → _) := continuous_toCorner.measurable
  obtain ⟨i, e⟩ := h₂ (fun g => F (toCorner g)) (hF.comp me)
    (fun u hu g => (congrArg F (map_mul ..)).trans
      (inv _ ⟨(toCorner_mem_unipotent u).2 hu.1, (image_toCorner toCorner_mem_real).subset ⟨u, hu.2, rfl⟩⟩ _))
    (fun κ hκ g => (congrArg F (map_mul ..)).trans
      (fix _ ⟨block_mem_maximalCompact _ _ _ hκ.1 (one_mem _), (toCorner_mem_real κ).2 hκ.2⟩ _))
    (((integrable_smul_measure (c := d) (by simpa using pos'.ne') (by simp)).1 ((same.integrable hF inv).1 int)).comp_measurable me)
  rw [same.integral hF inv, integral_smul_nnreal_measure, integral_map me.aemeasurable hF.aestronglyMeasurable, e,
    NNReal.smul_def, Complex.real_smul, ← mul_assoc, NNReal.coe_mul, Complex.ofReal_mul]
  refine ((hasSum_count i).mul_left _).congr_fun fun l => ?_
  rw [toCorner_torus, weight]
  push_cast
  congr 3 with i
  rw [← zpow_mul, inv_zpow']
  congr 1
  ring

theorem IsQuot.exists_measure_torus_le {δ : ℝ} (h : IsQuot (unipotent k n ∩ H) H μ)
    (hH : H = .univ ∧ δ = 2 ∨ H = real k n ∧ δ = 1) (hC : IsCompact C) : ∃ A : ℝ, ∀ x : Fin n → ℝ,
    μ {g | ∃ u ∈ unipotent k n ∩ H, ∃ c ∈ C, g = u * torus (fun i => realUnit k (x i) 1) * c} ≤
      .ofReal (A * Real.exp (δ * ∑ i, (2 * i.1 + 1 - n) * x i)) := by
  have e (x : Fin n → ℝ) : Real.exp (δ * ∑ i, (2 * i.1 + 1 - n) * x i) = weight fun i => Real.exp (δ * x i) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_intCast, ← Real.exp_mul]
    push_cast
    ring_nf
  simp only [e]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hH
  · obtain ⟨s, fst, bij⟩ := exists_section k
    obtain ⟨A, le⟩ := (isCoordinates_univ fst bij).exists_measure_le (unimodular_univ k n) isOver_univ isAddHaar_top h hC
    exact ⟨A, fun x => by simpa using le (1, x)⟩
  · obtain ⟨A, le⟩ := isCoordinates_real.exists_measure_le (unimodular_real k n) isOver_real isAddHaar_real h hC
    exact ⟨A, fun x => by simpa using le (1, x)⟩

end AutomorphicGLn.Family
