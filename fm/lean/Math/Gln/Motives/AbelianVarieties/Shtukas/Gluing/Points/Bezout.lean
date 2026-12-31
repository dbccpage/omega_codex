import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.Local

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Gluing.Points
open Real Finset

variable {e D B : ℕ} {g : Fin e → MvPolynomial (Fin e) ℤ} {K : Type} [Field K] [Algebra ℤ K]

def Sol (D : ℕ) (g : Fin e → MvPolynomial (Fin e) ℤ) (z : Fin e → K) : Prop := ∀ k, z k ^ (2 * D) = MvPolynomial.aeval z (g k)

structure IsBoundedPolynomialSystem (D B : ℕ) (g : Fin e → MvPolynomial (Fin e) ℤ) : Prop where
  D_pos : 0 < D
  B_pos : 0 < B
  deg (k) : (g k).totalDegree ≤ D
  l1 (k) : l1 (g k) ≤ B

def mon {d : ℕ} (z : Fin e → K) (ν : Fin e → Fin d) : K := ∏ k, z k ^ (ν k).1

omit [Algebra ℤ K] in
theorem reduce_low {d : ℕ} {μ : Fin e → ℕ} (h : ∀ k, μ k < d) : ∃ a : (Fin e → Fin d) → ℤ,
    ∑ ν, (a ν).natAbs ≤ 1 ∧ ∀ z : Fin e → K, ∏ k, z k ^ μ k = ∑ ν, a ν * mon z ν :=
  ⟨fun ν => if ν = fun k => ⟨μ k, h k⟩ then 1 else 0, by simp [apply_ite Int.natAbs], by simp [mon]⟩

variable (K) in
theorem IsBoundedPolynomialSystem.reduce (E : IsBoundedPolynomialSystem D B g) (s : ℕ) (μ : Fin e → ℕ) (h : ∑ k, μ k ≤ s * D) : ∃ a : (Fin e → Fin (2 * D)) → ℤ,
    ∑ ν, (a ν).natAbs ≤ B ^ s ∧ ∀ z : Fin e → K, Sol D g z → ∏ k, z k ^ μ k = ∑ ν, a ν * mon z ν := by
  induction s using Nat.strong_induction_on generalizing μ with | _ s ih => ?_
  by_cases! low : ∀ k, μ k < 2 * D
  · obtain ⟨a, p, q⟩ := reduce_low (K := K) low
    exact ⟨a, p.trans (Nat.pow_pos E.B_pos), fun z _ => q z⟩
  obtain ⟨k, hk⟩ := low
  obtain ⟨μ, rfl⟩ := exists_add_of_le (a := Pi.single k (2 * D)) (b := μ) fun l => by by_cases e : l = k <;> simp [*]
  simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ↓reduceIte] at h
  have := E.D_pos
  obtain _ | s := s
  · omega
  choose! a ha eq using fun (τ) (hτ : τ ∈ (g k).support) => ih s (by omega) (fun l => τ l + μ l) <| by
    have := (sum_le_totalDegree hτ).trans (E.deg k); rw [sum_add_distrib]; linarith
  refine ⟨fun ν => ∑ τ ∈ (g k).support, (g k).coeff τ * a τ ν, ?_, fun z hz => ?_⟩
  · calc _ ≤ ∑ ν, ∑ τ ∈ (g k).support, ((g k).coeff τ * a τ ν).natAbs := sum_le_sum fun _ _ => Int.natAbs_sum_le _ _
      _ ≤ Points.l1 (g k) * B ^ s := by
        rw [sum_comm, Points.l1, sum_mul]
        exact sum_le_sum fun τ h => by simp only [Int.natAbs_mul, ← mul_sum]; gcongr; exact ha τ h
      _ ≤ _ := by rw [pow_succ']; gcongr; exact E.l1 k
  · simp only [Pi.add_apply, pow_add, prod_mul_distrib] at eq ⊢
    rw [prod_eq_single_of_mem k (mem_univ k) (by simp +contextual), Pi.single_eq_same, hz k, aeval_eq_sum]
    push_cast
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun τ h => by simp only [mul_assoc, eq τ h z hz, mul_sum]

theorem IsBoundedPolynomialSystem.independent (E : IsBoundedPolynomialSystem D B g) : LinearIndepOn K (mon (d := 2 * D)) {z : Fin e → K | Sol D g z} := by
  choose a _ ha using fun μ : Fin e → ℕ => E.reduce K _ μ (Nat.le_mul_of_pos_right _ E.D_pos)
  let χ (z : {z : Fin e → K | Sol D g z}) : Multiplicative (Fin e → ℕ) →* K :=
    ⟨⟨fun μ => ∏ k, z.1 k ^ μ.toAdd k, by simp⟩, by simp [pow_add, prod_mul_distrib]⟩
  have inj : Function.Injective χ := fun z z' h => Subtype.ext <| funext fun k => by
    simpa [χ] using DFunLike.congr_fun h (.ofAdd fun l => if l = k then 1 else 0)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (.of fun (μ : Multiplicative (Fin e → ℕ)) ν => (a μ.toAdd ν : K))) ?_
  convert (linearIndependent_monoidHom _ K).comp χ inj using 1
  exact funext fun z => funext fun μ => (ha _ z.1 z.2).symm

theorem IsBoundedPolynomialSystem.card_le (E : IsBoundedPolynomialSystem D B g) {Z : Finset (Fin e → K)} (h : ∀ z ∈ Z, Sol D g z) : Z.card ≤ (2 * D) ^ e := by
  simpa using (E.independent.mono (t := (Z : Set (Fin e → K))) h).fintype_card_le_finrank

variable (K) in
theorem IsBoundedPolynomialSystem.matrix (E : IsBoundedPolynomialSystem D B g) (k : Fin e) : ∃ A : Matrix (Fin e → Fin (2 * D)) (Fin e → Fin (2 * D)) ℤ,
    (∀ ν, ∑ ν', (A ν ν').natAbs ≤ if (ν k).1 + 1 = 2 * D then B ^ (2 * e) else 1) ∧
    ∀ Z : Finset (Fin e → K), (∀ z ∈ Z, Sol D g z) → Z.1.map (· k) ≤ (A.map (Int.castRingHom K)).charpoly.roots := by
  classical
  have (ν : Fin e → Fin (2 * D)) : ∃ a : (Fin e → Fin (2 * D)) → ℤ,
      (∑ ν', (a ν').natAbs ≤ if (ν k).1 + 1 = 2 * D then B ^ (2 * e) else 1) ∧
      ∀ z : Fin e → K, Sol D g z → ∏ l, z l ^ ((if l = k then 1 else 0) + (ν l).1) = ∑ ν, a ν * mon z ν := by
    split_ifs with h
    · refine E.reduce K _ _ ((sum_le_sum (g := fun _ => 2 * D) fun l _ => by split_ifs <;> omega).trans ?_)
      simp; linarith
    · exact (reduce_low (K := K) fun l => by split_ifs with e <;> subst_vars <;> omega).imp fun a h => ⟨h.1, fun z _ => h.2 z⟩
  choose A le eq using this
  refine ⟨.of A, le, fun Z hZ => Multiset.le_iff_count.2 fun t => ?_⟩
  rw [Polynomial.count_roots, ← Matrix.charpoly_toLin', Multiset.count_map]
  refine le_trans ?_ (LinearMap.finrank_eigenspace_le _ t)
  have := finrank_span_eq_card (E.independent.mono (t := ((Z.filter (t = · k) : Finset (Fin e → K)) : Set (Fin e → K))) fun z h => hZ z (mem_filter.1 h).1)
  refine ((Fintype.card_coe (Z.filter (t = · k))).symm.trans this.symm).trans_le ?_
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨h, rfl⟩ := mem_filter.1 hz
  refine Module.End.mem_eigenspace_iff.2 (funext fun ν => (eq ν z (hZ z h)).symm.trans ?_)
  simp only [pow_add, prod_mul_distrib]; simp [mon]

theorem IsBoundedPolynomialSystem.isIntegral (E : IsBoundedPolynomialSystem D B g) {z : Fin e → K} (h : Sol D g z) (k) : IsIntegral ℤ (z k) := by
  obtain ⟨A, -, le⟩ := E.matrix K k
  have := Polynomial.isRoot_of_mem_roots (Multiset.singleton_le.1 (le {z} (by simpa)))
  rw [Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_map] at this
  exact ⟨_, A.charpoly_monic, by convert this; exact Subsingleton.elim _ _⟩

theorem norm_det_le {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ‖M.det‖ ≤ ∏ i, ∑ j, ‖M i j‖ := by
  rw [← M.det_transpose, Matrix.det_apply, Fintype.prod_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum_of_injOn (⇑) DFunLike.coe_injective.injOn (subset_univ _)
    (fun σ _ => ?_) fun _ _ _ => by positivity)
  simp

theorem IsBoundedPolynomialSystem.sum_posLog (E : IsBoundedPolynomialSystem D B g) {Z : Finset (Fin e → ℂ)} (h : ∀ z ∈ Z, Sol D g z) (k) :
    ∑ z ∈ Z, log⁺ ‖z k‖ ≤ (2 * D) ^ e + (2 * D) ^ (e - 1) * (2 * e * log B) := by
  obtain ⟨A, row, le⟩ := E.matrix ℂ k
  set P := (A.map (Int.castRingHom ℂ)).charpoly
  have D0 := E.D_pos
  have B0 := E.B_pos
  let top : Fin (2 * D) := ⟨2 * D - 1, by omega⟩
  calc _ ≤ P.logMahlerMeasure := by
        obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 (le Z h)
        rw [P.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots, (Matrix.charpoly_monic _).leadingCoeff, hu]
        simpa using Multiset.sum_nonneg (by simp [posLog_nonneg])
    _ ≤ ∑ ν : Fin e → Fin (2 * D), (1 + if ν k = top then 2 * e * log B else 0) := by
        refine circleAverage_mono_on_of_le_circle P.intervalIntegrable_mahlerMeasure fun t ht => ?_
        refine (le_max_right 0 _).trans ((posLog_le_iff (norm_nonneg _) (by positivity)).2 ?_)
        rw [Matrix.eval_charpoly, exp_sum]
        refine (norm_det_le _).trans ?_
        gcongr with ν
        have r : ∑ ν', ‖(A ν ν' : ℂ)‖ ≤ exp (if ν k = top then 2 * e * log B else 0) := by
          have := Nat.cast_le (α := ℝ).2 (row ν)
          simp only [show (ν k).1 + 1 = 2 * D ↔ ν k = top by simp [top, Fin.ext_iff]; omega] at this
          convert this using 1
          · simp
          · split_ifs
            · rw [← exp_log (x := (B ^ (2 * e) : ℕ)) (by positivity)]; simp
            · simp
        have : ‖t‖ = 1 := by simpa using ht
        have one := one_le_exp (x := if ν k = top then 2 * e * log B else 0) (by positivity)
        calc _ ≤ 1 + ∑ ν', ‖(A ν ν' : ℂ)‖ := (sum_le_sum fun _ _ => norm_sub_le _ _).trans <| by
              simp [sum_add_distrib, Matrix.diagonal_apply, apply_ite norm, this]
          _ ≤ _ := by rw [exp_add]; nlinarith [add_one_le_exp 1]
    _ = _ := by
        have := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset (Fin (2 * D))) k (mem_univ top)
        simp only [Fintype.piFinset_univ] at this
        simp [sum_add_distrib, sum_ite, this]

end ShtukaTheory.Gluing.Points
