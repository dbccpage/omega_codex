import Gln.Reciprocity.FontaineMazur.Automorphy.Eisenstein.Grade
import Gln.Reciprocity.FontaineMazur.Automorphy.Eisenstein.HallLittlewood

noncomputable section

open MeasureTheory Finset Polynomial FontaineMazurTheory.Automorphy.Hecke
open Science.SphericalFunctions hiding IsWhittaker

namespace FontaineMazurTheory.Automorphy.Eisenstein

variable {K : Type} [Field K] [NumberField K] {v : Place K} {n k l : ℕ}

local notation "𝔽" => v.adicCompletion K

structure IsUnramified (ψ : AddChar 𝔽 ℂ) : Prop where
  continuous : Continuous ψ
  eq_one : ∀ x, ‖x‖ ≤ 1 → ψ x = 1
  exists_ne : ∃ x, ‖x‖ ≤ RamanujanSelberg.q v ∧ ψ x ≠ 1

def Transforms (ψ : AddChar 𝔽 ℂ) (V : Local v n → ℂ) : Prop :=
  ∀ u ∈ unipotent n 𝔽, ∀ g, V (u * g) * ψ (superSum u.val) = V g

def NearlyTransforms (ψ : AddChar 𝔽 ℂ) (V : Local v n → ℂ) : Prop :=
  ∀ u ∈ unipotent n 𝔽, torusAt v (fun i => -i.val) * u * (torusAt v fun i => -i.val)⁻¹ ∈ RamanujanSelberg.KO v n →
    ∀ g, V (u * g) * ψ (superSum u.val) = V g

theorem unipotent_of_upper {u : Local v n} (h : u ∈ upperUnipotent 𝔽 n) : u ∈ unipotent n 𝔽 :=
  unipotent_iff_entries.2 fun i j le => by
    obtain rfl | lt := le.eq_or_lt
    exacts [(h.2 _).trans (if_pos rfl).symm, (h.1 lt).trans (if_neg lt.ne').symm]

variable {ψ : AddChar (v.adicCompletion K) ℂ}

section

variable {z : Fin n → ℂˣ} {V : Local v n → ℂ} (hψ : IsUnramified ψ) (hV : Eigen z V)
include hψ hV

theorem NearlyTransforms.eq_zero (h : NearlyTransforms ψ V) {μ : Fin n → ℤ} {i j : Fin n} (e : j.val = i.val + 1)
    (lt : μ i < μ j) : V (torusAt v μ) = 0 := by
  obtain ⟨c, le, ne⟩ := hψ.exists_ne
  let u : Local v n := upper fun a b => if a = i ∧ b = j then c else 0
  have mem (ν : Fin n → ℤ) (lt : ν j < ν i) : torusAt v ν * u * (torusAt v ν)⁻¹ ∈ RamanujanSelberg.KO v n := by
    refine torus_conj_mem_maximalCompact_iff.2 ⟨fun a b => ?_, order_unipotent (upper_mem _)⟩
    have := (zpow_pos (q_pos v) (ν a - ν b)).le
    rw [upper_apply]
    split_ifs with _ h h
    · rw [h.1, h.2]; exact le.trans ((zpow_one _).ge.trans (zpow_le_zpow_right₀ (one_lt_q v).le (by omega)))
    exacts [by simpa, by simp [h], by simpa]
  have sum : superSum u.val = c := by
    rw [superSum_upper, superSum, Fintype.sum_eq_single i fun a h => by simp [h],
      Fintype.sum_eq_single j fun a h => by simp [h]]
    simp [e]
  have h1 := h u (upper_mem _) (mem _ (by omega)) (torusAt v μ)
  have h2 := hV.1 _ (mem (-μ) (neg_lt_neg lt)) (torusAt v μ)
  simp only [torusAt, torus_neg, inv_inv, mul_assoc, mul_inv_cancel_left] at h2
  rw [sum, h2] at h1
  exact eq_zero_of_mul_eq_self_right ne h1

theorem NearlyTransforms.shintani (h : NearlyTransforms ψ V) {μ : Fin n → ℤ} (anti : Antitone μ) :
    root v ^ twoRho μ * V (torusAt v μ) = hallLittlewoodLaurent 0 μ z * V 1 := by
  have := torus_value (isUniformizer v) (z := z) (W := V) le_rfl hV.1 (fun ν hν u hu hκ g => by
    have a := torus_conj_mem (ϖ := SymplecticTransfer.unif v) ν hu
    have b := torus_conj_mem_maximalCompact (isUniformizer v) hν hu hκ
    have := h _ (unipotent_of_upper a) (torus_conj_mem_maximalCompact (isUniformizer v) (fun i j le => by simpa) a b)
      (torusAt v ν * g)
    rwa [hψ.eq_one _ (norm_superSum_le b), mul_one, mul_assoc, inv_mul_cancel_left] at this)
    (fun ν i j e e' => by simpa using h.eq_zero hψ hV (μ := ν) e (by omega)) hV.2 anti
  simpa [symmetrizeLaurent_of_antitone _ anti, stabilizerFactor_zero_left, qFactorial, zero_geom_sum, sqrtCard_eq] using this

theorem Transforms.eq_zero (h : Transforms ψ V) (one : V 1 = 0) (g : Local v n) : V g = 0 := by
  have near : NearlyTransforms ψ V := fun u hu _ => h u hu
  obtain ⟨μ, ⟨u, hu, κ, hκ, rfl⟩, -⟩ := iwasawa_decomposition (isUniformizer v) g
  rw [hV.1 κ hκ, ← h _ (inv_mem (unipotent_of_upper hu)), inv_mul_cancel_left]
  refine mul_eq_zero_of_left ?_ _
  by_cases anti : Antitone μ
  · simpa [one, zpow_ne_zero, root_ne_zero] using near.shintani hψ hV anti
  obtain _ | n := n
  · exact (anti fun i => i.elim0).elim
  obtain ⟨i, lt⟩ := not_forall.1 (mt Fin.antitone_iff_succ_le.2 anti)
  exact near.eq_zero hψ hV (i := i.castSucc) (j := i.succ) rfl (not_le.1 lt)

end

private theorem integral_comp_of_stable {U : Type} [NormedAddCommGroup U] [ProperSpace U] [MeasurableSpace U] [BorelSpace U]
    (μ : Measure U) [μ.IsAddHaarMeasure] (Φ : U ≃ₜ+ U) {S : Set U} (compact : IsCompact S) (nhd : S ∈ nhds 0) {u₀ : U}
    (s₁ : Φ ⁻¹' S = S) (s₂ : (· + u₀) ⁻¹' S = S) (F : U → ℂ) : ∫ u in S, F (u + u₀) ∂μ = ∫ u in S, F (Φ u) ∂μ := by
  have meas : Measurable Φ := (map_continuous Φ).measurable
  have keep : MeasurePreserving Φ μ μ := by
    have e := (μ.map Φ).isAddLeftInvariant_eq_smul μ
    generalize (μ.map Φ).addHaarScalarFactor μ = c at e
    have h := congrArg (· S) e
    simp only [Measure.map_apply meas compact.measurableSet, s₁, Measure.coe_nnreal_smul_apply] at h
    obtain rfl : c = 1 := mod_cast (ENNReal.mul_eq_right (μ.measure_pos_of_mem_nhds nhd).ne' compact.measure_ne_top).1 h.symm
    exact ⟨meas, by simpa using e⟩
  have h := ((measurePreserving_add_right μ u₀).setIntegral_preimage_emb (measurableEmbedding_addRight u₀) F S).trans
    (keep.setIntegral_preimage_emb Φ.toHomeomorph.measurableEmbedding F S).symm
  rwa [s₁, s₂] at h

section

variable {R : Type} [NormedCommRing R]

private theorem exists_equiv (m : GL (Fin k) R × GL (Fin l) R) :
    ∃ Φ : (Fin k → Fin l → R) ≃ₜ+ (Fin k → Fin l → R), ⇑Φ = conjBy m :=
  ⟨⟨conjBy m, continuous_conjBy, continuous_conjBy (m := m⁻¹)⟩, rfl⟩

private theorem exists_skew [ProperSpace R] (t : GL (Fin k) R × GL (Fin l) R) (r : ℝ) :
    ∃ S, IsCompact S ∧ Metric.closedBall 0 r ⊆ S ∧ S ∈ nhds 0 ∧ ∃ C ≥ 1, ∀ w, w ∈ S ↔ ‖conjBy t w‖ ≤ C := by
  obtain ⟨Φ, e⟩ := exists_equiv t
  obtain ⟨C, hC, sub⟩ := ((isCompact_closedBall 0 r).image (map_continuous Φ)).isBounded.subset_closedBall_lt 1 0
  exact ⟨Φ ⁻¹' Metric.closedBall 0 C, Φ.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 C), Set.image_subset_iff.1 sub,
    (map_continuous Φ).tendsto' 0 0 (map_zero Φ) (Metric.closedBall_mem_nhds _ (one_pos.trans hC)), C, hC.le, by simp [e]⟩

private theorem conj_eq (t m : GL (Fin k) R × GL (Fin l) R) (u : Fin k → Fin l → R) :
    ∃ m', levi t * (shear u * levi m) * (levi t)⁻¹ = shear (conjBy t u) * levi m' ∧
      ∀ w, conjBy t (conjBy m w) = conjBy m' (conjBy t w) :=
  ⟨t * m * t⁻¹, by simp only [map_mul, map_inv, ← mul_assoc, levi_mul_shear], by simp [← conjBy_mul]⟩

private theorem blocks_eq (u : Fin k → Fin l → R) (m : GL (Fin k) R × GL (Fin l) R) :
    b₁₁ (shear u * levi m) = m.1.val ∧ b₂₂ (shear u * levi m) = m.2.val ∧
      b₁₁ (shear u * levi m)⁻¹ = (m.1⁻¹).val ∧ b₂₂ (shear u * levi m)⁻¹ = (m.2⁻¹).val := by
  simp [← shear_neg, ← levi.map_inv, -map_inv]

private theorem integral_shear_mul [ProperSpace R] [MeasurableSpace (Fin k → Fin l → R)]
    [BorelSpace (Fin k → Fin l → R)] (μ : Measure (Fin k → Fin l → R))
    [μ.IsAddHaarMeasure] (χ : AddChar R ℂ) {S u₀} {m : GL (Fin k) R × GL (Fin l) R} (compact : IsCompact S) (nhd : S ∈ nhds 0)
    (u₁ : m.1 ∈ unipotent k R) (u₂ : m.2 ∈ unipotent l R) (s₁ : ∀ w, conjBy m w ∈ S ↔ w ∈ S) (s₂ : ∀ w, w + u₀ ∈ S ↔ w ∈ S)
    (f : GL (Fin (k + l)) R → ℂ) (hf : ∀ g, f (levi m * g) * χ (superSum (levi m).val) = f g) (g) :
    (∫ u in S, f (shear u * (shear u₀ * levi m * g)) * χ (corner u) ∂μ) * χ (superSum (shear u₀ * levi m).val) =
      ∫ u in S, f (shear u * g) * χ (corner u) ∂μ := by
  obtain ⟨Φ, e⟩ := exists_equiv m
  have h := integral_comp_of_stable μ Φ (u₀ := u₀) compact nhd (e ▸ Set.ext s₁) (Set.ext s₂)
    fun u => f (shear u * levi m * g) * χ (superSum (levi m).val) * χ (corner u)
  simp only [e, ← levi_mul_shear, mul_assoc (levi m), hf, corner_conjBy u₁ u₂] at h
  rw [← h, ← integral_mul_const]
  congr 1; ext u
  simp only [superSum_mul (shear_mem u₀) (levi_mem u₁ u₂), corner_add, shear_add, AddChar.map_add_eq_mul, mul_assoc]
  unfold corner; ring

end

variable (μ : Measure (Fin k → Fin l → v.adicCompletion K)) [μ.IsAddHaarMeasure]

private theorem exists_box (r : ℝ) : ∃ S, IsCompact S ∧ Metric.closedBall 0 r ⊆ S ∧ ∀ f : Local v (k + l) → ℂ,
    (∀ m : Local v k × Local v l, m.1 ∈ unipotent k 𝔽 → m.2 ∈ unipotent l 𝔽 → ∀ g,
      f (levi m * g) * ψ (superSum (levi m).val) = f g) →
    NearlyTransforms ψ fun g => ∫ u in S, f (shear u * g) * ψ (corner u) ∂μ := by
  obtain ⟨t, ht⟩ : ∃ t, torusAt v (fun i : Fin (k + l) => -i.val) = levi t := ⟨_, torusAt_eq_levi _⟩
  obtain ⟨S, compact, sub, nhd, C, hC, iff⟩ := exists_skew t r
  refine ⟨S, compact, sub, fun f hf u hu mem g => ?_⟩
  obtain ⟨u₀, m, u₁, u₂, rfl⟩ := exists_shear_mul_levi hu
  obtain ⟨m', e, comm⟩ := conj_eq t m u₀
  rw [ht, e] at mem
  obtain ⟨e₁, e₂, e₃, e₄⟩ := blocks_eq (conjBy t u₀) m'
  obtain ⟨a, b⟩ := blocks_mem mem e₁ e₂ e₃ e₄
  have le := (shear_mem_maximalCompact_iff.1 ((mul_mem_cancel_right (levi_mem_maximalCompact a b)).1 mem)).trans hC
  refine integral_shear_mul μ ψ compact nhd u₁ u₂ (fun w => by rw [iff, iff, comm, norm_conjBy a b]) (fun w => ?_) f (hf m u₁ u₂) g
  rw [iff, iff, map_add]
  refine ⟨fun h => ?_, fun h => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h le)⟩
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ((norm_neg _).trans_le le))

def slice (f : Local v (k + l) → ℂ) (e : ℕ) (g : Local v (k + l)) : ℂ := if grade g = e then f g else 0

theorem fixed_slice {f : Local v (k + l) → ℂ} (hf : Fixed (RamanujanSelberg.KO v (k + l)) f) (e : ℕ) :
    Fixed (RamanujanSelberg.KO v (k + l)) (slice f e) := fun κ hκ g => by simp only [slice, grade_mul_right κ hκ, hf κ hκ]

theorem grade_of_slice {f : Local v (k + l) → ℂ} {e g} (h : slice f e g ≠ 0) : grade g = e := (ite_ne_right_iff.1 h).1

theorem sum_slice (f : Local v (k + l) → ℂ) (c : ℤ → ℂ) {g} {M : ℕ} (h : 0 ≤ grade g) (lt : c (grade g) ≠ 0 → grade g < M) :
    ∑ e ∈ range M, slice f e g * c e = f g * c (grade g) := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h
  simp only [slice, hd, Nat.cast_inj, Nat.cast_lt, ite_mul, zero_mul, sum_ite_eq, mem_range, ite_eq_left_iff] at lt ⊢
  exact fun k => by rw [not_imp_comm.1 lt k, mul_zero]

theorem continuous_integrand (hψ : IsUnramified ψ) {f : Local v (k + l) → ℂ} (hf : Fixed (RamanujanSelberg.KO v (k + l)) f) (g) :
    Continuous fun u => f (shear u * g) * ψ (corner u) :=
  ((continuous_of_fixed hf).comp (continuous_shear.mul_const g)).mul (hψ.continuous.comp continuous_corner)

private theorem exists_polynomial (hψ : IsUnramified ψ) {f : Local v (k + l) → ℂ} (hf : Fixed (RamanujanSelberg.KO v (k + l)) f) {S} {E : ℕ}
    (compact : IsCompact S) (sub : Metric.closedBall 0 (RamanujanSelberg.q v ^ (E : ℤ)) ⊆ S) (N : ℕ) : ∃ I : ℂ[X],
    (∀ Z, I.eval Z = ∫ u in S, f (shear u * step v k l N) * Z ^ grade (shear u * step v k l N) * ψ (corner u) ∂μ) ∧
      ∀ e ≤ E, I.coeff e = ∫ u, slice f e (shear u * step v k l N) * ψ (corner u) ∂μ := by
  obtain ⟨M, hM⟩ := compact.bddAbove_image
    ((continuous_of_fixed grade_mul_right).comp (continuous_shear.mul_const (step v k l N))).continuousOn
  refine ⟨∑ e ∈ range (M.toNat + E + 1), monomial e (∫ u in S, slice f e (shear u * step v k l N) * ψ (corner u) ∂μ),
    fun Z => ?_, fun e he => ?_⟩
  · simp only [eval_finsetSum, eval_monomial, ← integral_mul_const]
    rw [← integral_finsetSum _ fun e _ =>
      ((continuous_integrand hψ (fixed_slice hf e) _).continuousOn.integrableOn_compact compact).mul_const _]
    refine setIntegral_congr_fun compact.measurableSet fun u hu => ?_
    have : grade (shear u * step v k l N) ≤ M := hM ⟨u, hu, rfl⟩
    simp only [mul_right_comm _ (ψ _), ← sum_mul, ← zpow_natCast]
    rw [sum_slice f (Z ^ ·) (grade_shear_bound u N).1 (by omega)]
  · simp only [finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range]
    rw [if_pos (by omega)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u => not_imp_comm.1 fun ne => sub ?_
    have := grade_of_slice (left_ne_zero_of_mul ne)
    exact mem_closedBall_zero_iff.2 ((grade_shear_bound u N).2.trans (zpow_le_zpow_right₀ (one_lt_q v).le (by omega)))

private theorem eq_of_units {P Q : ℂ[X]} (h : ∀ Z : ℂˣ, P.eval Z.val = Q.eval Z.val) : P = Q :=
  eq_of_infinite_eval_eq _ _ ((Set.finite_singleton 0).infinite_compl.mono fun Z hZ => h (.mk0 Z hZ))

variable {x : Fin k → ℂˣ} {y : Fin l → ℂˣ} {V₁ : Local v k → ℂ} {V₂ : Local v l → ℂ}

private theorem antitone_step (N : ℕ) : Antitone fun i : Fin (k + l) => if i.val < k then (N : ℤ) else 0 :=
  fun i j h => by dsimp only; split_ifs <;> omega

private theorem eval_rectangle (N : ℕ) (t : ℂ) (Z : ℂˣ) : (rectangle k N t fun i => (Fin.append x y i).val).eval Z.val =
    hallLittlewoodLaurent t (fun i => if i.val < k then (N : ℤ) else 0) (Fin.append x fun j => y j * Z) := by
  rw [hallLittlewoodLaurent_eq t (antitone_step N) _ (N := 0) fun i => by omega, neg_zero, zpow_zero, Units.val_one, one_mul,
    ← coe_aeval_eq_eval, rectangle, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  congr 2 <;> ext i
  · cases i using Fin.addCases <;> simp [scaled]
  · split_ifs <;> simp

private theorem cross_eq (t : ℂ) : cross k t (fun i => (Fin.append x y i).val) =
    C (∏ i, ∏ _j : Fin l, (x i).val) * ∏ i, ∏ j, (1 - C (t * ((y j).val * (x i).val⁻¹)) * X) := by
  have h (i j) : C (x i).val * (1 - C (t * ((y j).val * (x i).val⁻¹)) * X) = C (x i).val - C t * C (y j).val * X := by
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, ← C_mul]; congr 3; field_simp
  simp only [map_prod, ← prod_mul_distrib, h]
  simp [cross, Fin.prod_univ_add, fun i : Fin k => i.2.not_ge]

theorem integral_slice (hψ : IsUnramified ψ) (h₁ : Eigen x V₁) (h₂ : Eigen y V₂) (w₁ : Transforms ψ V₁) (w₂ : Transforms ψ V₂)
    (E : ℕ) : ∫ u, slice (induced V₁ V₂) E (shear u) * ψ (corner u) ∂μ = μ.real (Metric.closedBall 0 1) * (V₁ 1 * V₂ 1) *
      (∏ i, ∏ j, (1 - C ((RamanujanSelberg.q v : ℂ)⁻¹ * ((y j).val * (x i).val⁻¹)) * X)).coeff E := by
  by_cases o₁ : V₁ 1 = 0
  · simp [slice, induced, w₁.eq_zero hψ h₁ o₁]
  by_cases o₂ : V₂ 1 = 0
  · simp [slice, induced, w₂.eq_zero hψ h₂ o₂]
  have fixed := fixed_induced h₁.1 h₂.1
  have twist (Z : ℂˣ) : induced V₁ (fun g => Z.val ^ order g * V₂ g) = fun g => induced V₁ V₂ g * Z.val ^ grade g := by
    ext g; simp only [induced, grade]; ring
  have eigen (Z : ℂˣ) := twist Z ▸ h₁.induced (h₂.twist Z)
  have flat (N) : grade (step v k l N) = 0 := (hasLevi_step.grade_eq (one_mem _)).trans order_one
  obtain ⟨S, compact, sub, box⟩ := exists_box (ψ := ψ) μ (RamanujanSelberg.q v ^ (E : ℤ))
  choose I value coeff using exists_polynomial μ hψ fixed compact sub
  have trivial {N e} (hE : e ≤ E) (hN : e ≤ N) : (I N).coeff e = ∫ u, slice (induced V₁ V₂) e (shear u * step v k l N) ∂μ := by
    rw [coeff N e hE]; congr 1; ext u
    refine mul_right_eq_self₀.2 (or_iff_not_imp_right.2 fun ne => hψ.eq_one _ (norm_superSum_le (shear_mem_maximalCompact_iff.2 ?_)))
    exact (grade_shear_bound u N).2.trans (zpow_le_one_of_nonpos₀ (one_lt_q v).le (by rw [grade_of_slice ne]; omega))
  have first (N) : (I N).coeff 0 = μ.real (Metric.closedBall 0 (RamanujanSelberg.q v ^ (-N : ℤ))) * induced V₁ V₂ (step v k l N) := by
    rw [trivial E.zero_le N.zero_le, integral_grade_zero μ (fixed_slice fixed 0) fun _ => grade_of_slice]
    simp [slice, flat]
  obtain ⟨N, lt, d₁, d₂⟩ := ((Filter.eventually_gt_atTop E).and
    ((eventually_dvd_rectangle k (fun i => (Fin.append x y i).val) le_rfl E).and
      (eventually_dvd_rectangle k (fun i => (Fin.append x y i).val) (inv_pos.2 (q_pos v)).le E))).exists
  set r := root v ^ twoRho fun i : Fin (k + l) => if i.val < k then (N : ℤ) else 0 with hr
  have schur : C r * I N = rectangle k N 0 (fun i => (Fin.append x y i).val) * I 0 := eq_of_units fun Z => by
    rw [eval_mul, eval_mul, eval_C, eval_rectangle, value, value, step_zero]
    refine (box (fun g => induced V₁ V₂ g * Z.val ^ grade g) ?_).shintani hψ ((eigen Z).integral fun g =>
      (continuous_integrand hψ (eigen Z).1 g).continuousOn.integrableOn_compact compact) (antitone_step N)
    intro m u₁ u₂ g
    rw [← congrFun (twist Z), induced_mul h₁.1 (h₂.twist Z).1 (hasLevi_levi m), superSum_levi]
    simp only [induced, grade, ← w₁ _ u₁ (leviPart g).1, ← w₂ _ u₂ (leviPart g).2, localModulus, order_mul, order_unipotent u₁,
      order_unipotent u₂, AddChar.map_add_eq_mul, mul_zero, sub_zero, zpow_zero, zero_add]
    ring
  have nonneg {c} (h : c ∈ (finite_orbit' (step v k l N)).toFinset) : 0 ≤ grade c.out := by
    obtain ⟨κ, hκ, κ', hκ', e⟩ := exists_out_eq h
    rw [e, grade_mul_right κ' hκ']; exact (grade_bound N (.inl hκ)).1
  have hall : ∑ c ∈ (finite_orbit' (step v k l N)).toFinset, monomial (grade c.out).toNat (induced V₁ V₂ c.out) =
      C (r * induced V₁ V₂ 1) * rectangle k N (RamanujanSelberg.q v : ℂ)⁻¹ fun i => (Fin.append x y i).val := eq_of_units fun Z => by
    have h := (eigen Z).hecke_one (step v k l N)
    have mac : heckeOperator (RamanujanSelberg.KO v (k + l)) (step v k l N) _ 1 = _ := heckeOperator_sphericalVector (isUniformizer v)
      (Fin.append x fun j => y j * Z) (antitone_step N) (q := RamanujanSelberg.q v) (by rw [← sqrtCard_sq, sqrtCard_eq, root_sq]) 1
    rw [mac, hecke_eq_sum, sphericalVector_one (isUniformizer v), show grade (1 : Local v (k + l)) = 0 by simpa using flat 0, sqrtCard_eq, ← hr] at h
    rw [eval_finsetSum, eval_mul, eval_C, eval_rectangle]
    refine (sum_congr rfl fun c hc => ?_).trans (h.trans (by simp; ring))
    rw [eval_monomial, one_mul, ← zpow_natCast, Int.toNat_of_nonneg (nonneg hc)]
  obtain ⟨κ, d₃⟩ : ∃ κ, X ^ (E + 1) ∣ I N - C κ * rectangle k N (RamanujanSelberg.q v : ℂ)⁻¹ fun i => (Fin.append x y i).val := by
    refine ⟨μ.real (Metric.closedBall 0 (RamanujanSelberg.q v ^ (-N : ℤ))) * (r * induced V₁ V₂ 1), X_pow_dvd_iff.2 fun e he => ?_⟩
    rw [C_mul, mul_assoc, ← hall, coeff_sub, coeff_C_mul, trivial (by omega) (by omega), sub_eq_zero, finsetSum_coeff,
      integral_eq_hecke μ (fixed_slice fixed e) fun g h => by rw [grade_of_slice h]; omega, hecke_eq_sum]
    refine congrArg _ (sum_congr rfl fun c hc => ?_)
    rw [coeff_monomial, one_mul]
    exact if_congr (by have := nonneg hc; omega) rfl rfl
  have ne : (rectangle k N 0 fun i => (Fin.append x y i).val).eval 0 ≠ 0 := left_ne_zero_of_mul (b := (I 0).eval 0) <| by
    rw [← eval_mul, ← schur, ← coeff_zero_eq_eval_zero, coeff_C_mul, first, induced_eq h₁.1 h₂.1 hasLevi_step (one_mem _)]
    exact mul_ne_zero (zpow_ne_zero _ (root_ne_zero v)) (mul_ne_zero (Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos
      (Metric.measure_closedBall_pos μ _ (zpow_pos (q_pos v) _)).ne' measure_closedBall_lt_top.ne).ne')
      (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (root_ne_zero v)) (h₁.central_ne_zero o₁ N)) o₂))
  push_cast at d₁ d₂
  rw [cross_eq (RamanujanSelberg.q v : ℂ)⁻¹] at d₂
  simp only [cross_eq 0, zero_mul, map_zero, sub_zero, prod_const_one] at d₁
  set Q := ∏ i, ∏ j, (1 - C ((RamanujanSelberg.q v : ℂ)⁻¹ * ((y j).val * (x i).val⁻¹)) * X)
  have ne' : ∏ i, ∏ _j : Fin l, (x i).val ≠ 0 := by simp [prod_eq_zero_iff]
  generalize ∏ i, ∏ _j : Fin l, (x i).val = c at *
  generalize cross k 1 (fun i => (Fin.append x y i).val) = P at *
  obtain ⟨D, D', ne, dvd⟩ : ∃ D D' : ℂ, D ≠ 0 ∧ X ^ (E + 1) ∣ C D * I 0 - C D' * Q := by
    refine ⟨_, r * κ * c * (rectangle k N (RamanujanSelberg.q v : ℂ)⁻¹ fun i => (Fin.append x y i).val).eval 0, mul_ne_zero ne ne',
      (((d₃.mul_left (P * C r)).add (d₂.mul_left (C r * C κ))).sub (d₁.mul_left (I 0))).trans (dvd_of_eq ?_)⟩
    simp only [C_mul]
    linear_combination P * schur
  simp only [X_pow_dvd_iff, coeff_sub, coeff_C_mul, sub_eq_zero] at dvd
  have e₀ := dvd 0 E.succ_pos
  have e₁ := dvd E E.lt_succ_self
  rw [first, step_zero, induced_eq h₁.1 h₂.1 (hasLevi_one.mul hasLevi_one) (one_mem _),
    show Q.coeff 0 = 1 by simp [Q, coeff_zero_prod], mul_one D'] at e₀
  rw [coeff 0 E le_rfl, ← e₀, mul_assoc] at e₁
  simpa [localModulus] using mul_left_cancel₀ ne e₁

end FontaineMazurTheory.Automorphy.Eisenstein
