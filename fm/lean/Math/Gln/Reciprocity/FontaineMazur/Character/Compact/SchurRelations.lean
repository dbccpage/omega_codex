import Gln.Reciprocity.FontaineMazur.Character.Compact.CauchyEquality
import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace FontaineMazurTheory.Character.Compact

variable {K n : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [Fintype n] [DecidableEq n]
  {ρ : K →* Matrix n n ℂ} {S : Subgroup K} {f g : K → ℂ}

theorem continuous_of_trace (span : Submodule.span ℂ (Set.range ρ) = ⊤) (h : Continuous fun k => (ρ k).trace) :
    Continuous ρ := by
  have all {A} (hA : A ∈ Submodule.span ℂ (Set.range ρ)) : Continuous fun k => (A * ρ k).trace := by
    induction hA using Submodule.span_induction with
    | mem _ m => obtain ⟨g, rfl⟩ := m; simpa using h.comp' (f := (g * ·)) (by fun_prop)
    | zero => simpa using continuous_const
    | add _ _ _ _ a b => simp only [add_mul, trace_add]; exact a.add b
    | smul c _ _ a => simp only [smul_mul, trace_smul]; exact a.const_smul c
  exact continuous_matrix fun i j => by simpa [trace_single_mul] using all (A := single j i 1) (by simp [span])

theorem exists_continuous_irreducible (h : IsIrreducibleTrace S f) (hf : Continuous f) :
    ∃ n > 0, ∃ ρ : S →* Matrix (Fin n) (Fin n) ℂ, Continuous ρ ∧ Submodule.span ℂ (Set.range ρ) = ⊤ ∧
      ∀ k : S, f k = (ρ k).trace :=
  let ⟨n, pos, ρ, span, eq⟩ := h.exists_rep
  ⟨n, pos, ρ, continuous_of_trace span ((hf.comp continuous_subtype_val).congr eq), span, eq⟩

theorem exists_continuous (h : IsTrace S f) (hf : Continuous f) :
    ∃ (n : ℕ) (ρ : S →* Matrix (Fin n) (Fin n) ℂ), Continuous ρ ∧ ∀ k : S, f k = (ρ k).trace := by
  obtain ⟨N, χ, hχ, sum⟩ := h.exists_eq_sum
  choose d _ ρ cont _ eq using fun i => exists_continuous_irreducible (hχ i).1 ((hχ i).2.continuous hf)
  let e := Fintype.equivFin (Σ i, Fin (d i))
  refine ⟨_, (reindexAlgEquiv ℂ ℂ e).toMonoidHom.comp ((blockDiagonal'RingHom _ ℂ).toMonoidHom.comp (MonoidHom.pi ρ)),
    (continuous_pi cont).matrix_blockDiagonal'.matrix_reindex e e, fun k => ?_⟩
  refine .trans ?_ (e.symm.sum_comp fun a => blockDiagonal' (fun i => ρ i k) a a).symm
  exact .trans (by simp [sum, eq]) (trace_blockDiagonal' fun i => ρ i k).symm

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

omit [Group K] [IsTopologicalGroup K] [μ.IsMulLeftInvariant] in
theorem map_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (L : Matrix n n ℂ →ₗ[ℂ] E)
    {F : K → Matrix n n ℂ} (hF : Continuous F) : L (∫ k, F k ∂μ) = ∫ k, L (F k) ∂μ :=
  (L.toContinuousLinearMap.integral_comp_comm (integrable hF)).symm

theorem integral_invariant {F : K → Matrix n n ℂ} (hF : Continuous F) {A B : Matrix n n ℂ} (g : K)
    (h : ∀ k, A * F k * B = F (g * k)) : A * (∫ k, F k ∂μ) * B = ∫ k, F k ∂μ := by
  simpa [h, integral_mul_left_eq_self] using map_integral μ (LinearMap.mulLeftRight ℂ (A, B)) hF

include μ in
theorem exists_unitary_rep (hρ : Continuous ρ) : ∃ U : K →* Matrix n n ℂ, Continuous U ∧ (∀ k, U k⁻¹ = (U k)ᴴ) ∧
    ∀ k, (ρ k).trace = (U k).trace := by
  have cont : Continuous fun k => ρ k * (ρ k)ᴴ := hρ.matrix_mul hρ.matrix_conjTranspose
  have pos k : (ρ k * (ρ k)ᴴ).PosDef := (posSemidef_self_mul_conjTranspose _).posDef_iff_isUnit.2
    (((Group.isUnit k).map ρ).mul ((Group.isUnit k).map ρ).star)
  have hB : (∫ k, ρ k * (ρ k)ᴴ ∂μ).PosDef := by
    refine .of_dotProduct_mulVec_pos ?_ fun w hw => ?_
    · simpa [IsHermitian, star_eq_conjTranspose] using
        ((starL' ℝ).integral_comp_comm (μ := μ) fun k => ρ k * (ρ k)ᴴ).symm
    let L : Matrix n n ℂ →ₗ[ℂ] ℂ := ⟨⟨fun A => star w ⬝ᵥ A *ᵥ w, by simp [add_mulVec]⟩, by simp [smul_mulVec]⟩
    have hL := L.continuous_of_finiteDimensional.comp' cont
    have lt k : 0 < L (ρ k * (ρ k)ᴴ) := (pos k).dotProduct_mulVec_pos hw
    change 0 < L _
    rw [map_integral μ L cont, integral_congr_ae (.of_forall fun k => Complex.eq_re_of_ofReal_le (r := 0) (lt k).le),
      integral_complex_ofReal, Complex.zero_lt_real,
      integral_pos_iff_support_of_nonneg (fun k => (lt k).1.le) (integrable (Complex.continuous_re.comp' hL)),
      Function.support_eq_univ fun k => (lt k).1.ne']
    simp
  obtain ⟨_, ⟨C, rfl⟩, eq⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.1 hB.isStrictlyPositive
  let U : K →* Matrix n n ℂ := ⟨⟨fun k => C⁻¹.1 * ρ k * C, by simp⟩, fun a b => by
    simp only [map_mul, mul_assoc, Units.mul_inv_cancel_left]⟩
  refine ⟨U, (continuous_const.matrix_mul hρ).matrix_mul continuous_const,
    fun k => left_inv_eq_right_inv (a := U k) (by simp [← map_mul]) ?_, fun k => (trace_units_conj' C _).symm⟩
  have := integral_invariant μ cont (A := ρ k) (B := (ρ k)ᴴ) k (by simp [mul_assoc])
  rw [eq, star_eq_conjTranspose] at this
  calc U k * (U k)ᴴ = C⁻¹.1 * (ρ k * (C * C.1ᴴ) * (ρ k)ᴴ) * C⁻¹.1ᴴ := by simp [U, mul_assoc]
    _ = 1 := by rw [this, Units.inv_mul_cancel_left, ← conjTranspose_mul, Units.inv_mul, conjTranspose_one]

theorem exists_integral_trace (hρ : Continuous ρ) : ∃ m : ℕ, ∫ k, (ρ k).trace ∂μ = m := by
  have fix g : ρ g * ∫ k, ρ k ∂μ = ∫ k, ρ k ∂μ := by simpa using integral_invariant μ hρ (A := ρ g) (B := 1) g (by simp)
  have idem : IsIdempotentElem (∫ k, ρ k ∂μ) := by
    simpa [fix, IsIdempotentElem] using map_integral μ (LinearMap.mulRight ℂ (∫ k, ρ k ∂μ)) hρ
  exact ⟨_, (map_integral μ (traceLinearMap n ℂ ℂ) hρ).symm.trans ((trace_toLin'_eq _).symm.trans
    (LinearMap.IsIdempotentElem.isProj_range _ (idem.map toLinAlgEquiv')).trace)⟩

theorem schur (hρ : Continuous ρ) (span : Submodule.span ℂ (Set.range ρ) = ⊤) (A B : Matrix n n ℂ) :
    Fintype.card n * ∫ k, (B * (ρ k * A * ρ k⁻¹)).trace ∂μ = B.trace * A.trace := by
  have cont : Continuous fun k => ρ k * A * ρ k⁻¹ := (hρ.matrix_mul continuous_const).matrix_mul (hρ.comp continuous_inv)
  have comm : Submodule.span ℂ (Set.range ρ) ≤ (Subalgebra.centralizer ℂ {∫ k, ρ k * A * ρ k⁻¹ ∂μ}).toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩ _ rfl
    conv_lhs => rw [← integral_invariant μ cont (A := ρ g) (B := ρ g⁻¹) g (by simp [mul_assoc])]
    rw [mul_assoc _ (ρ g⁻¹), ← map_mul]; simp
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single (M := ∫ k, ρ k * A * ρ k⁻¹ ∂μ) fun i j _ =>
    (comm (x := single i j 1) (by simp [span]) _ rfl).symm
  have key (B : Matrix n n ℂ) : ∫ k, (B * (ρ k * A * ρ k⁻¹)).trace ∂μ = c * B.trace := by
    simpa [← hc, ← smul_one_eq_diagonal] using (map_integral μ (traceLinearMap n ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ B) cont).symm
  have one : A.trace = c * Fintype.card n := by simpa [trace_mul_cycle _ A, ← map_mul] using key 1
  rw [key, one]; ring

theorem integral_trace_mul [Nonempty n] (hρ : Continuous ρ) (span : Submodule.span ℂ (Set.range ρ) = ⊤) :
    ∫ k, (ρ k).trace * (ρ k⁻¹).trace ∂μ = 1 := by
  have expand (A B : Matrix n n ℂ) : A.trace * B.trace = ∑ i : n × n, (single i.2 i.1 1 * (A * single i.1 i.2 1 * B)).trace := by
    simp only [← mul_assoc, single_mul_mul_single, trace_single_mul]
    simp [trace, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine mul_left_cancel₀ (a := (Fintype.card n : ℂ)) (by simp) ?_
  simp only [expand (ρ _)]
  rw [integral_finset_sum _ fun i _ => integrable (by fun_prop), Finset.mul_sum]
  have trace (i j : n) : (single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by split_ifs with h <;> simp [h]
  simp [schur μ hρ span, trace, Fintype.sum_prod_type]

variable (hS : IsOpen (S : Set K))
include hS

omit [MeasurableSpace K] [BorelSpace K] in
theorem finiteIndex : S.FiniteIndex :=
  have := S.quotient_finite_of_isOpen hS
  S.finiteIndex_of_finite_quotient

omit [MeasurableSpace K] [BorelSpace K] in
theorem compactSpace : CompactSpace S := isCompact_iff_compactSpace.1 (S.isClosed_of_isOpen hS).isCompact

omit [MeasurableSpace K] [BorelSpace K] [CompactSpace K] in
theorem continuous_res (hf : Continuous f) : Continuous (res S f) :=
  IsClopen.continuous_indicator ⟨S.isClosed_of_isOpen hS, hS⟩ hf

theorem exists_measure : ∃ ν : Measure S, IsProbabilityMeasure ν ∧ ν.IsMulLeftInvariant ∧
    ∀ F : K → ℂ, (∀ k ∉ S, F k = 0) → S.index * ∫ k, F k ∂μ = ∫ k, F k.1 ∂ν := by
  have := finiteIndex hS
  have emb : MeasurableEmbedding S.subtype := .subtype_coe hS.measurableSet
  have := Measure.IsMulLeftInvariant.comap μ emb
  refine ⟨(S.index : ENNReal) • μ.comap S.subtype, ⟨?_⟩, inferInstance, fun F zero => ?_⟩
  · rw [Measure.smul_apply, emb.comap_apply]
    simpa using MeasureTheory.Subgroup.index_mul_measure S hS.measurableSet μ
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) zero, ← integral_subtype_comap hS.measurableSet,
      integral_smul_measure]
    simp; exact .inl rfl

theorem integral_res_const (c : ℂ) : S.index * ∫ k, res S (fun _ => c) k ∂μ = c := by
  obtain ⟨ν, _, _, eq⟩ := exists_measure μ hS
  rw [eq _ fun _ => res_of_notMem]; simp [res_of_mem]

theorem exists_unitary (h : IsTrace S f) (hf : Continuous f) : ∃ (n : ℕ) (U : S →* Matrix (Fin n) (Fin n) ℂ),
    Continuous U ∧ (∀ k, U k⁻¹ = (U k)ᴴ) ∧ ∀ k : S, f k = (U k).trace := by
  have := compactSpace hS
  obtain ⟨n, ρ, hρ, eq⟩ := exists_continuous h hf
  have : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts S)) := ⟨Measure.haarMeasure_self⟩
  exact ⟨n, by simpa only [eq] using exists_unitary_rep (Measure.haarMeasure ⊤) hρ⟩

theorem conj_trace (h : IsTrace S f) (hf : Continuous f) (k : K) : conj (f k) = f k⁻¹ := by
  by_cases hk : k ∈ S
  · obtain ⟨n, U, -, inv, eq⟩ := exists_unitary hS h hf
    exact .trans (by simp [inv, ← eq]) (eq ⟨k, hk⟩⁻¹).symm
  · simp [h.zero, hk]

theorem exists_dot_eq (h : IsTrace S f) (hf : Continuous f) (h' : IsTrace S g) (hg : Continuous g) :
    ∃ m : ℕ, S.index * dot μ f g = m := by
  have := compactSpace hS
  obtain ⟨ν, _, _, eq⟩ := exists_measure μ hS
  obtain ⟨n, ρ, hρ, trace⟩ := exists_continuous (h.mul h'.dual) (by fun_prop)
  rw [dot, eq _ fun k hk => by simp [h.zero k hk]]
  simpa [← trace, conj_trace hS h' hg] using exists_integral_trace ν hρ

theorem dot_irreducible (h : IsIrreducibleTrace S f) (hf : Continuous f) : S.index * dot μ f f = 1 := by
  have := compactSpace hS
  obtain ⟨ν, _, _, eq⟩ := exists_measure μ hS
  obtain ⟨n, pos, ρ, hρ, span, trace⟩ := exists_continuous_irreducible h hf
  have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  rw [dot, eq _ fun k hk => by simp [h.zero k hk]]
  simpa [← trace, conj_trace hS h.isTrace hf] using integral_trace_mul ν hρ span

end FontaineMazurTheory.Character.Compact
