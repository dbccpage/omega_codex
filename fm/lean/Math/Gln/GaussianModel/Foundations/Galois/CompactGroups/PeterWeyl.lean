import Mathlib

noncomputable section
namespace GaussianFoundations.Galois
open MeasureTheory Set Filter Topology InnerProductSpace ComplexConjugate
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (G) in
theorem exists_haar [MeasurableSpace G] [BorelSpace G] : ∃ μ : Measure G, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ :=
  ⟨.haarMeasure ⊤, inferInstance, ⟨Measure.haarMeasure_self⟩⟩

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (L : G →* H →ₗ[ℂ] H)
  (u : ∀ g x y, ⟪L g⁻¹ x, y⟫_ℂ = ⟪x, L g y⟫_ℂ) (c : ∀ v, Continuous (L · v))
include u c

theorem eq_zero_of_orthogonal {v : H} (h : ∀ W : Submodule ℂ H, FiniteDimensional ℂ W → (∀ g, ∀ w ∈ W, L g w ∈ W) → v ∈ Wᗮ) : v = 0 := by
  borelize G
  obtain ⟨μ, _, _⟩ := exists_haar G
  have i : Integrable (fun g => rankOne ℂ (L g v) (L g v)) μ :=
    (Continuous.clm_apply (f := fun g => ContinuousLinearMap.smulRightL ℂ H H (innerSL ℂ (L g v)))
      ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp ((innerSL ℂ).continuous.comp (c v))) (c v)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  let T : H →L[ℂ] H := ∫ g, rankOne ℂ (L g v) (L g v) ∂μ
  have eq (x y) : ⟪x, T y⟫_ℂ = ∫ g, ⟪x, L g v⟫_ℂ * ⟪L g v, y⟫_ℂ ∂μ := by
    rw [ContinuousLinearMap.integral_apply i, ← integral_inner (i.apply_continuousLinearMap y)]
    simp only [inner_right_rankOne_apply]
  have k : IsCompactOperator T := ((compactOperator (.id ℂ) H H).restrictScalars ℝ).convex.integral_mem isClosed_setOfPred_isCompactOperator
    (.of_forall fun g => (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (L g v))).clm_comp (.toSpanSingleton ℂ (L g v))) i
  clear_value T
  have s (x y) : ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by rw [← inner_conj_symm, eq, eq, ← integral_conj]; simp [mul_comm]
  have comm (g y) : T (L g y) = L g (T y) := ext_inner_left ℂ fun x => by
    rw [← u, eq, eq, ← integral_mul_left_eq_self _ g]
    congr with k
    rw [← u g _ y, u g x]; simp [← Module.End.mul_apply, ← map_mul]
  have : T v ∈ (⨆ r, Module.End.eigenspace (T : Module.End ℂ H) r)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro r y m
    rw [← s, show T y = r • y by simpa using m, inner_smul_left]
    rcases eq_or_ne r 0 with rfl | n
    · simp
    rw [h _ (ContinuousLinearMap.finite_dimensional_eigenspace k r n) (by simp +contextual [comm]) y m, mul_zero]
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot k s, Submodule.mem_bot] at this
  have e := eq v v
  simp only [this, inner_zero_right, ← inner_conj_symm (L _ v) v, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] at e
  by_contra n
  exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (f := fun g => ‖⟪v, L g v⟫_ℂ‖ ^ 2) (x := 1)
    ((continuous_const.inner (c v)).norm.pow 2) (.of_compactSpace _) (fun _ => sq_nonneg _) (by simpa)).ne (mod_cast e)

theorem exists_invariant (faithful : ∀ g, (∀ v, L g⁻¹ v = v) → g = 1) {V : Set G} (n : V ∈ 𝓝 1) :
    ∃ W : Submodule ℂ H, (FiniteDimensional ℂ W ∧ ∀ g, W ≤ W.comap (L g)) ∧ ∀ g, (∀ w ∈ W, L g w = w) → g ∈ V := by
  let I := {W : Submodule ℂ H // FiniteDimensional ℂ W ∧ ∀ g, W ≤ W.comap (L g)}
  have : Nonempty I := ⟨⊥, inferInstance, fun _ => bot_le⟩
  obtain ⟨W, h⟩ := (isOpen_interior (s := V)).isClosed_compl.isCompact.elim_directed_cover (fun W : I => ⋃ w ∈ W.1, {g | L g w ≠ w})
    (fun _ => isOpen_biUnion fun w _ => isOpen_ne_fun (c w) continuous_const) (fun g m => by_contra fun h => m <| by
      simp only [mem_iUnion, not_exists] at h
      rwa [faithful g fun v => sub_eq_zero.1 <| eq_zero_of_orthogonal L u c fun W f i => (W.mem_orthogonal' _).2 fun w m => by
        rw [inner_sub_left, u, not_not.1 (h ⟨W, f, i⟩ w m), sub_self], mem_interior_iff_mem_nhds])
    fun ⟨A, _, a⟩ ⟨B, _, b⟩ => ⟨⟨A ⊔ B, inferInstance, fun g => (sup_le_sup (a g) (b g)).trans
      (sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right))⟩,
      biUnion_subset_biUnion_left (le_sup_left (a := A)), biUnion_subset_biUnion_left (le_sup_right (b := B))⟩
  exact ⟨W, W.2, fun g e => interior_subset (by_contra fun n => absurd (h n) (by simpa using e))⟩

end

theorem exists_rep [T2Space G] {V : Set G} (n : V ∈ 𝓝 1) :
    ∃ (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℂ), Continuous ρ ∧ (∀ g, star (ρ g) = ρ g⁻¹) ∧ ∀ g, ρ g = 1 → g ∈ V := by
  borelize G
  obtain ⟨μ, _, _⟩ := exists_haar G
  let l (g : G) := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (measurePreserving_mul_left μ g⁻¹)
  have act (g f) : l g f = DomMulAct.mk g⁻¹ • f := rfl
  let L : G →* Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ := ⟨⟨fun g => (l g).toLinearMap, LinearMap.ext fun f => by simp [act]⟩,
    fun g h => LinearMap.ext fun f => .trans (by change Lp.compMeasurePreserving _ _ f = _; congr 2; ext; simp [mul_assoc])
      (Lp.compMeasurePreserving_comp_apply f (measurePreserving_mul_left μ h⁻¹) (measurePreserving_mul_left μ g⁻¹))⟩
  have u (g x y) : ⟪L g⁻¹ x, y⟫_ℂ = ⟪x, L g y⟫_ℂ := by rw [← (l g).inner_map_map]; simp [L, act]
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have c (v) : Continuous (L · v) := (DomMulAct.continuous_mk.comp (continuous_inv (G := G))).smul (continuous_const (y := v))
  obtain ⟨W, ⟨_, i⟩, h⟩ := exists_invariant L u c (fun g h => by_contra fun n => by
    obtain ⟨f, c : Continuous f, n⟩ := separatesPoints_continuous_of_t35Space n
    let F : C(G, ℂ) := ⟨(f ·), by fun_prop⟩
    have : F.comp (.mulLeft g⁻¹⁻¹) = F := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ (h (F.toLp 2 _ ℂ))
    exact n (by simpa [F] using congr($this 1))) n
  let R := Representation.subrepresentation L W i
  let e := LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ W)
  have k : Continuous fun g => e (R g) := continuous_matrix fun i j => by
    simp only [e, LinearMap.toMatrixOrthonormal_apply_apply]; exact continuous_const.inner ((c _).subtype_mk _)
  clear_value e
  exact ⟨_, ⟨⟨fun g => e (R g), by simp⟩, by simp⟩, k,
    fun g => (map_star e _).symm.trans (congrArg e ((LinearMap.eq_adjoint_iff (R g⁻¹) (R g)).2 fun x y => u g x y).symm),
    fun g k => h g fun w m => congr(($(e.injective (k.trans (map_one e).symm)) ⟨w, m⟩).1)⟩

end GaussianFoundations.Galois
