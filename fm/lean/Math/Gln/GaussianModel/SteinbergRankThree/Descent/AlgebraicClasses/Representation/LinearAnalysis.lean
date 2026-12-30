import Gln.GaussianModel.Foundations.Galois.CompactGroups.PeterWeyl

noncomputable section

namespace SteinbergRankThree.Descent.Representation
open GaussianFoundations.Galois MeasureTheory Filter Topology InnerProductSpace Matrix Submodule

theorem exists_eigenvector {ι M : Type*} [AddCommGroup M] [Module ℂ M] (U : ι → Module.End ℂ M) (comm : ∀ i j v, U i (U j v) = U j (U i v))
    (S : Submodule ℂ M) [FiniteDimensional ℂ S] (ne : S ≠ ⊥) (stable : ∀ i, S ≤ S.comap (U i)) : ∃ v ∈ S, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, U i v = c • v := by
  induction h : Module.finrank ℂ S using Nat.strong_induction_on generalizing S with | _ n ih
  by_cases! all : ∀ i, ∃ c, S ≤ (U i).eigenspace c
  · obtain ⟨v, m, z⟩ := S.ne_bot_iff.1 ne
    exact ⟨v, m, z, fun i => (all i).imp fun _ l => Module.End.mem_eigenspace_iff.1 (l m)⟩
  obtain ⟨i, no⟩ := all
  have := nontrivial_iff_ne_bot.2 ne
  obtain ⟨c, e⟩ := Module.End.exists_eigenvalue ((U i).restrict (p := S) (q := S) (stable i))
  obtain ⟨v, e, z⟩ := e.exists_hasEigenvector
  obtain ⟨w, m, k⟩ := ih _ (h ▸ finrank_lt_finrank_of_lt (inf_lt_left.2 (no c))) (S ⊓ (U i).eigenspace c)
    ((Submodule.ne_bot_iff _).2 ⟨v, ⟨v.2, Module.End.mem_eigenspace_iff.2 congr(($(Module.End.mem_eigenspace_iff.1 e)).1)⟩, by simpa using z⟩)
    (fun j v ⟨a, b⟩ => ⟨stable j a, Module.End.mem_eigenspace_iff.2 (by rw [comm, Module.End.mem_eigenspace_iff.1 b, map_smul])⟩) rfl
  exact ⟨w, m.1, k⟩

theorem exists_extension {ι L N : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup N] [NormedSpace ℝ N]
    [CompleteSpace N] {a : ι → N} {b : ι → L} (h : ∃ C, ∀ c, ‖Finsupp.linearCombination ℝ a c‖ ≤ C * ‖Finsupp.linearCombination ℝ b c‖) :
    ∃ T : L →L[ℝ] N, (∀ i, T (b i) = a i) ∧ ∀ x, (∀ i, ⟪b i, x⟫_ℝ = 0) → T x = 0 := by
  let R := LinearMap.range (Finsupp.linearCombination ℝ b)
  let e := inclusion R.le_topologicalClosure ∘ₗ (Finsupp.linearCombination ℝ b).rangeRestrict
  have d : DenseRange e := ((denseRange_inclusion_iff R.le_topologicalClosure).2 le_rfl).comp
    (LinearMap.surjective_rangeRestrict _).denseRange (continuous_inclusion R.le_topologicalClosure)
  refine ⟨(Finsupp.linearCombination ℝ a).extendOfNorm e ∘L R.topologicalClosure.orthogonalProjectionOnto, fun i => ?_, fun x z => ?_⟩
  · rw [show b i = e (.single i 1) by simp [e], ContinuousLinearMap.comp_apply, orthogonalProjectionOnto_mem_subspace_eq_self, LinearMap.extendOfNorm_eq d h]
    simp
  · rw [ContinuousLinearMap.comp_apply, orthogonalProjectionOnto_eq_zero_iff.2, map_zero]
    rw [orthogonal_closure]
    rintro _ ⟨c, rfl⟩
    simp [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left, z]

theorem eq_zero_of_span {ι L N : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup N] [NormedSpace ℝ N]
    {b : ι → L} {T : L →L[ℝ] N} (h : ∀ i, T (b i) = 0) (k : ∀ x, (∀ i, ⟪b i, x⟫_ℝ = 0) → T x = 0) : T = 0 := by
  ext x
  obtain ⟨y, m, z, n, rfl⟩ := T.ker.exists_add_mem_mem_orthogonal x
  rw [map_add, k z fun i => n _ (h i), add_zero]; exact m

theorem exists_coefficients {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {S : Set C(G, ℂ)}
    (stable : ∀ g, ∀ d ∈ S, ∃ c : ℂ, ∃ d' ∈ S, d.comp (.mulLeft g) = c • d') (ne : ∃ d ∈ S, d ≠ 0) :
    ∃ n > 0, ∃ (ρ : G →ₜ* unitaryGroup (Fin n) ℂ) (Φ : (Fin n → ℂ) →ₗ[ℂ] C(G, ℂ) →L[ℂ] ℂ),
      (∀ g u d, Φ ((ρ g).1 *ᵥ u) d = Φ u (d.comp (.mulLeft g))) ∧ ∀ u, (∀ d ∈ S, Φ u d = 0) → u = 0 := by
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
  let j : C(G, ℂ) →L⋆[ℂ] Lp ℂ 2 μ := (ContinuousMap.toLp 2 μ ℂ).comp (starL ℂ).toContinuousLinearMap
  have move (g d) : L g (j d) = j (d.comp (.mulLeft g⁻¹)) := rfl
  have inj : Function.Injective j := (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ).comp star_injective
  have cont (g) : Continuous (L g) := (l g).continuous
  clear_value L j; clear act l
  let V := (span ℂ (j '' S)).topologicalClosure
  have v (g) : V ≤ V.comap (L g) := topologicalClosure_minimal _ (span_le.2 <| by
    rintro _ ⟨d, m, rfl⟩
    obtain ⟨c, d', m', e⟩ := stable g⁻¹ d m
    rw [SetLike.mem_coe, Submodule.mem_comap, move, e, map_smulₛₗ]
    exact le_topologicalClosure _ (smul_mem _ _ (subset_span ⟨_, m', rfl⟩))) ((isClosed_topologicalClosure _).preimage (cont g))
  obtain ⟨W, _, i, le, big⟩ : ∃ W : Submodule ℂ (Lp ℂ 2 μ), FiniteDimensional ℂ W ∧ (∀ g, W ≤ W.comap (L g)) ∧ W ≤ V ∧ W ≠ ⊥ := by
    obtain ⟨d, m, z⟩ := ne
    by_contra! no
    refine z ((map_eq_zero_iff _ inj).1 congr(($(eq_zero_of_orthogonal (Representation.subrepresentation L V v) (fun g x y => u g x y)
      (fun x => (c x).subtype_mk _) (v := ⟨j d, le_topologicalClosure _ (subset_span ⟨_, m, rfl⟩)⟩) fun W _ i => ?_)).1))
    rw [show W = ⊥ from map_injective_of_injective V.injective_subtype ((no _ inferInstance
      (by rintro g _ ⟨w, m, rfl⟩; exact ⟨_, i g w m, rfl⟩) (map_subtype_le ..)).trans (Submodule.map_bot _).symm)]
    simp
  let R := Representation.subrepresentation L W i
  let b := stdOrthonormalBasis ℂ W
  let e := LinearMap.toMatrixOrthonormal b
  have k : Continuous fun g => e (R g) := continuous_matrix fun i j => by
    simp only [e, LinearMap.toMatrixOrthonormal_apply_apply]; exact continuous_const.inner ((c _).subtype_mk _)
  let q := b.toBasis.equivFun.symm
  have eq (T x) : q (e T *ᵥ x) = T (q x) := by
    obtain ⟨x, rfl⟩ := q.symm.surjective x
    rw [q.apply_symm_apply, ← q.eq_symm_apply]; exact LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T x
  clear_value e q
  have s (g) : star (e (R g)) = e (R g⁻¹) := (map_star e _).symm.trans (congrArg e ((LinearMap.eq_adjoint_iff (R g⁻¹) (R g)).2 fun x y => u g x y).symm)
  have := nontrivial_iff_ne_bot.2 big
  refine ⟨_, Module.finrank_pos (R := ℂ) (M := W),
    ⟨.mk' (fun g => ⟨e (R g), mem_unitaryGroup_iff.2 (by rw [s, ← map_mul, ← map_mul]; simp)⟩) (by simp), k.subtype_mk _⟩,
    ((innerSL ℂ).comp j).flip.toLinearMap ∘ₗ W.subtype ∘ₗ q.toLinearMap, fun g x d => ?_, fun x z => ?_⟩
  · show ⟪j d, (q (e (R g) *ᵥ x)).1⟫_ℂ = ⟪j _, (q x).1⟫_ℂ
    rw [eq]; exact (u g _ _).symm.trans (by rw [move, inv_inv]; rfl)
  · have : (q x).1 ∈ Vᗮ := by
      rw [orthogonal_closure]
      exact (isOrtho_span (s := j '' S) (t := {(q x).1})).2 (by rintro _ ⟨d, m, rfl⟩ _ rfl; exact z d m) |>.ge (mem_span_singleton_self _)
    exact q.map_eq_zero_iff.1 (Subtype.ext (inner_self_eq_zero.1 (this _ (le (q x).2))))

end SteinbergRankThree.Descent.Representation
