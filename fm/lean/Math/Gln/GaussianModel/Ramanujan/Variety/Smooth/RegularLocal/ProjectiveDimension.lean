import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocal.Depth
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocal.LocalFlatnessCriterion

namespace RamanujanBound.RegularLocal
open IsLocalRing CategoryTheory RingTheory.Sequence TensorProduct Function Submodule
variable {R K F M : Type} [CommRing R] [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M]
  {f : K →ₗ[R] F} {g : F →ₗ[R] M} {I : Ideal R} {l : List R} {a : R} {n : ℕ} {S : Type} [CommRing S] [Algebra R S]

variable (R M) in
abbrev ProjectiveDimensionAtMost (n : ℕ) : Prop := HasProjectiveDimensionLE (ModuleCat.of R M) n

theorem projectiveDimensionAtMost_zero_iff : ProjectiveDimensionAtMost R M 0 ↔ Module.Projective R M := by
  rw [ProjectiveDimensionAtMost, ← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]

theorem projectiveDimensionAtMost_succ_iff [Module.Projective R F] (i : Injective f) (e : Exact f g) (s : Surjective g) : ProjectiveDimensionAtMost R M (n + 1) ↔ ProjectiveDimensionAtMost R K n :=
  (ModuleCat.shortComplex_shortExact (ModuleCat.shortComplexOfCompEqZero f g e.linearMap_comp_eq_zero) e i s).hasProjectiveDimensionLT_X₃_iff n
    ((IsProjective.iff_projective F).1 ‹_›)

theorem hasProjectiveDimensionLE_of_finite (h : ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M], ProjectiveDimensionAtMost R M n) (M : ModuleCat.{0} R) :
    HasProjectiveDimensionLE M n := by
  refine HasProjectiveDimensionLT.mk fun i hi N e => ?_
  have := N.hasInjectiveDimensionLT_of_quotients (n + 1) fun I =>
    have := h (Shrink.{0} (R ⧸ I))
    HasProjectiveDimensionLT.subsingleton _ (n + 1) _ le_rfl _
  exact e.eq_zero_of_hasInjectiveDimensionLT (n + 1) hi

theorem one_tmul_eq_zero (s : Surjective (algebraMap R S)) {m : M} :
    (1 : S) ⊗ₜ[R] m = 0 ↔ m ∈ RingHom.ker (algebraMap R S) • (⊤ : Submodule R M) := by
  let e := (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) s).symm
  rw [← ((e.toLinearEquiv.rTensor M).trans (quotTensorEquivQuotSMul M _)).map_eq_zero_iff]
  simp only [LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul, AlgEquiv.toLinearEquiv_apply, map_one, quotTensorEquivQuotSMul_mk_one_tmul,
    Submodule.Quotient.mk_eq_zero]
  rfl

theorem baseChange_injective (s : Surjective (algebraMap R S)) (e : RingHom.ker (algebraMap R S) = I)
    (h : ∀ k, f k ∈ I • (⊤ : Submodule R F) → k ∈ I • (⊤ : Submodule R K)) : Injective (f.baseChange S) := by
  refine (injective_iff_map_eq_zero _).2 fun t => ?_
  obtain ⟨k, rfl⟩ := TensorProduct.mk_surjective R K S s t
  simpa [one_tmul_eq_zero s, e] using h k

theorem mem_sup_smul {m : M} : m ∈ (I ⊔ .span {a}) • (⊤ : Submodule R M) ↔ ∃ v, m - a • v ∈ I • (⊤ : Submodule R M) := by
  simp only [sup_smul, ideal_span_singleton_smul, mem_sup, mem_smul_pointwise_iff_exists]
  exact ⟨by rintro ⟨u, h, _, ⟨v, -, rfl⟩, rfl⟩; exact ⟨v, by simpa⟩, fun ⟨v, h⟩ => ⟨_, h, _, ⟨v, trivial, rfl⟩, by simp⟩⟩

section
variable (i : Injective f) (e : Exact f g) (s : Surjective g)
include i e s

theorem mem_smul_of_exact (h : IsWeaklyRegular M l) (k : K) (m : f k ∈ Ideal.ofList l • (⊤ : Submodule R F)) :
    k ∈ Ideal.ofList l • (⊤ : Submodule R K) := by
  have := map_first_exact_on_four_term_right_exact_of_isSMulRegular_last (f₁ := (0 : K →ₗ[R] K))
    ((LinearMap.exact_zero_iff_injective K f).2 i) e s h
  obtain ⟨z, hz⟩ := (this (Submodule.Quotient.mk k)).1 (by simpa using m)
  exact (Submodule.Quotient.mk_eq_zero _).1 (by simpa using hz.symm)

theorem isWeaklyRegular_kernel (h : IsWeaklyRegular M l) (r : IsWeaklyRegular F (l ++ [a])) : IsWeaklyRegular K (l ++ [a]) := by
  have last {l a} (h : IsWeaklyRegular M l) (r : IsWeaklyRegular F (l ++ [a])) (q : IsWeaklyRegular K l) : IsWeaklyRegular (R := R) K (l ++ [a]) :=
    isWeaklyRegular_snoc.2 ⟨q, fun k hk => mem_smul_of_exact i e s h k <| (isWeaklyRegular_snoc.1 r).2 _ <| by
      simpa using smul_top_le_comap_smul_top _ f hk⟩
  induction l using List.reverseRecOn generalizing a with
  | nil => exact last h r (.nil ..)
  | append_singleton l b ih => exact last h r (ih (isWeaklyRegular_snoc.1 h).1 (isWeaklyRegular_snoc.1 r).1)

end

theorem isWeaklyRegular_of_flat [Module.Flat R F] (h : IsWeaklyRegular R l) : IsWeaklyRegular F l :=
  ((TensorProduct.lid R F).isWeaklyRegular_congr l).1 h.isWeaklyRegular_rTensor

variable (R M) in
theorem exists_syzygy : ∃ (K F : Type) (_ : AddCommGroup K) (_ : Module R K) (_ : AddCommGroup F) (_ : Module R F) (_ : Module.Projective R F)
    (f : K →ₗ[R] F) (g : F →ₗ[R] M), Injective f ∧ Exact f g ∧ Surjective g :=
  let g := Finsupp.linearCombination R (id : M → M)
  ⟨g.ker, M →₀ R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, g.ker.subtype, g, g.ker.subtype_injective,
    LinearMap.exact_subtype_ker_map g, Finsupp.linearCombination_id_surjective R M⟩

theorem baseChange_succ [Module.Projective R F] (i : Injective (f.baseChange S)) (e : Exact f g) (s : Surjective g) :
    ProjectiveDimensionAtMost S (S ⊗[R] M) (n + 1) ↔ ProjectiveDimensionAtMost S (S ⊗[R] K) n := projectiveDimensionAtMost_succ_iff (g := g.baseChange S) i (lTensor_exact S e s :) (g.lTensor_surjective S s)

variable (S) in
theorem ProjectiveDimensionAtMost.baseChange [Module.Flat R S] (h : ProjectiveDimensionAtMost R M n) : ProjectiveDimensionAtMost S (S ⊗[R] M) n := by
  induction n generalizing M with
  | zero => rw [projectiveDimensionAtMost_zero_iff] at h ⊢; infer_instance
  | succ n ih =>
    obtain ⟨K, F, _, _, _, _, _, f, g, i, e, s⟩ := exists_syzygy R M
    exact (baseChange_succ (S := S) (Module.Flat.lTensor_preserves_injective_linearMap (M := S) f i) e s).2 (ih ((projectiveDimensionAtMost_succ_iff i e s).1 h))

theorem ProjectiveDimensionAtMost.quotient (h : ProjectiveDimensionAtMost R M n) (r : IsSMulRegular R a) (r' : IsSMulRegular M a) : ProjectiveDimensionAtMost (R ⧸ Ideal.span {a}) ((R ⧸ Ideal.span {a}) ⊗[R] M) n := by
  induction n generalizing M with
  | zero => rw [projectiveDimensionAtMost_zero_iff] at h ⊢; infer_instance
  | succ n ih =>
    obtain ⟨K, F, _, _, _, _, _, f, g, i, e, s⟩ := exists_syzygy R M
    refine (baseChange_succ ?_ e s).2
      (ih ((projectiveDimensionAtMost_succ_iff i e s).1 h) (.of_injective f i (Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.1 r))))
    exact baseChange_injective Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans (Ideal.ofList_singleton a).symm)
      (mem_smul_of_exact i e s ((isWeaklyRegular_singleton_iff ..).2 r'))

variable [IsLocalRing R]

theorem free_of_isWeaklyRegular [Module.FinitePresentation R M] (e : .ofList l = maximalIdeal R) (h : IsWeaklyRegular M l) : Module.Free R M :=
  Module.free_of_maximalIdeal_rTensor_injective ((LinearMap.lTensor_inj_iff_rTensor_inj ..).1 (TorFree.injective (e ▸ torFree_ofList h)))

variable [IsNoetherianRing R] [Module.Finite R M]

theorem projectiveDimensionAtMost_of_isWeaklyRegular {t : List R} (r : IsWeaklyRegular R (l ++ t)) (e : .ofList (l ++ t) = maximalIdeal R) (h : IsWeaklyRegular M l) :
    ProjectiveDimensionAtMost R M t.length := by
  induction t generalizing l M with
  | nil =>
    have := Module.finitePresentation_of_finite R M
    have := free_of_isWeaklyRegular (by simpa using e) h
    exact projectiveDimensionAtMost_zero_iff.2 inferInstance
  | cons a t ih =>
    obtain ⟨n, g, s⟩ := Module.Finite.exists_fin' R M
    have x := LinearMap.exact_subtype_ker_map g
    rw [List.append_cons] at r e
    exact (projectiveDimensionAtMost_succ_iff g.ker.subtype_injective x s).2 <| ih r e <|
      isWeaklyRegular_kernel g.ker.subtype_injective x s h (isWeaklyRegular_of_flat ((isWeaklyRegular_append_iff ..).1 r).1)

theorem ProjectiveDimensionAtMost.free (h : ProjectiveDimensionAtMost R M n) {z : R} (z0 : z ≠ 0) (hz : ∀ a ∈ maximalIdeal R, z * a = 0) : Module.Free R M := by
  induction n generalizing M with
  | zero => have := projectiveDimensionAtMost_zero_iff.1 h; exact Module.free_of_flat_of_isLocalRing
  | succ n ih =>
    obtain ⟨r, g, s⟩ := Module.Finite.exists_fin' R M
    have x := LinearMap.exact_subtype_ker_map g
    have := ih ((projectiveDimensionAtMost_succ_iff g.ker.subtype_injective x s).1 h)
    refine Module.free_of_lTensor_residueField_injective _ g s x (baseChange_injective residue_surjective ker_residue fun k hk => ?_)
    have k0 : z • k = 0 := g.ker.subtype_injective <| by
      rw [map_smul, map_zero]
      exact smul_induction_on hk (fun a ha v _ => by rw [smul_smul, hz a ha, zero_smul]) fun _ _ p q => by rw [smul_add, p, q, add_zero]
    let b := Module.Free.chooseBasis R g.ker
    rw [← b.sum_repr k]
    exact sum_mem fun i _ => smul_mem_smul (fun u => z0 (u.mul_left_eq_zero.1 (by simpa using congrArg (b.repr · i) k0))) trivial

omit [IsNoetherianRing R] in
theorem ProjectiveDimensionAtMost.residue (h : ProjectiveDimensionAtMost R (R ⧸ maximalIdeal R) (n + 1)) (r : IsSMulRegular R a) (m : a ∈ maximalIdeal R) (m2 : a ∉ maximalIdeal R ^ 2)
    [IsLocalRing (R ⧸ Ideal.span {a})] : ProjectiveDimensionAtMost (R ⧸ Ideal.span {a}) ((R ⧸ Ideal.span {a}) ⧸ maximalIdeal (R ⧸ Ideal.span {a})) n := by
  let S := R ⧸ Ideal.span {a}
  have := ((projectiveDimensionAtMost_succ_iff (maximalIdeal R).subtype_injective (LinearMap.exact_subtype_mkQ _) (mkQ_surjective _)).1 h).quotient r (r.submodule _ _)
  have e : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S := map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (ResidueField R) (x := (maximalIdeal R).toCotangent ⟨a, m⟩)
    (mt (Ideal.toCotangent_eq_zero ..).1 m2)
  let ψ : ResidueField R →ₐ[R] S ⧸ maximalIdeal S := Ideal.quotientMapₐ _ (Algebra.ofId R S) (Ideal.map_le_iff_le_comap.1 e.le)
  let p : S ⊗[R] maximalIdeal R →ₗ[S] S ⧸ maximalIdeal S := (ψ.toLinearMap ∘ₗ φ.restrictScalars R ∘ₗ (maximalIdeal R).toCotangent).liftBaseChange S
  let i : S ⧸ maximalIdeal S →ₗ[S] S ⊗[R] maximalIdeal R := liftQ _ (LinearMap.toSpanSingleton S _ (1 ⊗ₜ ⟨a, m⟩)) <|
    e.ge.trans <| Ideal.map_le_iff_le_comap.2 fun b hb => by
      change algebraMap R S b • (1 : S) ⊗ₜ[R] (⟨a, m⟩ : maximalIdeal R) = 0
      rw [algebraMap_smul, ← tmul_smul, one_tmul_eq_zero Ideal.Quotient.mk_surjective,
        show b • (⟨a, m⟩ : maximalIdeal R) = a • ⟨b, hb⟩ from Subtype.ext (mul_comm ..)]
      exact smul_mem_smul (Ideal.Quotient.mk_singleton_self a) trivial
  have hp : p (1 ⊗ₜ ⟨a, m⟩) = 1 := by simp [p, hφ]
  refine Retract.hasProjectiveDimensionLT (Y := ModuleCat.of S (S ⊗[R] maximalIdeal R))
    ⟨ModuleCat.ofHom i, ModuleCat.ofHom p, ModuleCat.hom_ext (linearMap_qext _ (LinearMap.ext_ring ?_))⟩ _
  exact (congrArg p (one_smul S _)).trans hp

end RamanujanBound.RegularLocal
