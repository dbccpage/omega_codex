import Gln.PCurvature.GrothendieckKatz.Cover.Simple

noncomputable section

open scoped TensorProduct

namespace GrothendieckKatz

namespace Etale

section Module

variable (S M : Type) [CommRing S] [AddCommGroup M] [Module S M]

def projectivityIdeal : Ideal S :=
  (LinearMap.range (dualTensorHom S M M)).comap (LinearMap.toSpanSingleton S (M →ₗ[S] M) 1)

variable {S M} in
theorem mem_projectivityIdeal {a : S} :
    a ∈ projectivityIdeal S M ↔ ∃ t, ∀ x, dualTensorHom S M M t x = a • x :=
  exists_congr fun _ => LinearMap.ext_iff

variable [IsDomain S]

theorem exists_free_isTorsion_quotient :
    ∃ N : Submodule S M, Module.Free S N ∧ Module.IsTorsion S (M ⧸ N) := by
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn S (id : M → M)
  refine ⟨Submodule.span S (id '' s), ?_, fun y => ?_⟩
  · rw [Set.image_eq_range]
    exact .of_basis (Module.Basis.span hs)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  by_cases hx : x ∈ s
  · refine ⟨1, ?_⟩
    rw [one_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  · obtain ⟨a, ha, hax⟩ := hmax x hx
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, (Submodule.Quotient.mk_eq_zero _).2 hax⟩

variable [Module.Finite S M]

variable {S M} in
theorem exists_ne_zero_smul_eq_zero (h : Module.IsTorsion S M) :
    ∃ a : S, a ≠ 0 ∧ ∀ x : M, a • x = 0 := by
  obtain ⟨a, ha, h0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors h
  exact ⟨a, nonZeroDivisors.ne_zero h0, fun x => Submodule.mem_annihilator.1 ha x trivial⟩

theorem projectivityIdeal_ne_bot [IsNoetherianRing S] : projectivityIdeal S M ≠ ⊥ := by
  obtain ⟨N, _, hN⟩ := exists_free_isTorsion_quotient S M
  obtain ⟨a, h0, ha⟩ := exists_ne_zero_smul_eq_zero hN
  obtain ⟨g, hg⟩ : ∃ g : M →ₗ[S] N, ∀ x, N.subtype (g x) = a • x :=
    ⟨(LinearMap.lsmul S M a).codRestrict N fun x =>
      (Submodule.Quotient.mk_eq_zero N).1 (ha (N.mkQ x)), fun _ => rfl⟩
  have b := Module.Free.chooseBasis S N
  refine (Submodule.ne_bot_iff _).2
    ⟨a, mem_projectivityIdeal.2 ⟨∑ i, (b.coord i ∘ₗ g) ⊗ₜ[S] (b i : M), fun x => ?_⟩, h0⟩
  rw [← hg, ← b.sum_repr (g x), map_sum, map_sum]
  simp

end Module

variable {k S T : Type} [Field k] [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
  [Algebra S T] {D : Derivation k S S} {D' : Derivation k T T}

theorem leibniz_smul (h : Extends D D') (a : S) (x : T) : D' (a • x) = a • D' x + D a • x := by
  rw [Algebra.smul_def, Derivation.leibniz, h a, smul_eq_mul, smul_eq_mul, Algebra.smul_def,
    Algebra.smul_def, mul_comm x]

@[simps]
def dualDerivative (h : Extends D D') (f : Module.Dual S T) : T →ₗ[S] S where
  toFun x := D (f x) - f (D' x)
  map_add' x y := by
    simp only [map_add]
    ring
  map_smul' a x := by
    simp only [leibniz_smul h, map_add, f.map_smul, smul_eq_mul, Derivation.leibniz,
      RingHom.id_apply]
    ring

theorem exists_dualTensorHom_eq_commutator (h : Extends D D') (t : Module.Dual S T ⊗[S] T) :
    ∃ t', ∀ x, dualTensorHom S T T t' x =
      D' (dualTensorHom S T T t x) - dualTensorHom S T T t (D' x) := by
  induction t with
  | tmul f y =>
    refine ⟨dualDerivative h f ⊗ₜ y + f ⊗ₜ D' y, fun x => ?_⟩
    simp only [map_add, LinearMap.add_apply, dualTensorHom_apply, dualDerivative_apply,
      leibniz_smul h, sub_smul]
    abel
  | add t u ht hu =>
    obtain ⟨t', ht⟩ := ht
    obtain ⟨u', hu⟩ := hu
    refine ⟨t' + u', fun x => ?_⟩
    simp only [map_add, LinearMap.add_apply, ht, hu]
    abel

theorem derivation_mem_projectivityIdeal (h : Extends D D') {a : S}
    (ha : a ∈ projectivityIdeal S T) : D a ∈ projectivityIdeal S T := by
  obtain ⟨t, ht⟩ := mem_projectivityIdeal.1 ha
  obtain ⟨t', ht'⟩ := exists_dualTensorHom_eq_commutator h t
  exact mem_projectivityIdeal.2
    ⟨t', fun x => by rw [ht', ht, ht, leibniz_smul h, add_sub_cancel_left]⟩

variable (S D') in
def lieDerivative : (T →₀ T) →+ Ω[T⁄S] :=
  Finsupp.liftAddHom fun x => AddMonoidHom.mk'
    (fun a => D' a • KaehlerDifferential.D S T x + a • KaehlerDifferential.D S T (D' x))
    fun a b => by rw [map_add, add_smul, add_smul, add_add_add_comm]

@[simp]
theorem lieDerivative_single (x a : T) : lieDerivative S D' (.single x a) =
    D' a • KaehlerDifferential.D S T x + a • KaehlerDifferential.D S T (D' x) :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem lieDerivative_smul (a : T) (f : T →₀ T) : lieDerivative S D' (a • f) =
    a • lieDerivative S D' f +
      D' a • Finsupp.linearCombination T (KaehlerDifferential.D S T) f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [smul_add, map_add, hf, hg]
    abel
  | single x b =>
    simp only [Finsupp.smul_single, smul_eq_mul, lieDerivative_single, Derivation.leibniz,
      Finsupp.linearCombination_single]
    module

theorem lieDerivative_eq_zero (h : Extends D D') {f : T →₀ T}
    (hf : f ∈ KaehlerDifferential.kerTotal S T) : lieDerivative S D' f = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain (⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩) | ⟨a, rfl⟩ := hf
    · simp
    · simp only [map_sub, map_add, lieDerivative_single, Derivation.leibniz, smul_eq_mul,
        Derivation.map_one_eq_zero]
      module
    · simp [h a]
  | zero => exact map_zero _
  | add f g _ _ hf hg => rw [map_add, hf, hg, add_zero]
  | smul a f hf ih =>
    rw [lieDerivative_smul, ih, LinearMap.mem_ker.1 ((KaehlerDifferential.kerTotal_eq S T).ge hf),
      smul_zero, smul_zero, add_zero]

theorem derivation_mem_annihilator (h : Extends D D') {a : T}
    (ha : a ∈ Module.annihilator T Ω[T⁄S]) : D' a ∈ Module.annihilator T Ω[T⁄S] := by
  rw [Module.mem_annihilator] at ha
  rw [← Submodule.annihilator_top, ← KaehlerDifferential.span_range_derivation,
    Submodule.mem_annihilator_span]
  rintro ⟨_, x, rfl⟩
  have hx : Finsupp.single x a ∈ KaehlerDifferential.kerTotal S T := by
    rw [← KaehlerDifferential.kerTotal_eq, LinearMap.mem_ker, Finsupp.linearCombination_single, ha]
  simpa only [lieDerivative_single, ha, add_zero] using lieDerivative_eq_zero h hx

variable [IsDomain S] [Module.Finite S T]

theorem projective_of_derivations_extend [CharZero k] [Algebra.Smooth k S]
    (h : ∀ D : Derivation k S S, ∃ D' : Derivation k T T, Extends D D') :
    Module.Projective S T := by
  have := Algebra.FiniteType.isNoetherianRing k S
  have htop := eq_top_of_derivation_stable k (projectivityIdeal_ne_bot S T) fun D _ =>
    derivation_mem_projectivityIdeal (h D).choose_spec
  obtain ⟨t, ht⟩ := mem_projectivityIdeal.1 ((Ideal.eq_top_iff_one _).1 htop)
  exact .of_one_mem_range_dualTensorHom ⟨t, LinearMap.ext fun x => (ht x).trans (one_smul S x)⟩

variable [IsDomain T] [FaithfulSMul S T]

variable (S T) in
theorem isTorsion_kaehlerDifferential [CharZero S] : Module.IsTorsion T Ω[T⁄S] := by
  suffices h : ⊤ ≤ Submodule.torsion T Ω[T⁄S] from fun _ => h trivial
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨Q, h0, h1⟩ := exists_simple_root (FaithfulSMul.algebraMap_injective S T)
    (IsIntegral.of_finite S x).isAlgebraic
  refine ⟨⟨_, mem_nonZeroDivisors_of_ne_zero h1⟩, ?_⟩
  rw [Submonoid.mk_smul, ← Derivation.map_aeval, h0, map_zero]

theorem formallyUnramified_of_derivations_extend [CharZero k] [Algebra.Smooth k S]
    (h : ∀ D : Derivation k S S, ∃ D' : Derivation k T T, Extends D D') :
    Algebra.FormallyUnramified S T := by
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  obtain ⟨b, h0, hb⟩ := exists_ne_zero_smul_eq_zero (isTorsion_kaehlerDifferential S T)
  have hne : (Module.annihilator T Ω[T⁄S]).comap (algebraMap S T) ≠ ⊥ :=
    Ideal.under_ne_bot_of_integral_mem h0 (Module.mem_annihilator.2 hb) (.of_finite S b)
  have htop := eq_top_of_derivation_stable k hne fun D a ha => by
    obtain ⟨D', hD⟩ := h D
    rw [Ideal.mem_comap, ← hD a]
    exact derivation_mem_annihilator hD ha
  exact ⟨Module.annihilator_eq_top_iff.1 (Ideal.comap_eq_top_iff.1 htop)⟩

end Etale

theorem etale_of_derivations_extend (k : Type) {S T : Type} [Field k] [CharZero k] [CommRing S]
    [IsDomain S] [Algebra k S] [Algebra.Smooth k S] [CommRing T] [IsDomain T] [Algebra k T]
    [Algebra S T] [IsScalarTower k S T] [FaithfulSMul S T] [Module.Finite S T]
    (h : ∀ D : Derivation k S S, ∃ D' : Derivation k T T, Extends D D') : Algebra.Etale S T := by
  have := Algebra.FiniteType.isNoetherianRing k S
  have : Algebra.FinitePresentation S T := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have := Etale.projective_of_derivations_extend h
  have := Etale.formallyUnramified_of_derivations_extend h
  exact .of_formallyUnramified_of_flat

end GrothendieckKatz
