import Gln.Reciprocity.RegularWeight.Families.WeightFlag.PieceWeights
import Gln.Reciprocity.RegularWeight.Families.Distributions.WeightedDivisibility
import Gln.Reciprocity.RegularWeight.Families.WeightFlag.MonomialSpan
import Gln.Reciprocity.RegularWeight.Families.Classicality.ZeroFormQuotient
import Gln.Reciprocity.RegularWeight.Families.Distributions.AdicSums
import Gln.Reciprocity.RegularWeight.Families.Distributions.TorsionCokernel
import Gln.Reciprocity.RegularWeight.Families.Classicality.DoubleCosetTorsion
import Gln.Reciprocity.RegularWeight.Families.Classicality.AnnihilatorChain
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMaps
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.Filtration
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

namespace PointExtensionRestriction

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)

def subsetEmbeddingInclusion (e : S) : (Finset.univ : Finset L.Emb) := ⟨e.1, Finset.mem_univ _⟩

@[simp] theorem coe_subsetEmbeddingInclusion (e : S) : (subsetEmbeddingInclusion L S e : L.Emb) = e.1 := rfl

theorem subsetEmbeddingInclusion_injective : Function.Injective (subsetEmbeddingInclusion L S) := by
  intro a b h
  have := congrArg Subtype.val h
  simp only [coe_subsetEmbeddingInclusion] at this
  exact Subtype.ext this

theorem notMem_of_notMem_range_subsetEmbeddingInclusion {e : (Finset.univ : Finset L.Emb)} (h : e ∉ Set.range (subsetEmbeddingInclusion L S)) : e.1 ∉ S :=
  fun he => h ⟨⟨e.1, he⟩, rfl⟩

theorem weightOffSubset_compl_of_mem (i : L.Emb → Fin L.m → ℤ) {e : L.Emb} (he : e ∈ S) : offD L Sᶜ i e = i e := by
  simp [offD, he]

theorem weightOffSubset_compl_of_notMem (i : L.Emb → Fin L.m → ℤ) {e : L.Emb} (he : e ∉ S) : offD L Sᶜ i e = 0 := by
  simp [offD, he]

theorem twistedWeight_restrictPoint (B : Type) [CommRing B] [Algebra O B] (lam i : L.Emb → Fin L.m → ℤ) (γ : L.IntegralMatrix₂)
    (p : Pt L s Finset.univ) :
    twW L s Finset.univ B (offD L Sᶜ lam) (offD L Sᶜ i) γ p =
      twW L s S B lam i γ (resP L s Finset.univ (Finset.subset_univ S) p) := by
  unfold twW kapPow
  congr 1
  · simp only [MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod]
    symm
    refine Fintype.prod_of_injective (fun q : S × Fin L.m => (subsetEmbeddingInclusion L S q.1, q.2)) ?_ _ _ ?_ ?_
    · intro a b h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (subsetEmbeddingInclusion_injective L S h.1) h.2
    · rintro ⟨e, k⟩ hq
      have he : e.1 ∉ S := fun he => hq ⟨(⟨e.1, he⟩, k), rfl⟩
      simp [weightOffSubset_compl_of_notMem L S _ he]
    · rintro ⟨e, k⟩
      have he : (e : L.Emb) ∈ S := e.2
      simp only [coe_subsetEmbeddingInclusion, weightOffSubset_compl_of_mem L S _ he]
      rfl
  · symm
    refine Fintype.prod_of_injective (subsetEmbeddingInclusion L S) (subsetEmbeddingInclusion_injective L S) _ _ ?_ ?_
    · intro e he
      simp [weightOffSubset_compl_of_notMem L S _ (notMem_of_notMem_range_subsetEmbeddingInclusion L S he)]
    · intro e
      have he : (e : L.Emb) ∈ S := e.2
      simp only [coe_subsetEmbeddingInclusion, weightOffSubset_compl_of_mem L S _ he]
      rfl

def subsetVariableInclusion : PositiveRootVariables L S ↪ PositiveRootVariables L Finset.univ :=
  ⟨fun v => (subsetEmbeddingInclusion L S v.1, v.2), fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (subsetEmbeddingInclusion_injective L S h.1) h.2⟩

def subsetMonomialInclusion (j : CosetMonomialIndex L s S) : CosetMonomialIndex L s Finset.univ := (j.1, Finsupp.embDomain (subsetVariableInclusion L S) j.2)

theorem subsetMonomialInclusion_injective : Function.Injective (subsetMonomialInclusion L s S) := by
  intro a b h
  simp only [subsetMonomialInclusion, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Finsupp.embDomain_injective _ h.2)

theorem evm_embJ_eq_evm_resP (B : Type) [CommRing B] [Algebra O B] (j : CosetMonomialIndex L s S) (p : Pt L s Finset.univ) :
    cosetMonomialValue L s Finset.univ B (subsetMonomialInclusion L s S j) p = cosetMonomialValue L s S B j (resP L s Finset.univ (Finset.subset_univ S) p) := by
  unfold cosetMonomialValue subsetMonomialInclusion
  simp only
  split_ifs with h1 h2 h2
  · rw [Finsupp.prod_embDomain]
    rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

theorem dgm_univ_embJ (j : CosetMonomialIndex L s S) : monomialWeightedDegree₂ L s Finset.univ (subsetMonomialInclusion L s S j) = monomialWeightedDegree₂ L s S j := by
  unfold monomialWeightedDegree₂ subsetMonomialInclusion
  exact WeightDivisibleRename.wdeg_embDomain _ _ _

def IsSupportedOnSubsetVariables (l : CosetMonomialIndex L s Finset.univ) : Prop := ∀ v : PositiveRootVariables L Finset.univ, v.1.1 ∈ Sᶜ → l.2 v = 0

theorem isSupportedOnSubsetVariables_inclusion (j : CosetMonomialIndex L s S) : IsSupportedOnSubsetVariables L s S (subsetMonomialInclusion L s S j) := by
  intro v hv
  by_cases h : v ∈ Set.range (subsetVariableInclusion L S)
  · obtain ⟨w, rfl⟩ := h
    exact absurd w.1.2 (Finset.mem_compl.1 hv)
  · exact Finsupp.embDomain_of_notMem_range _ _ _ h

theorem exists_subsetMonomialInclusion_eq {l : CosetMonomialIndex L s Finset.univ} (h : IsSupportedOnSubsetVariables L s S l) : ∃ j, subsetMonomialInclusion L s S j = l := by
  refine ⟨(l.1, Finsupp.comapDomain (subsetVariableInclusion L S) l.2 (subsetVariableInclusion L S).injective.injOn), Prod.ext rfl ?_⟩
  refine Finsupp.embDomain_comapDomain fun v hv => ?_
  have hS : v.1.1 ∈ S := by
    by_contra hn
    exact (Finsupp.mem_support_iff.1 hv) (h v (Finset.mem_compl.2 hn))
  exact ⟨(⟨v.1.1, hS⟩, v.2), rfl⟩
end
end PointExtensionRestriction
end PhiModuleTheory.O

end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

namespace PointExtensionRestriction

section
variable {B : Type} [CommRing B] {I : Ideal B} {Y Z : Type}

theorem isLimSum_pull {g : Z → B} {h : Y → B} {L : B} (hg : IsLimSum I g L) {ι : Y → Z}
    (hι : Function.Injective ι) (hgh : ∀ y, g (ι y) = h y) (h0 : ∀ z, z ∉ Set.range ι → g z = 0) :
    IsLimSum I h L := by
  classical
  intro k
  obtain ⟨T, hT, hTL⟩ := hg k
  refine ⟨T.preimage ι hι.injOn, fun y hy => ?_, ?_⟩
  · rw [← hgh]
    exact hT _ fun h' => hy (Finset.mem_preimage.2 h')
  · have e : ∑ y ∈ T.preimage ι hι.injOn, h y = ∑ z ∈ T, g z := by
      rw [← Finset.sum_preimage ι T hι.injOn g fun z _ hz => h0 z hz]
      exact Finset.sum_congr rfl fun y _ => (hgh y).symm
    rw [e]
    exact hTL

theorem isNull_pull {g : Z → B} (hg : IsNull I g) {ι : Y → Z} (hι : Function.Injective ι) :
    IsNull I (fun y => g (ι y)) := fun k => (hg k).preimage hι.injOn

theorem finsetMinor_nil {R ι : Type} [CommRing R] [LinearOrder ι] (a : ι → ι → R) : finsetMinor a ∅ ∅ = 1 := by
  unfold finsetMinor
  rw [dif_pos rfl]
  have : IsEmpty (Fin (∅ : Finset ι).card) := by rw [Finset.card_empty]; infer_instance
  exact Matrix.det_isEmpty

end

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)

def emptyComplementSubset : VariableSubsetsOfCard L Finset.univ Sᶜ 0 := ⟨∅, Finset.card_empty, fun v hv => absurd hv (Finset.notMem_empty v)⟩

theorem emptyComplementSubset_val : (emptyComplementSubset L S : Finset (PositiveRootVariables L Finset.univ)) = ∅ := rfl

def zeroFormIndexOffSubset {β : Type} (jb : CosetMonomialIndex L s S × β) : FxD L s Finset.univ Sᶜ (β × Unit) 0 :=
  (subsetMonomialInclusion L s S jb.1, ((jb.2, ()), emptyComplementSubset L S))

theorem zeroFormIndexOffSubset_inj {β : Type} : Function.Injective (zeroFormIndexOffSubset L s S (β := β)) := by
  intro a b h
  simp only [zeroFormIndexOffSubset, Prod.mk.injEq] at h
  exact Prod.ext (subsetMonomialInclusion_injective L s S h.1) h.2.1.1

end

end PointExtensionRestriction
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

namespace PointExtensionRestriction

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  [LinearOrder (PositiveRootVariables L Finset.univ)] [Fintype (PositiveRootVariables L Finset.univ)] {A : Type} [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) {B : Type} [CommRing B] [IsDomain B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] {β : Type} [Fintype β] [DecidableEq β]

theorem kerEq (hR : PartialFormKernelRepresents) (hFK : FormKerD) (hh : Hyp L s) (hinj : Function.Injective (algebraMap O B))
    {ϖO : O} (hϖO : algebraMap O B ϖO = algebraMap A B ϖ) (hdiv : ∀ e, ϖO ∣ L.τ e L.ϖp)
    (Rβ : L.IntegralMatrix₂ → Matrix β β B)
    (g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L Finset.univ))
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L Finset.univ → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L Finset.univ)))
    (lam i : L.Emb → Fin L.m → ℤ)
    (hF : PartialFormHypotheses L s Finset.univ Sᶜ ϖ 𝔪 (kron Rβ fun _ => (1 : Matrix Unit Unit B)) g ch)
    (hgv : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ p : Pt L s Finset.univ, evP L s Finset.univ ϖ (g γ p.1) p =
      twW L s Finset.univ B (offD L Sᶜ lam) (offD L Sᶜ i) γ p)
    (KP : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B)
    (hKP : Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) KP)
    (hRP : ∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1)
      (fun p => twW L s S B lam i γ.1 p • Rβ γ.1) (KP γ))
    (γ : L.IwahoriTorusMonoid) (a c : CosetMonomialIndex L s S × β) :
    partialFormKernel L s Finset.univ Sᶜ ϖ (kron Rβ fun _ => (1 : Matrix Unit Unit B)) g ch 0 γ.1
      (zeroFormIndexOffSubset L s S a) (zeroFormIndexOffSubset L s S c) = KP γ a c := by
  obtain ⟨j, b⟩ := a
  have hid : ∀ cf : CosetMonomialIndex L s S → B, IsNull (Ideal.span {algebraMap A B ϖ}) cf →
      (∀ p, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => cf l * cosetMonomialValue L s S B l p) 0) → cf = 0 :=
    fun cf hcf h => MonomialIdentityTheorem.ident hh hKP.cpl hinj hϖO hdiv cf hcf h
  have hKer := hFK F O L s Finset.univ Sᶜ A ϖ 𝔪 B (β × Unit) _ g ch hF 0
  have key := MonomialIdentityTheorem.rows_unique ϖ (cosetMonomialValue L s S B) hid
    (f := fun p b' => twW L s S B lam i γ.1 p * Rβ γ.1 b' b * cosetMonomialValue L s S B j (ptAct γ.1 p))
    (T := fun lb => partialFormKernel L s Finset.univ Sᶜ ϖ (kron Rβ fun _ => (1 : Matrix Unit Unit B)) g ch 0 γ.1
      (zeroFormIndexOffSubset L s S (j, b)) (zeroFormIndexOffSubset L s S lb))
    (T' := fun lb => KP γ (j, b) lb)
    ⟨isNull_pull (NullFamilyProducts.ker_row_null hKer γ (zeroFormIndexOffSubset L s S (j, b))) (zeroFormIndexOffSubset_inj L s S), fun p b' => ?_⟩
    ⟨NullFamilyProducts.ker_row_null hKP γ (j, b), fun p b' => ?_⟩
  · exact congrFun key c
  · have h1 := hR F O L s Finset.univ Sᶜ A ϖ 𝔪 B (β × Unit) _ g ch hF 0 γ (extP L s S p) (subsetMonomialInclusion L s S j)
      ((b, ()), emptyComplementSubset L S) ((b', ()), emptyComplementSubset L S)
    beta_reduce at h1
    rw [hgv γ.1 γ.2, twistedWeight_restrictPoint, restrictPoint_extendPoint, evm_embJ_eq_evm_resP, restrictPoint_pointAction, restrictPoint_extendPoint, DeRhamCokernelTorsion.kron_eq] at h1
    dsimp only at h1
    have hk : (Rβ γ.1).kronecker (1 : Matrix Unit Unit B) (b', ()) (b, ()) = Rβ γ.1 b' b := by
      show Rβ γ.1 b' b * (1 : Matrix Unit Unit B) () () = _
      rw [Matrix.one_apply_eq, mul_one]
    rw [hk, emptyComplementSubset_val, finsetMinor_nil, mul_one] at h1
    refine isLimSum_pull h1 (subsetMonomialInclusion_injective L s S) (fun y => ?_) (fun z hz => ?_)
    · show _ * cosetMonomialValue L s Finset.univ B (subsetMonomialInclusion L s S y) (extP L s S p) = _
      rw [evm_embJ_eq_evm_resP, restrictPoint_extendPoint]
      rfl
    · have hz' : ¬ IsSupportedOnSubsetVariables L s S z := fun h => hz (exists_subsetMonomialInclusion_eq L s S h)
      rw [partialFormKernel_degree_zero_triangular hF γ.2 (subsetMonomialInclusion L s S j, ((b, ()), emptyComplementSubset L S)) (z, ((b', ()), emptyComplementSubset L S)) (isSupportedOnSubsetVariables_inclusion L s S j) hz', zero_mul]
  · have h2 := hRP γ p j b b'
    beta_reduce at h2
    rwa [Matrix.smul_apply, smul_eq_mul] at h2

end

end PointExtensionRestriction
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

namespace PointExtensionRestriction

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)

def ZeroOff {β : Type} (j : FxD L s Finset.univ Sᶜ (β × Unit) 0) : Prop := IsSupportedOnSubsetVariables L s S j.1

theorem zeroFormIndexOffSubset_zeroOff {β : Type} (a : CosetMonomialIndex L s S × β) : ZeroOff L s S (zeroFormIndexOffSubset L s S a) := isSupportedOnSubsetVariables_inclusion L s S a.1

theorem zeroFormIndexOffSubset_surj {β : Type} (j : FxD L s Finset.univ Sᶜ (β × Unit) 0) (hj : ZeroOff L s S j) :
    ∃ a : CosetMonomialIndex L s S × β, zeroFormIndexOffSubset L s S a = j := by
  obtain ⟨j', hj'⟩ := exists_subsetMonomialInclusion_eq L s S hj
  refine ⟨(j', j.2.1.1), ?_⟩
  obtain ⟨j1, ⟨b, u⟩, K⟩ := j
  have hK : K = emptyComplementSubset L S := Subtype.ext (Finset.card_eq_zero.1 K.2.1)
  subst hK
  simp only at hj'
  subst hj'
  rfl

def eqZ (β : Type) : CosetMonomialIndex L s S × β ≃ {j : FxD L s Finset.univ Sᶜ (β × Unit) 0 // ZeroOff L s S j} :=
  Equiv.ofBijective (fun a => ⟨zeroFormIndexOffSubset L s S a, zeroFormIndexOffSubset_zeroOff L s S a⟩)
    ⟨fun a b h => zeroFormIndexOffSubset_inj L s S (congrArg Subtype.val h), fun j => by
      obtain ⟨a, ha⟩ := zeroFormIndexOffSubset_surj L s S j.1 j.2
      exact ⟨a, Subtype.ext ha⟩⟩

theorem partialFormDegree_zeroFormIndexOffSubset {β : Type} (a : CosetMonomialIndex L s S × β) :
    partialFormDegree L s Finset.univ Sᶜ 0 (zeroFormIndexOffSubset L s S a) = monomialWeightedDegree₂ L s S a.1 := by
  unfold partialFormDegree
  show monomialWeightedDegree₂ L s Finset.univ (subsetMonomialInclusion L s S a.1) + ∑ v ∈ (emptyComplementSubset L S : Finset (PositiveRootVariables L Finset.univ)), wv L _ v = _
  rw [emptyComplementSubset_val, Finset.sum_empty, add_zero, dgm_univ_embJ]

end

end PointExtensionRestriction
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

namespace PointExtensionRestriction

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  [LinearOrder (PositiveRootVariables L Finset.univ)] [Fintype (PositiveRootVariables L Finset.univ)] {A : Type} [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) {B : Type} [CommRing B] [IsDomain B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] {β : Type} [Fintype β] [DecidableEq β]

theorem tri_zeroOff (Rβ : L.IntegralMatrix₂ → Matrix β β B)
    (g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L Finset.univ))
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L Finset.univ → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L Finset.univ)))
    (hF : PartialFormHypotheses L s Finset.univ Sᶜ ϖ 𝔪 (kron Rβ fun _ => (1 : Matrix Unit Unit B)) g ch) (δ : L.IwahoriTorusMonoid)
    (j l : FxD L s Finset.univ Sᶜ (β × Unit) 0) (hj : ZeroOff L s S j) (hl : ¬ ZeroOff L s S l) :
    partialFormKernel L s Finset.univ Sᶜ ϖ (kron Rβ fun _ => (1 : Matrix Unit Unit B)) g ch 0 δ.1 j l = 0 :=
  partialFormKernel_degree_zero_triangular hF δ.2 j l hj hl

theorem genP (hR : PartialFormKernelRepresents) (hFK : FormKerD) (hh : Hyp L s) (hinj : Function.Injective (algebraMap O B))
    {ϖO : O} (hϖO : algebraMap O B ϖO = algebraMap A B ϖ) (hdiv : ∀ e, ϖO ∣ L.τ e L.ϖp)
    (Rβ : L.IntegralMatrix₂ → Matrix β β B)
    (g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L Finset.univ))
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L Finset.univ → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L Finset.univ)))
    (lam i : L.Emb → Fin L.m → ℤ)
    (hF : PartialFormHypotheses L s Finset.univ Sᶜ ϖ 𝔪 (kron Rβ fun _ => (1 : Matrix Unit Unit B)) g ch)
    (hgv : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ p : Pt L s Finset.univ, evP L s Finset.univ ϖ (g γ p.1) p =
      twW L s Finset.univ B (offD L Sᶜ lam) (offD L Sᶜ i) γ p)
    (P : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (KP : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B) (εP : P.X ≃ₗ[A] (CosetMonomialIndex L s S × β → B))
    (hKP : Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) KP)
    (hMP : IsDistributionModule ϖ 𝔪 (fun jb => monomialWeightedDegree₂ L s S jb.1) KP P εP)
    (hRP : ∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1)
      (fun p => twW L s S B lam i γ.1 p • Rβ γ.1) (KP γ))
    (M0 : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ε0 : M0.X ≃ₗ[A] (FxD L s Finset.univ Sᶜ (β × Unit) 0 → B))
    (hM0 : IsDistributionModule ϖ 𝔪 (partialFormDegree L s Finset.univ Sᶜ 0)
      (fun γ => partialFormKernel L s Finset.univ Sᶜ ϖ (kron Rβ fun _ => (1 : Matrix Unit Unit B)) g ch 0 γ.1) M0 ε0)
    (Sg : ProfiniteCoefficientModule A L.IwahoriTorusMonoid → Prop) (hzero : ∀ M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid, Subsingleton M.X → Sg M) (hG0 : Gen Sg M0)
    (hGK : Gen Sg (stableSubmoduleFiltered M0 (RestrictionSubExactSequence.vanishingDistributions M0 ε0 (ZeroOff L s S))
      (RestrictionSubExactSequence.stable_vanishingSubmodule ϖ 𝔪 _ _ M0 ε0 (ZeroOff L s S) (hFK F O L s Finset.univ Sᶜ A ϖ 𝔪 B (β × Unit) _ g ch hF 0)
        hM0 (tri_zeroOff L s S ϖ 𝔪 Rβ g ch hF)))) :
    Gen Sg P := by
  have hKer := hFK F O L s Finset.univ Sᶜ A ϖ 𝔪 B (β × Unit) _ g ch hF 0
  have hP := tri_zeroOff L s S ϖ 𝔪 Rβ g ch hF
  have hq := isDistributionModule_quotient_vanishingSubmodule ϖ 𝔪 _ _ M0 ε0 (ZeroOff L s S) hKer hM0 hP
  have hGq := Gen.right (RestrictionSubExactSequence.shortExactExists_of_stable M0 _ (RestrictionSubExactSequence.stable_vanishingSubmodule ϖ 𝔪 _ _ M0 ε0 (ZeroOff L s S) hKer hM0 hP)) hGK hG0
  obtain ⟨f, f', hff', hf'f, -⟩ := distributionModuleReindexing_holds A L.IwahoriTorusMonoid ϖ 𝔪 B _ _ _ _ KP _ (eqZ L s S β) P _ εP _ hKP
    (fun a => partialFormDegree_zeroFormIndexOffSubset L s S a)
    (fun δ a c => kerEq L s S ϖ 𝔪 hR hFK hh hinj hϖO hdiv Rβ g ch lam i hF hgv KP hKP hRP δ a c) hMP hq
  exact genIso A L.IwahoriTorusMonoid Sg hzero _ P f' f hf'f hff' hGq

end

end PointExtensionRestriction
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

namespace PointExtensionRestriction

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  [LinearOrder (PositiveRootVariables L Finset.univ)] [Fintype (PositiveRootVariables L Finset.univ)] {A : Type} [CommRing A] (ϖ : A)
  {B : Type} [CommRing B] [Algebra A B]

theorem subsetDeRhamMatrix_of_zeroOff {β : Type} (j : FxD L s Finset.univ Sᶜ (β × Unit) 0) (hj : ZeroOff L s S j)
    (l : FxD L s Finset.univ Sᶜ (β × Unit) (0 + 1)) : partialDeRhamMatrix₂ (B := B) L s Finset.univ Sᶜ ϖ 0 j l = 0 := by
  by_contra h
  obtain ⟨-, -, u, hu, -, hm⟩ := PartialDeRhamMatrix.shape_of_subsetDeRhamMatrix_ne_zero L s Finset.univ Sᶜ ϖ 0 j l h
  have h1 := congrArg (fun f : PositiveRootVariables L Finset.univ →₀ ℕ => f u) hm
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
  have h2 := hj u (l.2.2.2.2 u hu)
  omega

omit [LinearOrder (PositiveRootVariables L Finset.univ)] in
theorem isEmpty_formIndex_of_card_lt {β : Type} {k : ℕ} (hk : Fintype.card (PositiveRootVariables L Finset.univ) < k) :
    IsEmpty (FxD L s Finset.univ Sᶜ β k) :=
  ⟨fun j => by
    have := Finset.card_le_univ j.2.2.1
    rw [j.2.2.2.1] at this
    omega⟩

end

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) {A : Type} [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) {B : Type} [CommRing B] [Algebra A B] [Algebra O B]

theorem bad_of_part (lam w : L.Emb → Fin L.m → ℤ) (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
    (h : IsPart L s Finset.univ A ϖ 𝔪 B Unit lam w (fun _ => 1) M) : IsBad L s A ϖ 𝔪 B lam w M := by
  obtain ⟨K, ε, hK, hM, hR⟩ := h
  refine ⟨K, ε, hK, hM, fun γ => ?_⟩
  have e : (fun p => twW L s Finset.univ B lam w γ.1 p • (1 : Matrix Unit Unit B)) =
      fun p _ _ => twW L s Finset.univ B lam w γ.1 p := by
    funext p x y
    rw [Matrix.smul_apply, Subsingleton.elim x y, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have := hR γ
  rwa [e] at this

end

end PointExtensionRestriction
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

theorem partGenOf (hK : FormKerD) (hD : PartialDeRhamDifferentialEquivariant) (hT : PartialDeRhamHomotopy) (hR : PartialFormKernelRepresents) (hC : ChartD) (hFl : PartialFormsFlag) :
    PartGen := by
  intro F _ O _ L s S A _ ϖ 𝔪 B _ _ _ _ β _ _ lam lamA i hh hlamA hU bs Tp _ U 𝔇 t u p ϖO P
    hCM hinj hA hB hϖO hdiv hmem hcpl hfin hLU hDc hIw htf hu hc hPID hlA hPW hP
  classical
  have := hcpl
  letI : Fintype (PositiveRootVariables L Finset.univ) := by
    haveI := PositiveRootVariablesFinite.posRootFintype L.m
    unfold PositiveRootVariables
    infer_instance
  letI : LinearOrder (PositiveRootVariables L Finset.univ) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨c, hc⟩ := hc
  have hR1 : kron (clMat L s hh lamA hlamA Sᶜ hU bs B) (fun _ => (1 : Matrix Unit Unit B)) 1 = 1 :=
    DeRhamCokernelTorsion.kron_one (DeRhamCokernelTorsion.clMat_one L s hh lamA hlamA Sᶜ hU bs B) rfl
  have hRm : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid,
      kron (clMat L s hh lamA hlamA Sᶜ hU bs B) (fun _ => (1 : Matrix Unit Unit B)) (γ * γ') =
        kron (clMat L s hh lamA hlamA Sᶜ hU bs B) (fun _ => (1 : Matrix Unit Unit B)) γ' *
          kron (clMat L s hh lamA hlamA Sᶜ hU bs B) (fun _ => (1 : Matrix Unit Unit B)) γ :=
    fun γ hγ γ' hγ' =>
      DeRhamCokernelTorsion.kron_mul (DeRhamCokernelTorsion.clMat_mul L s hh lamA hlamA Sᶜ hU bs B γ hγ γ' hγ') (mul_one 1).symm
  have hne : algebraMap A B ϖ ≠ 0 := fun h0 => one_ne_zero (htf 1 (by rw [h0, zero_mul]))
  obtain ⟨g, ch, hF, hgv, ht0⟩ := hC F O L s Finset.univ Sᶜ A ϖ 𝔪 B (β × Unit) _ lam i ϖO hh hCM hinj
    hϖO hdiv hmem hfin hne hR1 hRm hLU (fun e _ => (hPW.1 e).1)
  have hKer := fun k => hK F O L s Finset.univ Sᶜ A ϖ 𝔪 B (β × Unit) _ g ch hF k
  choose M ε hM using fun k => exists_distributionModule A L.IwahoriTorusMonoid ϖ 𝔪 B _ _ _ (hKer k)
  have hDk := fun k => hD F O L s Finset.univ Sᶜ A ϖ 𝔪 B (β × Unit) _ g ch hF k
  choose bd hbd using fun k => homK A L.IwahoriTorusMonoid ϖ 𝔪 B _ _ _ _ _ _ (M (k + 1)) (M k) (ε (k + 1)) (ε k)
    (partialDeRhamMatrix₂ L s Finset.univ Sᶜ ϖ k) (hKer (k + 1)) (hKer k) (hM (k + 1)) (hM k) (hDk k).1 (hDk k).2.2.2
  have hbb : ∀ k x, (bd k).1 ((bd (k + 1)).1 x) = 0 := by
    intro k x
    apply (ε k).injective
    funext j
    rw [hbd, map_zero]
    have e : ε (k + 1) ((bd (k + 1)).1 x) = fun i => pair ϖ (partialDeRhamMatrix₂ L s Finset.univ Sᶜ ϖ (k + 1) i) (ε (k + 1 + 1) x) :=
      funext (hbd (k + 1) x)
    rw [e]
    exact (hDk k).2.2.1 j _
  have hsub : ∀ k, Fintype.card (PositiveRootVariables L Finset.univ) < k → Subsingleton (M k).X := fun k hk =>
    ⟨fun x y => (ε k).injective (funext fun j => ((PointExtensionRestriction.isEmpty_formIndex_of_card_lt L s S hk).false j).elim)⟩
  have hP0 := PointExtensionRestriction.tri_zeroOff L s S ϖ 𝔪 (clMat L s hh lamA hlamA Sᶜ hU bs B) g ch hF
  have hK₀ := RestrictionSubExactSequence.stable_vanishingSubmodule ϖ 𝔪 _ _ (M 0) (ε 0) (PointExtensionRestriction.ZeroOff L s S) (hKer 0) (hM 0) hP0
  have hrange : LinearMap.range (bd 0).1 ≤ RestrictionSubExactSequence.vanishingDistributions (M 0) (ε 0) (PointExtensionRestriction.ZeroOff L s S) := by
    rintro _ ⟨y, rfl⟩
    rw [RestrictionSubExactSequence.mem_vanishingDistributions]
    intro j hj
    rw [hbd]
    unfold pair
    exact RestrictionSubExactSequence.nsum_eq_zero_of_forall_eq_zero _ fun l => by rw [PointExtensionRestriction.subsetDeRhamMatrix_of_zeroOff L s S ϖ j hj l, zero_mul]
  have hses : ∀ k (hk : IsStableSubmodule₅ (M (k + 1)) (LinearMap.ker (bd k).1)) (hr : IsStableSubmodule₅ (M k) (LinearMap.range (bd k).1)),
      ProfiniteCoefficientModule.ShortExactExists (stableSubmoduleFiltered (M (k + 1)) _ hk) (M (k + 1)) (stableSubmoduleFiltered (M k) _ hr) := fun k =>
    degreePreservingMapStrict₂ A L.IwahoriTorusMonoid ϖ 𝔪 B _ _ _ _ _ _ (M (k + 1)) (M k) (ε (k + 1)) (ε k) (partialDeRhamMatrix₂ L s Finset.univ Sᶜ ϖ k) (bd k)
      (hKer (k + 1)) (hKer k) (hM (k + 1)) (hM k) hB (hDk k).2.1 (hbd k)
  have hrs : ∀ k δ, ∀ x ∈ LinearMap.range (bd k).1, (M k).act δ x ∈ LinearMap.range (bd k).1 := by
    rintro k δ _ ⟨y, rfl⟩
    exact ⟨_, (bd k).2.1 δ y⟩
  have hks : ∀ k δ, ∀ x ∈ LinearMap.ker (bd k).1, (M (k + 1)).act δ x ∈ LinearMap.ker (bd k).1 := by
    intro k δ x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [(bd k).2.1 δ x, hx, map_zero]
  have hTD := hT F O L s Finset.univ Sᶜ A ϖ 𝔪 B (β × Unit) _ g ch p c M ε bd hF hM hbd ht0 htf hc
  have tors0 : TorsOn 𝔇 t p c (M 0) (RestrictionSubExactSequence.vanishingDistributions (M 0) (ε 0) (PointExtensionRestriction.ZeroOff L s S)) (LinearMap.range (bd 0).1) :=
    torsDc A L.IwahoriTorusMonoid Tp U 𝔇 t ⟨L.t0, L.t0_mem⟩ p c (M 0) _ _ hDc.2.1 (fun δ x hx => hK₀ δ x hx) (hrs 0)
      (fun x hx => hTD.1 x fun j hj => (RestrictionSubExactSequence.mem_vanishingDistributions _ _ _ x).1 hx j hj)
  have torsk : ∀ k, TorsOn 𝔇 t p c (M (k + 1)) (LinearMap.ker (bd k).1) (LinearMap.range (bd (k + 1)).1) :=
    fun k => torsDc A L.IwahoriTorusMonoid Tp U 𝔇 t ⟨L.t0, L.t0_mem⟩ p c (M (k + 1)) _ _ hDc.2.1 (hks k) (hrs (k + 1))
      (hTD.2 k)
  have h0 : ∀ M' : ProfiniteCoefficientModule A L.IwahoriTorusMonoid, Subsingleton M'.X →
      (SmallSl 𝔇 t u p M' ∨ ∃ w, (∀ e ∈ S, w e = i e) ∧
        (∀ e, e ∉ S → DomLe (w e) (lam e) ∧ InBox (w e) (lam e)) ∧ IsBad L s A ϖ 𝔪 B lam w M') :=
    fun M' hM' => Or.inl (DeRhamCokernelTorsion.smallSl_subsing 𝔇 t u p hu M' hM')
  have hgenM : ∀ k, Gen (fun M' => SmallSl 𝔇 t u p M' ∨ ∃ w, (∀ e ∈ S, w e = i e) ∧
      (∀ e, e ∉ S → DomLe (w e) (lam e) ∧ InBox (w e) (lam e)) ∧ IsBad L s A ϖ 𝔪 B lam w M') (M k) := by
    intro k
    have hfl := (hFl F O L s Finset.univ Sᶜ (Finset.subset_univ _) A ϖ 𝔪 B Unit β lam lamA i
      (fun _ => 1) hh hlamA hU bs g ch ϖO hCM hinj hPID hLU hϖO hdiv hF rfl
      (fun _ _ _ _ => (mul_one 1).symm) (fun e he => hlA e (Finset.mem_compl.1 he))
      (fun e he => hPW.2 e (Finset.mem_compl.1 he)) (fun e _ => (hPW.1 e).1) hgv k (M k) (ε k) (hM k)).1
    refine DeRhamCokernelTorsion.gen_of_chainOf _ h0 (fun G hG => ?_) hfl
    obtain ⟨w, hw1, hw2, -, hw4⟩ := hG
    exact Gen.base (Or.inr ⟨w, fun e he => hw1 e fun he' => Finset.mem_compl.1 he' he,
      fun e he => hw2 e (Finset.mem_compl.2 he), PointExtensionRestriction.bad_of_part L s ϖ 𝔪 lam w G hw4⟩)
  have hGK := resolution_splicing_holds A L.IwahoriTorusMonoid Tp U 𝔇 t u p c (Fintype.card (PositiveRootVariables L Finset.univ)) _ M bd
    (RestrictionSubExactSequence.vanishingDistributions (M 0) (ε 0) (PointExtensionRestriction.ZeroOff L s S)) hK₀ hu (fun P' hP' => Or.inl hP') hbb hsub hrange hses tors0
    torsk (fun k _ => hgenM k)
  obtain ⟨KP, εP, hKP, hMP, hRP⟩ := hP
  exact PointExtensionRestriction.genP L s S ϖ 𝔪 hR hK hh hinj hϖO hdiv (clMat L s hh lamA hlamA Sᶜ hU bs B) g ch lam i hF hgv
    P KP εP hKP hMP hRP (M 0) (ε 0) (hM 0) _ h0 (hgenM 0) hGK

end PhiModuleTheory.O
end
end
