import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisPointData
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.ResidueFieldSize
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.PlaceStatements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SphericalRelations.Descent
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace ChangeOfWeight
namespace RefinedLimitAtPlace

theorem isCx_mul_self {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) : cx * cx = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  ext z
  apply φ.injective
  rw [AlgEquiv.mul_apply, hφ, hφ, AlgEquiv.one_apply, Complex.conj_conj]

theorem isCx_inv_eq_self {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) : cx⁻¹ = cx := inv_eq_of_mul_eq_one_right (isCx_mul_self hc)

theorem isCx_coe_eq_complexConj {L : Fld} [NumberField L] [IsCMField L] {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) (x : L) :
    cx (x : Qb) = ((IsCMField.complexConj L x : L) : Qb) := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ]
  exact (IsCMField.complexEmbedding_complexConj L (φ.comp L.val.toRingHom) x).symm

theorem isCx_mem_of_mem {L : Fld} [NumberField L] [IsCMField L] {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) {y : Qb} (hy : y ∈ L) :
    cx y ∈ L := by
  have := isCx_coe_eq_complexConj hc ⟨y, hy⟩
  simp only at this
  rw [this]
  exact SetLike.coe_mem _

theorem inv_apply (σ : G) (y : Qb) : σ (σ⁻¹ y) = y := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem apply_inv (σ : G) (y : Qb) : σ⁻¹ (σ y) = y := by
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem gal_conj {L : Fld} {σ : G} (h1 : ∀ x ∈ L, σ x ∈ L) (h2 : ∀ x ∈ L, σ⁻¹ x ∈ L) (g : G) :
    σ⁻¹ * g * σ ∈ Gal L ↔ g ∈ Gal L := by
  simp only [Gal, IntermediateField.mem_fixingSubgroup_iff, AlgEquiv.mul_apply]
  constructor
  · intro h x hx
    have := h (σ⁻¹ x) (h2 x hx)
    rw [inv_apply] at this
    have e := congrArg σ this
    rwa [inv_apply, inv_apply] at e
  · intro h x hx
    rw [h (σ x) (h1 x hx), apply_inv]

def blockConjTwist (cx : G) (b : Bool) : G := if b then 1 else cx

theorem blockConjTwist_conj_mem_gal_iff {L : Fld} [NumberField L] [IsCMField L] {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) (b : Bool) (g : G) :
    (blockConjTwist cx b)⁻¹ * g * blockConjTwist cx b ∈ Gal L ↔ g ∈ Gal L := by
  cases b
  · refine gal_conj (fun x hx => isCx_mem_of_mem hc hx) (fun x hx => ?_) g
    rw [isCx_inv_eq_self hc]; exact isCx_mem_of_mem hc hx
  · simp [blockConjTwist]

theorem conj_blockConjTwist_conj_eq_not {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) (b : Bool) (g : G) :
    cx * ((blockConjTwist cx b)⁻¹ * g * blockConjTwist cx b) * cx⁻¹ = (blockConjTwist cx (!b))⁻¹ * g * blockConjTwist cx (!b) := by
  cases b
  · show cx * (cx⁻¹ * g * cx) * cx⁻¹ = (1 : G)⁻¹ * g * 1
    group
  · show cx * ((1 : G)⁻¹ * g * 1) * cx⁻¹ = cx⁻¹ * g * cx
    rw [isCx_inv_eq_self hc]
    group

theorem locH_eq_of_comp {l : ℕ} [Fact l.Prime] {j jj : Qb →+* Ql l} {P P' : Ideal Zb} {k : Fld} {σ : G}
    (hI : PadicHodge.Ind j P) (hI' : PadicHodge.Ind jj P') (hjj : ∀ x, j (σ x) = jj x)
    (hσ : ∀ g, σ⁻¹ * g * σ ∈ Gal k ↔ g ∈ Gal k) : PadicHodge.localGaloisComap jj k P' = PadicHodge.localGaloisComap j k P := by
  ext γ
  rw [LarsenPink.mem_localGaloisSubgroup_iff hI', LarsenPink.mem_localGaloisSubgroup_iff hI, WeilDeligneTheory.S.res_conj hjj, hσ]

theorem res_eq_conj_of_comp {l : ℕ} [Fact l.Prime] {j jj : Qb →+* Ql l} {σ : G} (hjj : ∀ x, j (σ x) = jj x) (γ : PadicHodge.Γ l) :
    PadicHodge.res jj γ = σ⁻¹ * PadicHodge.res j γ * σ := WeilDeligneTheory.S.res_conj hjj γ

theorem over_ex {L : Fld} [NumberField L] {l : ℕ} [Fact l.Prime] (w : AdelicSymplecticBasics.Pl L) (jj : Qb →+* Ql l)
    (hpl : ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ ‖jj ((x : L) : Qb)‖ < 1) : ∃ V₀ : UnitarySimilitudeShimura.Over L w, PadicHodge.Ind jj V₀.P := by
  obtain ⟨P, hP⟩ := PadicHodge.exists_P jj
  refine ⟨⟨P, PadicHodge.Ind.max hP, ?_⟩, hP⟩
  ext x
  rw [Ideal.mem_comap, hP, hpl x]
  rfl

end RefinedLimitAtPlace
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open PadicHodge

noncomputable section
namespace ChangeOfWeight
namespace LoAdM

theorem aU_ne_zero {p : ℕ} [Fact p.Prime] {m : ℕ} {R Em Tp : Type} [CommRing R] (Pd : PlacesOverPData p m R Em Tp)
    (lam : Em → Fin m → ℤ) (u : Tp → PadicHodge.Qp p) (hπ : ∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0) (hu : ∀ t, u t ≠ 0)
    (v : Pd.V) (i : ℕ) : Pd.aU lam u v i ≠ 0 := by
  have hp : (p : PadicHodge.Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold PlacesOverPData.aU
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hp)) (hu _)) ?_
  exact Finset.prod_ne_zero_iff.2 fun δ hδ => zpow_ne_zero _ (hπ v δ hδ)

theorem aUzero {p : ℕ} [Fact p.Prime] {m : ℕ} {R Em Tp : Type} [CommRing R] (Pd : PlacesOverPData p m R Em Tp)
    (lam : Em → Fin m → ℤ) (u : Tp → PadicHodge.Qp p) (hM : Pd.IsMultiplicativelyDetermined u) (v : Pd.V) : Pd.aU lam u v 0 = 1 := by
  simp [PlacesOverPData.aU, PeriodModule.partialWeightSum, hM.1 v]

theorem dualSSt {p : ℕ} [Fact p.Prime] {N : ℕ} (H H' : Subgroup (Γ p)) (hH' : IsOpen (H' : Set (Γ p)))
    (x : LRep p N) (hx : SSt H x) (γ₀ : Γ p) (hmem : ∀ g ∈ H', γ₀ * g * γ₀⁻¹ ∈ H)
    (M : Γ p → Matrix (Fin N) (Fin N) (Qp p)) (β : GL (Fin N) (Qp p))
    (hM : ∀ g ∈ H', M g * β.val = β.val * (x (γ₀ * g * γ₀⁻¹)).val) :
    ∃ x₂ : LRep p N, SSt H' x₂ ∧ ∀ g ∈ H', (M g)⁻¹ᵀ = (x₂ g).val := by
  let X : LRep p N := fun g => β * x (γ₀ * g * γ₀⁻¹) * β⁻¹
  have hX : SSt H' X := by
    refine ((PadicHodge.local_admissibility_laws p).res N H H' x X β γ₀⁻¹ hH' (fun g hg => ?_) (fun g hg => ?_)).2.1 hx
    · simpa only [inv_inv] using hmem g hg
    · simp only [inv_inv, X]
  let x₂ : LRep p N := fun g => ⟨((X g)⁻¹).valᵀ, (X g).valᵀ,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  refine ⟨x₂, (SemistableCompatibility.A.lawN p).dual N H' X x₂ (fun g _ => rfl) hX, fun g hg => ?_⟩
  have hMg : M g = (X g).val := by
    calc M g = M g * β.val * (β⁻¹).val := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (X g).val := by rw [hM g hg]; simp only [X, Units.val_mul]
  show (M g)⁻¹ᵀ = ((X g)⁻¹).valᵀ
  rw [hMg, Matrix.coe_units_inv]

end LoAdM
end ChangeOfWeight
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace ChangeOfWeight

theorem plainLimHolds (h1 : ChangeOfWeight.T.PlainA2) (h2 : ChangeOfWeight.T.TrLim)
    (h3 : ∀ (p : ℕ) [Fact p.Prime], ChangeOfWeight.T.LimAt2Of p) : ChangeOfWeight.T.PlainLim := by
  intro l q hl
  have hP0 := @h1 l q hl
  obtain ⟨n₀, hP⟩ := hP0
  refine ⟨n₀, ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 ix J S hA _ O' _ LB 𝔇 W ϖ s hSl hAG _ _ hL I lam hlam V 𝒦 z _ hB D cx Pd C Gl cj y hoe hI hStd hAn hFin hz hSup hOk hcj hGal hDeR
  obtain ⟨Φ, ρ, Θ, N₀, Mf, hcx, hRes, hΘ, hZ, hr, hχ, hβ⟩ := hGal
  obtain ⟨w, hw, hE⟩ := hP E L U Λ 𝒬 ix J S hA O' LB 𝔇 W ϖ s hSl hAG hL I lam hlam V 𝒦 z Φ ρ Θ N₀ Mf hB
    hoe hI hStd hAn hFin hz hSup hr hRes hΘ hZ
  have hcxI : AutomorphicRepresentationsGL.IsCx cx := hcx ▸ hZ.base.2.2.2
  have hL2 := @h2 l q hl n₀ _ E L _ _ U _ Λ 𝒬 ix J S hA _ O' _ LB 𝔇 W ϖ s hSl hAG _ D cx Pd C Gl cj z y Φ ρ lam w
    hOk hcxI hcx hcj hχ hβ hDeR hE
  exact ⟨⟨w, hw, hL2⟩, ⟨w, hw, fun v => @h3 l hl _ _ _ _ _ _ _ _ _ (hL2 v)⟩⟩

end ChangeOfWeight
end
end
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AdelicSymplecticBasics (Fv)

noncomputable section
namespace ChangeOfWeight
namespace CompletionEmbedding

variable {l : ℕ} [Fact l.Prime]

theorem j_mem_bas {L : Fld} [NumberField L] (t : L →+* Ql l) (x : L) :
    t x ∈ IntermediateField.adjoin ℚ_[l] (Set.range fun i => t (Module.finBasis ℚ L i)) := by
  set b := Module.finBasis ℚ L
  rw [← b.sum_repr x, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_rat_smul, Rat.smul_def]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)

theorem e_mem {L : Fld} [NumberField L] (w : AdelicSymplecticBasics.Pl L) (e : Fv L w →+* Ql l) (hc : Continuous e) (t : L →+* Ql l)
    (he : ∀ x, e (algebraMap L (Fv L w) x) = t x) (z : Fv L w) :
    e z ∈ IntermediateField.adjoin ℚ_[l] (Set.range fun i => t (Module.finBasis ℚ L i)) := by
  set S' := IntermediateField.adjoin ℚ_[l] (Set.range fun i => t (Module.finBasis ℚ L i))
  have hint : ∀ y ∈ Set.range (fun i => t (Module.finBasis ℚ L i)), IsIntegral ℚ_[l] y := fun y _ =>
    Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional ℚ_[l] S' := IntermediateField.finiteDimensional_adjoin hint
  have : FiniteDimensional ℚ_[l] (Subalgebra.toSubmodule S'.toSubalgebra) := this
  have hcl : IsClosed (S' : Set (Ql l)) := Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule S'.toSubalgebra)
  refine (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap L w).induction_on z (hcl.preimage hc) fun x => ?_
  show e (algebraMap L (Fv L w) x) ∈ S'
  rw [he]
  exact j_mem_bas t x

end CompletionEmbedding

theorem embeddingExtendsToCompletion_holds : CompletionEmbedding.EmbeddingExtendsToCompletion := by
  intro l _ E L _ _ LA pa κa hloc v j hj
  obtain ⟨e, hc, he, h3⟩ := AutomorphicCohomology.ValuationExtensionNorm.ex_ext l (pa v) (j.comp (algebraMap L Qb)) (fun x => hj x)
  let ψ : LA.K v →+* Ql l := e.comp (κa v).toRingHom
  have lin := NonPolarizableAndCovers.GaloisLinearExtension.lin_ext (LA.Ov v) (LA.bs v) (LA.int v) ψ (fun x hx => (h3 _).1 ((hloc.int v x).1 hx))
  refine ⟨{ ψ with commutes' := lin }, fun x => ?_, fun y => ?_⟩
  · show e (κa v ((κa v).symm (algebraMap L _ x))) = j x
    rw [RingEquiv.apply_symm_apply, he]
    rfl
  · have h1 := CompletionEmbedding.e_mem (pa v) e hc (j.comp (algebraMap L Qb)) he (κa v y)
    refine IntermediateField.adjoin_le_iff.2 ?_ h1
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨Module.finBasis ℚ L i, rfl⟩

end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical Pointwise

noncomputable section
namespace ChangeOfWeight
namespace DecompositionGroupUniformizer
variable {l : ℕ} [Fact l.Prime]

theorem res_dec (j : Qb →+* Ql l) (P : Ideal Zb) (hP : PadicHodge.Ind j P) (γ : PadicHodge.Γ l) : PadicHodge.res j γ ∈ Dec P := by
  rw [Dec, MulAction.mem_stabilizer_iff]
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hP, hP, ← map_inv, coe_smul]
  show ‖j ((PadicHodge.res j γ⁻¹) (x : Qb))‖ < 1 ↔ ‖j (x : Qb)‖ < 1
  rw [PadicHodge.res_spec, PadicHodge.norm_gal]

theorem mem_locH (j : Qb →+* Ql l) (k : Fld) (P : Ideal Zb) (hP : PadicHodge.Ind j P) (γ : PadicHodge.Γ l) :
    γ ∈ PadicHodge.localGaloisComap j k P ↔ ∀ x ∈ k, γ (j x) = j x := by
  rw [PadicHodge.localGaloisComap, Subgroup.mem_comap, AutomorphyLiftingStatement.loc, Subgroup.mem_inf, Gal, IntermediateField.mem_fixingSubgroup_iff]
  simp only [res_dec j P hP γ, true_and]
  refine forall₂_congr fun x _ => ?_
  rw [← PadicHodge.res_spec]
  exact j.injective.eq_iff.symm


section
variable {l : ℕ} [Fact l.Prime] {K : Type} [Field K] [Algebra ℚ_[l] K] (Φ : K →ₐ[ℚ_[l]] Ql l) (S : Set (Ql l))

theorem range_eq (hS1 : S ⊆ Φ.fieldRange) (hS2 : ∀ y, Φ y ∈ IntermediateField.adjoin ℚ_[l] S) :
    Φ.fieldRange = IntermediateField.adjoin ℚ_[l] S := by
  refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 hS1)
  rintro _ ⟨y, rfl⟩
  exact hS2 y

theorem fd_range [FiniteDimensional ℚ_[l] K] : FiniteDimensional ℚ_[l] Φ.fieldRange :=
  (AlgEquiv.ofInjectiveField Φ).toLinearEquiv.finiteDimensional

theorem fix_eq (hS1 : S ⊆ Φ.fieldRange) (hS2 : ∀ y, Φ y ∈ IntermediateField.adjoin ℚ_[l] S)
    (H : Subgroup (PadicHodge.Γ l)) (hH : ∀ γ, γ ∈ H ↔ ∀ s ∈ S, γ s = s) : H = Φ.fieldRange.fixingSubgroup := by
  apply le_antisymm
  · rw [← IntermediateField.le_iff_le, range_eq Φ S hS1 hS2, IntermediateField.adjoin_le_iff]
    intro s hs
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro h hh
    exact (hH h).1 hh s hs
  · intro γ hγ
    rw [hH]
    intro s hs
    exact (IntermediateField.mem_fixingSubgroup_iff _ γ).1 hγ s (hS1 hs)

theorem fixed_mem (hS1 : S ⊆ Φ.fieldRange) (hS2 : ∀ y, Φ y ∈ IntermediateField.adjoin ℚ_[l] S)
    (H : Subgroup (PadicHodge.Γ l)) (hH : ∀ γ, γ ∈ H ↔ ∀ s ∈ S, γ s = s) (a : Ql l) (ha : ∀ h ∈ H, h a = a) :
    a ∈ Φ.fieldRange := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup Φ.fieldRange, ← fix_eq Φ S hS1 hS2 H hH,
    IntermediateField.mem_fixedField_iff]
  exact ha

theorem open_H [FiniteDimensional ℚ_[l] K] (hS1 : S ⊆ Φ.fieldRange)
    (hS2 : ∀ y, Φ y ∈ IntermediateField.adjoin ℚ_[l] S)
    (H : Subgroup (PadicHodge.Γ l)) (hH : ∀ γ, γ ∈ H ↔ ∀ s ∈ S, γ s = s) : IsOpen (H : Set (PadicHodge.Γ l)) := by
  have := fd_range Φ
  rw [fix_eq Φ S hS1 hS2 H hH]
  exact IntermediateField.fixingSubgroup_isOpen _

theorem ext_gal (ψ : K →ₐ[ℚ_[l]] Ql l) : ∃ δ : PadicHodge.Γ l, ∀ y, δ (Φ y) = ψ y := by
  let φ : Φ.fieldRange →ₐ[ℚ_[l]] Ql l := ψ.comp (AlgEquiv.ofInjectiveField Φ).symm.toAlgHom
  let f : Ql l →ₐ[ℚ_[l]] Ql l := φ.liftNormal (Ql l)
  refine ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), fun y => ?_⟩
  have e : (⟨Φ y, y, rfl⟩ : Φ.fieldRange) = AlgEquiv.ofInjectiveField Φ y := rfl
  show f (algebraMap Φ.fieldRange (Ql l) ⟨Φ y, y, rfl⟩) = ψ y
  rw [AlgHom.liftNormal_commutes]
  simp only [φ, e, Algebra.algebraMap_self, RingHom.id_apply]
  exact congrArg ψ ((AlgEquiv.ofInjectiveField Φ).symm_apply_apply y)

end

theorem isCx_apply_coe_eq_complexConj {L : Fld} [NumberField L] [IsCMField L] {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) (x : L) :
    cx (x : Qb) = ((IsCMField.complexConj L x : L) : Qb) := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ]
  have := IsCMField.complexEmbedding_complexConj L (φ.comp L.val.toRingHom) x
  exact this.symm

theorem isCx_apply_mem_of_mem {L : Fld} [NumberField L] [IsCMField L] {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) {y : Qb} (hy : y ∈ L) :
    cx y ∈ L := by
  have := isCx_apply_coe_eq_complexConj hc ⟨y, hy⟩
  simp only at this
  rw [this]
  exact SetLike.coe_mem _

theorem isCx_involutive_on_cmField {L : Fld} [NumberField L] [IsCMField L] {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) (x : L) :
    cx (cx (x : Qb)) = x := by
  rw [isCx_apply_coe_eq_complexConj hc x, isCx_apply_coe_eq_complexConj hc, IsCMField.complexConj_apply_apply]


theorem agree {K : Type} [Field K] [Algebra ℚ_[l] K] [FiniteDimensional ℚ_[l] K] {ι : Type} (g : ι → K)
    (Φ ψ₁ ψ₂ : K →ₐ[ℚ_[l]] Ql l)
    (hS : ∀ y, Φ y ∈ IntermediateField.adjoin ℚ_[l] (Set.range fun i => Φ (g i)))
    (h : ∀ i, ψ₁ (g i) = ψ₂ (g i)) (y : K) : ψ₁ y = ψ₂ y := by
  have hy : y ∈ IntermediateField.adjoin ℚ_[l] (Set.range g) := by
    have h1 := hS y
    have e : (Set.range fun i => Φ (g i)) = Φ '' Set.range g := (Set.range_comp Φ g).symm ▸ rfl
    rw [e, ← IntermediateField.adjoin_map, IntermediateField.mem_map] at h1
    obtain ⟨z, hz, hzy⟩ := h1
    rwa [← Φ.injective hzy]
  have hy' : y ∈ Algebra.adjoin ℚ_[l] (Set.range g) := by
    rw [← IntermediateField.adjoin_toSubalgebra (F := ℚ_[l]) (Set.range g)]
    exact hy
  have hle : Algebra.adjoin ℚ_[l] (Set.range g) ≤ AlgHom.equalizer ψ₁ ψ₂ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact h i
  exact hle hy'

end DecompositionGroupUniformizer
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open scoped Classical

noncomputable section
namespace ChangeOfWeight
namespace DecompositionGroupUniformizer
variable {l : ℕ} [Fact l.Prime] {E : Cf l} (LA : Classicality.LocalDataAtPrime l (OE E) E)

def tvE (e : LA.Emb) : LA.K (LA.pl e) →ₐ[ℚ_[l]] Ql l := (IntermediateField.val E).comp (LA.τ e)

theorem tvE_apply (e : LA.Emb) (y : LA.K (LA.pl e)) : tvE LA e y = ((LA.τ e y : E) : Ql l) := rfl

theorem finiteDimensional_padic_localField (v : LA.V) : FiniteDimensional ℚ_[l] (LA.K v) := Module.Finite.of_basis (LA.bs v)

theorem exists_emb (w : LA.V) : ∃ e, LA.pl e = w := by
  by_contra h
  push_neg at h
  have := finiteDimensional_padic_localField LA w
  have h1 := LA.nrm w (fun v => algebraMap ℚ_[l] (LA.K v) 2)
  rw [Finset.prod_eq_one (fun e he => absurd (Finset.mem_filter.1 he).2 (h e)), Algebra.norm_algebraMap,
    ← map_one (algebraMap ℚ_[l] E)] at h1
  have h2 := (algebraMap ℚ_[l] E).injective h1
  have h3 : ((2 ^ Module.finrank ℚ_[l] (LA.K w) : ℕ) : ℚ_[l]) = ((1 : ℕ) : ℚ_[l]) := by
    push_cast
    exact h2
  have h4 := Nat.cast_injective h3
  rw [Nat.pow_eq_one] at h4
  have h5 := Module.finrank_pos (R := ℚ_[l]) (M := LA.K w)
  omega

theorem norm_tvE_le_one (e : LA.Emb) (y : LA.K (LA.pl e)) (hy : y ∈ LA.Ov (LA.pl e)) : ‖tvE LA e y‖ ≤ 1 := by
  obtain ⟨o, ho⟩ := LA.τint e y hy
  rw [tvE_apply, ← ho]
  exact nle o

theorem norm_tvE_uniformizer_lt_one (e : LA.Emb) : ‖tvE LA e (LA.ϖ (LA.pl e))‖ < 1 := by
  obtain ⟨o, ho⟩ := LA.τint e _ (LA.mem _).1
  have hu := LA.τϖ e o ho
  rw [tvE_apply, ← ho]
  by_contra hc
  push_neg at hc
  have h1 : ‖(o : Ql l)‖ = 1 := le_antisymm (nle o) hc
  have h0 : (o : Ql l) ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
  apply hu
  rw [isUnit_iff_exists_inv]
  refine ⟨⟨(o : Ql l)⁻¹, mem_coefficientRing_iff.2 ⟨inv_mem (mem_coefficientRing_iff.1 o.2).1, by rw [norm_inv, h1, inv_one]⟩⟩, ?_⟩
  apply Subtype.ext
  show (o : Ql l) * (o : Ql l)⁻¹ = 1
  exact mul_inv_cancel₀ h0

variable (w : LA.V) (Φ : LA.K w →ₐ[ℚ_[l]] Ql l)

theorem phi_le (y : LA.K w) (hy : y ∈ LA.Ov w) : ‖Φ y‖ ≤ 1 := by
  obtain ⟨e, rfl⟩ := exists_emb LA w
  obtain ⟨δ, hδ⟩ := ext_gal Φ (tvE LA e)
  rw [← PadicHodge.norm_gal δ, hδ]
  exact norm_tvE_le_one LA e y hy

theorem phi_lt : ‖Φ (LA.ϖ w)‖ < 1 := by
  obtain ⟨e, rfl⟩ := exists_emb LA w
  obtain ⟨δ, hδ⟩ := ext_gal Φ (tvE LA e)
  rw [← PadicHodge.norm_gal δ, hδ]
  exact norm_tvE_uniformizer_lt_one LA e

theorem phi_unit (u : (LA.K w)ˣ) (hu : u.val ∈ LA.Ov w) (hu' : (u⁻¹).val ∈ LA.Ov w) : ‖Φ u‖ = 1 := by
  have h1 := phi_le LA w Φ _ hu
  have h2 := phi_le LA w Φ _ hu'
  have h3 : ‖Φ u‖ * ‖Φ (u⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (Φ u), norm_nonneg (Φ (u⁻¹).val)]

theorem phi_ne : Φ (LA.ϖ w) ≠ 0 := (map_ne_zero Φ).2 (Units.ne_zero _)

theorem phi_max (y : LA.K w) (hy : ‖Φ y‖ < 1) : ‖Φ y‖ ≤ ‖Φ (LA.ϖ w)‖ := by
  by_cases h0 : y = 0
  · rw [h0, map_zero, norm_zero]
    exact norm_nonneg _
  obtain ⟨k, u, hu, hu', hyu⟩ := LA.fac w (Units.mk0 y h0)
  have hy' : y = ((LA.ϖ w : LA.K w)) ^ k * u := by
    rw [← Units.val_zpow_eq_zpow_val, ← Units.val_mul, ← hyu, Units.val_mk0]
  have hr0 : 0 < ‖Φ (LA.ϖ w)‖ := norm_pos_iff.2 (phi_ne LA w Φ)
  have hr1 := phi_lt LA w Φ
  have hn : ‖Φ y‖ = ‖Φ (LA.ϖ w)‖ ^ k := by
    rw [hy', map_mul, map_zpow₀, norm_mul, norm_zpow, phi_unit LA w Φ u hu hu', mul_one]
  rw [hn] at hy ⊢
  have hk : 1 ≤ k := by
    by_contra hk
    push_neg at hk
    have := (one_le_zpow_iff_right_of_lt_one₀ hr0 hr1).mpr (by omega : k ≤ 0)
    linarith
  calc ‖Φ (LA.ϖ w)‖ ^ k ≤ ‖Φ (LA.ϖ w)‖ ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ hr0 hr1.le hk
    _ = ‖Φ (LA.ϖ w)‖ := zpow_one _

end DecompositionGroupUniformizer
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open scoped Classical

noncomputable section
namespace ChangeOfWeight
namespace DecompositionGroupUniformizer
variable {l : ℕ} [Fact l.Prime] {E : Cf l} (LA : Classicality.LocalDataAtPrime l (OE E) E)

theorem mem_locH_iff_fixes_range {L : Fld} [NumberField L] [IsCMField L] {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) (j jv : Qb →+* Ql l) (b : Bool)
    (hj : ∀ x, jv x = if b then j x else j (cx x)) (P : Ideal Zb) (hP : PadicHodge.Ind j P) (γ : PadicHodge.Γ l) :
    γ ∈ PadicHodge.localGaloisComap j L P ↔ ∀ s ∈ Set.range (fun x : L => jv x), γ s = s := by
  rw [mem_locH j L P hP γ]
  constructor
  · rintro h _ ⟨x, rfl⟩
    cases b
    · simp only [hj, Bool.false_eq_true, ↓reduceIte]
      exact h _ (isCx_apply_mem_of_mem hc x.2)
    · simp only [hj, ↓reduceIte]
      exact h _ x.2
  · intro h x hx
    cases b
    · have h1 := h _ ⟨⟨cx x, isCx_apply_mem_of_mem hc hx⟩, rfl⟩
      have hcc : cx (cx x) = x := isCx_involutive_on_cmField hc ⟨x, hx⟩
      simp only [hj, Bool.false_eq_true, ↓reduceIte, hcc] at h1
      exact h1
    · have h1 := h _ ⟨⟨x, hx⟩, rfl⟩
      simp only [hj, ↓reduceIte] at h1
      exact h1

theorem pi_eq {L : Fld} [NumberField L] (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* AdelicSymplecticBasics.Fv L (pa v))
    (w : LA.V) (jv : Qb →+* Ql l) (Φ : LA.K w →ₐ[ℚ_[l]] Ql l)
    (hΦ1 : ∀ x : L, Φ ((κa w).symm (algebraMap L _ x)) = jv x)
    (hΦ2 : ∀ y, Φ y ∈ IntermediateField.adjoin ℚ_[l] (Set.range fun x : L => jv x))
    (e : LA.Emb) (he : LA.pl e = w) (δ : PadicHodge.Γ l)
    (hval : ∀ x : L, ((LA.τ e ((κa _).symm (algebraMap L _ x)) : E) : Ql l) = δ (jv x)) :
    ((LA.τ e (LA.ϖ (LA.pl e)) : E) : Ql l) = δ (Φ (LA.ϖ w)) := by
  subst he
  have := finiteDimensional_padic_localField LA (LA.pl e)
  have h := agree (fun x : L => (κa (LA.pl e)).symm (algebraMap L _ x)) Φ (tvE LA e)
    ((AlgEquiv.toAlgHom δ).comp Φ) ?_ ?_ (LA.ϖ (LA.pl e))
  · exact h
  · have e1 : (Set.range fun x : L => Φ ((κa (LA.pl e)).symm (algebraMap L _ x))) =
        Set.range fun x : L => jv x := by
      congr 1
      funext x
      exact hΦ1 x
    rw [e1]
    exact hΦ2
  · intro x
    rw [tvE_apply, hval]
    show δ (jv x) = δ (Φ _)
    rw [hΦ1]

end DecompositionGroupUniformizer
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open scoped Classical

noncomputable section
namespace ChangeOfWeight

theorem placeUniformizer_holds : ChangeOfWeight.T.PlaceUniformiserConjugates := by
  intro l _ E _ L _ O' LB LA pa κa Dc D cx Pd C Gl _ _ _ hcx hPF hOk v
  obtain ⟨Φ, hΦ1, hΦ2⟩ := hPF.cpl (C.pv v) (Gl.jj v) (Gl.pl v)
  have hS1 : (Set.range fun x : L => Gl.jj v x) ⊆ Φ.fieldRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hΦ1 x⟩
  have hH : ∀ γ, γ ∈ Pd.H v ↔ ∀ s ∈ Set.range (fun x : L => Gl.jj v x), γ s = s := by
    intro γ
    show γ ∈ PadicHodge.localGaloisComap (Pd.j v) Pd.k (Pd.P v) ↔ _
    rw [Gl.hk]
    exact DecompositionGroupUniformizer.mem_locH_iff_fixes_range hcx (Pd.j v) (Gl.jj v) (Gl.b v) (Gl.hj v) (Pd.P v) (hOk.ind v) γ
  refine ⟨Φ (LA.ϖ (C.pv v)), ⟨fun h hh => ?_, DecompositionGroupUniformizer.phi_ne LA _ Φ, DecompositionGroupUniformizer.phi_lt LA _ Φ,
    fun x hx hlt => ?_⟩, fun δ hδ => ?_⟩
  · have hf := DecompositionGroupUniformizer.fix_eq Φ _ hS1 hΦ2 (Pd.H v) hH
    rw [hf] at hh
    exact (IntermediateField.mem_fixingSubgroup_iff _ h).1 hh _ ⟨_, rfl⟩
  · obtain ⟨y, rfl⟩ := DecompositionGroupUniformizer.fixed_mem Φ _ hS1 hΦ2 (Pd.H v) hH x hx
    exact DecompositionGroupUniformizer.phi_max LA _ Φ y hlt
  · rw [C.π v δ hδ, Dc.τ_eq, Dc.op_ϖ]
    exact DecompositionGroupUniformizer.pi_eq LA pa κa _ (Gl.jj v) Φ hΦ1 hΦ2 _ (Gl.epl v δ) δ (Gl.val v δ)

end ChangeOfWeight
end
end
