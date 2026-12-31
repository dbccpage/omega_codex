import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.BaseLevelMatrices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.SemilinearIntertwiners
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.SphericalEigenvalues
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section

theorem FramedDeformation.IwahoriNilpotenceConditions.nilLin_holds : FramedDeformation.IwahoriNilpotenceConditions.T.NilLin := by
  intro K _ _ M _ _ m e s U W Y hWY hW hd hY hc _ T hT h0
  exact FramedDeformation.NilpotentOnPieces.nil_lin m e s U W Y hWY hW hd hY hc T hT h0

theorem FramedDeformation.IwahoriPlaceData.wNil_of (hY : FramedDeformation.IwahoriNilpotenceConditions.T.CommutingStablePieceCover) (hL : FramedDeformation.IwahoriNilpotenceConditions.T.LevStab) (hS : FramedDeformation.IwahoriPlaceData.T.IwahoriOperatorsPreserveConstituents) :
    FramedDeformation.IwahoriPlaceData.T.IwahoriOperatorNilpotence :=
  FramedDeformation.IwahoriNilpotenceAssembly.wNil_asm FramedDeformation.IwahoriNilpotenceConditions.nilLin_holds hY hL hS

end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IsotypicDecompositionConditions
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData

def tq {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
    {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') :
    𝒜.Γ → Matrix 𝒜.ι₀ 𝒜.ι₀ (Ql l) :=
  fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)
def ConstituentAtLevelAwayFrom {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
    {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} (𝒜 : DefiniteAutomorphicForms E D C False ι wt R')
    (w : TameTaylorWilesSystems.Pl D.L) (V : Subgroup 𝒜.Γ) (x : 𝒜.A.X) : Submodule (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l) :=
  𝒜.A.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (V ⊓ (𝒜.Fc.p w).ker) (tq 𝒜)

namespace T
def IsoDec : Prop := ∀ (K K' G M Y : Type) [Field K] [Field K'] [Group G] [AddCommGroup M] [Module K M]
  [AddCommGroup Y] [Module K' Y] (e : K' ≃+* K) (σ : Representation K G M) (ρ : Representation K' G Y)
  (V V' : Submodule K M) (H : Subgroup G),
  (∀ W : Submodule K' Y, (∀ g, ∀ y ∈ W, ρ g y ∈ W) → W = ⊥ ∨ W = ⊤) →
  (∀ g, ∀ f ∈ V, σ g f ∈ V) → (∀ g, ∀ f ∈ V', σ g f ∈ V') → V' ≤ V →
  V ≤ Submodule.span K {f | ∃ ψ : Y →ₛₗ[e.toRingHom] M, (∀ y, ψ y ∈ V) ∧ (∀ g y, ψ (ρ g y) = σ g (ψ y)) ∧
    ∃ y, f = ψ y} →
  ∀ f ∈ V', (∀ h ∈ H, σ h f = f) →
  ∃ (s : ℕ) (ψ : Fin s → Y →ₛₗ[e.toRingHom] M) (y : Fin s → Y), (∀ k y', ψ k y' ∈ V') ∧
    (∀ k g y', ψ k (ρ g y') = σ g (ψ k y')) ∧ (∀ k, ∀ h ∈ H, ρ h (y k) = y k) ∧ f = ∑ k, ψ k (y k)
def IwahoriInvariantsOfStableSpace : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'), IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ → D.Ok →
  ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ x : 𝒜.A.X,
  (∀ h, ∀ f ∈ ConstituentAtLevelAwayFrom 𝒜 w (KlQ 𝒜 Q (l ^ n)) x, 𝒜.Fc.tr w (Ql l) 𝒜.ι₀ h f ∈ ConstituentAtLevelAwayFrom 𝒜 w (KlQ 𝒜 Q (l ^ n)) x) ∧
  ConstituentAtLevelAwayFrom 𝒜 w (KlQ 𝒜 Q (l ^ n)) x ⊓ TameTaylorWilesSystems.Iso (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 = ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x
def PieceW : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'), IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ → D.Ok →
  ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ x : 𝒜.A.X,
  ∀ ψ : ((𝒜.A.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒜.Γ → 𝒜.ι₀ → Ql l),
  (∀ y, ψ y ∈ ConstituentAtLevelAwayFrom 𝒜 w (KlQ 𝒜 Q (l ^ n)) x) → (∀ h y, ψ (((𝒜.A.π x).loc w).π h y) = 𝒜.Fc.tr w _ _ h (ψ y)) →
  (FiniteDimensional (Ql l) (Submodule.span (Ql l) (ψ '' (TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 : Set _))) ∧
    Module.finrank (Ql l) (Submodule.span (Ql l) (ψ '' (TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 : Set _))) ≤
      m.factorial) ∧
  (∀ j, ∀ y ∈ Submodule.span (Ql l) (ψ '' (TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 : Set _)),
    iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j y ∈ Submodule.span (Ql l) (ψ '' (TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 : Set _))) ∧
  ∀ j j', ∀ y ∈ Submodule.span (Ql l) (ψ '' (TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 : Set _)),
    iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j (iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j' y) =
      iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j' (iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j y)
def ConstituentFormsFiniteDimensional : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'), IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ → D.Ok →
  ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ x : 𝒜.A.X,
  FiniteDimensional (Ql l) (ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x)
end T
end FramedDeformation.IsotypicDecompositionConditions
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.LocalIsotypicAssembly
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData FramedDeformation.IsotypicDecompositionConditions

theorem iso_mem {K : Type} [Field K] [NumberField K] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {a : ℕ} {A M : Type} [CommRing A] [AddCommGroup M]
    [Module A M] {ρ : Representation A (TameTaylorWilesSystems.Gv v a) M} {U : Subgroup (TameTaylorWilesSystems.Gv v a)} {f : M} :
    f ∈ TameTaylorWilesSystems.Iso ρ U 1 ↔ ∀ u ∈ U, ρ u f = f := by
  simp only [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Pi.one_apply, one_smul,
    Module.End.one_apply, sub_eq_zero]

theorem commutingStablePieceCover_of_isotypic (hI : T.IsoDec) (hL : T.IwahoriInvariantsOfStableSpace) (hP : T.PieceW) (hF : T.ConstituentFormsFiniteDimensional) : FramedDeformation.IwahoriNilpotenceConditions.T.CommutingStablePieceCover := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ 𝒜 hR hD q Q n hQ x hx
  have := hF l E m D C ι wt R' U₀ w ϖ u φ 𝒜 hR hD q Q n hQ x
  obtain ⟨hst, heq⟩ := hL l E m D C ι wt R' U₀ w ϖ u φ 𝒜 hR hD q Q n hQ x
  have irr := (LocalCoefficients.locF_holds D.L m (𝒜.A.π x) w).1.1.2.2
  let b := Module.finBasis (Ql l) (ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x)
  have hb : ∀ i, ((b i : ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x) : 𝒜.Γ → 𝒜.ι₀ → Ql l) ∈
      ConstituentAtLevelAwayFrom 𝒜 w (KlQ 𝒜 Q (l ^ n)) x ⊓ TameTaylorWilesSystems.Iso (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 := fun i => by rw [heq]; exact (b i).2
  choose s ψ y hψV hψe hy hsum using fun i => hI (Ql l) ℂ _ _ _ ι.symm (𝒜.Fc.tr w (Ql l) 𝒜.ι₀)
    ((𝒜.A.π x).loc w).π (𝒜.A.V x) (ConstituentAtLevelAwayFrom 𝒜 w (KlQ 𝒜 Q (l ^ n)) x) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) irr
    (fun g f hf => hR.translate_stable x g f hf) hst inf_le_left (hR.localCondition₂ x hx) _ (hb i).1 (iso_mem.1 (hb i).2)
  let P : (Σ i, Fin (s i)) → Submodule (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l) := fun p =>
    Submodule.span (Ql l) (ψ p.1 p.2 '' (TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 : Set _))
  let e := Fintype.equivFin (Σ i, Fin (s i))
  refine ⟨Fintype.card (Σ i, Fin (s i)), fun k => P (e.symm k), ?_, fun k =>
    hP l E m D C ι wt R' U₀ w ϖ u φ 𝒜 hR hD q Q n hQ x _ (hψV _ _) (hψe _ _)⟩
  have hbi : ∀ i, ((b i : ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x) : 𝒜.Γ → 𝒜.ι₀ → Ql l) ∈ ⨆ k, P (e.symm k) := by
    intro i
    rw [hsum i]
    refine Submodule.sum_mem _ fun k _ => ?_
    have h1 : ψ i k (y i k) ∈ P ⟨i, k⟩ :=
      Submodule.subset_span ⟨y i k, iso_mem.2 (hy i k), rfl⟩
    have h2 : P ⟨i, k⟩ ≤ ⨆ k', P (e.symm k') := by
      have := le_iSup (fun k' => P (e.symm k')) (e ⟨i, k⟩)
      simpa using this
    exact h2 h1
  intro f hf
  have hs := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hs
  rw [← hs]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbi i)

end FramedDeformation.LocalIsotypicAssembly
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.LevelFormCriterion
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData FramedDeformation.IsotypicDecompositionConditions

theorem mem_forms_iff {Γ A ι : Type} [Group Γ] [CommRing A] [Fintype ι] {Δ U : Subgroup Γ} {τ : Γ → Matrix ι ι A}
    {f : Γ → ι → A} : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ ↔ (∀ δ ∈ Δ, ∀ x, f (δ * x) = f x) ∧ ∀ u ∈ U, ∀ x, τ u *ᵥ f (x * u) = f x :=
  Iff.rfl

theorem iso_iff {K : Type} [Field K] [NumberField K] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {a : ℕ}
    {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {ρ : Representation A (TameTaylorWilesSystems.Gv v a) M}
    {U : Subgroup (TameTaylorWilesSystems.Gv v a)} {f : M} : f ∈ TameTaylorWilesSystems.Iso ρ U 1 ↔ ∀ u ∈ U, ρ u f = f := by
  simp only [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Pi.one_apply, one_smul,
    Module.End.one_apply, sub_eq_zero]

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  {U₀ : Set (Ideal Zb)} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {u : ℕ → Ql l} {φ : G} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'}

theorem tr_apply (h : TameTaylorWilesSystems.Gv w m) (f : 𝒜.Γ → 𝒜.ι₀ → Ql l) (y : 𝒜.Γ) :
    𝒜.Fc.tr w (Ql l) 𝒜.ι₀ h f y = f (y * 𝒜.Fc.i w h) := rfl

theorem mem_KlQ_of_mem_iwahori (hR : IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ) (hD : D.Ok) {q n : ℕ} {Q : TaylorWilesPrimes q} (hQ : Q.Ok l n D.F D.L D.T) (M : ℕ)
    {h : TameTaylorWilesSystems.Gv w m} (hh : h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m) : 𝒜.Fc.i w h ∈ KlQ 𝒜 Q M := by
  simp only [KlQ, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]
  refine ⟨hR.iU h hh, fun j => ?_⟩
  rw [(hR.po _ (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j)).1 h]
  exact Subgroup.one_mem _

theorem tq_mul_of_mem_iwahori (hR : IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ) {g : 𝒜.Γ} (hg : g ∈ 𝒜.U) {h : TameTaylorWilesSystems.Gv w m} (hh : h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m) :
    tq 𝒜 (g * 𝒜.Fc.i w h) = tq 𝒜 g := by
  simp only [tq]; rw [hR.iwahori_invariant g hg h hh]

theorem isotypic_auxMap_one : tq 𝒜 1 = 1 := by
  simp only [tq]; rw [𝒜.A.rep.1]; exact Matrix.map_one _ (by simp) (by simp)

theorem iwahoriInvariantsOfStableSpace_holds : FramedDeformation.IsotypicDecompositionConditions.T.IwahoriInvariantsOfStableSpace := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ 𝒜 hR hD q Q n hQ x
  refine ⟨fun h f hf => ⟨hR.translate_stable x h f hf.1, ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := mem_forms_iff.1 hf.2
    refine mem_forms_iff.2 ⟨fun δ hδ y => ?_, fun k hk y => ?_⟩
    · simp only [tr_apply, mul_assoc]; exact h1 δ hδ _
    · have c := (hR.cm k h (MonoidHom.mem_ker.1 hk.2)).eq
      simp only [tr_apply]
      rw [mul_assoc, c, ← mul_assoc]
      exact h2 k hk _
  · apply le_antisymm
    · rintro f ⟨⟨hV, hf⟩, hI⟩
      obtain ⟨h1, h2⟩ := mem_forms_iff.1 hf
      have hI' := iso_iff.1 hI
      refine ⟨hV, mem_forms_iff.2 ⟨h1, fun k hk y => ?_⟩⟩
      have hkU : k ∈ 𝒜.U := (Subgroup.mem_inf.1 hk).1
      have hh := hR.projMemIwahoriOfMem k hkU
      have hi := mem_KlQ_of_mem_iwahori hR hD hQ (l ^ n) hh
      have hk' : k * (𝒜.Fc.i w (𝒜.Fc.p w k))⁻¹ ∈ KlQ 𝒜 Q (l ^ n) ⊓ (𝒜.Fc.p w).ker :=
        Subgroup.mem_inf.2 ⟨Subgroup.mul_mem _ hk (Subgroup.inv_mem _ hi), MonoidHom.mem_ker.2 (by
          rw [map_mul, map_inv, hR.pi, mul_inv_cancel])⟩
      have ek : k = k * (𝒜.Fc.i w (𝒜.Fc.p w k))⁻¹ * 𝒜.Fc.i w (𝒜.Fc.p w k) := by group
      have e2 := h2 _ hk' y
      change tq 𝒜 k *ᵥ f (y * k) = f y
      rw [ek, tq_mul_of_mem_iwahori hR (𝒜.U.mul_mem hkU (𝒜.U.inv_mem (hR.iU _ hh))) hh, ← mul_assoc]
      have e3 := congrFun (hI' _ hh) (y * (k * (𝒜.Fc.i w (𝒜.Fc.p w k))⁻¹))
      rw [tr_apply] at e3
      rw [e3]; exact e2
    · rintro f ⟨hV, hf⟩
      obtain ⟨h1, h2⟩ := mem_forms_iff.1 hf
      refine ⟨⟨hV, mem_forms_iff.2 ⟨h1, fun k hk y => h2 k (Subgroup.mem_inf.1 hk).1 y⟩⟩, iso_iff.2 fun h hh => ?_⟩
      funext y
      have e := h2 _ (mem_KlQ_of_mem_iwahori hR hD hQ (l ^ n) hh) y
      have t1 : tq 𝒜 (𝒜.Fc.i w h) = 1 := by
        have := tq_mul_of_mem_iwahori hR 𝒜.U.one_mem hh; rw [one_mul] at this; rw [this, isotypic_auxMap_one]
      change tq 𝒜 (𝒜.Fc.i w h) *ᵥ f (y * 𝒜.Fc.i w h) = f y at e
      rw [t1, Matrix.one_mulVec] at e
      rw [tr_apply]; exact e

theorem constituentFormsFiniteDimensional_holds : FramedDeformation.IsotypicDecompositionConditions.T.ConstituentFormsFiniteDimensional := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ 𝒜 hR hD q Q n hQ x
  obtain ⟨d, b, hb⟩ := TameTaylorWilesSystems.T.formsFreeBaseChange_holds 𝒜.Γ (OE E) 𝒜.ι₀ 𝒜.Δ (KlQ 𝒜 Q (l ^ n)) 𝒜.τ (FramedDeformation.TWLevelSubgroup.repOn_taylorWilesLevel 𝒜 Q _)
    (FramedDeformation.TWLevelSubgroup.small_taylorWilesLevel 𝒜 Q _ n hD hQ)
  have e : FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)) =
      Submodule.span (Ql l) (Set.range fun i => TameTaylorWilesSystems.pf (algebraMap (OE E) (Ql l)) (b i)) := by
    rw [(hb (Ql l) (algebraMap (OE E) (Ql l))).2]; rfl
  have : FiniteDimensional (Ql l) (FmQ 𝒜 (KlQ 𝒜 Q (l ^ n))) := by
    rw [e]; exact FiniteDimensional.span_of_finite _ (Set.finite_range _)
  exact Submodule.finiteDimensional_of_le (inf_le_right : ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x ≤ _)

end FramedDeformation.LevelFormCriterion
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriOperatorPreservation
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData FramedDeformation.IsotypicDecompositionConditions

theorem iso_mem {K : Type} [Field K] [NumberField K] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {a : ℕ}
    {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {ρ : Representation A (TameTaylorWilesSystems.Gv v a) M}
    {U : Subgroup (TameTaylorWilesSystems.Gv v a)} {f : M} : f ∈ TameTaylorWilesSystems.Iso ρ U 1 ↔ ∀ u ∈ U, ρ u f = f := by
  simp only [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Pi.one_apply, one_smul,
    Module.End.one_apply, sub_eq_zero]

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  {U₀ : Set (Ideal Zb)} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {u : ℕ → Ql l} {φ : G} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'}

theorem iwahoriOperator_eq_self_of_not_le {V : Subgroup 𝒜.Γ} {j : ℕ} (hj : ¬ j ≤ m) (F : 𝒜.Γ → 𝒜.ι₀ → Ql l) :
    iwahoriOperatorU 𝒜 w ϖ V j F = F := by
  unfold iwahoriOperatorU; rw [if_neg hj]; rfl

variable (hR : IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ) (hD : D.Ok) {q n : ℕ} {Q : TaylorWilesPrimes q} (hQ : Q.Ok l n D.F D.L D.T)
include hR hD hQ

theorem mem_forms_of_iwahoriFixed {F : 𝒜.Γ → 𝒜.ι₀ → Ql l}
    (hF : F ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q (l ^ n) ⊓ (𝒜.Fc.p w).ker) (tq 𝒜))
    (hI : F ∈ TameTaylorWilesSystems.Iso (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1) : F ∈ FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)) := by
  have hL := FramedDeformation.IwahoriLocalHeckeOperators.iwahoriLocalFactor_taylorWilesLevel hR hD hQ (l ^ n)
  refine ⟨hF.1, fun k hk x => ?_⟩
  have hp : 𝒜.Fc.p w k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m := hL.pK k hk
  have hi : 𝒜.Fc.i w (𝒜.Fc.p w k) ∈ KlQ 𝒜 Q (l ^ n) := hL.iK _ hp
  have hk'm : k * (𝒜.Fc.i w (𝒜.Fc.p w k))⁻¹ ∈ KlQ 𝒜 Q (l ^ n) ⊓ (𝒜.Fc.p w).ker := by
    refine Subgroup.mem_inf.2 ⟨(KlQ 𝒜 Q (l ^ n)).mul_mem hk ((KlQ 𝒜 Q (l ^ n)).inv_mem hi), ?_⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, hR.pi, mul_inv_cancel]
  have e1 : k = k * (𝒜.Fc.i w (𝒜.Fc.p w k))⁻¹ * 𝒜.Fc.i w (𝒜.Fc.p w k) := by
    rw [inv_mul_cancel_right]
  have hU : k * (𝒜.Fc.i w (𝒜.Fc.p w k))⁻¹ ∈ 𝒜.U := FramedDeformation.IwahoriOperatorCommutation₂.kl_le hk'm.1
  have ht : (𝒜.τ k).map ((↑) : OE E → Ql l) = (𝒜.τ (k * (𝒜.Fc.i w (𝒜.Fc.p w k))⁻¹)).map (↑) := by
    conv_lhs => rw [e1]
    rw [hR.iwahori_invariant _ hU _ hp]
  have hx : F (x * k) = F (x * (k * (𝒜.Fc.i w (𝒜.Fc.p w k))⁻¹)) := by
    have := congrFun (iso_mem.1 hI _ hp) (x * (k * (𝒜.Fc.i w (𝒜.Fc.p w k))⁻¹))
    conv_lhs => rw [e1, ← mul_assoc]
    exact this
  show (𝒜.τ k).map ((↑) : OE E → Ql l) *ᵥ F (x * k) = F x
  rw [ht, hx]
  exact hF.2 _ hk'm x

theorem iwahoriOperatorU_eq_localHecke {F : 𝒜.Γ → 𝒜.ι₀ → Ql l} (hF : F ∈ FmQ 𝒜 (KlQ 𝒜 Q (l ^ n))) (j : ℕ) (hj : j ≤ m) :
    iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j F =
      TameTaylorWilesSystems.hkR (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) F := by
  unfold iwahoriOperatorU gam; rw [if_pos hj]
  exact FramedDeformation.IwahoriLocalHeckeOperators.hecke_eq_localHecke hR FramedDeformation.IwahoriOperatorCommutation₂.kl_le (FramedDeformation.IwahoriLocalHeckeOperators.iwahoriLocalFactor_taylorWilesLevel hR hD hQ (l ^ n)) (FramedDeformation.TWHeckeSamePlaceComm.repOn_weightMatrixPadicClosure 𝒜)
    (FramedDeformation.IwahoriLocalHeckeOperators.weight_mul_iwahori_eq hR) hF _

theorem localHecke_mem_taylorWilesForms {F : 𝒜.Γ → 𝒜.ι₀ → Ql l} (hF : F ∈ FmQ 𝒜 (KlQ 𝒜 Q (l ^ n))) (d : TameTaylorWilesSystems.Gv w m) :
    TameTaylorWilesSystems.hkR (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 d F ∈ FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)) :=
  FramedDeformation.IwahoriLocalHeckeOperators.localHecke_mem_forms hR FramedDeformation.IwahoriOperatorCommutation₂.kl_le (FramedDeformation.IwahoriLocalHeckeOperators.iwahoriLocalFactor_taylorWilesLevel hR hD hQ (l ^ n)) (FramedDeformation.TWHeckeSamePlaceComm.repOn_weightMatrixPadicClosure 𝒜)
    (FramedDeformation.IwahoriLocalHeckeOperators.weight_mul_iwahori_eq hR) hF _

theorem iwahoriOperatorU_comm {F : 𝒜.Γ → 𝒜.ι₀ → Ql l} (hF : F ∈ FmQ 𝒜 (KlQ 𝒜 Q (l ^ n))) (j j' : ℕ) :
    iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j (iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j' F) =
      iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j' (iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j F) := by
  by_cases hj : j ≤ m <;> by_cases hj' : j' ≤ m
  · rw [iwahoriOperatorU_eq_localHecke hR hD hQ hF j' hj', iwahoriOperatorU_eq_localHecke hR hD hQ (localHecke_mem_taylorWilesForms hR hD hQ hF _) j hj,
      iwahoriOperatorU_eq_localHecke hR hD hQ hF j hj, iwahoriOperatorU_eq_localHecke hR hD hQ (localHecke_mem_taylorWilesForms hR hD hQ hF _) j' hj']
    exact FramedDeformation.IwahoriHeckeCommutation₂.localHecke_diagonalPower_comm hR (FramedDeformation.IwahoriLocalHeckeOperators.mem_iwahoriFixed hR FramedDeformation.IwahoriOperatorCommutation₂.kl_le (FramedDeformation.IwahoriLocalHeckeOperators.iwahoriLocalFactor_taylorWilesLevel hR hD hQ (l ^ n))
      (FramedDeformation.TWHeckeSamePlaceComm.repOn_weightMatrixPadicClosure 𝒜) (FramedDeformation.IwahoriLocalHeckeOperators.weight_mul_iwahori_eq hR) hF) j j'
  · rw [iwahoriOperator_eq_self_of_not_le hj', iwahoriOperator_eq_self_of_not_le hj']
  · rw [iwahoriOperator_eq_self_of_not_le hj, iwahoriOperator_eq_self_of_not_le hj]
  · simp only [iwahoriOperator_eq_self_of_not_le hj, iwahoriOperator_eq_self_of_not_le hj']

end FramedDeformation.IwahoriOperatorPreservation
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IsotypicFiniteDimensional

theorem span_fd {K K' M Y : Type} [Field K] [Field K'] [AddCommGroup M] [Module K M] [AddCommGroup Y]
    [Module K' Y] (σ : K' →+* K) (ψ : Y →ₛₗ[σ] M) (S : Submodule K' Y) [FiniteDimensional K' S] :
    FiniteDimensional K (Submodule.span K (ψ '' S)) ∧
      Module.finrank K (Submodule.span K (ψ '' S)) ≤ Module.finrank K' S := by
  let b := Module.finBasis K' S
  have e : Submodule.span K (ψ '' S) = Submodule.span K (Set.range fun i => ψ (b i)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      have h := congrArg Subtype.val (b.sum_repr ⟨s, hs⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      rw [← h, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, (b i).2, rfl⟩
  rw [e]
  exact ⟨FiniteDimensional.span_of_finite K (Set.finite_range _),
    (finrank_range_le_card _).trans_eq (Fintype.card_fin _)⟩

theorem map_localHecke {F : Type} [Field F] [NumberField F] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} {a : ℕ}
    {K K' M Y : Type} [Field K] [Field K'] [AddCommGroup M] [Module K M] [AddCommGroup Y] [Module K' Y]
    (ρ : Representation K' (TameTaylorWilesSystems.Gv v a) Y) (τ : Representation K (TameTaylorWilesSystems.Gv v a) M) (σ : K' →+* K)
    (ψ : Y →ₛₗ[σ] M) (hψ : ∀ h y, ψ (ρ h y) = τ h (ψ y)) (V : Subgroup (TameTaylorWilesSystems.Gv v a)) (g : TameTaylorWilesSystems.Gv v a)
    [Finite (V ⧸ TameTaylorWilesSystems.cap V V g)] (y : Y) : ψ (TameTaylorWilesSystems.hkR ρ V V 1 g y) = TameTaylorWilesSystems.hkR τ V V 1 g (ψ y) := by
  have := Fintype.ofFinite (V ⧸ TameTaylorWilesSystems.cap V V g)
  simp only [TameTaylorWilesSystems.hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum,
    Pi.one_apply, one_smul, hψ]

theorem iso_pres {F : Type} [Field F] [NumberField F] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} {a : ℕ}
    {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (TameTaylorWilesSystems.Gv v a) M)
    {ϖ : (TameTaylorWilesSystems.Fv v)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (j : ℕ) {y : M} (hy : y ∈ TameTaylorWilesSystems.Iso ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ v a) 1) :
    TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (TameTaylorWilesSystems.IwahoriSubgroup₃ v a) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a j)) y ∈ TameTaylorWilesSystems.Iso ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ v a) 1 := by
  have hχ : ∀ k : Fin a, TameTaylorWilesSystems.IsTameChar v ((fun (_ : Fin a) (_ : TameTaylorWilesSystems.Fv v) => (1 : A)) k) :=
    fun _ => ⟨rfl, fun _ _ _ _ => (mul_one _).symm, fun _ _ => rfl⟩
  have hc : TameTaylorWilesSystems.chB v (fun i : Fin a => i.val) (fun (_ : Fin a) (_ : TameTaylorWilesSystems.Fv v) => (1 : A)) = 1 :=
    funext fun g => by simp [TameTaylorWilesSystems.chB]
  have key := TameTaylorWilesSystems.uComm TameTaylorWilesSystems.finIdx _ v a A _ ρ (fun _ _ => 1) ϖ _ _ hχ hϖ (FramedDeformation.IwahoriPowerDiagonalHecke.ex_anti j)
    (FramedDeformation.IwahoriPowerDiagonalHecke.ex_anti j) y (by rw [hc]; exact hy)
  simp only [hc] at key
  rw [FramedDeformation.IwahoriPowerDiagonalHecke.diagonalPowerOnSet_eq_dia_indicatorExponent]; exact key.1

theorem iso_fd {K : Fld} [NumberField K] (w : TameTaylorWilesSystems.Pl K) (m : ℕ) (π : Cusp K (Fin m)) :
    FiniteDimensional ℂ (TameTaylorWilesSystems.Iso (π.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1) ∧
      Module.finrank ℂ (TameTaylorWilesSystems.Iso (π.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1) ≤ m.factorial := by
  have gd := LocalCoefficients.locF_holds K m π w
  obtain ⟨W, hW, hmem⟩ := gd.2.1.2 (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.A2.par_open _)
  have := hW
  exact ⟨Submodule.finiteDimensional_of_le fun y hy => hmem y (FramedDeformation.IwahoriOperatorPreservation.iso_mem.1 hy),
    FramedDeformation.IwahoriSelfPatching.iwDim_holds K w m _ gd.1.1⟩

end FramedDeformation.IsotypicFiniteDimensional
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData FramedDeformation.IsotypicDecompositionConditions FramedDeformation.IwahoriOperatorPreservation FramedDeformation.IsotypicFiniteDimensional in
theorem FramedDeformation.IsotypicDecompositionConditions.pieceW_holds : FramedDeformation.IsotypicDecompositionConditions.T.PieceW := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ 𝒜 hR hD q Q n hQ x ψ hψV hψe
  obtain ⟨hfd, hdim⟩ := iso_fd w m (𝒜.A.π x)
  obtain ⟨h1, h2⟩ := span_fd ι.symm.toRingHom ψ (TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1)
  have hgen : ∀ s ∈ TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1, ψ s ∈ FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)) :=
    fun s hs => mem_forms_of_iwahoriFixed hR hD hQ (hψV s).2 (iso_mem.2 fun h hh => by rw [← hψe, iso_mem.1 hs h hh])
  have hsp : Submodule.span (Ql l) (ψ '' (TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 : Set _)) ≤
      FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)) := Submodule.span_le.2 (by rintro _ ⟨s, hs, rfl⟩; exact hgen s hs)
  refine ⟨⟨h1, h2.trans hdim⟩, fun j y hy => ?_, fun j j' y hy => iwahoriOperatorU_comm hR hD hQ (hsp hy) j j'⟩
  have hst : Submodule.span (Ql l) (ψ '' (TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 : Set _)) ≤
      (Submodule.span (Ql l) (ψ '' (TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 : Set _))).comap
        (iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    refine Submodule.mem_comap.2 ?_
    by_cases hj : j ≤ m
    · rw [iwahoriOperatorU_eq_localHecke hR hD hQ (hgen s hs) j hj]
      have := FramedDeformation.IwahoriLocalHeckeOperators.finite_iwahori_quotient_cap hR (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j))
      rw [← map_localHecke _ _ _ ψ hψe]
      exact Submodule.subset_span ⟨_, iso_pres _ hR.unif j hs, rfl⟩
    · rw [iwahoriOperator_eq_self_of_not_le hj]; exact Submodule.subset_span ⟨s, hs, rfl⟩
  exact hst hy

end
end
section

noncomputable section
namespace FramedDeformation.IsotypicDecompositionConditions

theorem isoDec_holds : FramedDeformation.IsotypicDecompositionConditions.T.IsoDec := by
  intro K K' G M Y _ _ _ _ _ _ _ e σ ρ V V' H hirr _ hV' hle hspan f hf hH
  have h1 := FramedDeformation.StableSpanRepresentation.isRep_of_span (e := e) (σ := σ) (ρ := ρ) (P := fun ψ => ∀ y, ψ y ∈ V)
    (hspan (hle hf))
  have h2 := FramedDeformation.EquivariantImageSumRefinement.isRep_into hirr V' hV' hf h1
  exact FramedDeformation.EquivariantImageSumRefinement.isRep_inv hirr h2 H hH

end FramedDeformation.IsotypicDecompositionConditions

end

end
