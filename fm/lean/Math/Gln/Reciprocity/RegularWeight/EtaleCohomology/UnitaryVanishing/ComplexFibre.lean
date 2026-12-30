import Gln.Reciprocity.RegularWeight.Statements.MiddleDegreeVanishing.Vanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.HeckeBaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.PELDatum
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CoverContext
import Gln.Reciprocity.RegularWeight.Statements.MiddleDegreeVanishing.ComparisonTheorem
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.IntegralAdelesLattice
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
import Gln.Functoriality.SmallRank.Schemes.Correspondences.Compactification
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (SmoothAmbientOverTrait GenericallyEtaleCorrespondence CorrespondenceBaseChange₂ IsHecke)
namespace GenericCohomologyBaseChange

theorem hecke_vanishing_baseChange (Λ : Type) [CommRing Λ] {l k : ℕ} [Coef Λ l k] {O K : Type} [CommRing O] [Field K] [Algebra O K]
    [Trait O K] {dm : ℕ} (A : SmoothAmbientOverTrait O K dm) {ι : Type} [Fintype ι] (T : ι → ℕ → GenericallyEtaleCorrespondence A) (X' : SmallScheme₂) (f' : X' ⟶ Sp ℂ)
    (σ : K →+* ℂ) (b' : X' ⟶ A.Xe) (c : ∀ v i, CorrespondenceBaseChange₂ (T v i).d₁ (T v i).d₂ b') (hsq : IsPullback b' f' A.fe (specMapOfRingHom₂ σ))
    (hl : (l : K) ≠ 0) (q : ι → ℕ) (N D : ℕ)
    (hN : ∀ b : ℤ, b < D → ∀ (R : Type) [CommRing R] (ρ : R →+* Module.End Λ (EtaleHypercohomology (done Λ A.Xe) b)) (t : ι → ℕ → R),
      (∀ v, t v 0 = 1) → (∀ v i, 1 ≤ i → i ≤ 2 * Rank.r → IsHecke Λ (T v i).d₁ (T v i).d₂ b (ρ (t v i))) →
      ρ ((∏ v, UnitaryVanishing.genericHeckeElement₂ (q v) (t v)) ^ N) = 0) :
    ∀ b : ℤ, b < D → ∀ (R : Type) [CommRing R] (ρ : R →+* Module.End Λ (EtaleHypercohomology (done Λ X') b)) (t : ι → ℕ → R),
      (∀ v, t v 0 = 1) → (∀ v i, 1 ≤ i → i ≤ 2 * Rank.r → IsHecke Λ (c v i).c₁ (c v i).c₂ b (ρ (t v i))) →
      ρ ((∏ v, UnitaryVanishing.genericHeckeElement₂ (q v) (t v)) ^ N) = 0 := by
  intro b hb R _ ρ t h0 hH
  have : IsAlgClosed K := Trait.cl O
  have := _root_.MiddleDegreeVanishing.GenericFibreSmooth₂.quasiCompactSeparated_genericFibre A
  have := _root_.MiddleDegreeVanishing.GenericFibreSmooth₂.smooth_e A
  let e : EtaleHypercohomology (done Λ A.Xe) b ≃ₗ[Λ] EtaleHypercohomology (done Λ X') b :=
    LinearEquiv.ofBijective (puL Λ b' b) (_root_.MiddleDegreeVanishing.smoothBaseChangeFieldExt_holds Λ σ A.fe f' b' hl hsq b)
  let ρ0 : R →+* Module.End Λ (EtaleHypercohomology (done Λ A.Xe) b) :=
    { toFun := fun r => e.symm.toLinearMap ∘ₗ ρ r ∘ₗ e.toLinearMap
      map_one' := by ext y; simp
      map_mul' := fun r s => by ext y; simp
      map_zero' := by ext y; simp
      map_add' := fun r s => by ext y; simp }
  have key : ρ0 ((∏ v, UnitaryVanishing.genericHeckeElement₂ (q v) (t v)) ^ N) = 0 := by
    refine hN b hb R ρ0 t h0 fun v j h1 h4 => ?_
    obtain ⟨P, φ, hφ, -⟩ := exists_push_n (T v j).d₂ (done Λ _) (bounded_single₂ _) 0
    obtain ⟨τ, hτ, -⟩ := exists_isTr (T v j).d₂ hφ
    have hT : IsHecke Λ (T v j).d₁ (T v j).d₂ b (trL hφ τ b ∘ₗ puL Λ (T v j).d₁ b) := ⟨P, φ, hφ, τ, hτ, rfl⟩
    have hc := _root_.MiddleDegreeVanishing.heckeBaseChange_holds Λ (T v j).d₁ (T v j).d₂ b' (c v j).bC (c v j).c₁ (c v j).c₂ (c v j).sq₂
      (c v j).w₁ b _ _ hT (hH v j h1 h4)
    convert hT using 1
    ext y
    show e.symm (ρ (t v j) (e y)) = _
    rw [LinearEquiv.symm_apply_eq]
    exact hc y
  ext y
  have h2 := congrArg (fun T : Module.End Λ (EtaleHypercohomology (done Λ A.Xe) b) => e (T (e.symm y))) key
  simpa [ρ0] using h2

end GenericCohomologyBaseChange
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel
namespace IwahoriGenericPoints
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)

theorem mono_specMap_trait {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] : Mono (specMapOfRingHom₂ (algebraMap O K)) := by
  have := (inferInstance : EtaleCohomologyTheory.Trait O K).op
  infer_instance

theorem modelCorrespondence_legs_comp_fG {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {A : NearbyCycles.IntegralModel₂ O K} (γ : NearbyCycles.ModelCorrespondence A A) :
    γ.d₁ ≫ A.fG = γ.d₂ ≫ A.fG := by
  have := mono_specMap_trait (O := O) (K := K)
  rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K)), Category.assoc, Category.assoc, ← A.sq.w, ← Category.assoc,
    ← Category.assoc, γ.w₁, γ.w₂, Category.assoc, Category.assoc, γ.o₁, γ.o₂]

theorem ambientCorrespondence_legs_comp_fe {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {n : ℕ} {A : MiddleDegreeVanishing.SmoothAmbientOverTrait O K n}
    (T : MiddleDegreeVanishing.GenericallyEtaleCorrespondence A) : T.d₁ ≫ A.fe = T.d₂ ≫ A.fe := by
  have := mono_specMap_trait (O := O) (K := K)
  rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K)), Category.assoc, Category.assoc, ← A.sqe.w, ← Category.assoc,
    ← Category.assoc, T.w₁, ← T.sq₂.w, Category.assoc, Category.assoc, T.ov]

theorem snd_iso {C : Type*} [Category C] {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) [IsIso f] : IsIso snd := by
  refine ⟨⟨h.lift (g ≫ inv f) (𝟙 Y) (by simp), ?_, h.lift_snd _ _ _⟩⟩
  apply h.hom_ext
  · rw [Category.assoc, h.lift_fst, ← Category.assoc, ← h.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, h.lift_snd, Category.comp_id, Category.id_comp]

def baseChangeAutomorphism {C : Type*} [Category C] {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (u : X ⟶ X) (hu : u ≫ f = f) : P ⟶ P :=
  h.lift (fst ≫ u) snd (by rw [Category.assoc, hu, h.w])

theorem baseChangeAutomorphism_fst {C : Type*} [Category C] {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (u : X ⟶ X) (hu : u ≫ f = f) : baseChangeAutomorphism h u hu ≫ fst = fst ≫ u := h.lift_fst _ _ _

theorem baseChangeAutomorphism_snd {C : Type*} [Category C] {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (u : X ⟶ X) (hu : u ≫ f = f) : baseChangeAutomorphism h u hu ≫ snd = snd := h.lift_snd _ _ _

theorem isIso_baseChangeAutomorphism {C : Type*} [Category C] {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (u : X ⟶ X) [IsIso u] (hu : u ≫ f = f) : IsIso (baseChangeAutomorphism h u hu) := by
  have hv : inv u ≫ f = f := by rw [IsIso.inv_comp_eq, hu]
  refine ⟨⟨baseChangeAutomorphism h (inv u) hv, ?_, ?_⟩⟩ <;> apply h.hom_ext <;>
    simp only [Category.assoc, baseChangeAutomorphism_fst, baseChangeAutomorphism_snd, Category.id_comp, IsIso.hom_inv_id, IsIso.inv_hom_id,
      Category.comp_id] <;> rw [← Category.assoc, baseChangeAutomorphism_fst, Category.assoc] <;> simp

theorem iso_four {c : IsogenyCorrespondence.Cy} {w : c.D.I} {j : ℕ} (J : IsogenyCorrespondence.HeckeCorrespondenceScheme c.toCx w j) (T : MiddleDegreeVanishing.GenericallyEtaleCorrespondence c.A) (h₁ : IsIso J.c₁)
    (h₂ : IsIso J.c₂) (hB : IsogenyCorrespondence.IsBaseChangeHeckeCorr J T) : IsIso T.d₁ ∧ IsIso T.d₂ := by
  obtain ⟨b, hb, e1⟩ := hB
  have ic2 : IsIso T.c₂ := snd_iso hb
  have id2 : IsIso T.d₂ := snd_iso T.sq₂
  have hv : (inv J.c₂ ≫ J.c₁) ≫ c.S.f = c.S.f := by rw [Category.assoc, J.ov, IsIso.inv_hom_id_assoc]
  have iw := isIso_baseChangeAutomorphism c.sq _ hv
  have ec1 : T.c₁ = T.c₂ ≫ baseChangeAutomorphism c.sq _ hv := by
    apply c.sq.hom_ext
    · rw [e1, Category.assoc, baseChangeAutomorphism_fst, ← Category.assoc, ← hb.w, Category.assoc, IsIso.hom_inv_id_assoc]
    · rw [T.ov, Category.assoc, baseChangeAutomorphism_snd]
  have ic1 : IsIso T.c₁ := by rw [ec1]; infer_instance
  have hu : (inv T.c₂ ≫ T.c₁) ≫ c.A.f = c.A.f := by rw [Category.assoc, T.ov, IsIso.inv_hom_id_assoc]
  have iu := isIso_baseChangeAutomorphism c.A.sqe _ hu
  have ed1 : T.d₁ = T.d₂ ≫ baseChangeAutomorphism c.A.sqe _ hu := by
    apply c.A.sqe.hom_ext
    · rw [T.w₁, Category.assoc, baseChangeAutomorphism_fst, ← Category.assoc, ← T.sq₂.w, Category.assoc, IsIso.hom_inv_id_assoc]
    · rw [ambientCorrespondence_legs_comp_fe, Category.assoc, baseChangeAutomorphism_snd]
  refine ⟨?_, id2⟩
  rw [ed1]; infer_instance

end IwahoriGenericPoints
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing Matrix
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
structure HeckeCorrAtLevel {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) {ω : Coc S.X} {l : ℕ}
    (c : UniformisedCompactification.Cor l S.f ω) : Type 1 where
  i' : Lev D
  S' : Sh i' s₀
  e : c.Y ≅ S'.X
  δ : D.G
  π : i.K →* c.Δ
  ok : i'.Ok s₀
  t_eq : i'.t = i.t
  mu : IsUnit (i'.m : R)
  le : i'.K ≤ i.K
  nrm : ∀ a ∈ i.K, ∀ x ∈ i'.K, a * x * a⁻¹ ∈ i'.K
  conj : ∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K
  int : ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ
  hk₁ : HeckePointDescription S S' 1 (e.inv ≫ c.p₁)
  hk₂ : HeckePointDescription S S' δ (e.inv ≫ c.p₂)
  hkσ : ∀ a : i.K, HeckePointDescription S' S' (a.1⁻¹) (e.inv ≫ c.σ (π a) ≫ e.hom)
  sub : ∀ x ∈ c.Δ', ∃ a : i.K, π a = x ∧ δ⁻¹ * a.1 * δ ∈ i.K
def SmoothModelWithCorrVanishing (dimX p : ℕ) (D : Dat k) (i : Lev D) (sQ : 𝓞 k →+* (AlgebraicClosure ℚ)) (σ : AlgebraicClosure ℚ →+* ℂ) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDedekindDomain R) (ψ : R →+* (AlgebraicClosure ℚ)) (s₀ : 𝓞 k →+* R) (S : Sh i s₀)
    (ω : Coc S.X) (𝒞 : Type) (c : 𝒞 → UniformisedCompactification.Cor p S.f ω) (_ : ∀ x, HeckeCorrAtLevel S (c x)),
    Function.Injective ψ ∧ ψ.comp s₀ = sQ ∧ Algebra.FiniteType ℤ R ∧ i.Ok s₀ ∧ SmoothOfRelativeDimension dimX S.f ∧
    (∃ (SC : Sh i ((σ.comp ψ).comp s₀)) (jM : SC.M ⟶ S.M) (j : SC.X ⟶ S.X), IsPullback j SC.f S.f (spm (σ.comp ψ)) ∧
      j ≫ S.c = SC.c ≫ jM ∧ ∀ (T : Type) [CommRing T] (s : ℂ →+* T) (u : NaiveModuliObject i T),
        SC.pt s u ≫ jM = S.pt (s.comp (σ.comp ψ)) u) ∧
    ∃ r : R, r ≠ 0 ∧ ∀ (ℓ : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (ρ : R →+* κ),
      ℓ.Prime → (ℓ : κ) = 0 → ρ r ≠ 0 → ∀ (Z : SmallScheme₄) (h : Z ⟶ Sp κ) (a : Z ⟶ S.X), IsPullback a h S.f (spm ρ) →
        ∃ U₀ : Z.Opens, (∀ (z : Sp κ ⟶ Z) (v : NaiveModuliObject i κ), z ≫ h = 𝟙 _ → z ≫ a ≫ S.c = S.pt ρ v →
          (⊤ ≤ z ⁻¹ᵁ U₀ ↔ Nat.card {x : v.X.P κ // ℓ • x = 0} = ℓ ^ D.g)) ∧ UniformisedCompactification.IsFibreCompactification p dimX h U₀ ∧
          ∀ (Y : SmallScheme₄) (π₀ : Y ⟶ U₀.toScheme) [IsFinite π₀] [Etale π₀], (∀ x, UnitaryCusps.CoverCompatibleWithCorrespondence (c x) ρ h a (π₀ ≫ U₀.ι)) →
            UnitaryCusps.VanPush p dimX U₀ π₀
def V4AllY : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UnitaryLift.Unr F → ∀ (c : IwahoriModel.UnitaryPELSetting F)
  (sQ : 𝓞 c.k →+* AlgebraicClosure ℚ) (σ : AlgebraicClosure ℚ →+* ℂ), σ.comp sQ = c.sC → ∀ p : ℕ, p.Prime →
  ∃ t : ℕ, ∃ ht : 4 ≤ t, ∃ m : ℕ, 0 < m ∧ ∀ (n : ℕ) (hn : 4 * Rank.r + 10 ≤ n), m ∣ n →
    SmoothModelWithCorrVanishing (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) p c.D (principalLevel₃ c.D n t (by omega) ht) sQ σ
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂ Trait IsProj EtaleHypercohomology done)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (SmoothAmbientOverTrait GenericallyEtaleCorrespondence CorrespondenceBaseChange₂ HasImagQuadraticSplitAtTwo IsHecke KillsBelow ProdAt Reps SplitsCompletelyIn)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ IsLocalUnitaryEmbedding unitaryProductLevel₂)
open _root_.ArithmeticGroupCohomology (IsLev Level)
open IwahoriModel.SG (Dat Lev Sh NaiveModuliObject PELLocalDataAtPlace OvL ValuedInNumberField HeckePointDescription)
abbrev TraitSchemeProperty : Type 1 := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (n : ℕ), SmoothAmbientOverTrait O K n → Prop
def Spread (Φ : TraitSchemeProperty) : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (ψ : R →+* AlgebraicClosure ℚ),
  Function.Injective ψ → ∀ ⦃X U : SmallScheme₂⦄ (f : X ⟶ Sp R), IsProj f → ∀ (j : U ⟶ X) [IsOpenImmersion j] (n : ℕ)
  [SmoothOfRelativeDimension n (j ≫ f)], ∃ r : R, r ≠ 0 ∧
  ∀ (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) [Trait 𝒪 (AlgebraicClosure ℚ)] (ρ : R →+* 𝒪), 𝒪.subtype.comp ρ = ψ →
  IsUnit (ρ r) → ∀ (A : SmoothAmbientOverTrait 𝒪 (AlgebraicClosure ℚ) n) (a : A.X ⟶ U), IsPullback a A.f (j ≫ f) (specMapOfRingHom₂ ρ) → Φ _ _ n A
structure TowerBaseData : Type 1 where
  k : Type
  [fk : Field k]
  [nk : NumberField k]
  D : Dat k
  L : SplitPlaceIdempotents D.O D.I
  O₀ : Type
  [cr : CommRing O₀]
  [dom : IsDomain O₀]
  [dvr : IsDiscreteValuationRing O₀]
  [cz : CharZero O₀]
  s₀ : 𝓞 k →+* O₀
  inj : Function.Injective s₀
  ov : OvL L s₀
  𝒪 : ValuationSubring (AlgebraicClosure ℚ)
  [tr : Trait 𝒪 (AlgebraicClosure ℚ)]
  r : O₀ →+* 𝒪
  [loc : IsLocalHom r]
  rinj : Function.Injective r
  alg : ∀ x : AlgebraicClosure ℚ, IsAlgebraic (𝒪.subtype.comp r).range x
  nf : ValuedInNumberField r
  lws : ∀ w, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (v : AutomorphyLiftingStatement.Pl E), Nonempty (PELLocalDataAtPlace D L w v)
attribute [instance] TowerBaseData.fk TowerBaseData.nk TowerBaseData.cr TowerBaseData.dom TowerBaseData.dvr TowerBaseData.cz TowerBaseData.tr TowerBaseData.loc
structure TowerLevelModel (b : TowerBaseData) (i : Lev b.D) (dm : ℕ) : Type 1 where
  ok : i.Ok b.s₀
  hn : ¬ b.L.l ∣ i.n
  ht : ¬ b.L.l ∣ i.t
  hm : ¬ b.L.l ∣ i.m
  S : Sh i b.s₀
  [sm : SmoothOfRelativeDimension dm S.f]
  Xb : SmallScheme₂
  fb : Xb ⟶ Sp b.O₀
  proj : IsProj fb
  j : S.X ⟶ Xb
  [op : IsOpenImmersion j]
  jf : j ≫ fb = S.f
  A : SmoothAmbientOverTrait b.𝒪 (AlgebraicClosure ℚ) dm
  a : A.X ⟶ S.X
  sq : IsPullback a A.f S.f (specMapOfRingHom₂ b.r)
attribute [instance] TowerLevelModel.sm TowerLevelModel.op
namespace TowerLevelModel
variable {b : TowerBaseData} {i : Lev b.D} {dm : ℕ} (X : TowerLevelModel b i dm)
abbrev cx : IsogenyCorrespondence.Cx := ⟨b.k, b.D, i, b.L, b.O₀, b.s₀, b.inj, X.ok, b.ov, X.hn, X.ht, X.hm, X.S, dm, X.Xb, X.fb, X.proj, X.j, X.jf⟩
abbrev cy : IsogenyCorrespondence.Cy := ⟨X.cx, AlgebraicClosure ℚ, b.𝒪, b.r, b.rinj, b.alg, inferInstance, b.nf, b.lws, X.A, X.a, X.sq⟩
def IsOrd (U : X.A.Xs.Opens) : Prop := ∀ (x : X.A.Pts) (u : NaiveModuliObject i X.cy.κ), X.cy.AtK x u →
  (x.pt ∈ U ↔ Nat.card {y : u.X.P X.cy.κ // b.L.l • y = 0} = b.L.l ^ b.D.g)
end TowerLevelModel
structure BoundaryCoverVanishingData {b : TowerBaseData} {i : Lev b.D} {dm : ℕ} (X : TowerLevelModel b i dm) (p : ℕ) (U₀ : X.A.Xs.Opens) : Type 1 where
  R : Type
  [cr : CommRing R]
  [dd : IsDedekindDomain R]
  sR : 𝓞 b.k →+* R
  inj : Function.Injective sR
  ok : i.Ok sR
  S : Sh i sR
  ρ : R →+* b.O₀
  ρs : ρ.comp sR = b.s₀
  loc : ∃ M₀ : Submonoid R, @IsLocalization R _ M₀ b.O₀ _ ρ.toAlgebra
  j : X.S.X ⟶ S.X
  sq : IsPullback j X.S.f S.f (specMapOfRingHom₂ ρ)
  at_iff : ∀ (T : Type) [CommRing T] (s : b.O₀ →+* T) (x : Sp T ⟶ X.S.X) (u : NaiveModuliObject i T), x ≫ X.S.f = specMapOfRingHom₂ s →
    (X.cx.IsObjectAtPoint s x u ↔ x ≫ j ≫ S.c = S.pt (s.comp ρ) u)
  ω : _root_.UnitaryShimuraModels.Coc S.X
  𝒞 : Type
  c : 𝒞 → UniformisedCompactification.Cor p S.f ω
  hk : ∀ x, IwahoriModel.SG.HeckeCorrAtLevel S (c x)
  van : ∀ (Y : SmallScheme₂) (π₀ : Y ⟶ U₀.toScheme) [IsFinite π₀] [Etale π₀],
    (∀ x, UnitaryCusps.CoverCompatibleWithCorrespondence (c x) (X.cy.sκ.comp ρ) X.A.fs (X.cy.ia ≫ j) (π₀ ≫ U₀.ι)) → UnitaryCusps.VanPush p dm U₀ π₀
attribute [instance] BoundaryCoverVanishingData.cr BoundaryCoverVanishingData.dd
structure Tower (p : ℕ) (ι : Type) [Fintype ι] (Φ : TraitSchemeProperty) : Type 1 where
  b : TowerBaseData
  E : Type
  [fE : Field E]
  [nE : NumberField E]
  w : ι → b.D.I
  v : ι → AutomorphyLiftingStatement.Pl E
  lw : ∀ a, PELLocalDataAtPlace b.D b.L (w a) (v a)
  cov : ∀ u, ∃! a, u = w a ∨ u = b.L.c (w a)
  comm : ∀ a a', a ≠ a' → ∀ x y, Commute ((lw a).inc x) ((lw a').inc y)
  off : ∀ a a', a ≠ a' → ∀ y, (lw a').ι₁ y ∈ (lw a).Vo ∧ (lw a').ι₂ y ∈ (lw a).Vo
  ne : Nonempty ι
  pu : IsUnit (p : b.O₀)
  i₀ : Lev b.D
  i : Lev b.D
  t_eq : i.t = i₀.t
  le : i.K ≤ i₀.K
  X₀ : TowerLevelModel b i₀ (Rank.r ^ 2 * Fintype.card ι)
  X : TowerLevelModel b i (Rank.r ^ 2 * Fintype.card ι)
  π : X.S.X ⟶ X₀.S.X
  hk : HeckePointDescription X₀.S X.S 1 π
  [fin : IsFinite π]
  [et : Etale π]
  [sur : Surjective π]
  obj : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (s : b.O₀ →+* T) (x : Sp T ⟶ X.S.X) (u : NaiveModuliObject i T)
    (u₀ : NaiveModuliObject i₀ T), X.cx.IsObjectAtPoint s x u → X₀.cx.IsObjectAtPoint s (x ≫ π) u₀ → ∃ θ : UnitaryShimuraModels.AbS.Hom u.X u₀.X, IsIso (UnitaryShimuraModels.AbS.Hom.m θ) ∧
      _root_.UnitaryShimuraModels.IsOrderLinearHom u.ι u₀.ι θ ∧ Mult (IsogenyCorrespondence.pcl u) (IsogenyCorrespondence.pcl u₀) θ 1
  Δ : Type
  [grp : Group Δ]
  [finΔ : Finite Δ]
  isPGroup₂ : IsPGroup p Δ
  σ : Δ → (X.S.X ⟶ X.S.X)
  gal : UniformisedCompactification.IsGal π σ
  πA : X.A.X ⟶ X₀.A.X
  sqA : IsPullback X.a πA π X₀.a
  ovA : πA ≫ X₀.A.f = X.A.f
  πs : X.A.Xs ⟶ X₀.A.Xs
  sqs : IsPullback X.A.i πs πA X₀.A.i
  ovs : πs ≫ X₀.A.fs = X.A.fs
  U₀ : X₀.A.Xs.Opens
  ord₀ : X₀.IsOrd U₀
  ord : X.IsOrd (πs ⁻¹ᵁ U₀)
  meet : ∀ U : Set X.A.Xs, IsClopen U → U.Nonempty → ∃ x : X.A.Pts, x.pt ∈ U ∧ x.pt ∈ πs ⁻¹ᵁ U₀
  cpt : UniformisedCompactification.IsFibreCompactification p (Rank.r ^ 2 * Fintype.card ι) X₀.A.fs U₀
  cvd : BoundaryCoverVanishingData X₀ p U₀
  spc : Φ _ _ _ X₀.A
attribute [instance] Tower.fE Tower.nE Tower.fin Tower.et Tower.sur Tower.grp Tower.finΔ
def Tower.IsTraitHeckeCorrespondence {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty} (W : Tower p ι Φ) (T : ι → ℕ → GenericallyEtaleCorrespondence W.X.A) : Prop :=
  ∀ a j, 1 ≤ j → j ≤ 2 * Rank.r → ∃ J : IsogenyCorrespondence.HeckeCorrespondenceScheme W.X.cx (W.w a) j, IsogenyCorrespondence.IsBaseChangeHeckeCorr (c := W.X.cy) J (T a j)
def TowerCohomologicalInput (Φ : ℕ → TraitSchemeProperty) : Prop := ∀ d : ℕ, ∃ N : ℕ, ∀ (p k : ℕ), p.Prime → 0 < k → ∀ (ι : Type) [Fintype ι],
  Fintype.card ι = d → ∀ (W : Tower p ι (Φ p)) (T : ι → ℕ → GenericallyEtaleCorrespondence W.X.A), W.IsTraitHeckeCorrespondence T → ∀ b : ℤ, b < (Rank.r ^ 2 * d : ℕ) →
  ∀ (R : Type) [CommRing R] (ρ : R →+* Module.End (ZMod (p ^ k)) (EtaleHypercohomology (done (ZMod (p ^ k)) W.X.A.Xe) b)) (t : ι → ℕ → R),
  (∀ a, t a 0 = 1) → (∀ a j, 1 ≤ j → j ≤ 2 * Rank.r → IsHecke (ZMod (p ^ k)) (T a j).d₁ (T a j).d₂ b (ρ (t a j))) →
  ρ ((∏ a, UnitaryVanishing.genericHeckeElement₂ W.b.L.l (t a)) ^ N) = 0
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def IsNormalFiniteIndexIn {G : Type} [Group G] (K' K : Subgroup G) : Prop :=
  K' ≤ K ∧ (∀ k ∈ K, ∀ x ∈ K', k * x * k⁻¹ ∈ K') ∧ (K'.subgroupOf K).FiniteIndex
def CofinalTwoNormalSteps (g : UnitarySimilitudeGroupData₂ F) : Prop := ∀ (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (p m : ℕ), IsLev J → p.Prime →
  0 < m → ∃ (n : ℕ) (B : Set (Pl F)), 0 < n ∧ m ∣ n ∧ B.Finite ∧ ∀ J', IsLev J' → UnitaryVanishing.DeepAt p J' J →
    ∃ (e : ℕ) (J'' : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))), IsLev J'' ∧
      (∀ w ∉ B, J' w = SymplecticTransfer.IntegralGLSubgroup w _ ∧ J'' w = SymplecticTransfer.IntegralGLSubgroup w _) ∧ IsNormalFiniteIndexIn (unitaryProductLevel₂ J'') (unitaryProductLevel₂ J') ∧
      IsNormalFiniteIndexIn ((g.K (n * p ^ e)).comap g.ε) (unitaryProductLevel₂ J'')
def TowerGeometricDataExists : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], HasImagQuadraticSplitAtTwo F → UnitaryLift.Unr F → ∃ g : UnitarySimilitudeGroupData₂ F, CofinalTwoNormalSteps g ∧
  ∀ (p : ℕ) (Φ : TraitSchemeProperty), p.Prime → Spread Φ → ∃ m : ℕ, 0 < m ∧ ∀ n, 0 < n → m ∣ n → ∃ bad : Finset ℕ,
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → SplitsCompletelyIn F ℓ →
  ∀ (ι : Type) [Fintype ι] (w : ι → Pl F) (j : ∀ v, GL (Fin (2 * Rank.r)) (Fv F (w v)) →* UUa F), Reps ℓ w →
  (∀ v, IsLocalUnitaryEmbedding (w v) (j v)) → Fintype.card ι = Fintype.card (InfinitePlace F) ∧ ∀ e : ℕ,
  (∀ v, ProdAt (g.ε.comp (j v)) (UnitarySimilitudeShimura.KOs (w v) (2 * Rank.r)) (g.K (n * p ^ e))) ∧
  ∃ (W : Tower p ι Φ) (T : ι → ℕ → GenericallyEtaleCorrespondence W.X.A) (V : UniformisedComplexVariety g (n * p ^ e)) (σ : AlgebraicClosure ℚ →+* ℂ) (b' : V.X ⟶ W.X.A.Xe)
    (c : ∀ v i, CorrespondenceBaseChange₂ (T v i).d₁ (T v i).d₂ b'), W.b.L.l = ℓ ∧ W.IsTraitHeckeCorrespondence T ∧ IsPullback b' (V.j ≫ V.f) W.X.A.fe (specMapOfRingHom₂ σ) ∧
    (∀ v i, (c v i).c₁ ≫ V.j ≫ V.f = (c v i).c₂ ≫ V.j ≫ V.f) ∧
    ∀ v i, 1 ≤ i → i ≤ 2 * Rank.r → ∃ δ, IsUniformiserDiagonal (w v) i δ ∧ V.IsHeckeCorrespondence (g.ε (j v δ)) (c v i).c₁ (c v i).c₂
def VanOfT : Prop := ∀ Φ : ℕ → TraitSchemeProperty, TowerGeometricDataExists → UnitaryVanishing.MainZ → (∀ p, p.Prime → Spread (Φ p)) → TowerCohomologicalInput Φ → UnitaryVanishing.Van
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
open IwahoriModel.SG (Dat Lev Sh NaiveModuliObject PELLocalDataAtPlace HeckePointDescription InfiniteLevelPoint Rel)
open _root_.UnitaryShimuraModels (IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS (Hom)
def MovesLatticePrimeToL (b : TowerBaseData) (δ : b.D.G) : Prop :=
  ∃ M : ℕ, ¬ b.L.l ∣ M ∧ ∀ y ∈ b.D.Λ, M • δ • y ∈ b.D.Λ ∧ M • δ⁻¹ • y ∈ b.D.Λ
def HeckeCorrCompatPrimeToL : Prop := ∀ (b : TowerBaseData) (i i' : Lev b.D) (dm : ℕ) (X : TowerLevelModel b i dm) (X' : TowerLevelModel b i' dm) (w : b.D.I) (E : Type) [Field E]
  [NumberField E] (v : AutomorphyLiftingStatement.Pl E) (lw : PELLocalDataAtPlace b.D b.L w v) (δ : b.D.G) (a : X'.S.X ⟶ X.S.X) [IsFinite a] [Etale a] (j : ℕ)
  (J' : IsogenyCorrespondence.HeckeCorrespondenceScheme X'.cx w j) (J : IsogenyCorrespondence.HeckeCorrespondenceScheme X.cx w j), 1 ≤ j → j ≤ 2 * Rank.r → i'.t = i.t → HeckePointDescription X.S X'.S δ a →
  (∀ x ∈ i'.K, δ⁻¹ * x * δ ∈ i.K) → (∀ g, Commute δ (lw.inc g)) → MovesLatticePrimeToL b δ →
  ∃ m : J'.C ⟶ J.C, IsPullback m J'.c₂ J.c₂ a ∧ m ≫ J.c₁ = J'.c₁ ≫ a ∧
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : b.O₀ →+* Ω), Function.Injective s →
      ∀ g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, ∀ (z : Sp Ω ⟶ J'.C) (p p' q q' : InfiniteLevelPoint b.D (s.comp b.s₀)),
      IsogenyCorrespondence.IsPt J' s (lw.inc g) z p p' → Rel δ p q → Rel δ p' q' → IsogenyCorrespondence.IsPt J s (lw.inc g) (z ≫ m) q q') ∧
    ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (s : b.O₀ →+* T) (z : Sp T ⟶ J'.C) (u' u₁' : NaiveModuliObject i' T)
      (φ' : Hom u'.X u₁'.X) (u u₁ : NaiveModuliObject i T) (φ : Hom u.X u₁.X), J'.Rep s z u' u₁' φ' → J.Rep s (z ≫ m) u u₁ φ →
      ∃ (N : ℕ) (ψ : Hom u'.X u.X) (ψ₁ : Hom u₁'.X u₁.X) (χ : Hom u.X u'.X) (χ₁ : Hom u₁.X u₁'.X), ¬ b.L.l ∣ N ∧
        IsOrderLinearHom u'.ι u.ι ψ ∧ IsOrderLinearHom u₁'.ι u₁.ι ψ₁ ∧ Hom.comp χ ψ = N • Hom.id _ ∧ Hom.comp χ₁ ψ₁ = N • Hom.id _ ∧
        Hom.comp ψ₁ φ' = Hom.comp φ ψ
def OrdinaryCoverHeckeCompatible {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty} (W : Tower p ι Φ) {Y : SmallScheme₂} (π₀ : Y ⟶ W.U₀.toScheme) : Prop :=
  ∀ (i' : Lev W.b.D) (X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)) (δ : W.b.D.G) (a₁ a₂ : X'.S.X ⟶ W.X₀.S.X)
    [IsFinite a₁] [Etale a₁] [IsFinite a₂] [Etale a₂] (q₁ q₂ : X'.A.Xs ⟶ W.X₀.A.Xs), i'.t = W.i₀.t → i'.K ≤ W.i₀.K →
    (∀ x ∈ i'.K, δ⁻¹ * x * δ ∈ W.i₀.K) → (∀ a g, Commute δ ((W.lw a).inc g)) → MovesLatticePrimeToL W.b δ →
    HeckePointDescription W.X₀.S X'.S 1 a₁ → HeckePointDescription W.X₀.S X'.S δ a₂ → q₁ ≫ W.X₀.cy.ia = X'.cy.ia ≫ a₁ → q₂ ≫ W.X₀.cy.ia = X'.cy.ia ≫ a₂ →
    q₁ ≫ W.X₀.A.fs = X'.A.fs → q₂ ≫ W.X₀.A.fs = X'.A.fs →
    ∃ (P : SmallScheme₂) (e : P ⟶ X'.A.Xs) (ψ₁ ψ₂ : P ⟶ Y), IsPullback ψ₁ e (π₀ ≫ W.U₀.ι) q₁ ∧ IsPullback ψ₂ e (π₀ ≫ W.U₀.ι) q₂ ∧
      ∀ k ∈ W.i₀.K, ∀ (σ : X'.S.X ⟶ X'.S.X) [IsIso σ] (σs : X'.A.Xs ⟶ X'.A.Xs), δ⁻¹ * k * δ ∈ W.i₀.K →
        (∀ x ∈ i'.K, k⁻¹ * x * k ∈ i'.K) → (∀ a g, Commute k ((W.lw a).inc g)) → HeckePointDescription X'.S X'.S k σ → σ ≫ a₁ = a₁ →
        σ ≫ a₂ = a₂ → σs ≫ X'.cy.ia = X'.cy.ia ≫ σ → σs ≫ X'.A.fs = X'.A.fs →
        ∀ τ : P ⟶ P, τ ≫ e = e ≫ σs → τ ≫ ψ₁ = ψ₁ → τ ≫ ψ₂ = ψ₂
def TowerVan : Prop := ∀ (p : ℕ) (ι : Type) [Fintype ι] (Φ : TraitSchemeProperty) (W : Tower p ι Φ) (Y : SmallScheme₂) (π₀ : Y ⟶ W.U₀.toScheme)
  [IsFinite π₀] [Etale π₀], OrdinaryCoverHeckeCompatible W π₀ → UnitaryCusps.VanPush p (Rank.r ^ 2 * Fintype.card ι) W.U₀ π₀
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
open IwahoriModel.SG (Dat Lev Sh NaiveModuliObject PELLocalDataAtPlace HeckePointDescription InfiniteLevelPoint Rel)
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ jA HasStepTypesAtClosedPoint IsCell SIw)
variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}
abbrev Tower.Fam (W : Tower p ι Φ) {i : Lev W.b.D} (X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)) : Type 1 :=
  ∀ a j, j ≤ 2 * Rank.r → IsogenyCorrespondence.HeckeCorrespondenceScheme X.cx (W.w a) j
open Classical in
abbrev Tower.cz (W : Tower p ι Φ) {i : Lev W.b.D} (X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)) (J : W.Fam X) : AllPlacesAboveLSetting where
  toCy := X.cy
  ι := ι
  w := W.w
  E := W.E
  v := W.v
  lw := W.lw
  inc := MonoidHom.noncommPiCoprod (fun a => (W.lw a).inc) fun a a' h x y => W.comm a a' h x y
  inc_one _ _ := MonoidHom.noncommPiCoprod_mulSingle _ _ _
  off := W.off
  rep u := (W.cov u).exists
  sep a a' h := ⟨fun e => h ((W.cov (W.w a)).unique (Or.inl rfl) (Or.inl e)),
    fun e => h ((W.cov (W.w a)).unique (Or.inl rfl) (Or.inr e))⟩
  hdm := rfl
  J := J
structure Tower.IsHeckeMapPrimeToL (W : Tower p ι Φ) {i i' : Lev W.b.D} (X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι))
    (X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)) (δ : W.b.D.G) (a : X'.S.X ⟶ X.S.X) : Prop where
  fin : IsFinite a
  et : Etale a
  t_eq : i'.t = i.t
  hk : HeckePointDescription X.S X'.S δ a
  conj : ∀ x ∈ i'.K, δ⁻¹ * x * δ ∈ i.K
  comm : ∀ v g, Commute δ ((W.lw v).inc g)
  int : MovesLatticePrimeToL W.b δ
def Tower.IsHeckeTranslateMap (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {S : Set (ι × ℕ)} (Y : FlagLevelScheme (W.cz X J) S)
    (Y' : FlagLevelScheme (W.cz X' J') S) (δ : W.b.D.G) (m : Y'.C ⟶ Y.C) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : W.b.O₀ →+* Ω) (z : Sp Ω ⟶ Y'.C) (q q' : InfiniteLevelPoint W.b.D (s.comp W.b.s₀)),
    Function.Injective s → Y'.toXL₀.IsLevelPointOf s z q → Rel δ q q' → Y.toXL₀.IsLevelPointOf s (z ≫ m) q'
def LevelSchemeHeckeCompatible : Prop := ∀ (p : ℕ) (ι : Type) [Fintype ι] (Φ : TraitSchemeProperty) (W : Tower p ι Φ) (i i' : Lev W.b.D)
  (X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)) (X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)) (J : W.Fam X) (J' : W.Fam X')
  (S : Set (ι × ℕ)) (Y : FlagLevelScheme (W.cz X J) S) (Y' : FlagLevelScheme (W.cz X' J') S) (δ : W.b.D.G) (a : X'.S.X ⟶ X.S.X), S ⊆ SIw ι →
  W.IsHeckeMapPrimeToL X X' δ a → ∃ m : Y'.C ⟶ Y.C, IsPullback m Y'.π Y.π a ∧ W.IsHeckeTranslateMap Y Y' δ m
def StepTypesPreserved : Prop := ∀ (p : ℕ) (ι : Type) [Fintype ι] (Φ : TraitSchemeProperty) (W : Tower p ι Φ) (i i' : Lev W.b.D)
  (X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)) (X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)) (J : W.Fam X) (J' : W.Fam X')
  (Jf : ι → Finset ℕ) (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (δ : W.b.D.G) (a : X'.S.X ⟶ X.S.X)
  (m : Y'.C ⟶ Y.C) (A : ι → Finset ℕ × Finset ℕ), UnitaryVanishing.OkJ Jf → (∀ v, ∀ b ∈ (A v).1 ∪ (A v).2, b ∈ Jf v ∧ b + 1 ∈ Jf v) →
  W.IsHeckeMapPrimeToL X X' δ a → m ≫ Y.π = Y'.π ≫ a → W.IsHeckeTranslateMap Y Y' δ m →
  ∀ x : Sp X'.cy.κ ⟶ Y'.C, x ≫ Y'.toXL₀.f = specMapOfRingHom₂ X'.cy.sκ →
    (HasStepTypesAtClosedPoint (c := W.cz X' J') (Jf := Jf) Y' A x ↔ HasStepTypesAtClosedPoint (c := W.cz X J) (Jf := Jf) Y A (x ≫ m))
def extA (ι : Type) : ι → Finset ℕ × Finset ℕ := fun _ => (Finset.range Rank.r, Finset.Ico Rank.r (2 * Rank.r))
def ExtFin : Prop := ∀ (c : AllPlacesAboveLSetting) (Y : FlagLevelScheme c (sJ fun _ => jA)) (V : Y.C.Opens) (U : c.A.Xs.Opens) (Ys : SmallScheme₂) (e : Ys ⟶ V)
  (π' : Ys ⟶ c.A.Xs), IsCell (Jf := fun _ => jA) Y (extA c.ι) V → (∀ (x : c.A.Pts) (u : NaiveModuliObject c.i c.κ), c.toCy.AtK x u →
    (x.pt ∈ U ↔ Nat.card {y : u.X.P c.κ // c.L.l • y = 0} = c.L.l ^ c.D.g)) →
  IsPullback e π' (V.ι ≫ Y.π) c.toCy.ia → ∃ π₀ : Ys ⟶ U.toScheme, π₀ ≫ U.ι = π' ∧ IsFinite π₀ ∧ Etale π₀
def ExtremeCellHeckeCompatible : Prop := ∀ (p : ℕ) (ι : Type) [Fintype ι] (Φ : TraitSchemeProperty) (W : Tower p ι Φ) (J₀ : W.Fam W.X₀)
  (Y₀ : FlagLevelScheme (W.cz W.X₀ J₀) (sJ fun _ => jA)) (V₀ : Y₀.C.Opens) (Ys₀ : SmallScheme₂) (e₀ : Ys₀ ⟶ V₀) (π₀ : Ys₀ ⟶ W.U₀.toScheme),
  IsCell (c := W.cz W.X₀ J₀) (Jf := fun _ => jA) Y₀ (extA ι) V₀ → IsPullback e₀ (π₀ ≫ W.U₀.ι) (V₀.ι ≫ Y₀.π) W.X₀.cy.ia →
  OrdinaryCoverHeckeCompatible W π₀
def ExtremeCellVanishingPullback : Prop := ∀ (p : ℕ) (ι : Type) [Fintype ι] (Φ : TraitSchemeProperty) (W : Tower p ι Φ) (J : W.Fam W.X)
  (Y : FlagLevelScheme (W.cz W.X J) (sJ fun _ => jA)) (V : Y.C.Opens) (Ys : SmallScheme₂) (e : Ys ⟶ V) (π' : Ys ⟶ W.X.A.Xs),
  IsCell (c := W.cz W.X J) (Jf := fun _ => jA) Y (extA ι) V → IsPullback e π' (V.ι ≫ Y.π) W.X.cy.ia →
  ∃ (Ys₀ : SmallScheme₂) (π₀ : Ys₀ ⟶ W.U₀.toScheme) (μ : Ys ⟶ Ys₀), IsFinite π₀ ∧ Etale π₀ ∧
    IsPullback μ π' (π₀ ≫ W.U₀.ι) W.πs ∧ UnitaryCusps.VanPush p (Rank.r ^ 2 * Fintype.card ι) W.U₀ π₀
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing.WeylMoveRepresentation
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open UnitaryVanishing
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

theorem mvW_one (W : Subs u) : mvW (1 : LocalGL₃ u) W = W := by
  ext y; simp [mvW]

theorem mvW_mul (g h : LocalGL₃ u) (W : Subs u) : mvW (g * h) W = mvW h (mvW g W) := by
  ext y; simp [mvW, Matrix.mulVec_mulVec]

theorem admU_one {j : ℕ} (N : PairAcrossCut j → Fin l) : IsUpperAdmissible (fun _ => (1 : Fin 3)) N :=
  fun _ h => absurd h (lt_irrefl _)

theorem admL_one {j : ℕ} (N : PairAcrossCut j → Fin l) : IsLowerAdmissible (fun _ => (1 : Fin 3)) N :=
  fun _ h => absurd h (lt_irrefl _)

theorem comp_adjacentTransposition_eq (τ : Ixh → Fin 3) (i : ℕ) (h : AtB τ i 1 1) : τ ∘ adjacentTransposition i = τ := by
  funext b
  simp only [Function.comp, adjacentTransposition]
  split_ifs with hi
  · rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; rw [(h ⟨i, hi.2⟩).2 rfl, (h ⟨i - 1, by omega⟩).1 (by simp; omega)]
    · subst h2; rw [(h ⟨i, hi.2⟩).2 rfl, (h ⟨i - 1, by omega⟩).1 (by simp; omega)]
    · rfl
  · rfl

theorem inPar_localPermutationMatrix (τ : Ixh → Fin 3) (σ : Equiv.Perm Ixh) (h : τ ∘ σ = τ) : InPar τ (localPermutationMatrix₂ u σ) := by
  intro a b hab
  have h1 : τ a = τ (σ⁻¹ a) := by simpa using congrFun h (σ⁻¹ a)
  show (σ⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u)) a b = 0
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  rw [if_neg]
  rintro rfl
  rw [← h1] at hab
  exact lt_irrefl _ hab

section ops
variable (u l) (hl : l ≠ 0) {A A' : Type} [AddCommGroup A] [AddCommGroup A'] (τ : Ixh → Fin 3)

theorem map_stU₂ (φ : A →+ A') (j : ℕ) (F : LocalGL₃ u → A) (g : LocalGL₃ u) :
    φ (stU u l hl τ j F g) = stU u l hl τ j (fun h => φ (F h)) g := by
  simp only [stU, map_sum]

theorem map_stL (φ : A →+ A') (j : ℕ) (F : LocalGL₃ u → A) (g : LocalGL₃ u) :
    φ (stL u l hl τ j F g) = stL u l hl τ j (fun h => φ (F h)) g := by
  simp only [stL, map_sum]

theorem map_stT (φ : A →+ A') (j : ℕ) (F : LocalGL₃ u → A) (g : LocalGL₃ u) :
    φ (stT u l hl τ j F g) = stT u l hl τ j (fun h => φ (F h)) g := by
  simp only [stT, stU, stS, map_add, map_sum]

theorem map_stK (φ : A →+ A') (j : ℕ) (F : LocalGL₃ u → A) (g : LocalGL₃ u) :
    φ (stK u l hl τ j F g) = stK u l hl τ j (fun h => φ (F h)) g := by
  simp only [stK, map_add, map_sum]

theorem stU_congr (j : ℕ) (F F' : LocalGL₃ u → A) (g : LocalGL₃ u)
    (h : ∀ N : PairAcrossCut j → Fin l, IsUpperAdmissible τ N → F (g * upR u l hl j N) = F' (g * upR u l hl j N)) :
    stU u l hl τ j F g = stU u l hl τ j F' g :=
  Finset.sum_congr rfl fun N hN => h N (Finset.mem_filter.1 hN).2

theorem stL_congr (j : ℕ) (F F' : LocalGL₃ u → A) (g : LocalGL₃ u)
    (h : ∀ N : PairAcrossCut j → Fin l, IsLowerAdmissible τ N → F (g * loR u l hl j N) = F' (g * loR u l hl j N)) :
    stL u l hl τ j F g = stL u l hl τ j F' g :=
  Finset.sum_congr rfl fun N hN => h N (Finset.mem_filter.1 hN).2

theorem stT_congr (i : ℕ) (F F' : LocalGL₃ u → A) (g : LocalGL₃ u)
    (hU : ∀ N : PairAcrossCut i → Fin l, IsUpperAdmissible τ N → F (g * upR u l hl i N) = F' (g * upR u l hl i N))
    (hS : ∀ N : PairAcrossCut i → Fin l, IsUpperAdmissible (τ ∘ adjacentTransposition i) N → NoMid N →
      F (g * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i))) =
        F' (g * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i)))) :
    stT u l hl τ i F g = stT u l hl τ i F' g := by
  unfold stT
  rw [stU_congr u l hl τ i F F' g hU]
  congr 1
  exact Finset.sum_congr rfl fun N hN => hS N (Finset.mem_filter.1 hN).2.1 (Finset.mem_filter.1 hN).2.2

theorem stK_congr (i : ℕ) (F F' : LocalGL₃ u → A) (g : LocalGL₃ u)
    (hU : ∀ N : PairAcrossCut i → Fin l, IsLowerAdmissible τ N → F (g * loT u l hl i N) = F' (g * loT u l hl i N))
    (hS : ∀ N : PairAcrossCut i → Fin l, IsLowerAdmissible (τ ∘ adjacentTransposition i) N → NoMid N →
      F (g * (localPermutationMatrix₂ u (adjacentTransposition i) * loR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i))) =
        F' (g * (localPermutationMatrix₂ u (adjacentTransposition i) * loR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i)))) :
    stK u l hl τ i F g = stK u l hl τ i F' g := by
  unfold stK
  congr 1
  · exact Finset.sum_congr rfl fun N hN => hU N (Finset.mem_filter.1 hN).2
  · exact Finset.sum_congr rfl fun N hN => hS N (Finset.mem_filter.1 hN).2.1 (Finset.mem_filter.1 hN).2.2

theorem stU_one_eq_of_filter (j : ℕ) (f F : LocalGL₃ u → A) (g : LocalGL₃ u)
    (hf : ∀ N : PairAcrossCut j → Fin l, f (g * upR u l hl j N) = if IsUpperAdmissible τ N then F (g * upR u l hl j N) else 0) :
    stU u l hl (fun _ => 1) j f g = stU u l hl τ j F g := by
  rw [stU, stU, Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun N _ => by rw [if_pos (admU_one N), hf]

theorem stL_one_eq_of_filter (j : ℕ) (f F : LocalGL₃ u → A) (g : LocalGL₃ u)
    (hf : ∀ N : PairAcrossCut j → Fin l, f (g * loR u l hl j N) = if IsLowerAdmissible τ N then F (g * loR u l hl j N) else 0) :
    stL u l hl (fun _ => 1) j f g = stL u l hl τ j F g := by
  rw [stL, stL, Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun N _ => by rw [if_pos (admL_one N), hf]

theorem stT_one_eq_of_filter (i : ℕ) (hτ : τ ∘ adjacentTransposition i = τ) (f F : LocalGL₃ u → A) (g : LocalGL₃ u)
    (hU : ∀ N : PairAcrossCut i → Fin l, f (g * upR u l hl i N) = if IsUpperAdmissible τ N then F (g * upR u l hl i N) else 0)
    (hS : ∀ N : PairAcrossCut i → Fin l, NoMid N → f (g * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i))) =
      if IsUpperAdmissible τ N then F (g * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i))) else 0) :
    stT u l hl (fun _ => 1) i f g = stT u l hl τ i F g := by
  unfold stT
  rw [stU_one_eq_of_filter u l hl τ i f F g hU]
  congr 1
  rw [stS, stS, hτ, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun N _ => ?_
  by_cases hN : NoMid N
  · rw [if_pos ⟨fun _ h => absurd h (lt_irrefl _), hN⟩, hS N hN]
    by_cases hA : IsUpperAdmissible τ N
    · rw [if_pos hA, if_pos ⟨hA, hN⟩]
    · rw [if_neg hA, if_neg fun h => hA h.1]
  · rw [if_neg fun h => hN h.2, if_neg fun h => hN h.2]

theorem stK_one_eq_of_filter (i : ℕ) (hτ : τ ∘ adjacentTransposition i = τ) (f F : LocalGL₃ u → A) (g : LocalGL₃ u)
    (hU : ∀ N : PairAcrossCut i → Fin l, f (g * loT u l hl i N) = if IsLowerAdmissible τ N then F (g * loT u l hl i N) else 0)
    (hS : ∀ N : PairAcrossCut i → Fin l, NoMid N → f (g * (localPermutationMatrix₂ u (adjacentTransposition i) * loR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i))) =
      if IsLowerAdmissible τ N then F (g * (localPermutationMatrix₂ u (adjacentTransposition i) * loR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i))) else 0) :
    stK u l hl (fun _ => 1) i f g = stK u l hl τ i F g := by
  unfold stK
  rw [hτ]
  congr 1
  · rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun N _ => by rw [if_pos (admL_one N), hU]
  · rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun N _ => ?_
    by_cases hN : NoMid N
    · rw [if_pos ⟨fun _ h => absurd h (lt_irrefl _), hN⟩, hS N hN]
      by_cases hA : IsLowerAdmissible τ N
      · rw [if_pos hA, if_pos ⟨hA, hN⟩]
      · rw [if_neg hA, if_neg fun h => hA h.1]
    · rw [if_neg fun h => hN h.2, if_neg fun h => hN h.2]

end ops
end UnitaryVanishing.WeylMoveRepresentation

namespace UnitaryVanishing.WeylMoveRepresentation
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (TraitValuation IntegralModel₂ ModelCorrespondence Cov DegreeFunctions DegreeSwap Sys lin)
open UnitaryVanishing
variable [Rank] {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}

section tow
variable (T : Tow v l)
theorem mv_mul (q : T.P) (a : ι) (g h : LocalGL₃ (v a)) : T.mv q a (g * h) = T.mv (T.mv q a g) a h := by
  simp only [Tow.mv, Pi.mulSingle_mul, T.act_mul]

theorem mv_one (q : T.P) (a : ι) : T.mv q a 1 = q := by
  rw [Tow.mv, Pi.mulSingle_one, T.act_one]

theorem W₁_mv_self (q : T.P) (a : ι) (h : LocalGL₃ (v a)) : T.W₁ (T.mv q a h) a = mvW h (T.W₁ q a) := by
  rw [Tow.mv, T.W₁_act, Pi.mulSingle_eq_same]

theorem W₂_mv_self (q : T.P) (a : ι) (h : LocalGL₃ (v a)) : T.W₂ (T.mv q a h) a = mvW h (T.W₂ q a) := by
  rw [Tow.mv, T.W₂_act, Pi.mulSingle_eq_same]

theorem W₁_mv_ne (q : T.P) (a a' : ι) (hne : a' ≠ a) (h : LocalGL₃ (v a)) : T.W₁ (T.mv q a h) a' = T.W₁ q a' := by
  rw [Tow.mv, T.W₁_act, Pi.mulSingle_eq_of_ne hne, WeylMoveRepresentation.mvW_one]

theorem W₂_mv_ne (q : T.P) (a a' : ι) (hne : a' ≠ a) (h : LocalGL₃ (v a)) : T.W₂ (T.mv q a h) a' = T.W₂ q a' := by
  rw [Tow.mv, T.W₂_act, Pi.mulSingle_eq_of_ne hne, WeylMoveRepresentation.mvW_one]
end tow

theorem parahoricSubgroup_anti (u : AutomorphyLiftingStatement.Pl E) (hl : l ≠ 0) {S S' : Set ℕ} (h : S' ⊆ S) : ParahoricSubgroup u l hl S ≤ ParahoricSubgroup u l hl S' :=
  inf_le_inf_left _ (biInf_mono fun _ hb => h hb)

theorem dcOp_translate_apply_one {G A : Type} [Group G] [AddCommGroup A] (H₁ H₂ : Subgroup G) (gg g : G) (f : G → A) :
    doubleCosetOperator₄ H₁ H₂ gg (fun y => f (g * y)) 1 = doubleCosetOperator₄ H₁ H₂ gg f g := by
  simp only [doubleCosetOperator₄, one_mul]

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : TraitValuation O} {n : ℕ}
  (G : GeometricHeckeSystem v l K ν n) (i : InnerVertexIndex ι) (d : InnerVertexIndex ι → ℕ) (p₀ : G.T.P)

def phi (g : LocalGL₃ (v i.1)) : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ := ((G.ParahoricLevels i).LP.pt (G.T.mv p₀ i.1 g)).red

def restrictedPointCycle (g : LocalGL₃ (v i.1)) : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ :=
  if (phi G i p₀ g).pt ∈ (G.ParahoricLevels i).YP d then Finsupp.single (phi G i p₀ g) 1 else 0

theorem sigP_self_eq_indicesExcept : levelForgettingVertex i i.1 = indicesExcept (i.2.val + 1) := if_pos rfl

theorem phi_mul_inv (g k : LocalGL₃ (v i.1)) (hk : k ∈ ParahoricSubgroup (v i.1) l G.T.hl (indicesExcept (i.2.val + 1))) :
    phi G i p₀ (g * k) = phi G i p₀ g := by
  unfold phi
  rw [mv_mul, (G.ParahoricLevels i).LP.inv _ i.1 k (by rw [Tow.lev, sigP_self_eq_indicesExcept]; exact hk)]

theorem rInv_restrictedPointCycle : IsRightInvariantUnder (ParahoricSubgroup (v i.1) l G.T.hl (indicesExcept (i.2.val + 1))) (restrictedPointCycle G i d p₀) := by
  intro g k hk
  simp only [restrictedPointCycle, phi_mul_inv G i p₀ g k hk]

theorem rho_red (hr : ReducedCountsExist) (γ : ModelCorrespondence (G.ParahoricLevels i).XP (G.ParahoricLevels i).XP) (gg : LocalGL₃ (v i.1)) (ρ' : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ)
    (hc : (G.ParahoricLevels i).LP.Cnt γ i.1 gg) (hred : γ.Red ((G.ParahoricLevels i).YP d) ((G.ParahoricLevels i).YP d) ρ')
    (hblk : ∀ q, ((G.ParahoricLevels i).LP.pt q).red.pt ∈ (G.ParahoricLevels i).YP d → G.T.Blk q i.1)
    (g : LocalGL₃ (v i.1)) (hg : (phi G i p₀ g).pt ∈ (G.ParahoricLevels i).YP d) :
    ρ' (phi G i p₀ g) = doubleCosetOperator₄ (ParahoricSubgroup (v i.1) l G.T.hl (indicesExcept (i.2.val + 1))) (ParahoricSubgroup (v i.1) l G.T.hl (indicesExcept (i.2.val + 1)))
      gg (restrictedPointCycle G i d p₀) g := by
  have h := (hr E ι v l O K G.T (levelForgettingVertex i) (G.ParahoricLevels i).XP (G.ParahoricLevels i).LP i.1 γ gg ((G.ParahoricLevels i).YP d) (G.ParahoricLevels i).rd hc hblk).2.2.1
    ρ' hred (G.T.mv p₀ i.1 g) hg
  rw [phi, h]
  simp only [Tow.lev, sigP_self_eq_indicesExcept]
  refine Eq.trans ?_ (dcOp_translate_apply_one _ _ _ g _)
  congr 1
  funext x
  simp only [restrictedPointCycle, phi, mv_mul, SetLike.mem_coe]

theorem rho_der (hr : ReducedCountsExist) (γ : ModelCorrespondence (G.ParahoricLevels i).XP (G.ParahoricLevels i).XP) (gg : LocalGL₃ (v i.1)) (ρ' : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ)
    (hc : (G.ParahoricLevels i).LP.Cnt γ i.1 gg) (hred : γ.Der ((G.ParahoricLevels i).YP d) ((G.ParahoricLevels i).YP d) ρ')
    (hblk : ∀ q, ((G.ParahoricLevels i).LP.pt q).red.pt ∈ (G.ParahoricLevels i).YP d → G.T.Blk q i.1)
    (g : LocalGL₃ (v i.1)) (hg : (phi G i p₀ g).pt ∈ (G.ParahoricLevels i).YP d) :
    ρ' (phi G i p₀ g) = doubleCosetOperator₄ (ParahoricSubgroup (v i.1) l G.T.hl (indicesExcept (i.2.val + 1))) (ParahoricSubgroup (v i.1) l G.T.hl (indicesExcept (i.2.val + 1)))
      gg⁻¹ (restrictedPointCycle G i d p₀) g := by
  have h := (hr E ι v l O K G.T (levelForgettingVertex i) (G.ParahoricLevels i).XP (G.ParahoricLevels i).LP i.1 γ gg ((G.ParahoricLevels i).YP d) (G.ParahoricLevels i).rd hc hblk).2.2.2
    ρ' hred (G.T.mv p₀ i.1 g) hg
  rw [phi, h]
  simp only [Tow.lev, sigP_self_eq_indicesExcept]
  refine Eq.trans ?_ (dcOp_translate_apply_one _ _ _ g _)
  congr 1
  funext x
  simp only [restrictedPointCycle, phi, mv_mul, SetLike.mem_coe]

end UnitaryVanishing.WeylMoveRepresentation
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing.ParahoricLinearAction
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (TraitValuation IntegralModel₂ ModelCorrespondence Cov DegreeFunctions DegreeSwap Sys lin)
open UnitaryVanishing UnitaryVanishing.WeylMoveRepresentation
variable [Rank] {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}

def tau (I : ι → Finset Ixh) (i : InnerVertexIndex ι) : Ixh → Fin 3 := fun b => if IsOffBlock (i.2.val + 1) b then tyW (I i.1) b else 1

theorem tau_atB (I : ι → Finset Ixh) (i : InnerVertexIndex ι) : AtB (tau I i) (i.2.val + 1) 1 1 := by
  intro b
  constructor
  · intro h; exact if_neg fun h' => h'.1 h
  · intro h; exact if_neg fun h' => h'.2 h

theorem tau_ne (I : ι → Finset Ixh) (i : InnerVertexIndex ι) (b : Ixh) (hb : IsOffBlock (i.2.val + 1) b) : tau I i b ≠ 1 := by
  simp only [tau, if_pos hb, tyW]
  split_ifs <;> decide

theorem hasJumpPatternOn_tyW_iff_tau (I : ι → Finset Ixh) (i : InnerVertexIndex ι) {u : AutomorphyLiftingStatement.Pl E} (W W' : Subs u) :
    HasJumpPatternOn (IsOffBlock (i.2.val + 1)) (tyW (I i.1)) W W' ↔ HasJumpPatternOn (IsOffBlock (i.2.val + 1)) (tau I i) W W' := by
  unfold HasJumpPatternOn
  refine forall_congr' fun b => imp_congr_right fun hb => ?_
  simp only [tau, if_pos hb]

theorem hasJumpPatternOn_crd_of_degOne (hj : JumpNormalFormRotation) (hl : l ≠ 0) (u : AutomorphyLiftingStatement.Pl E) (hu : DegOne u l) (τ : Ixh → Fin 3) (K : Ixh → Prop) :
    HasJumpPatternOn K τ (coordinateSubspace₃ u τ 0) (coordinateSubspace₃ u τ 1) := by
  obtain ⟨-, -, -, hJc, -⟩ := hj E u l hl hu
  intro b _
  rw [hJc, hJc]
  generalize τ b = c
  fin_cases c <;> decide

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : TraitValuation O} {n : ℕ}
  (G : GeometricHeckeSystem v l K ν n) (i : InnerVertexIndex ι) (d : InnerVertexIndex ι → ℕ) (p₀ : G.T.P) (I : ι → Finset Ixh)

structure Setup : Prop where
  iff : ∀ q, ((G.ParahoricLevels i).LP.pt q).red.pt ∈ (G.ParahoricLevels i).YP d ↔
    (∀ a, a ≠ i.1 → HasJumpPatternOn (fun _ => True) (tyW (I a)) (G.T.W₁ q a) (G.T.W₂ q a)) ∧
      HasJumpPatternOn (IsOffBlock (i.2.val + 1)) (tyW (I i.1)) (G.T.W₁ q i.1) (G.T.W₂ q i.1)
  good : ∀ a, a ≠ i.1 → HasJumpPatternOn (fun _ => True) (tyW (I a)) (G.T.W₁ p₀ a) (G.T.W₂ p₀ a)
  w₁ : G.T.W₁ p₀ i.1 = coordinateSubspace₃ (v i.1) (tau I i) 0
  w₂ : G.T.W₂ p₀ i.1 = coordinateSubspace₃ (v i.1) (tau I i) 1

variable {G i d p₀ I}

theorem mem_phi (hj : JumpNormalFormRotation) (hs : Setup G i d p₀ I) (g : LocalGL₃ (v i.1)) (hg : InPar (tau I i) g) (M : LocalGL₃ (v i.1)) :
    (phi G i p₀ (g * M)).pt ∈ (G.ParahoricLevels i).YP d ↔
      HasJumpPatternOn (IsOffBlock (i.2.val + 1)) (tau I i) (mvW M (coordinateSubspace₃ (v i.1) (tau I i) 0)) (mvW M (coordinateSubspace₃ (v i.1) (tau I i) 1)) := by
  obtain ⟨-, -, -, -, hJp, -⟩ := hj E (v i.1) l G.T.hl (G.T.one i.1)
  unfold phi
  rw [hs.iff, W₁_mv_self, W₂_mv_self, hs.w₁, hs.w₂, WeylMoveRepresentation.mvW_mul, WeylMoveRepresentation.mvW_mul, (hJp _ 0 g hg).1, (hJp _ 1 g hg).1,
    hasJumpPatternOn_tyW_iff_tau]
  refine and_iff_right_of_imp fun _ a ha => ?_
  rw [W₁_mv_ne _ _ _ _ ha, W₂_mv_ne _ _ _ _ ha]
  exact hs.good a ha

theorem i_lt (i : InnerVertexIndex ι) : i.2.val + 1 < 2 * Rank.r := by have := i.2.isLt; omega

theorem mem_upR_iff_admU (hj : JumpNormalFormRotation) (hO : CellRepresentativeInParabolic) (hs : Setup G i d p₀ I) (g : LocalGL₃ (v i.1)) (hg : InPar (tau I i) g)
    (j : ℕ) (N : PairAcrossCut j → Fin l) : (phi G i p₀ (g * upR (v i.1) l G.T.hl j N)).pt ∈ (G.ParahoricLevels i).YP d ↔ IsUpperAdmissible (tau I i) N := by
  obtain ⟨-, -, -, -, hJp, -⟩ := hj E (v i.1) l G.T.hl (G.T.one i.1)
  have hO' := hO E (v i.1) l G.T.hl (G.T.one i.1) (tau I i) j N
  rw [mem_phi hj hs g hg]
  constructor
  · exact (hO'.2.2.2 _ (by omega) (i_lt i)).1 (Or.inr (Or.inr (Or.inl (tau_atB I i))))
  · intro hA
    have hP := hO'.1 hA
    rw [(hJp _ 0 _ hP).1, (hJp _ 1 _ hP).1]
    exact hasJumpPatternOn_crd_of_degOne hj G.T.hl _ (G.T.one _) _ _

theorem mem_loR_iff_admL (hj : JumpNormalFormRotation) (hO : CellRepresentativeInParabolic) (hs : Setup G i d p₀ I) (g : LocalGL₃ (v i.1)) (hg : InPar (tau I i) g)
    (j : ℕ) (N : PairAcrossCut j → Fin l) : (phi G i p₀ (g * loR (v i.1) l G.T.hl j N)).pt ∈ (G.ParahoricLevels i).YP d ↔ IsLowerAdmissible (tau I i) N := by
  obtain ⟨-, -, -, -, hJp, -⟩ := hj E (v i.1) l G.T.hl (G.T.one i.1)
  have hO' := hO E (v i.1) l G.T.hl (G.T.one i.1) (tau I i) j N
  rw [mem_phi hj hs g hg]
  constructor
  · exact ((hO'.2.2.2 _ (by omega) (i_lt i)).2 (tau_atB I i)).1
  · intro hA
    have hP := hO'.2.1 hA
    rw [(hJp _ 0 _ hP).1, (hJp _ 1 _ hP).1]
    exact hasJumpPatternOn_crd_of_degOne hj G.T.hl _ (G.T.one _) _ _

theorem mem_loT_iff_admL (hj : JumpNormalFormRotation) (hO : CellRepresentativeInParabolic) (hs : Setup G i d p₀ I) (g : LocalGL₃ (v i.1)) (hg : InPar (tau I i) g)
    (N : PairAcrossCut (i.2.val + 1) → Fin l) :
    (phi G i p₀ (g * loT (v i.1) l G.T.hl (i.2.val + 1) N)).pt ∈ (G.ParahoricLevels i).YP d ↔ IsLowerAdmissible (tau I i) N := by
  obtain ⟨-, -, -, -, hJp, -⟩ := hj E (v i.1) l G.T.hl (G.T.one i.1)
  have hO' := ((hO E (v i.1) l G.T.hl (G.T.one i.1) (tau I i) _ N).2.2.2 _ (by omega) (i_lt i)).2 (tau_atB I i)
  rw [mem_phi hj hs g hg]
  constructor
  · exact (hO'.2 rfl).2
  · intro hA
    have hP := (hO'.2 rfl).1 hA
    rw [(hJp _ 0 _ hP).1, (hJp _ 1 _ hP).1]
    exact hasJumpPatternOn_crd_of_degOne hj G.T.hl _ (G.T.one _) _ _

end UnitaryVanishing.ParahoricLinearAction

namespace UnitaryVanishing.ParahoricLinearAction
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (TraitValuation IntegralModel₂ ModelCorrespondence Cov DegreeFunctions DegreeSwap Sys lin)
open UnitaryVanishing UnitaryVanishing.WeylMoveRepresentation
variable [Rank] {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : TraitValuation O} {n : ℕ}
  {G : GeometricHeckeSystem v l K ν n} {i : InnerVertexIndex ι} {d : InnerVertexIndex ι → ℕ} {p₀ : G.T.P} {I : ι → Finset Ixh}

def translatedPointCycle (G : GeometricHeckeSystem v l K ν n) (i : InnerVertexIndex ι) (p₀ : G.T.P) (g : LocalGL₃ (v i.1)) : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ :=
  Finsupp.single (phi G i p₀ g) 1

theorem phi_mem (hj : JumpNormalFormRotation) (hs : Setup G i d p₀ I) (g : LocalGL₃ (v i.1)) (hg : InPar (tau I i) g) :
    (phi G i p₀ g).pt ∈ (G.ParahoricLevels i).YP d := by
  have h := (mem_phi hj hs g hg 1).2 (by
    rw [WeylMoveRepresentation.mvW_one, WeylMoveRepresentation.mvW_one]; exact hasJumpPatternOn_crd_of_degOne hj G.T.hl _ (G.T.one _) _ _)
  rwa [mul_one] at h

theorem inPar_mul (hj : JumpNormalFormRotation) (u : AutomorphyLiftingStatement.Pl E) (hl : l ≠ 0) (hu : DegOne u l) (τ : Ixh → Fin 3) (g g' : LocalGL₃ u)
    (hg : InPar τ g) (hg' : InPar τ g') : InPar τ (g * g') := by
  obtain ⟨-, -, -, -, hJp, -⟩ := hj E u l hl hu
  exact (hJp _ 0 g hg).2.2 g' hg'

theorem inPar_tau_adjacentTransposition (u : AutomorphyLiftingStatement.Pl E) : InPar (tau I i) (localPermutationMatrix₂ u (adjacentTransposition (i.2.val + 1))) :=
  WeylMoveRepresentation.inPar_localPermutationMatrix _ _ (WeylMoveRepresentation.comp_adjacentTransposition_eq _ _ (tau_atB I i))

theorem adjacentTransposition_mem_parahoric (hj : JumpNormalFormRotation) (u : AutomorphyLiftingStatement.Pl E) (hl : l ≠ 0) (hu : DegOne u l) (j : ℕ) :
    localPermutationMatrix₂ u (adjacentTransposition j) ∈ ParahoricSubgroup u l hl (indicesExcept j) := by
  obtain ⟨-, -, -, -, -, -, -, hJs, -⟩ := hj E u l hl hu
  exact hJs _

theorem phi_conj (hj : JumpNormalFormRotation) (g M : LocalGL₃ (v i.1)) :
    phi G i p₀ (g * (localPermutationMatrix₂ (v i.1) (adjacentTransposition (i.2.val + 1)) * M * localPermutationMatrix₂ (v i.1) (adjacentTransposition (i.2.val + 1)))) =
      phi G i p₀ (g * localPermutationMatrix₂ (v i.1) (adjacentTransposition (i.2.val + 1)) * M) := by
  rw [← phi_mul_inv G i p₀ (g * localPermutationMatrix₂ (v i.1) (adjacentTransposition (i.2.val + 1)) * M) _ (adjacentTransposition_mem_parahoric hj _ G.T.hl (G.T.one i.1) _)]
  simp only [mul_assoc]

variable (hj : JumpNormalFormRotation) (hO : CellRepresentativeInParabolic) (hr : ReducedCountsExist) (hs : Setup G i d p₀ I)
  (hblk : ∀ q, ((G.ParahoricLevels i).LP.pt q).red.pt ∈ (G.ParahoricLevels i).YP d → G.T.Blk q i.1)
include hj hO hr hs hblk

theorem red_T (hT : ParahoricDoubleCosetDecomposition) (ρ' : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ)
    (hred : ((G.ParahoricLevels i).UP none).Red ((G.ParahoricLevels i).YP d) ((G.ParahoricLevels i).YP d) ρ') (g : LocalGL₃ (v i.1)) (hg : InPar (tau I i) g) :
    ρ' (phi G i p₀ g) = stT (v i.1) l G.T.hl (tau I i) (i.2.val + 1) (translatedPointCycle G i p₀) g := by
  rw [rho_red G i d p₀ hr _ _ ρ' (G.ParahoricLevels i).cntT hred hblk g (phi_mem hj hs g hg),
    (hT E (v i.1) l G.T.hl (G.T.one i.1) _ (restrictedPointCycle G i d p₀) _ (by omega) (i_lt i) (rInv_restrictedPointCycle G i d p₀) g).1]
  refine WeylMoveRepresentation.stT_one_eq_of_filter _ _ _ _ _ (WeylMoveRepresentation.comp_adjacentTransposition_eq _ _ (tau_atB I i)) _ _ g (fun N => ?_) (fun N _ => ?_)
  · unfold restrictedPointCycle translatedPointCycle
    exact if_congr (mem_upR_iff_admU hj hO hs g hg _ N) rfl rfl
  · unfold restrictedPointCycle translatedPointCycle
    rw [phi_conj hj]
    exact if_congr (mem_upR_iff_admU hj hO hs _ (inPar_mul hj _ G.T.hl (G.T.one _) _ g _ hg (inPar_tau_adjacentTransposition _)) _ N) rfl rfl

theorem der_T (hT : ParahoricDoubleCosetDecomposition) (ρ' : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ)
    (hred : ((G.ParahoricLevels i).UP none).Der ((G.ParahoricLevels i).YP d) ((G.ParahoricLevels i).YP d) ρ') (g : LocalGL₃ (v i.1)) (hg : InPar (tau I i) g) :
    ρ' (phi G i p₀ g) = stK (v i.1) l G.T.hl (tau I i) (i.2.val + 1) (translatedPointCycle G i p₀) g := by
  rw [rho_der G i d p₀ hr _ _ ρ' (G.ParahoricLevels i).cntT hred hblk g (phi_mem hj hs g hg),
    (hT E (v i.1) l G.T.hl (G.T.one i.1) _ (restrictedPointCycle G i d p₀) _ (by omega) (i_lt i) (rInv_restrictedPointCycle G i d p₀) g).2]
  refine WeylMoveRepresentation.stK_one_eq_of_filter _ _ _ _ _ (WeylMoveRepresentation.comp_adjacentTransposition_eq _ _ (tau_atB I i)) _ _ g (fun N => ?_) (fun N _ => ?_)
  · unfold restrictedPointCycle translatedPointCycle
    exact if_congr (mem_loT_iff_admL hj hO hs g hg N) rfl rfl
  · unfold restrictedPointCycle translatedPointCycle
    rw [phi_conj hj]
    exact if_congr (mem_loR_iff_admL hj hO hs _ (inPar_mul hj _ G.T.hl (G.T.one _) _ g _ hg (inPar_tau_adjacentTransposition _)) _ N) rfl rfl

theorem red_U (hU : LevelDoubleCosetDecomposition) (j : ℕ) (hV : IsLevelVertex (indicesExcept (i.2.val + 1)) j) (γ : ModelCorrespondence (G.ParahoricLevels i).XP (G.ParahoricLevels i).XP)
    (hc : (G.ParahoricLevels i).LP.Cnt γ i.1 (lam (v i.1) l G.T.hl j)) (ρ' : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ)
    (hred : γ.Red ((G.ParahoricLevels i).YP d) ((G.ParahoricLevels i).YP d) ρ') (g : LocalGL₃ (v i.1)) (hg : InPar (tau I i) g) :
    ρ' (phi G i p₀ g) = stU (v i.1) l G.T.hl (tau I i) j (translatedPointCycle G i p₀) g := by
  rw [rho_red G i d p₀ hr _ _ ρ' hc hred hblk g (phi_mem hj hs g hg),
    ((hU E (v i.1) l G.T.hl (G.T.one i.1) _).2.2 _ (restrictedPointCycle G i d p₀) j hV (rInv_restrictedPointCycle G i d p₀) g).1,
    ← WeylMoveRepresentation.stU_one_eq_of_filter _ _ _ _ j (restrictedPointCycle G i d p₀) _ g (fun N => by
      unfold restrictedPointCycle translatedPointCycle; exact if_congr (mem_upR_iff_admU hj hO hs g hg _ N) rfl rfl)]
  unfold stU
  rw [Finset.filter_true_of_mem fun N _ => WeylMoveRepresentation.admU_one N]

theorem der_U (hU : LevelDoubleCosetDecomposition) (j : ℕ) (hV : IsLevelVertex (indicesExcept (i.2.val + 1)) j) (γ : ModelCorrespondence (G.ParahoricLevels i).XP (G.ParahoricLevels i).XP)
    (hc : (G.ParahoricLevels i).LP.Cnt γ i.1 (lam (v i.1) l G.T.hl j)) (ρ' : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ)
    (hred : γ.Der ((G.ParahoricLevels i).YP d) ((G.ParahoricLevels i).YP d) ρ') (g : LocalGL₃ (v i.1)) (hg : InPar (tau I i) g) :
    ρ' (phi G i p₀ g) = stL (v i.1) l G.T.hl (tau I i) j (translatedPointCycle G i p₀) g := by
  rw [rho_der G i d p₀ hr _ _ ρ' hc hred hblk g (phi_mem hj hs g hg),
    ((hU E (v i.1) l G.T.hl (G.T.one i.1) _).2.2 _ (restrictedPointCycle G i d p₀) j hV (rInv_restrictedPointCycle G i d p₀) g).2,
    ← WeylMoveRepresentation.stL_one_eq_of_filter _ _ _ _ j (restrictedPointCycle G i d p₀) _ g (fun N => by
      unfold restrictedPointCycle translatedPointCycle; exact if_congr (mem_loR_iff_admL hj hO hs g hg _ N) rfl rfl)]
  unfold stL
  rw [Finset.filter_true_of_mem fun N _ => WeylMoveRepresentation.admL_one N]

end UnitaryVanishing.ParahoricLinearAction

namespace UnitaryVanishing.ParahoricLinearAction
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (TraitValuation IntegralModel₂ ModelCorrespondence Cov DegreeFunctions DegreeSwap Sys lin)
open UnitaryVanishing UnitaryVanishing.WeylMoveRepresentation
variable [Rank]

theorem nsmul_sq {A : Type} [AddCommGroup A] (l : ℕ) (w : A) : ((l + 1) ^ 2 : ℕ) • w = (((l : ℤ) + 1) ^ 2) • w := by
  rw [← natCast_zsmul]; push_cast; rfl

theorem lin_translatedPointCycle {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
    {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : TraitValuation O} {n : ℕ}
    (G : GeometricHeckeSystem v l K ν n) (i : InnerVertexIndex ι) (p₀ : G.T.P) (ρ' : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ) (g : LocalGL₃ (v i.1)) :
    lin ρ' (translatedPointCycle G i p₀ g) = ρ' (phi G i p₀ g) := by
  simp [translatedPointCycle, lin, Finsupp.linearCombination_single]

theorem inPar_one {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} (τ : Ixh → Fin 3) : InPar τ (1 : LocalGL₃ u) := by
  intro a b h
  have hab : a ≠ b := fun e => by subst e; exact lt_irrefl _ h
  simp [Matrix.one_apply_ne hab]

end UnitaryVanishing.ParahoricLinearAction

namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
open NearbyCycles (lin)
open UnitaryVanishing.WeylMoveRepresentation UnitaryVanishing.ParahoricLinearAction
variable [Rank]

theorem countsOnZ_of_hk_wordF_rhoF (h : LocalHeckeResults) (hw : WordsAndTubes) (hr : ReducedCountsExist) : CountsOnZ := by
  intro E _ _ ι _ _ v l O K _ _ _ _ ν n G d i hsw ρ σ hρ x hxY hxZ
  obtain ⟨-, -, -, -, -, -, hSw, -, -, -, hP⟩ := hw E ι v l G.T
  obtain ⟨I, hcard, hd, hAt, -⟩ := hSw d i hsw
  have hmem : ∀ q, ((G.ParahoricLevels i).LP.pt q).red.pt ∈ (G.ParahoricLevels i).YP d ↔
      ∀ j, j ≠ i → G.T.dg q j.1 (j.2.val + 1) = cellDegreeVector I j := by
    intro q
    rw [((G.ParahoricLevels i).lim d hsw).mem, (G.ParahoricLevels i).pt_p]
    simp only [(G.ParahoricLevels i).deg_p, G.deg_eq, hd]
    exact ⟨fun hq j hj => hq ⟨j, hj⟩, fun hq j => hq j.1 j.2⟩
  have hiff := fun q => (hmem q).trans ((hP q I hcard).2.2 i hAt).1
  have hblk : ∀ q, ((G.ParahoricLevels i).LP.pt q).red.pt ∈ (G.ParahoricLevels i).YP d → G.T.Blk q i.1 :=
    fun q hq => (((hP q I hcard).2.2 i hAt).2 ((hmem q).1 hq)).1
  obtain ⟨y, rfl⟩ := (G.ParahoricLevels i).LP.lift x
  obtain ⟨p, rfl⟩ := (G.ParahoricLevels i).LP.surj y
  have hne : G.T.W₁ p i.1 ≠ G.T.W₂ p i.1 := ((G.ParahoricLevels i).Z_mem p).1 hxZ
  have hpat := (((hP p I hcard).2.2 i hAt).2 ((hmem p).1 hxY)).2.2 hne
  have hle : G.T.W₁ p i.1 ≤ G.T.W₂ p i.1 := ((G.T.W_alt p i.1).resolve_left fun e => hne e.1).1
  have hj := h.jumpNormalForm
  obtain ⟨-, -, -, -, -, -, hJn, -⟩ := hj E (v i.1) l G.T.hl (G.T.one i.1)
  obtain ⟨k, hk, hk₁, hk₂⟩ := hJn (tau I i) _ _ hle hpat
  have hkP : k ∈ G.T.lev i.1 (levelForgettingVertex i i.1) := by
    rw [Tow.lev, sigP_self_eq_indicesExcept]
    exact parahoricSubgroup_anti _ _ (by intro b hb; exact ⟨hb.1, hb.2.1⟩) hk
  have hx : ((G.ParahoricLevels i).LP.pt p).red = phi G i (G.T.mv p i.1 k) 1 := by
    unfold phi; rw [mv_one, (G.ParahoricLevels i).LP.inv p i.1 k hkP]
  have hs : Setup G i d (G.T.mv p i.1 k) I :=
    ⟨hiff, fun a ha => by rw [W₁_mv_ne _ _ _ _ ha, W₂_mv_ne _ _ _ _ ha]; exact ((hiff p).1 hxY).1 a ha,
      by rw [W₁_mv_self]; exact hk₁, by rw [W₂_mv_self]; exact hk₂⟩
  rw [hx]
  clear hx hxY hxZ
  generalize G.T.mv p i.1 k = p₀ at hs ⊢
  have hO := h.outU
  have h1 := inPar_one (u := v i.1) (tau I i)
  have hp₀ : ((G.ParahoricLevels i).LP.pt p₀).red.pt ∈ (G.ParahoricLevels i).YP d := by
    have e := phi_mem hj hs 1 h1
    unfold phi at e
    rwa [mv_one] at e
  have hLev : LevInv (tau I i) (translatedPointCycle G i p₀) := by
    intro g g' hg hg' he
    unfold translatedPointCycle phi
    rw [(G.ParahoricLevels i).rd.s₁ p₀ p₀ g g' (G.T.Sim_refl i.1 p₀) (hblk p₀ hp₀) (fun b _ => by
      rw [hs.w₁, hs.w₂]; exact h.levS E (v i.1) l G.T.hl (G.T.one i.1) _ g g' hg hg' he b)]
  have hup : ∀ (j : ℕ) (N : PairAcrossCut j → Fin l), IsUpperAdmissible (tau I i) N → InPar (tau I i) (upR (v i.1) l G.T.hl j N) :=
    fun j N hN => (hO E (v i.1) l G.T.hl (G.T.one i.1) _ j N).1 hN
  have hlo : ∀ (j : ℕ) (N : PairAcrossCut j → Fin l), IsLowerAdmissible (tau I i) N → InPar (tau I i) (loR (v i.1) l G.T.hl j N) :=
    fun j N hN => (hO E (v i.1) l G.T.hl (G.T.one i.1) _ j N).2.1 hN
  have hloT : ∀ N : PairAcrossCut (i.2.val + 1) → Fin l, IsLowerAdmissible (tau I i) N →
      InPar (tau I i) (loT (v i.1) l G.T.hl (i.2.val + 1) N) := fun N hN =>
    ((((hO E (v i.1) l G.T.hl (G.T.one i.1) _ _ N).2.2.2 _ (by omega) (i_lt i)).2 (tau_atB I i)).2 rfl).1 hN
  have hmul := fun g g' => inPar_mul hj (v i.1) G.T.hl (G.T.one i.1) (tau I i) g g'
  have hsw := inPar_tau_adjacentTransposition (I := I) (i := i) (v i.1)
  have hτ := WeylMoveRepresentation.comp_adjacentTransposition_eq _ _ (tau_atB I i)
  obtain ⟨hρT, hσT⟩ := hρ none (Or.inl rfl)
  obtain ⟨hρU, hσU⟩ := hρ (some (succOperatorIndex i)) (Or.inr (Or.inl rfl))
  obtain ⟨hρD, hσD⟩ := hρ (some (predOperatorIndex i)) (Or.inr (Or.inr rfl))
  have hcU : (G.ParahoricLevels i).LP.Cnt ((G.ParahoricLevels i).UP (some (succOperatorIndex i))) i.1 (lam (v i.1) l G.T.hl (i.2.val + 2)) :=
    (G.ParahoricLevels i).cntU (succOperatorIndex i)
  have hcD : (G.ParahoricLevels i).LP.Cnt ((G.ParahoricLevels i).UP (some (predOperatorIndex i))) i.1 (lam (v i.1) l G.T.hl i.2.val) :=
    (G.ParahoricLevels i).cntU (predOperatorIndex i)
  have hVU : IsLevelVertex (indicesExcept (i.2.val + 1)) (i.2.val + 2) := by
    simp only [IsLevelVertex, indicesExcept, Set.mem_setOf_eq]; have := i.2.isLt; omega
  have hVD : IsLevelVertex (indicesExcept (i.2.val + 1)) i.2.val := by
    simp only [IsLevelVertex, indicesExcept, Set.mem_setOf_eq]; have := i.2.isLt; omega
  have hZ := h.cntZ E (v i.1) l G.T.hl (G.T.one i.1) (tau I i) (i.2.val + 1) (by omega) (i_lt i) (tau_atB I i)
    (tau_ne I i) _ (translatedPointCycle G i p₀) hLev 1 h1
  rw [Nat.add_sub_cancel] at hZ
  constructor
  · rw [red_T hj hO hr hs hblk h.cosT (ρ none) hρT 1 h1,
      red_U hj hO hr hs hblk h.cosU _ hVD _ hcD (ρ (some (predOperatorIndex i))) hρD 1 h1]
    have e1 := WeylMoveRepresentation.map_stT (v i.1) l G.T.hl (tau I i) (lin (ρ none)).toAddMonoidHom (i.2.val + 1) (translatedPointCycle G i p₀) 1
    have e2 := WeylMoveRepresentation.map_stU₂ (v i.1) l G.T.hl (tau I i) (lin (ρ (some (succOperatorIndex i)))).toAddMonoidHom i.2.val
      (translatedPointCycle G i p₀) 1
    simp only [LinearMap.toAddMonoidHom_coe] at e1 e2
    rw [e1, e2, ← nsmul_sq]
    rw [WeylMoveRepresentation.stT_congr _ _ _ _ _ _ (stT (v i.1) l G.T.hl (tau I i) (i.2.val + 1) (translatedPointCycle G i p₀)) 1
        (fun N hN => ?_) (fun N hN _ => ?_),
      WeylMoveRepresentation.stU_congr _ _ _ _ _ _ (stU (v i.1) l G.T.hl (tau I i) (i.2.val + 2) (translatedPointCycle G i p₀)) 1 (fun N hN => ?_)]
    · exact hZ.1
    · rw [lin_translatedPointCycle, red_U hj hO hr hs hblk h.cosU _ hVU _ hcU _ hρU _ (hmul 1 _ h1 (hup _ N hN))]
    · rw [lin_translatedPointCycle, red_T hj hO hr hs hblk h.cosT _ hρT _ (hmul 1 _ h1 (hup _ N hN))]
    · rw [hτ] at hN
      rw [lin_translatedPointCycle, red_T hj hO hr hs hblk h.cosT _ hρT _ (hmul 1 _ h1 (hmul _ _ (hmul _ _ hsw (hup _ N hN)) hsw))]
  · rw [der_T hj hO hr hs hblk h.cosT (σ none) hσT 1 h1,
      der_U hj hO hr hs hblk h.cosU _ hVU _ hcU (σ (some (succOperatorIndex i))) hσU 1 h1]
    have e1 := WeylMoveRepresentation.map_stK (v i.1) l G.T.hl (tau I i) (lin (σ none)).toAddMonoidHom (i.2.val + 1) (translatedPointCycle G i p₀) 1
    have e2 := WeylMoveRepresentation.map_stL (v i.1) l G.T.hl (tau I i) (lin (σ (some (predOperatorIndex i)))).toAddMonoidHom (i.2.val + 2)
      (translatedPointCycle G i p₀) 1
    simp only [LinearMap.toAddMonoidHom_coe] at e1 e2
    rw [e1, e2, ← nsmul_sq]
    rw [WeylMoveRepresentation.stK_congr _ _ _ _ _ _ (stK (v i.1) l G.T.hl (tau I i) (i.2.val + 1) (translatedPointCycle G i p₀)) 1
        (fun N hN => ?_) (fun N hN _ => ?_),
      WeylMoveRepresentation.stL_congr _ _ _ _ _ _ (stL (v i.1) l G.T.hl (tau I i) i.2.val (translatedPointCycle G i p₀)) 1 (fun N hN => ?_)]
    · exact hZ.2
    · rw [lin_translatedPointCycle, der_U hj hO hr hs hblk h.cosU _ hVD _ hcD _ hσD _ (hmul 1 _ h1 (hlo _ N hN))]
    · rw [lin_translatedPointCycle, der_T hj hO hr hs hblk h.cosT _ hσT _ (hmul 1 _ h1 (hloT N hN))]
    · rw [hτ] at hN
      rw [lin_translatedPointCycle, der_T hj hO hr hs hblk h.cosT _ hσT _ (hmul 1 _ h1 (hmul _ _ (hmul _ _ hsw (hlo _ N hN)) hsw))]

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv)
open _root_.ArithmeticGroupCohomology (IsLev)
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace CongruenceLevelExponent
open AdelicSimilitudeCharacter IntegralAdeleLattice LevelSubgroupConjugation LocalLevelFiniteIndex PrincipalLevelCofinal

theorem exists_exponent_openSubgroup (w : Pl F) (H : Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) :
    ∃ q, (IsOpen (H : Set (GL (Fin (2 * Rank.r)) (Fv F w))) → SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) q ≤ H) ∧
      (H = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) → q = 0) := by
  by_cases e : H = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))
  · exact ⟨0, fun _ => by rw [SymplecticTransfer.principalCongruenceSubgroupGL_zero, e], fun _ => rfl⟩
  · by_cases ho : IsOpen (H : Set (GL (Fin (2 * Rank.r)) (Fv F w)))
    · obtain ⟨q, hq⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (ho.mem_nhds (one_mem H))
      exact ⟨q, fun _ => hq, fun h => absurd h e⟩
    · exact ⟨0, fun h => absurd h ho, fun h => absurd h e⟩

def subgroupExponent (w : Pl F) (H : Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) : ℕ := (exists_exponent_openSubgroup w H).choose

def congruenceLevelExponent₂ (a : ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (w : Pl F) : ℕ :=
  max (subgroupExponent w (J w)) (natExponentAt (a * a) w)

theorem finite_mexp_ne_zero {a : ℕ} (ha : 0 < a) {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} (hJ : IsLev J) :
    {w | congruenceLevelExponent₂ a J w ≠ 0}.Finite :=
  (hJ.2.union (exN_finite (N := a * a) (by positivity))).subset fun w hw => by
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hw (by simp [congruenceLevelExponent₂, hn.2, (exists_exponent_openSubgroup w (J w)).choose_spec.2 hn.1, subgroupExponent])

theorem congruenceLevelExponent_eq_zero {a : ℕ} {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {w : Pl F}
    (h1 : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (h2 : natExponentAt (a * a) w = 0) : congruenceLevelExponent₂ a J w = 0 := by
  simp [congruenceLevelExponent₂, h2, (exists_exponent_openSubgroup w (J w)).choose_spec.2 h1, subgroupExponent]

theorem isLev_principalCongruenceSubgroup_mexp {a : ℕ} (ha : 0 < a) {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} (hJ : IsLev J) :
    IsLev fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (congruenceLevelExponent₂ a J w) :=
  ⟨fun w => ⟨SymplecticTransfer.principalCongruenceSubgroupGL_open _, SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _⟩, (finite_mexp_ne_zero ha hJ).subset fun w hw h0 => hw (by
    show SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (congruenceLevelExponent₂ a J w) = _
    rw [h0, SymplecticTransfer.principalCongruenceSubgroupGL_zero])⟩

theorem natExponentAt_ne_zero_of_mem {p : ℕ} (hp : 0 < p) {w : Pl F} (h : (p : 𝓞 F) ∈ w.asIdeal) : natExponentAt p w ≠ 0 := by
  intro h0
  have h1 := exN_spec hp w
  rw [h0, pow_zero] at h1
  have h2 := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := w) (p : 𝓞 F)).2 h
  have h3 : ‖(p : Fv F w)‖ < 1 := by simpa using h2
  linarith

theorem exists_pow {p : ℕ} (T : Finset (Pl F)) (hT : ∀ w ∈ T, natExponentAt p w ≠ 0) (r : Pl F → ℝ) (hr : ∀ w, 0 < r w) :
    ∃ e : ℕ, ∀ w ∈ T, ‖(p : Fv F w)‖ ^ e ≤ r w := by
  have h : ∀ w ∈ T, ∀ᶠ e in atTop, ‖(p : Fv F w)‖ ^ e ≤ r w := fun w hw => by
    have h1 : ‖(p : Fv F w)‖ < 1 := lt_of_le_of_ne (norm_nat_le w p) fun h => hT w hw (exN_zero h)
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1).eventually (ge_mem_nhds (hr w))
  exact ((Filter.eventually_all_finset T).2 h).exists

theorem steps (c : UnitaryPELSetting F) {a N : ℕ} (ha : 0 < a) (hN : 0 < N) (hn3 : 3 ≤ a * a * N)
    (hB : ∀ v, inLat c v → inStd (a • v)) (hL : ∀ b, inStd b → inLat c (a • b))
    {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} (hJ : IsLev J)
    (hsm : ∀ w, ‖(N : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ congruenceLevelExponent₂ a J w)
    (K : Subgroup (IwahoriModel.VH.UUa F)) (hK : ∀ u, u ∈ K ↔ StabilisesLattice c u.1.val ∧ IsOneModOnLattice c (a * a * N) u.1.val) :
    IsNormalFiniteIndexIn (IwahoriModel.VH.unitaryProductLevel₂ fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (congruenceLevelExponent₂ a J w)) (IwahoriModel.VH.unitaryProductLevel₂ J) ∧
    IsNormalFiniteIndexIn K (IwahoriModel.VH.unitaryProductLevel₂ fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (congruenceLevelExponent₂ a J w)) := by
  classical
  have hKP : ∀ u, u ∈ K ↔ epsMap u ∈ principalLevel c (a * a * N) := fun u => by
    rw [hK, mem_principalLevel_iff, max_eq_left hn3]; rfl
  have hn0 : 0 < a * a * N := by positivity
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u hu
    exact mem_prod.2 fun w => (exists_exponent_openSubgroup w (J w)).choose_spec.1 (hJ.1 w).1
      (SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_left _ _) (mem_prod.1 hu w))
  · intro k hk x hx
    refine mem_prod.2 fun w => ?_
    have := SymplecticTransfer.principalCongruenceSubgroupGL_conj ((hJ.1 w).2 (mem_prod.1 hk w)) (mem_prod.1 hx w)
    rw [← map_inv, ← map_mul, ← map_mul] at this
    exact this
  · exact fin_index J (congruenceLevelExponent₂ a J) (fun w => (hJ.1 w).2) (finite_mexp_ne_zero ha hJ)
  · intro u hu
    exact mem_prod.2 fun w => of_level ha hn3 hB hL ((hKP u).1 hu) w _ (hsm w)
  · intro k hk x hx
    have h1 := in_level (n := 1) ha one_pos hB hL hk fun w => by
      rw [mul_one]; exact le_max_right _ _
    have := Kof_conj c (principalLevelMaxThree c.D (a * a * N)) rfl (lt_of_lt_of_le (by norm_num) (le_max_right _ 3))
      (epsMap k) (epsMap x) h1.1 ((hKP x).1 hx)
    rw [← map_inv, ← map_mul, ← map_mul] at this
    exact (hKP _).2 this
  · let m'' : Pl F → ℕ := fun w => max (congruenceLevelExponent₂ a J w) (natExponentAt (a * a * (a * a * N)) w)
    have h2 : {w | m'' w ≠ 0}.Finite := ((finite_mexp_ne_zero ha hJ).union (exN_finite (N := a * a * (a * a * N)) (by positivity))).subset
      fun w hw => by
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
        exact hw (by simp [m'', hn.2, hn.1])
    have h3 := fin_index (fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (congruenceLevelExponent₂ a J w)) m'' (fun w => SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _) h2
    refine Subgroup.finiteIndex_of_le (H := (IwahoriModel.VH.unitaryProductLevel₂ fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (m'' w)).subgroupOf _)
      (Subgroup.subgroupOf_mono _ fun u hu => ?_)
    exact (hK u).2 (in_level ha hn0 hB hL hu fun w => le_max_right _ _)

end CongruenceLevelExponent
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing Matrix
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂ Trait IsProj EtaleHypercohomology done)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (SmoothAmbientOverTrait GenericallyEtaleCorrespondence CorrespondenceBaseChange₂ HasImagQuadraticSplitAtTwo IsHecke KillsBelow ProdAt Reps SplitsCompletelyIn)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ IsLocalUnitaryEmbedding unitaryProductLevel₂)
open _root_.ArithmeticGroupCohomology (IsLev Level)
open IwahoriModel.SG (Dat Lev Sh NaiveModuliObject PELLocalDataAtPlace OvL ValuedInNumberField HeckePointDescription)
def IsHeckeCorrAnyLevel : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (g : UnitarySimilitudeGroupData₂ F) (e𝒢 : g.𝒢 ≃* GUa F)
  (eΓ : g.Γ ≃* GUq F) (n : ℕ) (i : IwahoriModel.SG.Lev c.D) (V : UniformisedComplexVariety g n)
  (SX : IwahoriModel.SG.Sh i c.sC) (e : V.X ≅ SX.X) (eD : V.D ≃ₜ HermitianDomain F)
  (L : SplitPlaceIdempotents c.D.O c.D.I) (O₀ : Type) [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [CharZero O₀]
  (s₀ : 𝓞 c.k →+* O₀) (inj : Function.Injective s₀) (ok : i.Ok s₀) (ov : IwahoriModel.SG.OvL L s₀)
  (hn' : ¬ L.l ∣ i.n) (ht' : ¬ L.l ∣ i.t) (hm' : ¬ L.l ∣ i.m) (S : IwahoriModel.SG.Sh i s₀)
  (dm : ℕ) [SmoothOfRelativeDimension dm S.f] (Xb : EtaleCohomologyTheory.SmallScheme₂) (fb : Xb ⟶ Sp O₀) (proj : EtaleCohomologyTheory.IsProj fb) (jX : S.X ⟶ Xb)
  [IsOpenImmersion jX] (jf : jX ≫ fb = S.f) (s : O₀ →+* ℂ) (a : SX.X ⟶ S.X) (w : c.D.I) (u : AdelicSymplecticBasics.Pl F)
  (lw : IwahoriModel.SG.PELLocalDataAtPlace c.D L w u) (j : ℕ)
  (J : IwahoriModel.IsogenyCorrespondence.HeckeCorrespondenceScheme ⟨c.k, c.D, i, L, O₀, s₀, inj, ok, ov, hn', ht', hm', S, dm, Xb, fb, proj, jX, jf⟩ w j)
  (δ : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv F u)) (C' : EtaleCohomologyTheory.SmallScheme₂) (bC : C' ⟶ J.C) (c₁ c₂ : C' ⟶ V.X),
  UnitaryLift.Unr F → (g.K n).map e𝒢.toMonoidHom = Kof c i → e.hom ≫ SX.f = V.j ≫ V.f →
  (∀ x : IwahoriModel.VH.UUa F, (e𝒢 (g.ε x)).1 = x.1) → Function.Injective s → s.comp s₀ = c.sC → IsPullback a SX.f S.f (specMapOfRingHom₂ s) →
  (∀ (o : IwahoriModel.SG.NaiveModuliObject i ℂ) (y : Sp ℂ ⟶ SX.X), y ≫ SX.c = SX.pt (RingHom.id ℂ) o →
    y ≫ a ≫ S.c = S.pt s o) →
  (∀ ζ (x : g.𝒢), PtOf c i SX (UnitaryCusps.standardFrame (eD ζ).1) (e𝒢 x) ((V.u ζ x).1 ≫ e.hom)) →
  (∀ (γ : g.Γ) ζ, (eD (γ • ζ)).1 = moebiusAction (eΓ γ).1.val (eD ζ).1) →
  (∀ γ, ∃ h, e𝒢 (g.ι γ) = ⟨rationalToAdelicGL₂ (eΓ γ).1, h⟩) →
  (∀ (jl : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv F u) →* IwahoriModel.VH.UUa F), IwahoriModel.VH.IsLocalUnitaryEmbedding u jl → ∀ δ, (c.eG (lw.inc δ)).1 = (jl δ).1) →
  1 ≤ j → j ≤ 2 * Rank.r → δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) j → c₂ ≫ V.j ≫ V.f = c₁ ≫ V.j ≫ V.f → IsPullback bC c₂ J.c₂ (e.hom ≫ a) → c₁ ≫ e.hom ≫ a = bC ≫ J.c₁ →
  IwahoriModel.IsogenyCorrespondence.HeckeCorrGeometricPoints → IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFiniteEtale → V.IsHeckeCorrespondence (e𝒢.symm (c.eG (lw.inc δ))) c₁ c₂
def UniformisationAtPrincipalLevel : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], HasImagQuadraticSplitAtTwo F → UnitaryLift.Unr F →
  ∃ (c : UnitaryPELSetting F) (g : UnitarySimilitudeGroupData₂ F) (e𝒢 : g.𝒢 ≃* GUa F) (eΓ : g.Γ ≃* GUq F),
    (∀ γ, ∃ h, e𝒢 (g.ι γ) = ⟨rationalToAdelicGL₂ (eΓ γ).1, h⟩) ∧ (∀ x : UUa F, (e𝒢 (g.ε x)).1 = x.1) ∧
    (∀ (n t : ℕ) (hn : 4 * Rank.r + 10 ≤ n) (ht : 4 ≤ t), (g.K n).map e𝒢.toMonoidHom = Kof c (principalLevelOfType c.D n t (by omega) ht)) ∧
    ∀ (n : ℕ) (i : Lev c.D), (g.K n).map e𝒢.toMonoidHom = Kof c i →
    ∀ S : Sh i c.sC, ∃ (V : UniformisedComplexVariety g n) (e : V.X ≅ S.X) (eD : V.D ≃ₜ HermitianDomain F),
      e.hom ≫ S.f = V.j ≫ V.f ∧ (∀ (γ : g.Γ) ζ, (eD (γ • ζ)).1 = moebiusAction (eΓ γ).1.val (eD ζ).1) ∧
      ∀ ζ (x : g.𝒢), PtOf c i S (UnitaryCusps.standardFrame (eD ζ).1) (e𝒢 x) ((V.u ζ x).1 ≫ e.hom)
def CofEx : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (g : UnitarySimilitudeGroupData₂ F) (e𝒢 : g.𝒢 ≃* GUa F),
  (∀ x : UUa F, (e𝒢 (g.ε x)).1 = x.1) →
  (∀ (n t : ℕ) (hn : 4 * Rank.r + 10 ≤ n) (ht : 4 ≤ t), (g.K n).map e𝒢.toMonoidHom = Kof c (principalLevelOfType c.D n t (by omega) ht)) →
  CofinalTwoNormalSteps g
def FullLevelSubgroups : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (n t p e : ℕ) (hn : 3 ≤ n) (ht : 4 ≤ t) (hp : p.Prime)
  (h : 0 < n * p ^ e) (h3 : 3 ≤ n * p ^ e), p ∣ n →
  ((principalLevelOfType D n t hn ht).full (n * p ^ e) h).K = (principalLevelOfType D (n * p ^ e) t h3 ht).K ∧
  (principalLevelOfType D (n * p ^ e) t h3 ht).K ≤ (principalLevelOfType D n t hn ht).K ∧
  (∀ a ∈ (principalLevelOfType D n t hn ht).K, ∀ x ∈ (principalLevelOfType D (n * p ^ e) t h3 ht).K, a * x * a⁻¹ ∈ (principalLevelOfType D (n * p ^ e) t h3 ht).K) ∧
  ∀ a ∈ (principalLevelOfType D n t hn ht).K, a ^ p ^ e ∈ (principalLevelOfType D (n * p ^ e) t h3 ht).K
def TwUp : Prop := ∀ (b : TowerBaseData) (i₀ : Lev b.D) (dm M : ℕ) (hM : 0 < M) (X₀ : TowerLevelModel b i₀ dm), ¬ b.L.l ∣ M →
  ∃ (X : TowerLevelModel b (i₀.full M hM) dm) (π : X.S.X ⟶ X₀.S.X) (πA : X.A.X ⟶ X₀.A.X) (πs : X.A.Xs ⟶ X₀.A.Xs),
    HeckePointDescription X₀.S X.S 1 π ∧ IsFinite π ∧ Etale π ∧ Surjective π ∧
    (∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (s : b.O₀ →+* T) (x : Sp T ⟶ X.S.X)
      (u : NaiveModuliObject (i₀.full M hM) T) (u₀ : NaiveModuliObject i₀ T), X.cx.IsObjectAtPoint s x u → X₀.cx.IsObjectAtPoint s (x ≫ π) u₀ →
      ∃ θ : _root_.UnitaryShimuraModels.AbS.Hom u.X u₀.X, IsIso (_root_.UnitaryShimuraModels.AbS.Hom.m θ) ∧ _root_.UnitaryShimuraModels.IsOrderLinearHom u.ι u₀.ι θ ∧
        Mult (IsogenyCorrespondence.pcl u) (IsogenyCorrespondence.pcl u₀) θ 1) ∧
    IsPullback X.a πA π X₀.a ∧ πA ≫ X₀.A.f = X.A.f ∧ IsPullback X.A.i πs πA X₀.A.i ∧ πs ≫ X₀.A.fs = X.A.fs ∧
    ∀ U₀ : X₀.A.Xs.Opens, X₀.IsOrd U₀ → X.IsOrd (πs ⁻¹ᵁ U₀) ∧
      ((∀ U : Set X₀.A.Xs, IsClopen U → U.Nonempty → ∃ x : X₀.A.Pts, x.pt ∈ U ∧ x.pt ∈ U₀) →
        ∀ U : Set X.A.Xs, IsClopen U → U.Nonempty → ∃ x : X.A.Pts, x.pt ∈ U ∧ x.pt ∈ πs ⁻¹ᵁ U₀)
def ComplexFibreIsModel : Prop := ∀ (b : TowerBaseData) (i : Lev b.D) (dm : ℕ) (X : TowerLevelModel b i dm) (σ : AlgebraicClosure ℚ →+* ℂ),
  ∃ (SX : Sh i ((σ.comp (b.𝒪.subtype.comp b.r)).comp b.s₀)) (bS : SX.X ⟶ X.A.Xe), IsPullback bS SX.f X.A.fe (specMapOfRingHom₂ σ) ∧
    ∀ (o : NaiveModuliObject i ℂ) (y : Sp ℂ ⟶ SX.X), y ≫ SX.c = SX.pt (RingHom.id ℂ) o →
      y ≫ (bS ≫ X.A.g ≫ X.a) ≫ X.S.c = X.S.pt (σ.comp (b.𝒪.subtype.comp b.r)) o
def RepsCard : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (ℓ : ℕ) (ι : Type) [Fintype ι] (w : ι → Pl F),
  ℓ.Prime → SplitsCompletelyIn F ℓ → Reps ℓ w → Fintype.card ι = Fintype.card (InfinitePlace F)
def HsLevelR : Prop := ∀ (S T Γ 𝒢 : Type) [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢)
  (K' K : Subgroup 𝒢) (a' : (Level.triv S K').Act T) (a : (Level.triv S K).Act T) (t : T) (n : ℕ), K' ≤ K →
  (∀ k ∈ K, ∀ x ∈ K', k * x * k⁻¹ ∈ K') → (K'.subgroupOf K).FiniteIndex → (∀ s, a.op s = a'.op s) →
  (∀ s, ∀ k ∈ K, MonoidAlgebra.single k (1 : S) * a'.op s - a'.op s * MonoidAlgebra.single k 1 ∈ (Level.triv S K').ideal) →
  KillsBelow a' S ι t n → KillsBelow a S ι (t ^ n) n
def HeckeRingTransfer : Prop := ∀ (S T T' Γ 𝒢 I : Type) [CommRing S] [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T'] [Group Γ]
  [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (a : (Level.triv S K).Act T) (a' : (Level.triv S K).Act T') (t : I → T)
  (t' : I → T') (Q : MvPolynomial I ℤ) (n : ℕ), (∀ i, a'.op (t' i) - a.op (t i) ∈ (Level.triv S K).ideal) →
  KillsBelow a S ι (MvPolynomial.aeval t Q) n → KillsBelow a' S ι (MvPolynomial.aeval t' Q) n
def PackTOf : Prop := UniformisationAtPrincipalLevel → CofEx → FullLevelSubgroups → TwUp → ComplexFibreIsModel → RepsCard → IsHeckeCorrAnyLevel → LocEnd → IwahoriModel.SG.V4AllY → IwahoriModel.SG.ShEx →
  IwahoriModel.SG.GalAct → IwahoriModel.SG.LevFin → IsogenyCorrespondence.IsogenyLatticeDictionary → IsogenyCorrespondence.HeckeCorrespondenceExists → IsogenyCorrespondence.HeckeCorrIntegralPoints → IsogenyCorrespondence.HeckeCorrGeometricPoints → IsogenyCorrespondence.HeckeCorrLegsFiniteEtale → IsogenyCorrespondence.ObjAt → OrdAll → AlgebraicValuationRingsAbovePrime → UniformisedCompactification.Cmp → TowerGeometricDataExists
def VanOfTOf : Prop := HsLevelR → HeckeRingTransfer → ActLoc → UnitaryLevelProduct → VanOfT
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv)
open _root_.ArithmeticGroupCohomology (IsLev)
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
open AdelicSimilitudeCharacter IntegralAdeleLattice LevelSubgroupConjugation LocalLevelFiniteIndex PrincipalLevelCofinal CongruenceLevelExponent

theorem cofEx : CofEx := by
  intro F _ _ _ c g e𝒢 hε hK J p m hJ hp hm
  classical
  obtain ⟨a, ha, hB, hL⟩ := lattice_cmp c
  have hM := finite_mexp_ne_zero ha hJ
  obtain ⟨P, hP, hPn⟩ := exists_small hM.toFinset (fun w => (SymplecticTransfer.qv w)⁻¹ ^ congruenceLevelExponent₂ a J w)
    fun w => pow_pos (SymplecticTransfer.inv_residueCard_pos₂ w) _
  have hN : 0 < m * P * (4 * Rank.r + 10) := by positivity
  have hsm : ∀ w, ‖((m * P * (4 * Rank.r + 10) : ℕ) : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ congruenceLevelExponent₂ a J w := fun w => by
    by_cases hw : w ∈ hM.toFinset
    · rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul]
      calc ‖(m : Fv F w)‖ * ‖(P : Fv F w)‖ * ‖(((4 * Rank.r + 10 : ℕ) : ℕ) : Fv F w)‖ ≤ 1 * ‖(P : Fv F w)‖ * 1 := by
            gcongr
            · exact norm_nat_le _ _
            · exact norm_nat_le _ _
        _ ≤ _ := by rw [one_mul, mul_one]; exact hPn w hw
    · have : congruenceLevelExponent₂ a J w = 0 := by simpa using hw
      rw [this, pow_zero]; exact norm_nat_le _ _
  have hSp := exN_finite (F := F) hp.pos
  refine ⟨a * a * (m * P * (4 * Rank.r + 10)), {w | J w ≠ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))} ∪ {w | natExponentAt p w ≠ 0} ∪
      {w | natExponentAt (a * a) w ≠ 0}, by positivity, ⟨a * a * P * (4 * Rank.r + 10), by ring⟩,
      (hJ.2.union hSp).union (exN_finite (by positivity)), ?_⟩
  intro J' hJ' hD
  have hoff : ∀ w, natExponentAt p w = 0 → J' w = J w := fun w hw => (hD w).2.1 fun hpw => natExponentAt_ne_zero_of_mem hp.pos hpw hw
  obtain ⟨e, he⟩ := exists_pow (p := p) hSp.toFinset (fun w hw => by simpa using hw)
    (fun w => (SymplecticTransfer.qv w)⁻¹ ^ congruenceLevelExponent₂ a J' w) fun w => pow_pos (SymplecticTransfer.inv_residueCard_pos₂ w) _
  have hsm' : ∀ w, ‖((m * P * (4 * Rank.r + 10) * p ^ e : ℕ) : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ congruenceLevelExponent₂ a J' w := fun w => by
    rw [Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow]
    by_cases hw : natExponentAt p w = 0
    · have h1 : congruenceLevelExponent₂ a J' w = congruenceLevelExponent₂ a J w := by simp only [congruenceLevelExponent₂, hoff w hw]
      rw [h1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_nat_le _ _))).trans (hsm w)
    · exact (mul_le_of_le_one_left (by positivity) (norm_nat_le _ _)).trans (he w (by simpa using hw))
  have hL4 : 4 * Rank.r + 10 ≤ a * a * (m * P * (4 * Rank.r + 10) * p ^ e) := by
    have : 0 < a * a * m * P * p ^ e := by have := hp.pos; positivity
    calc 4 * Rank.r + 10 ≤ (a * a * m * P * p ^ e) * (4 * Rank.r + 10) := Nat.le_mul_of_pos_left _ this
      _ = _ := by ring
  have hKc : ∀ u, u ∈ (g.K (a * a * (m * P * (4 * Rank.r + 10) * p ^ e))).comap g.ε ↔
      StabilisesLattice c u.1.val ∧ IsOneModOnLattice c (a * a * (m * P * (4 * Rank.r + 10) * p ^ e)) u.1.val := fun u => by
    rw [Subgroup.mem_comap, ← Subgroup.mem_map_iff_mem (f := e𝒢.toMonoidHom) e𝒢.injective, hK _ 4 hL4 le_rfl]
    have := Kof_iff c (principalLevelOfType c.D (a * a * (m * P * (4 * Rank.r + 10) * p ^ e)) 4 (by omega) le_rfl) rfl
      (show 0 < a * a * (m * P * (4 * Rank.r + 10) * p ^ e) by omega) (e𝒢 (g.ε u))
    rw [hε u] at this
    exact this
  have hst := steps c (N := m * P * (4 * Rank.r + 10) * p ^ e) ha (by have := hp.pos; positivity) (by omega) hB hL hJ' hsm' _ hKc
  refine ⟨e, fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (congruenceLevelExponent₂ a J' w), isLev_principalCongruenceSubgroup_mexp ha hJ', fun w hw => ?_, hst.1, ?_⟩
  · simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hw
    have h1 : J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := (hoff w hw.1.2).trans hw.1.1
    refine ⟨h1, ?_⟩
    show SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (congruenceLevelExponent₂ a J' w) = _
    rw [congruenceLevelExponent_eq_zero h1 hw.2, SymplecticTransfer.principalCongruenceSubgroupGL_zero]
  · rw [show a * a * (m * P * (4 * Rank.r + 10)) * p ^ e = a * a * (m * P * (4 * Rank.r + 10) * p ^ e) by ring]
    exact hst.2

end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.TorsionChartForget
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS

theorem isUnit_natCast_of_not_dvd {O : Type} [CommRing O] [IsLocalRing O] {l n : ℕ} (hl : l.Prime) (hL : (l : O) ∈ maximalIdeal O)
    (h : ¬ l ∣ n) : IsUnit (n : O) := by
  by_contra hn
  have hn' : (n : O) ∈ maximalIdeal O := (mem_maximalIdeal _).2 hn
  have hco : Nat.gcd l n = 1 := hl.coprime_iff_not_dvd.2 h
  have e : ((1 : ℤ) : O) = ((l * Nat.gcdA l n + n * Nat.gcdB l n : ℤ) : O) := by
    rw [← Nat.gcd_eq_gcd_ab, hco]; simp
  push_cast at e
  have h1 : (1 : O) ∈ maximalIdeal O := by
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hL) (Ideal.mul_mem_right _ _ hn')
  exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem exists_isPullback_lift_base {C : Type*} [Category C] {A A0 X X0 B Z : C} {a : A ⟶ X} {fA : A ⟶ B} {π : X ⟶ X0}
    {a0 : A0 ⟶ X0} {f0 : A0 ⟶ B} {f : X0 ⟶ Z} {g : B ⟶ Z} (h0 : IsPullback a0 f0 f g)
    (h : IsPullback a fA (π ≫ f) g) : ∃ πA : A ⟶ A0, IsPullback a πA π a0 ∧ πA ≫ f0 = fA := by
  refine ⟨h0.lift (a ≫ π) fA (by rw [Category.assoc]; exact h.w), ?_, h0.lift_snd _ _ _⟩
  exact IsPullback.of_bot (by rw [h0.lift_snd]; exact h) (h0.lift_fst _ _ _).symm h0

theorem card_iso {κ : Type} [Field κ] {g : ℕ} {X Y : AbS κ g} (θ : Hom X Y) (hθ : IsIso (Hom.m θ)) (l : ℕ) :
    Nat.card {x : X.P κ // l • x = 0} = Nat.card {y : Y.P κ // l • y = 0} := by
  let φ := Hom.app θ (spm (algebraMap κ κ))
  have inj : Function.Injective φ := fun x y hxy => by
    have := congrArg Subtype.val hxy
    simp only [φ, Hom.app_val] at this
    exact Subtype.ext ((cancel_mono _).1 this)
  have surj : Function.Surjective φ := fun y => by
    refine ⟨⟨y.1 ≫ inv (Hom.m θ), ?_⟩, ?_⟩
    · rw [Category.assoc, ← Hom.over θ, IsIso.inv_hom_id_assoc]; exact y.2
    · apply Subtype.ext
      show (y.1 ≫ inv (Hom.m θ)) ≫ Hom.m θ = y.1
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let e : X.P κ ≃+ Y.P κ := AddEquiv.ofBijective φ ⟨inj, surj⟩
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    show _ ↔ l • e x = 0
    rw [← map_nsmul, AddEquiv.map_eq_zero_iff])

theorem ex_pt (cp : _root_.MiddleDegreeVanishing.HeckeCorrespondence.ClosedPointsClosure) {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₄} (f : X ⟶ Sp κ)
    [LocallyOfFiniteType f] (V : Set X) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ x : _root_.MiddleDegreeVanishing.HeckeCorrespondence.RationalPointOver f, x.pt ∈ V := by
  by_contra H
  push_neg at H
  have := (cp κ X f).2.1 Set.univ Vᶜ isClosed_univ hV.isClosed_compl fun x _ => H x
  obtain ⟨y, hy⟩ := hne
  exact this (Set.mem_univ y) hy

theorem clopen_im {X Y : SmallScheme₄} (p : X ⟶ Y) [IsFinite p] [Etale p] (U : Set X) (hU : IsClopen U) :
    IsClopen (p.base '' U) :=
  ⟨p.isClosedMap _ hU.1, p.isOpenMap _ hU.2⟩

end IwahoriModel.TorsionChartForget
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory groupCohomology ArithmeticGroupCohomology
noncomputable section
namespace IwahoriModel
theorem hsLevelR : HsLevelR := by
  intro S T Γ 𝒢 _ _ _ _ _ ι K' K a' a t n hle hnorm hfin hop hcomm hk
  have : (K'.subgroupOf K).Normal := ⟨fun x hx y => by
    simpa [Subgroup.mem_subgroupOf] using hnorm y.1 y.2 x.1 (Subgroup.mem_subgroupOf.1 hx)⟩
  have : Finite (K ⧸ K'.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
  exact FiniteProjectiveSwap.descent (π := QuotientGroup.mk' (K'.subgroupOf K))
    ⟨hle, fun k => by simp [Subgroup.mem_subgroupOf], QuotientGroup.mk'_surjective _, hcomm⟩ ι a hop hk
theorem heckeRingTransfer_holds : HeckeRingTransfer := by
  intro S T T' Γ 𝒢 I _ _ _ _ _ _ _ ι K a a' t t' Q n ht h b hb x
  exact MiddleDegreeVanishing.CoefficientCoordinatePolynomial.kill_transfer (J := Unit) (coef a S ι) (coef a' S ι) (fun _ => FiniteProjectiveSwap.swapFn a a')
    (fun _ => FiniteProjectiveSwap.swapFn a' a) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun y => by simp; rfl)
    (MvPolynomial.aeval t Q) (MvPolynomial.aeval t' Q) (fun _ y => FiniteProjectiveSwap.swap_poly ht Q y) b (h b hb) x
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory EtaleCohomologyTheory NumberField
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (KillsBelow ProdAt)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ IsLocalUnitaryEmbedding unitaryProductLevel₂)
open _root_.ArithmeticGroupCohomology (Level dbl)

theorem vanOfTOf : VanOfTOf := by
  intro hHs hCf hAL hPU Φ hPk hM hSp hCoh d
  obtain ⟨N₀, hN₀⟩ := hCoh d
  refine ⟨N₀ * (Rank.r ^ 2 * d) * (Rank.r ^ 2 * d), ?_⟩
  intro F _ _ _ hIQ hUr hd _ p hp J hJ
  subst hd
  classical
  obtain ⟨g, hcof, hg⟩ := hPk F hIQ hUr
  obtain ⟨m, hm0, hm⟩ := hg p (Φ p) hp (hSp p hp)
  obtain ⟨n, B, hn0, hmn, hBf, hJ'⟩ := hcof J p m hJ hp hm0
  obtain ⟨bad₁, hbad₁⟩ := hm n hn0 hmn
  obtain ⟨hKG, hPU2, hPU3⟩ := hPU F
  obtain ⟨bad₃, hbad₃⟩ : ∃ bad₃ : Finset ℕ, ∀ ℓ ∉ bad₃, ∀ u ∈ B,
      Nat.card (𝓞 F ⧸ u.asIdeal) ≠ ℓ ∧ Nat.card (𝓞 F ⧸ (UnitaryLift.cP u).asIdeal) ≠ ℓ :=
    ⟨hBf.toFinset.image (fun u => Nat.card (𝓞 F ⧸ u.asIdeal)) ∪
      hBf.toFinset.image (fun u => Nat.card (𝓞 F ⧸ (UnitaryLift.cP u).asIdeal)), fun ℓ hℓ u hu =>
      ⟨fun h => hℓ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, hBf.mem_toFinset.2 hu, h⟩)),
        fun h => hℓ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, hBf.mem_toFinset.2 hu, h⟩))⟩⟩
  refine ⟨bad₁ ∪ bad₃, fun ℓ hℓ hbad hsplit k J' hJ'l hdeep ι _ w j hrep hloc T _ _ a t ht0 ht => ?_⟩
  simp only [Finset.mem_union, not_or] at hbad
  obtain ⟨hb1, hb3⟩ := hbad
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro b _ x
    have : Subsingleton T := subsingleton_of_zero_eq_one (by
      rw [← map_one (algebraMap (ZMod (p ^ 0)) T), ← map_zero (algebraMap (ZMod (p ^ 0)) T)]
      congr 1)
    rw [Subsingleton.elim ((∏ v, UnitaryVanishing.genericHeckeElement₂ ℓ (t v)) ^ _) 0, zero_smul]
  have := GenericCohomologyBaseChange.coef_zmod_prime_pow p k hp hk
  obtain ⟨e, J'', hJ''l, hB, hst1, hst2⟩ := hJ' J' hJ'l hdeep
  obtain ⟨hcard, hall⟩ := hbad₁ ℓ hℓ hb1 hsplit ι w j hrep hloc
  obtain ⟨hPn, W, Tc, V, σ, b', c, hl, hIsT, hpb, hcc, hcor⟩ := hall e
  have hc : ∀ v, Nat.card (𝓞 F ⧸ (w v).asIdeal) = ℓ := fun v => (hsplit (w v) (hrep.1 v).1).1
  have hnB : ∀ v, w v ∉ B ∧ UnitaryLift.cP (w v) ∉ B := fun v =>
    ⟨fun h => (hbad₃ ℓ hb3 _ h).1 (hc v),
      fun h => (hbad₃ ℓ hb3 _ h).2 (by rw [UnitaryLift.cP, UnitaryLift.cP, AutomorphyLiftingStatement.cPl_cPl]; exact hc v)⟩
  have hcomm : Pairwise fun v v' => ∀ x y, Commute (j v x) (j v' y) := by
    intro v v' hvv'
    have hu := hrep.2 (w v') (hrep.1 v').1
    exact hPU3 (w v) (w v') (j v) (j v') (hloc v) (hloc v') (fun h => hvv' (hu.unique (Or.inl h) (Or.inl rfl)))
      (fun h => hvv' (hu.unique (Or.inr h) (Or.inl rfl)))
  set jL := MonoidHom.noncommPiCoprod j hcomm
  have hjL : ∀ v h, jL (Pi.mulSingle v h) = j v h := fun v h => MonoidHom.noncommPiCoprod_mulSingle _ _ _
  have hP' : ∀ v, ProdAt (j v) (UnitarySimilitudeShimura.KOs (w v) (2 * Rank.r)) (unitaryProductLevel₂ J') := fun v =>
    hPU2 J' (w v) (j v) (hB _ (hnB v).1).1 (hB _ (hnB v).2).1 (hrep.1 v).2 (hloc v)
  have hP'' : ∀ v, ProdAt (j v) (UnitarySimilitudeShimura.KOs (w v) (2 * Rank.r)) (unitaryProductLevel₂ J'') := fun v =>
    hPU2 J'' (w v) (j v) (hB _ (hnB v).1).2 (hB _ (hnB v).2).2 (hrep.1 v).2 (hloc v)
  have Xn := _root_.MiddleDegreeVanishing.IdealConjugateAction.prod_pi (g.ε.comp jL) (fun v => g.ε.comp (j v)) (fun v h => by simp [hjL]) _ _ hPn
  have Xc := _root_.MiddleDegreeVanishing.IdealConjugateAction.prod_pi jL j hjL _ _ fun v => _root_.MiddleDegreeVanishing.IdealConjugateAction.prodAt_comap g.ε_inj (hPn v)
  have X'' := _root_.MiddleDegreeVanishing.IdealConjugateAction.prod_pi jL j hjL _ _ hP''
  have X' := _root_.MiddleDegreeVanishing.IdealConjugateAction.prod_pi jL j hjL _ _ hP'
  have hO := fun (v : ι) (δ : GL (Fin (2 * Rank.r)) (Fv F (w v))) => IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.orb_fin (w v) δ
  obtain ⟨aL, haL⟩ := hAL (ZMod (p ^ k)) F ι w
  obtain ⟨a₁, ha₁⟩ := _root_.MiddleDegreeVanishing.actPush (ZMod (p ^ k)) _ _ g.𝒢 _ aL (g.ε.comp jL) (g.K (n * p ^ e)) Xn.1 Xn.2
  obtain ⟨a₂, ha₂⟩ := _root_.MiddleDegreeVanishing.actPush (ZMod (p ^ k)) _ _ _ _ aL jL ((g.K (n * p ^ e)).comap g.ε) Xc.1 Xc.2
  obtain ⟨a₃, ha₃⟩ := _root_.MiddleDegreeVanishing.actPush (ZMod (p ^ k)) _ _ _ _ aL jL (unitaryProductLevel₂ J'') X''.1 X''.2
  obtain ⟨a₄, ha₄⟩ := _root_.MiddleDegreeVanishing.actPush (ZMod (p ^ k)) _ _ _ _ aL jL (unitaryProductLevel₂ J') X'.1 X'.2
  have hN := hN₀ p k hp hk ι hcard W Tc hIsT
  rw [hl] at hN
  have hpK : ((p : ℕ) : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hNV := GenericCohomologyBaseChange.hecke_vanishing_baseChange (ZMod (p ^ k)) W.X.A Tc V.X (V.j ≫ V.f) σ b' c hpb hpK (fun _ => ℓ) N₀ _ hN
  have s1 := GenericCohomologyBaseChange.step_one hM _root_.MiddleDegreeVanishing.heckeActionOnGroupCohomology_holds _root_.MiddleDegreeVanishing.sumFib _root_.MiddleDegreeVanishing.corrCpt g (n * p ^ e) V p k ℓ w j _
    (fun v i => (c v i).c₁) (fun v i => (c v i).c₂) hcor N₀ hNV hPn a₁ fun v i δ hi1 hi4 hδ =>
      GenericCohomologyBaseChange.push_dbl (g.ε.comp jL) Xn.1 _ _ (MonoidHom.ext fun h => by simp [hjL]) _ δ (hO v δ)
        (haL v i δ hi4 hδ) (ha₁ _)
  have s2 := _root_.MiddleDegreeVanishing.simKer (ZMod (p ^ k)) _ (UUq F) (UUa F) g.Γ g.𝒢 (rationalToAdelicUnitary₂ F) g.ι g.e g.ε (g.K (n * p ^ e)) a₂ a₁
    _ _ g.e_inj g.ε_inj g.nrm g.sq (g.rat _) (fun s => by rw [ha₁, ha₂, _root_.MiddleDegreeVanishing.IdealConjugateAction.mapDomain_comp]) s1
  have s3 := hHs (ZMod (p ^ k)) _ (UUq F) (UUa F) (rationalToAdelicUnitary₂ F) _ _ a₂ a₃ _ _ hst2.1 hst2.2.1 hst2.2.2
    (fun s => by rw [ha₂, ha₃])
    (fun s k hk => by rw [ha₂]; exact _root_.MiddleDegreeVanishing.IdealConjugateAction.comm_mod jL _ _ _ Xc.1 X''.2 (aL.mem s) hk) s2
  have s4 := hHs (ZMod (p ^ k)) _ (UUq F) (UUa F) (rationalToAdelicUnitary₂ F) _ _ a₃ a₄ _ _ hst1.1 hst1.2.1 hst1.2.2
    (fun s => by rw [ha₃, ha₄])
    (fun s k hk => by rw [ha₃]; exact _root_.MiddleDegreeVanishing.IdealConjugateAction.comm_mod jL _ _ _ X''.1 X'.2 (aL.mem s) hk) s3
  have key := hCf (ZMod (p ^ k)) _ T (UUq F) (UUa F) (ι × Fin (2 * Rank.r + 1)) (rationalToAdelicUnitary₂ F) (unitaryProductLevel₂ J') a₄ a
    (fun x => if x.2.val = 0 then 1 else MvPolynomial.X (x.1, x.2.val)) (fun x => t x.1 x.2.val)
    ((∏ v, UnitaryVanishing.genericHeckeElement₂ ℓ fun i => if h : i < 2 * Rank.r + 1 then MvPolynomial.X (v, ⟨i, h⟩) else 0) ^
      (N₀ * (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) * (Rank.r ^ 2 * Fintype.card (InfinitePlace F))))
    (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) ?_ ?_
  · rwa [GenericCohomologyBaseChange.aeval_gen _ _ _ t fun _ _ => rfl] at key
  · rintro ⟨v, i⟩
    simp only
    by_cases hi : i.val = 0
    · rw [if_pos hi, hi, ht0]
      have h1 : a.op 1 - 1 ∈ (Level.triv (ZMod (p ^ k)) (unitaryProductLevel₂ J')).ideal := by
        simpa [MonoidAlgebra.one_def] using a.alg 1
      have h2 : a₄.op 1 - 1 ∈ (Level.triv (ZMod (p ^ k)) (unitaryProductLevel₂ J')).ideal := by
        simpa [MonoidAlgebra.one_def] using a₄.alg 1
      have := sub_mem h1 h2
      rwa [sub_sub_sub_cancel_right] at this
    · rw [if_neg hi]
      obtain ⟨δ, hδ, hd⟩ := ht v i.val (by omega) (by omega)
      have h3 := GenericCohomologyBaseChange.push_dbl jL X'.1 _ (j v) (MonoidHom.ext fun h => by simp [hjL]) _ δ (hO v δ)
        (haL v i.val δ (by omega) hδ) (ha₄ _)
      rw [hKG] at h3
      have := sub_mem hd h3
      rwa [sub_sub_sub_cancel_right] at this
  · rw [GenericCohomologyBaseChange.aeval_gen _ _ _ (fun v i => if i = 0 then 1 else MvPolynomial.X (v, i)) fun _ _ => rfl,
      pow_mul _ (N₀ * _), pow_mul _ N₀]
    exact s4

end IwahoriModel
end
end
