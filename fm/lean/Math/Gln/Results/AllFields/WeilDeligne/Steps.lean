import Gln.Results.AllFields.WeilDeligne.Statement
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix FontaineMazurTheory.Automorphy.CMFields

noncomputable section
namespace MainClauses.ArithmeticGeometry.Place
open LocalCorrespondence (LF lf LocalFieldModel)
open LocalCorrespondence.LF (deg)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentation (Fam)

def AgreesOnModel {x : LF} (M : LocalFieldModel x) {y : WeilDeligneTheory.Pt} {E : Type} [Field E] {n : ℕ} (V : WeilDeligne x E n) (U : WeilDeligneTheory.WeilDeligneRep₂ y.k y.P E n) : Prop :=
  U.N = V.N ∧ ∀ w w', w'.val = (M.θ w).val → U.ρ w' = V.ρ w

def Along {x : LF} (M : LocalFieldModel x) {k : Fld} {G : Type} [Group G] (R : Gal(x.Kb/x.K) →* G) (S : Gal(Qb/k) →* G) : Prop :=
  ∀ (s : Gal(x.Kb/x.K)) (g : Gal(Qb/k)), (∀ z, M.ι (g z) = s (M.ι z)) → R s = S g

def St_flat : Prop := ∀ (x : LF) (M : LocalFieldModel x) (y : WeilDeligneTheory.Pt), M.pt = y → (∀ w' : y.W, ∃ w, w'.val = (M.θ w).val) ∧ (∀ w, ∃ w' : y.W, w'.val = (M.θ w).val) ∧
  (∀ w, WeilDeligneTheory.deg y.k y.P (M.θ w).val = deg w ∧ (deg w = 0 ↔ (M.θ w).val ∈ WeilDeligneTheory.LocalInertiaGroup y.k y.P)) ∧
  (∀ s s' : Gal(x.Kb/x.K), (∀ z, s (M.ι z) = s' (M.ι z)) → s = s') ∧
  ∀ (E : Type) [Field E] (_ : E →+* ℂ) (n : ℕ), (∀ V : WeilDeligne x E n, ∃ U, AgreesOnModel (y := y) M V U) ∧ ∀ U, ∃ V : WeilDeligne x E n, AgreesOnModel (y := y) M V U

def St_grothendieck : Prop := ∀ (x : LF) (M : LocalFieldModel x) (k : Fld) [NumberField k] (u : HeightOneSpectrum (𝓞 k)), M.pt = WeilDeligneTheory.ptV k u →
  ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (R : Gal(x.Kb/x.K) →* GL (Fin r) (PadicAlgCl ℓ)) (S : Gal(Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), Along M R S →
    (∀ V U, AgreesOnModel (y := WeilDeligneTheory.ptV k u) M V U → (IsGrothendieck R V ↔ WeilDeligneTheory.IsAttachedWeilDeligne k (WeilDeligneTheory.ptV k u).P (matrixOf S) U)) ∧
    (Continuous S → (ℓ : 𝓞 k) ∉ u.asIdeal → (∃ V, IsGrothendieck R V) ∧ ∀ V V', IsGrothendieck R V → IsGrothendieck R V' → V.IsoOver (.id _) V' (.id _))

def St_frame : Prop := ∀ (F : Type) [Field F] [NumberField F] (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (v : HeightOneSpectrum (𝓞 F)),
  (∀ j : AlgebraicClosure F →+* (lf v).Kb, (∀ a : F, j (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a)) →
    ∃ R : Gal((lf v).Kb/(lf v).K) →* GL (Fin r) (PadicAlgCl ℓ), ∀ s g, (∀ z, j (g z) = s (j z)) → R s = ρ g) ∧
  ((∃ R, IsRestriction ρ v R) ∧ ∀ R, IsRestriction ρ v R → (Continuous ρ → Continuous R) ∧ ∀ R₁, IsRestriction ρ v R₁ → ∃ T, ∀ s, R₁ s = T * R s * T⁻¹) ∧
  ∀ (k : Fld) [NumberField k] (σ : k ≃+* F), (∃ M : LocalFieldModel (lf v), M.pt = WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v) ∧ WeilDeligneDictionary.Ext' σ M) ∧ ∀ M : LocalFieldModel (lf v), M.pt = WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v) → WeilDeligneDictionary.Ext' σ M →
    (∀ R, IsRestriction ρ v R → ∃ θ, Field.IsChart σ θ ∧ Along M R (ρ.comp θ.toMonoidHom)) ∧
    ∀ θ, Field.IsChart σ θ → ∃ R, IsRestriction ρ v R ∧ Along M R (ρ.comp θ.toMonoidHom)

def ReadingExistence : Prop := ∀ (x : LF) (ℓ r : ℕ) [Fact ℓ.Prime] (R : Gal(x.Kb/x.K) →* GL (Fin r) (PadicAlgCl ℓ)),
  ((ℓ : 𝓞 x.F) ∈ x.v.asIdeal → ∃ b K R', IsLocalGaloisReading R b K R') ∧ ∀ b K R', IsLocalGaloisReading R b K R' →
    (∀ g ∈ K.fixingSubgroup, ∃ s : Gal(x.Kb/x.K), ∀ z, b (s z) = g (b z)) ∧ (∀ s : Gal(x.Kb/x.K), ∃ g ∈ K.fixingSubgroup, ∀ z, b (s z) = g (b z)) ∧
    ∀ (M : LocalFieldModel x) (y : WeilDeligneTheory.Pt), M.pt = y → PadicHodge.Ind (b.toRingHom.comp M.ι) y.P ∧ K = Ring.completion y.k (b.toRingHom.comp M.ι)

def St_congr : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (K : PadicHodge.PadicCoeffField ℓ) (ρ ρ' : PadicHodge.Γ ℓ → GL (Fin r) (PadicAlgCl ℓ)),
  ((∀ g ∈ K.fixingSubgroup, ρ' g = ρ g) → (Ring.IsRep K ρ → Ring.IsRep K ρ') ∧ Ring.FontaineDdR K ρ' = Ring.FontaineDdR K ρ ∧ Ring.FontaineDst K ρ' = Ring.FontaineDst K ρ ∧ Ring.Dcris K ρ' = Ring.Dcris K ρ) ∧
  ∀ T, Ring.IsRep K ρ → (∀ g ∈ K.fixingSubgroup, ρ' g = T * ρ g * T⁻¹) → ∀ D D' N, (∀ g ∈ K.fixingSubgroup, ∀ i j, Ring.HasDegree g i j → D' g = D g) → Ring.IsFontaineWeilDeligne K ρ D N → Ring.IsFontaineWeilDeligne K ρ' D' N

def St_conj : Prop := St_congr → ∀ (x : LF) (ℓ r : ℕ) [Fact ℓ.Prime] (R R₁ : Gal(x.Kb/x.K) →* GL (Fin r) (PadicAlgCl ℓ)) T V, (∀ s, R₁ s = T * R s * T⁻¹) →
  (∀ b K R', IsLocalGaloisReading R b K R' → Ring.IsRep K R') → IsWeilDeligne R V → ∃ V₁, IsWeilDeligne R₁ V₁ ∧ V.IsoOver (.id _) V₁ (.id _)

def St_fontaine : Prop := St_flat → ReadingExistence → St_congr → ∀ (x : LF) (M : LocalFieldModel x) (k : Fld) [NumberField k] (u : HeightOneSpectrum (𝓞 k)), M.pt = WeilDeligneTheory.ptV k u →
  ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (R : Gal(x.Kb/x.K) →* GL (Fin r) (PadicAlgCl ℓ)) (S : Gal(Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), Along M R S → Continuous S →
    ∀ b K R', IsLocalGaloisReading R b K R' → Ring.IsRep K R' ∧ (∀ g ∈ K.fixingSubgroup, R' g = ReciprocityAllWeights.LocalGlobalCompatibility.localRep S (b.toRingHom.comp M.ι) g) ∧
      (∀ V U, AgreesOnModel (y := WeilDeligneTheory.ptV k u) M V U → (IsFontaineAlong V b K R' ↔ FontaineMazurTheory.Automorphy.CMFields.IsFontaine (WeilDeligneTheory.ptV k u) (matrixOf S) U)) ∧
      (Ring.IsDeRham K R' ↔ ∃ V, IsFontaineAlong V b K R') ∧ ∀ V, IsFontaineAlong V b K R' →
        (∀ V', IsFontaineAlong V' b K R' → V.IsoOver (.id _) V' (.id _)) ∧ (Ring.IsSemistable K R' ↔ ∀ s, deg s = 0 → V.ρ s = 1) ∧
        (Ring.IsCrystalline K R' ↔ Ring.IsSemistable K R' ∧ V.N = 0)

def St_inertia : Prop := St_flat → ∀ x : LF,
  (∀ (E : Type) [Field E] (_ : E →+* ℂ) (n : ℕ) (V : WeilDeligne x E n), (∀ s, deg s = 0 → (V.ρ s).trace = n) → ∀ s, deg s = 0 → V.ρ s = 1) ∧
  (∀ (n : ℕ) (U : LocalCorrespondence.WD x n), (U.inv = ⊤ ↔ ∀ s, deg s = 0 → U.ρ s = 1) ∧ ((∀ s, deg s = 0 → U.tr s = n) → U.inv = ⊤)) ∧
  ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (R : Gal(x.Kb/x.K) →* GL (Fin r) (PadicAlgCl ℓ)) V, IsGrothendieck R V →
    ((∀ s : x.W, deg s = 0 → IsNilpotent ((R s.1.1).val - 1)) ↔ ∀ s, deg s = 0 → V.ρ s = 1) ∧
    ((∀ s : x.W, deg s = 0 → R s.1.1 = 1) ↔ (∀ s, deg s = 0 → V.ρ s = 1) ∧ V.N = 0)

def St_words : Prop := St_flat → St_grothendieck → St_frame → ReadingExistence → St_congr → St_conj → St_fontaine → St_inertia →
  ∀ (F : Type) [Field F] [NumberField F], Words F

def ForExact (C : ∀ {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime], (PadicAlgCl ℓ ≃+* ℂ) →
    (Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) → Fam F r → Set ℤ → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : Fld) [NumberField k] (σ : k ≃+* F) θ, Field.IsChart σ θ → ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r) A wt, Model.Has σ ψ A → IsExact ι (ρ.comp θ.toMonoidHom) A wt → C ι ρ ψ (wt '' {π | π ∈ A})

def St_hodge : Prop := ForExact fun ι ρ ψ W => ∀ τ, (∃ b p q, IsHodgeBasis (ψ.inf τ) b p q) ∧ ∀ b p q, IsHodgeBasis (ψ.inf τ) b p q → (∀ i, p i + q i ∈ W) ∧ ∀ e h,
  (under ι e = τ → (Field.HasWeights ρ e h ↔ h = Finset.univ.val.map p)) ∧
  (under ι e = ComplexEmbedding.conjugate τ → (Field.HasWeights ρ e h ↔ h = Finset.univ.val.map q))

def St_sign : Prop := ForExact fun {F} _ _ _ r _ ι ρ ψ _ => ∀ τ b p q (e : AlgebraicClosure F →+* ℂ) (c : Gal(AlgebraicClosure F/F)) (j : ArchimedeanLanglandsParameter.W τ),
  IsHodgeBasis (ψ.inf τ) b p q → e.comp (algebraMap F _) = τ → ComplexEmbedding.IsConj e c → j.1.val = ⟨0, 0, 1, 0⟩ → c * c = 1 ∧
  ∀ C : Matrix (Fin r) (Fin r) ℂ, C * C = 1 → C.trace = ι (ρ c).val.trace →
    ∃ X : GL (Fin r) ℂ, ∀ i, C *ᵥ X.val *ᵥ b i = Complex.I ^ (-p i + -q i) • X.val *ᵥ ψ.inf τ j (b i)

def St_mixed : Prop := ∀ (k : Fld) [NumberField k] (c : Qb ≃ₐ[k] AlgebraicClosure k) (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
  (S : Gal(Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) A, IsGeometric (S.comp c.autCongr.symm.toMonoidHom) → Matches ι (S.comp c.autCongr.symm.toMonoidHom) A →
  ∃ (S' : Gal(Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (wt : _), IsExact ι S' A wt ∧ (∀ g, (S' g).val.trace = (S g).val.trace) ∧
    (∀ e h, ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights S e h ↔ ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights S' e h) ∧ (∀ w, IsPure ι S w → ∀ π ∈ A, wt π = w) ∧
    (∀ π ∈ A, (π.f.twAbs (-(-(wt π : ℝ) / 2) : ℝ)).Unitary) ∧
    ∀ v U, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne S v U → ∃ U', ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne S' v U' ∧ ∀ g, (U'.ρ g).trace = (U.ρ g).trace

end MainClauses.ArithmeticGeometry.Place
