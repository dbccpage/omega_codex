import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Statement
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.NumberFieldStatement

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.Place
open LocalCorrespondence (LF lf)
open LocalCorrespondence.LF (deg)
open AutomorphicRepresentation (Fam)
open Model (Geometric Isobaric Matching)

structure WeilDeligne (x : LF) (E : Type) [Field E] (n : ℕ) where
  ρ : x.W →* Matrix (Fin n) (Fin n) E
  N : Matrix (Fin n) (Fin n) E
  smooth : IsOpen {w | ρ w = 1}
  nil : IsNilpotent N
  rel : ∀ w, ρ w * N = (x.q : E) ^ deg w • (N * ρ w)

section
variable {x : LF} {E E' L : Type} [Field E] [Field E'] [Field L] {n : ℕ} (V : WeilDeligne x E n)

def WeilDeligne.IsoOver (i : E →+* L) (V' : WeilDeligne x E' n) (i' : E' →+* L) : Prop :=
  ∃ X : GL (Fin n) L, V'.N.map i' * X.val = X.val * V.N.map i ∧ ∀ w, (V'.ρ w).map i' * X.val = X.val * (V.ρ w).map i

def WeilDeligne.IsoAfter (i : E →+* ℂ) (u : GL (Fin n) ℂ) (U : LocalCorrespondence.WD x n) : Prop :=
  ∃ X : GL (Fin n) ℂ, U.N * X.val = X.val * V.N.map i ∧ ∀ w, U.ρ w * X.val = X.val * ((V.ρ w).map i * (u ^ deg w).val)

def WeilDeligne.Semisimplifies (i : E →+* ℂ) (U : LocalCorrespondence.WD x n) : Prop :=
  ∃ (Φ : x.W) (u : GL (Fin n) ℂ), deg Φ = -1 ∧ IsNilpotent (u.val - 1) ∧ Commute u.val ((V.ρ Φ).map i) ∧ V.IsoAfter i u U
end

section
variable {x : LF} {ℓ r : ℕ} [Fact ℓ.Prime] (R : Gal(x.Kb/x.K) →* GL (Fin r) (PadicAlgCl ℓ)) (V : WeilDeligne x (PadicAlgCl ℓ) r)

def IsGrothendieck : Prop := ∃ (Φ : x.W) (t : x.W → PadicAlgCl ℓ), deg Φ = -1 ∧ (∀ a b, deg a = 0 → deg b = 0 → t (a * b) = t a + t b) ∧
  ContinuousOn t {a | deg a = 0} ∧ (∃ a, deg a = 0 ∧ t a ≠ 0) ∧
  ∀ (a : ℤ) s, deg s = 0 → (R (Φ ^ a * s).1.1).val = V.ρ (Φ ^ a * s) * IsNilpotent.exp (t s • V.N)

variable (b : x.Kb ≃+* PadicAlgCl ℓ) (K : PadicHodge.PadicCoeffField ℓ) (R' : PadicHodge.Γ ℓ → GL (Fin r) (PadicAlgCl ℓ))

structure IsLocalGaloisReading : Prop where
  continuous : Continuous fun a : x.K => b (algebraMap _ _ a)
  range : ∀ y, y ∈ K ↔ ∃ a : x.K, b (algebraMap _ _ a) = y
  eq : ∀ (g : PadicHodge.Γ ℓ) (s : Gal(x.Kb/x.K)), (∀ z, b (s z) = g (b z)) → R' g = R s

def IsFontaineAlong : Prop :=
  ∃ D, (∀ (g : PadicHodge.Γ ℓ) (w : x.W), (∀ z, b (w.1.1 z) = g (b z)) → D g = V.ρ w) ∧ Ring.IsFontaineWeilDeligne K R' D V.N

def IsFontaine : Prop := ∃ b K R', IsLocalGaloisReading R b K R' ∧ IsFontaineAlong V b K R'

def IsWeilDeligne : Prop := ((ℓ : 𝓞 x.F) ∉ x.v.asIdeal ∧ IsGrothendieck R V) ∨ ((ℓ : 𝓞 x.F) ∈ x.v.asIdeal ∧ IsFontaine R V)

def IsSemistable : Prop := ((ℓ : 𝓞 x.F) ∉ x.v.asIdeal → ∀ s : x.W, deg s = 0 → IsNilpotent ((R s.1.1).val - 1)) ∧
  ((ℓ : 𝓞 x.F) ∈ x.v.asIdeal → ∀ b K R', IsLocalGaloisReading R b K R' → Ring.IsSemistable K R')

def IsUnramifiedOrCrystalline : Prop := ((ℓ : 𝓞 x.F) ∉ x.v.asIdeal → ∀ s : x.W, deg s = 0 → R s.1.1 = 1) ∧
  ((ℓ : 𝓞 x.F) ∈ x.v.asIdeal → ∀ b K R', IsLocalGaloisReading R b K R' → Ring.IsCrystalline K R')
end

def IsHodgeBasis {Γ : Subgroup (Quaternion ℝ)ˣ} {r : ℕ} (a : Representation ℂ Γ (Fin r → ℂ)) (b : Module.Basis (Fin r) ℂ (Fin r → ℂ)) (p q : Fin r → ℤ) : Prop :=
  ∀ (x : Γ) (z : ℂ), x.1.val = z → ∀ i, a x (b i) = (z ^ (-p i) * star z ^ (-q i)) • b i

section
variable (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r)

def IsRestriction (v : HeightOneSpectrum (𝓞 F)) (R : Gal((lf v).Kb/(lf v).K) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  ∃ j : AlgebraicClosure F →+* (lf v).Kb, (∀ a : F, j (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a)) ∧
    ∀ (s : Gal((lf v).Kb/(lf v).K)) (g : Gal(AlgebraicClosure F/F)), (∀ z, j (g z) = s (j z)) → R s = ρ g

def IsWeilDeligneAt (v : HeightOneSpectrum (𝓞 F)) (V : WeilDeligne (lf v) (PadicAlgCl ℓ) r) : Prop := ∃ R, IsRestriction ρ v R ∧ IsWeilDeligne R V

abbrev under (e : AlgebraicClosure F →+* PadicAlgCl ℓ) : F →+* ℂ := ι.toRingHom.comp (e.comp (algebraMap F _))

structure WordsFor : Prop where
  restriction (v) : (∃ R, IsRestriction ρ v R) ∧ ∀ R, IsRestriction ρ v R → Continuous R ∧ ∀ R₁, IsRestriction ρ v R₁ → ∃ T, ∀ s, R₁ s = T * R s * T⁻¹
  away (v R) : IsRestriction ρ v R → (ℓ : 𝓞 F) ∉ v.asIdeal → ∃ V, IsGrothendieck R V
  above (v R) : IsRestriction ρ v R → (ℓ : 𝓞 F) ∈ v.asIdeal → (∃ b K R', IsLocalGaloisReading R b K R') ∧ ∀ b K R', IsLocalGaloisReading R b K R' →
    Ring.IsRep K R' ∧ (Ring.IsDeRham K R' ↔ ∃ V, IsFontaine R V) ∧ ∀ V, IsFontaine R V ↔ IsFontaineAlong V b K R'
  deRham : FontaineMazurTheory.IsDeRham ρ ↔ ∀ v, ∃ V, IsWeilDeligneAt ρ v V
  unique (v V V') : IsWeilDeligneAt ρ v V → IsWeilDeligneAt ρ v V' → V.IsoOver (.id _) V' (.id _)
  places (v R V) : IsRestriction ρ v R → IsWeilDeligne R V → (IsSemistable R ↔ ∀ s, deg s = 0 → V.ρ s = 1) ∧
    (IsUnramifiedOrCrystalline R ↔ IsSemistable R ∧ V.N = 0)
  weights (e K R') : Ring.IsLocal ρ e K R' → Ring.IsDeRham K R' → ∀ h, Field.HasWeights ρ e h ↔ ∀ a, Ring.gradedPieceDim (Ring.deRhamEmbeddingPart K R' 1) a = h.count a
  models (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* F) (θ v) : Field.IsChart σ θ →
    ((∃ V, IsWeilDeligneAt ρ v V) ↔ ∃ U, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ.comp θ.toMonoidHom) (AutomorphicRepresentationsGL.plE σ v) U) ∧
    ∀ (M : LocalCorrespondence.LocalFieldModel (lf v)) V U, M.pt = WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v) → WeilDeligneDictionary.Ext' σ M → IsWeilDeligneAt ρ v V → ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ.comp θ.toMonoidHom) (AutomorphicRepresentationsGL.plE σ v) U →
      ∃ X : GL (Fin r) (PadicAlgCl ℓ), U.N * X.val = X.val * V.N ∧ ∀ w w', w'.val = (M.θ w).val → U.ρ w' * X.val = X.val * V.ρ w

structure IsCompatible : Prop where
  weights : Isobaric rec ψ (Set.range fun w : ℤ => -(w : ℝ) / 2)
  character (v) : (∃ V, IsWeilDeligneAt ρ v V) ∧ ∀ V, IsWeilDeligneAt ρ v V → ∀ w, ι (V.ρ w).trace = (ψ.fin v).tr w
  semisimple : IsSemisimple ρ → ∀ v V, IsWeilDeligneAt ρ v V → V.IsoAfter ι.toRingHom 1 (ψ.fin v)
  pure (w : ℤ) : Field.IsPure ι ρ w → (∀ v V, IsWeilDeligneAt ρ v V → V.Semisimplifies ι.toRingHom (ψ.fin v) ∧
    ∀ Φ, deg Φ = -1 → ReciprocityAllWeights.WeightMonodromy₂.IsPure (V.ρ Φ) V.N (Ideal.absNorm v.asIdeal) w) ∧ ∀ τ b p q, IsHodgeBasis (ψ.inf τ) b p q → ∀ i, p i + q i = w
  places (v R) : IsRestriction ρ v R → (IsSemistable R ↔ (ψ.fin v).inv = ⊤) ∧
    (IsSemisimple ρ ∨ (∃ w, Field.IsPure ι ρ w) → (IsUnramifiedOrCrystalline R ↔ (ψ.fin v).Unr))
  hodgeTate (τ) : (∃ b p q, IsHodgeBasis (ψ.inf τ) b p q) ∧ ∀ b p q, IsHodgeBasis (ψ.inf τ) b p q → ∀ e h,
    (under ι e = τ → (Field.HasWeights ρ e h ↔ h = Finset.univ.val.map p)) ∧
    (under ι e = ComplexEmbedding.conjugate τ → (Field.HasWeights ρ e h ↔ h = Finset.univ.val.map q))
  sign (τ b p q) (e : AlgebraicClosure F →+* ℂ) (c : Gal(AlgebraicClosure F/F)) (j : ArchimedeanLanglandsParameter.W τ) : IsHodgeBasis (ψ.inf τ) b p q → e.comp (algebraMap F _) = τ →
    ComplexEmbedding.IsConj e c → j.1.val = ⟨0, 0, 1, 0⟩ →
    ∃ X : GL (Fin r) ℂ, ∀ i, (ρ c).val.map ι *ᵥ X.val *ᵥ b i = Complex.I ^ (-p i + -q i) • X.val *ᵥ ψ.inf τ j (b i)
end

variable (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F]

def Words : Prop := (∀ v : HeightOneSpectrum (𝓞 F), ∃ Φ : (lf v).W, deg Φ = -1) ∧
  (∀ τ : F →+* ℂ, ComplexEmbedding.IsReal τ → ∃ (e : AlgebraicClosure F →+* ℂ) (c : Gal(AlgebraicClosure F/F)) (j : ArchimedeanLanglandsParameter.W τ),
    e.comp (algebraMap F _) = τ ∧ ComplexEmbedding.IsConj e c ∧ j.1.val = ⟨0, 0, 1, 0⟩) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], (∀ (ι : PadicAlgCl ℓ ≃+* ℂ) (τ : F →+* ℂ), ∃ e, under ι e = τ) ∧
    ∀ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ → WordsFor ρ

def Compatibility : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r),
  Geometric ρ → Isobaric rec ψ .univ → Matching ι ρ ψ → IsCompatible rec ι ρ ψ

def Independence : Prop := ∀ (ℓ ℓ' r : ℕ) [Fact ℓ.Prime] [Fact ℓ'.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ι' : PadicAlgCl ℓ' ≃+* ℂ)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ')) (ψ : Fam F r), Isobaric rec ψ .univ →
  Geometric ρ → IsSemisimple ρ → Matching ι ρ ψ → Geometric ρ' → IsSemisimple ρ' → Matching ι' ρ' ψ →
  ∀ v V V', IsWeilDeligneAt ρ v V → IsWeilDeligneAt ρ' v V' → V.IsoOver ι.toRingHom V' ι'.toRingHom

def Result : Prop := (∀ (F : Type) [Field F] [NumberField F], Words F) ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Compatibility rec F ∧ Independence rec F

end MainClauses.ArithmeticGeometry.Place
