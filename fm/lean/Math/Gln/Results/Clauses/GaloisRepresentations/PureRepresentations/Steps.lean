import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Defs
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter AlgebraicGeometry CategoryTheory FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.PureGeometricRepresentations

abbrev Rep (F : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) : Type := Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)
abbrev Geo {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (R : Rep F ℓ r) : Prop :=
  IsGeometric (R.comp i.autCongr.symm.toMonoidHom)
def IsImage {G E : Type} [Group G] [Field E] {n r : ℕ} (T : G →* GL (Fin n) E) (R : G →* GL (Fin r) E) : Prop :=
  ∃ L : Matrix (Fin r) (Fin r) E →ₗ[E] Matrix (Fin n) (Fin n) E, ∀ g, (T g).val = L (R g).val

def St_image : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (n r : ℕ) (T : Rep F ℓ n) (R : Rep F ℓ r),
  (IsSubquotient T R → IsImage T R) ∧ (IsImage T R → (Geo i R → Geo i T) ∧ ∀ σ w, IsPure σ R w → IsPure σ T w)
def St_twist : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Rep F ℓ r) (m : ℤ),
  (∃ R', ReciprocityAllWeights.LocalGlobalCompatibility.IsTwist m R R') ∧ ∀ R', ReciprocityAllWeights.LocalGlobalCompatibility.IsTwist m R R' → (Geo i R → Geo i R') ∧ ∀ σ w, IsPure σ R w → IsPure σ R' (w + 2 * m)
def St_geo : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Rep F ℓ r),
  (Geo i R ↔ Continuous R ∧ {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧ ∃ g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/F), R g ≠ 1}.Finite ∧
    FontaineMazurTheory.IsDeRham (R.comp i.autCongr.symm.toMonoidHom)) ∧ (Geo i R → ∀ e, ∃ h, ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e h) ∧
  ∀ w : ℕ, ReciprocityAllWeights.EtaleCohomologyOfVarieties.HasWeight R w → (∀ σ, IsPure σ R w) ∧ (Continuous R → FontaineMazurTheory.IsDeRham (R.comp i.autCongr.symm.toMonoidHom) → Geo i R)
def St_above : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Rep F ℓ r), Continuous R →
  ∃ R', ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification R R' ∧ IsImage R' R ∧ (FontaineMazurTheory.IsDeRham (R'.comp i.autCongr.symm.toMonoidHom) →
    ∀ (v : HeightOneSpectrum (𝓞 F)) V, IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V → ∃ V', IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R') V' ∧
      ∀ g : (WeilDeligneTheory.ptV F v).W, WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g < 0 → (V'.ρ g).trace = (V.ρ g).trace)
def St_members : Prop := St_geo → AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)
  (r : ℕ) (R : Rep F ℓ r) (A : AutomorphicTensorProduct.Isob F) (wt : AutomorphicTensorProduct.CF F → ℤ), Geo i R → IsExact σ R A wt →
    Matches σ (R.comp i.autCongr.symm.toMonoidHom) A ∧ (∀ w, IsPure σ R w → ∀ π ∈ A, wt π = w) ∧
    ∀ w : ℤ, (∀ π ∈ A, wt π = w) → ∀ v, ∀ a ∈ LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV F v) A, a.2 = -(w : ℝ) / 2
def St_monodromy : Prop := St_geo → St_twist → ReciprocityAllWeights.WeightMonodromy₂.WeightMonodromy → ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime]
  (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ) (R : Rep F ℓ r) (w : ℤ), 0 < r → Geo i R → IsPure σ R w → ∀ v, (∃ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V) ∧
    ∀ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V → ∃ (m u : ℕ) (V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r),
      (u : ℤ) = w + 2 * m ∧ ReciprocityAllWeights.LocalGlobalCompatibility.IsTateTwistWeilDeligne m V V' ∧ ReciprocityAllWeights.WeightMonodromy₂.IsPureWeilDeligne V' u
def St_par : Prop := ∀ (x : WeilDeligneTheory.Pt) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ) (U V V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r) (w : ℤ) (m u : ℕ),
  (u : ℤ) = w + 2 * m → ReciprocityAllWeights.LocalGlobalCompatibility.IsTateTwistWeilDeligne m V V' → ReciprocityAllWeights.WeightMonodromy₂.IsPureWeilDeligne V' u → (∀ a ∈ (U.map σ.toRingHom).par, a.2 = -(w : ℝ) / 2) →
    (∀ g : x.W, WeilDeligneTheory.deg x.k x.P g < 0 → (U.ρ g).trace = (V.ρ g).trace) → (V.map σ.toRingHom).par = (U.map σ.toRingHom).par

end MainClauses.ArithmeticGeometry.PureGeometricRepresentations
