import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GlobalReciprocity
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs

open scoped NumberField Polynomial Matrix Pointwise
open Polynomial NumberField IsDedekindDomain DworkFamily.St
open LocalCorrespondence (lf)

noncomputable section
namespace RegularReciprocity.St
variable {F : Fld} [NumberField F] {p n : ℕ} [Fact p.Prime]
def LocOf (v : RamanujanSelberg.Pl F) (φ : RamanujanSelberg.G F n → ℂ) (σ : LocalCorrespondence.Irr (lf v) n) : Prop :=
  ∃ T : σ.V →ₗ[ℂ] (RamanujanSelberg.G F n → ℂ), T ≠ 0 ∧ (∀ g y x, T (σ.π g y) x = T y (x * RamanujanSelberg.finitePlaceEmbedding v g)) ∧
    ∀ y, T y ≠ 0 → RamanujanSelberg.IsCuspForm (T y) ∧ ∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u (T y) a
def Over (v : RamanujanSelberg.Pl F) (i : Qb →+* (lf v).Kb) : Prop := ∀ a : F, i a = algebraMap (lf v).K _ (algebraMap F (lf v).K a)
def IsWeilGroupImage {v : RamanujanSelberg.Pl F} (i : Qb →+* (lf v).Kb) (w : (lf v).W) (g : AbsGaloisRat) : Prop := ∀ x, i (g x) = w.1.1 (i x)
def ConjAt (v v' : RamanujanSelberg.Pl F) : Prop := ∃ (c : AbsGaloisRat) (P : Ideal Zb), IsComplexConjugationElement c ∧ P.IsMaximal ∧ v.asIdeal = P.under (𝓞 F) ∧
  v'.asIdeal = (c • P).under (𝓞 F)
def SameWeilCharacter (ι : Ql p ≃+* ℂ) (ρ : Rep p n) {v : RamanujanSelberg.Pl F} (i : Qb →+* (lf v).Kb) (V : LocalCorrespondence.WD (lf v) n) (s : ℂ) : Prop :=
  ∀ w g, IsWeilGroupImage i w g → ι (ρ g).val.trace = LocalCorrespondence.LF.nrm s w * V.tr w
def IsWeilDeligneAwayFromP (ι : Ql p ≃+* ℂ) (ρ : Rep p n) {v : RamanujanSelberg.Pl F} (i : Qb →+* (lf v).Kb) (V : LocalCorrespondence.WD (lf v) n) (s : ℂ) : Prop :=
  ∃ (Φ : (lf v).W) (t : (lf v).W → Ql p) (u X : GL (Fin n) ℂ), LocalCorrespondence.LF.deg Φ = -1 ∧
    (∀ a b, LocalCorrespondence.LF.deg a = 0 → LocalCorrespondence.LF.deg b = 0 → t (a * b) = t a + t b) ∧ ContinuousOn t {a | LocalCorrespondence.LF.deg a = 0} ∧
    (∃ a, LocalCorrespondence.LF.deg a = 0 ∧ t a ≠ 0) ∧ IsNilpotent (u.val - 1) ∧ (∀ w, Commute u.val (V.ρ w)) ∧ Commute u.val V.N ∧
    ∀ (m : ℤ) (a : (lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg a = 0 → IsWeilGroupImage i (Φ ^ m * a) g → (ρ g).val.map ι * X.val =
      X.val * (LocalCorrespondence.LF.nrm s (Φ ^ m * a) • (V.ρ (Φ ^ m * a) * (u ^ m).val * IsNilpotent.exp (ι (t a) • V.N)))
def InduceSamePrime {v : RamanujanSelberg.Pl F} (i : Qb →+* (lf v).Kb) (j : Qb →+* Ql p) (P : Ideal Zb) : Prop :=
  Ind j P ∧ ∀ z : Zb, z ∈ P ↔ spectralNorm (lf v).K (lf v).Kb (i z) < 1
def IsWeilDeligneAtP (full : Prop) (ι : Ql p ≃+* ℂ) (ρ : Rep p n) {v : RamanujanSelberg.Pl F} (i : Qb →+* (lf v).Kb) (V : LocalCorrespondence.WD (lf v) n) (s : ℂ) : Prop :=
  ∀ j P, InduceSamePrime i j P → ∃ r N, PadicHodge.IsWeilDeligneRepOf (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) r N ∧
    (∀ γ ∈ localGaloisSubgroup j F P, ∀ w, IsWeilGroupImage i w (res j γ) → ι (r γ).trace = LocalCorrespondence.LF.nrm s w * V.tr w) ∧
    (full → ∃ u X : GL (Fin n) ℂ, IsNilpotent (u.val - 1) ∧ (∀ w, Commute u.val (V.ρ w)) ∧ Commute u.val V.N ∧
      N.map ι * X.val = X.val * V.N ∧ ∀ γ ∈ localGaloisSubgroup j F P, ∀ w, IsWeilGroupImage i w (res j γ) →
        (r γ).map ι * X.val = X.val * (LocalCorrespondence.LF.nrm s w • (V.ρ w * (u ^ (-LocalCorrespondence.LF.deg w)).val)))
def ForAllLoc (Q : ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F], (Ql p ≃+* ℂ) → (RamanujanSelberg.G F n → ℂ) → Rep p n → LocalCorrespondence.Rec →
    ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Irr (lf v) n → (Qb →+* (lf v).Kb) → ℂ → Prop) : Prop :=
  ForAllRegularAlgebraic fun p _ F _ ι f e => ∀ ρ : Rep p f.n, IsRep F ρ → IsSemisimpleOver F ρ → AttachedAlmostEverywhere ι f.φ e ρ → ∀ a ε rc, LocalCorrespondence.IsLocalLanglandsData a ε rc →
    ∀ (v : RamanujanSelberg.Pl F) (σ : LocalCorrespondence.Irr (lf v) f.n) (i : Qb →+* (lf v).Kb), LocOf v f.φ σ → Over v i →
      Q p f.n F ι f.φ ρ rc v σ i ((1 - (f.n : ℂ) + e) / 2)
def LocalGlobalSemisimple : Prop := ForAllLoc fun p _ _ F _ ι _ ρ rc v σ i s => (p : 𝓞 F) ∉ v.asIdeal → SameWeilCharacter ι ρ i (rc _ _ σ) s
def LocalGlobalFull : Prop := ForAllLoc fun p _ _ F _ ι _ ρ rc v σ i s => (p : 𝓞 F) ∉ v.asIdeal → IsWeilDeligneAwayFromP ι ρ i (rc _ _ σ) s
def LocalGlobalMonodromyZero : Prop := ForAllLoc fun p _ _ F _ ι φ ρ rc v σ i s => (p : 𝓞 F) ∉ v.asIdeal → (rc _ _ σ).N = 0 →
  (∀ v' σ', ConjAt v v' → LocOf v' φ σ' → (rc _ _ σ').N = 0) → IsWeilDeligneAwayFromP ι ρ i (rc _ _ σ) s
def LocalGlobalSemisimpleAtP : Prop := ForAllLoc fun p _ _ F _ ι _ ρ rc v σ i s => (p : 𝓞 F) ∈ v.asIdeal → IsWeilDeligneAtP False ι ρ i (rc _ _ σ) s
def LocalGlobalFullAtP : Prop := ForAllLoc fun p _ _ F _ ι _ ρ rc v σ i s => (p : 𝓞 F) ∈ v.asIdeal → IsWeilDeligneAtP True ι ρ i (rc _ _ σ) s
def CrystallineFrobeniusMatch : Prop := ForAllRegularAlgebraic fun p _ F _ ι f e => ∀ ρ : Rep p f.n, IsRep F ρ → IsSemisimpleOver F ρ → AttachedAlmostEverywhere ι f.φ e ρ →
  ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) (j : Qb →+* Ql p) (m : ℕ), Ind j P → v.asIdeal = P.under (𝓞 F) → qN F P = p ^ m →
    RamanujanSelberg.Sat v f.φ a → (∀ v', ConjAt v v' → ∃ a', RamanujanSelberg.Sat v' f.φ a') → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧
      ∃ r, PadicHodge.IsWeilDeligneRepOf (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) r 0 ∧ ∀ γ ∈ localGaloisSubgroup j F P, PadicHodge.Deg γ 0 m →
        (r γ).charpoly = (heckePoly ((f.n : ℤ) - 1 - e) v a).map ι.symm.toRingHom
def LocalComponentsWellDefined : Prop := LocalCorrespondence.LLC ∧ ∀ (F : Fld) [NumberField F] (v : RamanujanSelberg.Pl F),
  (∀ f : RamanujanSelberg.Form F, HasSatakeAlmostEverywhere f.φ → (∃ σ, LocOf v f.φ σ) ∧ ∀ σ σ', LocOf v f.φ σ → LocOf v f.φ σ' → σ.Iso σ') ∧
  (∃ i, Over v i) ∧ (∀ i, Over v i → ∀ w, ∃! g, IsWeilGroupImage i w g ∧ g ∈ Gal F) ∧ (∃ v', ConjAt v v') ∧
  ∀ (p : ℕ) [Fact p.Prime] (i : Qb →+* (lf v).Kb), Over v i → (p : 𝓞 F) ∈ v.asIdeal → ∃ (j : Qb →+* Ql p) (P : Ideal Zb),
    InduceSamePrime i j P ∧ v.asIdeal = P.under (𝓞 F) ∧ ∀ w, ∃! γ, γ ∈ localGaloisSubgroup j F P ∧ IsWeilGroupImage i w (res j γ) ∧
      ∀ m a b : ℕ, qN F P = p ^ m → (a : ℤ) - b = m * LocalCorrespondence.LF.deg w → PadicHodge.Deg γ a b
def OddTwo (k : Kind) : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p 2),
  IsTotallyReal F → RegGeom k F μ ρ → Irr F ρ → ∀ c, IsComplexConjugationElement c → (ρ c).val.det = -1
def OddSign (k : Kind) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p n)
  (χ : AbsGaloisRat → Ql p), IsTotallyRealOrCM F → RegGeom k F μ ρ → Irr F ρ →
  (∀ c, IsComplexConjugationElement c → (∀ g ∈ Gal F, χ (c * g * c) = χ g) ∧ ∀ c', IsComplexConjugationElement c' → χ (c * c') = 1) →
  ∀ c, IsComplexConjugationElement c → ∀ X : GL (Fin n) (Ql p), (∀ g ∈ Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = χ g • X.val) → X.valᵀ = X.val
end RegularReciprocity.St
