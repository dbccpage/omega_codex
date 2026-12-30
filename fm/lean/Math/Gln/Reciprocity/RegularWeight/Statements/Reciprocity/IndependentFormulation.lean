import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocityRestated

section local_
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def IsCyclotomicPeriod₂ (t : Bcris p) : Prop :=
  t ≠ 0 ∧ ∀ g : Γ p, σB g t = algebraMap ℤ_[p] (Bcris p) (cyclotomicCharacter (PadicAlgClosure p) p g.toRingEquiv : ℤ_[p]) * t
def IsKummerP (c : Γ p → ℤ_[p]) : Prop :=
  ∃ pm zm : ℕ → PadicAlgClosure p, pm 0 = p ∧ zm 0 = 1 ∧ zm 1 ≠ 1 ∧ (∀ m, pm (m + 1) ^ p = pm m ∧ zm (m + 1) ^ p = zm m) ∧
    ∀ g m, g (pm m) = zm m ^ (PadicInt.toZModPow m (c g)).val * pm m
abbrev Bst (p : ℕ) [Fact p.Prime] : Type := Polynomial (Bcris p)
def σSt (t : Bcris p) (c : Γ p → ℤ_[p]) (g : Γ p) : Bst p →ₐ[ℤ_[p]] Bst p :=
  eval₂AlgHom ((IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p)).comp (σB g))
    (X + C (algebraMap ℤ_[p] (Bcris p) (c g) * t)) (fun _ => Commute.all _ _)
def IsSemistableBstAdmissible (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) : Prop :=
  IsContinuousRepOnOpenSubgroup H ρ ∧ ∃ t c, IsCyclotomicPeriod₂ t ∧ IsKummerP c ∧ Adm (σSt t c) H ρ
inductive Kind | pcris | pst | dR
def OfKind : Kind → Subgroup (Γ p) → LocalGaloisMatrixFunction p n → Prop
  | .pcris, H, ρ => ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ IsCrystallineRep H' ρ
  | .pst, H, ρ => ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ IsSemistableBstAdmissible H' ρ
  | .dR, H, ρ => IsDeRhamLocalRep H ρ
end local_

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def primePowerCyclotomicField (p : ℕ) : Fld := IntermediateField.adjoin ℚ {z : Qb | ∃ m : ℕ, z ^ (p ^ m) = 1}
def Irr (H : Subgroup AbsGaloisRat) (r : Rep p n) : Prop :=
  ∀ W : Submodule (Ql p) (Fin n → Ql p), (∀ g ∈ H, ∀ y ∈ W, (r g).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤
def IsSemisimpleOnSubgroup (H : Subgroup AbsGaloisRat) (r : Rep p n) : Prop :=
  ∀ W : Submodule (Ql p) (Fin n → Ql p), (∀ g ∈ H, ∀ y ∈ W, (r g).val *ᵥ y ∈ W) →
    ∃ W', IsCompl W W' ∧ ∀ g ∈ H, ∀ y ∈ W', (r g).val *ᵥ y ∈ W'
abbrev Emb (F : Fld) (p : ℕ) [Fact p.Prime] : Type := F →+* Ql p
def RegGeo (k : Kind) (F : Fld) (r : Rep p n) (μ : Emb F p → Multiset ℤ) : Prop :=
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal F, r g = 1) ∧
  (∀ τ, (μ τ).card = n ∧ (μ τ).Nodup) ∧
  ∀ (j : Qb →+* Ql p) (P : Ideal Zb), Ind j P →
    IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j r) ∧ OfKind k (localGaloisSubgroup j F P) (pullbackToLocalGalois j r) ∧
    HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j r) 1 (μ (j.comp (algebraMap F Qb)))
def IsCC (c : AbsGaloisRat) : Prop := ∃ e : Qb →+* ℂ, ∀ x, e (c x) = star (e x)
def Polar (symm : Bool) (F : Fld) (r : Rep p n) : Prop :=
  ∃ χ : AbsGaloisRat → Ql p, (∀ a ∈ Gal F, ∀ b ∈ Gal F, χ (a * b) = χ a * χ b) ∧ ContinuousOn χ (Gal F) ∧
    ∀ c, IsCC c → ∃ A : Matrix (Fin n) (Fin n) (Ql p), IsUnit A.det ∧ (symm = true → A.transpose = A) ∧
      ∀ g ∈ Gal F, (r g).val.transpose * A * (r (c * g * c)).val = χ g • A
def Pure (ι : Ql p ≃+* ℂ) {F : Fld} (μ : Emb F p → Multiset ℤ) : Prop :=
  ∃ w : ℤ, ∀ τ : Emb F p, μ (ι.symm.toRingHom.comp ((starRingEnd ℂ).comp (ι.toRingHom.comp τ))) = (μ τ).map (w - ·)
def CyclotomicIntersectionTotallyReal (F : Fld) (p : ℕ) : Prop := ∀ (e : Qb →+* ℂ) (x : Qb), x ∈ F → x ∈ primePowerCyclotomicField p → star (e x) = e x

structure Aut (F : Fld) [NumberField F] (n : ℕ) where
  φ : RamanujanSelberg.G F n → ℂ
  cusp : RamanujanSelberg.IsCuspForm φ
  s : ℝ
section aut
variable {F : Fld} [NumberField F]
def RegAlg (π : Aut F n) : Prop := ∀ σ : F →+* ℂ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter σ π.φ l ∧ (l.map (· + (π.s : ℂ))).Nodup ∧
  ∀ z ∈ l, ∃ m : ℤ, z + π.s = ((n : ℂ) - 1) / 2 + m
def HasWt (ι : Ql p ≃+* ℂ) (π : Aut F n) (μ : Emb F p → Multiset ℤ) : Prop :=
  ∀ τ : Emb F p, RamanujanSelberg.HasInfinitesimalCharacter (ι.toRingHom.comp τ) π.φ ((μ τ).map fun m => ((n : ℂ) - 1) / 2 - m - π.s)
def Match (ι : Ql p ≃+* ℂ) (r : Rep p n) (π : Aut F n) (P : Ideal Zb) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) : Prop :=
  ∀ f, IsFrob F P f → (r f⁻¹).val.charpoly.map ι.toRingHom =
    (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ (n - 1) * (z * (RamanujanSelberg.q v ^ (-π.s) : ℝ)))).prod
def Attached (ι : Ql p ≃+* ℂ) (r : Rep p n) (π : Aut F n) : Prop :=
  ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F), P.IsMaximal → Off B P → v.asIdeal = P.under (𝓞 F) →
    ∃ a, RamanujanSelberg.Sat v π.φ a ∧ Match ι r π P v a
def AttachedAtUnramifiedPlaces (ι : Ql p ≃+* ℂ) (r : Rep p n) (π : Aut F n) : Prop :=
  Attached ι r π ∧ ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F) a, P.IsMaximal → (p : Zb) ∉ P → v.asIdeal = P.under (𝓞 F) →
    RamanujanSelberg.Sat v π.φ a → (∀ g ∈ Ine P ⊓ Gal F, r g = 1) ∧ Match ι r π P v a
def Same (π π' : Aut F n) : Prop := π.s = π'.s ∧ ∃ B : Finset ℕ, ∀ v : RamanujanSelberg.Pl F,
  (∀ l ∈ B, l.Prime → (l : 𝓞 F) ∉ v.asIdeal) → ∀ a, RamanujanSelberg.Sat v π.φ a ↔ RamanujanSelberg.Sat v π'.φ a
end aut

def L4 (k : Kind) : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ)
  (r : Rep p n) (μ : Emb F p → Multiset ℤ), 1 ≤ n → (IsTotallyReal F ∨ IsCMField F) →
  IsRep F r → Irr (Gal F) r → RegGeo k F r μ → ∃ π : Aut F n, Attached ι r π ∧ HasWt ι π μ
def RegularFontaineMazur (k : Kind) : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ)
  (r : Rep p n) (μ : Emb F p → Multiset ℤ), 1 ≤ n → (IsTotallyReal F ∨ IsCMField F) → IsRep F r →
  ((Polar true F r ∧ Irr (Gal (F ⊔ primePowerCyclotomicField p)) r) ∨ (Odd n ∧ Polar false F r ∧ Irr (Gal F) r) ∨
    (n = 2 ∧ Polar true F r ∧ Irr (Gal F) r)) →
  RegGeo k F r μ → ∃ π : Aut F n, Attached ι r π ∧ HasWt ι π μ
def L4pure (k : Kind) : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ)
  (r : Rep p n) (μ : Emb F p → Multiset ℤ), 1 ≤ n → (IsTotallyReal F ∨ IsCMField F) →
  IsRep F r → Irr (Gal (F ⊔ primePowerCyclotomicField p)) r → Pure ι μ → CyclotomicIntersectionTotallyReal F p →
  RegGeo k F r μ → ∃ π : Aut F n, Attached ι r π ∧ HasWt ι π μ
def L3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (π : Aut F n),
  1 ≤ n → (IsTotallyReal F ∨ IsCMField F) → RegAlg π → ∃ r : Rep p n, IsRep F r ∧ IsSemisimpleOnSubgroup (Gal F) r ∧ AttachedAtUnramifiedPlaces ι r π
def L3irr : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (π : Aut F n)
  (r : Rep p n), 1 ≤ n → (IsTotallyReal F ∨ IsCMField F) → RegAlg π →
  IsRep F r → IsSemisimpleOnSubgroup (Gal F) r → Attached ι r π → Irr (Gal F) r
def L3geo (k : Kind) : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ)
  (π : Aut F n) (r : Rep p n), 1 ≤ n → (IsTotallyReal F ∨ IsCMField F) → RegAlg π →
  IsRep F r → IsSemisimpleOnSubgroup (Gal F) r → Attached ι r π → ∃ μ, RegGeo k F r μ ∧ HasWt ι π μ
def Bij (k : Kind) : Prop := L4 k ∧ ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ),
  1 ≤ n → (IsTotallyReal F ∨ IsCMField F) →
  (∀ π : Aut F n, RegAlg π → ∃ (r : Rep p n) (μ : Emb F p → Multiset ℤ), IsRep F r ∧ Irr (Gal F) r ∧ RegGeo k F r μ ∧
    Attached ι r π ∧ HasWt ι π μ) ∧
  (∀ (π : Aut F n) (r r' : Rep p n), IsRep F r → IsRep F r' → Irr (Gal F) r → Irr (Gal F) r' →
    Attached ι r π → Attached ι r' π → ∃ Y : GL (Fin n) (Ql p), ∀ g ∈ Gal F, r' g = Y * r g * Y⁻¹) ∧
  (∀ (π π' : Aut F n) (r : Rep p n), IsRep F r → Irr (Gal F) r → Attached ι r π → Attached ι r π' → Same π π')
def All : Prop := (∀ k, L4 k ∧ RegularFontaineMazur k ∧ L4pure k) ∧ L3 ∧ L3irr ∧ L3geo .pst ∧ L3geo .dR ∧ Bij .pst ∧ Bij .dR
end RegularReciprocityRestated
