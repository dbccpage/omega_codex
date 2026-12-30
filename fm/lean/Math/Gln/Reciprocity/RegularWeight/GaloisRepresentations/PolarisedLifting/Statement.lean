import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisLayerDefs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def IsSymmetricPerfectPairing (L : Fld) (c : G) (R : Rep m (Ol l)) (X : GL (Fin m) (Ol l)) : Prop := X.valᵀ = X.val ∧
  ∀ g ∈ Gal L, eps l g ^ (m - 1) • ((gen R (c * g * c)).val * X.val.map ((↑) : Ol l → Ql l) * (gen R g).valᵀ) =
    X.val.map ((↑) : Ol l → Ql l)
def RegularSemisimpleElements (L : Fld) (R' : Rep m (Ol l)) : Set G := {h | h ∈ CyclotomicTowerGroup l L ∧ (gen R' h).val.charpoly.Separable}
structure PolarisedHypothesesAwayFromEll (L : Fld) (R R' : Rep m (Ol l)) : Prop where
  rep : IsRep (Gal L) R
  rep' : IsRep (Gal L) R'
  ae : AutomorphyLifting.UnrAe L R
  red : ∀ g ∈ Gal L, red R g = red R' g
  pairingCondition : ∃ (c : G) (X X' : GL (Fin m) (Ol l)), GreenbergWilesCohomology.Conj c ∧ IsSymmetricPerfectPairing L c R X ∧ IsSymmetricPerfectPairing L c R' X' ∧
    ∀ i j, ‖((X.val i j - X'.val i j : Ol l) : Ql l)‖ < 1
  big : Submodule.span (Ql l) ((fun h => (gen R h).val) '' RegularSemisimpleElements L R') = ⊤
  big' : Submodule.span (Ql l) ((fun h => (gen R' h).val) '' RegularSemisimpleElements L R') = ⊤
  off : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P →
    (∃ (X : GL (Fin m) (Ql l)) (N : Fld), FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal L ⊓ Gal N,
      (gen R g).val * X.val = X.val * (gen R' g).val) ∧
    ∀ N : Fld, FiniteDimensional ℚ N → ∀ X : Matrix (Fin m) (Fin m) (Ql l),
      (∀ g ∈ Dec P ⊓ Gal L ⊓ Gal N, X * (gen R' g).val = eps l g • ((gen R' g).val * X)) → X = 0
def Lvl (iw : Prop) {K : Fld} [NumberField K] (π : Cusp K (Fin m)) (P : Ideal Zb) : Prop :=
  if iw then HasIwahoriFixedVector π P else Sph π P
structure Seed (iw : Prop) (L : Fld) [NumberField L] (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ)
    (π' : Cusp L (Fin m)) (R' : Rep m (Ol l)) : Prop where
  one : 1 < m
  bf : AutomorphyLifting.IsDefiniteUnitaryBaseField l m L
  conjSelfDual₂ : IsUnitaryConjSelfDual π'
  wt : π'.Wt wt
  attachedInitial : IsAttachedHalfExponent π' ι (hf m) R'
  lvl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Lvl iw π' P
def Concl (iw : Prop) (L : Fld) [NumberField L] (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ)
    (R : Rep m (Ol l)) : Prop := ∃ π : Cusp L (Fin m), IsUnitaryConjSelfDual π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf m) R ∧
  ∀ Y : Fld, FiniteDimensional ℚ Y → GalOver (kp L) Y → ∃ (L' : Fld) (_ : NumberField L') (π₁ : Cusp L' (Fin m)),
    FieldTower₃ L L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') Y ∧ IsUnitaryConjSelfDual π₁ ∧ IsWeakBaseChangeOf π π₁ ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Lvl iw π₁ P

abbrev LocalRepCondition (l : ℕ) [Fact l.Prime] (m : ℕ) : Type := Fld → Ideal Zb → Rep m (Ol l) → Prop
def LocalRepCondition.up (C : LocalRepCondition l m) : BlockLocalCondition l m := fun k P σ =>
  ∃ ρ : Rep m (Ol l), (∀ g ∈ loc k P, (gen ρ g).val = (σ g).toBlocks₁₁) ∧ C k P ρ
def LocalRepCondition.up2 (C : LocalRepCondition l m) : BlockLocalCondition l m := fun k P σ => C.up k P σ ∧
  ∃ ρ : Rep m (Ol l), (∀ g ∈ loc k P, (gen ρ g).val = (σ g).toBlocks₂₂) ∧ C k P ρ
def LocalRepCondition.Inv (C : LocalRepCondition l m) : Prop := ∀ k P (σ σ' : Rep m (Ol l)), Iso (loc k P) (gen σ) (gen σ') → C k P σ → C k P σ'
def LocalRepCondition.Lim (C : LocalRepCondition l m) : Prop := ∀ (k : Fld) (P : Ideal Zb) (r : Rep m (Ol l)) (d : Ql l),
  LocalLiftingRing.At l k P → IsRep (loc k P) r → d ≠ 0 → ‖d‖ ≤ 1 →
  (∀ n : ℕ, ∃ (Δ : Type) (_ : Monoid Δ) (J : Type) (_ : Fintype J)
    (R : J → Δ →* Matrix (Fin m) (Fin m) (Ql l)) (ρ : Δ → Matrix (Fin m) (Fin m) (Ql l))
    (σ : J → Rep m (Ol l)), (∀ j, IsRep (loc k P) (σ j) ∧ C k P (σ j)) ∧
    (∀ g ∈ loc k P, ∃ x, (∀ j, R j x = (gen (σ j) g).val) ∧ CrystallineBox.Small n (ρ x - (gen r g).val)) ∧
    (∀ x, CrystallineBox.Small 0 (ρ x)) ∧ (∀ x y, CrystallineBox.Small n (ρ (x * y) - ρ x * ρ y)) ∧
    (∀ X, CrystallineBox.Small 0 X → ∃ c : Δ →₀ Ql l, (∀ x, ‖c x‖ ≤ 1) ∧ CrystallineBox.Small n (d • X - c.sum fun x a => a • ρ x)) ∧
    ∀ c : Δ →₀ ℤ_[l], (∀ j, (c.sum fun x a => a • (R j x).trace) = 0) →
      ‖d * c.sum fun x a => a • (ρ x).trace‖ ≤ ‖(l : Ql l)‖ ^ n) → C k P r
def LocalRepCondition.Aut (C : LocalRepCondition l m) (iw : Prop) (L : Fld) (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) : Prop :=
  ∀ (L' : Fld) [NumberField L'] (h : L ≤ L') (π : Cusp L' (Fin m)) (r : Rep m (Ol l)), FieldTower₃ L L' → IsUnitaryConjSelfDual π →
    π.Wt (fun φ => wt (φ.comp (IntermediateField.inclusion h).toRingHom)) → IsAttachedHalfExponent π ι (hf m) r →
    Irr (Gal L') (gen r) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Lvl iw π P) →
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → C L' P r
def Ext (L : Fld) (r : G → BlockMatrix₃ m (Ql l)) (R : Rep m (Ol l)) : Prop := ∀ g ∈ Gal L, (r g).toBlocks₁₁ = (gen R g).val
def crystallineBoxCondition (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) : LocalRepCondition l m := fun k P σ => AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi k P σ
def RelAt (P : Ideal Zb) (R R' : Rep m (Ol l)) : Prop :=
  ∃ j : Qb →+* Ql l, PadicHodge.Ind j P ∧ PadicHodge.Rel (PadicHodge.localPullbackRep j R') (PadicHodge.localPullbackRep j R)
def RegAt (L' : Fld) (R' : Rep m (Ol l)) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
  ∃ h, PadicHodge.D.dR m l L' P R' h ∧ Regular m P h

namespace T
def PZeroC : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (iw : Prop) (L : Fld) [NumberField L] (ι : Ql l ≃+* ℂ) wt
  (π' : Cusp L (Fin m)) (R R' : Rep m (Ol l)) (C : LocalRepCondition l m) (tp : Fld → ℕ), Seed iw L ι wt π' R' → PolarisedHypothesesAwayFromEll L R R' →
  C.Inv → C.Lim → C.Aut iw L ι wt →
  (∀ (B : Finset ℕ) (a : G → Ql l) (r r' : G → BlockMatrix₃ m (Ql l)), Pair True L B a r r' →
    (∀ g ∈ Gal L, a g * eps l g ^ (m - 1) = 1) → Ext L r R → Ext L r' R' → LocalConditionAtPrime True L a r r' C.up tp) →
  (∃ L', FieldTower₃ L L' ∧ Fd L' ∧ Module.finrank ℚ (kp L') * (m * (m - 1) / 2) ≤ tp L') ∧
  ((∀ L', FieldTower₃ L L' → Fd L' → tp L' ≤ Module.finrank ℚ (kp L') * (m * (m - 1) / 2)) → Concl iw L ι wt R)
def CrystallineLinks : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ m (Ql l)) (R R' S S' : Rep m (Ol l)) (lo hi : ℤ), Fd L → 0 < m →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P) →
  IsBlockInducedHom pol L (Gal (kp L)) a r → IsBlockInducedHom pol L (Gal (kp L)) a r' → Ext L r R → Ext L r' R' →
  (∀ g ∈ Gal L, (r g).toBlocks₂₂ = (gen S g).val ∧ (r' g).toBlocks₂₂ = (gen S' g).val) →
  IsRep (Gal L) R → IsRep (Gal L) R' → IsRep (Gal L) S → IsRep (Gal L) S' →
  (∀ g ∈ Gal L, red R g = red R' g ∧ red S g = red S' g) → lo ≤ hi →
  (pol → ∃ c : ℕ, ∀ g ∈ Gal L, a g * eps l g ^ c = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → RelAt P R R' ∧ AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi L P R' ∧
    (¬ pol → RelAt P S S' ∧ AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi L P S')) →
  ∃ tp : Fld → ℕ, LocalConditionAtPrime pol L a r r' (if pol then (crystallineBoxCondition l m lo hi).up else (crystallineBoxCondition l m lo hi).up2) tp ∧
    ∀ L', FieldTower₃ L L' → Fd L' →
      tp L' ≤ Module.finrank ℚ (kp L') * (if pol then m * (m - 1) / 2 else m * (m - 1)) ∧
      (Module.finrank ℚ (kp L') * (if pol then m * (m - 1) / 2 else m * (m - 1)) ≤ tp L' → RegAt L' R')
def PolarisedLiftingPotCrystalline : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (L : Fld) [NumberField L] (ι : Ql l ≃+* ℂ) wt
  (π' : Cusp L (Fin m)) (R R' : Rep m (Ol l)), Seed False L ι wt π' R' → PolarisedHypothesesAwayFromEll L R R' →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → RelAt P R R') → Concl False L ι wt R ∧ RegAt L R'
end T
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def LocalRepCondition.Tr (C : LocalRepCondition l m) : Prop := ∀ (γ : G) (k k' : Fld) (P : Ideal Zb) (σ σ' : Rep m (Ol l)),
  FiniteDimensional ℚ k → FiniteDimensional ℚ k' → (∀ g, g ∈ Gal k ↔ γ * g * γ⁻¹ ∈ Gal k') →
  (∀ g ∈ loc k P, σ' (γ * g * γ⁻¹) = σ g) → C k P σ → C k' (γ • P) σ'
def LocalRepCondition.Cut (C : LocalRepCondition l m) : Prop := ∀ (k : Fld) (P : Ideal Zb) (E : Cf l) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep m R.R),
  PerfectRingCohomology.UniversalLiftingRingData k P E (fun _ => 1) R ρ → ∃ I : Ideal R.R, ∀ (x : Pt R) σ, IsPt (loc k P) ρ (x : R.R →+* Ql l) σ →
    (x ∈ V R I ↔ C k P σ)
def LocalRepCondition.TanAt (C : LocalRepCondition l m) (k : Fld) (P : Ideal Zb) (σ : Rep m (Ol l)) (t : ℕ) : Prop :=
  ∀ (E : Cf l) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep m R.R) (I : Ideal R.R) (y : Pt R), PerfectRingCohomology.UniversalLiftingRingData k P E (fun _ => 1) R ρ →
    (∀ (x : Pt R) σ, IsPt (loc k P) ρ (x : R.R →+* Ql l) σ → (x ∈ V R I ↔ C k P σ)) →
    IsPt (loc k P) ρ (y : R.R →+* Ql l) σ → Module.finrank (Ql l) (Tan R (van R (V R I)) y) ≤ m ^ 2 + t
def LocalRepCondition.Fam (C : LocalRepCondition l m) {W : Type} (P : W → Ideal Zb) (r' r : W → Rep m (Ol l)) : Prop :=
  ∀ c : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (ι : Type) [Fintype ι] (v : ι → W) (k : ι → Fld),
    (∀ i, FiniteDimensional ℚ (k i) ∧ loc (k i) (P (v i)) ≤ Gal N) →
    ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
    ∃ (B : CompleteNoetherianLocalAlgebra E) (b b' : OPt B) (s : ι → Rep m B.R), IsDomain B.R ∧ ∀ i,
      IsHom (loc (k i) (P (v i))) (s i) ∧ Cont (loc (k i) (P (v i))) (maximalIdeal B.R) (s i) ∧
      (∀ g ∈ loc (k i) (P (v i)), ∀ a a', ((s i g).val - 1) a a' ∈ Ideal.span {(l : B.R) ^ c}) ∧
      IsPt (loc (k i) (P (v i))) (s i) (b.pt : B.R →+* Ql l) (r' (v i)) ∧
      IsPt (loc (k i) (P (v i))) (s i) (b'.pt : B.R →+* Ql l) (r (v i)) ∧
      ∀ (z : Pt B) σ, IsPt (loc (k i) (P (v i))) (s i) (z : B.R →+* Ql l) σ → C (k i) (P (v i)) σ

namespace T
def AtPGen : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ m (Ql l)) (R R' S S' : Rep m (Ol l)) (C : LocalRepCondition l m) (t t' : Fld → Ideal Zb → ℕ) (tp : Fld → ℕ),
  Fd L → 0 < m → IsBlockInducedHom pol L (Gal (kp L)) a r → IsBlockInducedHom pol L (Gal (kp L)) a r' → Ext L r R → Ext L r' R' →
  (∀ g ∈ Gal L, (r g).toBlocks₂₂ = (gen S g).val ∧ (r' g).toBlocks₂₂ = (gen S' g).val) →
  IsRep (Gal L) R → IsRep (Gal L) R' → IsRep (Gal L) S → IsRep (Gal L) S' →
  (∀ g ∈ Gal L, red R g = red R' g ∧ red S g = red S' g) → C.Inv → C.Tr → C.Cut →
  (∀ (W : Type) [Fintype W] (P : W → Ideal Zb) (β : W → Bool),
    (∀ w, (P w).IsMaximal ∧ (l : Zb) ∈ P w ∧ (pol → β w = true)) →
    C.Fam P (fun w => if β w then R' else S') fun w => if β w then R else S) →
  (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ L' P, FieldTower₃ L L' → Fd L' → P.IsMaximal → (l : Zb) ∈ P →
    loc L' P ≤ Gal N → C.TanAt L' P R' (t L' P) ∧ (¬ pol → C.TanAt L' P S' (t' L' P))) →
  (∀ L', FieldTower₃ L L' → Fd L' → ∀ (ι : Type) [Fintype ι] (P : ι → Ideal Zb),
    (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ Spl L' (P i)) → (∀ i j, Same (kp L') (P i) (P j) → i = j) →
    (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') →
    ∑ i, (t L' (P i) + if pol then 0 else t' L' (P i)) ≤ tp L') →
  LocalConditionAtPrime pol L a r r' (if pol then C.up else C.up2) tp
def BoxLaw : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ), lo ≤ hi →
  (crystallineBoxCondition l m lo hi).Inv ∧ (crystallineBoxCondition l m lo hi).Tr ∧ (crystallineBoxCondition l m lo hi).Cut ∧ (crystallineBoxCondition l m lo hi).Lim ∧
  ∀ k P (σ : Rep m (Ol l)) h, AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi k P σ → PadicHodge.D.dR m l k P σ h →
    m ^ 2 ≤ PerfectRingCohomology.dm m k P h ∧ (crystallineBoxCondition l m lo hi).TanAt k P σ (PerfectRingCohomology.dm m k P h - m ^ 2)
def CrystallineFamilies : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (W : Type) [Fintype W] (k₀ : Fld)
  (P : W → Ideal Zb) (r' r : W → Rep m (Ol l)), lo ≤ hi →
  (∀ w, IsRep (loc k₀ (P w)) (r w) ∧ AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi k₀ (P w) (r' w) ∧ LocalLiftingRing.At l k₀ (P w) ∧
    IsRep (loc k₀ (P w)) (r' w) ∧ RelAt (P w) (r w) (r' w)) → (crystallineBoxCondition l m lo hi).Fam P r' r
end T
end FramedDeformation
end
end
