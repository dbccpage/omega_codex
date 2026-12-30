import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.ArtinSchreierWitt
section

open scoped TensorProduct Matrix Kronecker Classical
open PadicHodge

namespace PeriodModule
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def chU (g : Γ p) : ℤ_[p]ˣ := cyclotomicCharacter (Qp p) p g.toRingEquiv
def cyclotomicTwist₂ {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} (j : ℤ) (V : Γ p → Matrix ι ι A) (g : Γ p) :
    Matrix ι ι A := (algebraMap ℤ_[p] A ((chU g ^ j : ℤ_[p]ˣ) : ℤ_[p])) • V g
def adR {A : Type} [CommRing A] {m : ℕ} (ρ : Γ p → GL (Fin m) A) (g : Γ p) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) A := (ρ g).val ⊗ₖ ((ρ g)⁻¹.val)ᵀ
def chL {E : PadicCoeffField p} (η : Γ p → (OE E)ˣ) : LRep p 1 :=
  dgL fun _ : Fin 1 => fun g => Units.map (OE E).val.toMonoidHom (η g)
abbrev inE (E : PadicCoeffField p) : OE E →ₐ[ℤ_[p]] IntegralDualNumber E := TrivSqZeroExt.inlAlgHom ℤ_[p] (OE E) (OE E)
abbrev prE (E : PadicCoeffField p) : IntegralDualNumber E →ₐ[ℤ_[p]] OE E := TrivSqZeroExt.fstHom ℤ_[p] (OE E) (OE E)
def epsP {E : PadicCoeffField p} (a : IntegralDualNumber E) : OE E := a.snd
def RDx (H : Subgroup (Γ p)) (f : ℕ) : Prop := EichlerShimuraIwahori.ResidueFieldDegreeDivides H f ∧ ∀ f', EichlerShimuraIwahori.ResidueFieldDegreeDivides H f' → f ∣ f'
def Cmp {E : PadicCoeffField p} (δ : Γ p) (σ : Sg E) : Prop := ∀ a : E, σ a = δ⁻¹ (a : Qp p)

section
variable {E : PadicCoeffField p}
def IsFirstOrderDeformation (H : Subgroup (Γ p)) {m : ℕ} (ρ₀ : Γ p → GL (Fin m) (OE E)) (ρ : Γ p → Matrix (Fin m) (Fin m) (IntegralDualNumber E)) : Prop :=
  Rp H ρ ∧ ∀ h ∈ H, (ρ h).map (prE E) = (ρ₀ h).val
def IsUnramifiedDeformation (H : Subgroup (Γ p)) (η₀ : Γ p → (OE E)ˣ) (η : Γ p → (IntegralDualNumber E)ˣ) : Prop :=
  (∀ h ∈ H, prE E (η h) = η₀ h) ∧ (∀ h ∈ H, Deg h 0 0 → (η h : IntegralDualNumber E) = inE E (η₀ h)) ∧
  (∀ a ∈ H, ∀ b ∈ H, η (a * b) = η a * η b) ∧ Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((η h : (IntegralDualNumber E)ˣ) : IntegralDualNumber E))
def DRc (H : Subgroup (Γ p)) {m : ℕ} (ρ₀ : Γ p → GL (Fin m) (OE E)) (δ : Γ p)
    (dρ : Γ p → Matrix (Fin m) (Fin m) (OE E)) : Prop :=
  ∃ (U : Subgroup (Γ p)) (Z : Matrix (Fin m) (Fin m) (BdRPlus p)), IsOpen (U : Set (Γ p)) ∧ ∀ h ∈ H, h ∈ U →
    (dρ h).map (fun a => G.fD p (δ⁻¹ (a : Qp p))) =
      Z * (ρ₀ h).val.map (fun a => G.fD p (δ⁻¹ (a : Qp p))) -
        (ρ₀ h).val.map (fun a => G.fD p (δ⁻¹ (a : Qp p))) * Z.map (σDp h)
def IsFrobeniusJordanBlock {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι A) (g : ℕ) : Prop :=
  ∃ x y : ι → BmaxPlusWithCoefficients p A, x ≠ 0 ∧ (∀ i, BreuilKisin.fB A (x i) = (p : BmaxPlusWithCoefficients p A) ^ g * x i) ∧
    (∀ i, BreuilKisin.fB A (y i) = (p : BmaxPlusWithCoefficients p A) ^ g * (y i + x i)) ∧
    (∀ h ∈ H, (V h).map (BreuilKisin.aB A) *ᵥ (fun i => BreuilKisin.gB A h (x i)) = (PadicHodge.W.zB p A (chi h) ^ g) • x) ∧
    ∀ h ∈ H, (V h).map (BreuilKisin.aB A) *ᵥ (fun i => BreuilKisin.gB A h (y i)) = (PadicHodge.W.zB p A (chi h) ^ g) • y
end

variable (p)
def TangentVaryingEmbedding : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (m g : ℕ)
  (ρ₀ : Γ p → GL (Fin m) (OE E)) (ρ : Γ p → Matrix (Fin m) (Fin m) (IntegralDualNumber E)) (η₀ : ℕ → Γ p → (OE E)ˣ)
  (η : ℕ → Γ p → (IntegralDualNumber E)ˣ) (k : ℕ → Sg E → ℕ) (δ : Γ p) (σ : Sg E) (w : Fin m → ℤ) (e : ℕ → ℤ),
  Big H E → Rp H (fun h => (ρ₀ h).val) → IsFirstOrderDeformation H ρ₀ ρ → (∀ i, IsUnramifiedDeformation H (η₀ i) (η i)) → Cmp δ σ →
  PhiModuleTheory.T.DBs (toL ρ₀) δ w → StrictMono w → (∀ i, PhiModuleTheory.T.DBs (chL (η₀ i)) δ ![e i]) →
  (∀ i, 1 ≤ i → i ≤ m → (k i σ : ℤ) = g + ∑ l : Fin m, (if l.val < i then w l else 0) - e i) →
  (∀ i, 1 ≤ i → i ≤ m → ∃ x, Per H (twistedExteriorPower₂ i ρ (η i)) (inE E) g (k i) x ∧ baseChangePeriodVector (prE E) x ≠ 0) →
  (∀ i, 1 ≤ i → i ≤ m →
    ¬ HasPer H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id _ _) g (Function.update (k i) σ (k i σ + 1))) →
  DRc H ρ₀ δ fun h => (ρ h).map epsP

def TangentFixedEmbeddingDeRham : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (m : ℕ)
  (ρ₀ : Γ p → GL (Fin m) (OE E)) (ρ : Γ p → Matrix (Fin m) (Fin m) (IntegralDualNumber E)) (B : LRep p (m + m)) (δ : Γ p) (a b : ℤ),
  Rp H (fun h => (ρ₀ h).val) → IsFirstOrderDeformation H ρ₀ ρ → IsRepL H (toL ρ₀) →
  (∀ h ∈ H, (B h).val = Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks ((ρ₀ h).val.map (OE E).val) (((ρ h).map epsP).map (OE E).val) 0 ((ρ₀ h).val.map (OE E).val))) →
  PhiModuleTheory.T.IsTauDeRham H B δ a b → DRc H ρ₀ δ fun h => (ρ h).map epsP

def TangentKernelRigidity : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (m g i : ℕ)
  (ρ₀ : Γ p → GL (Fin m) (OE E)) (η₀ : Γ p → (OE E)ˣ) (η : Γ p → (IntegralDualNumber E)ˣ) (k : Sg E → ℕ) (x : Sub m i → BmaxPlusWithCoefficients p (IntegralDualNumber E)),
  Big H E → Rp H (fun h => (ρ₀ h).val) → IsUnramifiedDeformation H η₀ η →
  Per H (twistedExteriorPower₂ i (fun h => ((ρ₀ h).val).map (inE E)) η) (inE E) g k x → baseChangePeriodVector (prE E) x ≠ 0 →
  ¬ IsFrobeniusJordanBlock H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η₀) g → ∀ h ∈ H, η h = Units.map (inE E).toMonoidHom (η₀ h)

def H1g : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (m : ℕ) (ρ₀ : Γ p → GL (Fin m) (OE E))
  (κ : Type) [Fintype κ] (c : κ → Γ p → Matrix (Fin m) (Fin m) (OE E)),
  Big H E → Rp H (fun h => (ρ₀ h).val) → PadicHodge.DeR H (toL ρ₀) →
  (∀ δ : Γ p, ∃ w : Fin m → ℤ, StrictMono w ∧ PhiModuleTheory.T.DBs (toL ρ₀) δ w) →
  (∀ g : ℕ, ¬ HasPer H (cyclotomicTwist₂ 1 (adR ρ₀)) (AlgHom.id _ _) g 0) →
  (∀ j, ∀ a ∈ H, ∀ b ∈ H, c j (a * b) = c j a * (ρ₀ b).val + (ρ₀ a).val * c j b) →
  (∀ j, Rp H fun h => Matrix.fromBlocks (ρ₀ h).val (c j h) 0 (ρ₀ h).val) →
  (∀ h ∈ H, ∀ a b, (p : OE E) ∣ ((ρ₀ h).val - 1) a b) → (∀ h ∈ H, (p : ℤ_[p]) ∣ chi h - 1) →
  (∀ j δ, DRc H ρ₀ δ (c j)) → LinearIndependent (OE E) (fun j (h : H) => c j h) →
  Fintype.card κ ≤ m ^ 2 + H.index * (m * (m - 1) / 2)

end
end PeriodModule
end
section

open scoped TensorProduct Matrix Kronecker Classical
open PadicHodge

namespace PeriodModule
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def dgG {E : PadicCoeffField p} {m : ℕ} (χ : Fin m → Γ p → (OE E)ˣ) (g : Γ p) : GL (Fin m) (OE E) :=
  ⟨Matrix.diagonal fun l => ((χ l g : (OE E)ˣ) : OE E), Matrix.diagonal fun l => (((χ l g)⁻¹ : (OE E)ˣ) : OE E),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩
def dualMatrixRep₄ {A : Type} [CommRing A] {m : ℕ} (ρ : Γ p → Matrix (Fin m) (Fin m) A) (g : Γ p) : Matrix (Fin m) (Fin m) A :=
  (ρ g⁻¹)ᵀ
def partialWeightSum {m : ℕ} (w : Fin m → ℤ) (i : ℕ) : ℤ := ∑ l : Fin m, if l.val < i then w l else 0
def inverseCharacter₄ {A : Type} [CommRing A] (η : Γ p → Aˣ) (g : Γ p) : Aˣ := (η g)⁻¹

variable (p)
def RefinedCrystallinePoint : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (m g f : ℕ)
  (ρ : Γ p → GL (Fin m) (OE E)) (η : ℕ → Γ p → (OE E)ˣ) (A₀ : Matrix (Fin m) (Fin m) (Qp p))
  (wt : Γ p → Fin m → ℤ) (ew : ℕ → Γ p → ℤ) (k : ℕ → Sg E → ℕ),
  Big H E → Rp H (fun h => (ρ h).val) → Crys H (toL ρ) → RDx H f → EichlerShimuraIwahori.HasFrobeniusMatrix H (toL ρ) f A₀ →
  A₀.BlockTriangular id →
  (∀ i, Crys H (chL (η i)) ∧
    EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (η i)) f (Matrix.scalar (Fin 1) (∏ l : Fin m, if l.val < i then A₀ l l else 1))) →
  (∀ δ, Monotone (wt δ) ∧ PhiModuleTheory.T.DBs (toL ρ) δ (wt δ)) → (∀ i δ, PhiModuleTheory.T.DBs (chL (η i)) δ ![ew i δ]) →
  (∀ i δ, 1 ≤ i → i ≤ m → ew i δ ≤ g + partialWeightSum (wt δ) i) →
  (∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → (k i σ : ℤ) ≤ g + partialWeightSum (wt δ) i - ew i δ) →
  ∀ i, 1 ≤ i → i ≤ m → HasPer H (twistedExteriorPower₂ i (fun h => (ρ h).val) (η i)) (AlgHom.id ℤ_[p] (OE E)) g (k i)

def DiagonalPointGenericity : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (m g f : ℕ)
  (χ : Fin m → Γ p → (OE E)ˣ) (α : Fin m → Qp p) (η : ℕ → Γ p → (OE E)ˣ) (wt : Γ p → Fin m → ℤ)
  (ew : ℕ → Γ p → ℤ) (k : ℕ → Sg E → ℕ),
  Big H E → IsOpen (H : Set (Γ p)) → RDx H f →
  (∀ l, Rp H (fun h => (dgG χ h).val) ∧ Crys H (chL (χ l)) ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (χ l)) f (Matrix.scalar (Fin 1) (α l)) ∧
    ∀ δ, PhiModuleTheory.T.DBs (chL (χ l)) δ ![wt δ l]) →
  (∀ i, Crys H (chL (η i)) ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (η i)) f (Matrix.scalar (Fin 1) (∏ l : Fin m, if l.val < i then α l else 1)) ∧
    ∀ δ, PhiModuleTheory.T.DBs (chL (η i)) δ ![ew i δ]) →
  (∀ s t : Finset (Fin m), s.card = t.card → ∏ l ∈ s, α l = ∏ l ∈ t, α l → s = t) →
  (∀ a b, α a ≠ (p : Qp p) ^ f * α b) →
  (∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → (k i σ : ℤ) ≤ g + partialWeightSum (wt δ) i - ew i δ) →
  (∀ i δ, 1 ≤ i → i ≤ m → ew i δ ≤ g + partialWeightSum (wt δ) i) →
  (∀ i, 1 ≤ i → i ≤ m →
    HasPer H (twistedExteriorPower₂ i (fun h => (dgG χ h).val) (η i)) (AlgHom.id ℤ_[p] (OE E)) g (k i) ∧
    (∀ x x', Per H (twistedExteriorPower₂ i (fun h => (dgG χ h).val) (η i)) (AlgHom.id ℤ_[p] (OE E)) g 0 x →
      Per H (twistedExteriorPower₂ i (fun h => (dgG χ h).val) (η i)) (AlgHom.id ℤ_[p] (OE E)) g 0 x' →
      ∃ a b : OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun j => BreuilKisin.aB _ a * x j) = fun j => BreuilKisin.aB _ b * x' j) ∧
    ¬ IsFrobeniusJordanBlock H (twistedExteriorPower₂ i (fun h => (dgG χ h).val) (η i)) g ∧
    ∀ δ σ, Cmp δ σ → StrictMono (wt δ) → (k i σ : ℤ) = g + partialWeightSum (wt δ) i - ew i δ →
      ¬ HasPer H (twistedExteriorPower₂ i (fun h => (dgG χ h).val) (η i)) (AlgHom.id ℤ_[p] (OE E)) g
        (Function.update (k i) σ (k i σ + 1))) ∧
  ∀ g' : ℕ, ¬ HasPer H (cyclotomicTwist₂ 1 (adR (dgG χ))) (AlgHom.id ℤ_[p] (OE E)) g' 0

def LocalTangentBound : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (m g : ℕ) (IsB : Sg E → Prop)
  (ρ₀ : Γ p → GL (Fin m) (OE E)) (η₀ : ℕ → Γ p → (OE E)ˣ) (k : ℕ → Sg E → ℕ) (wt : Γ p → Fin m → ℤ)
  (ew : ℕ → Γ p → ℤ) (lo hi : Γ p → ℤ) (κ : Type) [Fintype κ] (ρ : κ → Γ p → Matrix (Fin m) (Fin m) (IntegralDualNumber E))
  (η : κ → ℕ → Γ p → (IntegralDualNumber E)ˣ) (Bk : κ → LRep p (m + m)),
  Big H E → Rp H (fun h => (ρ₀ h).val) → DeR H (toL ρ₀) →
  (∀ h ∈ H, ∀ a b, (p : OE E) ∣ ((ρ₀ h).val - 1) a b) → (∀ h ∈ H, (p : ℤ_[p]) ∣ chi h - 1) →
  (∀ δ, PhiModuleTheory.T.DBs (toL ρ₀) δ (wt δ)) → (∀ i δ, PhiModuleTheory.T.DBs (chL (η₀ i)) δ ![ew i δ]) →
  (∀ δ σ, Cmp δ σ → (IsB σ → StrictMono (wt δ)) ∧ (¬ IsB σ → Function.Injective (wt δ))) →
  (∀ i σ, ¬ IsB σ → k i σ = 0) →
  (∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → IsB σ → (k i σ : ℤ) = g + partialWeightSum (wt δ) i - ew i δ) →
  (∀ i σ, 1 ≤ i → i ≤ m → IsB σ → ¬ HasPer H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (OE E)) g
    (Function.update (k i) σ (k i σ + 1))) →
  (∀ i, 1 ≤ i → i ≤ m → ¬ IsFrobeniusJordanBlock H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) g) →
  (∀ i, 1 ≤ i → i ≤ m → ∀ x x', Per H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (OE E)) g 0 x →
    Per H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (OE E)) g 0 x' →
    ∃ a b : OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun j => BreuilKisin.aB _ a * x j) = fun j => BreuilKisin.aB _ b * x' j) →
  (∀ g' : ℕ, ¬ HasPer H (cyclotomicTwist₂ 1 (adR ρ₀)) (AlgHom.id ℤ_[p] (OE E)) g' 0) →
  (∀ j, IsFirstOrderDeformation H ρ₀ (ρ j)) → (∀ j i, IsUnramifiedDeformation H (η₀ i) (η j i)) →
  (∀ j i, 1 ≤ i → i ≤ m → ∃ x, Per H (twistedExteriorPower₂ i (ρ j) (η j i)) (inE E) g (k i) x ∧ baseChangePeriodVector (prE E) x ≠ 0) →
  (∀ j, ∀ h ∈ H, (Bk j h).val = Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks ((ρ₀ h).val.map (OE E).val) (((ρ j h).map epsP).map (OE E).val) 0 ((ρ₀ h).val.map (OE E).val))) →
  (∀ j δ σ, Cmp δ σ → ¬ IsB σ → PhiModuleTheory.T.IsTauDeRham H (Bk j) δ (lo δ) (hi δ)) →
  LinearIndependent (OE E) (fun j => ((fun h : H => (ρ j h).map epsP),
    (fun (i : Fin m) (h : H) => epsP ((η j (i.val + 1) h : (IntegralDualNumber E)ˣ) : IntegralDualNumber E)))) →
  Fintype.card κ ≤ m ^ 2 + H.index * (m * (m - 1) / 2)

end
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule
namespace CharacterGroupOperations
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem charRep_val (ψ : Γ p → (OE E)ˣ) (g : Γ p) :
    (chL ψ g).val = Matrix.diagonal fun _ => (((ψ g : (OE E)ˣ) : OE E) : Qp p) := rfl

theorem m1_ext {R : Type} [CommRing R] {M N : Matrix (Fin 1) (Fin 1) R} (h : M 0 0 = N 0 0) : M = N := by
  ext i j; fin_cases i; fin_cases j; exact h

theorem m1_mul {R : Type} [CommRing R] (M N : Matrix (Fin 1) (Fin 1) R) : (M * N) 0 0 = M 0 0 * N 0 0 := by
  simp [Matrix.mul_apply]

theorem isRepL_mul (H : Subgroup (Γ p)) (ψ₁ ψ₂ : Γ p → (OE E)ˣ) (h₁ : IsRepL H (chL ψ₁))
    (h₂ : IsRepL H (chL ψ₂)) : IsRepL H (chL (ψ₁ * ψ₂)) := by
  refine ⟨h₁.1, fun a ha b hb => ?_, ?_⟩
  · have e₁ := congrArg (fun u : GL (Fin 1) (Qp p) => u.val 0 0) (h₁.2.1 a ha b hb)
    have e₂ := congrArg (fun u : GL (Fin 1) (Qp p) => u.val 0 0) (h₂.2.1 a ha b hb)
    simp only [charRep_val, Units.val_mul, m1_mul, Matrix.diagonal_apply_eq] at e₁ e₂
    apply Units.ext; apply m1_ext
    simp only [charRep_val, Units.val_mul, m1_mul, Matrix.diagonal_apply_eq, Pi.mul_apply, Subalgebra.coe_mul, e₁, e₂]
    ring
  · have : (fun g => (chL (ψ₁ * ψ₂) g).val) = fun g => (chL ψ₁ g).val * (chL ψ₂ g).val := by
      funext g; simp [charRep_val, Matrix.diagonal_mul_diagonal]
    rw [this]; exact h₁.2.2.mul h₂.2.2

theorem coe_inv (u : (OE E)ˣ) : (((u⁻¹ : (OE E)ˣ) : OE E) : Qp p) = (((u : OE E)) : Qp p)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one])

theorem coe_ne (u : (OE E)ˣ) : (((u : OE E)) : Qp p) ≠ 0 := fun h => by
  have := congrArg (fun x : OE E => (x : Qp p)) u.mul_inv
  simp only [Subalgebra.coe_mul, h, zero_mul, Subalgebra.coe_one] at this
  exact zero_ne_one this

theorem isRepL_inv (H : Subgroup (Γ p)) (ψ : Γ p → (OE E)ˣ) (h : IsRepL H (chL ψ)) :
    IsRepL H (chL ψ⁻¹) := by
  refine ⟨h.1, fun a ha b hb => ?_, ?_⟩
  · have e := congrArg (fun u : GL (Fin 1) (Qp p) => u.val 0 0) (h.2.1 a ha b hb)
    simp only [charRep_val, Units.val_mul, m1_mul, Matrix.diagonal_apply_eq] at e
    apply Units.ext; apply m1_ext
    simp only [charRep_val, Units.val_mul, m1_mul, Matrix.diagonal_apply_eq, Pi.inv_apply, coe_inv, e, mul_inv]
  · have hc : ContinuousOn (fun g => (chL ψ g).val 0 0) H :=
      (continuous_id.matrix_elem 0 0).comp_continuousOn h.2.2
    have hi : ContinuousOn (fun g => ((chL ψ g).val 0 0)⁻¹) H :=
      hc.inv₀ fun g _ => by simp [charRep_val, coe_ne (ψ g)]
    have : (fun g => (chL ψ⁻¹ g).val) = fun g => Matrix.diagonal fun _ : Fin 1 => ((chL ψ g).val 0 0)⁻¹ := by
      funext g; simp [charRep_val, coe_inv]
    rw [this]
    exact ((continuous_pi fun _ => continuous_id).matrix_diagonal).comp_continuousOn hi

theorem act_00 (ψ : Γ p → (OE E)ˣ) (g : Γ p) (W : Matrix (Fin 1) (Fin 1) (Qp p ⊗[ℤ_[p]] Bcris p)) :
    act σB (chL ψ) g W 0 0 = algebraMap (Qp p) _ (((ψ g : OE E)) : Qp p) * algClosureTensorMap (σB g) (W 0 0) := by
  simp [act, charRep_val]

theorem adm_mul (H : Subgroup (Γ p)) (ψ₁ ψ₂ : Γ p → (OE E)ˣ) (h₁ : Adm σB H (chL ψ₁))
    (h₂ : Adm σB H (chL ψ₂)) : Adm σB H (chL (ψ₁ * ψ₂)) := by
  obtain ⟨W₁, e₁⟩ := h₁; obtain ⟨W₂, e₂⟩ := h₂
  refine ⟨W₁ * W₂, fun g hg => m1_ext ?_⟩
  have a₁ := congrFun (congrFun (e₁ g hg) 0) 0
  have a₂ := congrFun (congrFun (e₂ g hg) 0) 0
  rw [act_00] at a₁ a₂ ⊢
  rw [Units.val_mul, m1_mul, map_mul, Pi.mul_apply, Units.val_mul, Subalgebra.coe_mul, map_mul]
  conv_rhs => rw [← a₁, ← a₂]
  ring

theorem inv_aux {R : Type} [CommRing R] {a a' w w' s s' : R} (h1 : a * s = w) (h2 : w * w' = 1)
    (h3 : a * a' = 1) (h4 : s * s' = 1) : a' * s' = w' := by
  linear_combination (-(a' * s')) * h2 - (a' * s' * w') * h1 + (w' * s * s') * h3 + w' * h4

theorem adm_inv (H : Subgroup (Γ p)) (ψ : Γ p → (OE E)ˣ) (h : Adm σB H (chL ψ)) : Adm σB H (chL ψ⁻¹) := by
  obtain ⟨W, e⟩ := h
  refine ⟨W⁻¹, fun g hg => m1_ext ?_⟩
  have a := congrFun (congrFun (e g hg) 0) 0
  rw [act_00] at a ⊢
  have hw : W.val 0 0 * W⁻¹.val 0 0 = 1 := by rw [← m1_mul, ← Units.val_mul, mul_inv_cancel]; rfl
  have hψ : algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bcris p) (((ψ g : OE E)) : Qp p) *
      algebraMap (Qp p) _ ((((ψ g)⁻¹ : (OE E)ˣ) : OE E) : Qp p) = 1 := by
    rw [← map_mul, coe_inv, mul_inv_cancel₀ (coe_ne _), map_one]
  have ht : algClosureTensorMap (σB g) (W.val 0 0) * algClosureTensorMap (σB g) (W⁻¹.val 0 0) = 1 := by rw [← map_mul, hw, map_one]
  rw [Pi.inv_apply]
  exact inv_aux a hw hψ ht

theorem act_mul (ψ₁ ψ₂ : Γ p → (OE E)ˣ) (g : Γ p) (W₁ W₂ : Matrix (Fin 1) (Fin 1) (Qp p ⊗[ℤ_[p]] Bcris p))
    (e₁ : act σB (chL ψ₁) g W₁ = W₁) (e₂ : act σB (chL ψ₂) g W₂ = W₂) :
    act σB (chL (ψ₁ * ψ₂)) g (W₁ * W₂) = W₁ * W₂ := by
  apply m1_ext
  have a₁ := congrFun (congrFun e₁ 0) 0
  have a₂ := congrFun (congrFun e₂ 0) 0
  rw [act_00] at a₁ a₂ ⊢
  rw [m1_mul, map_mul, Pi.mul_apply, Units.val_mul, Subalgebra.coe_mul, map_mul]
  conv_rhs => rw [← a₁, ← a₂]
  ring

theorem iter_mul (f : ℕ) (x y : Qp p ⊗[ℤ_[p]] Bcris p) :
    (coeffTensorMap (Qp p) (φB (p := p)))^[f] (x * y) = (coeffTensorMap (Qp p) (φB (p := p)))^[f] x * (coeffTensorMap (Qp p) (φB (p := p)))^[f] y := by
  rw [← AlgHom.coe_pow]; exact map_mul _ _ _

theorem iter_one (f : ℕ) : (coeffTensorMap (Qp p) (φB (p := p)))^[f] (1 : Qp p ⊗[ℤ_[p]] Bcris p) = 1 := by
  rw [← AlgHom.coe_pow]; exact map_one _

theorem scalar_fin_one_apply {R : Type} [CommRing R] (c : R) : (Matrix.scalar (Fin 1) c : Matrix (Fin 1) (Fin 1) R) 0 0 = c := by
  simp [Matrix.scalar_apply]

theorem scal_00 (c : Qp p) : ((Matrix.scalar (Fin 1) c).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))) 0 0 =
    algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c := by simp

theorem frobeniusMatrix_char_mul₂ (H : Subgroup (Γ p)) (f : ℕ) (ψ₁ ψ₂ : Γ p → (OE E)ˣ) (c₁ c₂ : Qp p)
    (h₁ : EichlerShimuraIwahori.HasFrobeniusMatrix H (chL ψ₁) f (Matrix.scalar (Fin 1) c₁)) (h₂ : EichlerShimuraIwahori.HasFrobeniusMatrix H (chL ψ₂) f (Matrix.scalar (Fin 1) c₂)) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (ψ₁ * ψ₂)) f (Matrix.scalar (Fin 1) (c₁ * c₂)) := by
  obtain ⟨W₁, e₁, f₁⟩ := h₁; obtain ⟨W₂, e₂, f₂⟩ := h₂
  refine ⟨W₁ * W₂, fun g hg => act_mul ψ₁ ψ₂ g _ _ (e₁ g hg) (e₂ g hg), m1_ext ?_⟩
  have a₁ := congrFun (congrFun f₁ 0) 0
  have a₂ := congrFun (congrFun f₂ 0) 0
  simp only [Matrix.map_apply, m1_mul, scalar_fin_one_apply] at a₁ a₂ ⊢
  rw [Units.val_mul, m1_mul, iter_mul, a₁, a₂, map_mul]; ring

theorem inv_aux2 {R : Type} [CommRing R] {w w' F F' C C' : R} (e1 : F = w * C) (e2 : F * F' = 1)
    (e3 : w * w' = 1) (e4 : C * C' = 1) : F' = w' * C' := by
  linear_combination (-(F' * w * w')) * e4 - F' * e3 + (w' * C') * e2 - (F' * w' * C') * e1

theorem inv_aux3 {R : Type} [CommRing R] {w F F' : R} (e1 : F = w * 0) (e2 : F * F' = 1) : F' = 0 := by
  linear_combination (-F') * e2 + F' ^ 2 * e1

theorem frobeniusMatrix_char_inv (H : Subgroup (Γ p)) (f : ℕ) (ψ : Γ p → (OE E)ˣ) (c : Qp p)
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H (chL ψ) f (Matrix.scalar (Fin 1) c)) : EichlerShimuraIwahori.HasFrobeniusMatrix H (chL ψ⁻¹) f (Matrix.scalar (Fin 1) c⁻¹) := by
  obtain ⟨W, e, f₁⟩ := h
  refine ⟨W⁻¹, fun g hg => ?_, m1_ext ?_⟩
  · obtain ⟨W', e'⟩ := adm_inv H ψ ⟨W, e⟩
    exact m1_ext (by
      have a := congrFun (congrFun (e g hg) 0) 0
      rw [act_00] at a ⊢
      have hw : W.val 0 0 * W⁻¹.val 0 0 = 1 := by rw [← m1_mul, ← Units.val_mul, mul_inv_cancel]; rfl
      have hψ : algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bcris p) (((ψ g : OE E)) : Qp p) *
          algebraMap (Qp p) _ ((((ψ g)⁻¹ : (OE E)ˣ) : OE E) : Qp p) = 1 := by
        rw [← map_mul, coe_inv, mul_inv_cancel₀ (coe_ne _), map_one]
      have ht : algClosureTensorMap (σB g) (W.val 0 0) * algClosureTensorMap (σB g) (W⁻¹.val 0 0) = 1 := by rw [← map_mul, hw, map_one]
      rw [Pi.inv_apply]
      exact inv_aux a hw hψ ht)
  · have a := congrFun (congrFun f₁ 0) 0
    simp only [Matrix.map_apply, m1_mul, scalar_fin_one_apply] at a ⊢
    have hw : W.val 0 0 * W⁻¹.val 0 0 = 1 := by rw [← m1_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    have hF : (coeffTensorMap (Qp p) (φB (p := p)))^[f] (W.val 0 0) * (coeffTensorMap (Qp p) (φB (p := p)))^[f] (W⁻¹.val 0 0) = 1 := by
      rw [← iter_mul, hw, iter_one]
    by_cases hc : c = 0
    · subst hc
      rw [map_zero] at a
      rw [inv_zero, map_zero, mul_zero]
      exact inv_aux3 a hF
    · exact inv_aux2 a hF hw (by rw [← map_mul, mul_inv_cancel₀ hc, map_one])

theorem deRhamBasis_char_entry (ψ : Γ p → (OE E)ˣ) (g δ : Γ p) (M : Matrix (Fin 1) (Fin 1) (BdRPlus p)) (w : ℤ) :
    ((chL ψ g).val.map (fun x => G.fD p (δ⁻¹ x)) * M.map (σDp g) *
      Matrix.diagonal (fun l => G.fD p ((epsL g ^ (![w] : Fin 1 → ℤ) l : (Qp p)ˣ) : Qp p))) 0 0 =
    G.fD p (δ⁻¹ (((ψ g : OE E)) : Qp p)) * σDp g (M 0 0) * G.fD p ((epsL g ^ w : (Qp p)ˣ) : Qp p) := by
  simp [charRep_val]

theorem deRhamBasis_char_mul (ψ₁ ψ₂ : Γ p → (OE E)ˣ) (δ : Γ p) (w₁ w₂ : ℤ) (h₁ : PhiModuleTheory.T.DBs (chL ψ₁) δ ![w₁])
    (h₂ : PhiModuleTheory.T.DBs (chL ψ₂) δ ![w₂]) : PhiModuleTheory.T.DBs (chL (ψ₁ * ψ₂)) δ ![w₁ + w₂] := by
  obtain ⟨U₁, M₁, o₁, e₁⟩ := h₁; obtain ⟨U₂, M₂, o₂, e₂⟩ := h₂
  refine ⟨U₁ ⊓ U₂, M₁ * M₂, o₁.inter o₂, fun g hg => m1_ext ?_⟩
  have a₁ := congrFun (congrFun (e₁ g hg.1) 0) 0
  have a₂ := congrFun (congrFun (e₂ g hg.2) 0) 0
  rw [deRhamBasis_char_entry] at a₁ a₂ ⊢
  rw [Units.val_mul, m1_mul, map_mul, Pi.mul_apply, Units.val_mul, Subalgebra.coe_mul, map_mul, map_mul,
    zpow_add, Units.val_mul, map_mul]
  conv_rhs => rw [← a₁, ← a₂]
  ring

theorem inv_aux4 {R : Type} [CommRing R] {a a' s s' e e' m m' : R} (h1 : a * s * e = m) (h2 : m * m' = 1)
    (h3 : a * a' = 1) (h4 : s * s' = 1) (h5 : e * e' = 1) : a' * s' * e' = m' := by
  linear_combination (-(a' * s' * e')) * h2 - (a' * s' * e' * m') * h1 + (m' * s * s' * e * e') * h3 +
    (m' * e * e') * h4 + m' * h5

theorem deRhamBasis_char_inv (ψ : Γ p → (OE E)ˣ) (δ : Γ p) (w : ℤ) (h : PhiModuleTheory.T.DBs (chL ψ) δ ![w]) :
    PhiModuleTheory.T.DBs (chL ψ⁻¹) δ ![-w] := by
  obtain ⟨U, M, o, e⟩ := h
  refine ⟨U, M⁻¹, o, fun g hg => m1_ext ?_⟩
  have a := congrFun (congrFun (e g hg) 0) 0
  rw [deRhamBasis_char_entry] at a ⊢
  have hm : M.val 0 0 * M⁻¹.val 0 0 = 1 := by rw [← m1_mul, ← Units.val_mul, mul_inv_cancel]; rfl
  refine inv_aux4 a hm ?_ (by rw [← map_mul, hm, map_one]) ?_
  · rw [Pi.inv_apply, ← map_mul, ← map_mul, coe_inv, mul_inv_cancel₀ (coe_ne _), map_one, map_one]
  · rw [← map_mul, ← Units.val_mul, zpow_neg, mul_inv_cancel, Units.val_one, map_one]

theorem chr_one (H : Subgroup (Γ p)) (f : ℕ) (hH : IsOpen (H : Set (Γ p))) :
    Crys H (chL (1 : Γ p → (OE E)ˣ)) ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (1 : Γ p → (OE E)ˣ)) f (Matrix.scalar (Fin 1) 1) ∧
      ∀ δ, PhiModuleTheory.T.DBs (chL (1 : Γ p → (OE E)ˣ)) δ ![0] := by
  have hc : ∀ g, (chL (1 : Γ p → (OE E)ˣ) g).val = 1 := fun g => by
    rw [charRep_val]; ext i j; fin_cases i; fin_cases j; simp
  refine ⟨⟨⟨hH, fun a _ b _ => Units.ext (by rw [Units.val_mul, hc, hc, hc, one_mul]), ?_⟩,
    ⟨1, fun g _ => by simp [act, hc, Matrix.map_one _ (map_zero _) (map_one _)]⟩⟩, ⟨1, fun g _ => by simp [act, hc, Matrix.map_one _ (map_zero _) (map_one _)], ?_⟩, fun δ => ⟨⊤, 1, isOpen_univ, fun g _ => ?_⟩⟩
  · simp only [hc]; exact continuousOn_const
  · apply m1_ext; simp [m1_mul, Algebra.TensorProduct.one_def]
    rw [← Algebra.TensorProduct.one_def, iter_one]
  · apply m1_ext; rw [deRhamBasis_char_entry]; simp

def IsCrystallineCharacter₂ (H : Subgroup (Γ p)) (f : ℕ) (ψ : Γ p → (OE E)ˣ) (c : Qp p) (w : Γ p → ℤ) : Prop :=
  Crys H (chL ψ) ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H (chL ψ) f (Matrix.scalar (Fin 1) c) ∧ ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![w δ]

theorem isCrystallineCharacter_one (H : Subgroup (Γ p)) (f : ℕ) (hH : IsOpen (H : Set (Γ p))) :
    IsCrystallineCharacter₂ H f (1 : Γ p → (OE E)ˣ) 1 0 := chr_one H f hH

theorem isCrystallineCharacter_mul {H : Subgroup (Γ p)} {f : ℕ} {ψ₁ ψ₂ : Γ p → (OE E)ˣ} {c₁ c₂ : Qp p} {w₁ w₂ : Γ p → ℤ}
    (h₁ : IsCrystallineCharacter₂ H f ψ₁ c₁ w₁) (h₂ : IsCrystallineCharacter₂ H f ψ₂ c₂ w₂) : IsCrystallineCharacter₂ H f (ψ₁ * ψ₂) (c₁ * c₂) (w₁ + w₂) :=
  ⟨⟨isRepL_mul H ψ₁ ψ₂ h₁.1.1 h₂.1.1, adm_mul H ψ₁ ψ₂ h₁.1.2 h₂.1.2⟩, frobeniusMatrix_char_mul₂ H f ψ₁ ψ₂ c₁ c₂ h₁.2.1 h₂.2.1,
    fun δ => deRhamBasis_char_mul ψ₁ ψ₂ δ (w₁ δ) (w₂ δ) (h₁.2.2 δ) (h₂.2.2 δ)⟩

theorem isCrystallineCharacter_inv {H : Subgroup (Γ p)} {f : ℕ} {ψ : Γ p → (OE E)ˣ} {c : Qp p} {w : Γ p → ℤ}
    (h : IsCrystallineCharacter₂ H f ψ c w) : IsCrystallineCharacter₂ H f ψ⁻¹ c⁻¹ (-w) :=
  ⟨⟨isRepL_inv H ψ h.1.1, adm_inv H ψ h.1.2⟩, frobeniusMatrix_char_inv H f ψ c h.2.1, fun δ => deRhamBasis_char_inv ψ δ (w δ) (h.2.2 δ)⟩

theorem isCrystallineCharacter_prod {ι : Type} (H : Subgroup (Γ p)) (f : ℕ) (hH : IsOpen (H : Set (Γ p))) (ψ : ι → Γ p → (OE E)ˣ)
    (c : ι → Qp p) (w : ι → Γ p → ℤ) (h : ∀ l, IsCrystallineCharacter₂ H f (ψ l) (c l) (w l)) (s : Finset ι) :
    IsCrystallineCharacter₂ H f (∏ l ∈ s, ψ l) (∏ l ∈ s, c l) (∑ l ∈ s, w l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCrystallineCharacter_one H f hH
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact isCrystallineCharacter_mul (h a) ih

end
end CharacterGroupOperations
end PeriodModule
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge

namespace PeriodModule
namespace IntegralUnitCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

def mkU (H : Subgroup (Γ p)) (f : Γ p → Qp p) (hf : ∀ g ∈ H, f g ∈ E ∧ ‖f g‖ = 1) (g : Γ p) : (OE E)ˣ :=
  if hg : g ∈ H then
    have nz : f g ≠ 0 := norm_ne_zero_iff.1 (by rw [(hf g hg).2]; exact one_ne_zero)
    { val := ⟨f g, (hf g hg).1, (hf g hg).2.le⟩
      inv := ⟨(f g)⁻¹, inv_mem (hf g hg).1, by rw [norm_inv, (hf g hg).2, inv_one]⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ nz)
      inv_val := Subtype.ext (inv_mul_cancel₀ nz) }
  else 1

theorem mkUnit_val₂ {H : Subgroup (Γ p)} {f : Γ p → Qp p} (hf : ∀ g ∈ H, f g ∈ E ∧ ‖f g‖ = 1) {g : Γ p} (hg : g ∈ H) :
    ((mkU H f hf g : OE E) : Qp p) = f g := by
  simp [mkU, hg]

theorem nrm_inv {y : Qp p} (h : ‖y‖ = 1) : ‖y⁻¹ - 1‖ = ‖y - 1‖ := by
  have y0 : y ≠ 0 := norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)
  have : y⁻¹ - 1 = -y⁻¹ * (y - 1) := by field_simp; ring
  rw [this, norm_mul, norm_neg, norm_inv, h, inv_one, one_mul]

theorem nrm_pow {y : Qp p} (h : ‖y‖ ≤ 1) (n : ℕ) : ‖y ^ n - 1‖ ≤ ‖y - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : y ^ (n + 1) - 1 = y * (y ^ n - 1) + (y - 1) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans ih

theorem crys_pow (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) (φ : Γ p → (OE E)ˣ) (h : Crys H (chL φ))
    (n : ℕ) : Crys H (chL (φ ^ n)) := by
  induction n with
  | zero => simpa using (CharacterGroupOperations.chr_one (E := E) H 0 hH).1
  | succ n ih =>
    rw [pow_succ]
    exact ⟨CharacterGroupOperations.isRepL_mul H _ _ ih.1 h.1, CharacterGroupOperations.adm_mul H _ _ ih.2 h.2⟩

theorem deRhamBasis_char_pow (φ : Γ p → (OE E)ˣ) (δ : Γ p) (w : ℤ) (h : PhiModuleTheory.T.DBs (chL φ) δ ![w]) (n : ℕ) :
    PhiModuleTheory.T.DBs (chL (φ ^ n)) δ ![(n : ℤ) * w] := by
  induction n with
  | zero => simpa using (CharacterGroupOperations.chr_one (E := E) ⊤ 0 isOpen_univ).2.2 δ
  | succ n ih =>
    rw [pow_succ]
    convert CharacterGroupOperations.deRhamBasis_char_mul _ _ δ _ _ ih h using 3
    push_cast; ring

theorem mkUnit_one {H : Subgroup (Γ p)} {f : Γ p → Qp p} (hf : ∀ g ∈ H, f g ∈ E ∧ ‖f g‖ = 1) (h1 : f 1 = 1) :
    mkU H f hf 1 = 1 :=
  Units.ext (Subtype.ext (by rw [mkUnit_val₂ hf H.one_mem, h1]; rfl))

theorem mkUnit_mul {H : Subgroup (Γ p)} {f : Γ p → Qp p} (hf : ∀ g ∈ H, f g ∈ E ∧ ‖f g‖ = 1)
    (hm : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) {a b : Γ p} (ha : a ∈ H) (hb : b ∈ H) :
    mkU H f hf (a * b) = mkU H f hf a * mkU H f hf b :=
  Units.ext (Subtype.ext (by
    rw [Units.val_mul, Subalgebra.coe_mul, mkUnit_val₂ hf (mul_mem ha hb), mkUnit_val₂ hf ha, mkUnit_val₂ hf hb, hm a ha b hb]))

theorem isContinuousRep_of_continuous_char (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) (φ : Γ p → (OE E)ˣ) (h1 : φ 1 = 1)
    (hm : ∀ a ∈ H, ∀ b ∈ H, φ (a * b) = φ a * φ b)
    (hc : ∀ k : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H →
      ‖(((φ g : (OE E)ˣ) : OE E) : Qp p) - 1‖ ≤ ‖(p : ℂ_[p])‖ ^ k) :
    Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((φ h : (OE E)ˣ) : OE E)) where
  op := hH
  one := by rw [h1]; simp
  mul a ha b hb := by rw [hm a ha b hb, Matrix.diagonal_mul_diagonal]; simp
  cts k := (hc k).imp fun U hU => ⟨hU.1, fun g hg gH i j => by
    fin_cases i; fin_cases j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact (p_pow_dvd_integers_iff_norm_le E k _).2 (by push_cast; exact hU.2 g hg gH)⟩

end
end IntegralUnitCharacter
end PeriodModule
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)
def FinPt (x : PolarisedDeformation.Pt A) (E' : PadicCoeffField p) (x' : A.R →+* PadicHodge.OE E') : Prop :=
  FiniteDimensional ℚ_[p] E' ∧ ∀ a, ((x' a : PadicHodge.OE E') : Qp p) = x a
def mL {E' : PadicCoeffField p} {m : ℕ} (V : Γ p → Matrix (Fin m) (Fin m) (PadicHodge.OE E')) : LRep p m := fun g =>
  if h : IsUnit (V g).det then Matrix.GeneralLinearGroup.map (PadicHodge.OE E').val.toRingHom (Matrix.GeneralLinearGroup.mk'' (V g) h)
  else 1
def IsPeriodDeRhamPoint (k : Fld) (P : Ideal Zb) (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ)
    (g : ℕ) (kB : ℕ → Sg E → ℕ) (IsA : Γ p → Prop) (lo hi : Γ p → ℤ) (x : PolarisedDeformation.Pt A) : Prop :=
  ∃ (E' : PadicCoeffField p) (h : E ≤ E') (x' : A.R →+* PadicHodge.OE E'), FinPt A x E' x' ∧
    (∀ o : LocalLiftingRing.OE E, ((x' (algebraMap (LocalLiftingRing.OE E) A.R o) : PadicHodge.OE E') : Qp p) = o) ∧
    (∀ i, 1 ≤ i → i ≤ m →
      HasPer (localGaloisComap j k P) (twistedExteriorPower₂ i (fun γ => (ρ (res j γ)).map x') (fun γ => Units.map x'.toMonoidHom (η i (res j γ))))
        (inc h) g (kB i)) ∧
    ∀ δ, IsA δ → PhiModuleTheory.T.IsTauDeRham (localGaloisComap j k P) (mL fun γ => (ρ (res j γ)).map x') δ (lo δ) (hi δ)
def PeriodPointIdeal (k : Fld) (P : Ideal Zb) (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ)
    (g : ℕ) (kB : ℕ → Sg E → ℕ) (IsA : Γ p → Prop) (lo hi : Γ p → ℤ) : Ideal A.R :=
  PolarisedDeformation.van A {x | IsPeriodDeRhamPoint A k P j ρ η g kB IsA lo hi x}
end

variable (p)
def PeriodIdealVanishing : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (k : Fld) (P : Ideal Zb) (j : Qb →+* Qp p)
  (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) (g : ℕ) (kB : ℕ → Sg E → ℕ) (IsA : Γ p → Prop)
  (lo hi : Γ p → ℤ) (f : A.R →ₐ[LocalLiftingRing.OE E] B.R), IsDomain B.R →
  (∀ b : B.R, b ≠ 0 → ∃ y : PolarisedDeformation.Pt B, y b ≠ 0 ∧ IsPeriodDeRhamPoint A k P j ρ η g kB IsA lo hi (y.comp f)) →
  PeriodPointIdeal A k P j ρ η g kB IsA lo hi ≤ RingHom.ker f

def DiagonalTangentBound : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m g c : ℕ) (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (k : Fld) (P : Ideal Zb)
  (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) (r : ℕ) (X : Fin r → A.R) (ϖ : LocalLiftingRing.OE E)
  (IsB : Sg E → Prop) (kB : ℕ → Sg E → ℕ) (IsA : Γ p → Prop) (lo hi : Γ p → ℤ) (x₀ : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E)
  (ρ₀ : Γ p → GL (Fin m) (PadicHodge.OE E)) (η₀ : ℕ → Γ p → (PadicHodge.OE E)ˣ) (wt : Γ p → Fin m → ℤ) (ew : ℕ → Γ p → ℤ)
  (κ : Type) [Fintype κ] (Ds : κ → PolarisedDeformation.Tan A (PeriodPointIdeal A k P j ρ η g kB IsA lo hi) ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp x₀)),
  PadicHodge.Ind j P → FiniteDimensional ℚ k → Big (localGaloisComap j k P) E → (‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ < 1 ∧ ∀ o : LocalLiftingRing.OE E, ‖((o : LocalLiftingRing.OE E) : Qp p)‖ < 1 → ϖ ∣ o) → 1 ≤ c →
  (∀ a ∈ loc k P, ∀ b ∈ loc k P, ρ (a * b) = ρ a * ρ b) → ρ 1 = 1 →
  (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N → ∀ a b,
    (ρ h - 1) a b ∈ IsLocalRing.maximalIdeal A.R ^ K) →
  (∀ h ∈ loc k P, ∀ a b, (ρ h - 1) a b ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c}) →
  (∀ i, ∀ a ∈ loc k P, ∀ b ∈ loc k P, η i (a * b) = η i a * η i b) →
  (∀ i, ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N →
    ((η i h : A.Rˣ) : A.R) - 1 ∈ IsLocalRing.maximalIdeal A.R ^ K) →
  (∀ i h, h ∈ loc k P → ((η i h : A.Rˣ) : A.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c}) →
  (∀ D ∈ PolarisedDeformation.Tan A (PeriodPointIdeal A k P j ρ η g kB IsA lo hi) ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp x₀), (∀ l, D (X l) = 0) →
    ∀ i, ∀ h ∈ loc k P ⊓ Ine P, D ((η i h : A.Rˣ) : A.R) = 0) →
  (∀ γ ∈ localGaloisComap j k P, ∀ a b, (((ρ₀ γ).val a b : PadicHodge.OE E) : Qp p) = x₀ (ρ (res j γ) a b)) →
  (∀ i, ∀ γ ∈ localGaloisComap j k P, ((η₀ i γ : (PadicHodge.OE E)ˣ) : Qp p) = x₀ ((η i (res j γ) : A.Rˣ) : A.R)) →
  DeR (localGaloisComap j k P) (toL ρ₀) →
  (∀ h ∈ localGaloisComap j k P, ∀ a b, (p : PadicHodge.OE E) ∣ ((ρ₀ h).val - 1) a b) → (∀ h ∈ localGaloisComap j k P, (p : ℤ_[p]) ∣ chi h - 1) →
  (∀ δ, PhiModuleTheory.T.DBs (toL ρ₀) δ (wt δ)) → (∀ i δ, PhiModuleTheory.T.DBs (chL (η₀ i)) δ ![ew i δ]) →
  (∀ δ σ, Cmp δ σ → (IsB σ → StrictMono (wt δ)) ∧ (¬ IsB σ → Function.Injective (wt δ))) →
  (∀ δ σ, Cmp δ σ → (IsA δ ↔ ¬ IsB σ)) →
  (∀ i σ, ¬ IsB σ → kB i σ = 0) →
  (∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → IsB σ → (kB i σ : ℤ) = g + partialWeightSum (wt δ) i - ew i δ) →
  (∀ δ, IsA δ → PhiModuleTheory.T.IsTauDeRham (localGaloisComap j k P) (toL ρ₀) δ (lo δ) (hi δ)) →
  (∀ i, 1 ≤ i → i ≤ m → HasPer (localGaloisComap j k P) (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g (kB i)) →
  (∀ i σ, 1 ≤ i → i ≤ m → IsB σ → ¬ HasPer (localGaloisComap j k P) (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i))
    (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g (Function.update (kB i) σ (kB i σ + 1))) →
  (∀ i, 1 ≤ i → i ≤ m → ¬ IsFrobeniusJordanBlock (localGaloisComap j k P) (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) g) →
  (∀ i, 1 ≤ i → i ≤ m → ∀ x x', Per (localGaloisComap j k P) (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g 0 x →
    Per (localGaloisComap j k P) (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g 0 x' →
    ∃ a b : PadicHodge.OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * x l) = fun l => BreuilKisin.aB _ b * x' l) →
  (∀ g' : ℕ, ¬ HasPer (localGaloisComap j k P) (cyclotomicTwist₂ 1 (adR ρ₀)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g' 0) →
  (∀ j' l, (Ds j' : A.R →ₗ[LocalLiftingRing.OE E] Qp p) (X l) = 0) →
  LinearIndependent (Qp p) (fun j' => ((fun h : loc k P => (ρ h).map (Ds j' : A.R →ₗ[LocalLiftingRing.OE E] Qp p)),
    (fun (i : Fin m) (h : loc k P) => (Ds j' : A.R →ₗ[LocalLiftingRing.OE E] Qp p) ((η (i.val + 1) h : A.Rˣ) : A.R)))) →
  Fintype.card κ ≤ m ^ 2 + (localGaloisComap j k P).index * (m * (m - 1) / 2)

def AdicFamilyPadicContinuity : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ι : Type) [Fintype ι] [DecidableEq ι]
  (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι A.R) (ϖ : LocalLiftingRing.OE E) (c : ℕ),
  IsOpen (H : Set (Γ p)) → 1 ≤ c → (‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ < 1 ∧ ∀ o : LocalLiftingRing.OE E, ‖((o : LocalLiftingRing.OE E) : Qp p)‖ < 1 → ϖ ∣ o) →
  V 1 = 1 → (∀ a ∈ H, ∀ b ∈ H, V (a * b) = V a * V b) →
  (∀ K : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ h ∈ H, h ∈ U → ∀ a b,
    (V h - 1) a b ∈ IsLocalRing.maximalIdeal A.R ^ K) →
  (∀ h ∈ H, ∀ a b, (V h - 1) a b ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c}) → Rp H V

end
end PeriodModule
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def HasPerQ {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι (Qp p)) (g : ℕ)
    (k : Γ p → ℕ) : Prop :=
  ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (V' : Γ p → Matrix ι ι (PadicHodge.OE E')),
    Big H E' ∧ Rp H V' ∧ (∀ h ∈ H, (V' h).map (PadicHodge.OE E').val = V h) ∧
    HasPer H V' (AlgHom.id ℤ_[p] (PadicHodge.OE E')) g fun σ => k (Classical.epsilon fun δ => Cmp δ σ)

variable (p)
def PerLim : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p)) (E : PadicCoeffField p)
  [FiniteDimensional ℚ_[p] E] (V : Γ p → Matrix ι ι (PadicHodge.OE E)) (r : ℕ → Γ p → Matrix ι ι (Qp p)) (ε : ℕ → ℝ) (g : ℕ)
  (k : Γ p → ℕ), Big H E → Rp H V →
  (∀ δ δ', (∀ a, (∀ h ∈ H, h a = a) → δ⁻¹ a = δ'⁻¹ a) → k δ = k δ') →
  Filter.Tendsto ε Filter.atTop (nhds 0) →
  (∀ n, ∀ h ∈ H, ∀ a b, ‖r n h a b - ((V h a b : PadicHodge.OE E) : Qp p)‖ ≤ ε n) →
  (∀ n, HasPerQ H (r n) g k) →
  HasPer H V (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g fun σ => k (Classical.epsilon fun δ => Cmp δ σ)

def PerLimE : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p)) (E : PadicCoeffField p)
  [FiniteDimensional ℚ_[p] E] (V : Γ p → Matrix ι ι (PadicHodge.OE E)) (F : ℕ → PadicCoeffField p) [∀ n, FiniteDimensional ℚ_[p] (F n)] (hF : ∀ n, E ≤ F n)
  (r : ∀ n, Γ p → Matrix ι ι (PadicHodge.OE (F n))) (ε : ℕ → ℝ) (g : ℕ) (k : Sg E → ℕ),
  Big H E → Rp H V → (∀ n, Rp H (r n)) →
  Filter.Tendsto ε Filter.atTop (nhds 0) →
  (∀ n, ∀ h ∈ H, ∀ a b, ‖((r n h a b : PadicHodge.OE (F n)) : Qp p) - ((V h a b : PadicHodge.OE E) : Qp p)‖ ≤ ε n) →
  (∀ n, HasPer H (r n) (AlgHom.id ℤ_[p] (PadicHodge.OE (F n))) g fun σ' => k (σ'.comp (IntermediateField.inclusion (hF n)))) →
  HasPer H V (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g k

def W2m : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (m m' i g : ℕ)
  (ρ : Γ p → Matrix (Fin m) (Fin m) (PadicHodge.OE E)) (ρ' : Γ p → Matrix (Fin m') (Fin m') (PadicHodge.OE E))
  (η : Γ p → (PadicHodge.OE E)ˣ) (k : Sg E → ℕ), Big H E → Rp H ρ → Rp H ρ' → Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((η h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E)) →
  ∃ T : Finset ℤ, ∀ j ∉ T, ∀ x, Per H (twistedExteriorPower₂ i (fun h => Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (ρ h) 0 0 (cyclotomicTwist₂ j ρ' h))) η) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g k x →
    ∀ s : Sub (m + m') i, (∃ a ∈ s.1, m ≤ a.val) → x s = 0

def CompleteLocalExpLog : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E), ∃ ex : A.R → A.R,
  (∀ a b, (p : A.R) ^ 2 ∣ a → (p : A.R) ^ 2 ∣ b → ex (a + b) = ex a * ex b) ∧ ex 0 = 1 ∧
  (∀ a, (p : A.R) ^ 2 ∣ a → (p : A.R) ^ 2 ∣ ex a - 1) ∧
  (∀ (K : ℕ) a, a ∈ IsLocalRing.maximalIdeal A.R ^ K → (p : A.R) ^ 2 ∣ a → ex a - 1 ∈ IsLocalRing.maximalIdeal A.R ^ K) ∧
  (∀ (E' : PadicCoeffField p) (x : A.R →+* PadicHodge.OE E') (a : A.R), (p : A.R) ^ 2 ∣ a →
    ∃ s : ℕ → PadicHodge.OE E', Filter.Tendsto (fun n => ((x (ex a) - ∑ l ∈ Finset.range n, s l : PadicHodge.OE E') : Qp p))
      Filter.atTop (nhds 0) ∧ ∀ l, ((s l : PadicHodge.OE E') : Qp p) * (Nat.factorial l : Qp p) = ((x a : PadicHodge.OE E') : Qp p) ^ l) ∧
  (∀ (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p) (x : A.R →ₐ[LocalLiftingRing.OE E] Qp p), (∀ a b, D (a * b) = x a * D b + x b * D a) →
    (∃ C : ℝ, ∀ a, ‖x a‖ ≤ C ∧ ‖D a‖ ≤ C) → ∀ a, (p : A.R) ^ 2 ∣ a → D (ex a) = x (ex a) * D a) ∧
  (∀ u : A.R, (p : A.R) ^ 2 ∣ u - 1 → ∃ a : A.R, (p : A.R) ^ 2 ∣ a ∧ ex a = u)

def CrystallineCharOneEmbedding : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)), IsOpen (H : Set (Γ p)) → Big H E →
  ∃ (E' : PadicCoeffField p) (M : ℕ), E ≤ E' ∧ FiniteDimensional ℚ_[p] E' ∧ 0 < M ∧ ∀ δ₀ : Γ p, ∃ ψ : Γ p → (PadicHodge.OE E')ˣ,
    Crys H (chL ψ) ∧ Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ h : (PadicHodge.OE E')ˣ) : PadicHodge.OE E')) ∧
    (∀ h ∈ H, (p : PadicHodge.OE E') ^ 2 ∣ ((ψ h : (PadicHodge.OE E')ˣ) : PadicHodge.OE E') - 1) ∧
    ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![if (∀ a : Qp p, (∀ h ∈ H, h a = a) → δ a = δ₀ a) then (M : ℤ) else 0]

def WCrisK : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (m g f : ℕ)
  (ρ : Γ p → GL (Fin m) (PadicHodge.OE E)) (η : ℕ → Γ p → (PadicHodge.OE E)ˣ) (A₀ : Matrix (Fin m) (Fin m) (Qp p)) (a : Fin m → Qp p)
  (wt : Γ p → Fin m → ℤ) (ew : ℕ → Γ p → ℤ) (k : ℕ → Sg E → ℕ),
  Big H E → Rp H (fun h => (ρ h).val) → Crys H (toL ρ) → RDx H f → EichlerShimuraIwahori.HasFrobeniusMatrix H (toL ρ) f A₀ →
  A₀.charpoly = ∏ l, (Polynomial.X - Polynomial.C (a l)) → Function.Injective a →
  (∀ i, Crys H (chL (η i)) ∧
    EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (η i)) f (Matrix.scalar (Fin 1) (∏ l : Fin m, if l.val < i then a l else 1))) →
  (∀ δ, Monotone (wt δ) ∧ PhiModuleTheory.T.DBs (toL ρ) δ (wt δ)) → (∀ i δ, PhiModuleTheory.T.DBs (chL (η i)) δ ![ew i δ]) →
  (∀ i δ, 1 ≤ i → i ≤ m → ew i δ ≤ g + partialWeightSum (wt δ) i) →
  (∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → (k i σ : ℤ) ≤ g + partialWeightSum (wt δ) i - ew i δ) →
  ∀ i, 1 ≤ i → i ≤ m → HasPer H (twistedExteriorPower₂ i (fun h => (ρ h).val) (η i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g (k i)

def WCrisK1 : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (m g f i : ℕ)
  (ρ : Γ p → GL (Fin m) (PadicHodge.OE E)) (η : Γ p → (PadicHodge.OE E)ˣ) (A₀ : Matrix (Fin m) (Fin m) (Qp p)) (a : Fin m → Qp p)
  (wt : Γ p → Fin m → ℤ) (ew : Γ p → ℤ) (k : Sg E → ℕ),
  Big H E → Rp H (fun h => (ρ h).val) → Crys H (toL ρ) → RDx H f → EichlerShimuraIwahori.HasFrobeniusMatrix H (toL ρ) f A₀ →
  A₀.charpoly = ∏ l, (Polynomial.X - Polynomial.C (a l)) → Function.Injective a → 1 ≤ i → i ≤ m →
  Crys H (chL η) → EichlerShimuraIwahori.HasFrobeniusMatrix H (chL η) f (Matrix.scalar (Fin 1) (∏ l : Fin m, if l.val < i then a l else 1)) →
  (∀ δ, Monotone (wt δ) ∧ PhiModuleTheory.T.DBs (toL ρ) δ (wt δ)) → (∀ δ, PhiModuleTheory.T.DBs (chL η) δ ![ew δ]) →
  (∀ δ, ew δ ≤ g + partialWeightSum (wt δ) i) → (∀ δ σ, Cmp δ σ → (k σ : ℤ) ≤ g + partialWeightSum (wt δ) i - ew δ) →
  HasPer H (twistedExteriorPower₂ i (fun h => (ρ h).val) η) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g k

def PeriodOrderBoundNearDiagonal : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m g c : ℕ) (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (k : Fld) (P : Ideal Zb)
  (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) (ϖ : LocalLiftingRing.OE E)
  (IsB : Sg E → Prop) (kB : ℕ → Sg E → ℕ) (x₀ : A.R →+* PadicHodge.OE E),
  PadicHodge.Ind j P → FiniteDimensional ℚ k → Big (localGaloisComap j k P) E → 1 ≤ c →
  (‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ < 1 ∧ ∀ o : LocalLiftingRing.OE E, ‖((o : LocalLiftingRing.OE E) : Qp p)‖ < 1 → ϖ ∣ o) →
  (∀ o : LocalLiftingRing.OE E, ((x₀ (algebraMap (LocalLiftingRing.OE E) A.R o) : PadicHodge.OE E) : Qp p) = o) →
  (∀ a ∈ loc k P, ∀ b ∈ loc k P, ρ (a * b) = ρ a * ρ b) → ρ 1 = 1 →
  (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N → ∀ a b,
    (ρ h - 1) a b ∈ IsLocalRing.maximalIdeal A.R ^ K) →
  (∀ h ∈ loc k P, ∀ a b, (ρ h - 1) a b ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c}) →
  (∀ i, ∀ a ∈ loc k P, ∀ b ∈ loc k P, η i (a * b) = η i a * η i b) →
  (∀ i, ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N →
    ((η i h : A.Rˣ) : A.R) - 1 ∈ IsLocalRing.maximalIdeal A.R ^ K) →
  (∀ i h, h ∈ loc k P → ((η i h : A.Rˣ) : A.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c}) →
  (∀ i σ, 1 ≤ i → i ≤ m → IsB σ → ¬ HasPer (localGaloisComap j k P)
    (twistedExteriorPower₂ i (fun γ => (ρ (res j γ)).map x₀) (fun γ => Units.map x₀.toMonoidHom (η i (res j γ))))
    (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g (Function.update (kB i) σ (kB i σ + 1))) →
  ∃ s : A.R, x₀ s ≠ 0 ∧ ∀ (E' : PadicCoeffField p) (h : E ≤ E') (x : A.R →+* PadicHodge.OE E'), FiniteDimensional ℚ_[p] E' →
    (∀ o : LocalLiftingRing.OE E, ((x (algebraMap (LocalLiftingRing.OE E) A.R o) : PadicHodge.OE E') : Qp p) = o) → x s ≠ 0 →
    ∀ i σ, 1 ≤ i → i ≤ m → IsB σ → ¬ HasPer (localGaloisComap j k P)
      (twistedExteriorPower₂ i (fun γ => (ρ (res j γ)).map x) (fun γ => Units.map x.toMonoidHom (η i (res j γ))))
      (inc h) g (Function.update (kB i) σ (kB i σ + 1))

def IsTwistedInvariantPeriod {E : PadicCoeffField p} (H : Subgroup (Γ p)) (ψ : Γ p → (PadicHodge.OE E)ˣ) (g : ℕ) (z : BmaxPlusWithCoefficients p (PadicHodge.OE E)) : Prop :=
  ∀ h ∈ H, BreuilKisin.aB _ ((ψ h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) * BreuilKisin.gB _ h z = PadicHodge.W.zB p _ (chi h) ^ g * z

def PerChr : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f g : ℕ) (ψ : Γ p → (PadicHodge.OE E)ˣ)
  (β : Qp p) (w : Γ p → ℤ), Big H E → IsOpen (H : Set (Γ p)) → RDx H f → Crys H (chL ψ) →
  EichlerShimuraIwahori.HasFrobeniusMatrix H (chL ψ) f (Matrix.scalar (Fin 1) β) → (∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![w δ]) →
  (β ≠ 1 → ∀ z, IsTwistedInvariantPeriod p H ψ g z → BreuilKisin.fB _ z = (p : BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ g * z → z = 0) ∧
  (β = 1 → ∀ z, IsTwistedInvariantPeriod p H ψ g z → (BreuilKisin.fB (p := p) (PadicHodge.OE E))^[f] z = (p : BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ (f * g) * z) ∧
  (∀ z z', IsTwistedInvariantPeriod p H ψ g z → IsTwistedInvariantPeriod p H ψ g z' → BreuilKisin.fB _ z = (p : BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ g * z →
    BreuilKisin.fB _ z' = (p : BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ g * z' → ∃ a b : PadicHodge.OE E, (a ≠ 0 ∨ b ≠ 0) ∧ BreuilKisin.aB _ a * z = BreuilKisin.aB _ b * z') ∧
  (∀ z, z ≠ 0 → IsTwistedInvariantPeriod p H ψ g z → BreuilKisin.fB _ z = (p : BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ g * z → ∀ δ σ, Cmp δ σ → 0 ≤ (g : ℤ) + w δ ∧
    xiD p (PadicHodge.OE E) ^ ((g : ℤ) + w δ).toNat ∣ xD (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (eS E σ) * iota p _ z ∧
    ¬ xiD p (PadicHodge.OE E) ^ (((g : ℤ) + w δ).toNat + 1) ∣ xD (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (eS E σ) * iota p _ z) ∧
  (β = 1 → (∀ δ, 0 ≤ (g : ℤ) + w δ) → ∃ z, z ≠ 0 ∧ IsTwistedInvariantPeriod p H ψ g z ∧ BreuilKisin.fB _ z = (p : BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ g * z)

end
end PeriodModule
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def BasePointHypotheses {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (m g : ℕ) (IsB : Sg E → Prop)
    (kB : ℕ → Sg E → ℕ) (IsA : Γ p → Prop) (lo hi : Γ p → ℤ) (ρ₀ : Γ p → GL (Fin m) (PadicHodge.OE E)) (η₀ : ℕ → Γ p → (PadicHodge.OE E)ˣ) (wt : Γ p → Fin m → ℤ)
    (ew : ℕ → Γ p → ℤ) : Prop :=
  DeR H (toL ρ₀) ∧
  (∀ h ∈ H, ∀ a b, (p : PadicHodge.OE E) ∣ ((ρ₀ h).val - 1) a b) ∧ (∀ h ∈ H, (p : ℤ_[p]) ∣ chi h - 1) ∧
  (∀ δ, PhiModuleTheory.T.DBs (toL ρ₀) δ (wt δ)) ∧ (∀ i δ, PhiModuleTheory.T.DBs (chL (η₀ i)) δ ![ew i δ]) ∧
  (∀ δ σ, Cmp δ σ → (IsB σ → StrictMono (wt δ)) ∧ (¬ IsB σ → Function.Injective (wt δ))) ∧
  (∀ δ σ, Cmp δ σ → (IsA δ ↔ ¬ IsB σ)) ∧ (∀ δ, IsA δ → PhiModuleTheory.T.IsTauDeRham H (toL ρ₀) δ (lo δ) (hi δ)) ∧
  (∀ i σ, ¬ IsB σ → kB i σ = 0) ∧
  (∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → IsB σ → (kB i σ : ℤ) = g + partialWeightSum (wt δ) i - ew i δ) ∧
  (∀ i, 1 ≤ i → i ≤ m → HasPer H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g (kB i)) ∧
  (∀ i σ, 1 ≤ i → i ≤ m → IsB σ → ¬ HasPer H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i))
    (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g (Function.update (kB i) σ (kB i σ + 1))) ∧
  (∀ i, 1 ≤ i → i ≤ m → ¬ IsFrobeniusJordanBlock H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) g) ∧
  (∀ i, 1 ≤ i → i ≤ m → ∀ x x', Per H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g 0 x →
    Per H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g 0 x' →
    ∃ a b : PadicHodge.OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * x l) = fun l => BreuilKisin.aB _ b * x' l) ∧
  ∀ g' : ℕ, ¬ HasPer H (cyclotomicTwist₂ 1 (adR ρ₀)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g' 0

variable (p)
def DiagonalPointIsBasePoint : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (m g f : ℕ) (IsB : Sg E → Prop)
  (kB : ℕ → Sg E → ℕ) (IsA : Γ p → Prop) (lo hi : Γ p → ℤ) (χ : Fin m → Γ p → (PadicHodge.OE E)ˣ) (α : Fin m → Qp p) (η : ℕ → Γ p → (PadicHodge.OE E)ˣ)
  (wt : Γ p → Fin m → ℤ) (ew : ℕ → Γ p → ℤ),
  Big H E → IsOpen (H : Set (Γ p)) → RDx H f →
  (∀ l, Rp H (fun h => (dgG χ h).val) ∧ Crys H (chL (χ l)) ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (χ l)) f (Matrix.scalar (Fin 1) (α l)) ∧
    ∀ δ, PhiModuleTheory.T.DBs (chL (χ l)) δ ![wt δ l]) →
  (∀ i, Crys H (chL (η i)) ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (η i)) f (Matrix.scalar (Fin 1) (∏ l : Fin m, if l.val < i then α l else 1)) ∧
    ∀ δ, PhiModuleTheory.T.DBs (chL (η i)) δ ![ew i δ]) →
  (∀ s t : Finset (Fin m), s.card = t.card → ∏ l ∈ s, α l = ∏ l ∈ t, α l → s = t) →
  (∀ a b, α a ≠ (p : Qp p) ^ f * α b) →
  (∀ h ∈ H, ∀ l, (p : PadicHodge.OE E) ∣ ((χ l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) → (∀ h ∈ H, (p : ℤ_[p]) ∣ chi h - 1) →
  (∀ δ σ, Cmp δ σ → (IsB σ → StrictMono (wt δ)) ∧ (¬ IsB σ → Function.Injective (wt δ))) →
  (∀ δ σ, Cmp δ σ → (IsA δ ↔ ¬ IsB σ)) → (∀ δ, IsA δ → ∀ l, lo δ ≤ wt δ l ∧ wt δ l ≤ hi δ) →
  (∀ i σ, ¬ IsB σ → kB i σ = 0) →
  (∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → IsB σ → (kB i σ : ℤ) = g + partialWeightSum (wt δ) i - ew i δ) →
  (∀ i δ, 1 ≤ i → i ≤ m → ew i δ ≤ g + partialWeightSum (wt δ) i) →
  BasePointHypotheses H m g IsB kB IsA lo hi (dgG χ) η wt ew

def EtaFam : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (Gp : Type) [Group Gp] (D : Subgroup Gp)
  (θ : Gp → (LocalLiftingRing.OE E)ˣ) (X : A.R), (∀ a ∈ D, ∀ b ∈ D, θ (a * b) = θ a * θ b) →
  (∀ h ∈ D, (p : LocalLiftingRing.OE E) ^ 2 ∣ ((θ h : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) - 1) →
  ∃ θX : Gp → A.Rˣ, (∀ a ∈ D, ∀ b ∈ D, θX (a * b) = θX a * θX b) ∧
    (∀ h ∈ D, (p : A.R) ^ 2 ∣ ((θX h : A.Rˣ) : A.R) - 1) ∧
    (∀ (K : ℕ) (h : Gp), h ∈ D → (p : LocalLiftingRing.OE E) ^ K ∣ ((θ h : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) - 1 →
      (p : A.R) ^ K ∣ ((θX h : A.Rˣ) : A.R) - 1) ∧
    (∀ (E' : PadicCoeffField p) (x : A.R →+* PadicHodge.OE E') (n : ℕ), (∀ o : LocalLiftingRing.OE E, ((x (algebraMap (LocalLiftingRing.OE E) A.R o) : PadicHodge.OE E') : Qp p) = o) →
      x X = n → ∀ h ∈ D, ((x ((θX h : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) = (((θ h : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) : Qp p) ^ n) ∧
    ∀ (Dv : A.R →ₗ[LocalLiftingRing.OE E] Qp p) (x : A.R →ₐ[LocalLiftingRing.OE E] Qp p), (∀ a b, Dv (a * b) = x a * Dv b + x b * Dv a) →
      (∃ C : ℝ, ∀ a, ‖x a‖ ≤ C ∧ ‖Dv a‖ ≤ C) → Dv X = 0 → ∀ h ∈ D, Dv ((θX h : A.Rˣ) : A.R) = 0

def StepLoc : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m g c : ℕ) (ι₀ : Type) [Fintype ι₀] (Rs : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)
  (k : Fld) (P : ι₀ → Ideal Zb) (j : ι₀ → Qb →+* Qp p) (ρ : ι₀ → G → Matrix (Fin m) (Fin m) Rs.R)
  (η : ι₀ → ℕ → G → Rs.Rˣ) (r : ℕ) (σ : Fin r → Rs.R) (ϖ : LocalLiftingRing.OE E) (IsB : ι₀ → Sg E → Prop) (kB : ι₀ → ℕ → Sg E → ℕ) (IsA : ι₀ → Γ p → Prop)
  (lo hi : ι₀ → Γ p → ℤ)
  (d : Fin 2 → (Rs.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E)) (ρ₀ : Fin 2 → ι₀ → Γ p → GL (Fin m) (PadicHodge.OE E))
  (η₀ : Fin 2 → ι₀ → ℕ → Γ p → (PadicHodge.OE E)ˣ) (wt : Fin 2 → ι₀ → Γ p → Fin m → ℤ) (ew : Fin 2 → ι₀ → ℕ → Γ p → ℤ),
  FiniteDimensional ℚ k → (∀ i, PadicHodge.Ind (j i) (P i)) → (∀ i, Big (localGaloisComap (j i) k (P i)) E) → 1 ≤ c →
  (‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ < 1 ∧ ∀ o : LocalLiftingRing.OE E, ‖((o : LocalLiftingRing.OE E) : Qp p)‖ < 1 → ϖ ∣ o) →
  (∀ i, ∀ a ∈ loc k (P i), ∀ b ∈ loc k (P i), ρ i (a * b) = ρ i a * ρ i b) → (∀ i, ρ i 1 = 1) →
  (∀ i, ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k (P i), h ∈ Gal N → ∀ a b,
    (ρ i h - 1) a b ∈ IsLocalRing.maximalIdeal Rs.R ^ K) →
  (∀ i, ∀ h ∈ loc k (P i), ∀ a b, (ρ i h - 1) a b ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) Rs.R ϖ ^ c}) →
  (∀ i l, ∀ a ∈ loc k (P i), ∀ b ∈ loc k (P i), η i l (a * b) = η i l a * η i l b) →
  (∀ i l, ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k (P i), h ∈ Gal N →
    ((η i l h : Rs.Rˣ) : Rs.R) - 1 ∈ IsLocalRing.maximalIdeal Rs.R ^ K) →
  (∀ i l h, h ∈ loc k (P i) → ((η i l h : Rs.Rˣ) : Rs.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) Rs.R ϖ ^ c}) →
  (∀ s (D : Rs.R →ₗ[LocalLiftingRing.OE E] Qp p), (∀ a b, D (a * b) = (d s a : Qp p) * D b + (d s b : Qp p) * D a) → (∀ l, D (σ l) = 0) →
    ∀ i l, ∀ h ∈ loc k (P i) ⊓ Ine (P i), D ((η i l h : Rs.Rˣ) : Rs.R) = 0) →
  (∀ s (D : Rs.R →ₗ[LocalLiftingRing.OE E] Qp p), (∀ a b, D (a * b) = (d s a : Qp p) * D b + (d s b : Qp p) * D a) →
    (∀ i, ∀ h ∈ loc k (P i), ∀ a b, D (ρ i h a b) = 0) → (∀ l, D (σ l) = 0) →
    (∀ i l, 1 ≤ l → l ≤ m → ∀ h ∈ loc k (P i), D ((η i l h : Rs.Rˣ) : Rs.R) = 0) → D = 0) →
  (∀ s i, ∀ γ ∈ localGaloisComap (j i) k (P i), ∀ a b, (((ρ₀ s i γ).val a b : PadicHodge.OE E) : Qp p) = d s (ρ i (res (j i) γ) a b)) →
  (∀ s i l, ∀ γ ∈ localGaloisComap (j i) k (P i), (((η₀ s i l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
    d s ((η i l (res (j i) γ) : Rs.Rˣ) : Rs.R)) →
  (∀ s i, BasePointHypotheses (localGaloisComap (j i) k (P i)) m g (IsB i) (kB i) (IsA i) (lo i) (hi i) (ρ₀ s i) (η₀ s i) (wt s i) (ew s i)) →
  ∃ J₁ : Ideal Rs.R,
    (∀ s, FramedDeformation.TanLe J₁ (Fintype.card ι₀ * m ^ 2 + (∑ i, (localGaloisComap (j i) k (P i)).index * (m * (m - 1) / 2)) + r) (d s)) ∧
    (∀ s, FramedDeformation.TanLe (J₁ ⊔ Ideal.span (Set.range fun l => σ l - algebraMap (LocalLiftingRing.OE E) Rs.R (d s (σ l))))
      (Fintype.card ι₀ * m ^ 2 + ∑ i, (localGaloisComap (j i) k (P i)).index * (m * (m - 1) / 2)) (d s)) ∧
    ∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (f : Rs.R →ₐ[LocalLiftingRing.OE E] B.R), IsDomain B.R →
      (∀ b : B.R, b ≠ 0 → ∃ y : PolarisedDeformation.Pt B, y b ≠ 0 ∧ ∀ i, IsPeriodDeRhamPoint Rs k (P i) (j i) (ρ i) (η i) g (kB i) (IsA i) (lo i) (hi i) (y.comp f)) →
      J₁ ≤ RingHom.ker f

end
end PeriodModule
end
section

open PadicHodge Polynomial Filter Topology

namespace PeriodModule
namespace PrincipalUnitRoots
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem nat_le (n : ℕ) : ‖(n : Qp p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (Qp p) n

theorem norm_p_pos₃ : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem norm_p_lt_one₃ : ‖(p : Qp p)‖ < 1 := by
  rw [norm_natCast_padicAlgClosure, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem nrm_le {c : Qp p} (hc : ‖c - 1‖ ≤ 1) : ‖c‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (c - 1) 1
  rw [sub_add_cancel, norm_one] at this
  exact this.trans (max_le hc le_rfl)

theorem nrm_eq {c : Qp p} (hc : ‖c - 1‖ < 1) : ‖c‖ = 1 := by
  have h1 := IsUltrametricDist.norm_add_le_max (c - 1) 1
  rw [sub_add_cancel, norm_one] at h1
  have h2 := IsUltrametricDist.norm_add_le_max (-(c - 1)) c
  rw [show -(c - 1) + c = 1 by ring, norm_one, norm_neg] at h2
  refine le_antisymm (h1.trans (max_le hc.le le_rfl)) ?_
  rcases le_max_iff.1 h2 with h | h
  · exact absurd h (not_le.2 hc)
  · exact h

theorem norm_pow_p_sub_one_le {c : Qp p} (hc : ‖c - 1‖ ≤ 1) :
    ‖c ^ p - 1‖ ≤ max (‖(p : Qp p)‖ * ‖c - 1‖) (‖c - 1‖ ^ p) := by
  have e := add_pow_prime_eq (Fact.out : p.Prime) (c - 1) 1
  rw [sub_add_cancel, one_pow] at e
  rw [e, show (c - 1) ^ p + 1 + (p : Qp p) * (c - 1) * 1 * ∑ k ∈ Finset.Ioo 0 p, (c - 1) ^ (k - 1) * 1 ^ (p - k - 1) *
      ((p.choose k / p : ℕ) : Qp p) - 1 = (c - 1) ^ p + (p : Qp p) * (c - 1) * ∑ k ∈ Finset.Ioo 0 p,
      (c - 1) ^ (k - 1) * 1 ^ (p - k - 1) * ((p.choose k / p : ℕ) : Qp p) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_pow]; exact le_max_right _ _
  · refine le_trans ?_ (le_max_left _ _)
    rw [norm_mul, norm_mul]
    refine mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
    rw [norm_mul, norm_mul, norm_pow, one_pow, norm_one, mul_one]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hc) (norm_nonneg _) (nat_le _)

end
end PrincipalUnitRoots
end PeriodModule

namespace PeriodModule
namespace PrincipalUnitRoots
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_pow_p_pow_sub_one_le {c : Qp p} (hc : ‖c - 1‖ ≤ 1) (k : ℕ) :
    ‖c ^ p ^ k - 1‖ ≤ max ‖(p : Qp p)‖ (‖c - 1‖ ^ (p - 1)) ^ k * ‖c - 1‖ := by
  set ρ := max ‖(p : Qp p)‖ (‖c - 1‖ ^ (p - 1))
  have ρ0 : 0 ≤ ρ := le_max_of_le_left (norm_nonneg _)
  have ρ1 : ρ ≤ 1 := max_le norm_p_lt_one₃.le (pow_le_one₀ (norm_nonneg _) hc)
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : ‖c ^ p ^ k - 1‖ ≤ ‖c - 1‖ :=
      ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ρ0 ρ1))
    rw [pow_succ, pow_mul]
    refine (norm_pow_p_sub_one_le (hk.trans hc)).trans (max_le ?_ ?_)
    · rw [pow_succ', mul_assoc]
      exact mul_le_mul (le_max_left _ _) ih (norm_nonneg _) ρ0
    · have p1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le
      calc ‖c ^ p ^ k - 1‖ ^ p = ‖c ^ p ^ k - 1‖ ^ (p - 1) * ‖c ^ p ^ k - 1‖ := by rw [← pow_succ, p1]
        _ ≤ ρ * (ρ ^ k * ‖c - 1‖) :=
          mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hk _).trans (le_max_right _ _)) ih (norm_nonneg _) ρ0
        _ = ρ ^ (k + 1) * ‖c - 1‖ := by ring

theorem norm_pow_p_pow_sub_one_le_of_le_norm_p {c : Qp p} (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖) (k : ℕ) :
    ‖c ^ p ^ k - 1‖ ≤ ‖(p : Qp p)‖ ^ k * ‖c - 1‖ := by
  have e : max ‖(p : Qp p)‖ (‖c - 1‖ ^ (p - 1)) = ‖(p : Qp p)‖ := by
    refine max_eq_left ((pow_le_pow_left₀ (norm_nonneg _) hc _).trans ?_)
    have := pow_le_pow_of_le_one (norm_nonneg _) (norm_p_lt_one₃ (p := p)).le
      (Nat.le_sub_of_add_le (Fact.out : p.Prime).two_le : 1 ≤ p - 1)
    simpa using this
  rw [← e]; exact norm_pow_p_pow_sub_one_le (hc.trans norm_p_lt_one₃.le) k

theorem eventually_norm_pow_p_pow_sub_one_le {c : Qp p} (hc : ‖c - 1‖ < 1) (N : ℕ) : ∃ k₀, ∀ k ≥ k₀, ‖c ^ p ^ k - 1‖ ≤ ‖(p : Qp p)‖ ^ N := by
  set ρ := max ‖(p : Qp p)‖ (‖c - 1‖ ^ (p - 1))
  have ρ0 : 0 ≤ ρ := le_max_of_le_left (norm_nonneg _)
  have ρ1 : ρ < 1 := max_lt (norm_p_lt_one₃ (p := p)) (pow_lt_one₀ (norm_nonneg _) hc
    (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt))
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_p_pos₃ (p := p)) N) ρ1
  refine ⟨k₀, fun k hk => (norm_pow_p_pow_sub_one_le hc.le k).trans ?_⟩
  exact (mul_le_of_le_one_right (pow_nonneg ρ0 _) hc.le).trans
    ((pow_le_pow_of_le_one ρ0 ρ1.le hk).trans hk₀.le)

theorem zpow_near {c : Qp p} (hc : ‖c - 1‖ < 1) (s : ℤ) : ‖c ^ s - 1‖ ≤ ‖c - 1‖ := by
  have h1 := nrm_eq hc
  rcases Int.eq_nat_or_neg s with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]; exact IntegralUnitCharacter.nrm_pow h1.le n
  · rw [zpow_neg, zpow_natCast, IntegralUnitCharacter.nrm_inv (by rw [norm_pow, h1, one_pow])]
    exact IntegralUnitCharacter.nrm_pow h1.le n

theorem mul_near {a b : Qp p} {r : ℝ} (ha : ‖a - 1‖ ≤ r) (hb : ‖b - 1‖ ≤ r) (hr : r < 1) : ‖a * b - 1‖ ≤ r := by
  have h1 : ‖a‖ ≤ 1 := nrm_le (ha.trans hr.le)
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ha)
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hb

theorem prod_near {ι : Type} (s : Finset ι) (a : ι → Qp p) {r : ℝ} (h : ∀ i ∈ s, ‖a i - 1‖ ≤ r) (r0 : 0 ≤ r)
    (hr : r < 1) : ‖∏ i ∈ s, a i - 1‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using r0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mul_near (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hr

theorem norm_mprod (s : Multiset (Qp p)) : ‖s.prod‖ = (s.map (‖·‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

theorem pow_card_le (s : Multiset ℝ) {a : ℝ} (a0 : 0 ≤ a) (h : ∀ z ∈ s, a ≤ z) : a ^ Multiset.card s ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ']
    exact mul_le_mul (h z (Multiset.mem_cons_self _ _)) (ih fun w hw => h w (Multiset.mem_cons_of_mem hw))
      (pow_nonneg a0 _) (a0.trans (h z (Multiset.mem_cons_self _ _)))

theorem root_near (c : Qp p) {m : ℕ} (hm : 0 < m) : ∃ y : Qp p, y ^ m = c ∧ ‖y - 1‖ ^ m ≤ ‖c - 1‖ := by
  set P : (Qp p)[X] := X ^ m - C c
  have hs : P.Splits := IsAlgClosed.splits P
  have hmon : P.Monic := monic_X_pow_sub_C c hm.ne'
  have hcard : Multiset.card P.roots = m := by
    rw [← hs.natDegree_eq_card_roots, natDegree_X_pow_sub_C]
  have hne : P.roots ≠ 0 := fun h => by rw [h, Multiset.card_zero] at hcard; omega
  obtain ⟨y, hy, hmin⟩ := Multiset.exists_min_image (fun z => ‖1 - z‖) hne
  have hroot : y ^ m = c := by
    have := (mem_roots hmon.ne_zero).1 hy
    simpa [P, sub_eq_zero] using this
  refine ⟨y, hroot, ?_⟩
  have ev := hs.eval_eq_prod_roots_of_monic hmon 1
  have e1 : P.eval 1 = 1 - c := by simp [P]
  rw [e1] at ev
  rw [norm_sub_rev, norm_sub_rev c, ev, norm_mprod, Multiset.map_map, ← hcard]
  have h := pow_card_le (P.roots.map fun w => ‖1 - w‖) (norm_nonneg (1 - y)) fun z hz => by
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    exact hmin w hw
  rw [Multiset.card_map] at h
  exact h.trans_eq rfl

end
end PrincipalUnitRoots
end PeriodModule
end
section

open PadicHodge Filter Topology

namespace PeriodModule
namespace PadicExponentPower
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots

theorem cong_near {c : Qp p} (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖) {n a b : ℕ} (h : a ≡ b [MOD p ^ n]) :
    ‖c ^ a - c ^ b‖ ≤ ‖(p : Qp p)‖ ^ n := by
  wlog hab : b ≤ a generalizing a b
  · rw [norm_sub_rev]; exact this h.symm (le_of_not_ge hab)
  obtain ⟨m, hm⟩ : p ^ n ∣ a - b := (Nat.modEq_iff_dvd' hab).1 h.symm
  have ha : a = b + p ^ n * m := by omega
  have c1 : ‖c‖ = 1 := nrm_eq (hc.trans_lt norm_p_lt_one₃)
  rw [ha, pow_add, pow_mul, show c ^ b * (c ^ p ^ n) ^ m - c ^ b = c ^ b * ((c ^ p ^ n) ^ m - 1) by ring, norm_mul,
    norm_pow, c1, one_pow, one_mul]
  refine (IntegralUnitCharacter.nrm_pow (by rw [norm_pow, c1, one_pow]) m).trans ((norm_pow_p_pow_sub_one_le_of_le_norm_p hc n).trans ?_)
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hc.trans norm_p_lt_one₃.le)

theorem zmod_cong {n a b : ℕ} (h : PadicInt.toZModPow n (a : ℤ_[p]) = PadicInt.toZModPow n (b : ℤ_[p])) :
    a ≡ b [MOD p ^ n] := by
  rw [map_natCast, map_natCast] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h

theorem appr_zmod (z : ℤ_[p]) {n m : ℕ} (h : n ≤ m) :
    PadicInt.toZModPow n ((z.appr m : ℕ) : ℤ_[p]) = PadicInt.toZModPow n z := by
  have h1 : z - (z.appr m : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} :=
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h) (PadicInt.appr_spec m z)
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at h1
  exact h1.symm

theorem near_of {c : Qp p} (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖) {z : ℤ_[p]} {n a b : ℕ}
    (ha : PadicInt.toZModPow n (a : ℤ_[p]) = PadicInt.toZModPow n z)
    (hb : PadicInt.toZModPow n (b : ℤ_[p]) = PadicInt.toZModPow n z) : ‖c ^ a - c ^ b‖ ≤ ‖(p : Qp p)‖ ^ n :=
  cong_near hc (zmod_cong (ha.trans hb.symm))

theorem adj_complete (c : Qp p) :
    IsComplete ((IntermediateField.adjoin ℚ_[p] {c} : IntermediateField ℚ_[p] (Qp p)) : Set (Qp p)) := by
  have := IntermediateField.adjoin.finiteDimensional (K := ℚ_[p]) (Algebra.IsIntegral.isIntegral c)
  exact Submodule.complete_of_finiteDimensional (IntermediateField.adjoin ℚ_[p] {c}).toSubalgebra.toSubmodule

theorem exists_padicPower_approx {c : Qp p} (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖) (z : ℤ_[p]) :
    ∃ v ∈ IntermediateField.adjoin ℚ_[p] {c}, ∀ (n a : ℕ),
      PadicInt.toZModPow n (a : ℤ_[p]) = PadicInt.toZModPow n z → ‖v - c ^ a‖ ≤ ‖(p : Qp p)‖ ^ n := by
  set u : ℕ → Qp p := fun n => c ^ z.appr n
  have mem : ∀ n, u n ∈ ((IntermediateField.adjoin ℚ_[p] {c} : IntermediateField ℚ_[p] (Qp p)) : Set (Qp p)) :=
    fun n => pow_mem (IntermediateField.subset_adjoin ℚ_[p] {c} rfl) _
  have cau : CauchySeq u := by
    refine cauchySeq_of_le_tendsto_0 (fun N => ‖(p : Qp p)‖ ^ N) (fun n m N hn hm => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt_one₃)
    rw [dist_eq_norm]
    exact near_of hc (appr_zmod z hn) (appr_zmod z hm)
  obtain ⟨v, hv, lim⟩ := cauchySeq_tendsto_of_isComplete (adj_complete c) mem cau
  refine ⟨v, hv, fun n a ha => ?_⟩
  have t : Tendsto (fun m => ‖u m - c ^ a‖) atTop (𝓝 ‖v - c ^ a‖) :=
    (lim.sub tendsto_const_nhds).norm
  refine le_of_tendsto t (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
  exact near_of hc (appr_zmod z hm) ha

def padicPower (c : Qp p) (z : ℤ_[p]) : Qp p :=
  if hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖ then Classical.choose (exists_padicPower_approx hc z) else 1

section
variable {c : Qp p} (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖)
include hc

theorem padicPower_mem_adjoin (z : ℤ_[p]) : padicPower c z ∈ IntermediateField.adjoin ℚ_[p] {c} := by
  rw [padicPower, dif_pos hc]; exact (Classical.choose_spec (exists_padicPower_approx hc z)).1

theorem norm_padicPower_sub_pow_le (z : ℤ_[p]) {n a : ℕ} (ha : PadicInt.toZModPow n (a : ℤ_[p]) = PadicInt.toZModPow n z) :
    ‖padicPower c z - c ^ a‖ ≤ ‖(p : Qp p)‖ ^ n := by
  rw [padicPower, dif_pos hc]; exact (Classical.choose_spec (exists_padicPower_approx hc z)).2 n a ha

omit hc in
theorem eq_of_near {v w : Qp p} (h : ∀ n, ∃ a : ℕ, ‖v - c ^ a‖ ≤ ‖(p : Qp p)‖ ^ n ∧ ‖w - c ^ a‖ ≤ ‖(p : Qp p)‖ ^ n) :
    v = w := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt_one₃ (p := p))) fun n => ?_))
  obtain ⟨a, h1, h2⟩ := h n
  rw [show v - w = (v - c ^ a) + -(w - c ^ a) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rw [norm_neg]; exact h2))

theorem norm_padicPower_le_one (z : ℤ_[p]) : ‖padicPower c z‖ ≤ 1 := by
  have h := norm_padicPower_sub_pow_le hc z (appr_zmod z (le_refl 0))
  rw [pow_zero] at h
  have c1 : ‖c ^ z.appr 0‖ = 1 := by rw [norm_pow, nrm_eq (hc.trans_lt norm_p_lt_one₃), one_pow]
  have := IsUltrametricDist.norm_add_le_max (padicPower c z - c ^ z.appr 0) (c ^ z.appr 0)
  rw [sub_add_cancel, c1] at this
  exact this.trans (max_le h le_rfl)

end
end
end PadicExponentPower
end PeriodModule

namespace PeriodModule
namespace PadicExponentPower
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots

section
variable {c : Qp p} (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖)
include hc

theorem padicPower_natCast (m : ℕ) : padicPower c (m : ℤ_[p]) = c ^ m := by
  refine eq_of_near (c := c) fun n => ⟨m, ?_, by simp⟩
  exact norm_padicPower_sub_pow_le hc _ rfl

theorem padicPower_zero : padicPower c 0 = 1 := by
  simpa using padicPower_natCast hc 0

theorem padicPower_add (x y : ℤ_[p]) : padicPower c (x + y) = padicPower c x * padicPower c y := by
  refine eq_of_near (c := c) fun n => ⟨x.appr n + y.appr n, ?_, ?_⟩
  · refine norm_padicPower_sub_pow_le hc _ ?_
    rw [Nat.cast_add, map_add, map_add, appr_zmod x le_rfl, appr_zmod y le_rfl]
  · have hx := norm_padicPower_sub_pow_le hc x (appr_zmod x (le_refl n))
    have hy := norm_padicPower_sub_pow_le hc y (appr_zmod y (le_refl n))
    have c1 : ‖c ^ x.appr n‖ = 1 := by rw [norm_pow, nrm_eq (hc.trans_lt norm_p_lt_one₃), one_pow]
    rw [pow_add, show padicPower c x * padicPower c y - c ^ x.appr n * c ^ y.appr n =
      padicPower c x * (padicPower c y - c ^ y.appr n) + (padicPower c x - c ^ x.appr n) * c ^ y.appr n by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_padicPower_le_one hc x)).trans hy
    · rw [norm_mul, norm_pow, nrm_eq (hc.trans_lt norm_p_lt_one₃), one_pow, mul_one]; exact hx

theorem padicPower_neg (x : ℤ_[p]) : padicPower c (-x) = (padicPower c x)⁻¹ := by
  have := padicPower_add hc x (-x)
  rw [add_neg_cancel, padicPower_zero hc] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

theorem norm_zpwr_sub_one_le {z : ℤ_[p]} {n : ℕ} (hz : PadicInt.toZModPow n z = 0) : ‖padicPower c z - 1‖ ≤ ‖(p : Qp p)‖ ^ n := by
  have := norm_padicPower_sub_pow_le hc z (a := 0) (by rw [Nat.cast_zero, map_zero, hz])
  simpa using this

theorem norm_padicPower_sub_one_le (z : ℤ_[p]) : ‖padicPower c z - 1‖ ≤ ‖c - 1‖ := by
  have t : Tendsto (fun n => max (‖(p : Qp p)‖ ^ n) ‖c - 1‖) atTop (𝓝 (max 0 ‖c - 1‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt_one₃ (p := p))).max tendsto_const_nhds
  rw [max_eq_right (norm_nonneg _)] at t
  refine ge_of_tendsto' t fun n => ?_
  have h1 := norm_padicPower_sub_pow_le hc z (appr_zmod z (le_refl n))
  have h2 := IntegralUnitCharacter.nrm_pow (nrm_le (hc.trans norm_p_lt_one₃.le)) (z.appr n)
  rw [show padicPower c z - 1 = (padicPower c z - c ^ z.appr n) + (c ^ z.appr n - 1) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h1 h2)

theorem norm_padicPower (z : ℤ_[p]) : ‖padicPower c z‖ = 1 :=
  nrm_eq ((norm_padicPower_sub_one_le hc z).trans_lt (hc.trans_lt norm_p_lt_one₃))

end
end
end PadicExponentPower
end PeriodModule
end
section

open PadicHodge Filter Topology

namespace PeriodModule
namespace UnramifiedPowerFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_pow_sub_pow_lt_one₅ {a b : ℂ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) (n : ℕ) : ‖a ^ n - b ^ n‖ < 1 := by
  rw [← geom_sum₂_mul, norm_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) h
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ha) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hb)

theorem fix_f {g : _root_.PadicHodge.Γ p} {f : ℕ} (hg : Deg g 0 f) {x : _root_.PadicHodge.Fl p} (hx : IsFrobeniusPeriodic x) : _root_.PadicHodge.σF g x ^ p ^ f = x := by
  have hF : IsFrobeniusPeriodic (_root_.PadicHodge.σF g x ^ p ^ f) := by
    obtain ⟨n, hn, e⟩ := _root_.PadicHodge.IsFrobeniusPeriodic.σ hx g
    exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, e]⟩
  refine _root_.PadicHodge.IsFrobeniusPeriodic.eq hF hx ((tiltNorm_sub_lt_one_iff_untilt _ _).2 ?_)
  obtain ⟨q, hq⟩ := exists_padicAlgClosure_norm_sub_lt (x.untilt : ℂ_[p]) one_pos
  have h1 : ‖(x.untilt : ℂ_[p])‖ ≤ 1 := tiltNorm_le_one₃ _
  rw [map_pow, _root_.PadicHodge.untilt_σF]
  push_cast
  change ‖_root_.PadicHodge.σC g (x.untilt : ℂ_[p]) ^ p ^ f - _‖ < 1
  generalize (x.untilt : ℂ_[p]) = c at *
  have U := fun {a b : ℂ_[p]} (c : ‖a‖ < 1) (d : ‖b‖ < 1) =>
    (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt c d)
  have h2 : ‖q‖ ≤ 1 := by
    have := (IsUltrametricDist.norm_add_le_max c (-(c - q))).trans (max_le h1 (by rw [norm_neg]; exact hq.le))
    rwa [show c + -(c - (q : ℂ_[p])) = q by ring, PadicComplex.norm_extends] at this
  have h3 := hg q h2
  rw [pow_zero, pow_one, ← PadicComplex.norm_extends] at h3
  have h3' : ‖_root_.PadicHodge.σC g (q : ℂ_[p]) ^ p ^ f - (q : ℂ_[p])‖ < 1 := by
    rw [_root_.PadicHodge.σC_coe, PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_pow, ← map_sub, ← PadicComplex.coe_eq]; exact h3
  have n1 : ‖_root_.PadicHodge.σC g c - _root_.PadicHodge.σC g (q : ℂ_[p])‖ < 1 := by rw [← map_sub, _root_.PadicHodge.norm_σC]; exact hq
  have n2 := norm_pow_sub_pow_lt_one₅ (by rw [_root_.PadicHodge.norm_σC]; exact h1) (by rw [_root_.PadicHodge.norm_σC, PadicComplex.norm_extends]; exact h2) n1 (p ^ f)
  have := U (U n2 h3') (show ‖(q : ℂ_[p]) - c‖ < 1 by rw [norm_sub_rev]; exact hq)
  rwa [show _root_.PadicHodge.σC g c ^ p ^ f - _root_.PadicHodge.σC g (q : ℂ_[p]) ^ p ^ f + (_root_.PadicHodge.σC g (q : ℂ_[p]) ^ p ^ f - (q : ℂ_[p])) + ((q : ℂ_[p]) - c) =
    _root_.PadicHodge.σC g c ^ p ^ f - c by ring] at this

theorem phi_coeff (k : ℕ) (w : _root_.PadicHodge.Ainf p) (n : ℕ) : (φA^[k] w).coeff n = w.coeff n ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
    simp [φA, WittVector.map_coeff, frobenius_def]

theorem frobenius_iterate_additivePeriod (k : ℕ) (z : ℤ_[p]) :
    φA^[k] (UnramifiedAdditiveCharacter.bz p + algebraMap ℤ_[p] (_root_.PadicHodge.Ainf p) z) = UnramifiedAdditiveCharacter.bz p + (k : _root_.PadicHodge.Ainf p) + algebraMap ℤ_[p] (_root_.PadicHodge.Ainf p) z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_add, UnramifiedAdditiveCharacter.frobenius_bz_eq_add_one, map_natCast, AlgHom.commutes]
    push_cast; ring

theorem nu_frob {g : _root_.PadicHodge.Γ p} {f : ℕ} (hg : Deg g 0 f) : UnramifiedAdditiveCharacter.nu g = -(f : ℤ_[p]) := by
  apply UnramifiedAdditiveCharacter.alg_inj
  have key : φA^[f] (_root_.PadicHodge.σA g (UnramifiedAdditiveCharacter.bz p)) = UnramifiedAdditiveCharacter.bz p := by
    ext n
    rw [phi_coeff]
    change _root_.PadicHodge.σF g ((UnramifiedAdditiveCharacter.bz p).coeff n) ^ p ^ f = _
    refine fix_f hg ?_
    simp only [UnramifiedAdditiveCharacter.bz, WittVector.map_coeff]
    exact Subtype.prop _
  rw [UnramifiedAdditiveCharacter.nu_spec, frobenius_iterate_additivePeriod] at key
  rw [map_neg, map_natCast]
  linear_combination key

end
end UnramifiedPowerFrobenius
end PeriodModule
end
