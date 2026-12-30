import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Statement

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix PadicHodge Polynomial

namespace MainClauses.ArithmeticGeometry.Ring

variable {p : ℕ} [Fact p.Prime]

def Bounded (x : BdRPlus p) : Prop := ∃ c : ℕ, ∀ m : ℕ, ∃ a : Ainf p, G.xiBdRPlus p ^ m ∣ (p : BdRPlus p) ^ (c + m) * x - aD p a

def HasBasis {B : Type} [CommRing B] [Algebra ℤ_[p] B] (σ : Γ p → B →ₐ[ℤ_[p]] B) {n : ℕ} (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)) : Prop :=
  ∃ W : GL (Fin n) (Qp p ⊗[ℤ_[p]] B), ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (algebraMap _ _) * W.val.map (coeffTensorMap (Qp p) (σ g)) = W.val

def IsWeilDeligneBasis {n : ℕ} (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)) (r : Γ p → Matrix (Fin n) (Fin n) (Qp p))
    (N : Matrix (Fin n) (Fin n) (Qp p)) : Prop :=
  ∃ (L : PadicCoeffField p) (W : GL (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)), K ≤ L ∧ FiniteDimensional ℚ_[p] L ∧
    (∀ g ∈ L.fixingSubgroup, (ρ g).val.map (algebraMap _ _) * W.val.map (coeffTensorMap (Qp p) (σS g)) = W.val) ∧
    W.val.map (BstMonodromy.baseChange (Qp p)) = W.val * N.map (algebraMap _ _) ∧
    ∀ g ∈ K.fixingSubgroup, ∀ i j, HasDegree g i j →
      ((ρ g).val.map (algebraMap _ _) * W.val.map (coeffTensorMap (Qp p) (σS g))).map (coeffTensorMap (Qp p) φS)^[j] =
        W.val.map (coeffTensorMap (Qp p) φS)^[i] * (r g).map (algebraMap _ _)

variable (p)

structure St_words : Prop where
  deg : ∀ (g : Γ p) a b, Deg g a b ↔ HasDegree g a b
  inducedMapEq : ∀ (B : Type) [CommRing B] [Algebra ℤ_[p] B] (f : B →ₐ[ℤ_[p]] B), algClosureTensorMap f = coeffTensorMap (Qp p) f
  act_eq : ∀ (B : Type) [CommRing B] [Algebra ℤ_[p] B] (σ : Γ p → B →ₐ[ℤ_[p]] B) (n : ℕ) (ρ : Γ p → GL (Fin n) (Qp p)) g W,
    PadicHodge.act σ ρ g W = (ρ g).val.map (algebraMap _ _) * W.map (coeffTensorMap (Qp p) (σ g))
  rep : ∀ (n : ℕ) (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)), IsRepL K.fixingSubgroup ρ ↔ IsRep K ρ
  adm : ∀ (n : ℕ) (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)), (Crys K.fixingSubgroup ρ ↔ IsRep K ρ ∧ HasBasis σB K ρ) ∧
    (SSt K.fixingSubgroup ρ ↔ IsRep K ρ ∧ HasBasis σS K ρ) ∧ (DeR K.fixingSubgroup ρ ↔ IsRep K ρ ∧ HasBasis σD K ρ)
  wd : ∀ (n : ℕ) (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)) r N, PadicHodge.IsWeilDeligneRepOf K.fixingSubgroup ρ r N ↔ IsRep K ρ ∧ IsWeilDeligneBasis K ρ r N

def St_transcendental : Prop :=
  (∀ y, Bounded (Z.ιp (p := p) y)) ∧ ∀ P : (BdRPlus p)[X], (∀ i, Bounded (P.coeff i)) → P.eval (logPFlatDivP p) = 0 → P = 0

def St_unramified : Prop :=
  ∀ (x y : Acris p) (a : Qp p), y ≠ 0 → algebraMap _ _ (crisPlus p x) = W.fZ p a * algebraMap _ _ (crisPlus p y) →
    ∀ g : Γ p, HasDegree g 0 0 → g a = a

def St_monodromy : Prop :=
  ∀ (n : ℕ) (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)), IsRep K ρ → HasBasis σD K ρ →
    ∃ L : PadicCoeffField p, K ≤ L ∧ FiniteDimensional ℚ_[p] L ∧ (∀ g : Γ p, ∀ a ∈ L, g a ∈ L) ∧ HasBasis σS L ρ

def St_basis : Prop :=
  ∀ (n : ℕ) (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)), IsRep K ρ →
    (IsCrystalline K ρ ↔ HasBasis σB K ρ) ∧ (IsSemistable K ρ ↔ HasBasis σS K ρ) ∧ (IsDeRham K ρ ↔ HasBasis σD K ρ)

def DeRhamAdmissibility : Prop :=
  ∀ (n : ℕ) (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)), IsRep K ρ → FiniteDimensional (Qp p) (FontaineDdR K ρ) ∧
    Module.finrank (Qp p) (FontaineDdR K ρ) ≤ n * Module.finrank ℚ_[p] K ∧ (IsDeRham K ρ ↔ HasBasis σD K ρ) ∧
    (IsDeRham K ρ ↔ Submodule.span (Qp p ⊗[ℤ_[p]] BdR p) (FontaineDdR K ρ).carrier = ⊤)

structure Base : Prop where
  words : St_words p
  laws : Laws p
  cris : Crystalline p
  inj : Function.Injective (semistableRingToDeRhamRing p)
  const : Constants p

end MainClauses.ArithmeticGeometry.Ring
