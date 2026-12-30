import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix PadicHodge
open scoped Nat

namespace MainClauses.ArithmeticGeometry.Ring

variable (p : ℕ) [Fact p.Prime]

def crisPlus : Acris p →+* BdRPlus p := Z.ιp.comp ((mB p ℤ_[p]).comp (cM p ℤ_[p]))

def crisToDeRham : Bcris p →ₐ[ℤ_[p]] BdR p := Z.κT.comp (W.βT ℤ_[p])

def logPFlatDivP : BdRPlus p := (Z.ex_ell (p := p)).choose

def semistableRingToDeRhamRing : Bst p →ₐ[ℤ_[p]] BdR p := Polynomial.eval₂AlgHom (crisToDeRham p) (algebraMap (BdRPlus p) _ (logPFlatDivP p)) fun _ => Commute.all _ _

def crisToSt : Bcris p →ₐ[ℤ_[p]] Bst p := IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p)

def thetaEnv : Acris0 p →+* ℂ_[p] := (thP p).comp (Acris0 p).val.toRingHom

def thetaCris : Acris p →+* ℂ_[p] := (thD p).comp (crisPlus p)

def deRhamFiltration (i : ℤ) : Submodule ℤ_[p] (BdR p) where
  carrier := {x | ∃ y : BdRPlus p, x = (W.tU p ^ i).val * algebraMap _ _ y}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, by rw [map_add, mul_add]⟩
  smul_mem' := by
    rintro c _ ⟨x, rfl⟩
    exact ⟨algebraMap (AinfP p) _ (algebraMap ℤ_[p] _ c) * x, by rw [Algebra.smul_def, map_mul, mul_left_comm]; rfl⟩

variable {p}

structure IsEmbedding (j : Bst p →+* BdR p) : Prop where
  base : ∀ a : Ainf p, j (.C (algebraMap (Acris p) _ (algebraMap _ _ a))) = algebraMap _ _ (aD p a)
  near : ∀ (z : Acris p) (n : ℕ), ∃ s : Acris0 p,
    j (.C (algebraMap _ _ z)) - algebraMap (BdRPlus p) _ (algebraMap (AinfP p) _ s.val) ∈ deRhamFiltration p n
  log : ∀ x : BdR p, p * (1 + x) = algebraMap _ _ (aD p (tm (pb p))) → ∀ N : ℕ, N ! * j .X - TruncatedLogSeries N x ∈ deRhamFiltration p (N + 1 : ℕ)

def HasDegree (g : Γ p) (a b : ℕ) : Prop := ∀ x : Qp p, ‖x‖ ≤ 1 → ‖g x ^ p ^ b - x ^ p ^ a‖ < 1

def unramifiedPart (K : PadicCoeffField p) : PadicCoeffField p := K ⊓ IntermediateField.fixedField (Subgroup.closure {g : Γ p | HasDegree g 0 0})

section

variable {E B B' : Type} [Field E] [Algebra ℤ_[p] E] [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B'] {n : ℕ}

variable (E n) in
def onPeriods (f : B →ₗ[ℤ_[p]] B') : (Fin n → E ⊗[ℤ_[p]] B) →ₗ[E] Fin n → E ⊗[ℤ_[p]] B' := (f.baseChange E).compLeft (Fin n)

variable (σ : Γ p → B →ₐ[ℤ_[p]] B)

def diagonalAction (ρ : Γ p → GL (Fin n) E) (g : Γ p) : Module.End E (Fin n → E ⊗[ℤ_[p]] B) :=
  (((ρ g).val.map (algebraMap E (E ⊗[ℤ_[p]] B))).mulVecLin.restrictScalars E) ∘ₗ onPeriods E n (σ g).toLinearMap

def D (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) E) : Submodule E (Fin n → E ⊗[ℤ_[p]] B) :=
  ⨅ g ∈ K.fixingSubgroup, LinearMap.eqLocus (diagonalAction σ ρ g) .id

end

section

variable {E : Type} [Field E] [Algebra ℤ_[p] E] {n : ℕ} (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) E)

abbrev Dcris := D σB K ρ
abbrev FontaineDst := D σS K ρ
abbrev FontaineDdR := D σD K ρ

def FontaineDpst := ⨆ (L : PadicCoeffField p) (_ : K ≤ L) (_ : FiniteDimensional ℚ_[p] L), FontaineDst L ρ

def IsCrystalline : Prop := Module.finrank E (Dcris K ρ) = n * Module.finrank ℚ_[p] (unramifiedPart K)
def IsSemistable : Prop := Module.finrank E (FontaineDst K ρ) = n * Module.finrank ℚ_[p] (unramifiedPart K)
def IsDeRham : Prop := Module.finrank E (FontaineDdR K ρ) = n * Module.finrank ℚ_[p] K

variable (p E n) in
def semistableFrobenius : Module.End E (Fin n → E ⊗[ℤ_[p]] Bst p) := onPeriods E n (φS (p := p)).toLinearMap
variable (p E n) in
def mono : Module.End E (Fin n → E ⊗[ℤ_[p]] Bst p) := onPeriods E n (BstMonodromy (p := p))
variable (p E n) in
def semistableToDeRham : (Fin n → E ⊗[ℤ_[p]] Bst p) →ₗ[E] Fin n → E ⊗[ℤ_[p]] BdR p := onPeriods E n (semistableRingToDeRhamRing p).toLinearMap
variable (p E n) in
def DeRhamFiltrationTensor (i : ℤ) : Submodule E (Fin n → E ⊗[ℤ_[p]] BdR p) := .pi Set.univ fun _ => (deRhamFiltration p i).baseChange E

def scalarExtensionInDeRham (M : Submodule E (Fin n → E ⊗[ℤ_[p]] Bst p)) : Submodule E (Fin n → E ⊗[ℤ_[p]] BdR p) :=
  .span E {d | ∃ a ∈ K, ∃ m ∈ M, d = ((1 : E) ⊗ₜ[ℤ_[p]] W.fZ p a) • semistableToDeRham p E n m}

def gradedPieceDim (M : Submodule E (Fin n → E ⊗[ℤ_[p]] BdR p)) (i : ℤ) : ℕ :=
  Module.finrank E ↥(M ⊓ DeRhamFiltrationTensor p E n i) - Module.finrank E ↥(M ⊓ DeRhamFiltrationTensor p E n (i + 1))

def hodgeNumber (M : Submodule E (Fin n → E ⊗[ℤ_[p]] BdR p)) : ℤ := ∑ᶠ i : ℤ, i * gradedPieceDim M i

end

variable {n : ℕ} (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p))

structure IsRep : Prop where
  finite : FiniteDimensional ℚ_[p] K
  mul : ∀ a ∈ K.fixingSubgroup, ∀ b ∈ K.fixingSubgroup, ρ (a * b) = ρ a * ρ b
  continuous : ContinuousOn (fun g => (ρ g).val) K.fixingSubgroup

def deRhamEmbeddingPart (τ : Γ p) : Submodule (Qp p) (Fin n → Qp p ⊗[ℤ_[p]] BdR p) :=
  FontaineDdR K ρ ⊓ .span _ {d | ∀ a ∈ K, ((1 : Qp p) ⊗ₜ[ℤ_[p]] W.fZ p a) • d = τ a • d}

def stPart (τ : Γ p) : Submodule (Qp p) (Fin n → Qp p ⊗[ℤ_[p]] Bst p) :=
  FontaineDst K ρ ⊓ .span _ {d | ∀ a ∈ K, ∀ c, semistableRingToDeRhamRing p c = W.fZ p a → ((1 : Qp p) ⊗ₜ[ℤ_[p]] c) • d = τ a • d}

structure IsFontaineWeilDeligneWith (r : Γ p → Matrix (Fin n) (Fin n) (Qp p)) (N : Matrix (Fin n) (Fin n) (Qp p)) (L : PadicCoeffField p) (τ : Γ p)
    (b : (Fin n → Qp p) →ₗ[Qp p] Fin n → Qp p ⊗[ℤ_[p]] Bst p) : Prop where
  injective : Function.Injective b
  range_eq : LinearMap.range b = stPart L ρ τ
  mono_eq : ∀ y, mono p _ n (b y) = b (N *ᵥ y)
  weil_eq : ∀ g ∈ K.fixingSubgroup, ∀ i j, HasDegree g i j → ∀ y,
    (semistableFrobenius p _ n ^ j) (diagonalAction σS ρ g (b y)) = (semistableFrobenius p _ n ^ i) (b (r g *ᵥ y))

structure IsSplitting (L : PadicCoeffField p) : Prop where
  le : K ≤ L
  finite : FiniteDimensional ℚ_[p] L
  normal : ∀ g ∈ K.fixingSubgroup, ∀ a ∈ L, g a ∈ L
  semistable : IsSemistable L ρ

def IsFontaineWeilDeligne (r : Γ p → Matrix (Fin n) (Fin n) (Qp p)) (N : Matrix (Fin n) (Fin n) (Qp p)) : Prop :=
  ∃ L τ b, IsSplitting K ρ L ∧ IsFontaineWeilDeligneWith K ρ r N L τ b

structure IsSubobject (M : Submodule (Qp p) (Fin n → Qp p ⊗[ℤ_[p]] Bst p)) : Prop where
  le : M ≤ FontaineDst K ρ
  smul : ∀ a ∈ K, ∀ c, semistableRingToDeRhamRing p c = W.fZ p a → ∀ d ∈ M, ((1 : Qp p) ⊗ₜ[ℤ_[p]] c) • d ∈ M
  phi : ∀ d ∈ M, semistableFrobenius p _ n d ∈ M
  mono : ∀ d ∈ M, mono p _ n d ∈ M

end MainClauses.ArithmeticGeometry.Ring
