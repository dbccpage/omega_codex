import Gln.GaussianModel.RationalPoints.Scalars.Matrix

noncomputable section
namespace GaussianFoundations.Points
variable {k : Type} [Field k] {ι κ μ α X Y V : Type} [AddCommGroup V] [Module k V]

def submoduleDirectSum (A : Submodule k (ι → V)) (B : Submodule k (κ → V)) : Submodule k (ι ⊕ κ → V) :=
  A.comap (.funLeft k V .inl) ⊓ B.comap (.funLeft k V .inr)

def familySum₂ (A : α → Submodule k (ι → V)) : Submodule k (α × ι → V) := ⨅ a, (A a).comap (.funLeft k V (a, ·))

def tensor (A : Submodule k (ι → V)) (B : Submodule k (κ → V)) : Submodule k (ι × κ → V) :=
  (⨅ b, A.comap (.funLeft k V (·, b))) ⊓ familySum₂ fun _ => B

@[simp] theorem mem_submoduleDirectSum {A : Submodule k (ι → V)} {B : Submodule k (κ → V)} {x} :
    x ∈ submoduleDirectSum A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun i => x (.inr i)) ∈ B := .rfl
@[simp] theorem mem_piSubmodule {A : α → Submodule k (ι → V)} {x} : x ∈ familySum₂ A ↔ ∀ a, (fun i => x (a, i)) ∈ A a := Submodule.mem_iInf _
@[simp] theorem mem_tensor {A : Submodule k (ι → V)} {B : Submodule k (κ → V)} {x} :
    x ∈ tensor A B ↔ (∀ b, (fun a => x (a, b)) ∈ A) ∧ ∀ a, (fun b => x (a, b)) ∈ B := (Submodule.mem_iInf _).and mem_piSubmodule

def perp [Finite ι] (A : Submodule k (ι → k)) : Submodule k (ι → k) := ⨅ v ∈ A, LinearMap.ker (actₗ k (.of fun _ : Unit => v))

@[simp] theorem mem_perp [Fintype ι] {A : Submodule k (ι → k)} {w} : w ∈ perp A ↔ ∀ v ∈ A, v ⬝ᵥ w = 0 := by
  simp [perp, funext_iff, act_apply, dotProduct]

class Variety (k : outParam Type) [Field k] (X : Type) where
  Idx : Type
  [finite : Finite Idx]
  proj : X ≃ (Idx → M k)

export Variety (Idx)
attribute [instance] Variety.finite
variable [Variety k X] [Variety k Y]

@[reducible] instance : Variety k (M k) := ⟨Unit, ⟨fun p _ => p, (· ()), fun _ => rfl, fun _ => rfl⟩⟩
@[reducible] instance [Finite α] : Variety k (α → M k) := ⟨α, .refl _⟩
@[reducible] instance : Variety k (X × Y) := ⟨Idx X ⊕ Idx Y, (Equiv.prodCongr Variety.proj Variety.proj).trans (Equiv.sumArrowEquivProdArrow ..).symm⟩

@[simp] theorem Variety.proj_self (p : M k) (j) : proj p j = p := rfl
@[simp] theorem Variety.proj_pi [Finite α] (p : α → M k) : proj p = p := rfl
@[simp] theorem Variety.proj_inl (p : X × Y) (j) : proj p (Sum.inl j) = proj p.1 j := rfl
@[simp] theorem Variety.proj_inr (p : X × Y) (j) : proj p (Sum.inr j) = proj p.2 j := rfl

def pen : M k → Fin 2 → k
  | .zero => ![0, 1]
  | .some x _ _ => ![1, x]

def pencil (p : M k) : Submodule k (Fin 2 → k) := k ∙ pen p

inductive IsForm : (Idx X →₀ ℕ) → (X → k) → Prop
  | const (c : k) : IsForm 0 fun _ => c
  | zero (d) : IsForm d fun _ => 0
  | pen (j a) : IsForm (.single j 1) fun p => pen (Variety.proj p j) a
  | y (j) : IsForm (.single j 2) fun p => coord (Variety.proj p j) 3
  | add {d f g} : IsForm d f → IsForm d g → IsForm d fun p => f p + g p
  | mul {d e f g} : IsForm d f → IsForm e g → IsForm (d + e) fun p => f p * g p

def chart (c : Idx X → Fin 2) (p : X) : k := ∏ᶠ j, pen (Variety.proj p j) (c j)

variable (X) in
def uniform (n : ℕ) : Idx X →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n

@[simp] theorem uniform_apply (n j) : uniform X n j = n := rfl

def Homog (u : X → ι → k) : Prop := ∃ d, ∀ i, IsForm d (u · i)

structure Subbundle [Finite ι] (E : X → Submodule k (ι → k)) : Prop where
  rank_eq (p q) : Module.finrank k (E p) = Module.finrank k (E q)
  cut {p v} : v ∉ E p → ∃ u : X → ι → k, Homog u ∧ (∀ q, u q ∈ perp (E q)) ∧ ∑ᶠ i, v i * u p i ≠ 0

@[fun_prop] structure Morphism (φ : X → Y) : Prop where
  pull {ι : Type} [Finite ι] {E : Y → Submodule k (ι → k)} : Subbundle E → Subbundle fun p => E (φ p)

structure Pres (E : X × Y → Submodule k (μ → k)) where
  (ι κ : Type)
  [finite₁ : Finite ι]
  [finite₂ : Finite κ]
  E₁ : X → Submodule k (ι → k)
  E₂ : Y → Submodule k (κ → k)
  f : Matrix (ι × κ) μ k
  bundle₁ : Subbundle E₁
  bundle₂ : Subbundle E₂
  mem (p q v) : v ∈ E (p, q) ↔ act f v ∈ mixed (E₁ p) (E₂ q)

attribute [instance] Pres.finite₁ Pres.finite₂

variable (X V) in
structure PrePoint where
  base : Submodule k V
  pull {ι : Type} [Finite ι] (E : X → Submodule k (ι → k)) : Submodule k (ι → V)
  junk {ι : Type} [Finite ι] {E : X → Submodule k (ι → k)} : ¬Subbundle E → pull E = ⊥
  mem_top {ι : Type} [Finite ι] {x : ι → V} : x ∈ pull (fun _ => ⊤) ↔ ∀ i, x i ∈ base
  bot {ι : Type} [Finite ι] : pull (ι := ι) (fun _ => ⊥) = ⊥
  maps {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E : X → Submodule k (ι → k)} {F} : Subbundle E → Subbundle F →
    (∀ p, ∀ v ∈ E p, act f v ∈ F p) → ∀ {x}, x ∈ pull E → act f x ∈ pull F
  inter {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E G : X → Submodule k (ι → k)} {F} : Subbundle E → Subbundle F → Subbundle G →
    (∀ p v, v ∈ G p ↔ v ∈ E p ∧ act f v ∈ F p) → ∀ {x}, x ∈ pull E → act f x ∈ pull F → x ∈ pull G

variable (X V) in
structure VPoint extends PrePoint X V where
  onto {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E : X → Submodule k (ι → k)} {F} : Subbundle E → Subbundle F →
    (∀ p, (E p).map (actₗ k f) = F p) → ∀ {y}, y ∈ pull F → ∃ x ∈ pull E, act f x = y

instance : CoeFun (PrePoint X V) fun _ => ∀ {ι : Type} [Finite ι], (X → Submodule k (ι → k)) → Submodule k (ι → V) :=
  ⟨fun P => @PrePoint.pull _ _ _ _ _ _ _ P⟩
instance : CoeFun (VPoint X V) fun _ => ∀ {ι : Type} [Finite ι], (X → Submodule k (ι → k)) → Submodule k (ι → V) :=
  ⟨fun P => @PrePoint.pull _ _ _ _ _ _ _ P.toPrePoint⟩

attribute [simp] PrePoint.mem_top PrePoint.bot

namespace VPoint

def Flat (P : VPoint X V) (B : Submodule k (μ → V)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Matrix κ ι k) ⦃E : X → Submodule k (ι → k)⦄ ⦃F⦄, Subbundle E → Subbundle F →
    (∀ p, (E p).map (actₗ k f) = F p) → ∀ y ∈ tensor (P F) B, ∃ x ∈ tensor (P E) B, ∀ a b, act f (fun i => x (i, b)) a = y (a, b)

structure Commute (P : VPoint X V) (Q : VPoint Y V) : Prop where
  left {ι : Type} [Finite ι] {F : Y → Submodule k (ι → k)} : Subbundle F → P.Flat (Q F)
  right {ι : Type} [Finite ι] {E : X → Submodule k (ι → k)} : Subbundle E → Q.Flat (P E)

structure IsProd (P : VPoint X V) (Q : VPoint Y V) (R : VPoint (X × Y) V) : Prop where
  tensor_eq {ι κ : Type} [Finite ι] [Finite κ] {E : X → Submodule k (ι → k)} {F : Y → Submodule k (κ → k)} :
    Subbundle E → Subbundle F → R (fun p => tensor (E p.1) (F p.2)) = tensor (P E) (Q F)

end VPoint
end GaussianFoundations.Points
