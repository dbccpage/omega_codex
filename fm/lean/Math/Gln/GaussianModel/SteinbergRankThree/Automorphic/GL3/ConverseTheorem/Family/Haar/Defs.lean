import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ}

structure IsClosedSub (H : Set (G k n)) : Prop where
  closed : IsClosed H
  one_mem : 1 ∈ H
  mul_mem {a b} : a ∈ H → b ∈ H → a * b ∈ H
  inv_mem {a} : a ∈ H → a⁻¹ ∈ H

theorem IsClosedSub.of (H : Subgroup (G k n)) (h : IsClosed (H : Set (G k n))) : IsClosedSub (H : Set (G k n)) :=
  ⟨h, H.one_mem, H.mul_mem, H.inv_mem⟩

theorem IsClosedSub.inter {H H' : Set (G k n)} (h : IsClosedSub H) (h' : IsClosedSub H') : IsClosedSub (H ∩ H') :=
  ⟨h.closed.inter h'.closed, ⟨h.one_mem, h'.one_mem⟩, fun a b => ⟨h.mul_mem a.1 b.1, h'.mul_mem a.2 b.2⟩,
    fun a => ⟨h.inv_mem a.1, h'.inv_mem a.2⟩⟩

def IsClosedSub.subgroup {H : Set (G k n)} (h : IsClosedSub H) : Subgroup (G k n) :=
  { carrier := H, one_mem' := h.one_mem, mul_mem' := h.mul_mem, inv_mem' := h.inv_mem }

structure Unimodular (H : Set (G k n)) : Prop extends IsClosedSub H where
  map_mul_right {μ} : IsHaar H μ → ∀ h ∈ H, μ.map (· * h) = μ

def haarOn (H : Set (G k n)) : Measure (G k n) := open Classical in if h : ∃ μ, IsHaar H μ then h.choose else 0

instance (H : Set (G k n)) : IsFiniteMeasureOnCompacts (haarOn H) := by
  unfold haarOn
  split_ifs with h
  exacts [h.choose_spec.finite, inferInstance]

structure IsQuot (H H' : Set (G k n)) (μ : Measure (G k n)) : Prop where
  small : Unimodular H
  large : IsClosedSub H'
  subset : H ⊆ H'
  sfinite : SFinite μ
  conv : ∃ ν, IsHaar H ν ∧ IsHaar H' (ν ∗ₘ μ)

def LeftInv {E : Sort*} (H : Set (G k n)) (F : G k n → E) : Prop := ∀ h ∈ H, ∀ g, F (h * g) = F g

def SameOn (H : Set (G k n)) (μ μ' : Measure (G k n)) : Prop := ∀ S, MeasurableSet S → LeftInv H (· ∈ S) → μ S = μ' S

def domain (Γ : Subgroup (G k n)) : Set (G k n) :=
  Classical.epsilon fun S => MeasurableSet S ∧ ∀ g, ∃! γ : Γ, γ.1 * g ∈ S

def dquot (Γ : Subgroup (G k n)) (H : Set (G k n)) : Measure (G k n) := (haarOn H).restrict (domain Γ)

structure IsTransversal {ι : Type*} (Γ' Γ : Subgroup (G k n)) (ρ : ι → G k n) : Prop where
  le : Γ' ≤ Γ
  mem (i) : ρ i ∈ Γ
  unique : ∀ γ ∈ Γ, ∃! i, γ * (ρ i)⁻¹ ∈ Γ'

end AutomorphicGLn.Family
