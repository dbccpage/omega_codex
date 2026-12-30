import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ColumnModules

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms
open scoped ENNReal NNReal
variable {𝔻 𝔼 R R' E Λ Ω : Type} [AddCommGroup 𝔻] [Ring R] [Ring E] [Ring Λ]

variable (𝔻 R) in
@[ext] structure Graded where
  sec : 𝔻 → AddSubgroup R
  one_mem : 1 ∈ sec 0
  mul_mem {a b : 𝔻} {s s' : R} : s ∈ sec a → s' ∈ sec b → s * s' ∈ sec (a + b)

def Graded.all (𝓡 : Graded 𝔻 R) : Set (𝔻 × R) := {p | p.2 ∈ 𝓡.sec p.1}

instance : PartialOrder (Graded 𝔻 R) := .lift Graded.sec fun _ _ => Graded.ext

def Graded.closure (F : Set (𝔻 × R)) : Graded 𝔻 R where
  sec a := ⨅ 𝓡 : {𝓡 : Graded 𝔻 R // F ⊆ 𝓡.all}, 𝓡.1.sec a
  one_mem := AddSubgroup.mem_iInf.2 (·.1.one_mem)
  mul_mem h k := AddSubgroup.mem_iInf.2 fun 𝓡 => 𝓡.1.mul_mem (AddSubgroup.mem_iInf.1 h 𝓡) (AddSubgroup.mem_iInf.1 k 𝓡)

structure IsRep (𝓡 : Graded 𝔻 R) (π : 𝔻 → 𝔻 → R → E) : Prop where
  add {a b : 𝔻} {s s' : R} : s ∈ 𝓡.sec (b - a) → s' ∈ 𝓡.sec (b - a) → π a b (s + s') = π a b s + π a b s'
  mul {a b c : 𝔻} {s s' : R} : s ∈ 𝓡.sec (c - b) → s' ∈ 𝓡.sec (b - a) → π a c (s * s') = π b c s * π a b s'

variable (𝔻 R Λ) in
structure SubquotientModule₂ where
  V : Type
  [group : AddCommGroup V]
  [module : Module Λ V]
  act : 𝔻 → 𝔻 → R → Module.End Λ V
  top : 𝔻 → Submodule Λ V
  bot : 𝔻 → Submodule Λ V

attribute [instance] SubquotientModule₂.group SubquotientModule₂.module

namespace SubquotientModule₂
variable (N N' : SubquotientModule₂ 𝔻 R Λ) (𝓡 : Graded 𝔻 R) (G : Gauge Λ)

def Stable (A : 𝔻 → Submodule Λ N.V) : Prop := ∀ ⦃a b s⦄, s ∈ 𝓡.sec (b - a) → ∀ ξ ∈ A a, N.act a b s ξ ∈ A b

structure Over : Prop extends IsRep 𝓡 N.act where
  top : N.Stable 𝓡 N.top
  bot : N.Stable 𝓡 N.bot

def part (t : 𝔻) : Submodule Λ N.V := (N.top t).map (N.act t t 1)

def len (t : 𝔻) : ℝ≥0∞ := G (N.part t) (N.bot t)

abbrev sub (A : 𝔻 → Submodule Λ N.V) : SubquotientModule₂ 𝔻 R Λ := { N with top := A }

abbrev quot (A : 𝔻 → Submodule Λ N.V) : SubquotientModule₂ 𝔻 R Λ := { N with bot := N.bot ⊔ A }

abbrev prod : SubquotientModule₂ 𝔻 R Λ :=
  ⟨N.V × N'.V, fun a b s => (N.act a b s).prodMap (N'.act a b s), fun t => (N.top t).prod (N'.top t), fun t => (N.bot t).prod (N'.bot t)⟩

abbrev pull (p : 𝔼 → 𝔻) (Φ : 𝔼 → 𝔼 → R' → R) : SubquotientModule₂ 𝔼 R' Λ := ⟨N.V, fun a b s => N.act (p a) (p b) (Φ a b s), (N.top <| p ·), (N.bot <| p ·)⟩

abbrev along (p : 𝔼 → 𝔻) (φ : R' → R) : SubquotientModule₂ 𝔼 R' Λ := N.pull p fun _ _ => φ

def ideal (𝔞 : Set (𝔻 × R)) (A : 𝔻 → Submodule Λ N.V) (t : 𝔻) : Submodule Λ N.V := ⨆ p ∈ 𝔞, (A (t - p.1)).map (N.act (t - p.1) t p.2)

abbrev cut (𝔞 : Set (𝔻 × R)) : SubquotientModule₂ 𝔻 R Λ := N.quot (N.ideal 𝔞 N.top)

def span (F : Set (𝔻 × (Ω → R))) (t : 𝔻) : Submodule Λ (Ω → N.V) := ⨆ p ∈ F, (N.top (t - p.1)).map (.pi fun ω => N.act (t - p.1) t (p.2 ω))

structure IsHom (f : 𝔻 → N.V →ₗ[Λ] N'.V) : Prop where
  src : N.Over 𝓡
  tgt : N'.Over 𝓡
  top {t ξ} : ξ ∈ N.top t → f t ξ ∈ N'.top t ⊔ N'.bot t
  bot {t ξ} : ξ ∈ N.top t → ξ ∈ N.bot t → f t ξ ∈ N'.bot t
  comm {a b s ξ} : s ∈ 𝓡.sec (b - a) → ξ ∈ N.top a → f b (N.act a b s ξ) - N'.act a b s (f a ξ) ∈ N'.bot b

def Onto (f : 𝔻 → N.V →ₗ[Λ] N'.V) : Prop := ∀ t, N'.part t ≤ (N.top t).map (f t) ⊔ N'.bot t

def Into (f : 𝔻 → N.V →ₗ[Λ] N'.V) : Prop := ∀ t, ∀ ξ ∈ N.part t, f t ξ ∈ N'.bot t → ξ ∈ N.bot t

end SubquotientModule₂

structure IsRank (𝓡 : Graded 𝔻 R) (ρ : SubquotientModule₂ 𝔻 R Λ → ℝ≥0∞) : Prop where
  onto {N N' : SubquotientModule₂ 𝔻 R Λ} {f} : N.IsHom N' 𝓡 f → N.Onto N' f → ρ N' ≤ ρ N
  iso {N N' : SubquotientModule₂ 𝔻 R Λ} {f} : N.IsHom N' 𝓡 f → N.Onto N' f → N.Into N' f → ρ N ≤ ρ N'
  ext {N : SubquotientModule₂ 𝔻 R Λ} {A} : N.Over 𝓡 → N.Stable 𝓡 A → A ≤ N.top → ρ N ≤ ρ (N.sub A) + ρ (N.quot A)
  sum {N N' : SubquotientModule₂ 𝔻 R Λ} : N.Over 𝓡 → N'.Over 𝓡 → ρ N + ρ N' ≤ ρ (N.prod N')

def SubquotientModule₂.mass (N : SubquotientModule₂ 𝔻 R Λ) (G : Gauge Λ) (𝓓 : Finset 𝔻) : ℝ≥0∞ := ∑ t ∈ 𝓓, N.len G t

structure IsLipschitz (𝓡 : Graded 𝔻 R) (G : Gauge Λ) (𝓓 : Finset 𝔻) (ρ : SubquotientModule₂ 𝔻 R Λ → ℝ≥0∞) : Prop extends IsRank 𝓡 ρ where
  le {N : SubquotientModule₂ 𝔻 R Λ} : N.Over 𝓡 → ρ N ≤ N.mass G 𝓓
  sub {N : SubquotientModule₂ 𝔻 R Λ} {A} : N.Over 𝓡 → N.Stable 𝓡 A → A ≤ N.top → ρ (N.sub A) ≤ ρ N + (N.quot A).mass G 𝓓

variable {R : Type} [Sections R]

variable (R) in
def sections : Graded ℚ R where
  sec t := sec R t
  one_mem := by rw [Rat.cast_zero]; exact Sections.const_mem (one_mem _)
  mul_mem h k := by rw [Rat.cast_add]; exact Sections.mul_mem h k

def generatedRing (F : Set (ℚ × R)) : Graded ℚ R := .closure (F ∪ {0} ×ˢ consts R)

structure SubquotientModule₂.Thick (N : SubquotientModule₂ ℚ R Λ) (𝓡 : Graded ℚ R) (G : Gauge Λ) (Y : Space R) (𝒢 : Finset ℚ) (m : ℝ≥0) : Prop extends N.Over 𝓡 where
  le ⦃Ω : Type⦄ [Finite Ω] ⦃Gen Rel : Set (ℚ × (Ω → R))⦄ (t : ℚ) : (∀ p ∈ Gen ∪ Rel, ∀ ω, p.2 ω ∈ 𝓡.sec p.1) →
    G (N.span Gen t) (N.span Rel t ⊔ .pi .univ fun _ => N.bot t) ≤
      m * ∑ g ∈ 𝒢, Y.G (spanOf (fun t : ℚ => Y.Γ t) Gen (t - g)) (spanOf (fun t : ℚ => Y.Γ t) Rel (t - g))

end FormsAsCovers.Blur.ModuleRanks
