import Gln.GaussianModel.RationalPoints.Construction.Instability.SideDirections
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.RealForms
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane
open MeasureTheory ProbabilityTheory Filter Topology Matrix Zeros SlopeInstability
variable {Z : Flow} {S : Spectrum Z} (e : S.N)

inductive Side | A | M deriving DecidableEq

instance : Fintype Side := ⟨{.A, .M}, by rintro ⟨⟩ <;> simp⟩

section
variable (I : Type*) {J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev Dir := (I → e.ideal) ⊕ (I → ℤ)
abbrev Forms := Form (I → e.ideal) × intForms (I → ℤ)
abbrev dirs : Directions (Dir e I) (Forms e I) := sides ..

variable {e I}

def mat : Side → Forms e I →ₗ[ℝ] Matrix I I ℝ
  | .A => Form.matrix ∘ₗ .fst ..
  | .M => IntForm.matrix ∘ₗ (intForms _).subtype ∘ₗ .snd ..

def entry (σ : Side) (s t : I → ℝ) : Module.Dual ℝ (Forms e I) where
  toFun g := s ⬝ᵥ mat σ g *ᵥ t
  map_add' _ _ := by simp [add_mulVec]
  map_smul' _ _ := by simp [smul_mulVec]

def pull (L : Matrix I J ℝ) : Forms e I →ₗ[ℝ] Forms e J :=
  (Form.comap (.ofMatrix _ L) ∘ₗ .fst ..).prod <| (LinearMap.pi fun t : J → ℤ => entry .M (L *ᵥ (t ·)) (L *ᵥ (t ·))).codRestrict _ fun g t v => by
    have a : (fun j => ((t + v) j : ℝ)) = (fun j => (t j : ℝ)) + fun j => (v j : ℝ) := by ext; simp
    have b : (fun j => ((t - v) j : ℝ)) = (fun j => (t j : ℝ)) - fun j => (v j : ℝ) := by ext; simp
    simp only [LinearMap.pi_apply, entry, LinearMap.coe_mk, AddHom.coe_mk, a, b, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
      sub_dotProduct]
    ring

def IsReal (g : Forms e I) : Prop := g.1.realPart = g.1

variable (e I) in
structure Member (α : Type*) [Lattice α] [BoundedOrder α] [RankLattice α] where
  V : DegreeData α (dirs e I)
  χ : Dir e I → Dir e I → ℝ
  cools : V.Cools χ
  ι : Type
  [fintype_ι : Fintype ι]
  H : ι → α
  fin_H (a) : V.Fin (H a)
  rk_H : ∑ a, rk (H a) = rk (⊤ : α)
  γ : ι → Forms e I
  real (a) : IsReal (γ a)
  deg_H (a) : V.deg (H a) = rk (H a) • γ a
  Φ : (ι → ℝ) → Flag α
  Φ_apply (f u) : Φ f u = Finset.sup {a | u ≤ f a} H
  split : Chain V.Fin
  mean_split (f) : V.mean split f = ∑ a, rk (H a) * f (γ a)
  finite_split : V.FiniteMeanSquareSlope split
  B : Type
  [fintype_B : Fintype B]
  size : B → Forms e I
  size_nonneg (b x) : 0 ≤ (dirs e I).ev x (size b)
  instability_split (x) : V.instability split ((dirs e I).ev x) ≤ ∑ b, (dirs e I).ev x (size b) ^ 2
  disc_split (x v) : |V.disc split χ x v| ≤ ∑ b, (dirs e I).ev x (size b) * (dirs e I).ev v (size b)
  chain : Chain V.Fin
  finite_chain : V.FiniteMeanSquareSlope chain
  scale : ℝ

attribute [instance] Member.fintype_ι Member.fintype_B

namespace Member
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (M : Member e I α)

def gauss (f : (I → ℝ) → ℝ) : ℝ := ∫ ξ, f (M.scale • ξ) ∂.pi fun _ : I => gaussianReal 0 1

def P (σ : Side) : Module.Dual ℝ (Forms e I) := M.scale ^ 2 • ∑ i, entry σ (Pi.single i 1) (Pi.single i 1)

def warmth : ℝ := ∑ σ, (M.V.heat M.chain (M.P σ) + ∑ b, M.P σ (M.size b) ^ 2)

def flag (σ : Side) (ξ : I → ℝ) : Flag α := M.Φ fun a => entry σ ξ ξ (M.γ a)

def forgets (ξ : I → ℝ) : ℝ :=
  ∑ j ∈ .range M.chain.n, Flag.pair ((M.flag .A ξ).map (Flag.induce (M.chain j) (M.chain (j + 1))))
    ((M.flag .M ξ).map (Flag.induce (M.chain j) (M.chain (j + 1)))) - ∑ a, rk (M.H a) * (entry .A ξ ξ (M.γ a) * entry .M ξ ξ (M.γ a))

def moment (σ : Side) (k : ℕ) (ξ : I → ℝ) : ℝ := ∑ a, rk (M.H a) * entry σ ξ ξ (M.γ a) ^ (2 * k)

end Member
end

variable {e} {Ω : Type*} {I α : Ω → Type*} [∀ ω, Fintype (I ω)] [∀ ω, DecidableEq (I ω)] [∀ ω, Lattice (α ω)] [∀ ω, BoundedOrder (α ω)]
  [∀ ω, RankLattice (α ω)] (M : ∀ ω, Member e (I ω) (α ω))

structure HasBoundedMoments (w : ℕ → Mixture Ω) : Prop where
  rank (n) : (w n).eval (fun ω => rk (⊤ : α ω)) = 1
  meanTendstoZero : Tendsto (fun n => (w n).eval fun ω => (M ω).warmth) atTop (𝓝 0)
  forgets : ∃ β > 0, ∀ᶠ n in atTop, β ≤ (w n).eval fun ω => (M ω).gauss (M ω).forgets
  moments (σ k) : ∃ K, ∀ n, (w n).eval (fun ω => (M ω).gauss ((M ω).moment σ k)) ≤ K

structure View where
  ω : Ω
  chain : Chain (M ω).V.Fin
  finite : (M ω).V.FiniteMeanSquareSlope chain
  L : Matrix (I ω) (Fin 2) ℝ

namespace View
variable {M} (p : View M) (x v : Dir e (Fin 2))

def split : View M := ⟨p.ω, (M p.ω).split, (M p.ω).finite_split, p.L⟩

def chern (j : ℕ) : Forms e (Fin 2) := pull p.L ((M p.ω).V.chern p.chain j)

def mean (f : Forms e (Fin 2) → ℝ) : ℝ := (M p.ω).V.mean p.chain fun g => f (pull p.L g)

def instability : ℝ := (M p.ω).V.instability p.chain ((dirs e (Fin 2)).ev x ∘ₗ pull p.L)

def disc : ℝ := p.mean ((dirs e (Fin 2)).ch x v) - p.split.mean ((dirs e (Fin 2)).ch x v)

def error : ℝ := ∑ b, (dirs e (Fin 2)).ev x (pull p.L ((M p.ω).size b)) * (dirs e (Fin 2)).ev v (pull p.L ((M p.ω).size b))

inductive Lifts (q : ℝ) : Dir e (Fin 2) → Dir e (I p.ω) → Prop
  | probe (x : Fin 2 → e.ideal) : Lifts q (.inl x) (.inl (q • ShiftEquivariantMap.ofMatrix e.ideal p.L x))
  | vector {t : Fin 2 → ℤ} {t' : I p.ω → ℤ} : (fun i => (t' i : ℝ)) = q • p.L *ᵥ (t ·) → Lifts q (.inr t) (.inr t')

end View

variable {M} in
structure IsFlat (W : ℕ → Mixture (View M)) (D : ℝ) : Prop where
  rank (n) : (W n).eval (fun p => rk (⊤ : α p.ω)) = 1
  instability (x) : Tendsto (fun n => (W n).eval (·.instability x)) atTop (𝓝 0)
  error (x) : Tendsto (fun n => (W n).eval (·.error x x)) atTop (𝓝 0)
  tendsto_disc_inl_inl (x v) : Tendsto (fun n => (W n).eval (·.disc (.inl x) (.inl v))) atTop (𝓝 0)
  disc_vectors (t s) : Tendsto (fun n => (W n).eval (·.disc (.inr t) (.inr s))) atTop (𝓝 0)
  disc_mixed (x t) : Tendsto (fun n => (W n).eval (·.disc (.inl x) (.inr t))) atTop (𝓝 (D * ‖∑ i, (t i : ℝ) • (x i).1‖ ^ 2 / ‖e‖ ^ 2))
  near : ∃ h : View M → ℕ → Forms e (Fin 2), (∀ p j, IsReal (h p j)) ∧ ∀ ℓ : Module.Dual ℝ (Forms e (Fin 2)),
    Tendsto (fun n => (W n).eval fun p => ∑ j ∈ .range p.chain.n, p.chain.rank j * ℓ (p.chern j - h p j) ^ 2) atTop (𝓝 0) ∧
    ∀ k : ℕ, ∃ K, ∀ n, (W n).eval (fun p => ∑ j ∈ .range p.chain.n, p.chain.rank j * |ℓ (h p j)| ^ k) ≤ K
  second (σ τ) (s t s' t' : Fin 2 → ℝ) :
    Tendsto (fun n => (W n).eval fun p => (p.mean fun g => entry σ s t g * entry τ s' t' g) - p.split.mean fun g => entry σ s t g * entry τ s' t' g) atTop
      (𝓝 (if σ = τ then 0 else D * ((s ⬝ᵥ s') * (t ⬝ᵥ t') + (s ⬝ᵥ t') * (t ⬝ᵥ s')) / 2))

end GaussianFoundations.Points.Construction.Plane
