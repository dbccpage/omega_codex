import Gln.GaussianModel.QuaternionForms.Disc.Scaling
import Gln.GaussianModel.QuaternionForms.Length.Defs

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open Submodule (span)
open scoped ENNReal Pointwise

variable {F E D R ι : Type} [VField F] [VField E] [Ring R] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {c : Const F →ᵣ 𝒪 E}

def apply (M : ℕ → ℕ → R) (φ : ℕ → R) (m : ℕ) : R := ∑ n ∈ Finset.range (m + 1), M m n * φ n

variable (F) in
structure Space where
  sites : Frame
  act : 𝒪 F → ℕ → ℕ → Const F
  triangular {a : 𝒪 F} : a ⫫ sites → ∀ m n, m < n → act a m n = 0
  act_add {a b : 𝒪 F} : a ⫫ sites → b ⫫ sites → act (a + b) = act a + act b
  act_mul {a b : 𝒪 F} : a ⫫ sites → b ⫫ sites → ∀ φ, apply (act (a * b)) φ = apply (act a) (apply (act b) φ)
  act_const {a : Const F} : a ⫫ sites → ∀ φ m, apply (act (𝒪.ofConst F a)) φ m = a * φ m
  act_copy {a : 𝒪 F} {g : 𝔖} : a ⫫ sites → g • sites = sites → act (g • a) = g • act a
  order : ℝ → Submodule (Const F)ᵐᵒᵖ (ℕ → Const F)
  order_anti : Antitone order
  order_nat (n : ℕ) (φ) : φ ∈ order n ↔ ∀ m < n, φ m = 0
  order_const {s : ℝ} : 0 < s → IsLat (Const F) ((ℕ → Const F) ⧸ order s)
  order_copy {g : 𝔖} : g • sites = sites → ∀ s, ∀ φ ∈ order s, g • φ ∈ order s
  order_act {a : 𝒪 F} : a ⫫ sites → ∀ s, ∀ φ ∈ order s, apply (act a) φ ∈ order s
  coker {a : 𝒪 F} {s : ℝ} : a ⫫ sites → 0 < s → Rk ⊤ (order s ⊔ span _ (range (apply (act a)))) = .ofReal (lenTo s (a : F))

variable (T : Space F)

def Space.on (a : 𝒪 F) : (ℕ → 𝒪 F) → ℕ → 𝒪 F := apply fun m n => 𝒪.ofConst F (T.act a m n)

def Sends (j : ℕ → ι → 𝒪 E) (φ : ℕ → 𝒪 E) (r : ι → 𝒪 E) : Prop :=
  ∀ i, TendstoM (fun N => ∑ n ∈ Finset.range N, (j n i * φ n : E)) atTop (r i : E)

structure Jets where
  size : ℕ
  proj : Fin size → Const F
  idem (i) : proj i * proj i = proj i
  row : ℕ → Fin size → 𝒪 F
  small (s : ℝ) : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ n, Mx.rks s (.of fun i (l : Finset.Icc m n) => (row l i : F)) < ε
  j : (ℕ → 𝒪 F) →ₗ[(𝒪 F)ᵐᵒᵖ] Fin size → 𝒪 F
  sends (φ) : Sends row φ (j φ)
  onto : range j = {r | ∀ i, 𝒪.ofConst F (proj i) * r i = r i}
  ker_copy {g : 𝔖} : g • T.sites = T.sites → ∀ φ, j φ = 0 → j (g • φ) = 0
  ker_act {a : 𝒪 F} : a ⫫ T.sites → ∀ φ, j φ = 0 → j (T.on a φ) = 0

variable {T}

def Jets.ker (J : Jets T) : Set (ℕ → 𝒪 F) := {φ | J.j φ = 0}

def Jets.kerAt (J : Jets T) (x : Point c) : Set (ℕ → 𝒪 E) := {φ | Sends (fun n i => x (J.row n i)) φ 0}

variable (T)

inductive Expr
  | x (a : 𝒪 F) (h : a ⫫ T.sites)
  | y (a : 𝒪 F) (h : a ⫫ T.sites)
  | add (a b : Expr)
  | mul (a b : Expr)

variable {T}

def Expr.value (p q : Point c) : Expr T → 𝒪 E
  | x a _ => p a
  | y a _ => q a
  | add a b => a.value p q + b.value p q
  | mul a b => a.value p q * b.value p q

def Expr.on : Expr T → (ℕ → 𝒪 F) → ℕ → 𝒪 F
  | x a _, φ => T.on a φ
  | y a _, φ => fun m => a * φ m
  | add a b, φ => a.on φ + b.on φ
  | mul a b, φ => a.on (b.on φ)

variable (T)

def Included (X Y : Set (ℕ → ℕ → 𝒪 F)) : Prop := ∀ (N : ℕ) (s : ℝ),
  Len (span (𝒪 F)ᵐᵒᵖ X) (span _ (Y ∪ {Φ | ∀ m < N, ∀ n < N, s ≤ v (Φ m n : F)})) = 0

@[inherit_doc] scoped infix:50 " ⊑ " => Included

def Space.onCopy (h : 𝔖) (a : 𝒪 F) (ψ : ℕ → 𝒪 F) : ℕ → 𝒪 F := h • T.on (h⁻¹ • a) (h⁻¹ • ψ)

def Space.subst (g h : 𝔖) (X : Set (ℕ → 𝒪 F)) : Set (ℕ → ℕ → 𝒪 F) :=
  {Φ | ∃ φ ∈ g • X, ∃ ψ, φ ⫫ h • T.sites ∧ Φ = fun m => T.onCopy h (φ m) ψ}

def Space.tensor (g h : 𝔖) (X Y : Set (ℕ → 𝒪 F)) : Set (ℕ → ℕ → 𝒪 F) :=
  {Φ | ∃ φ ∈ g • X, ∃ ψ ∈ h • Y, (φ, g • T.sites) ⫫ (ψ, h • T.sites) ∧ Φ = fun m n => φ m * ψ n}

structure IsProfile (P : D → ℝ) : Prop where
  measurable : Measurable P
  nonneg (σ : D) : 0 ≤ P σ
  bounded : ∃ b, ∀ σ, P σ ≤ b
  compact : HasCompactSupport P

def shift (P : D → ℝ) (τ σ : D) : ℝ := P (σ * τ⁻¹)

def adjointProfile (P : D → ℝ) (σ : D) : ℝ := (expo σ)⁻¹ * P σ⁻¹

def composite (B C : D → ℝ) (ρ : D) : ℝ := sSup {r | ∃ σ τ, σ * τ = ρ ∧ 0 < B σ ∧ 0 < C τ ∧ r = B σ + (expo σ)⁻¹ * C τ}

def Inside (P Q : D → ℝ) : Prop := ∃ δ > 0, ∃ V ∈ 𝓝 (1 : D), ∀ σ, 0 < P σ → ∀ α ∈ V, ∀ β ∈ V, P σ + δ ≤ Q (α * σ * β)

structure Disc [VComplete F] (S : Scaling F D) where
  residue : ConstResidue F
  T : Space F
  jets : (D → ℝ) → Jets T
  measure {P} : IsProfile P → ∀ a : Expr T, Len ⊤ (span (𝒪 F)ᵐᵒᵖ ((jets P).ker ∪ range a.on)) =
    ∫⁻ σ, .ofReal (P σ) * len (a.value (S.move σ (.id F)) (.id F) : F) ∂haar D
  ker_shift {P} : IsProfile P → ∀ τ, (S.int τ ∘ ·) '' (jets P).ker = (jets (shift P τ)).ker
  ker_max {P Q} : IsProfile P → IsProfile Q → (jets (P ⊔ Q)).ker = (jets P).ker ∩ (jets Q).ker
  symmetry {g h : 𝔖} {P} : g • T.sites ⫫ h • T.sites → IsProfile P →
    T.subst g h (jets P).ker ⊑ flip '' T.subst h g (jets (adjointProfile P)).ker ∧ flip '' T.subst h g (jets (adjointProfile P)).ker ⊑ T.subst g h (jets P).ker
  binomial {g h : 𝔖} {A B C P} : g • T.sites ⫫ h • T.sites → IsProfile A → IsProfile B → IsProfile C → IsProfile P → Inside (composite B C) P →
    T.tensor g h (jets P).ker (jets A).ker ⊑ T.subst g h (jets B).ker ∪ T.tensor g h univ (jets (A + C)).ker

variable [VComplete F] {S : Scaling F D} (Δ : Disc S)

structure Disc.IsGreen (x y : Point c) (μ : Measure D) : Prop where
  pole (σ : D) : x = S.move σ y → μ {σ} = ∞
  finite (σ : D) : x ≠ S.move σ y → μ.FiniteAtFilter (𝓝 σ)
  crossings (B P : Profile D) : Len ⊤ (span (𝒪 E)ᵐᵒᵖ ((Δ.jets B).kerAt x ∪ (Δ.jets P).kerAt y)) = ∫⁻ σ, .ofReal (B.adj.conv P σ) ∂μ

def Disc.green (x y : Point c) : Measure D := Classical.epsilon (Δ.IsGreen x y)

def Disc.crossing : Measure D := (Δ.green (.id F) (.id F)).restrict {1}ᶜ

end QuaternionForms.DiscComparison
