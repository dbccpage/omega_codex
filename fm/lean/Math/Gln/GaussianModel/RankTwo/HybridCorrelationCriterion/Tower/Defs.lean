import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Defs
import Gln.GaussianModel.RankTwo.Multipliers.CentresAndBalls
import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.LayerAbsorption

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Surf Multi Filter
variable {A₀ A : Multi} {n : ℕ} {u : ℕ → ℕ} {Y : Type}

structure Ideals (A : Multi) (u : ℕ → ℕ) (n : ℕ) (Y : Type) where
  (kernel whole : ℕ → (MultiSurfaceFunctions n A.k).Sub Unit)
  source : Y → ℕ → (MultiSurfaceFunctions n A.k).Sub Unit
  rational : (A.scaled u n).Rational fun i => sys (whole i) (kernel i)
  const (y i) : (A.var n).const (source y i)
  le (y i) : source y i ≤ whole i
  generate (y i) : whole i ≤ source y i ⊔ kernel i
  sites : Set Site
  countable : sites.Countable
  «on» (i) : On sites (kernel i) ∧ On sites (whole i) ∧ ∀ y, On sites (source y i)

def Ideals.sys (L : Ideals A u n Y) (y : Y) (i : ℕ) : Sys (MultiSurfaceFunctions n A.k) := Maass.sys (L.source y i) (L.kernel i)

def Ideals.test (L : Ideals A₀ u n Y) (f : A₀.Hom A) (y : Y) : A.Test n := ⟨A, A.id, fun i => f.sys (L.sys y i)⟩

structure Links (A₀ : Multi) (n : ℕ) where
  I : Type
  𝒰 : Ultrafilter I
  u : ℕ → ℕ
  pos (i) : 0 < u i
  top : Tendsto u (hyperfilter ℕ) atTop
  balls : (A₀.upow 𝒰).Test n → ℝ
  w : Fin n → ℝ
  nonneg : 0 ≤ w

def Links.curve (T : Links A₀ n) (g : A₀.Hom A) (α : ∀ j : Fin n, (A.S j).SystemClass₂) : (A.upow T.𝒰).Test n → ℝ :=
  (g.upow T.𝒰).curve T.balls + ∑ j, T.w j • slot T.u j ((A.diag T.𝒰).cl j (α j))

structure Tower (base : A₀.Hom A) (lam : ∀ j : Fin n, (A.S j).SystemClass₂) (β : Type) (η Λ : ℝ) extends Links A₀ n where
  isCurve (j : Fin n) {B : Multi} (g : A₀.Hom B) (a : ∀ i : Fin n, (B.S i).SystemClass₂) : 0 < j.1 → (∀ i, Nef (a i) ∧ ‖a i‖ ≤ 2) →
    (∀ i < j, dot (a i) (a i) = dot (lam i) (lam i)) → 1 / 2 ≤ dot (a j) (a j) → (∀ i > j, a i = (1, 0)) → toLinks.curve g a ∈ (B.upow 𝒰).curves u n
  labels : Ideals (A₀.upow 𝒰) u n (β → Bool)
  idle (y) (j : Fin n) : 0 < j.1 → (A₀.upow 𝒰).fibre u (labels.sys y) j = 0
  height : ℝ
  level (y) : toLinks.curve base lam (labels.test (base.upow 𝒰) y) = height
  bit : β → (A.upow 𝒰).Test n → ℝ
  isCurve_bit (p) (s : ℝ) : |s| = 1 → toLinks.curve base (fun j => if j.1 = 0 then lam j else (1, 0)) + s • bit p ∈ (A.upow 𝒰).curves u n
  gain (p y) : bit p (labels.test (base.upow 𝒰) y) = if y p then 1 else -1
  sections : Ideals (A.upow 𝒰) u n (β → Bool)
  apart : Disjoint labels.sites sections.sites
  towerSourceBound (y y') : letI b := MultiSurfaceFunctions.map n (base.upow 𝒰).emb; letI Z (y y' i) := sections.source y i ⊓ b (labels.source y' i)
    toLinks.curve base lam ⟨_, Multi.id _, fun i => sys (Z y y' i ⊔ Z y' y i) (sections.kernel i ⊔ b (labels.kernel i))⟩ ≤ height + η
  smooth : ∀ᶠ i in hyperfilter ℕ, ∃ X, ∃ μ ∈ Set.Icc 1 Λ, letI V := (A.upow 𝒰).var n
    Label.Absorbs V.const V.field η μ X (sys (sections.whole i) (sections.kernel i))

class Towers : Prop where
  out {K F : Ground} (_ : Origin K) (e : K.Hom F) {D : F.S.Prim} : D ≠ 0 → Nef (1 / 2, D) → Nef (1 / 2, -D) →
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (β : Type) [Fintype β], Fintype.card β ≤ ρ⁻¹ ^ n →
      ∀ {A₀ A : Multi} (base : A₀.Hom A) (low : ∀ j, K.Hom (A₀.ground j)) (high : ∀ j, F.Hom (A.ground j)),
        (∀ j, (base.ground j).comp (low j) = (high j).comp e) →
          ∃ lam, Nef lam ∧ ‖lam - (1, D)‖ ≤ ε ∧ Nonempty (Tower base (fun j : Fin n => (high j).cl lam) β (ρ ^ n) (2 ^ n ^ C))

end RankTwoForms.Hybrid
