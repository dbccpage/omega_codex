import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.Defs

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter
variable {A₀ A : Multi} {n q : ℕ} [NeZero n] {Y : Type}

abbrev Origins₃.ballAt (O : Origins₃ A) (u : ℕ → ℕ) (B : Ball) (s : Fin q → Finset (Fin n)) (a : Fin q) : NS ((A.upow (nestedTupleUltrafilter n q)).scaled u n) :=
  (A.centre n q a).ns (O.ball u (s a) B)

structure Sections₃ (O : Origins₃ A₀) (base : A₀.Hom A) (u : ℕ → ℕ) (B : Ball) (s : Fin q → Finset (Fin n)) (t : Y → Fin q → ℕ)
    (ν : Y → NS ((A.upow (nestedTupleUltrafilter n q)).scaled u n)) (η Λ : ℝ) where
  labels : Ideals (A₀.upow (nestedTupleUltrafilter n q)) u n Y
  cls_labels (y) : NS.cls ((A.upow (nestedTupleUltrafilter n q)).scaled u n) (fun i => (base.upow _).sys (labels.sys y i)) =
    ∑ a, (t y a : ℝ) • ((A.diag _).ns ((O.map base).whole u {0} B) - (O.map base).ballAt u B s a)
  idle (y) (j : Fin n) : 0 < j.1 → (A₀.upow (nestedTupleUltrafilter n q)).fibre u (labels.sys y) j = 0
  sections : Ideals (A.upow (nestedTupleUltrafilter n q)) u n Y
  apart : Disjoint labels.sites sections.sites
  sourceInfBound (y y') : letI b := MultiSurfaceFunctions.map n (base.upow (nestedTupleUltrafilter n q)).emb; letI Z (y y' i) := sections.source y i ⊓ b (labels.source y' i)
    NS.cls ((A.upow (nestedTupleUltrafilter n q)).scaled u n) (fun i => sys (Z y y' i ⊔ Z y' y i) (sections.kernel i ⊔ b (labels.kernel i))) ≤
      NS.cls _ (fun i => (base.upow _).sys (labels.sys y' i)) + ν y
  smooth : ∀ᶠ i in hyperfilter ℕ, ∃ X, ∃ μ ∈ Set.Icc 1 Λ, letI V := (A.upow (nestedTupleUltrafilter n q)).var n
    Label.Absorbs V.const V.field η μ X (sys (sections.whole i) (sections.kernel i))

def HasSections₃ (O : Origins₃ A₀) (base : A₀.Hom A) (u : ℕ → ℕ) (B : Ball) (lam : ∀ j : Fin n, (A.S j).SystemClass₂) (v : ℝ) (C P M : ℕ) : Prop :=
  ∀ ⦃q : ℕ⦄ ⦃Y : Type⦄ [Finite Y] [Nonempty Y] (s : Fin q → Finset (Fin n)) (l : Fin q → ℕ) (t : Y → Fin q → ℕ), q ≤ P → (∀ a, 0 ∈ s a ∧ 0 < l a) →
    (∀ y a, t y a ≠ 0 → s a = {0}) → (∀ y y', ∑ a, t y a = ∑ a, t y' a) → (∀ y a, C * (l a + t y a) ≤ M) →
    letI ν (y) := (M : ℝ) • ∑ j, (A.upow (nestedTupleUltrafilter n q)).pullback u j ((A.diag _).cl j (lam j)) - ∑ a, (l a + t y a : ℝ) • (O.map base).ballAt u B s a
    (∀ y, (ν y).Nef) → (∀ y, (M ^ 2 : ℝ) ^ n / P ≤ (ν y).vol) →
    (∀ y, (ν y).vol ≤ (M ^ 2 * v) ^ n - ∑ a, (M ^ 2 * v) ^ (s a)ᶜ.card * ((l a + t y a : ℝ) ^ 2) ^ (s a).card * O.mass u (s a) B) →
    Nonempty (Sections₃ O base u B s t (fun y => ν y + (10 * M / P : ℝ) • NS.H _) (1 / P) (P ^ (C * n ^ 2)))

end RankTwoForms.Hybrid
