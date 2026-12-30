import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Degeneration

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset
variable {A₀ A : Multi} {n : ℕ} {u : ℕ → ℕ} {J β : Type} [Fintype J] {k : Lin} [Tensor k]

structure Sheaf (n : ℕ) (k : Lin) [Tensor k] (J : Type) where
  graded : ℕ → J → k.Sub Unit
  sub : ℕ → (MultiSurfaceFunctions n k).Sub Unit

namespace Sheaf

def corank (X : Sheaf n k J) : ℝ := limUnder (hyperfilter ℕ) fun i => exc (MultiSurfaceFunctions.const n k (univ.sup (X.graded i))) (X.sub i)

variable (X : Sheaf n A.k J) (L : Ideals A₀ u n J) (f : A₀.Hom A)

def twisted (i : ℕ) : Sys (MultiSurfaceFunctions n A.k) :=
  sys (univ.sup fun j => MultiSurfaceFunctions.const n _ (X.graded i j) ⊓ MultiSurfaceFunctions.map n f.emb (L.source j i)) (X.sub i ⊔ MultiSurfaceFunctions.map n f.emb (L.kernel i))

structure Fits (W : Partition A₀.k J) (R : Set Site) : Prop where
  le_event (i j) : X.graded i j ≤ f.emb (W j)
  le (i) : X.sub i ≤ MultiSurfaceFunctions.const n _ (univ.sup (X.graded i))
  pos : 0 < X.corank
  rational : (A.scaled u n).Rational (X.twisted L f)
  apart : Disjoint L.sites R
  off_event : W.In (On (L.sites ∪ R)ᶜ)
  off_graded (i j) : On (L.sites ∪ R)ᶜ (X.graded i j)
  off_sub (i) : On (L.sites ∪ R)ᶜ (X.sub i)

end Sheaf

def Tower.Narrows {base : A₀.Hom A} {lam : ∀ j : Fin n, (A.S j).SystemClass₂} {η Λ} (T : Tower base lam β η Λ) (θ : ℝ) : Prop :=
  ∀ R : Set Site, R.Countable → R.Infinite → letI b := base.upow T.𝒰; ∃ δ : Deg b.emb b.emb R,
    ∀ {J : Type} [Fintype J] {L : Ideals _ T.u n J} {X : Sheaf n _ J} {W} {y : J → β → Bool}, (∀ j, L.sys j = T.labels.sys (y j)) → X.Fits L b W R → ∀ p,
      (limUnder (hyperfilter ℕ) fun i => HardSubspace₂.width ((W.image ((MultiSurfaceFunctions.const n _).comp b.emb).toEmb).map (y · p)) (δ.upow _ (X.sub i))) ≤
        θ * (X.corank * (T.curve base lam ⟨_, Multi.id _, X.twisted L b⟩ - T.height))

end RankTwoForms.Hybrid
