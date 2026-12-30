import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.GradedModules
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations Filter

variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S] {D D₀ : ι → ℕ}

variable (ι S) in
structure Pencils where
  sec : (ι → ℕ) → AddSubgroup S
  one_mem : 1 ∈ sec 0
  mul_mem {a b s t} : s ∈ sec a → t ∈ sec b → s * t ∈ sec (a + b)
  ϖ : S
  ϖ_mem : ϖ ∈ sec 0
  x : ι → Fin 2 → S
  x_mem (k c) : x k c ∈ sec (Pi.single k 1)
  generates : ∀ᶠ a in atTop, ∀ k, ∀ s ∈ sec (a + Pi.single k 1), ∃ t : Fin 2 → S, (∀ c, t c ∈ sec a) ∧
    ∃ r ∈ sec (a + Pi.single k 1), s = ∑ c, x k c * t c + ϖ * r

variable (R : Pencils ι S)

structure Heart (E : Graded R.sec D) [Complete E.L] (d : ι → ℕ) (δ : ℝ) where
  bot_eq (a) : E.bot a = ⊥
  regular : E.Regular R.x
  Low (a : ι → ℕ) (θ : ℝ) (A B : E.L.Sub Unit) : Prop
  low_le {a θ A B} : Low a θ A B → a ≤ d ∧ A ≤ E.top a ∧ B ≤ E.top a
  low_mono {a θ θ' A A' B B'} : Low a θ A B → θ ≤ θ' → B ≤ B' → B' ≤ E.top a → A ⊔ B' = A' ⊔ B' → Low a θ' A' B'
  low_trans {a θ A B C} : θ ∈ Set.Icc (-3) 1 → C ≤ B → B ≤ A → Low a θ A B → Low a θ B C → Low a θ A C
  low_isLUB {a θ A B s} : a ≤ d → B ≤ E.top a → IsLUB s A → (∀ X ∈ s, Low a θ X B) → Low a θ A B
  low_image {a e b θ A B s} : a + e = b → b ≤ d → s ∈ R.sec e → Low a θ A B → Low b θ ((E.act a b s).image A) ((E.act a b s).image B)
  Good : ((ι → ℕ) → E.L.Sub Unit) → Prop
  good_bot : Good ⊥
  le_top {F} : Good F → F ≤ E.top
  generated {F a k} : Good F → a + Pi.single k 1 ≤ D →
    F (a + Pi.single k 1) = (E.act a (a + Pi.single k 1) (R.x k 0)).image (F a) ⊔ (E.act a (a + Pi.single k 1) (R.x k 1)).image (F a)
  saturated {F a k y} : Good F → a + Pi.single k 1 ≤ D → y ∈ E.top a → (∀ c, E.act a (a + Pi.single k 1) (R.x k c) y ∈ F (a + Pi.single k 1)) → y ∈ F a
  exists_good {a X} : Low a 1 X ⊥ → (∀ A, Low a (-3) A X → A ≤ X) → ∃ F, Good F ∧ F a = X
  low_twist {F F' a b θ} : Good F → Good F' → F a ≤ F' a → b ≤ d → θ ∈ Set.Icc (-3) 1 → Low a θ (F' a) (F a) → Low b (θ + δ) (F' b) (F b)

variable {R} {E : Graded R.sec D} [Complete E.L] {d : ι → ℕ} {δ : ℝ} (H : Heart R E d δ)

def Heart.High (a : ι → ℕ) (θ : ℝ) (X : E.L.Sub Unit) : Prop := X ≤ E.top a ∧ ∀ A, H.Low a θ A X → A ≤ X

structure Heart.Near (A : E.Sub) (F : (ι → ℕ) → E.L.Sub Unit) (ε : ℝ) : Prop where
  good : H.Good F
  low : ∃ X ≤ A.obj 0, H.Low 0 0 X ⊥ ∧ exc (F 0) X ≤ ε
  high : ∃ X ≥ A.obj d, H.High d (-1) X ∧ exc X (F d) ≤ ε

structure Fits (b v D : ι → ℕ) : Prop where
  pos (k) : 0 < v k ∧ 0 < b k
  narrow : 1000 * ∑ k, (v k / b k : ℝ) ≤ 1
  short : 1000 * ∑ k, (D k / v k : ℝ) ≤ 1

def charge {E₀ : Graded R.sec D₀} (A : E₀.Sub) (v a : ι → ℕ) : ℝ := (multiaffineInterpolant (fun c => A.graded.rank (corner c)) fun k => a k + v k * Complex.I).re

end SteinbergRankThree.Picard.Slices
