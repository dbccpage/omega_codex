import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.GradedModules

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Curves
open Curve (sites)

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {M : Weights} {V : Type} [AddCommGroup V] [Module (UnitBallSubring₆ K) V] {e : ℕ}

structure Tests.Lattices (𝒯 : Tests K) (I : Finset (Curve 𝒯.B)) (S : Set Site) (φ : M.S →+* Module.End (UnitBallSubring₆ K) V) (ρ : State M (UnitBallSubring₆ K) e) where
  κ : Bop K → Module.End (UnitBallSubring₆ K) V
  κ_one : κ 1 = 1
  κ_add {a b : Bop K} : a.On S → b.On S → κ (a + b) = κ a + κ b
  κ_mul {a b : Bop K} : a.On S → b.On S → κ (a * b) = κ a * κ b
  commute {a : Bop K} (s) : a.On S → Commute (κ a) (φ s)
  Of : K.Sub Unit → Pieces φ → Prop
  stable {P A} (d) : Of P A → (A.obj d).map (κ (Bop.power K 1)) ≤ A.obj d
  size {P A} {B : Pieces φ} (n : ℕ) : Of P A → (∀ d, B.obj d = (A.obj d).map (κ (Bop.power K 1) ^ n)) →
    ∃ Q, Pieces.Presents Q A B ∧ Q.Good ∧ ρ.size Q = n * 𝒯.ν I P
  exists_of {P U} : 𝒯.Mem I P → On (sites I ∪ S \ U) P → U ⊆ S → ∃ A, Of P A ∧ ∀ a : Bop K, a.IntOn U → ∀ d, (A.obj d).map (κ a) ≤ A.obj d
  le {P Q A B} {a : Bop K} : Of P A → Of Q B → a.On S → (Bop.val a).image P ≤ Q → ∃ c : ℕ, ∀ d, (A.obj d).map (κ (Bop.power K 1) ^ c * κ a) ≤ B.obj d
  kill {P A} {a : Bop K} : Of P A → a.On S → (Bop.val a).image P = ⊥ → ∀ d, (A.obj d).map (κ a) = ⊥
  pair {P Q} : 𝒯.Pair I P Q → On (sites I ∪ S) P → On (sites I ∪ S) Q → ∃ A B C D T, Of P A ∧ Of Q B ∧ Of (P ⊓ Q) C ∧ Of (P ⊔ Q) D ∧ Of (I.inf 𝒯.V) T ∧
    C.obj = A.obj ⊓ B.obj ∧ D.obj = A.obj ⊔ B.obj ∧ A.obj ≤ T.obj ∧ ∀ d, ∀ x ∈ T.obj d, ∀ n : ℕ, (κ (Bop.power K 1) ^ n) x ∈ A.obj d → x ∈ A.obj d

end SteinbergRankThree.Bundles
