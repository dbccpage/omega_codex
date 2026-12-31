import Gln.GaussianModel.TensorProducts.FibreProductData
import Gln.GaussianModel.AllRanks.HodgeSign.Defs
import Gln.GaussianModel.AllRanks.Defs.Shtukas
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.Defs

noncomputable section
namespace GaussianTensorProducts.Product
open Grand FormsAsCovers.Graph Filter
open Chow (of)

attribute [local instance] ratField

structure Single (n : ℕ) [NeZero n] where
  numbers : Numbers (Exponent n) (2 * frank n)
  signed : numbers.Signed
  places : ∃ k, ∀ φ : ℕ → Exponent n, Summable (fun i => (φ i).gauge k) → numbers.SeesChains φ
  act (h : linearGL n) (Δ : Fin (2 * frank n) → Val (Exponent n) → ℝ) : (∀ i, IsPolytope (Δ i)) →
    numbers.num (∏ i, of fun G => Δ i (G.comp (DistribSMul.toAddMonoidHom (Exponent n) h.1))) = 𝔸.absDet h.1 ^ frank n * numbers.num (∏ i, of (Δ i))
  exceptional : 2 ≤ n → ∃ k, ∀ φ : ℕ → Exponent n, Summable (fun i => (φ i).gauge k) →
    ∃ (c : Chain n) (m : ℝ), c.IsFixed ∧ c.HasMajorant φ m ∧ c.InTube ∧ numbers.SeesChain φ c
  fibre : ∃ (Z Z' : Val (Exponent n) → ℝ) (H : Fin (2 * (n - 1)) → Val (Exponent n) → ℝ), IsPolytope Z ∧ IsPolytope Z' ∧ (∀ a, IsPolytope (H a)) ∧
    (∀ c : Chain n, Z c.val = Real.log 2 * c.z ∧ Z' c.val = Real.log 2 * c.mirror.z) ∧ numbers.num (of Z * of Z' * ∏ a, of (H a)) ≠ 0

variable {J : Type} [Fintype J] [DecidableEq J] (r : J → ℕ)

abbrev Exps := ∀ j, Exponent (r j)

abbrev Tuple := ∀ j, Chain (r j)

abbrev inj (j) : Exponent (r j) →+ Exps r := AddMonoidHom.single (fun j => Exponent (r j)) j

variable {r}

def val (c : Tuple r) : Val (Exps r) := ∑ j, (c j).val.comp (Pi.evalAddMonoidHom _ j)

omit [DecidableEq J] in
theorem val_apply (c : Tuple r) (φ) : val c φ = ∑ j, (c j).val (φ j) := by simp [val]

@[simp] theorem val_single (c : Tuple r) (j φ) : val c (Pi.single j φ) = (c j).val φ := by
  rw [val_apply, Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp), Pi.single_eq_same]

@[simp] theorem val_comp (c : Tuple r) (j) : (val c).comp (inj r j) = (c j).val := AddMonoidHom.ext (val_single c j)

structure Matched (c : Tuple r) : Prop where
  anomaly (i j : J) : (c i).anomaly = (c j).anomaly
  anomaly' (i j : J) : (c i).mirror.anomaly = (c j).mirror.anomaly
  whole (j : J) : FormsAsCovers.Boundary.Bars.Whole (c j)

structure Good (o : J) (c : Tuple r) : Prop extends Matched c where
  obeys {j : J} {q : ℕ} : 2 ≤ r j → 0 < (c o).zp q → Obeys (c j) (densityTime (c o))

variable [∀ j, NeZero (r j)]

structure Geometry (S : Set (Tuple r)) where
  Y : Numbers (Exps r) (2 * half r)
  powers : Sign.HasPowers Y
  steady : Sign.IsSteady Y
  Q : Val (Exps r) → ℝ
  polytope : IsPolytope Q
  big : 0 < Y.num (of Q ^ (2 * half r))
  size : ∃ k C, ∀ j (φ : Exponent (r j)), Place.Below Y (2 * half r - 1) Q (fun G => |G (inj r j φ)|) (C * φ.gauge k)
  lives : LivesOn Y (val '' S)
  own (j : J) : Single (r j)
  ruzsa (j : J) (A B R) : IsPolytope A → IsPolytope B → IsPolytope R → 0 ≤ A → 0 ≤ B → 0 ≤ R → 0 < (own j).numbers.num (of A ^ (2 * r j)) →
    Y.num ((Chow.map (inj r j) (of B) + of R) ^ (2 * half r)) ≤ Y.num ((Chow.map (inj r j) (of A) + of R) ^ (2 * half r)) /
      (own j).numbers.num (of A ^ (2 * r j)) * (own j).numbers.num ((of A + of B) ^ (2 * r j))

end GaussianTensorProducts.Product
