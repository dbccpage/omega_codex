import Gln.GaussianModel.TensorProducts.FibreProduct.ToricInequalities.Defs
import Gln.GaussianModel.TensorProducts.FibreProduct.Rational
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Main

noncomputable section
namespace GaussianTensorProducts.Product
open Grand NumberField FormsAsCovers.Tube OverRat
open FormsAsCovers.Graph (base Pair LivesOn Sized)

variable {n d : ℕ}

namespace Equation
variable [HasField n] [OverRat n]

theorem age_eq (b : Module.Basis (Fin (fdeg n)) ℤ (𝓞 (Fld n))) {v : Fin n → ℤ} {i : Fin (frank n)}
    (h : ∀ p, v (restrictionIndexEquiv n p) = b.repr ((Pi.single i 1 : Fin (frank n) → 𝓞 (Fld n)) p.1) p.2) (c : Chain n) : age c v = age c (Pi.single (restrictionIndexEquiv n (i, 0)) 1) := by
  have e : v = b.repr 1 0 • Pi.single (restrictionIndexEquiv n (i, 0)) 1 := funext <| (restrictionIndexEquiv n).surjective.forall.2 fun ⟨j, a⟩ => by
    obtain rfl := Subsingleton.elim a 0
    by_cases k : j = i <;> simp [h, k]
  have u : intEquiv n (b 0) • b.repr 1 0 = 1 := by rw [← Finsupp.smul_apply, ← map_smul, zsmul_one, cast_intEquiv]; simp
  obtain u | u := Int.isUnit_iff.1 (.of_mul_eq_one_right _ u) <;> simp [e, u, FormsAsCovers.Tests.Flat.age_neg]

theorem obeys_of_tropical {c : Chain n} {τ} (t : Tropical c τ) : Obeys c τ := fun g s => by
  obtain ⟨h, d, e⟩ := exists_view g
  have w (c : Chain n) (i) : term c i = window c (restrictionIndexEquiv n (i, 0)) :=
    congrArg₂ (duration c + · + ·) (age_eq _ ((coords n).vec_restrictionIndexEquiv _) _) (age_eq _ ((coords n).covec_restrictionIndexEquiv _) _)
  obtain ⟨⟨i, a⟩, b⟩ := t h (linear h) (e c ▸ s)
  simp only [e, w, position, d] at a b
  refine ⟨⟨_, a⟩, (restrictionIndexEquiv n).surjective.forall.2 fun ⟨j, k⟩ l => ?_⟩
  obtain rfl := Subsingleton.elim k 0
  obtain ⟨i, ne, l⟩ := b j l
  exact ⟨_, by simpa using ne, l⟩

def toPair {p : Chain n × Chain (base n)} (h : SameLegs p) : Pair n := ⟨p.1, p.2, isFixed _, isFixed _,
  fun a => let ⟨k, e⟩ := exists_rat a.1; ((p.2.fieldAnomaly_rat e).trans (congrFun h.1.symm k)).trans (p.1.fieldAnomaly_rat e).symm,
  fun a => let ⟨k, e⟩ := exists_rat a.1; ((p.2.fieldMirror.fieldAnomaly_rat e).trans (by simp [h.2])).trans (p.1.fieldMirror.fieldAnomaly_rat e).symm⟩

theorem sameLegs (p : Pair n) : SameLegs (p.chain, p.det) :=
  have key {c : Chain n} {b : Chain (base n)} (h : ∀ a : (Fld n)ˣ, b.fieldAnomaly a = c.fieldAnomaly a) : c.anomaly = b.anomaly := funext fun k => by
    obtain rfl | z := eq_or_ne k 0
    · simp [Chain.anomaly, Chain.shrink]
    · exact ((c.fieldAnomaly_rat rfl).symm.trans (h (.mk0 k (Rat.cast_ne_zero.2 z))).symm).trans (b.fieldAnomaly_rat rfl)
  ⟨key p.first, by simpa only [OverRat.fmirror_eq_mirror] using key p.second⟩

end Equation

theorem livesOn_obeys (two : 2 ≤ n) (one : d = 1) {Y : Numbers (Exponent n × Exponent d) (2 * n)} {Q} (q : IsPolytope Q)
    (big : 0 < Y.num (Chow.of Q ^ (2 * n))) (size : ∃ C, ∀ φ, Place.Below Y (2 * n - 1) Q (fun G => |G φ|) (C * cheb φ))
    (h : LivesOn Y (pairVal '' {p | SameLegs p})) : LivesOn Y (pairVal '' {p | SameLegs p ∧ Obeys p.1 (densityTime p.2)}) := by
  have : NeZero n := ⟨by omega⟩
  obtain rfl : d = base n := one.trans (OverRat.out n).symm
  obtain ⟨C, size⟩ := size
  obtain ⟨k, a, b⟩ := ((FormsAsCovers.Graph.JointVariety.eventually_chebNorm_le n).and (FormsAsCovers.Graph.JointVariety.eventually_chebNorm_le (base n))).exists
  have s : Sized (n := n) Y := ⟨Q, q, big, ⟨k, |C| * k, fun φ => (size φ).mono q <| mul_assoc |C| _ _ ▸
    mul_le_mul (le_abs_self C) ((add_le_add (a _) (b _)).trans_eq (mul_add ..).symm) (add_nonneg (Test.chebNorm_nonneg _) (Test.chebNorm_nonneg _)) (abs_nonneg C)⟩,
    C, fun φ => by simpa [cheb, Test.chebNorm] using! size (0, φ)⟩
  refine (s.discard (S := FormsAsCovers.Graph.tropical n) (h.mono ?_) fun P _ => FormsAsCovers.Graph.almost_tropical P two).1.mono ?_
  · exact Set.image_subset_iff.2 fun p m => ⟨Equation.toPair m, rfl⟩
  · exact Set.image_subset_iff.2 fun p m => ⟨_, ⟨Equation.sameLegs p, Equation.obeys_of_tropical (graph_eq p.det ▸ m)⟩, rfl⟩

end GaussianTensorProducts.Product
