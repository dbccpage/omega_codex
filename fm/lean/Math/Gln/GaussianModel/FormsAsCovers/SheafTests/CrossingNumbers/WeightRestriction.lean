import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.DeepTube

namespace FormsAsCovers.Tests.Patch
open Space
open MvPolynomial (X)
variable {P Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} (π : Patch Y k Λ) (ψ : Weight Λ) {S u v z : P → ℝ} {ζ : Poly P}
  (d : S ∈ Y.Div) (l : Below π.e z) (a : u ∈ Y.small .univ π.e)
include d l a

theorem move_rel (b : v ∈ Y.small .univ π.e) (m : ζ ∈ Ideal.span (X '' Y.small .univ π.e)) :
    (ζ * X v) • Y.rel z S (weigh π.label ψ u) = (ζ * X (weigh π.label ψ v)) • Y.rel z S u := by
  induction m using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ e e' => simp only [add_mul, add_smul, e, e']
  | smul _ _ _ e => rw [smul_mul_assoc, smul_mul_assoc, smul_assoc, smul_assoc, e]
  | mem _ m =>
    obtain ⟨x, c, rfl⟩ := m
    have R := isRel (z := z) d
    have be {u} (a : u ∈ Y.small .univ π.e) := (mem_small.1 a).2
    have s {u} (a : u ∈ Y.small .univ π.e) := mem_small.2 ⟨a.1, (be a).trans l⟩
    have move {u v x} (a : u ∈ Y.small .univ π.e) (b : v ∈ Y.small .univ π.e) (c : x ∈ Y.small .univ π.e) :
        (X (weigh π.label ψ u) * X v : Poly P) • Y.rel z S x = (X u * X (weigh π.label ψ v) : Poly P) • Y.rel z S x := by
      obtain ⟨r, n, le⟩ := be c
      rw [mul_comm (X u), ← sub_eq_zero, ← sub_smul]
      refine R.null (s c) (null_of_le (D := π.e) ?_ (r + 1) fun p _ => inf_le_right.trans ((le p).trans (mul_le_mul_of_nonneg_right (by simp) (π.isLabel.nonneg p))))
      refine π.isLabel.null (((π.isLabel.label_constant_weigh ψ a.1 (be a)).mul (X v)).sub ((π.isLabel.label_constant_weigh ψ b.1 (be b)).mul (X u))) (fun _ _ => le_rfl)
        fun _ => ⟨_, Filter.univ_mem, ?_⟩
      rw [mul_right_comm, sub_self]; exact zero_mem _
    rw [mul_smul, R.swap (s b) (s (mem_small.2 ⟨π.isLabel.weigh_div ψ a.1 (be a), π.weigh_below ψ (be a) (be a)⟩)), ← mul_smul, ← move c a b, mul_smul,
      R.swap (s a) (s b), ← mul_smul, move c b a]

theorem move_rel_form (three : 3 ≤ k) (w i j) : π.form w i j • Y.rel z S (weigh π.label ψ u) = π.form (ψ * w) i j • Y.rel z S u := by
  have e (u) : weigh π.label (ψ * w) u = weigh π.label ψ (weigh π.label w u) := by ext; simp [weigh, mul_assoc]
  have x : X (π.a i) ∈ Ideal.span ((X : _ → Poly P) '' Y.small .univ π.e) := Ideal.subset_span ⟨_, mem_small.2 ⟨π.left.div i, π.below_a i⟩, rfl⟩
  have y : -X (π.b j) ∈ Ideal.span ((X : _ → Poly P) '' Y.small .univ π.e) := neg_mem (Ideal.subset_span ⟨_, mem_small.2 ⟨π.right.div j, π.below_b j⟩, rfl⟩)
  simp only [form, e, sub_smul, mul_comm (X _)]
  rw [π.move_rel ψ d l a (mem_small.2 ⟨π.weigh_b w j, π.weigh_below w (π.below_b j) (π.below_b j)⟩) (Ideal.pow_mem_of_mem _ y _ (by omega)),
    π.move_rel ψ d l a (mem_small.2 ⟨π.weigh_a w i, π.weigh_below w (π.below_a i) (π.below_a i)⟩)]
  rw [show k - 1 = k - 2 + 1 by omega, geom_succ']
  exact add_mem (Ideal.pow_mem_of_mem _ x _ (by omega)) (Ideal.mul_mem_right _ _ y)

end FormsAsCovers.Tests.Patch
