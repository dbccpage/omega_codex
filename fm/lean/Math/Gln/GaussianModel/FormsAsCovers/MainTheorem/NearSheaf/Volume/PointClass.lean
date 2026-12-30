import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.DegreeFormula

namespace FormsAsCovers.Summit.Near.Volume
open Filter FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves FormsAsCovers.Near.Cross
open MvPolynomial (X C)

variable {P Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} (π : Patch Y k Λ) {π' : Patch Y k Λ} {w w' : Weight Λ} {D U Z z r ξ : P → ℝ} {i j : Fin k}

noncomputable def dot (w : Weight Λ) : Tests.Poly P := X (weigh π.label w π.e) * X π.e ^ (2 * (k - 1) - 1)

def Linked (w : Weight Λ) (z : P → ℝ) : Prop := ∀ i j, X (π.e + π.a i + π.b j) ∈ Y.null ({p | w (π.label p) ≠ 0}.indicator z ⊓ π.piece i j)

theorem dot_mem (w) : dot π w ∈ MvPolynomial.supported ℝ Y.Div :=
  mul_mem (Algebra.subset_adjoin ⟨_, π.isLabel.weigh_div w π.isLabel.div (.of_le π.isLabel.nonneg le_rfl), rfl⟩) (pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ π.isLabel.div)) _)

theorem theta_top (link : X (π.e + π.a i + π.b j) ∈ Y.null (D ⊓ π.piece i j)) :
    X (π.a i) ^ (k - 1) * π.theta i j - C (factor (k - 1)) * X π.e ^ (2 * (k - 1)) ∈ Y.null (D ⊓ π.piece i j) := by
  have de := π.isLabel.div
  have a := null_mono (D' := D ⊓ π.piece i j) (π.left.pow de i) fun p _ => inf_le_right.trans (sub_le_sub_left le_sup_left _)
  have b := null_mono (D' := D ⊓ π.piece i j) (π.right.pow de j) fun p _ => inf_le_right.trans (sub_le_sub_left le_sup_right _)
  rw [← cls_eq_zero, cls_add (add_mem de (π.left.div i)) (π.right.div j), cls_add de (π.left.div i), add_assoc, add_eq_zero_iff_eq_neg] at link
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' π.two_le
  simp only [Space.mem_null, Patch.theta, map_sub, map_mul, map_pow, map_neg, map_geom, mk_X, mk_C, sub_eq_zero] at a b ⊢
  rw [link, (even_two_mul _).neg_pow]
  exact pow_mul_geom (m := m + 1) a b

theorem cls_mul_dot (d : U ∈ Y.Div) (b : Below U π.e) : Y.cls D U * Y.toChow D (dot π w) = Y.cls D (weigh π.label w U) * Y.cls D π.e ^ (2 * (k - 1)) := by
  have lab := π.isLabel
  have e := Space.mem_null.1 <| X_mul_mem (D := D) (lab.null (((lab.label_constant_weigh w lab.div (.of_le lab.nonneg le_rfl)).mul (X U)).sub ((lab.label_constant_weigh w d b).mul (X π.e)))
    (fun p _ => inf_le_right.trans (abs_of_nonneg (lab.nonneg p)).le) fun x => ⟨_, univ_mem, by convert Ideal.zero_mem _; ring⟩) lab.div
  obtain ⟨m, x⟩ : ∃ m, 2 * (k - 1) = m + 1 + 1 := ⟨2 * (k - 2), by have := π.two_le; omega⟩
  simp only [dot, x, Nat.add_sub_cancel, map_sub, map_mul, map_pow, mk_X] at e ⊢
  linear_combination Y.cls D π.e ^ m * e

namespace Linked
variable {π} (h : Linked π w z)
include h

theorem far_eq (d : Z ∈ Y.Div) (le : Z ≤ z) (xi : ∀ i j, X ξ - X (π.a i) ∈ Y.null (π.piece i j)) : ∀ᶠ T in Y.rich, ∀ ⦃a χ t⦄, T.IsTest (T.LiesOn Z) a χ →
    π.IsFar T w Z χ t → ∀ M, T.LiesOn Z M → T.LiesOn π.e M → T.op (X ξ ^ (k - 1)) t M = factor (k - 1) * T.op (dot π w) χ M := by
  have lab := π.isLabel
  have null (i j) : π.form w i j * X ξ ^ (k - 1) - dot π w * C (factor (k - 1)) ∈ Y.null (Z ⊓ π.e ⊓ π.piece i j) := by
    refine lab.null (((π.freezes_form w i j).mul _).sub (((lab.label_constant_weigh w lab.div (.of_le lab.nonneg le_rfl)).mul _).mul _)) (fun _ _ => inf_le_left.trans inf_le_right) fun x => ?_
    by_cases ne : w x = 0; · exact ⟨_, univ_mem, by simp [ne]⟩
    refine ⟨_, w.continuous.continuousAt.eventually_ne ne, null_mono (D := {p | w (π.label p) ≠ 0}.indicator z ⊓ π.piece i j) ?_ fun p q => ?_⟩
    · have a := theta_top π (h i j)
      have b := null_mono (D' := {p | w (π.label p) ≠ 0}.indicator z ⊓ π.piece i j) (xi i j) fun _ _ => inf_le_right
      obtain ⟨m, e⟩ : ∃ m, 2 * (k - 1) = m + 1 := ⟨2 * k - 3, by have := π.two_le; omega⟩
      simp only [Space.mem_null, e, Nat.add_sub_cancel, map_sub, map_mul, map_pow, mk_X, sub_eq_zero] at a b ⊢
      rw [b]; linear_combination Y.toChow _ (C (w x)) * a
    have m := (indicator_pos.1 q).1
    exact (Set.indicator_of_mem m _).trans_le (min_le_min_right _ (inf_le_left.trans ((le p).trans (Set.indicator_of_mem m z).ge)))
  filter_upwards [eventually_cover (fun x : Fin k × Fin k => π.piece x.1 x.2) (inf_div d lab.div) (fun _ => π.piece_div _ _) 1
    fun p _ => let ⟨i, j, e⟩ := π.exists_piece p; ⟨(i, j), by simp [e]⟩, eventually_inf d lab.div,
    eventually_all.2 fun x : Fin k × Fin k => eventually_null (null x.1 x.2) (inf_div (inf_div d lab.div) (π.piece_div _ _))] with T cover inf null a χ t test far M x y
  have q := T.thick_liesOn Z
  refine sub_eq_zero.1 (cover _ (((q.additive_op far.1 (X ξ ^ (k - 1))).sub ((q.additive_op test.1 (dot π w)).smul (factor (k - 1)))).mono
    fun _ m => m.mono fun _ _ => inf_le_left) (fun x N m => ?_) M (inf M x y))
  have down N (m : T.LiesOn (Z ⊓ π.e ⊓ π.piece x.1 x.2) N) : T.LiesOn Z N := m.mono fun _ _ => inf_le_left.trans inf_le_left
  rw [Pi.sub_apply, (q.and (thick_liesOn _)).op_congr (fun _ m => far.cycle m.1 m.2) _ ⟨down N m, m.mono fun _ _ => inf_le_right⟩, ← null x (test.mono down) m,
    mul_comm (dot ..), mul_comm (π.form ..), map_sub, LinearMap.sub_apply, op_mul, op_mul, op_C]; rfl

theorem pow_null (dU : U ∈ Y.Div) (dr : r ∈ Y.Div) (b : Below U π.e) (le : ∀ p, 0 < z p → 0 < π.e p → U p ≠ 0 → r p ≠ 0 → w (π.label p) ≠ 0 ∧ |r p| ≤ π.main p) :
    Y.cls z U * (Y.cls z r * Y.cls z π.e ^ (2 * (k - 1))) = 0 := by
  obtain ⟨c, c0, l⟩ := b
  suffices X π.e ^ (2 * (k - 1)) ∈ Y.null (z ⊓ |U| ⊓ |r|) by simpa [Space.mem_null] using X_mul_mem (X_mul_mem this dr) dU
  refine null_cover (fun x : Fin k × Fin k => π.piece x.1 x.2) (fun _ => π.piece_div _ _) c
    (fun p _ => let ⟨i, j, e⟩ := π.exists_piece p; ⟨(i, j), inf_le_left.trans (inf_le_right.trans (e ▸ l p))⟩) (fun ⟨i, j⟩ => ?_) c0
  have a := null_inf (F := π.main) (theta_top π (h i j))
  replace a := (Submodule.sub_mem_iff_right (Y.null _) (Ideal.mul_mem_left _ _ (null_mono (π.theta_null i j) fun _ _ => min_le_min_right _ inf_le_right))).1 a
  refine null_mono ((Ideal.unit_mul_mem_iff_mem _ ((factor_ne _).isUnit.map C)).1 a) fun p q => ?_
  simp only [Pi.inf_apply, Pi.abs_apply, lt_min_iff, abs_pos] at q ⊢
  obtain ⟨x, y⟩ := le p q.1.1.1 (q.2.trans_le (π.piece_le _ _ p)) q.1.1.2 q.1.2
  simp [x, y]

theorem dot_dot (h' : Linked π' w' z) (d : U ∈ Y.Div) (b : Below U π.e) (b' : Below U π'.e)
    (same : ∀ p, 0 < z p → 0 < π.e p → 0 < π'.e p → w (π.label p) ≠ 0 → w' (π'.label p) ≠ 0 → π'.e p ≤ π.e p + π.main p ∧ π.e p ≤ π'.e p + π'.main p) :
    X U * (dot π' w' * dot π w) - X (weigh π.label w (weigh π'.label w' U)) * X (π.e ⊓ π'.e) ^ (4 * (k - 1)) ∈ Y.null z := by
  have d' := π'.isLabel.weigh_div w' d b'
  have c := π'.weigh_below w' b' b
  have dV := π.isLabel.weigh_div w d' c
  have du := inf_div π.isLabel.div π'.isLabel.div
  have on (p) (q : 0 < z p) (n : weigh π.label w (weigh π'.label w' U) p ≠ 0) := by
    have pos {e} : Below U e → 0 < e p := fun ⟨c, z, l⟩ => pos_of_mul_pos_right ((abs_pos.2 (right_ne_zero_of_mul (right_ne_zero_of_mul n))).trans_le (l p)) z
    exact same p q (pos b) (pos b') (left_ne_zero_of_mul n) (left_ne_zero_of_mul (right_ne_zero_of_mul n))
  have e₁ := h.pow_null dV (sub_mem π'.isLabel.div du) (π.weigh_below w c c) fun p q _ n =>
    fun r => ⟨left_ne_zero_of_mul n, by have := (on p q n).1; dsimp at r ⊢; clear * - this r; grind⟩
  have e₂ := h'.pow_null dV (sub_mem π.isLabel.div du) (π.weigh_below w c (π'.weigh_below w' b' b')) fun p q _ n =>
    fun r => ⟨left_ne_zero_of_mul (right_ne_zero_of_mul n), by have := (on p q n).2; dsimp at r ⊢; clear * - this r; grind⟩
  have e₃ := cls_mul (D := z) (fun p _ => by dsimp; grind) (sub_mem π.isLabel.div du) (sub_mem π'.isLabel.div du)
  simp only [cls_sub (Patch.isLabel _).div du] at e₁ e₂ e₃
  simp only [← toChow_eq, map_mul, map_pow, mk_X]
  rw [← mul_assoc, cls_mul_dot π' d b', mul_right_comm, cls_mul_dot π d' c, show 4 * (k - 1) = 2 * (k - 1) + 2 * (k - 1) by omega]
  generalize 2 * (k - 1) = m, Y.cls z (π.e ⊓ π'.e) = u, Y.cls z π.e = e, Y.cls z π'.e = e', Y.cls z (weigh π.label w _) = V at e₁ e₂ e₃
  obtain ⟨⟨x, a⟩, y, b⟩ := And.intro (sub_dvd_pow_sub_pow e u m) (sub_dvd_pow_sub_pow e' u m)
  linear_combination y * e₁ + x * e₂ - V * x * y * e₃ + V * u ^ m * a + V * (e ^ m - (e - u) * x) * b

end Linked
end FormsAsCovers.Summit.Near.Volume
