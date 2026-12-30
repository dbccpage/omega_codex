import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Group
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.SubgroupNoise

noncomputable section

open CatZeroCone EuclideanCone
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Traces.Points

open Boxes (move_mul_le move_inv move_relabel move_sum_left move_coneAdd_le)

variable (P : Points) {A : Type} [AddCommGroup A] [Finite A] (x x' z z' : P.Point A)

variable (A) in
def mirror : Equiv.Perm (A × A) := shearBy (fun a => a) * .prodComm A A * (shearBy fun a : A => a)⁻¹

theorem move_neg_le : P.move (.neg A) z ≤ 3 * P.shearDist (fun a => a) z z := by
  have swap : P.move (.prodComm A A) (P.sum z z) = 0 := by simp [move, relabel_prodComm]
  rw [← move_sum_left _ z z, show (Equiv.neg A).prodCongr (.refl A) =
    .prodComm A A * (shearBy fun a : A => a)⁻¹ * .prodComm A A * mirror A by ext <;> simp [mirror]]
  unfold mirror shearDist
  repeat grw [move_mul_le]
  simp only [move_inv, swap]
  linarith

theorem move_mirror_le :
    P.move (mirror A) (P.sum z z') ≤ P.shearDist (fun a => a) z' z + 3 * P.shearDist (fun a => a) z z := by
  grw [show mirror A = shear id * (Equiv.neg A).prodCongr (.refl A) by ext <;> simp [mirror, neg_add_eq_sub],
    move_mul_le, move_sum_left, move_neg_le, ← relabel_prodComm, 
    move_relabel (e := shearBy fun a => a) (e' := shear id) (.prodComm A A) fun _ => rfl]
  rfl

variable {P} in
theorem Pairing.exchange_le (β : P.Pairing) [β.IsLocal] : β.pair x z' + β.pair x' z ≤ β.pair x z + β.pair x' z' +
    ‖P.sum z z'‖ * P.shearDist (fun a => a) x x' + ‖P.sum x x'‖ * (P.shearDist (fun a => a) z z' +
      (P.move (mirror A) (P.sum z 0) + P.move (mirror A) (P.sum (P.neg A) z'))) := by
  let σ := shearBy fun a : A => a
  have a := (abs_sub_le_iff.1 (β.abs_pair_sub_le_right (P.sum x' x) (P.relabel σ⁻¹ (P.sum z z')) (P.sum z z'))).2
  rw [← move, move_inv, ← shearDist, β.pair_sum, ← β.pair_relabel (σ * Equiv.prodComm A A), ← relabel_mul,
    ← P.norm_relabel (.prodComm A A), P.relabel_mul σ, relabel_prodComm, ← mirror] at a
  have b := (abs_sub_le_iff.1 (β.abs_pair_sub_le_left (P.relabel σ (P.sum x x')) (P.sum x x')
    (P.relabel (mirror A) (P.sum z z')))).1
  rw [← shearDist_eq, norm_relabel] at b
  have fix : P.relabel (mirror A) (P.sum (P.neg A) 0) = P.sum (P.neg A) 0 := by
    rw [← noise_infoSubWhole_snd]; exact P.noise_relabel_infoSubWhole_eq _ (by simp [mirror])
  have c := β.le_pair_coneAdd (u := P.relabel (mirror A) (P.sum (P.neg A) 0)) (x := P.relabel (mirror A) (P.sum z z'))
    (by simp) (P.sum x x')
  rw [← relabel_coneAdd, fix, show P.sum z z' ∔ P.sum (P.neg A) 0 = P.sum z 0 ∔ P.sum (P.neg A) z' by
    simp [sum_coneAdd_sum]] at c
  have d := (abs_sub_le_iff.1 ((β.abs_pair_sub_le_right (P.sum x x') _ _).trans (mul_le_mul_of_nonneg_left
    (move_coneAdd_le (mirror A) (P.sum z 0) (P.sum (P.neg A) z')) (EuclideanCone.norm_nonneg _)))).1
  simp [sum_coneAdd_sum] at c d
  linarith

end FontaineMazurTheory.Traces.Points

namespace FontaineMazurTheory.Fine.Scale

open FontaineMazurTheory.Traces

variable {I : Type*} {S : Scale I} {P : I → Points} (β : ∀ i, (P i).Pairing) [∀ i, (β i).IsLocal] {A : I → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] {x x' y z z' : ∀ i, (P i).Point (A i)}

theorem Arrow.short_mirror (h : S.Arrow (fun _ a => a) z' z) (k : S.IsCrudeSubgroup₂ z) :
    S.Short fun i => (P i).move (Points.mirror _) ((P i).sum (z i) (z' i)) :=
  (h.short.add (k.self.short.const_mul 3)).mono (fun _ => dist_nonneg) fun i => (P i).move_mirror_le ..

variable [S.Moderate A]

theorem IsCrudeSubgroup₂.bounded_norm_sq (h : S.IsCrudeSubgroup₂ x) : S.Bounded fun i => ‖x i‖ ^ 2 := by
  have d := h.neg.short.add ((h.zero.short_mirror h).add ((Arrow.neg_neg (P := P) (A := A) _).short_mirror inferInstance))
  refine ((((h.zero.short.small.add d).bounded).add (S.bounded_whole P A)).const_mul 8).mono fun i => ?_
  have := (P i).innerPairing.exchange_le 0 (x i) (x i) ((P i).neg _)
  have sum := (P i).norm_sum_sq (x i) ((P i).neg (A i))
  grw [Points.Pairing.pair_le _ (x i) ((P i).neg _)] at this
  simp only [Points.Pairing.zero_pair, Points.Pairing.pair_self, Points.norm_zero_sum] at this
  rw [Points.norm_whole_sq, ← (P i).norm_neg_sq]
  beta_reduce
  generalize (P i).shearDist (fun a => a) (x i) ((P i).neg _) + (_ + _ : ℝ) = d at this ⊢
  generalize (P i).shearDist (fun a => a) 0 (x i) = e at this ⊢
  nlinarith [sq_nonneg (‖x i‖ - 2 * d), sq_nonneg (‖x i‖ - 2 * ‖(P i).neg (A i)‖),
    sq_nonneg (‖(P i).sum (x i) ((P i).neg (A i))‖ - 2 * e)]

theorem Arrow.exchange [hx : S.IsCrudeSubgroup₂ x] [hx' : S.IsCrudeSubgroup₂ x'] [hz : S.IsCrudeSubgroup₂ z] [hz' : S.IsCrudeSubgroup₂ z']
    (h : S.Arrow (fun _ a => a) x x') (k : S.Arrow (fun _ a => a) z z') :
    S.Small fun i => (β i).pair (x i) (z' i) + (β i).pair (x' i) (z i) - ((β i).pair (x i) (z i) + (β i).pair (x' i) (z' i)) :=
  ((h.short.mul (hz.sum hz').bounded_norm_sq).add ((k.short.add ((hz.zero.short_mirror hz).add
    (hz'.neg.short_mirror inferInstance))).mul (hx.sum hx').bounded_norm_sq)).mono fun i => by
    linarith [(β i).exchange_le (x i) (x' i) (z i) (z' i)]

theorem Arrow.pair_mono_left [S.IsCrudeSubgroup₂ x] [S.IsCrudeSubgroup₂ x'] (h : S.Arrow (fun _ a => a) x x') (z) [k : S.IsCrudeSubgroup₂ z] :
    S.Small fun i => (β i).pair (x i) (z i) - (β i).pair (x' i) (z i) := by simpa using h.exchange β k.zero

theorem Arrow.pair_mono_right [S.IsCrudeSubgroup₂ z] [S.IsCrudeSubgroup₂ z'] (k : S.Arrow (fun _ a => a) z z') (x) [h : S.IsCrudeSubgroup₂ x] :
    S.Small fun i => (β i).pair (x i) (z i) - (β i).pair (x i) (z' i) := by simpa using h.zero.exchange β k

theorem IsCrudeSubgroup₂.pair_le_left (h : S.IsCrudeSubgroup₂ x) (k : S.IsCrudeSubgroup₂ z) : S.Small fun i => (β i).pair (x i) (z i) + (P i).mass (x i) := by
  simpa using k.neg.pair_mono_right β x

theorem IsCrudeSubgroup₂.pair_le_right (h : S.IsCrudeSubgroup₂ x) (k : S.IsCrudeSubgroup₂ z) : S.Small fun i => (β i).pair (x i) (z i) + (P i).mass (z i) := by
  simpa using h.neg.pair_mono_left β z

theorem IsCrudeSubgroup₂.norm_sq_le_dim (h : S.IsCrudeSubgroup₂ x) : S.Small fun i => ‖x i‖ ^ 2 + (P i).mass (x i) := by
  simpa only [Points.Pairing.pair_self] using h.pair_le_left (fun i => (P i).innerPairing) h

variable (S) in
structure IsSharp (y : ∀ i, (P i).Point (A i)) : Prop where
  isCrudeSubgroup : S.IsCrudeSubgroup₂ y
  small : S.Small fun i => -(P i).mass (y i) - ‖y i‖ ^ 2

theorem Represents.isSharp {K : ∀ i, Set (A i)} (h : S.Represents y K) : S.IsSharp y :=
  ⟨h.isCrudeSubgroup, (h.mass.add (h.norm_sq (bounded_log_ncard K))).mono fun _ => by grind⟩

theorem IsSharp.le_inner (h : S.IsSharp y) (k : S.IsCrudeSubgroup₂ z) (a : S.Arrow (fun _ a => a) y z) :
    S.Small fun i => -(P i).mass (y i) - ⟪y i, z i⟫ :=
  have := h.isCrudeSubgroup
  (h.small.add (a.pair_mono_right (fun i => (P i).innerPairing) y)).mono fun i => by
    rw [Points.Pairing.pair_self, Points.innerPairing_pair]; linarith

omit [∀ i, (β i).IsLocal] in
theorem Short.value_pair_right (s : S.Short fun i => dist (z i) (z' i)) (r : S.Ruler) (x) [h : S.IsCrudeSubgroup₂ x] :
    (r.value fun i => (β i).pair (x i) (z i)) = r.value fun i => (β i).pair (x i) (z' i) :=
  r.value_eq (s.mul h.bounded_norm_sq) fun i => ((β i).abs_pair_sub_le_right ..).trans_eq (mul_comm ..)

variable {β} in
theorem IsSharp.dim_inf (h : S.IsSharp y) (E : Elements S β) (z) [k : S.IsCrudeSubgroup₂ z] :
    E.dim (E.group y ⊓ E.group z) = E.value fun i => (β i).pair (y i) (z i) := by
  have hy := h.isCrudeSubgroup
  let σ i : A i × A i ≃+ A i × A i := ⟨shearBy fun a => a, fun a b => by simp [add_add_add_comm]⟩
  let D (x : ∀ i, (P i).Point (A i)) i := (P i).relabel (shearBy fun a => a) ((P i).sum (x i) 0)
  have crude (x) [h : S.IsCrudeSubgroup₂ x] : S.IsCrudeSubgroup₂ (D x) := (h.sum isCrudeSubgroup_zero).relabel σ
  have left (x) [S.IsCrudeSubgroup₂ x] {w} (a : S.Arrow (fun _ a => a) y w) :
      (E.value fun i => (β i).pair (D x i) ((P i).sum (y i) (w i))) = E.value fun i => (β i).pair (x i) (y i) := by
    simpa [D] using (a.short.value_pair_right β E.toRuler (D x)).symm
  have right : (E.value fun i => (β i).pair (D y i) ((P i).sum ((P i).neg _) (z i))) = E.value fun i => (β i).pair (y i) (z i) := by
    rw [← (k.neg.short_mirror inferInstance).value_pair_right β]
    refine E.value_eq (hy.zero.short.mul (isCrudeSubgroup_neg (A := A) |>.sum k).bounded_norm_sq) fun i => ?_
    have e : D y i = (P i).relabel (Points.mirror _) ((P i).relabel (shearBy fun a => a) ((P i).sum 0 (y i))) := by
      rw [← Points.relabel_mul, Points.mirror, inv_mul_cancel_right, Points.relabel_mul, Points.relabel_prodComm]
    simpa [e, Points.shearDist_eq, mul_comm] using (β i).abs_pair_sub_le_left
      ((P i).relabel (shearBy fun a => a) ((P i).sum 0 (y i))) ((P i).sum 0 (y i)) ((P i).sum ((P i).neg _) (z i))
  have le : S.Arrow (fun _ a => a) (D y) (D fun i => (P i).neg _) :=
    (((hy.neg.prodMap (.zero_zero fun i (a : A i) => a)).relabel_right fun i => (σ i).toEquiv).relabel_left
      fun i => (σ i).toEquiv).congr (by simp)
  have a := E.value_le (le.exchange β (hy.self.prodMap k.neg))
  have b := E.value_le (le.pair_mono_left β fun i => (P i).sum (y i) (z i))
  have c := E.value_le (Arrow.pair_mono_right β (hy.neg.prodMap k.self) (D y))
  have d := E.value_mono fun i => (β i).le_pair_coneAdd (u := (P i).sum (y i) ((P i).neg _))
    (x := (P i).sum ((P i).neg _) (z i)) (by simp) (D y i)
  have e := hy.neg.short.value_pair_right (fun i => (P i).innerPairing) E.toRuler (D y)
  have sum i : (P i).sum ((P i).neg _) (z i) ∔ (P i).sum (y i) ((P i).neg _) = (P i).sum (y i) (z i) ∔ (P i).neg _ := by
    rw [← Points.sum_neg, Points.sum_coneAdd_sum, Points.sum_coneAdd_sum, coneAdd_comm]
  have diagonal i : ((P i).noise fun a : A i × A i => a.2 - a.1) = D (fun i => (P i).neg _) i := by
    simp [D, ← Points.noise_infoSubWhole_snd, Points.noise_relabel_infoSubWhole]
  have sharp := E.value_le h.small
  simp only [Ruler.value_add, left _ hy.neg, sum, right] at a c d
  simp only [D, Points.Pairing.pair_relabel, Points.Pairing.pair_sum, Points.Pairing.pair_self] at e
  simp only [E.dim_group_inf_group, diagonal]
  simp [D] at a b c d e sharp ⊢
  linarith

end FontaineMazurTheory.Fine.Scale
