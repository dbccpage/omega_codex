import Gln.Reciprocity.FontaineMazur.Traces.Boxes.Displacement

noncomputable section

open CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Traces.Points

open Boxes

variable {P : Points} {V W : Type} [AddCommGroup V] [Finite V] [AddCommGroup W] [Finite W]
  {θ θ' : ℝ} {T T' : V → V} {x x' y y' z : P.Point V} (β : P.Pairing)

theorem Below.le (h : P.Below θ T x y) : P.move (shear T) (P.sum x y) ≤ θ * ‖P.whole V‖ := h

theorem Below.mono (h : P.Below θ T x y) (le : θ ≤ θ') : P.Below θ' T x y :=
  le_trans h (mul_le_mul_of_nonneg_right le (EuclideanCone.norm_nonneg _))

theorem Below.of_dist_le (h : P.Below θ T x y) (near : dist x x' + dist y y' ≤ θ' * ‖P.whole V‖) :
    P.Below (θ + 2 * θ') T x' y' :=
  (move_le_add _ (P.sum x y) _).trans (by linarith [h.le, dist_sum_le x x' y y'])

theorem Below.comp (h : P.Below θ T x y) (h' : P.Below θ' T' y z)
    (add : ∀ v w, T (v + w) = T v + T w) : P.Below (2 * θ + 2 * θ') (T ∘ T') x z := by
  let w := P.sum (P.sum x y) z
  let a : Equiv.Perm ((V × V) × V) := (shear T).prodCongr (.refl V)
  let b := (Equiv.prodAssoc V V V).symm.permCongr ((Equiv.refl V).prodCongr (shear T'))
  let c := (rightComm V V V).permCongr ((shear (T ∘ T')).prodCongr (.refl V))
  have ha : P.move a w = P.move (shear T) (P.sum x y) := move_sum_left ..
  have hb : P.move b w = P.move (shear T') (P.sum y z) := by
    rw [← move_sum_right (shear T') x, ← P.relabel_prodAssoc]
    exact (move_relabel (e := b) (.prodAssoc V V V) (by exact fun _ => rfl) w).symm
  have hc : P.move c w = P.move (shear (T ∘ T')) (P.sum x z) := by
    rw [← move_sum_left (shear (T ∘ T')) _ y, ← relabel_rightComm]
    exact (move_relabel (e := c) (rightComm V V V) (by exact fun _ => rfl) w).symm
  have comm : c = a * b * (b * a)⁻¹ := eq_mul_inv_of_mul_eq <| by
    ext v <;> simp [a, b, c, rightComm, add, add_assoc]
  have := move_mul_le (a * b) (b * a)⁻¹ w
  rw [← comm, move_inv, hc] at this
  exact this.trans (by linarith [move_mul_le a b w, move_mul_le b a w, h.le, h'.le])

theorem Below.trans (h : P.Below θ id x y) (h' : P.Below θ' T y z) :
    P.Below (2 * θ + 2 * θ') T x z := h.comp h' fun _ _ => rfl

theorem Below.relabel (h : P.Below θ id x y) (g : V ≃ W) (add : ∀ v w, g (v + w) = g v + g w) :
    P.Below θ id (P.relabel g x) (P.relabel g y) := by
  rwa [Below, ← P.relabel_prodCongr, move_relabel (e := shear id) _ (by simp [add]),
    ← P.relabel_whole g, Boxes.norm_relabel]

theorem Below.sum {a b : P.Point W} (nonneg : 0 ≤ θ) (h : P.Below θ id x y) (h' : P.Below θ id a b) :
    P.Below θ id (P.sum x a) (P.sum y b) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg nonneg (EuclideanCone.norm_nonneg _))
  rw [← Boxes.relabel_prodProdProdComm,
    move_relabel (e := (shear id).prodCongr (shear id)) (e' := shear id) (.prodProdProdComm V V W W)
      fun _ => rfl, move_sum_sq, mul_pow,
    ← P.sum_whole, Boxes.norm_sum_sq]
  linarith [pow_le_pow_left₀ (move_nonneg ..) h.le 2, pow_le_pow_left₀ (move_nonneg ..) h'.le 2]

theorem IsBox.mono (h : P.IsBox θ x) (le : θ ≤ θ') : P.IsBox θ' x :=
  ⟨h.nonneg.trans le, h.norm_le, h.zero_below.mono le, h.below_self.mono le, h.below_whole.mono le,
    h.abs_le.trans (by gcongr)⟩

theorem IsBox.of_le_one (nonneg : 0 ≤ θ) (le : θ ≤ 1) (zero_below : P.Below θ id 0 x)
    (below_self : P.Below θ id x x) (below_whole : P.Below θ id x (P.whole V))
    (abs_le : |‖x‖ ^ 2 - ⟪x, P.whole V⟫| ≤ θ * ‖P.whole V‖ ^ 2) : P.IsBox θ x := by
  refine ⟨nonneg, ?_, zero_below, below_self, below_whole, abs_le⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (EuclideanCone.norm_nonneg _))
  nlinarith [le_of_abs_le abs_le, EuclideanCone.inner_le_norm_mul_norm x (P.whole V),
    sq_nonneg (‖x‖ - ‖P.whole V‖), sq_nonneg ‖P.whole V‖]

theorem IsBox.relabel (h : P.IsBox θ x) (g : V ≃ W) (add : ∀ v w, g (v + w) = g v + g w) :
    P.IsBox θ (P.relabel g x) where
  nonneg := h.nonneg
  norm_le := by simpa only [← P.relabel_whole g, Boxes.norm_relabel] using h.norm_le
  zero_below := by simpa only [Boxes.relabel_zero] using h.zero_below.relabel g add
  below_self := h.below_self.relabel g add
  below_whole := by simpa only [P.relabel_whole] using h.below_whole.relabel g add
  abs_le := by simpa only [← P.relabel_whole g, Boxes.norm_relabel, P.inner_relabel] using h.abs_le

theorem IsBox.norm_sq_le (h : P.IsBox θ x) : ‖x‖ ^ 2 ≤ 4 * ‖P.whole V‖ ^ 2 := by
  linarith [pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) h.norm_le 2]

theorem IsBox.sum {a : P.Point W} (h : P.IsBox θ x) (h' : P.IsBox θ a) : P.IsBox θ (P.sum x a) where
  nonneg := h.nonneg
  norm_le := by
    refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (EuclideanCone.norm_nonneg _))
    simp only [mul_pow, ← P.sum_whole, Boxes.norm_sum_sq]
    linarith [h.norm_sq_le, h'.norm_sq_le]
  zero_below := by simpa only [Boxes.sum_zero] using h.zero_below.sum h.nonneg h'.zero_below
  below_self := h.below_self.sum h.nonneg h'.below_self
  below_whole := by simpa only [P.sum_whole] using h.below_whole.sum h.nonneg h'.below_whole
  abs_le := by
    simp only [← P.sum_whole, Boxes.norm_sum_sq, P.inner_sum]
    rw [add_sub_add_comm, mul_add]
    exact (abs_add_le ..).trans (add_le_add h.abs_le h'.abs_le)

private theorem below_of_eq (h : 0 ≤ θ) (eq : P.move (shear T) (P.sum x y) = 0) : P.Below θ T x y :=
  eq.trans_le (mul_nonneg h (EuclideanCone.norm_nonneg _))

theorem isBox_zero (h : 0 ≤ θ) : P.IsBox θ (0 : P.Point V) := by
  have : P.Below θ id (0 : P.Point V) 0 :=
    below_of_eq h (by simp [move, Boxes.sum_zero, Boxes.relabel_zero])
  exact ⟨h, by simp [EuclideanCone.norm_nonneg], this, this,
    below_of_eq h (move_zero_whole fun _ => rfl), by simpa using mul_nonneg h (sq_nonneg _)⟩

theorem isBox_whole (h : 0 ≤ θ) : P.IsBox θ (P.whole V) := by
  have : P.Below θ id (P.whole V) (P.whole V) :=
    below_of_eq h (by simp [move, P.sum_whole, P.relabel_whole])
  exact ⟨h, by linarith [EuclideanCone.norm_nonneg (P.whole V)], (isBox_zero h).below_whole, this, this,
    by simpa [EuclideanCone.inner_self] using mul_nonneg h (sq_nonneg _)⟩

theorem Below.atPlace (h : P.Below θ T x y) : β.Below θ T x y := fun z => by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.le (EuclideanCone.norm_nonneg z))
  exact abs_sub_le_iff.2 ⟨pair_sub_right .., (pair_sub_right ..).trans_eq (by rw [dist_comm]; rfl)⟩

theorem Pairing.rel_le_rel (x y : P.Point V) : β.rel x y ≤ P.rel x y :=
  sub_le_sub_left (Boxes.inner_le_pair β x y) _

theorem innerPairing_rel (x y : P.Point V) : P.innerPairing.rel x y = P.rel x y := by
  rw [Pairing.rel, Boxes.innerPairing_pair, rel]

private theorem norm_sum_mul_le (hx : P.IsBox θ x) (hy : P.IsBox θ y) {d : ℝ} (k : ℕ)
    (le : d ≤ k * (θ * ‖P.whole V‖)) : ‖P.sum x y‖ * d ≤ 3 * k * θ * ‖P.whole V‖ ^ 2 := by
  have := hx.nonneg
  have := EuclideanCone.norm_nonneg (P.whole V)
  have := EuclideanCone.norm_nonneg (P.sum x y)
  have h : ‖P.sum x y‖ ≤ 3 * ‖P.whole V‖ := le_of_sq_le_sq
    (by linarith [Boxes.norm_sum_sq x y, hx.norm_sq_le, hy.norm_sq_le, sq_nonneg ‖P.whole V‖])
    (by positivity)
  grw [le, h]
  exact le_of_eq (by ring)

section

variable [β.KeepsMass]

private theorem pair_shear_le (hx : P.IsBox θ x) (hx' : P.IsBox θ x') (hy : P.IsBox θ y)
    (hy' : P.IsBox θ y') : β.pair (P.sum x' x) (P.relabel (shear id) (P.sum y' y)) ≤
      β.pair x' y' + β.pair x y + 6 * θ * ‖P.whole V‖ ^ 2 := by
  have fixed : P.relabel (shear id) (P.sum 0 (P.whole V)) = P.sum 0 (P.whole V) :=
    dist_eq_zero.1 (move_zero_whole fun _ => rfl)
  have add := Boxes.le_pair_coneAdd β (u := P.relabel (shear id) (P.sum 0 (P.whole V)))
    (x := P.relabel (shear id) (P.sum y' y)) (by
      simpa [Boxes.pair_relabel, P.inner_relabel, Boxes.pair_sum, P.inner_sum, Boxes.pair_zero_left]
        using pair_whole_le β y) (P.sum x' x)
  rw [← (P.isConeEmbedding_relabel _).map_coneAdd, fixed, Boxes.sum_coneAdd, coneAdd_zero, P.inner_sum,
    EuclideanCone.inner_zero_right] at add
  have near := move_coneAdd_le (shear id) (P.sum 0 y) (P.sum y' (P.whole V))
  rw [Boxes.sum_coneAdd, zero_coneAdd] at near
  have := (pair_sub_right β (P.sum x' x) _ _).trans (norm_sum_mul_le hx' hx 2
    (near.trans (by push_cast; linarith [hy.zero_below.le, hy'.below_whole.le])))
  rw [Boxes.pair_sum, Boxes.pair_coneAdd_whole] at this
  push_cast at this
  linarith

theorem Pairing.exchange (hx : P.IsBox θ x) (hx' : P.IsBox θ x') (hy : P.IsBox θ y)
    (hy' : P.IsBox θ y') (le : P.Below θ id x x') (le' : β.Below θ id y y') :
    β.rel x y + β.rel x' y' ≤ β.rel x y' + β.rel x' y + 21 * θ * ‖P.whole V‖ ^ 2 := by
  let σ : Equiv.Perm (V × V) := shear id
  let σ' := (Equiv.prodComm V V).permCongr σ
  have swap (a b : P.Point V) : P.move σ' (P.sum b a) = P.move (shear id) (P.sum a b) := by
    rw [← P.relabel_prodComm]
    exact move_relabel (.prodComm V V) (by exact fun _ => rfl) _
  have turn (a b : P.Point V) :
      P.relabel (σ⁻¹ * (σ' * σ⁻¹)) (P.sum a b) = P.sum (P.relabel (Equiv.neg V) b) a := by
    have : σ⁻¹ * (σ' * σ⁻¹) = (Equiv.prodComm V V).trans ((Equiv.neg V).prodCongr (.refl V)) := by
      ext v <;> simp [σ, σ', Equiv.Perm.inv_def]
    rw [this, ← P.relabel_relabel, P.relabel_prodComm, P.relabel_prodCongr, Boxes.relabel_refl]
  have even : P.move (Equiv.neg V) y' ≤ (3 : ℕ) * (θ * ‖P.whole V‖) := by
    have : P.move (Equiv.neg V) y' = P.move (σ⁻¹ * (σ' * σ⁻¹)) (P.sum y' y') := by
      rw [← move_sum_left _ _ y', move, move, turn, P.relabel_prodCongr, Boxes.relabel_refl]
    grw [this, move_mul_le, move_mul_le, move_inv, swap]
    push_cast
    linarith [hy'.below_self.le]
  have h₁ := le_of_abs_le (le' (P.relabel σ (P.sum x' x)))
  rw [Boxes.pair_relabel, Boxes.pair_sum, Boxes.norm_relabel, ← Boxes.pair_relabel β (σ' * σ⁻¹) _ (P.sum y y'),
    P.relabel_relabel, ← Equiv.Perm.mul_def, inv_mul_cancel_right] at h₁
  have h₂ := pair_sub_left β (P.relabel σ' (P.sum x' x)) (P.sum x' x)
    (P.relabel (σ' * σ⁻¹) (P.sum y y'))
  rw [Boxes.norm_relabel, ← move, swap] at h₂
  have h₃ := pair_sub_right β (P.sum x' x) (P.relabel σ (P.relabel (σ⁻¹ * (σ' * σ⁻¹)) (P.sum y y')))
    (P.relabel σ (P.sum y' y))
  have near : dist (P.relabel (σ⁻¹ * (σ' * σ⁻¹)) (P.sum y y')) (P.sum y' y) ≤
      P.move (Equiv.neg V) y' := by
    grw [turn, dist_sum_le, dist_self, add_zero, move]
  rw [Boxes.dist_relabel, P.relabel_relabel, ← Equiv.Perm.mul_def, mul_inv_cancel_left] at h₃
  replace h₁ := h₁.trans (norm_sum_mul_le hx' hx 1 (by simp))
  replace h₂ := h₂.trans (norm_sum_mul_le hy hy' 1 (by simpa using le.le))
  replace h₃ := h₃.trans (norm_sum_mul_le hx' hx 3 (near.trans even))
  push_cast at h₁ h₂ h₃
  simp only [Pairing.rel]
  linarith [pair_shear_le β hx hx' hy hy']

theorem Pairing.rel_mono_left (hx : P.IsBox θ x) (hx' : P.IsBox θ x') (hy : P.IsBox θ y)
    (le : P.Below θ id x x') : β.rel x y ≤ β.rel x' y + 21 * θ * ‖P.whole V‖ ^ 2 := by
  simpa only [Pairing.rel, Boxes.pair_whole_right, sub_self, add_zero, zero_add] using
    β.exchange hx hx' hy (isBox_whole hx.nonneg) le (hy.below_whole.atPlace β)

theorem Pairing.rel_anti_right (hx : P.IsBox θ x) (hy : P.IsBox θ y) (hy' : P.IsBox θ y')
    (le : β.Below θ id y y') : β.rel x y' ≤ β.rel x y + 21 * θ * ‖P.whole V‖ ^ 2 := by
  simpa only [Pairing.rel, Boxes.pair_zero_left, EuclideanCone.inner_zero_left, sub_self, zero_add]
    using β.exchange (isBox_zero hx.nonneg) hx hy hy' hx.zero_below le

theorem Pairing.rel_le_of_below (hx : P.IsBox θ x) (hy : P.IsBox θ y) (le : β.Below θ id x y) :
    β.rel x y ≤ 22 * θ * ‖P.whole V‖ ^ 2 := by
  grw [β.rel_anti_right hx hx hy le, Pairing.rel, Boxes.pair_self]
  linarith [neg_le_of_abs_le hx.abs_le]

end

theorem rel_mono_left (hx : P.IsBox θ x) (hx' : P.IsBox θ x') (hy : P.IsBox θ y)
    (le : P.Below θ id x x') : P.rel x y ≤ P.rel x' y + 21 * θ * ‖P.whole V‖ ^ 2 := by
  simpa only [innerPairing_rel] using P.innerPairing.rel_mono_left hx hx' hy le

theorem rel_anti_right (hx : P.IsBox θ x) (hy : P.IsBox θ y) (hy' : P.IsBox θ y')
    (le : P.Below θ id y y') : P.rel x y' ≤ P.rel x y + 21 * θ * ‖P.whole V‖ ^ 2 := by
  simpa only [innerPairing_rel] using P.innerPairing.rel_anti_right hx hy hy' (le.atPlace _)

theorem rel_le_of_below (hx : P.IsBox θ x) (hy : P.IsBox θ y) (le : P.Below θ id x y) :
    P.rel x y ≤ 22 * θ * ‖P.whole V‖ ^ 2 := by
  simpa only [innerPairing_rel] using P.innerPairing.rel_le_of_below hx hy (le.atPlace _)

theorem move_shear_sq_le (hx : P.IsBox θ x) (hy : P.IsBox θ y) :
    P.move (shear id) (P.sum x y) ^ 2 ≤ 2 * P.rel x y + 96 * θ * ‖P.whole V‖ ^ 2 := by
  have box := (hx.sum hy).relabel (shear id) fun v w => by simp [add_add_add_comm]
  have keeps {a b} (h : P.Below θ id a b) : ⟪x, a⟫ + ⟪y, b⟫ -
      ⟪P.relabel (shear id) (P.sum x y), P.sum a b⟫ ≤ 3 * θ * ‖P.whole V‖ ^ 2 := by
    grw [← P.inner_sum, ← P.inner_relabel (shear id), inner_sub_inner_le, Boxes.norm_relabel]
    simpa using norm_sum_mul_le hx hy 1 (d := dist _ _) (by simpa [move] using h.le)
  have mono := rel_anti_right box (hy.sum hy) ((isBox_whole hx.nonneg).sum hy)
    (hy.below_whole.sum hx.nonneg hy.below_self)
  have add := inner_add_inner_le (P.relabel (shear id) (P.sum x y)) (P.sum x (P.whole V))
    (P.sum (P.whole V) y)
  rw [Boxes.sum_coneAdd, coneAdd_comm _ y, ← Boxes.sum_coneAdd, P.sum_whole, Boxes.inner_coneAdd_whole,
    ← P.relabel_whole (shear (id : V → V)), P.inner_relabel, ← P.sum_whole, P.inner_sum] at add
  simp only [rel, ← P.sum_whole, Boxes.norm_sum_sq] at mono
  rw [move, EuclideanCone.dist_sq_eq, Boxes.norm_relabel, Boxes.norm_sum_sq, rel]
  linarith [keeps hy.below_self, keeps hx.below_whole, EuclideanCone.inner_self x,
    EuclideanCone.inner_self y]

theorem below_of_rel_le (nonneg : 0 ≤ θ) (hx : P.IsBox (θ ^ 2) x) (hy : P.IsBox (θ ^ 2) y)
    (le : P.rel x y ≤ θ ^ 2 * ‖P.whole V‖ ^ 2) : P.Below (10 * θ) id x y := by
  have := EuclideanCone.norm_nonneg (P.whole V)
  exact le_of_sq_le_sq (by linarith [move_shear_sq_le hx hy, sq_nonneg (θ * ‖P.whole V‖)])
    (by positivity)

end FontaineMazurTheory.Traces.Points
