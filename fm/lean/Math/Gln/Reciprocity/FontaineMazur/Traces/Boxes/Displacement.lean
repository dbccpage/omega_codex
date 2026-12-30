import Gln.Reciprocity.FontaineMazur.Traces.Boxes.Defs

noncomputable section

open CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Traces.Boxes

variable {P : Points} {A B C D : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite C]
  [Nonempty C] [Finite D] [Nonempty D]

theorem norm_relabel (e : A ≃ B) (x) : ‖P.relabel e x‖ = ‖x‖ :=
  (P.isConeEmbedding_relabel e).norm_map x

theorem dist_relabel (e : A ≃ B) (x y) : dist (P.relabel e x) (P.relabel e y) = dist x y :=
  (P.isConeEmbedding_relabel e).isometry.dist_eq x y

theorem relabel_zero (e : A ≃ B) : P.relabel e 0 = 0 := (P.isConeEmbedding_relabel e).map_zero

theorem relabel_refl (x : P.Point A) : P.relabel (.refl A) x = x :=
  (P.isConeEmbedding_relabel (.refl A)).isometry.injective (P.relabel_relabel ..)

theorem relabel_symm_relabel (e : A ≃ B) (x) : P.relabel e.symm (P.relabel e x) = x := by
  rw [P.relabel_relabel, e.self_trans_symm, relabel_refl]

theorem relabel_comm {e : A ≃ B} {f : B ≃ D} {e' : A ≃ C} {f' : C ≃ D} (h : ∀ a, f (e a) = f' (e' a))
    (x) : P.relabel f (P.relabel e x) = P.relabel f' (P.relabel e' x) := by
  rw [P.relabel_relabel, P.relabel_relabel, show e.trans f = e'.trans f' from Equiv.ext h]

theorem norm_sum_sq (x : P.Point A) (y : P.Point B) : ‖P.sum x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [← EuclideanCone.inner_self, P.inner_sum]

theorem dist_sum_sq (x x' : P.Point A) (y y' : P.Point B) :
    dist (P.sum x y) (P.sum x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  simp only [EuclideanCone.dist_sq_eq, norm_sum_sq, P.inner_sum]
  ring

theorem dist_sum_le (x x' : P.Point A) (y y' : P.Point B) :
    dist (P.sum x y) (P.sum x' y') ≤ dist x x' + dist y y' := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [dist_sum_sq]
  nlinarith [mul_nonneg (dist_nonneg (x := x) (y := x')) (dist_nonneg (x := y) (y := y'))]

theorem sum_zero : P.sum (0 : P.Point A) (0 : P.Point B) = 0 := by
  simpa using norm_sum_sq (0 : P.Point A) (0 : P.Point B)

theorem sum_coneAdd (x x' : P.Point A) (y y' : P.Point B) :
    P.sum x y ∔ P.sum x' y' = P.sum (x ∔ x') (y ∔ y') := by
  refine (eq_coneAdd_of_norm_sq_add_le_inner ?_).symm
  simp only [norm_sum_sq, P.inner_sum]
  linarith [norm_coneAdd_sq x x', norm_coneAdd_sq y y', norm_coneAdd_sq_eq_inner_add_inner x x',
    norm_coneAdd_sq_eq_inner_add_inner y y']

theorem relabel_prodAssoc_symm (x y z) :
    P.relabel (Equiv.prodAssoc A B C).symm (P.sum x (P.sum y z)) = P.sum (P.sum x y) z := by
  rw [← P.relabel_prodAssoc, relabel_symm_relabel]

variable (A B C) in
def rightComm : (A × B) × C ≃ (A × C) × B :=
  ((Equiv.prodAssoc A B C).trans ((Equiv.refl A).prodCongr (.prodComm B C))).trans
    (Equiv.prodAssoc A C B).symm

theorem relabel_rightComm (x y z) :
    P.relabel (rightComm A B C) (P.sum (P.sum x y) z) = P.sum (P.sum x z) y := by
  simp only [rightComm, ← P.relabel_relabel, P.relabel_prodAssoc, P.relabel_prodCongr, relabel_refl,
    P.relabel_prodComm, relabel_prodAssoc_symm]

theorem relabel_prodProdProdComm (x y z w) :
    P.relabel (.prodProdProdComm A B C D) (P.sum (P.sum x y) (P.sum z w)) =
      P.sum (P.sum x z) (P.sum y w) := by
  have : Equiv.prodProdProdComm A B C D = ((Equiv.prodAssoc (A × B) C D).symm.trans
    ((rightComm A B C).prodCongr (.refl D))).trans (Equiv.prodAssoc _ _ _) := rfl
  simp only [this, ← P.relabel_relabel, P.relabel_prodAssoc, P.relabel_prodCongr, relabel_refl,
    relabel_rightComm, relabel_prodAssoc_symm]

theorem inner_coneAdd_whole (x y : P.Point A) : ⟪x, y ∔ P.whole A⟫ = ⟪x, y⟫ + ⟪x, P.whole A⟫ :=
  inner_coneAdd_rotate ((P.splits x).inner_left_coneAdd (P.isOpposite A) (P.splits y))

theorem move_nonneg (e : Equiv.Perm A) (x) : 0 ≤ P.move e x := dist_nonneg

theorem move_refl (x : P.Point A) : P.move (.refl A) x = 0 := dist_eq_zero.2 (relabel_refl x)

theorem move_mul_le (e f : Equiv.Perm A) (x) : P.move (e * f) x ≤ P.move e x + P.move f x := by
  rw [Points.move, Equiv.Perm.mul_def, ← P.relabel_relabel, add_comm]
  exact (dist_triangle _ (P.relabel e x) _).trans_eq (by rw [dist_relabel]; rfl)

theorem move_inv (e : Equiv.Perm A) (x) : P.move e⁻¹ x = P.move e x := by
  rw [Points.move, Points.move, ← dist_relabel e.symm (P.relabel e x), relabel_symm_relabel, dist_comm]
  rfl

theorem move_relabel {e : Equiv.Perm A} {e' : Equiv.Perm B} (f : A ≃ B) (h : ∀ a, e' (f a) = f (e a))
    (x) : P.move e' (P.relabel f x) = P.move e x := by
  rw [Points.move, relabel_comm h, dist_relabel, Points.move]

theorem move_sum_sq (e : Equiv.Perm A) (f : Equiv.Perm B) (x y) :
    P.move (e.prodCongr f) (P.sum x y) ^ 2 = P.move e x ^ 2 + P.move f y ^ 2 := by
  simp only [Points.move, P.relabel_prodCongr, dist_sum_sq]

theorem move_sum_left (e : Equiv.Perm A) (x) (y : P.Point B) :
    P.move (e.prodCongr (.refl B)) (P.sum x y) = P.move e x := by
  rw [← sq_eq_sq₀ (move_nonneg ..) (move_nonneg ..), move_sum_sq, move_refl]
  ring

theorem move_sum_right (e : Equiv.Perm B) (x : P.Point A) (y) :
    P.move ((Equiv.refl A).prodCongr e) (P.sum x y) = P.move e y := by
  rw [← sq_eq_sq₀ (move_nonneg ..) (move_nonneg ..), move_sum_sq, move_refl]
  ring

theorem move_coneAdd_le (e : Equiv.Perm A) (x y) : P.move e (x ∔ y) ≤ P.move e x + P.move e y := by
  rw [Points.move, (P.isConeEmbedding_relabel e).map_coneAdd]
  exact dist_coneAdd_coneAdd_le ..

theorem move_le_add (e : Equiv.Perm A) (x y) : P.move e y ≤ P.move e x + 2 * dist x y := by
  have := dist_triangle4 (P.relabel e y) (P.relabel e x) x y
  rw [dist_relabel, dist_comm y] at this
  unfold Points.move
  linarith

theorem move_zero_whole {e : Equiv.Perm (A × B)} (h : ∀ x, (e x).2 = x.2) :
    P.move e (P.sum 0 (P.whole B)) = 0 := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  rw [← move_relabel (e' := (Equiv.prodComm A B).permCongr e) (.prodComm A B) fun _ => rfl,
    P.relabel_prodComm]
  refine le_antisymm ((P.carries _ (fun _ => 0) (by simp [h])).trans ?_) (move_nonneg ..)
  simp [Finset.entropy]

variable (β : P.Pairing)

theorem innerPairing_pair (y x : P.Point A) : P.innerPairing.pair y x = ⟪y, x⟫ := by
  simp [Points.Pairing.pair, Points.innerPairing, BusemannPairing.ofPoint]

theorem pair_relabel (e : A ≃ B) (y x) : β.pair (P.relabel e y) (P.relabel e x) = β.pair y x :=
  β.relabel' e y x

theorem pair_sum (y x : P.Point A) (y' x' : P.Point B) :
    β.pair (P.sum y y') (P.sum x x') = β.pair y x + β.pair y' x' := β.sum' ..

theorem pair_zero_left (x : P.Point A) : β.pair 0 x = 0 := BusemannPairing.zero_left ..

theorem pair_zero_right (x : P.Point A) : β.pair x 0 = 0 := BusemannPairing.zero_right ..

theorem inner_le_pair (y x : P.Point A) : ⟪y, x⟫ ≤ β.pair y x :=
  (one_mul _).ge.trans ((β.onSample A).inner_le y x)

theorem pair_self (x : P.Point A) : β.pair x x = ‖x‖ ^ 2 := by
  refine le_antisymm ?_ (EuclideanCone.inner_self x ▸ inner_le_pair β x x)
  exact (le_abs_self _).trans (((β.onSample A).abs_pair_le x x).trans_eq (by ring))

theorem pair_sub_left (y y' x : P.Point A) : β.pair y x - β.pair y' x ≤ ‖x‖ * dist y y' :=
  ((β.onSample A).pair_sub_pair_le_mul_dist_left y y' x).trans_eq (by ring)

theorem pair_sub_right (y x x' : P.Point A) : β.pair y x - β.pair y x' ≤ ‖y‖ * dist x x' :=
  ((β.onSample A).pair_sub_pair_le_mul_dist_right y x x').trans_eq (by ring)

theorem abs_pair_sub_le_norm_mul_pairingDist (y x x' : P.Point A) : |β.pair y x - β.pair y x'| ≤ ‖y‖ * β.dis x x' := by
  have e : √(1 * (2 * (β.onSample A).defect x x')) = β.dis x x' := by
    unfold Points.Pairing.dis BusemannPairing.defect Points.Pairing.pair
    ring_nf
  have h₁ := (β.onSample A).sub_sub_le_sqrt y 0 x x'
  have h₂ := (β.onSample A).sub_sub_le_sqrt 0 y x x'
  simp only [e, BusemannPairing.zero_left, dist_comm 0 y, ← EuclideanCone.norm_def] at h₁ h₂
  unfold Points.Pairing.pair
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem le_pair_coneAdd {u x : P.Point A} (h : β.pair u x ≤ ⟪u, x⟫) (y) :
    β.pair y x + ⟪y, u⟫ ≤ β.pair y (x ∔ u) := by
  have := (β.onSample A).pair_add_inner_le_pair_coneAdd_of_pair_le y (h.trans (one_mul _).ge)
  rwa [one_mul, EuclideanCone.inner_comm] at this

theorem inner_whole_add_inner_neg (x : P.Point A) : ⟪P.whole A, x⟫ + ⟪P.neg A, x⟫ = 0 := by
  rw [← EuclideanCone.inner_comm x, ← EuclideanCone.inner_comm x]
  exact P.splits x

instance (P : Points) : P.innerPairing.KeepsMass :=
  ⟨fun x => by simp only [innerPairing_pair, inner_whole_add_inner_neg, le_rfl]⟩

instance (M : Model) {p : ℕ} (v : M.Place p) (δ : ℝ) : (M.atDepth v δ).KeepsMass := by
  by_cases h : p.Prime ∧ 0 < δ
  swap
  · rw [Model.atDepth, dif_neg h]
    infer_instance
  refine ⟨fun {Ω} _ _ x => ?_⟩
  rw [M.atDepth_pair h.1 v h.2, M.atDepth_pair h.1 v h.2, ← add_div]
  refine div_nonpos_of_nonpos_of_nonneg ?_ h.2.le
  generalize δ.toNNReal • x = x
  have prime : ∀ q ∈ ({p} : Finset ℕ), q.Prime := by simpa using h.1
  have sum := add_le_add (M.le_inner_gradient prime (fun _ _ => x) (M.height_whole Ω))
    (M.le_inner_gradient prime (fun _ _ => x) (M.height_neg Ω))
  simp only [Finset.sum_singleton, add_zero, inner_whole_add_inner_neg, ← mul_add,
    ← Finset.expect_add_distrib] at sum
  have nonneg (w : M.Place p) (_ : w ∈ Finset.univ) :
      0 ≤ (M.pairing w).pair (M.whole Ω) x + (M.pairing w).pair (M.neg Ω) x :=
    (inner_whole_add_inner_neg x).ge.trans (add_le_add (inner_le_pair ..) (inner_le_pair ..))
  exact ((Finset.expect_eq_zero_iff_of_nonneg nonneg).1 (le_antisymm
    (nonpos_of_mul_nonpos_right sum (Real.log_pos (mod_cast h.1.one_lt)))
    (Finset.expect_nonneg nonneg)) v (Finset.mem_univ v)).le

variable [h : β.KeepsMass]

theorem pair_whole_le (x : P.Point A) : β.pair (P.whole A) x ≤ ⟪P.whole A, x⟫ := by
  linarith [h.add_nonpos x, inner_whole_add_inner_neg x, inner_le_pair β (P.neg A) x]

theorem pair_neg_le (x : P.Point A) : β.pair (P.neg A) x ≤ ⟪P.neg A, x⟫ := by
  linarith [h.add_nonpos x, inner_whole_add_inner_neg x, inner_le_pair β (P.whole A) x]

theorem pair_coneAdd_whole (y x : P.Point A) :
    β.pair y (x ∔ P.whole A) = β.pair y x + ⟪y, P.whole A⟫ := by
  refine le_antisymm ?_ (le_pair_coneAdd β (pair_whole_le β x) y)
  have := le_pair_coneAdd β (pair_neg_le β (x ∔ P.whole A)) y
  rw [(P.splits x).coneAdd_coneAdd_eq_self (P.isOpposite A), (P.splits y).inner_eq_neg] at this
  linarith

theorem pair_whole_right (y : P.Point A) : β.pair y (P.whole A) = ⟪y, P.whole A⟫ := by
  simpa [pair_zero_right] using pair_coneAdd_whole β y 0

end FontaineMazurTheory.Traces.Boxes
