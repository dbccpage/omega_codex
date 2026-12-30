import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.EquationBarycentre

noncomputable section

open Real Function CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {s : ℕ}

section

variable {W A C Z U : Type} [Fintype W] [AddCommGroup A] [Finite A] [AddCommGroup C] [Finite C] [Finite Z] [Nonempty Z]
  [Finite U] [Nonempty U] {P : Points}

@[simps] def outer : A × Z × U ≃ Z × A × U := ⟨fun z => (z.2.1, z.1, z.2.2), fun z => (z.2.1, z.1, z.2.2), fun _ => rfl, fun _ => rfl⟩

variable (A Z U P s) in
def inward : P.Point (Z × A × U) := (s : ℝ≥0) • P.sum 0 (P.neg _)

variable (A Z U P s) in
def outward : P.Point (Z × A × U) := (s : ℝ≥0) • P.sum 0 (P.whole _)

variable (Z s) in
def testOf (Y : P.Point (A × U)) : P.Point (Z × A × U) := P.sum 0 Y ∔ inward s A Z U P

theorem testOf_eq (Y : P.Point (A × U)) : testOf s Z Y = P.sum 0 (Y ∔ (s : ℝ≥0) • P.neg _) := by
  simp [testOf, inward, P.smul_sum, P.sum_coneAdd_sum]

theorem splits_inward (Y : P.Point (A × U)) : Splits (inward s A Z U P) (outward s A Z U P) (P.sum 0 Y) := by
  simp [Splits, inward, outward, EuclideanCone.inner_smul_right]

theorem inner_inward (Y : P.Point (A × U)) : ⟪inward s A Z U P, P.sum 0 Y⟫ = -(s * P.mass Y) := by
  simp [inward, CatZeroCone.inner_smul_left]

variable (β : P.Pairing) [β.IsLocal]

variable (A Z U s) in
theorem opposed_inward : β.Opposed (inward s A Z U P) (outward s A Z U P) := by
  simpa only [inward, outward, P.noise_infoSubWhole_fst, P.info_snd] using (β.opposed_of_isFrame (isFrame_fst_snd (A := Z) (B := A × U)).symm).symm.smul s

theorem pair_testOf (Y Y' : P.Point (A × U)) : β.pair (testOf s Z Y) (P.sum 0 Y') = β.pair Y Y' - s * P.mass Y' := by
  rw [testOf, (opposed_inward s A Z U β).coneAdd_pair (splits_inward _) (splits_inward _), inner_inward]; simp [sub_eq_add_neg]

omit [β.IsLocal] in
theorem pair_vertical_outer (y : P.Point (A × Z × U)) :
    β.pair (P.sum 0 (vertical A U P)) (P.relabel outer y) = slack β y - log (Nat.card A) := by
  have : P.relabel outer (vertical A (Z × U) P) = P.sum 0 (vertical A U P) := by
    rw [show (outer : A × Z × U ≃ _) = (Equiv.prodAssoc ..).symm.trans (((Equiv.prodComm A Z).prodCongr (.refl U)).trans (.prodAssoc ..)) from rfl,
      vertical, ← P.sum_zero]
    simp only [← P.relabel_relabel, P.relabel_prodAssoc_symm, P.relabel_prodCongr, P.relabel_prodComm, P.relabel_prodAssoc, P.relabel_refl, vertical]
  rw [← this, β.pair_relabel, slack, add_sub_cancel_right]

theorem pair_inward_le {y : P.Point (Z × A × U)} (acute : 0 ≤ ⟪P.info fun z : Z × A × U => z.2.2, y⟫) (a R : ℝ≥0) :
    β.pair (a • P.sum 0 (vertical A U P) ∔ R • inward s A Z U P) y ≤ (a + R * s) * β.pair (P.sum 0 (vertical A U P)) y := by
  rw [P.info_comp_snd Prod.snd, P.info_snd] at acute
  have e : a • P.sum 0 (vertical A U P) ∔ R • inward s A Z U P = P.sum 0 (P.sum ((a + R * s) • P.neg A) ((R * s) • P.neg U)) := by
    simp only [inward, vertical, ← P.sum_neg, P.smul_sum, P.sum_coneAdd_sum, EuclideanCone.smul_zero, zero_coneAdd, smul_smul, smul_coneAdd_smul]
  have := β.pair_add_pair_le_coneAdd (y := P.sum (0 : P.Point Z) (P.sum ((a + R * s) • P.neg A) ((R * s) • P.neg U)))
    (m := (R * s) • P.sum 0 (P.sum 0 (P.whole U))) (fun _ => by simp [P.smul_sum, CatZeroCone.inner_smul_left]; linarith) y
  rw [show P.sum 0 (P.sum ((a + R * s) • P.neg A) ((R * s) • P.neg U)) ∔ (R * s) • P.sum 0 (P.sum 0 (P.whole U)) =
    (a + R * s) • P.sum (0 : P.Point Z) (vertical A U P) by
      simp only [vertical, P.smul_sum, P.sum_coneAdd_sum, EuclideanCone.smul_zero, coneAdd_zero, ← smul_coneAdd, P.neg_coneAdd_whole],
    β.smul_pair, β.smul_pair, ← e] at this
  exact (le_add_of_nonneg_right (mul_nonneg (R * s).2 (acute.trans (β.inner_le_pair ..)))).trans this

variable {d : W → Λ} (h : Depth.Apart Finset.univ d) {ℓ : W → A →+ C} (f : W → Z → C) (f' : W → U → C)

variable (G s ℓ) in
def both : G.points.Point (Z × A × U) := G.points.relabel outer (equations G s h ℓ fun w z => f w z.1 + f' w z.2)

theorem both_eq : both G s h ℓ f f' = upper G h s fun w z => ℓ w z.2.1 - (f w z.1 + f' w z.2.2) := relabel_upper h _ fun _ _ _ => Iff.rfl

theorem AreForms.dist_degenerate (k : AreForms d s ℓ) : dist (both G s h ℓ f f' ∔ inward s A Z U _) (testOf s Z (equations G s h ℓ f')) ^ 2 ≤
    2 * (⟪inward s A Z U _, both G s h ℓ f f'⟫ + s * log (Nat.card A)) := by
  let e w : Equiv.Perm (Z × A × U) := .prodCongrRight fun z => slide fun _ => surjInv (k.onto w) (f w z)
  let x w := (s : ℝ≥0) • G.points.info fun z : A × U => ℓ w z.1 - f' w z.2
  have uniform w := isUniform_equation (k.onto w) (f' w)
  have moved w : (s : ℝ≥0) • (G.points.info fun z : Z × A × U => ℓ w z.2.1 - (f w z.1 + f' w z.2.2)) = G.points.relabel (e w) (G.points.sum 0 (x w)) := by
    rw [← G.points.relabel_info_eq (e w) (Z := fun z => ℓ w z.2.1 - f' w z.2.2) (by rintro ⟨_, _⟩ ⟨_, _⟩; simp [e, surjInv_eq, sub_add_eq_sub_sub]),
      G.points.info_comp_snd fun z : A × U => ℓ w z.1 - f' w z.2, ← G.points.relabel_smul, G.points.smul_sum, EuclideanCone.smul_zero]
  have fixed w : G.points.relabel (e w) (inward s A Z U _) = inward s A Z U _ := by
    rw [inward, G.points.relabel_smul, ← Points.noise_infoSubWhole_fst, G.points.noise_relabel_infoSubWhole_eq (e w) (Z := Prod.fst) (W := Prod.fst) fun _ _ => Iff.rfl]
  have kept w : G.points.relabel (e w) (testOf s Z (x w)) = testOf s Z (x w) := by
    have : testOf s Z (x w) = (s : ℝ≥0) • G.points.noise fun z : Z × A × U => (id z.1, ℓ w z.2.1 - f' w z.2.2) := by
      rw [G.points.noise_infoSubWhole_prodMap (isUniform_of_injective injective_id) (uniform w), G.points.noise_infoSubWhole_of_injective injective_id, testOf_eq,
        G.points.smul_sum, EuclideanCone.smul_zero, Points.noise, smul_coneAdd]
    rw [this, G.points.relabel_smul, G.points.noise_relabel_infoSubWhole_eq (e w)]
    rintro ⟨a, _⟩ ⟨b, _⟩
    by_cases q : a = b <;> simp [e, q, add_sub_right_comm]
  have product w : ⟪inward s A Z U _, G.points.sum 0 (x w)⟫ = -(s * log (Nat.card A)) := by
    rw [inner_inward, Points.mass_smul, G.points.mass_info (uniform w), logRange_equation (k.onto w), k.card]; rfl
  have low : HtLE (inward s A Z U G.points).filt 0 := by rw [inward, ← Points.noise_infoSubWhole_fst]; exact ((noise_htLE_infoSubWhole _).smul _).mono (by simp)
  have sum : (bary h fun w => G.points.sum (0 : G.points.Point Z) (x w)) = G.points.sum 0 (equations G s h ℓ f') := by rw [← sum_bary, bary_zero]; rfl
  have := dist_bary_coneAdd h k.pos (z := fun w => G.points.relabel (e w) (G.points.sum 0 (x w))) low fun w =>
    ((product w).symm.trans (by rw [← G.points.inner_relabel (e w), fixed])).le
  have same w : G.points.relabel (e w) (G.points.sum 0 (x w)) ∔ inward s A Z U _ = G.points.sum 0 (x w) ∔ inward s A Z U _ := by
    have := kept w
    rwa [testOf, Points.relabel_coneAdd, fixed] at this
  rw [funext same] at this
  rw [bary_coneAdd h k.pos low fun w => by rw [sum, product, inner_inward, k.mass_eq], sum, dist_comm, sub_neg_eq_add] at this
  rwa [both_eq, upper, funext moved]

end

variable {I : Type} {S : Scale I} {W A C Z U : I → Type} [∀ i, Fintype (W i)] [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
  [∀ i, AddCommGroup (C i)] [∀ i, Finite (C i)] [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
  {β : I → G.points.Pairing} {y y' : ∀ i, G.points.Point (Z i × A i × U i)} {Y Y₀ : ∀ i, G.points.Point (A i × U i)}

theorem small_of_forall_pos {f a b : I → ℝ} (ha : S.Small a) (hb : S.Bounded b) (a0 : ∀ i, 0 ≤ a i) (b0 : ∀ i, 0 ≤ b i)
    (le : ∀ i, ∀ R > (0 : ℝ), f i ≤ R * a i + b i / R) : S.Small f :=
  (((ha.add S.small_one).short_sqrt.mul_sqrt (hb.add S.small_one.bounded)).const_mul 2).mono fun i => by
    have := a0 i; have := b0 i
    calc f i ≤ _ := le i (√(b i + 1) / √(a i + 1)) (by positivity)
      _ ≤ √(b i + 1) / √(a i + 1) * √(a i + 1) ^ 2 + √(b i + 1) ^ 2 / (√(b i + 1) / √(a i + 1)) := by
        gcongr <;> rw [sq_sqrt (by positivity)] <;> linarith
      _ = _ := by field_simp; norm_num

theorem short_trans {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] {a b c : ∀ i, X i} (h : S.Short fun i => dist (a i) (b i))
    (k : S.Short fun i => dist (b i) (c i)) : S.Short fun i => dist (a i) (c i) := (h.add k).mono (fun _ => dist_nonneg) fun _ => dist_triangle ..

theorem short_symm {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] {a b : ∀ i, X i} (h : S.Short fun i => dist (a i) (b i)) :
    S.Short fun i => dist (b i) (a i) := h.mono (fun _ => dist_nonneg) fun _ => (dist_comm ..).le

theorem bounded_of_dist {a b : ∀ i, G.points.Point (Z i)} (h : S.Bounded fun i => dist (a i) (b i) ^ 2) (k : S.Bounded fun i => ‖b i‖ ^ 2) :
    S.Bounded fun i => ‖a i‖ ^ 2 := ((h.add k).const_mul 2).mono fun i => by
  linarith [EuclideanCone.dist_sq_eq (a i) (b i), EuclideanCone.inner_le_norm_mul_norm (a i) (b i), sq_nonneg (‖a i‖ - 2 * ‖b i‖)]

variable (S s β y Y) in
structure Degenerates : Prop where
  short : S.Short fun i => dist (y i ∔ inward s _ _ _ _) (testOf s (Z i) (Y i))
  excess : S.Small fun i => (β i).pair (inward s _ _ _ _) (y i) - ⟪inward s _ _ _ _, y i⟫
  slack : S.Small fun i => slack (β i) (Y i)

variable [mod : S.Moderate A] [∀ i, (β i).IsLocal]

theorem degenerates {d : ∀ i, W i → Λ} (h : ∀ i, Depth.Apart Finset.univ (d i)) {ℓ : ∀ i, W i → A i →+ C i} (k : ∀ i, AreForms (d i) s (ℓ i))
    (f : ∀ i, W i → Z i → C i) (f' : ∀ i, W i → U i → C i)
    (good : S.Small fun i => slack (β i) (equations G s (h i) (ℓ i) fun w (z : Z i × U i) => f i w z.1 + f' i w z.2)) :
    Degenerates s S β (fun i => both G s (h i) (ℓ i) (f i) (f' i)) fun i => equations G s (h i) (ℓ i) (f' i) := by
  have le i a R := (pair_inward_le (s := s) (β i) (y := both G s (h i) (ℓ i) (f i) (f' i))
    (by rw [both_eq]; exact inner_info_upper _ (k i).pos ..) a R).trans_eq (congrArg _ (pair_vertical_outer ..))
  have top i := le i 0 1
  simp only [EuclideanCone.zero_smul, zero_coneAdd, one_smul, NNReal.coe_zero, NNReal.coe_one, zero_add, one_mul] at top
  have near i := (k i).dist_degenerate (G := G) (h i) (f i) (f' i)
  have low i := (sq_nonneg _).trans (near i)
  have short : S.Short fun i => dist (both G s (h i) (ℓ i) (f i) (f' i) ∔ inward s _ _ _ _) (testOf s (Z i) (equations G s (h i) (ℓ i) (f' i))) :=
    (good.const_mul (2 * s)).mono fun i => by linarith [near i, ((β i).inner_le_pair ..).trans (top i)]
  refine ⟨short, (good.const_mul s).mono fun i => by linarith [top i, low i], ?_⟩
  have rest := good.add (short.mul (bounded_vertical (G := G) (A := A) (Z := U)))
  refine (Small.add ?_ rest).mono fun i => (sub_add_cancel ..).ge
  refine small_of_forall_pos (good.const_mul s) (mod.bounded.const_mul 2⁻¹) (fun i => mul_nonneg s.cast_nonneg ((k i).slack_nonneg ..))
    (fun i => by positivity) fun i R pos => ?_
  lift R to ℝ≥0 using pos.le
  have far := le_of_abs_le <| (opposed_inward s (A i) (Z i) (U i) (β i)).abs_pair_sub_far_le (splits_inward (vertical ..))
    (splits_inward (equations G s (h i) (ℓ i) (f' i))) (both G s (h i) (ℓ i) (f i) (f' i)) (R := R) pos
  have := le i 1 R
  rw [one_smul, NNReal.coe_one] at this
  rw [Points.norm_zero_sum, norm_vertical_sq, (β i).pair_sum, (β i).pair_zero, ← div_div, div_eq_inv_mul _ (2 : ℝ)] at far
  rw [slack, testOf]
  linarith [mul_nonneg pos.le (low i)]

variable [S.Moderate U]

omit [∀ i, (β i).IsLocal] in
theorem bounded_inward : S.Bounded fun i => ‖inward s (A i) (Z i) (U i) G.points‖ ^ 2 :=
  ((Moderate.bounded (S := S) (A := fun i => A i × U i)).const_mul (s ^ 2)).mono fun i => by
    rw [inward, EuclideanCone.norm_smul, mul_pow, Points.norm_zero_sum, Points.norm_neg_sq]; rfl

theorem bounded_add_inward (h : S.Bounded fun i => ‖y i‖ ^ 2) : S.Bounded fun i => ‖y i ∔ inward s _ _ _ _‖ ^ 2 :=
  bounded_of_dist (bounded_inward.mono fun _ => pow_le_pow_left₀ dist_nonneg (dist_coneAdd_self ..) 2) h

omit [∀ i, (β i).IsLocal] in
theorem Degenerates.near (h : Degenerates s S β y Y) (near : S.Short fun i => dist (y' i) (y i)) : Degenerates s S β y' Y where
  short := short_trans (near.mono (fun _ => dist_nonneg) fun _ => dist_coneAdd_right_le ..) h.short
  slack := h.slack
  excess := (h.excess.add ((near.mul (bounded_inward (G := G) (s := s) (A := A) (Z := Z) (U := U))).const_mul 2)).mono fun i => by
    have := inner_sub_inner_le (inward s _ _ _ _) (y i) (y' i)
    rw [dist_comm] at this
    linarith [le_of_abs_le ((β i).abs_pair_sub_le_right (inward s _ _ _ _) (y' i) (y i))]

theorem Degenerates.small_slack (h : Degenerates s S β y Y) (source : S.Short fun i => dist (y' i ∔ inward s _ _ _ _) (testOf s (Z i) (Y₀ i)))
    (by' : S.Bounded fun i => ‖y' i‖ ^ 2) (b₀ : S.Bounded fun i => ‖Y₀ i‖ ^ 2) (mass : ∀ i, G.points.mass (Y₀ i) = G.points.mass (Y i))
    (norm : S.Small fun i => ‖Y i‖ ^ 2 - log (Nat.card (A i))) (generic : S.Small fun i => NoPoles.slack G.points.innerPairing (Y₀ i))
    (principle : S.Small fun i => ⟪testOf s (Z i) (Y₀ i), y' i⟫ - (β i).pair (testOf s (Z i) (Y₀ i)) (y i)) :
    S.Small fun i => NoPoles.slack (β i) (Y₀ i) := by
  have b₁ : S.Bounded fun i => ‖G.points.sum (0 : G.points.Point (Z i)) (Y₀ i)‖ ^ 2 := b₀.mono fun _ => by rw [Points.norm_zero_sum]
  have before : S.Small fun i => ⟪testOf s (Z i) (Y₀ i), G.points.sum 0 (Y₀ i)⟫ - ⟪testOf s (Z i) (Y₀ i), y' i⟫ :=
    (((source.mul by').add (source.mul b₁)).add (source.mul (bounded_add_inward (s := s) by'))).mono fun i => by
      have h1 := norm_coneAdd_sq_eq_inner_add_inner (y' i) (inward s _ _ _ _)
      generalize y' i ∔ inward s _ _ _ _ = w at h1 ⊢
      have h2 : _ ≤ ⟪w, testOf s (Z i) (Y₀ i)⟫ := inner_add_inner_le ..
      generalize testOf s (Z i) (Y₀ i) = u at h2 ⊢
      have h3 := inner_sub_inner_le w u w
      have h4 := inner_sub_inner_le (G.points.sum 0 (Y₀ i)) u w
      rw [dist_comm] at h3 h4
      linarith [inner_sub_inner_le (y' i) w u, EuclideanCone.inner_self w, EuclideanCone.inner_comm w (y' i), EuclideanCone.inner_comm u (y' i),
        EuclideanCone.inner_comm u (G.points.sum 0 (Y₀ i)), EuclideanCone.inner_comm w (G.points.sum 0 (Y₀ i)), EuclideanCone.inner_comm w (inward s _ _ _ _)]
  have after : S.Small fun i => (β i).pair (testOf s (Z i) (Y₀ i)) (y i) - (β i).pair (testOf s (Z i) (Y₀ i)) (G.points.sum 0 (Y i)) :=
    ((h.short.add (h.excess.short_sqrt.const_mul 2)).mul (bounded_add_inward (s := s) b₁)).mono fun i =>
      sub_le_iff_le_add'.2 <| ((opposed_inward s _ _ _ (β i)).pair_le_pair_add_norm_mul_slip (by rw [testOf_eq]; exact splits_inward _) (splits_inward (Y i)) _).trans_eq
        (congrArg _ (mul_comm ..))
  have dis : S.Short fun i => (β i).dis (Y₀ i) (Y i) := (((((before.add principle).add after).add generic).const_mul 2).add norm).mono fun i => by
    have e := pair_testOf (s := s) (Z := Z i) G.points.innerPairing (Y₀ i) (Y₀ i)
    rw [Points.Pairing.pair_self, Points.innerPairing_pair, mass] at e
    have := (sq_nonneg _).trans_eq (norm_coneAdd_sq (vertical (A i) (U i) _) (Y₀ i))
    rw [norm_vertical_sq] at this
    rw [(β i).dis_sq_eq_norm_sq_add_sub_pair, pair_testOf, e, NoPoles.slack, Points.innerPairing_pair]
    linarith
  exact (h.slack.add (dis.mul bounded_vertical)).mono fun _ => slack_le_add ..

end FontaineMazurTheory.Local.Infinity.NoPoles
