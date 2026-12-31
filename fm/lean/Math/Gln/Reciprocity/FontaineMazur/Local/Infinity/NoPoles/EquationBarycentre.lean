import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.Defs
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Grading.BarycentreAverager
import Gln.Reciprocity.FontaineMazur.Boxes.Local.Degeneration

noncomputable section

open Real Function CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {W Y Z Z' α α' : Type} [Fintype W] [Finite Y] [Nonempty Y] [Finite Z]
  [Nonempty Z] [Finite Z'] [Nonempty Z'] {d : W → Λ} {s : ℕ} {P : Points}





theorem dist_coneAdd_self (x m : P.Point Y) : dist (x ∔ m) x ≤ ‖m‖ := by
  refine le_of_sq_le_sq ?_ (EuclideanCone.norm_nonneg _)
  have := inner_add_inner_le x x m
  rw [EuclideanCone.inner_self] at this
  rw [dist_comm, EuclideanCone.dist_sq_eq, norm_coneAdd_sq]; linarith

@[simp] theorem norm_vertical_sq : ‖vertical Y Z P‖ ^ 2 = log (Nat.card Y) := by simp [vertical, Points.norm_neg_sq]

theorem slack_le_add (β : P.Pairing) (x y : P.Point (Y × Z)) : slack β x ≤ slack β y + β.dis x y * ‖vertical Y Z P‖ := by
  unfold slack; linarith [le_of_abs_le (β.abs_pair_sub_le_norm_mul_pairingDist (vertical Y Z P) x y)]

theorem slack_generic_le (β : P.Pairing) (y : P.Point (Y × Z)) : slack P.innerPairing y ≤ slack β y := by
  simpa [slack] using β.inner_le_pair ..

@[simp] theorem slack_relabel (β : P.Pairing) (e : Z ≃ Z') (y : P.Point (Y × Z)) :
    slack β (P.relabel (.prodCongr (.refl Y) e) y) = slack β y := by
  rw [slack, slack, ← β.pair_relabel (.prodCongr (.refl Y) e) _ y, vertical, vertical, P.relabel_prodCongr]; simp

@[simp] theorem slack_sum_zero (β : P.Pairing) (y : P.Point (Y × Z)) :
    slack β (P.relabel (.prodAssoc Y Z Z') (P.sum y 0)) = slack β y := by
  rw [slack, vertical, ← P.sum_zero, ← P.relabel_prodAssoc, β.pair_relabel]; simp [slack, vertical]

variable (h : Depth.Apart Finset.univ d)

theorem relabel_upper (e : Y ≃ Z) {κ : W → Y → α} {κ' : W → Z → α'} (same : ∀ w x y, κ w x = κ w y ↔ κ' w (e x) = κ' w (e y)) :
    G.points.relabel e (upper G h s κ) = upper G h s κ' := by
  rw [upper, relabel_bary]
  exact congrArg _ (funext fun w => by rw [G.points.relabel_smul, G.points.relabel_info_eq e (same w)])

theorem upper_congr {κ : W → Y → α} {κ' : W → Y → α'} (same : ∀ w x y, κ w x = κ w y ↔ κ' w x = κ' w y) :
    upper G h s κ = upper G h s κ' := by simp only [upper, G.points.info_congr (same _)]

theorem upper_fst (κ : W → Y → α) : (upper G h s fun w (z : Y × Z) => κ w z.1) = G.points.sum (upper G h s κ) 0 := by
  rw [upper, upper, ← bary_zero h, sum_bary]
  exact congrArg _ (funext fun w => by rw [G.points.info_comp_fst (κ w), G.points.smul_sum, EuclideanCone.smul_zero])

theorem upper_snd (κ : W → Y → α) : (upper G h s fun w (z : Z × Y) => κ w z.2) = G.points.sum 0 (upper G h s κ) := by
  rw [upper, upper, ← bary_zero h, sum_bary]
  exact congrArg _ (funext fun w => by rw [G.points.info_comp_snd (κ w), G.points.smul_sum, EuclideanCone.smul_zero])

theorem logRange_le [Finite α] (f : Y → α) : logRange f ≤ log (Nat.card α) :=
  log_natCast_mono (Finite.card_subtype_le _)

theorem norm_upper_sq_le [Finite α] (κ : W → Y → α) : ‖upper G h s κ‖ ^ 2 ≤ s ^ 2 * log (Nat.card α) := by
  have : ‖upper G h s κ‖ ≤ s * √(log (Nat.card α)) := Scheme.norm_bary_le h (by positivity) fun w => by
    rw [EuclideanCone.norm_smul]
    exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ((G.points.norm_info_sq_le _).trans (logRange_le _))) s.cast_nonneg
  simpa [mul_pow, sq_sqrt (log_natCast_nonneg _)] using pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) this 2

variable (pos : 0 < totalSize d)
include pos

theorem le_inner_upper {u : G.points.Point Y} (hu : HtLE u.filt 0) {κ : W → Y → α} {c : ℝ} (le : ∀ w, c ≤ ⟪u, G.points.info (κ w)⟫) :
    s * c ≤ ⟪u, upper G h s κ⟫ :=
  le_inner_bary h pos hu fun w _ => by rw [EuclideanCone.inner_smul_right]; exact mul_le_mul_of_nonneg_left (le w) s.cast_nonneg

theorem inner_info_upper (f : Y → α') (κ : W → Y → α) : 0 ≤ ⟪G.points.info f, upper G h s κ⟫ := by
  simpa using le_inner_upper (s := s) h pos (htLE_info f) fun w => G.points.inner_info_nonneg f (κ w)

theorem dist_bary_coneAdd {z : W → G.points.Point Y} {m : G.points.Point Y} (hm : HtLE m.filt 0) {c : ℝ} (le : ∀ w, c ≤ ⟪m, z w⟫) :
    dist (bary h fun w => z w ∔ m) (bary h z ∔ m) ^ 2 ≤ 2 * (⟪m, bary h z⟫ - c) := by
  have near := pow_le_pow_left₀ dist_nonneg (dist_bary_le h (EuclideanCone.norm_nonneg m) fun w => dist_coneAdd_self (z w) m) 2
  have test : c + ‖m‖ ^ 2 ≤ ⟪m, bary h fun w => z w ∔ m⟫ := le_inner_bary h pos hm fun w _ => by
    linarith [le w, inner_add_inner_le m (z w) m, EuclideanCone.inner_self m]
  rw [EuclideanCone.dist_sq_eq] at near ⊢
  rw [EuclideanCone.inner_comm m] at test ⊢
  linarith [norm_coneAdd_sq (bary h z) m, inner_add_inner_le (bary h fun w => z w ∔ m) (bary h z) m]

theorem bary_coneAdd {z : W → G.points.Point Y} {m : G.points.Point Y} (hm : HtLE m.filt 0) (le : ∀ w, ⟪m, bary h z⟫ ≤ ⟪m, z w⟫) :
    (bary h fun w => z w ∔ m) = bary h z ∔ m := by simpa using dist_bary_coneAdd h pos hm le

theorem bary_const {m : G.points.Point Y} (hm : HtLE m.filt 0) : (bary h fun _ => m) = m := by
  simpa [bary_zero] using bary_coneAdd h pos (z := fun _ => 0) hm (by simp [bary_zero])

omit pos

variable {A C : Type} [AddCommGroup A] [Finite A] [AddCommGroup C] [Finite C]

@[simps] def slide (g : Z → A) : Equiv.Perm (A × Z) where
  toFun z := (z.1 + g z.2, z.2)
  invFun z := (z.1 - g z.2, z.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem isUniform_equation {ℓ : A →+ C} (onto : Surjective ℓ) (f : Z → C) : IsUniform fun z : A × Z => ℓ z.1 - f z.2 := by
  rw [← isUniform_comp_equiv (slide (surjInv onto ∘ f))]
  simpa [surjInv_eq] using (isUniform_addMonoidHom ℓ).comp_fst (Ω' := Z)

theorem logRange_equation {ℓ : A →+ C} (onto : Surjective ℓ) (f : Z → C) : (logRange fun z : A × Z => ℓ z.1 - f z.2) = log (Nat.card C) := by
  have : Surjective fun z : A × Z => ℓ z.1 - f z.2 := fun c =>
    ⟨(surjInv onto (c + f (Classical.arbitrary Z)), Classical.arbitrary Z), by simp [surjInv_eq]⟩
  simp [logRange, this.range_eq]

variable (G s) in
abbrev equations (ℓ : W → A →+ C) (f : W → Z → C) : G.points.Point (A × Z) := upper G h s fun w z => ℓ w z.1 - f w z.2

variable (d s) in
structure AreForms (ℓ : W → A →+ C) : Prop where
  pos : 0 < totalSize d
  onto : ∀ w, Surjective (ℓ w)
  card : log (Nat.card A) = s * log (Nat.card C)

namespace AreForms

variable {ℓ : W → A →+ C} (k : AreForms d s ℓ) (f : W → Z → C)
include k

theorem mass_eq : G.points.mass (equations G s h ℓ f) = log (Nat.card A) :=
  add_neg_eq_zero.1 <| abs_nonpos_iff.1 <| abs_mass_bary_le h k.pos fun w => by
    rw [Points.mass_smul, G.points.mass_info (isUniform_equation (k.onto w) _), logRange_equation (k.onto w), k.card]; simp

theorem norm_sq_le : ‖equations G s h ℓ f‖ ^ 2 ≤ s * log (Nat.card A) := (norm_upper_sq_le ..).trans (by rw [k.card]; linarith)

theorem slack_nonneg (β : G.points.Pairing) : 0 ≤ slack β (equations G s h ℓ f) := by
  refine le_trans ?_ (slack_generic_le ..)
  rw [slack, Points.innerPairing_pair, vertical, ← Points.noise_infoSubWhole_snd, Points.noise_inner_infoSubWhole_left, k.mass_eq, sub_add_cancel]
  exact inner_info_upper h k.pos ..

theorem norm_sq_add_slack_le : ‖equations G s h ℓ f‖ ^ 2 + slack G.points.innerPairing (equations G s h ℓ f) ≤
    log (Nat.card A) + dist (upper G h s fun w => ⇑(ℓ w)) (G.points.whole A) * ‖equations G s h ℓ f‖ := by
  obtain ⟨m, -, bar⟩ := Grading.exists_barycentreData G (A × Z) h k.pos s
  have data w : (G.points.info fun z : A × Z => ℓ w z.1 - f w z.2) ∔ G.points.info Prod.snd = G.points.sum (G.points.info (ℓ w)) (G.points.whole Z) := by
    have split : G.points.sum (G.points.info (ℓ w)) (G.points.whole Z) = G.points.info fun z : A × Z => (ℓ w z.1, z.2) := by
      rw [← G.points.info_of_injective injective_id, ← G.points.info_prodMap (isUniform_addMonoidHom (ℓ w)) (isUniform_of_injective injective_id)]; rfl
    let e := slide (surjInv (k.onto w) ∘ f w)
    rw [← G.points.relabel_info_eq e (Z := fun z => ℓ w z.1) (W := fun z => ℓ w z.1 - f w z.2) (by simp [e, surjInv_eq]),
      ← G.points.relabel_info_eq e (Z := Prod.snd) (W := Prod.snd) (by simp [e]), ← Points.relabel_coneAdd, G.points.info_comp_fst (ℓ w),
      Points.info_snd, Points.sum_coneAdd_sum, coneAdd_zero, zero_coneAdd, split]
    exact G.points.relabel_info_eq e fun x y => by by_cases q : x.2 = y.2 <;> simp [e, q]
  have add := m.add (z := fun w => G.points.info fun z : A × Z => ℓ w z.1 - f w z.2) (fun _ => .info _) (.info Prod.snd)
  rw [bar, bar, funext fun w => (congrArg ((s : ℝ≥0) • ·) (data w)).trans (G.points.smul_sum ..)] at add
  rw [← sum_bary, bary_const h k.pos ((htLE_whole.smul _).mono (by simp))] at add
  change ‖equations G s h ℓ f‖ ^ 2 + _ * ⟪equations G s h ℓ f, _⟫ ≤ ⟪equations G s h ℓ f, G.points.sum (upper G h s fun w => ⇑(ℓ w)) _⟫ at add
  generalize equations G s h ℓ f = y at add ⊢
  have near := inner_sub_inner_le y (G.points.sum (upper G h s fun w => ⇑(ℓ w)) ((s : ℝ≥0) • G.points.whole Z))
    (G.points.sum (G.points.whole A) ((s : ℝ≥0) • G.points.whole Z))
  have super := inner_add_inner_le y (G.points.sum (G.points.whole A) ((s : ℝ≥0) • G.points.whole Z)) (G.points.sum (G.points.neg A) 0)
  rw [← EuclideanCone.inner_smul_right, Points.info_snd, G.points.smul_sum, EuclideanCone.smul_zero] at add
  rw [Points.dist_sum_left] at near
  rw [Points.sum_coneAdd_sum, Points.whole_coneAdd_neg, coneAdd_zero] at super
  rw [slack, Points.innerPairing_pair, EuclideanCone.inner_comm, vertical]
  linarith

end AreForms

section Scale

variable {I : Type} {S : Scale I} {W A C Z : I → Type} [∀ i, Fintype (W i)] [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
  [∀ i, AddCommGroup (C i)] [∀ i, Finite (C i)] [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] {d : ∀ i, W i → Λ}
  (h : ∀ i, Depth.Apart Finset.univ (d i)) {ℓ : ∀ i, W i → A i →+ C i} {f f' : ∀ i, W i → Z i → C i}

theorem exists_short {F : (Σ i, W i) → ℝ} (k : (S.comap Sigma.fst).Short F) : ∃ e, S.Short e ∧ (∀ i, 0 ≤ e i) ∧ ∀ i w, F ⟨i, w⟩ ≤ e i :=
  have ⟨_, small, le⟩ := comap_small.1 k.small
  ⟨_, small.short_sqrt, fun _ => sqrt_nonneg _, fun i w => le_sqrt_of_sq_le (le ⟨i, w⟩)⟩

variable (G s) in
theorem short_equations (onto : ∀ i w, Surjective (ℓ i w)) (close : (S.comap Sigma.fst).Close (fun j : Σ i, W i => f j.1 j.2) fun j => f' j.1 j.2) :
    S.Short fun i => dist (equations G s (h i) (ℓ i) (f i)) (equations G s (h i) (ℓ i) (f' i)) := by
  have c := (Close.rfl (f := fun (j : Σ i, W i) (z : A j.1 × Z j.1) => ℓ j.1 j.2 z.1)).sub (close.comp fun _ z => z.2)
  obtain ⟨e, short, pos, le⟩ := exists_short ((c.determines.short (fun _ => G.points) c.symm.determines
    (fun _ => isUniform_equation (onto _ _) _) fun _ => isUniform_equation (onto _ _) _).const_mul s)
  exact short.mono (fun _ => dist_nonneg) fun i => dist_bary_le _ (pos i) fun w => (EuclideanCone.dist_smul_smul ..).trans_le (le i w)

variable [mod : S.Moderate A]

theorem bounded_vertical : S.Bounded fun i => ‖vertical (A i) (Z i) G.points‖ ^ 2 := mod.bounded.mono fun _ => norm_vertical_sq.le

theorem small_slack_of_short {β : I → G.points.Pairing} {x y : ∀ i, G.points.Point (A i × Z i)} (short : S.Short fun i => dist (x i) (y i))
    (small : S.Small fun i => slack (β i) (y i)) : S.Small fun i => slack (β i) (x i) :=
  (small.add ((short.mono (fun i => (β i).inducedDist_nonneg ..) fun i => (β i).pairingDist_le_dist ..).mul bounded_vertical)).mono fun _ => slack_le_add ..

variable (k : ∀ i, AreForms (d i) s (ℓ i))
include k

variable (G S f) in
theorem bounded_equations : S.Bounded fun i => ‖equations G s (h i) (ℓ i) (f i)‖ ^ 2 := (mod.bounded.const_mul s).mono fun i => (k i).norm_sq_le ..

variable (f) in
theorem small_norm_equations (spans : S.Short fun i => dist (upper G (h i) s fun w => ⇑(ℓ i w)) (G.points.whole _)) :
    S.Small fun i => ‖equations G s (h i) (ℓ i) (f i)‖ ^ 2 - log (Nat.card (A i)) :=
  (spans.mul (bounded_equations G S h f k)).mono fun i => by
    linarith [(k i).norm_sq_add_slack_le (G := G) (h i) (f i), (k i).slack_nonneg (h i) (f i) G.points.innerPairing]

end Scale

section Rep

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {T : Tower K Ω G} {B : Boxes.Base}
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : Rep T B ι} {n : ℕ} {a b : K}

theorem traceForm_apply (e) : traceForm V n a e = (reduced V n a * e).trace := rfl

@[simp] theorem reduced_one : reduced V n 1 = 1 := by simp [reduced, V.adic_one]

theorem reduced_mul (ha : T.gal a ∈ V.sub) (hb : T.gal b ∈ V.sub) : reduced V n (a * b) = reduced V n a * reduced V n b := by
  simp only [reduced, map_mul, V.adic_mul ha hb, Matrix.map_mul]

variable (n) in
@[simps] def reducedUnit (ha : T.gal a ∈ V.sub) : (Matrix ι ι (Res B n))ˣ :=
  ⟨reduced V n a, reduced V n a⁻¹, by rw [← reduced_mul ha (by simpa)]; simp, by rw [← reduced_mul (by simpa) ha]; simp⟩

theorem traceForm_surjective [Nonempty ι] (ha : T.gal a ∈ V.sub) : Surjective (traceForm V n a) :=
  Matrix.trace_surjective.comp (reducedUnit n ha).mulLeft.surjective

theorem IsSpanningTraceSystem.areForms [Nonempty ι] {bad g u l e} {C : Probe T.toSites W} (k : IsSpanningTraceSystem V bad n g u l e C) :
    AreForms C.depth (Fintype.card (ι × ι)) fun w => traceForm V n (C.rep w).sheet :=
  ⟨k.pos, fun w => traceForm_surjective (k.mem w), by
    rw [show Nat.card (Matrix ι ι (Res B n)) = Nat.card (ι → ι → Res B n) from rfl, Nat.card_fun, Nat.card_fun]; simp [mul_assoc]⟩

end Rep

end FontaineMazurTheory.Local.Infinity.NoPoles
