import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.Node

namespace FormsAsCovers.Near.Cross
open Filter Tests Tests.Space Tests.Sheaves Finset
open MvPolynomial (X C)
variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} (π : Patch Y k Λ) {w v φ ψ : Weight Λ} {W B D Z z u ξ Ω : P → ℝ}

noncomputable def factor (m : ℕ) : ℝ := (-1) ^ m / (2 * m).choose m

theorem factor_ne (m) : factor m ≠ 0 := div_ne_zero (by simp) (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne')

theorem pow_mul_geom {R : Type*} [CommRing R] [Algebra ℝ R] {a b : R} {m : ℕ} (x : a ^ (m + 1) = 0) (y : b ^ (m + 1) = 0) :
    a ^ m * geom (m + 1) a (-b) = algebraMap ℝ R (factor m) * (a + b) ^ (2 * m) := by
  have e : algebraMap ℝ R (factor m) * (2 * m).choose m = (-1) ^ m := by
    rw [← map_natCast (algebraMap ℝ R), ← map_mul, factor, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne')]; simp
  rw [add_pow, sum_eq_single_of_mem m (mem_range.2 (by omega)) fun i _ ne => ?_, geom_succ, show 2 * m - m = m by omega, neg_pow b]
  · linear_combination geom m a (-b) * x - a ^ m * b ^ m * e
  obtain l | l := ne.lt_or_gt
  exacts [by simp [pow_eq_zero_of_le (show m + 1 ≤ 2 * m - i by omega) y], by simp [pow_eq_zero_of_le l x]]

noncomputable def top (w : Weight Λ) : Poly P := X (weigh π.label w π.e) * X π.e ^ (2 * (k - 1))

theorem cycle_sub_top (three : 3 ≤ k) {G} (g : π.IsSplit u G) (xi : ∀ i j, X ξ - X (π.a i) ∈ Y.null (π.piece i j))
    (link : ∀ i j, X (π.e + π.a i + π.b j) ∈ Y.null ({p | w (π.label p) ≠ 0}.indicator D ⊓ π.piece i j))
    (eq : ∀ p, 0 < D p → weigh π.label w u p = weigh π.label v π.e p) : X ξ ^ (k - 1) * π.cycle w G - C (factor (k - 1)) * top π v ∈ Y.null D := by
  have bG (x) : Below (G x) π.e := (g.below x).trans (.of_le (π.piece_nonneg _ _) (π.piece_le _ _))
  have dG (x) := π.isLabel.weigh_div w (g.div x) (bG x)
  have de := π.isLabel.div
  have each (x) : X ξ ^ (k - 1) * (X (G x) * π.form w x.1 x.2) - C (factor (k - 1)) * (X (weigh π.label w (G x)) * X π.e ^ (2 * (k - 1))) ∈ Y.null D := by
    obtain ⟨i, j⟩ := x
    have move : X (weigh π.label w (G (i, j))) * π.form 1 i j - X (G (i, j)) * π.form w i j ∈ Y.null D := by
      have mv {a c} (d : a ∈ Y.Div) (b : Below a π.e) (dc : c ∈ Y.Div) (n : 0 ≤ c) (l : c ≤ π.e) := Space.mem_null.1 <| X_mul_mem (D := D)
        (π.isLabel.null (((π.isLabel.label_constant_weigh w (g.div (i, j)) (bG _)).mul (X a)).sub ((π.isLabel.label_constant_weigh w d b).mul (X (G (i, j)))))
          (fun p _ => inf_le_right.trans ((abs_of_nonneg (n p)).trans_le (l p))) fun x => ⟨_, univ_mem, by convert Ideal.zero_mem _; ring⟩) dc
      have e₁ := mv (π.left.div i) (π.below_a i) (π.left.div i) (π.left.nonneg i) (π.left.le i)
      have e₂ := mv (π.left.div i) (π.below_a i) (π.right.div j) (π.right.nonneg j) (π.right.le j)
      have e₃ := mv (π.right.div j) (π.below_b j) (π.right.div j) (π.right.nonneg j) (π.right.le j)
      have one {a} : weigh π.label 1 a = a := by ext; simp [weigh]
      obtain ⟨m, a, b⟩ : ∃ m, k - 1 = m + 1 + 1 ∧ k - 2 = m + 1 := ⟨k - 3, by omega⟩
      simp only [Space.mem_null, Patch.form, one, map_sub, map_mul, map_pow, map_neg, map_geom, mk_X, a, b] at e₁ e₂ e₃ ⊢
      rw [geom_succ]
      linear_combination geom (m + 1) (Y.cls D (π.a i)) (-Y.cls D (π.b j)) * e₁ + (-Y.cls D (π.b j)) ^ m * (e₃ - e₂)
    obtain ⟨c, c0, l⟩ := π.weigh_below w (bG (i, j)) (g.below _)
    suffices X ξ ^ (k - 1) * π.form 1 i j - C (factor (k - 1)) * X π.e ^ (2 * (k - 1)) ∈ Y.null ({p | w (π.label p) ≠ 0}.indicator D ⊓ π.piece i j) by
      convert sub_mem (X_mul_mem (D := D) (null_of_le this (c + 1) fun p q => ?_) (dG (i, j))) (Ideal.mul_mem_left _ (X ξ ^ (k - 1)) move) using 1
      · ring
      obtain ⟨a, b⟩ := lt_min_iff.1 q
      have := π.piece_nonneg i j p
      rw [Pi.inf_apply, Pi.inf_apply, Set.indicator_of_mem (s := {p | w (π.label p) ≠ 0}) (left_ne_zero_of_mul (abs_pos.1 b)), mul_min_of_nonneg _ _ (by positivity)]
      exact min_le_min (by nlinarith) ((l p).trans (mul_le_mul_of_nonneg_right (by simp) this))
    have a := Space.mem_null.1 (null_mono (D' := {p | w (π.label p) ≠ 0}.indicator D ⊓ π.piece i j) (π.left.pow de i) fun p _ =>
      inf_le_right.trans (sub_le_sub_left le_sup_left _))
    have b := Space.mem_null.1 (null_mono (D' := {p | w (π.label p) ≠ 0}.indicator D ⊓ π.piece i j) (π.right.pow de j) fun p _ =>
      inf_le_right.trans (sub_le_sub_left le_sup_right _))
    have x := Space.mem_null.1 (null_mono (D' := {p | w (π.label p) ≠ 0}.indicator D ⊓ π.piece i j) (xi i j) fun p _ => inf_le_right)
    have e := cls_eq_zero.2 (link i j)
    rw [cls_add (add_mem de (π.left.div i)) (π.right.div j), cls_add de (π.left.div i), add_assoc, add_eq_zero_iff_eq_neg] at e
    have one {a} : weigh π.label 1 a = a := by ext; simp [weigh]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' π.two_le
    simp only [Space.mem_null, Patch.form, one, map_sub, map_mul, map_pow, map_neg, map_geom, mk_X, mk_C, sub_eq_zero] at a b x ⊢
    rw [x, e, (even_two_mul _).neg_pow]
    refine .trans ?_ (pow_mul_geom (m := m + 1) a b)
    rw [geom_succ (k := m + 1)]; simp only [Nat.add_sub_cancel, Nat.add_succ_sub_one]; ring
  have sum (s : Finset _) : Y.cls D (∑ x ∈ s, weigh π.label w (G x)) = ∑ x ∈ s, Y.cls D (weigh π.label w (G x)) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s _ ih => rw [sum_cons, sum_cons, cls_add (dG x) (sum_mem fun x _ => dG x), ih]
  have e := cls_congr (D := D) (fun p q => by rw [← eq p q, ← g.sum]; simp [weigh, mul_sum]) (sum_mem (t := univ) fun x _ => dG x)
    (π.isLabel.weigh_div v de (.of_le π.isLabel.nonneg le_rfl))
  have := Space.mem_null.1 (sum_mem (t := univ) fun x _ => each x)
  simpa only [Space.mem_null, Patch.cycle, top, map_sum, map_sub, map_mul, mk_X, ← e, sum, sum_sub_distrib, mul_sum, sum_mul] using this

theorem isTest_far (d : Z ∈ Y.Div) (n : 0 ≤ Z) (cv : Y.ConvexOn {p | 0 < Z p} (-Z)) (w) :
    ∀ᶠ T in Y.rich, ∀ a χ t, T.IsTest (T.LiesOn Z) a χ → π.IsFar T w Z χ t → ∃ c, T.IsTest (T.LiesOn Z) c t := by
  obtain ⟨H, h⟩ := π.exists_bounded
  obtain ⟨K, pos, le⟩ := π.exists_weight_le w
  filter_upwards [eventually_absorbs (h.left ⟨0, two_pos.trans_le π.two_le⟩).convex, π.isTest h d n cv (s := K + 1) (w := (K + 1) • ((K + 1)⁻¹ • w).clip)
    (by positivity) fun x => by grw [Weight.smul_apply, abs_mul, Weight.abs_clip_apply_le_one, mul_one, abs_of_pos (by positivity)]] with T ⟨R, o, nef⟩ h a χ t test far
  exact ⟨_, h R a χ t o nef (test.mono fun _ m => m.mono fun _ _ => inf_le_left) (far.congr fun p q => (Weight.mul_clip_inv_smul_of_abs_le (by linarith) (by linarith [le p q])).symm)⟩

structure IsCrossing (Y : Space P) (W B z Ω : P → ℝ) : Prop where
  near : W ∈ Y.Div ∧ 0 ≤ W
  fibre : z ∈ Y.Div ∧ 0 ≤ z
  big : Below z Ω
  far : B ∈ Y.small .univ Ω
  concave : Y.ConvexOn {p | 0 < (W ⊓ z) p} (-(W ⊓ z))
  flat : X B ∈ Y.null (W ⊓ z) ∧ X z ∈ Y.null (W ⊓ z)

structure Profiles (W B z e r φ ψ : ℝ) : Prop where
  mem : φ ∈ Set.Icc 0 1
  main : 0 ≤ r
  le : W ≤ φ * e + r
  ge : 0 < z → φ * e ≤ W
  far : 0 < z → z < W → B = ψ * z

def Restricts {T : Sheaves P} (F : T.Formal Ω) (z W : P → ℝ) (x y : T.Ring) (O : T.Ob) : Prop :=
  T.LiesOn z O ∧ ∀ c t, T.IsTest (T.LiesOn (W ⊓ z)) c t → F.res z (T.act x t) = T.res W (T.act y t) O

theorem formally_and {Q Q'} (h : Y.Formally z Ω W Q) (k : Y.Formally z Ω W Q') : Y.Formally z Ω W fun T F => Q T F ∧ Q' T F :=
  (Formally.all (Q := (cond · Q Q')) (Bool.forall_bool.2 ⟨k, h⟩)).mp (.of_forall fun _ _ a => ⟨a true, a false⟩)

theorem act_comm {T : Sheaves P} (x y χ) : T.act x (T.act y χ) = T.act y (T.act x χ) := by
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul]; rfl

theorem IsCrossing.patch (h : IsCrossing Y W B z Ω) (three : 3 ≤ k) (xi : ∀ i j, X ξ - X (π.a i) ∈ Y.null (π.piece i j))
    (link : ∀ i j, X (π.e + π.a i + π.b j) ∈ Y.null ({p | w (π.label p) ≠ 0}.indicator z ⊓ π.piece i j))
    (pro : ∀ p, 0 < π.e p → w (π.label p) ≠ 0 → Profiles (W p) (B p) (z p) (π.e p) (π.main p) (φ (π.label p)) (ψ (π.label p))) :
    Y.Formally z Ω W fun T F => F.In (T.LiesOn (W ⊓ z)) → ∀ a χ x y O t, T.IsTest (T.LiesOn z) a χ → Restricts F z W x y O →
      π.IsFar T w (W ⊓ z) (T.act x χ) t → F.signed B (T.op (X ξ ^ (k - 1)) t) = factor (k - 1) * T.op (top π (φ * (ψ * w))) (T.act y χ) O := by
  have dZ := inf_div h.near.1 h.fibre.1
  have nZ := le_inf h.near.2 h.fibre.2
  have le (p) (e : 0 < π.e p) (n : w (π.label p) ≠ 0) : W p ≤ π.e p + π.main p := by nlinarith [(pro p e n).le, (pro p e n).mem.2]
  have self := Below.of_le π.isLabel.nonneg le_rfl
  let u := W ⊓ (weigh π.label φ π.e ⊔ 0)
  have nu : 0 ≤ u := le_inf h.near.2 le_sup_right
  obtain ⟨G, g⟩ := π.exists_split (u := u) (inf_div h.near.1 (sup_div (π.isLabel.weigh_div φ π.isLabel.div self) (zero_mem _))) nu
    ((π.weigh_below φ self self).mono fun p => (abs_of_nonneg (nu p)).trans_le (inf_le_right.trans (max_le (le_abs_self _) (abs_nonneg _))))
  have part : π.IsPart (ψ * w) W u := ⟨h.near.1, inf_le_left, 1, zero_le_one, fun p e n => by
    obtain ⟨-, a, b, -⟩ := pro p e (right_ne_zero_of_mul n)
    simp only [u, Pi.inf_apply, Pi.sup_apply, weigh]; clear * - a b; grind⟩
  have null := cycle_sub_top π (w := ψ * w) (v := φ * (ψ * w)) (D := z) three g xi
    (fun i j => null_mono (link i j) fun p _ => min_le_min_right _ 
      (Set.indicator_le_indicator_of_subset (by simp +contextual) h.fibre.2 p)) fun p q => by
      obtain e | e := (show 0 ≤ π.e p from π.isLabel.nonneg p).eq_or_lt'
      · simp [u, weigh, e, show 0 ≤ W p from h.near.2 p]
      by_cases n : w (π.label p) = 0; · simp [weigh, n]
      simp only [u, weigh, Pi.inf_apply, Pi.sup_apply, Pi.zero_apply, Weight.mul_apply, max_eq_left (mul_nonneg (pro p e n).mem.1 e.le), min_eq_right ((pro p e n).ge q)]
      ring
  refine (formally_of_deep h.near.1 h.near.2 h.fibre.1 h.fibre.2 h.far (mem_small.2 ⟨h.fibre.1, h.big⟩) h.flat.1 h.flat.2).mp ?_
  filter_upwards [signed_deep π (w := w) (ψ := ψ) (S := (W - z) ⊓ z) three h.fibre.1 h.fibre.2 h.big h.far (inf_div (sub_mem h.near.1 h.fibre.1) h.fibre.1) dZ
      (inf_le_inf_right _ (sub_le_self _ h.fibre.2)) fun p q e n => have q := lt_min_iff.1 q
        ⟨(pro p e n).far q.2 (sub_pos.1 q.1), (sub_pos.1 q.1).le.trans (le p e n)⟩,
    π.isFar (w := ψ * w) ⟨dZ, nZ, one_pos, fun p e n => (inf_le_left.trans (le p e (right_ne_zero_of_mul n))).trans (one_mul _).ge⟩,
    isTest_far π dZ nZ h.concave w, isTest_far π dZ nZ h.concave (ψ * w), g.res_eq_cycle part dZ, eventually_null null h.fibre.1,
    eventually_inf h.near.1 h.fibre.1] with T deep exist bound bound' cycle null inf F cut on a χ x y O t test res far
  have q := thick_liesOn (T := T) z
  have down {χ D} (t : ∃ a, T.IsTest (T.LiesOn z) a χ) (l : D ≤ z) : ∃ a, T.IsTest (T.LiesOn D) a χ := t.imp fun _ t => t.mono fun _ m => m.mono fun p _ => l p
  obtain ⟨_, test'⟩ := q.exists_op test (X ξ ^ (k - 1))
  have far' := exist _ _ (down ⟨_, test'⟩ (inf_le_left.trans inf_le_right)).choose_spec
  obtain ⟨_, tx⟩ := down (D := W ⊓ z) (q.exists_act test' x) inf_le_right
  have f₁ : π.IsFar T w (W ⊓ z) (T.act x (T.op (X ξ ^ (k - 1)) χ)) (T.op (X ξ ^ (k - 1)) t) := by rw [op_apply, act_comm]; exact isFar_act far _
  have f₂ := isFar_act far' x
  rw [cut _ _ _ _ (bound _ _ _ tx f₁).choose_spec (bound' _ _ _ tx f₂).choose_spec fun F f => deep F f _ _ _ _ tx f₁ f₂,
    on.signed_nonneg (thick_liesOn _) f₂.additive h.fibre.2, res.2 _ _ (bound' _ _ _ (down ⟨_, test'⟩ inf_le_right).choose_spec far').choose_spec]
  rw [cycle _ _ _ _ q (fun M a b => inf M b a) (q.additive_act test'.additive y) (down (q.exists_act test' y) (inf_le_left.trans inf_le_right)).choose_spec
    (isFar_act far' y) O res.1, op_apply (ζ := _ ^ _), act_comm y, ← op_apply, ← op_mul, mul_comm]
  simpa only [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, op_mul (ζ := C _), op_C, Pi.smul_apply, smul_eq_mul] using null (q.exists_act test y).choose_spec res.1

variable {A : Atlas Y k Λ ι L} (N : A.Net) {f g v φ ψ : L → ℝ} {S S' : Set L} {c c' : ℝ} {H : P → ℝ} {m : ℕ} (bounded : N.Bounded H m)
include bounded

theorem test_act (b : A.Admits S Z c) (cv : Y.ConvexOn {p | 0 < Z p} (-Z)) (r : N.Rapid S f) : ∀ᶠ T in Y.rich, ∀ a a' χ χ' x, T.IsTest (T.LiesOn Z) a χ →
    T.IsTest (T.LiesOn Z) a' χ' → (∀ M, T.LiesOn Z M → T.act x χ M = χ' M) → ∀ M, T.LiesOn Z M → T.act x (N.test T f Z χ) M = N.test T f Z χ' M := by
  filter_upwards [N.isTest bounded b cv r, N.isFar b r.smooth r.support, eventually_countable_forall.2 fun l => (A.patch (N.chart l)).unique b.div]
    with T ⟨_, sum⟩ far unique a a' χ χ' x t t' e M m
  refine ((thick_liesOn Z).hasSum_act (fun M m => ((sum a χ t).1 M m).hasSum) x m).tsum_eq.symm.trans (tsum_congr fun l => ?_)
  have k := isFar_act (far l a χ t) x
  exact unique l _ χ' _ _ ⟨k.additive, fun a b => (k.cycle a b).trans ((thick_liesOn Z).op_congr e _ a), k.main⟩ (far l a' χ' t') M m

def HasNumber (f g v : L → ℝ) (W B z Ω : P → ℝ) : Prop := Y.Formally z Ω W fun T F => F.In (T.LiesOn (W ⊓ z)) → ∀ a χ x y O,
  T.IsTest (T.LiesOn z) a χ → Restricts F z W x y O →
    HasSum (fun l => factor (k - 1) * T.op (top (A.patch (N.chart l)) (A.weight (N.chart l) (N.part l * v))) (T.act y χ) O)
      (F.signed B (T.act x (N.test T g (W ⊓ z) (N.test T f (W ⊓ z) χ))))

theorem IsCrossing.hasNumber (h : IsCrossing Y W B z Ω) (three : 3 ≤ k) {ξ} (cross : N.Crossing f g v W z Ω B ξ) (b : A.Admits S (W ⊓ z) c)
    (b' : A.Admits S' (W ⊓ z) c') (rf : N.Rapid S f) (rg : N.Rapid S' g) (sv : v ∈ A.smooth) (sφ : φ ∈ A.smooth) (sψ : ψ ∈ A.smooth)
    (xi : ∀ o i j, X (ξ o) - X ((A.patch o).a i) ∈ Y.null ((A.patch o).piece i j))
    (link : ∀ o i j, X ((A.patch o).e + (A.patch o).a i + (A.patch o).b j) ∈ Y.null ({p | A.point o p ∈ A.core o}.indicator z ⊓ (A.patch o).piece i j))
    (pro : ∀ o p, 0 < (A.patch o).e p → A.point o p ∈ A.core o → A.point o p ∈ S →
      Profiles (W p) (B p) (z p) ((A.patch o).e p) ((A.patch o).main p) (φ (A.point o p)) (ψ (A.point o p))) : HasNumber N f g (φ * (ψ * (v * f))) W B z Ω := by
  have s := mul_mem sv rf.smooth
  have supp {l p} (e : 0 < (A.patch (N.chart l)).e p) (n : A.weight (N.chart l) (N.part l * (v * f)) ((A.patch (N.chart l)).label p) ≠ 0) :
      A.point (N.chart l) p ∈ A.core (N.chart l) ∧ A.point (N.chart l) p ∈ S := by
    rw [Atlas.weight_eq (N.part_smooth l s) e] at n
    exact ⟨N.part_core l _ n, rf.support (right_ne_zero_of_mul (right_ne_zero_of_mul n))⟩
  have one (l) := h.patch (A.patch (N.chart l)) (w := A.weight (N.chart l) (N.part l * (v * f))) (φ := A.weight (N.chart l) φ) (ψ := A.weight (N.chart l) ψ) three (xi _)
    (fun i j => null_mono (link _ i j) fun p q => by
      obtain ⟨a, b⟩ := lt_min_iff.1 q
      exact min_le_min_right _ ((Set.indicator_le_self' (fun p _ => h.fibre.2 p) p).trans
        (Set.indicator_of_mem (s := {p | A.point _ p ∈ A.core _}) (supp (b.trans_le (Patch.piece_le _ _ _ p)) (indicator_pos.1 a).1).1 z).ge)) fun p e n => by
      rw [Atlas.weight_eq sφ e, Atlas.weight_eq sψ e]; exact pro _ p e (supp e n).1 (supp e n).2
  refine (formally_and cross (.all one)).mp ?_
  filter_upwards [test_act N bounded b h.concave rf, test_act N bounded b' h.concave rg, N.isTest bounded b h.concave rf, eventually_small h.far,
    N.isFar b s ((Function.support_mul_subset_right ..).trans rf.support)] with T af ag ⟨_, tf⟩ small far F all on a χ x y O test res
  have t := test.mono fun _ (m : T.LiesOn (W ⊓ z) _) => m.mono fun _ _ => inf_le_right
  obtain ⟨_, t'⟩ := (thick_liesOn _).exists_act t x
  rw [on.signed_congr (thick_liesOn _) small fun M m _ => ag _ _ _ _ x (tf _ _ t).2 (tf _ _ t').2 (af _ _ _ _ x t t' fun _ _ => rfl) M m]
  refine (all.1 on _ _ t').congr_fun fun l => .trans ?_ (all.2 l on a χ x y O _ test res (far l _ _ t')).symm
  refine congrArg (fun u => factor (k - 1) * T.op (X u * X (A.patch (N.chart l)).e ^ (2 * (k - 1))) (T.act y χ) O) (funext fun p => ?_)
  obtain e | e := (show 0 ≤ (A.patch (N.chart l)).e p from (A.patch _).isLabel.nonneg p).eq_or_lt'; · simp [weigh, e]
  simp only [weigh, Weight.mul_apply, Atlas.weight_eq sφ e, Atlas.weight_eq sψ e, Atlas.weight_eq (N.part_smooth l s) e,
    Atlas.weight_eq (N.part_smooth l (mul_mem sφ (mul_mem sψ s))) e, Pi.mul_apply]
  ring

end FormsAsCovers.Near.Cross
