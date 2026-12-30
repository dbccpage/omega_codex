import Gln.GaussianModel.FormsAsCovers.SheafTests.ThetaVanishing
import Gln.GaussianModel.FormsAsCovers.SheafTests.GluingLabels

noncomputable section
namespace FormsAsCovers.Tests.Patch
open Filter Topology Space Sheaves
open MvPolynomial (X C aeval)
variable {P Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} (π : Patch Y k Λ) {w w' : Weight Λ} {B D H : P → ℝ} {c : ℝ} {i j i' j' : Fin k}

theorem piece_div (i j) : π.piece i j ∈ Y.Div := sub_mem π.isLabel.div (sup_div (π.left.div i) (π.right.div j))
theorem piece_nonneg (i j) : 0 ≤ π.piece i j := fun p => by simp [piece, π.left.le, π.right.le]
theorem piece_le (i j) : π.piece i j ≤ π.e := fun p => by simp [piece, π.left.nonneg]
theorem piece_pos {p} : 0 < π.piece i j p ↔ π.a i p < π.e p ∧ π.b j p < π.e p := by simp [piece]
theorem below_a (i) : Below (π.a i) π.e := .of_le (π.left.nonneg i) (π.left.le i)
theorem below_b (i) : Below (π.b i) π.e := .of_le (π.right.nonneg i) (π.right.le i)
theorem weigh_a (w i) : weigh π.label w (π.a i) ∈ Y.Div := π.isLabel.weigh_div w (π.left.div i) (π.below_a i)
theorem weigh_b (w i) : weigh π.label w (π.b i) ∈ Y.Div := π.isLabel.weigh_div w (π.right.div i) (π.below_b i)

theorem exists_piece (p) : ∃ i j, π.piece i j p = π.e p :=
  (π.left.zero p).imp fun _ a => (π.right.zero p).imp fun _ b => by simp [piece, a, b]

def part (B : P → ℝ) (n : ℕ) : Option (Fin k × Fin k) → P → ℝ
  | none => B - (n : ℝ) • π.e
  | some x => π.piece x.1 x.2

theorem part_div (d : B ∈ Y.Div) (n) : ∀ x, π.part B n x ∈ Y.Div
  | none => sub_mem d (Y.Div.smul_mem _ π.isLabel.div)
  | some _ => π.piece_div _ _

theorem exists_part (B) (n : ℕ) (p) (q : 0 < B p) : ∃ x, B p ≤ (2 * n + 2) * π.part B n x p := by
  obtain ⟨i, j, e⟩ := π.exists_piece p
  have z : 0 ≤ π.e p := π.isLabel.nonneg p
  obtain l | l := le_total (B p) (2 * n * π.e p)
  · exact ⟨some (i, j), by simp only [part, e]; linarith⟩
  · exact ⟨none, by simp only [part, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [n.cast_nonneg (α := ℝ)]⟩

theorem form_linear (r s : ℝ) : π.form (r • w + s • w') i j - (C r * π.form w i j + C s * π.form w' i j) ∈ Y.null D := by
  have e (u) : weigh π.label (r • w + s • w') u = r • weigh π.label w u + s • weigh π.label w' u := by ext; simp [weigh]; ring
  have := π.weigh_a; have := π.weigh_b
  simp (disch := divisor) only [Space.mem_null, form, map_sub, map_add, map_mul, mk_X, mk_C, e, cls_add, cls_smul]
  ring

theorem freezes_form (w i j) : Y.Freezes π.e π.label (π.form w i j) fun x => C (w x) * π.theta i j := by
  convert ((π.isLabel.label_constant_weigh w (π.left.div i) (π.below_a i)).mul (geom (k - 1) (X (π.a i)) (-X (π.b j)))).sub
    ((π.isLabel.label_constant_weigh w (π.right.div j) (π.below_b j)).mul ((-X (π.b j)) ^ (k - 2))) using 2
  · rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' π.two_le
  rw [theta, geom_succ]; simp only [Nat.add_sub_cancel, Nat.add_one_sub_one]; ring

variable {π} {T : Sheaves P} {χ χ' t t' : T.Ob → ℝ}

theorem IsFar.mono (h : π.IsFar T w B χ t) (m : ℕ) (l : ∀ p, 0 < D p → D p ≤ m * B p) : π.IsFar T w D χ t := by
  obtain ⟨n, z⟩ := h.main
  refine ⟨h.1.mono fun _ x => x.of_le m l, fun x => h.cycle (x.of_le m l), m * n, fun M x => z M (x.of_le m fun p q => ?_)⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at q ⊢
  have := l p (by linarith [mul_nonneg (m * n).cast_nonneg (π.isLabel.nonneg p)])
  push_cast; linarith

theorem IsFar.linear (h : π.IsFar T w B χ t) (k : π.IsFar T w B χ' t') (r s : ℝ) : π.IsFar T w B (r • χ + s • χ') (r • t + s • t') := by
  obtain ⟨⟨n, a⟩, m, b⟩ := And.intro h.main k.main
  refine ⟨(h.1.smul r).add (k.1.smul s), fun x y => by simp [h.cycle x y, k.cycle x y], n + m, fun M x => ?_⟩
  have l {a : ℕ} (l : a ≤ n + m) : T.LiesOn (B - (a : ℝ) • π.e) M := x.mono fun p _ => by have : 0 ≤ π.e p := π.isLabel.nonneg p; dsimp; gcongr
  simp [a M (l (by simp)), b M (l (by simp))]

theorem IsFar.eventually_main (h : π.IsFar T w B χ t) : ∀ᶠ n : ℕ in atTop, ∀ M, T.LiesOn (B - (n : ℝ) • π.e) M → t M = 0 :=
  eventually_atTop.2 <| h.main.imp fun n z m l M x => z M <| x.mono fun p _ => by have : 0 ≤ π.e p := π.isLabel.nonneg p; dsimp; gcongr

variable (π)

theorem unique (d : B ∈ Y.Div) : ∀ᶠ T in Y.rich, ∀ w χ t t', π.IsFar T w B χ t → π.IsFar T w B χ t' → ∀ M, T.LiesOn B M → t M = t' M := by
  filter_upwards [eventually_countable_forall.2 fun n => eventually_cover _ d (π.part_div d n) _ (π.exists_part B n)] with T cov w χ t t' h h' M m
  obtain ⟨n, a, b⟩ := (h.eventually_main.and h'.eventually_main).exists
  refine sub_eq_zero.1 (cov n _ (h.1.sub h'.1) (fun x N l => ?_) M m)
  have l₁ : T.LiesOn B N := l.mono (by simp)
  have l₂ : T.LiesOn (π.part B n x) N := l.mono (by simp)
  cases x
  · simp [a N l₂, b N l₂]
  · simp [h.cycle l₁ l₂, h'.cycle l₁ l₂]

theorem linear (d : B ∈ Y.Div) (w w') (r s : ℝ) : ∀ᶠ T in Y.rich, ∀ a χ t t', T.IsTest (T.LiesOn (B ⊓ π.e)) a χ →
    π.IsFar T w B χ t → π.IsFar T w' B χ t' → π.IsFar T (r • w + s • w') B χ (r • t + s • t') := by
  filter_upwards [eventually_inf d π.isLabel.div, eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_null (π.form_linear (w := w) (w' := w') (i := i) (j := j) r s) (inf_div d π.isLabel.div)] with T inf z a χ t t' test h h'
  refine ⟨(h.1.smul r).add (h'.1.smul s), fun {i j M} x y => ?_,
    (h.eventually_main.and h'.eventually_main).exists.imp fun n h M x => by simp [h.1 M x, h.2 M x]⟩
  have := z i j test (inf M x (y.mono fun p _ => π.piece_le i j p))
  symm; simpa [h.cycle x y, h'.cycle x y, sub_eq_zero] using this

theorem exists_bounded : ∃ H, π.Bounded H := by
  choose H h using fun i => π.isLabel.weighs (π.left.div i) (π.below_a i)
  choose H' h' using fun i => π.isLabel.weighs (π.right.div i) (π.below_b i)
  have l (x) : ∑ y, Sum.elim H H' y - Sum.elim H H' x ∈ Y.Convex := by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ x)]
    exact sum_mem fun y _ => y.rec (fun i => (h i).convex) fun i => (h' i).convex
  exact ⟨_, fun i w b => (h i w b).mono (l (.inl i)), fun i w b => (h' i w b).mono (l (.inr i))⟩

theorem normLE_form (h : π.Bounded H) (b : ∀ x, |w x| ≤ 1) (i j) :
    ∀ᶠ T in Y.rich, ∀ R : ℝ, 1 ≤ R → R • T.H - H ∈ T.Nef → T.NormLE (aeval T.log (π.form w i j)) (k * T.price R ^ (k - 1)) := by
  filter_upwards [(h.left i w b).eventually, (h.right j w b).eventually, (h.left i 1 (by simp)).eventually, (h.right j 1 (by simp)).eventually]
    with T wa wb a b R l r
  have x {u} (d : ∀ R : ℝ, R • T.H - H ∈ T.Nef → T.Dom R u) := (normLE_todd_log l (d R r)).2
  have neg {x a} (h : T.NormLE x a) : T.NormLE (-x) a := by
    simpa only [map_neg, map_one, abs_neg, abs_one, one_mul, neg_mul] using (normLE_const (-1)).mul h
  have one : T.NormLE 1 1 := by simpa only [map_one, abs_one] using T.normLE_const 1
  have e (u) : weigh π.label 1 u = u := by ext; simp [weigh]
  rw [e] at a b
  have pow (n : ℕ) : T.NormLE ((-T.log (π.b j)) ^ n) (T.price R ^ n) := n.rec (by simpa) fun n i => by simpa only [pow_succ] using i.mul (neg (x b))
  have g (n : ℕ) : T.NormLE (geom (n + 1) (T.log (π.a i)) (-T.log (π.b j))) ((n + 1) * T.price R ^ n) := by
    induction n with
    | zero => simpa [geom_succ]
    | succ n i => rw [geom_succ]; exact ((pow _).add ((x a).mul i)).mono (le_of_eq (by push_cast; ring))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' π.two_le
  convert ((x wa).mul (g m)).add (neg ((x wb).mul (pow m))) using 1
  · simp [form, geom, sub_eq_add_neg]
  · simp; ring

theorem isTest (h : π.Bounded H) (d : B ∈ Y.Div) (q : 0 ≤ B) (cv : Y.ConvexOn {p | 0 < B p} (-B)) {s : ℝ} (pos : 0 < s) (b : ∀ x, |w x| ≤ s) :
    ∀ᶠ T in Y.rich, ∀ (R a : ℝ) χ t, 1 ≤ R → R • T.H - H ∈ T.Nef → T.IsTest (T.LiesOn (B ⊓ π.e)) a χ → π.IsFar T w B χ t →
      T.IsTest (T.LiesOn B) (k * T.price R ^ k * s * a) t := by
  filter_upwards [π.linear d w w s⁻¹ 0, eventually_all.2 fun i => eventually_all.2 <| π.normLE_form (w := s⁻¹ • w + (0 : ℝ) • w) h
      (fun x => by simpa [abs_of_pos pos, inv_mul_le_iff₀ pos] using b x) i,
    eventually_countable_forall.2 fun n => eventually_isTest _ (π.part_div d n) d q cv _ (π.exists_part B n) (by linarith [n.cast_nonneg (α := ℝ)])]
    with T lin norm cov R a χ t l r test far
  replace far := lin a χ t t test far far
  obtain ⟨n, z⟩ := far.main
  have p := price_degreeNormBound_pos (T := T) l
  have := test.2
  have x := (cov n _ (k * T.price R ^ (k - 1) * a) (by positivity) far.1 <| by
    rintro (_ | ⟨i, j⟩) N m
    · have := T.mass_nonneg N; rw [z N (m.mono fun p _ => min_le_right ..), abs_zero]; positivity
    · rw [far.cycle (m.mono (by simp)) (m.mono fun p _ => min_le_right ..)]
      exact (norm i j R l r (thick_liesOn _) test).le (m.mono fun p _ => min_le_min_left _ (π.piece_le i j p))).smul s
  rw [zero_smul, add_zero, smul_inv_smul₀ pos.ne', abs_of_pos pos] at x
  refine x.of_le ?_
  have := cost_cut_constant_pos (T := T) le_rfl
  grw [cost_auxFunction_mono_of_nonneg zero_le_one l, cost_price_sheavesConstant_sq_le_normConstant l, ← pow_sub_one_mul (n := k) (by have := π.two_le; omega)]
  exact le_of_eq (by ring)

theorem form_congr : π.form w i j - π.form w i' j' ∈ Y.null (π.piece i j ⊓ π.piece i' j') := by
  refine π.isLabel.null ((π.freezes_form w i j).sub (π.freezes_form w i' j')) (fun p _ => (min_le_left ..).trans (π.piece_le i j p)) fun x => ⟨_, univ_mem, ?_⟩
  simp only [Set.preimage_univ, Set.indicator_univ]
  simp only [Space.mem_null, theta, map_sub, map_mul, map_geom, map_neg, mk_X]
  rw [π.left.cls_eq (i := i) (j := i'), π.right.cls_eq (i := j) (j := j'), sub_self] <;> simp +contextual [piece_pos]

theorem form_null (hc : 0 ≤ c) (l : ∀ p, 0 < D p → 0 < π.e p → w (π.label p) ≠ 0 → D p ≤ c * π.main p) : π.form w i j ∈ Y.null (π.piece i j ⊓ D) := by
  refine π.isLabel.null (π.freezes_form w i j) (fun p _ => (min_le_left ..).trans (π.piece_le i j p)) fun x => ?_
  by_cases z : w x = 0
  · exact ⟨_, univ_mem, by simp [z]⟩
  refine ⟨_, w.continuous.continuousAt.eventually_ne z, Ideal.mul_mem_left _ _ (null_of_le (π.theta_null i j) (c + 1) fun p q => ?_)⟩
  obtain ⟨m, q⟩ := indicator_pos.1 q
  obtain ⟨q, q'⟩ := lt_min_iff.1 q
  have x := l p q' (q.trans_le (π.piece_le i j p)) m
  have := pos_of_mul_pos_right (q'.trans_le x) hc
  rw [Set.indicator_of_mem m, Pi.inf_apply, Pi.inf_apply, mul_min_of_nonneg _ _ (by positivity)]
  exact min_le_min (by nlinarith) (by linarith)

theorem isFar (h : π.Admits w B c) : ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn (B ⊓ π.e)) a χ → π.IsFar T w B χ (π.test T w B χ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge c
  let F (x) := (B ⊓ π.part B n x) ⊔ 0
  let ζ (x : Option (Fin k × Fin k)) := x.elim 0 fun x => π.form w x.1 x.2
  have d (x) : F x ∈ Y.Div := sup_div (inf_div h.div (π.part_div h.div n x)) (zero_mem _)
  have main (i j) : π.form w i j ∈ Y.null (π.piece i j ⊓ (B - (n : ℝ) • π.e)) := π.form_null h.pos.le fun p _ q z => by
    have := h.le p q z; dsimp; nlinarith
  have null (x y) : ζ x - ζ y ∈ Y.null (F x ⊓ F y) := by
    refine null_mono (D := π.part B n x ⊓ π.part B n y) ?_ fun p => by simp only [F, Pi.inf_apply, Pi.sup_apply, Pi.zero_apply]; clear * -; grind
    rcases x with _ | x <;> rcases y with _ | y
    · simp
    · simpa [ζ, part, inf_comm] using main y.1 y.2
    · simpa [ζ, part] using main x.1 x.2
    · exact π.form_congr
  filter_upwards [eventually_glue .univ d fun _ => le_sup_right, eventually_all.2 fun x => eventually_inf h.div (π.part_div h.div n x),
    eventually_all.2 fun x => eventually_all.2 fun y => eventually_null (null x y) (inf_div (d x) (d y))] with T glue inf null a χ t
  have le (x M) (m : T.LiesOn (F (some x)) M) : T.LiesOn (B ⊓ π.e) M := by
    rw [liesOn_sup_zero] at m; exact m.mono fun p _ => min_le_min_left _ (π.piece_le _ _ p)
  obtain ⟨r, add, e⟩ := glue (fun x => T.op (ζ x) χ)
    (Option.rec (by simp [ζ, Objects.Additive]) fun x => (thick_liesOn _).additive_op (t.1.mono (le x)) _) fun x y M m => by
      have z (l) := sub_eq_zero.1 (by simpa using null x y (t.mono l) m : T.op (ζ x) χ M - T.op (ζ y) χ M = 0)
      rcases x with _ | x
      · rcases y with _ | y
        exacts [rfl, z fun N m => le y N (m.mono fun p _ => min_le_right ..)]
      · exact z fun N m => le x N (m.mono fun p _ => min_le_left ..)
  simp only [F, liesOn_sup_zero, Finset.mem_univ, forall_const] at e
  refine Classical.epsilon_spec ⟨r, add.mono fun M m => m.of_le (2 * n + 2) fun p q => ?_, fun {i j M} x y => e (some (i, j)) M (inf _ M x y),
    n, fun M m => ?_⟩
  · obtain ⟨x, l⟩ := π.exists_part B n p q
    grw [← Finset.single_le_sum (f := F) (fun _ _ => le_sup_right) (Finset.mem_univ x) p, ← show min (B p) (π.part B n x p) ≤ F x p from le_max_left ..,
      mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (by nlinarith [n.cast_nonneg (α := ℝ)]) l
  · simpa [ζ] using e none M (m.mono fun p _ => le_min (sub_le_self _ (mul_nonneg n.cast_nonneg (π.isLabel.nonneg p))) le_rfl)

theorem vanishes (b : B ∈ Y.Div) (d : D ∈ Y.Div) (hc : 0 ≤ c) (l : ∀ p, 0 < D p → 0 < π.e p → w (π.label p) ≠ 0 → D p ≤ c * π.main p) :
    ∀ᶠ T in Y.rich, ∀ a χ t, T.IsTest (T.LiesOn (B ⊓ π.e)) a χ → π.IsFar T w B χ t → ∀ M, T.LiesOn B M → T.LiesOn D M → t M = 0 := by
  have bd := inf_div b d
  filter_upwards [eventually_inf b d, eventually_countable_forall.2 fun n => eventually_cover _ bd (π.part_div bd n) _ (π.exists_part _ n),
    eventually_all.2 fun i => eventually_all.2 fun j => π.form_null (i := i) (j := j) hc l _ (inf_div bd (π.piece_div i j)) (by simp)]
    with T inf cov null a χ t test h M x y
  replace h := h.mono (D := B ⊓ D) 1 (by simp)
  obtain ⟨n, z⟩ := h.main
  refine cov n t h.1 ?_ M (inf M x y)
  rintro (_ | ⟨i, j⟩) N m
  · exact z N (m.mono fun p _ => min_le_right ..)
  rw [h.cycle (m.mono fun p _ => min_le_left ..) (m.mono fun p _ => min_le_right ..)]
  exact null i j (test.mono fun N m => m.mono fun p _ => min_le_min (min_le_left ..) (π.piece_le i j p)) m

end FormsAsCovers.Tests.Patch
