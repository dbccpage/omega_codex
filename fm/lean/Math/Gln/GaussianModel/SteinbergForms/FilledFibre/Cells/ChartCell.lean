import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.PolytopeExponents
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.TubeFamily
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.JetInvariance

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop hiding power
open SteinbergRankThree.Half (Cl Coef)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le one_lt_p)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n m : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {P : CellParameters G} {S : Shape} {D : Discs S} {T : Set Site} {z : Pt n} {V Y : Set (Pt n)}
  {Z : Option (Eqn n) → Pt n → Cl} {s : Leaf.Stage} {t r : ℝ}

def Shape.expo (S : Shape) (t r : ℝ) (i : Option (Eqn n)) : ℝ := i.elim (Real.logb ℓ (S.wide / r)) fun _ => t / S.thick

variable (P D z V Z) in
structure Suits : Prop where
  thick_pos : 0 < S.thick
  subset : V ⊆ P.ball z S.wide
  inner : ∀ t ≤ P.depth, ∀ r ∈ Icc D.inner S.wide, depths V Z (S.expo t r) ⊆ S.tube z t r
  outer : ∀ t ∈ Icc 0 P.depth, ∀ r ∈ Icc D.inner S.wide, S.tube z (t + P.loss) r ⊆ depths V Z (S.expo t r)
  base {w} : apart z w ≤ P.radius → ‖Z none w‖ * S.wide ≤ max D.outer ‖w.base - z.base‖
  bdd {w} (i) : apart z w ≤ P.radius → ‖Z (some i) w‖ ≤ (ℓ : ℝ) ^ (P.loss / S.thick)

theorem Discs.log_pos (D : Discs S) : 0 < Real.logb ℓ (S.wide / D.inner) := Real.logb_pos one_lt_p ((one_lt_div D.inner_pos).2 D.inner_lt)

theorem Shape.weight_equationValuation (S : Shape) (t r) (J : Option (Eqn n) →₀ ℕ) :
    wt (S.expo t r) J = Real.logb ℓ (S.wide / r) * J none + t * ((∑ i, (J (some i) : ℝ)) / S.thick) := by
  simp only [wt, Fintype.sum_option, expo, Option.elim, ← Finset.mul_sum]; ring

theorem Shape.equationValuation_nonneg (p : 0 < S.thick) (o : 0 ≤ t) (q : 0 < r) (l : r ≤ S.wide) : 0 ≤ S.expo (n := n) t r
  | none => Real.logb_nonneg one_lt_p ((one_le_div q).2 l)
  | some _ => div_nonneg o p.le

variable (σ n P D) in
structure Exponents where
  (F F' : σ → Finset (Option (Eqn n) →₀ ℕ))
  vol : ℝ
  vol_mem : vol ∈ Ioc 0 (D.order P * S.thick ^ (2 * (n - 1)))
  shapes : Shapes F F' vol (vol * (1 - P.err) ^ (2 * n - 1)) (2 * n - 1)
  mem (i J) : J ∈ F i ↔ wt (S.expo 0 D.inner) J < (D.rise + P.depth) * σ.N i ∧ wt (S.expo P.depth D.inner) J - wt (S.expo 0 D.outer) J < P.depth * σ.N i
  mem' (i J) : J ∈ F' i ↔ wt (S.expo 0 D.inner) J < (D.rise + P.depth) * ((1 - P.err) * σ.N i) ∧
    wt (S.expo P.depth D.inner) J - wt (S.expo 0 D.outer) J < P.depth * ((1 - P.err) * σ.N i)
  more : ∀ c ∈ Ioc 0 1, ∃ H, Shapes F H vol (vol * c ^ (2 * n - 1)) (2 * n - 1) ∧
    ∀ i, ∀ J ∈ H i, wt (S.expo P.depth D.inner) J - wt (S.expo 0 D.outer) J < P.depth * (c * σ.N i)

theorem Discs.log_le (D : Discs S) : Real.logb ℓ (S.wide / D.outer) ≤ Real.logb ℓ (S.wide / D.inner) :=
  Real.logb_le_logb_of_le one_lt_p (div_pos D.wide_pos D.outer_pos) (div_le_div_of_nonneg_left D.wide_pos.le D.inner_pos D.inner_le)

variable (σ n P D) in
theorem nonempty_exponents (p : 0 < S.thick) : Nonempty (Exponents σ n P D) := by
  have H (c) := exists_shapes σ (w := fun k : Bool => cond k (S.expo (n := n) P.depth D.inner - S.expo 0 D.outer) (S.expo 0 D.inner))
    (θ := (cond · P.depth (D.rise + P.depth))) (b := (·.elim (D.order P) fun _ => S.thick)) (c := c)
    (by simp [Pi.le_def, Option.forall, Shape.expo, D.log_pos.le, D.log_le, div_nonneg P.depth_pos.le p.le])
    (by simp [P.depth_pos, add_pos_of_nonneg_of_pos D.rise_nonneg])
    (by simp [Option.forall, Shape.expo, p.ne', Discs.order, mul_div_cancel₀ _ D.log_pos.ne'])
  rw [show Fintype.card (Option (Eqn n)) = 2 * n - 1 by have := NeZero.pos n; simp; omega] at H
  simp only [Bool.forall_bool, cond, show ∀ u v (J : Option (Eqn n) →₀ ℕ), wt (u - v) J = wt u J - wt v J by simp [wt, sub_mul, -Fintype.sum_option]] at H
  obtain ⟨F, F', v, m, h, a, b⟩ := H (1 - P.err) ⟨sub_pos.2 P.err_mem.2, by simp [P.err_mem.1.le]⟩
  refine ⟨F, F', v, by simpa [Fintype.prod_option] using m, h, a, b, fun c m => ?_⟩
  obtain ⟨E, E', w, -, k, c, d⟩ := H c m
  obtain rfl : E = F := by ext; rw [a, c]
  exact ⟨E', tendsto_nhds_unique k.tendsto h.tendsto ▸ k, fun i J m => ((d i J).1 m).2⟩

theorem Discs.log_radius (D : Discs S) (t) : Real.logb ℓ (S.wide / D.radius P t) = t / P.depth * Real.logb ℓ (S.wide / D.inner) := by
  rw [radius, div_mul_cancel_left₀ D.wide_pos.ne', ← Real.inv_rpow (div_pos D.inner_pos D.wide_pos).le, inv_div,
    Real.logb_rpow_eq_mul_logb_of_pos (div_pos D.wide_pos D.inner_pos)]

theorem Discs.wt_radius (D : Discs S) (t) (J : Option (Eqn n) →₀ ℕ) : wt (S.expo t (D.radius P t)) J = t / P.depth * wt (S.expo P.depth D.inner) J := by
  have := P.depth_pos; simp only [S.weight_equationValuation, D.log_radius]; field_simp

theorem Discs.wt_outer (D : Discs S) (e : D.outer = S.wide) (J : Option (Eqn n) →₀ ℕ) : wt (S.expo 0 D.outer) J = 0 := by simp [S.weight_equationValuation, e, D.wide_pos.ne']

theorem Exponents.le_wt (E : Exponents σ n P D) (p : 0 < S.thick) (e : D.outer = S.wide) (i J) (m : J ∉ E.F i) :
    P.depth * σ.N i ≤ wt (S.expo P.depth D.inner) J := not_lt.1 fun l => m <| (E.mem i J).2 ⟨by
  obtain ⟨_, _⟩ := And.intro P.depth_pos D.rise_nonneg
  grw [← D.rise_nonneg, zero_add]; exact lt_of_le_of_lt (by simp only [S.weight_equationValuation]; gcongr) l, by simpa [D.wt_outer e]⟩

theorem Suits.grows (h : Suits P D z V Z) (E : Exponents σ n P D) {F : σ → _} {c : ℝ} (sub : ∀ i, F i ⊆ E.F i)
    (l : ∀ i, ∀ J ∈ F i, wt (S.expo 0 D.inner) J < (D.rise + P.depth) * (c * σ.N i)) :
    Grows Z (S.expo P.loss D.outer) F {w | apart z w ≤ P.radius} fun w => pw (-(3 * P.loss)) * D.weight (c * D.order P) z w := fun i J j w m => by
  obtain ⟨_, _, _, _⟩ := And.intro P.loss_pos (And.intro D.outer_pos (And.intro D.wide_pos p_pos))
  obtain ⟨a, b⟩ := And.intro (l i J j) ((E.mem i J).1 (sub i j)).2
  simp only [S.weight_equationValuation, zero_mul, add_zero] at a b
  have x : (∑ i, (J (some i) : ℝ)) / S.thick ≤ σ.N i :=
    le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right D.log_le (J none).cast_nonneg]) P.depth_pos
  rw [power, Fintype.prod_option, NNReal.coe_mul, mul_pow (pw _ : ℝ), mul_comm]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · grw [Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ => pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (h.bdd k m) (by positivity)) _]
    simp only [Shape.expo, Option.elim, power_coe, ← Real.rpow_add p_pos, ← Real.rpow_mul_natCast p_pos.le, ← Real.rpow_sum_of_pos p_pos, p_rpow_le, ← Finset.mul_sum]
    linear_combination 2 * P.loss * x + P.loss * (σ.N i).cast_nonneg (α := ℝ)
  have : ‖Z none w‖ * (ℓ : ℝ) ^ S.expo (n := n) P.loss D.outer none ≤ max 1 (‖w.base - z.base‖ / D.outer) := by
    grw [Shape.expo, Option.elim, Real.rpow_logb p_pos one_lt_p.ne' (by positivity), ← mul_div_assoc, h.base m, ← max_div_div_right D.outer_pos.le, div_self D.outer_pos.ne']
  grw [this]
  simp only [Discs.weight, NNReal.coe_rpow, NNReal.coe_max, NNReal.coe_div, Real.coe_toNNReal _ D.outer_pos.le, NNReal.coe_one, coe_nnnorm]
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (le_max_left ..) (((le_div_iff₀' D.log_pos).2 a.le).trans_eq (by rw [Discs.order]; ring))

variable (L) in
structure Cell.Packed {μ x} (c : Cell L P D T μ x) (k : ℕ) : Prop where
  core_only {W} (φ) : MeasurableSet W → x.1 • P.leaves.core ⊆ W → c.core * c.read (L.only W φ) = c.core * c.read φ
  out : ∃ (𝕜 : Coef) (r e : _) (C : Copies r (L.cut k (x.1 • P.leaves.supp)) e) (q : _), C.On T ∧ IsTest (𝕜, k) q ∧ c.read = Pack.read (s := (𝕜, k)) C q

section
variable (h : Suits P D z V Z) {E : Exponents σ n P D} {A B : Set G} {μ μ' μ'' : ℝ} {H : σ → Finset (Option (Eqn n) →₀ ℕ)} {φ : L.Fun}
  (R : Reader L s V Z (S.expo P.loss D.outer) E.F E.F' A B T μ μ') (e : D.outer = S.wide)
include h e

private theorem coarse_taylor (m : r ∈ Icc (2 * P.loss) P.depth) (a : φ.Analytic (P.ball z S.wide)) (k : Low φ univ (P.ball z S.wide) t) :
    Low (φ - op (R.read φ) • R.lift) A (S.tube z (r - P.loss) (D.radius P r)) (t + r - 5 * P.loss) := by
  obtain ⟨_, _, _, _⟩ := And.intro P.loss_pos (And.intro P.depth_pos m)
  replace k := k.of_le (V := depths V Z 0) (subset_univ A) (fun _ m => h.subset m.1) le_rfl
  refine (R.taylor (t := t + (r - 2 * P.loss)) (u := S.expo (r - 2 * P.loss) (D.radius P r)) le_rfl le_rfl (fun i J j => .inl ?_) (a.subset h.subset) k k).of_le .rfl
    (by convert h.outer _ ⟨_, _⟩ _ (D.radius_mem ⟨_, m.2⟩) using 2 <;> linarith)
  have a := mul_le_mul_of_nonneg_left (E.le_wt h.thick_pos e i J j) (div_nonneg (sub_nonneg.2 m.1) P.depth_pos.le)
  have := D.log_pos
  rw [← D.wt_radius, ← mul_assoc, div_mul_cancel₀ _ P.depth_pos.ne'] at a
  grw [add_sub_cancel_left, a, show wt 0 J = 0 by simp [wt], sub_zero]; simp only [S.weight_equationValuation, D.log_radius]; gcongr; linarith

private theorem coarse_core (R' : Reader L s V Z (S.expo P.loss D.outer) E.F H A B T μ μ'') (sub : B ⊆ A) {c : ℝ} (l : c < 1)
    (k : ∀ i, ∀ J ∈ H i, wt (S.expo P.depth D.inner) J - wt (S.expo 0 D.outer) J < P.depth * (c * σ.N i)) :
    ∃ m : Bop K, m.On T ∧ Deep 0 m ∧ (R.jets - m).rank ≤ (R.jets - R.core).rank + (R'.jets - R'.core).rank ∧ ∀ {φ : L.Fun} {r t}, r ∈ Icc 0 P.depth →
      φ.Analytic (P.ball z S.wide) → Low φ B (S.tube z r (D.radius P r)) t → Deep (t - c * r) (m * R.read φ) := by
  have o := Shape.equationValuation_nonneg (n := n) h.thick_pos P.loss_pos.le D.outer_pos D.outer_le
  have p := Shape.equationValuation_nonneg (n := n) h.thick_pos P.depth_pos.le D.inner_pos D.inner_lt.le
  have k' (i J j) := ((E.mem' i J).1 j).2
  simp only [D.wt_outer e, sub_zero, ← mul_assoc] at k k'
  have a {φ} := R.core_eq R' sub o p (mul_lt_of_lt_one_right P.depth_pos l) (k · · · |>.le) (E.le_wt h.thick_pos e) (φ := φ)
  have b := R'.core_eq R sub o p (mul_lt_of_lt_one_right P.depth_pos (sub_lt_self _ P.err_mem.1)) (k' · · · |>.le) (E.le_wt h.thick_pos e) (R.analytic _)
  rw [R.read_lift, R.core_jets] at b
  refine ⟨R.core * R.read R'.lift * (R'.core * R'.read R.lift), (R.on_core.mul (R.on_read .rfl R'.on_lift)).mul (R'.on_core.mul (R'.on_read .rfl R.on_lift)),
    (R.proj_core.deep.mul (θ := 0) (R.deep (R'.low_lift _))).mul (R'.proj_core.deep.mul (θ := 0) (R'.deep (R.low_lift _))),
    (rank_triangle _ R.core _).trans (add_le_add_right (le_of_eq_of_le (congrArg _ ?_)
      ((rank_mul_le_right (R.core * R.read R'.lift) _).trans (rank_mul_le_left _ (R'.read R.lift)))) _), fun {φ r t} m an v => ?_⟩
  · rw [sub_mul, R'.jets_read, mul_sub, b]
  obtain ⟨x, y⟩ := D.radius_mem m
  rw [mul_assoc, a (an.subset h.subset)]
  refine (R.proj_core.deep.mul (θ := 0) (R.deep (R'.low_lift _))).mul (R'.deep_core (g := c * r) (Shape.equationValuation_nonneg h.thick_pos m.1 (D.inner_pos.trans_le x) y)
    (fun i J j => (sub_le_self _ (Finset.sum_nonneg fun i _ => mul_nonneg (o i) (Nat.cast_nonneg _))).trans ?_) (an.subset h.subset)
    (v.of_le .rfl (h.inner _ m.2 _ ⟨x, y⟩) le_rfl))
  obtain ⟨_, _, -⟩ := And.intro P.depth_pos m
  grw [D.wt_radius, k i J j]; exact le_of_eq (by field_simp)

end

theorem Suits.exists_cell (h : Suits P D z V Z) (X : Split s V Z m) (E : Exponents σ n P D) (p : 0 < m) (l : L.level ≤ s.2) (t : L.sites ⊆ T)
    (room : (T \ L.sites).Infinite) {g : G} (w : g • P.leaves.supp ⊆ L.window) {κ μ : ℝ} (e : L.unit * volume.real P.leaves.supp / ℓ ^ (s.2 * n ^ 2) = κ)
    (u : κ * (m * E.vol) = μ) (small : μ + κ ≤ 1) : ∃ c : Cell L P D T μ (g, z), c.Packed L s.2 := by
  obtain ⟨_, _, _, _⟩ := And.intro L.topGroup (And.intro L.borel (And.intro L.haar L.t2))
  have y := L.measurable_smul P.leaves.isOpen_supp.measurableSet g
  have y' := L.measurable_smul P.leaves.isCompact_core.measurableSet g
  have sub := smul_set_mono (a := g) P.leaves.core_subset
  have k : (L.cut s.2 (g • P.leaves.supp)).rank = κ := by simp [rank_cut y l, inter_eq_left.2 w, ← e, measureReal_def]
  have k' : (1 - P.err) * κ ≤ (L.cut s.2 (g • P.leaves.core)).rank := by
    have := unit_pos (L := L)
    grw [rank_cut y' l, inter_eq_left.2 (sub.trans w), measureReal_def, measure_smul, ← measureReal_def, ← P.leaves.le_core, ← e]; exact le_of_eq (by ring)
  have o {t} (p : 0 ≤ t) := Shape.equationValuation_nonneg (n := n) h.thick_pos p D.outer_pos D.outer_le
  obtain ⟨R⟩ := X.nonempty_labelledJetData p (o P.loss_pos.le) E.shapes l y y' sub t room (by rw [k]; linarith)
  obtain ⟨_, _⟩ := And.intro P.loss_pos P.loss_le
  have x (J : Option (Eqn n) →₀ ℕ) : 0 ≤ (∑ i, (J (some i) : ℝ)) / S.thick := div_nonneg (by positivity) h.thick_pos.le
  have margin {H e} (l : e < 1) (R : Reader L s V Z (S.expo P.loss D.outer) E.F H (g • P.leaves.supp) (g • P.leaves.core) T (m * E.vol)
      (m * (E.vol * (1 - e) ^ (2 * n - 1)))) : (R.jets - R.core).rank ≤ 2 * n * max P.err e * μ := by
    have z := sub_pos.2 (max_lt P.err_mem.2 l)
    have b := one_add_mul_le_pow (a := -max P.err e) (by linarith) (2 * n)
    rw [← sub_eq_add_neg, ← pow_sub_one_mul (NeZero.ne _), Nat.cast_mul, Nat.cast_two] at b
    obtain ⟨_, _, _⟩ := And.intro E.vol_mem.1 (And.intro (L.cut s.2 (g • P.leaves.core)).rank_nonneg (k ▸ rank_nonneg _ : 0 ≤ κ))
    grw [le_max_left P.err e] at k'
    rw [R.rank_margin, k, ← u]; nth_grw 1 [le_max_right P.err e]
    linear_combination m * (E.vol * (1 - max P.err e) ^ (2 * n - 1)) * k' + κ * (m * E.vol) * b
  refine ⟨{ R with
    coarse_taylor := coarse_taylor h R
    rank_jets := by rw [R.rank_jets, k, u]
    rank_margin := by simpa using margin P.err_mem.2 R
    coarse_core := fun {e} q i le => ?_
    lift_le := R.lift_le (by simpa using h.grows E (c := 1) (fun _ => subset_rfl) fun i J j => by simpa using ((E.mem i J).1 j).1)
    core_le := R.core_le (h.grows E E.shapes.subset fun i J j => ((E.mem' i J).1 j).1)
    deep := fun k => R.deep (Low.of_le k .rfl (h.inner _ (by linarith) _ ⟨D.inner_le, D.outer_le⟩))
    deep_core := fun a k => R.deep_core (Shape.equationValuation_nonneg h.thick_pos P.depth_pos.le D.inner_pos D.inner_lt.le) (fun i J j => ?_) (a.subset h.subset)
      (Low.of_le k .rfl (h.inner _ le_rfl _ ⟨le_rfl, D.inner_lt.le⟩))
    taylor := fun {φ t} a k₁ k₂ => (R.taylor (t := t + P.depth - 2 * P.loss) (u := S.expo (P.depth - 2 * P.loss) D.inner) (o le_rfl) le_rfl (fun i J j => ?_)
      (a.subset h.subset) (Low.of_le k₁ (subset_univ _) (fun _ m => ⟨(h.subset m.1).1, (h.inner 0 P.depth_pos.le _ ⟨D.inner_le, D.outer_le⟩ m).2⟩) le_rfl)
      (Low.of_le k₂ (subset_univ _) (fun _ m => h.subset m.1) le_rfl)).of_le .rfl (by convert h.outer _ ⟨_, _⟩ _ ⟨le_rfl, D.inner_lt.le⟩ using 2 <;> linarith) }, R.core_only, _, R.packed⟩
  · have := ((E.mem' i J).1 j).2
    simp only [S.weight_equationValuation] at this ⊢; linarith [mul_nonneg P.loss_pos.le (x J)]
  swap
  · obtain ⟨H, a, b⟩ := E.more (1 - e) ⟨sub_pos.2 i.2, by simp [i.1.le]⟩
    obtain ⟨R'⟩ := X.nonempty_labelledJetData p (o P.loss_pos.le) a l y y' sub t room (by rw [k]; linarith)
    obtain ⟨M, a, b, c, d⟩ := coarse_core h R q R' sub (sub_lt_self _ i.1) b
    exact ⟨M, a, b, by grw [c, margin P.err_mem.2 R, margin i.2 R', max_self, max_eq_right le]; exact le_of_eq (by ring), d⟩
  have a := mul_nonneg (sub_nonneg.2 P.loss_le) (x J)
  rw [E.mem, not_and_or, not_lt, not_lt] at j
  simp only [S.weight_equationValuation, show wt 0 J = 0 by simp [wt]] at j ⊢
  refine j.symm.imp (fun j => le_of_mul_le_mul_left ?_ P.depth_pos) fun j => by linarith [mul_nonneg P.loss_pos.le (σ.N i).cast_nonneg]
  linarith [mul_le_mul_of_nonneg_left j (sub_nonneg.2 P.loss_le), mul_le_mul_of_nonneg_right D.log_le (mul_nonneg P.loss_pos.le (J none).cast_nonneg)]

theorem ring_polys {k} {f : Pt n → Cl} (h : f ∈ Local.ring (zeta k)) : ∀ᶠ 𝕜 in atTop, f ∈ Stage.polys n (𝕜, k) := by
  induction h using Algebra.adjoin_induction with
  | mem f m => exact .of_forall fun _ => let ⟨p, e⟩ := m; Algebra.subset_adjoin ⟨p.1, p.2, _, by simp, e.symm⟩
  | algebraMap c => exact (Coef.eventually_mem c).mono fun 𝕜 m => (Stage.polys n (𝕜, k)).algebraMap_mem ⟨c, m⟩
  | add _ _ _ _ a b => exact b.mp (a.mono fun _ => add_mem)
  | mul _ _ _ _ a b => exact b.mp (a.mono fun _ => mul_mem)

theorem IsSplit.eventually {ι ν : Type} [Fintype ι] [Fintype ν] {Z : ι → _} {β : ν → _} {k c C} (h : IsSplit V Z k m β c C) :
    ∀ᶠ 𝕜 in atTop, Nonempty (Split (𝕜, k) V Z m) := by
  filter_upwards [h.rational, h.fixes, eventually_all.2 fun i => ring_polys (h.Z_mem i), eventually_all.2 fun i => ring_polys (h.β_mem i)]
    with 𝕜 r f x y using ⟨ν, _, _, _, h, x, y, r _, f⟩

namespace Cuts
variable {a M : ℕ} (c : Cuts V a) (h : Affinoid V)

def mass (M : ℕ) (z : Pt n) : ℚ := Cells.mass (piece a M z.base (c.ρ z) z) (sizes M z.base (c.ρ z))

theorem eventually_piece : ∀ᶠ C in atTop, ∀ z ∈ V, ∀ s ≥ 0, ∀ w ∈ shell a z (s + C), (∀ i, c.ρ z i w ≤ (ℓ : ℝ) ^ (-s)) ∧
    ∀ (M : ℕ) y, ‖w.base - y‖ ≤ (ℓ : ℝ) ^ (-M : ℝ) → w ∈ piece a M y (c.ρ z) z := by
  filter_upwards [c.le, eventually_ge_atTop 0] with C l p z m s o w i
  exact ⟨l z m s w i, fun M y d => ⟨antitone_shell _ _ (by linarith) i,
    Option.forall.2 ⟨mul_pow_le_one.2 d, fun k => by simpa [sizes] using l z m 0 w (antitone_shell _ _ (by linarith) i) k⟩⟩⟩

theorem eventually_depths (Θ : ℝ) {δ : ℝ} (o : 0 < δ) : ∀ᶠ η in 𝓝[>] 0, ∀ᶠ M : ℕ in atTop, let S : Shape := ⟨a, η, (ℓ : ℝ) ^ (-M : ℝ)⟩
    ∀ r₀ > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ z ∈ V, ∀ y Z, ‖z.base - y‖ ≤ S.wide → Agrees (piece a M y (c.ρ z) z) (sizes M y (c.ρ z)) ε Z → ∀ t ≤ Θ, ∀ r ∈ Icc r₀ S.wide,
      depths (piece a M y (c.ρ z) z) Z (S.expo t r) ⊆ S.tubeAt y z t r ∧ (0 ≤ t → S.tubeAt y z (t + δ) r ⊆ depths (piece a M y (c.ρ z) z) Z (S.expo t r)) := by
  obtain ⟨C, A⟩ := c.eventually_piece.exists
  filter_upwards [eventually_le_div o C] with η ⟨p, u⟩
  filter_upwards [tendsto_wide.eventually (c.mem_shell (Θ / η))] with M sh
  dsimp only; intro r₀ q
  have W : (ℓ : ℝ) ^ (-M : ℝ) = ((ℓ : ℝ) ^ M)⁻¹ := by simp
  have W₀ := pow_pos p_pos M
  filter_upwards [Ioo_mem_nhdsGT (mul_pos q W₀), Ioo_mem_nhdsGT (p_rpow_pos (-(Θ / η)))] with ε ⟨_, e₁⟩ ⟨_, e₂⟩ z m y Z d ag t i r j
  have mem {w} (k : w ∈ piece a M y (c.ρ z) z) :
      (∀ i, ‖Z i w‖ ≤ (ℓ : ℝ) ^ (-Shape.expo ⟨a, η, (ℓ : ℝ) ^ (-M : ℝ)⟩ t r i)) ↔ ‖w.base - y‖ ≤ r ∧ ∀ i, c.ρ z i w ≤ (ℓ : ℝ) ^ (-(t / η)) := by
    have this (i) {x} (l : ε ≤ x) : ‖Z i w‖ ≤ x ↔ sizes M y (c.ρ z) i w ≤ x := by simpa [l] using congr($(ag i w k) ≤ x)
    refine Option.forall.trans (and_congr ?_ (forall_congr' fun _ => this _ (e₂.le.trans (p_rpow_le.2 (neg_le_neg (div_le_div_of_nonneg_right i p.le))))))
    rw [Shape.expo, Option.elim, Real.rpow_neg p_pos.le (Real.logb ..), Real.rpow_logb p_pos one_lt_p.ne' (div_pos (p_rpow_pos _) (q.trans_le j.1)), inv_div]
    simp only [W, div_inv_eq_mul]; exact (this _ (by grw [e₁, j.1])).trans (mul_le_mul_iff_left₀ W₀)
  refine ⟨fun w k => ?_, fun t₀ w k => ?_⟩
  · obtain ⟨x, y⟩ := (mem k.1).1 k.2
    exact ⟨sh z m w k.1.1 (by simpa using Local.sub_le (x.trans j.2) d) _ (div_le_div_of_nonneg_right i p.le) y, x⟩
  obtain ⟨x, y⟩ := A z m _ (div_nonneg t₀ p.le) w (antitone_shell _ _ (by simpa [add_div]) k.1)
  replace y := y M _ (k.2.trans j.2)
  exact ⟨y, (mem y).2 ⟨k.2, x⟩⟩

include h

theorem family (l : c.M ≤ M) : Pieces V (integral V) (fun z => piece a M z.base (c.ρ z) z) fun z => sizes M z.base (c.ρ z) :=
  c.pieces l (moving_integral h) (mapsTo_id _) (Shtuka.family_base (moving_integral h).family) (by simp [(p_rpow_pos _).le, -Real.rpow_neg_natCast])

theorem mass_pos (l : c.M ≤ M) (m : z ∈ V) : 0 < c.mass M z := ((c.family h l).hasMass m).pos <|
  let ⟨_, k⟩ := c.eventually_piece.exists; ⟨z, (k z m 0 le_rfl z (self_mem_shell h.bounded.tame m _ _)).2 _ _ (by rw [sub_self, norm_zero]; exact (p_rpow_pos _).le)⟩

theorem eventually_suits (P : CellParameters G) (o : P.radius < 1) (small : ∀ z ∈ V, ∀ w ∈ shell a z 0, apart z w ≤ P.radius) :
    ∀ᶠ η in 𝓝[>] 0, ∀ᶠ M : ℕ in atTop, ∀ D : Discs ⟨a, η, (ℓ : ℝ) ^ (-M : ℝ)⟩, ∀ᶠ k in atTop, ∀ z ∈ V, ∃ U Z m,
      Suits P D z U Z ∧ (m : ℕ) = c.mass M z * ℓ ^ (k * (n * n)) ∧ ∀ᶠ 𝕜 in atTop, Nonempty (Split (𝕜, k) U Z m) := by
  obtain ⟨R, l, b⟩ := h.bounded.tame.bdd
  have near {z w} (m : z ∈ V) (d : apart z w ≤ P.radius) : ‖w.entry‖ ≤ max R P.radius := by
    simpa only [sub_add_cancel] using Local.add_le (le_max_of_le_right d) (le_max_of_le_left (b z m))
  obtain ⟨C, B⟩ := ((tendsto_rpow_atTop_of_base_gt_one _ one_lt_p).eventually (c.bdd (max_lt l o))).exists
  filter_upwards [eventually_le_div P.loss_pos C, c.eventually_depths P.depth P.loss_pos] with η ⟨p, u⟩ A
  filter_upwards [A, eventually_ge_atTop c.M] with M A big D
  have W : (ℓ : ℝ) ^ (-M : ℝ) = ((ℓ : ℝ) ^ M)⁻¹ := by simp
  have W₀ := pow_pos p_pos M
  obtain ⟨ε, A, ⟨e, e₁⟩, -, e₂⟩ := ((A _ D.inner_pos).and (.and (Ioo_mem_nhdsGT (mul_pos D.inner_pos W₀)) (Ioo_mem_nhdsGT (p_rpow_pos (-(P.depth / η)))))).exists
  obtain ⟨Z, ag, H⟩ := (c.family h big).exists_charts e (max_lt l o)
  filter_upwards [H] with k ⟨X, deg⟩ z m
  have sp := X.split z m
  replace A := A z m z.base _ (by simp) fun i w k => ag z m i w (.inl k)
  refine ⟨_, fun i w => Z i (z, w), _, ⟨p, fun w (i : w ∈ piece a M z.base (c.ρ z) z) => ⟨small z m w i.1, mul_pow_le_one.1 (i.2 none)⟩,
    fun t i r j => (A t i r j).1, fun t i r j => (A t i.2 r j).2 i.1, fun {w} d => ?_, fun {w} i d => ?_⟩, deg z m, let _ := X.fintype; sp.eventually⟩
  · simp only [W]; rw [mul_inv_le_iff₀ W₀]
    refine (le_max_left _ ε).trans ((ag z m _ w (.inr (near m d))).trans_le (max_le ?_ ?_))
    exacts [by grw [sizes, ← le_max_right], by grw [e₁, D.inner_le, ← le_max_left]]
  · exact (le_max_left _ ε).trans ((ag z m _ w (.inr (near m d))).trans_le (max_le ((B z m w (near m d) i).trans (p_rpow_le.2 u))
      (e₂.le.trans (p_rpow_le.2 (by linarith [div_pos P.depth_pos p, div_pos P.loss_pos p])))))

end Cuts
end SteinbergForms.Filling.Cells
