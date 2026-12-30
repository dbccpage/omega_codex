import Gln.GaussianModel.SteinbergForms.FilledFibre.BumpFunctions.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.BumpFunctions.PoincareSeries
import Gln.GaussianModel.SteinbergForms.FilledFibre.DiscFractions.Basic
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Subnorm
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.WeightLimits

noncomputable section
namespace SteinbergForms.Leaf.Bumps
open Filter Set Topology Filling.Limit
open Filling (Divisor Wall)
open Filling.Cells (apart)
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {m q : ℕ} {f : Pt (m + 1) → Cl} {D : Divisor (m + 1)} {z : Pt (m + 1)} {k c t η : ℝ} {P : Outline} {V X : Set (Pt (m + 1))}

def Patched (V : Set (Pt (m + 1))) (v : Pt (m + 1) → ℝ≥0) (f : Pt (m + 1) → Cl) : Prop :=
  ∀ Ω ⊆ V, Affinoid Ω → ∃ t : Finset (Set (Pt (m + 1))), Ω ⊆ ⋃₀ t ∧ ∀ Y ∈ t, Affinoid Y ∧ (Analytic Y f ∨ ∀ z ∈ Y, ‖f z‖₊ ≤ v z)

theorem Patched.eventually_ball {v} {a : ℝ≥0} (h : Patched V v f) (s : Special V) (b : Bounded f.support) (l : f.support ⊆ V) (p : 0 < a) :
    ∀ᶠ r in 𝓝[>] 0, ∀ z, v z < ‖f z‖₊ → a ≤ ‖f z‖₊ → Analytic {w | apart z w ≤ r} f ∧ ∀ w, apart z w ≤ r → ‖f w‖₊ = ‖f z‖₊ := by
  obtain ⟨B, aff, i⟩ := b.exists_affinoid
  obtain ⟨t, c, H⟩ := s B aff
  choose! t' c' H' using fun Ω m => h Ω ((H Ω m).2.trans inter_subset_right) (H Ω m).1
  have key {Y} (y : Affinoid Y) (an : Analytic Y f) : ∀ᶠ r in 𝓝[>] 0, ∀ z w, apart z w ≤ r → z ∈ Y → w ∈ Y ∧ ‖f w - f z‖₊ < a := by
    have := (tendsto_iff_comap.2 ((Filling.Chow.tight_le_weak (V := Y)).trans (iInf₂_le _ ⟨f, an, rfl⟩))).eventually (Rigid.eventually_nnnorm_lt p)
    refine Grids.exists_apart (N := {x | x.2 ∈ Y → x.1 ∈ Y ∧ ‖f x.1 - f x.2‖₊ < a}) ?_
    filter_upwards [eventually_comap.1 this, Potential.tight_mem y] with x h e m using ⟨e.2 m, h (⟨_, e.2 m⟩, ⟨_, m⟩) rfl⟩
  filter_upwards [t.eventually_all.2 fun Ω m => (t' Ω).eventually_all.2 fun Y k => eventually_imp_distrib_left.2 (key (H' Ω m Y k).1)] with r h z big le
  have o : f z ≠ 0 := nnnorm_pos.1 big.pos
  obtain ⟨Ω, m, x⟩ := c ⟨i o, l o⟩
  obtain ⟨Y, k, x⟩ := c' Ω m x
  have an := (H' Ω m Y k).2.resolve_right (big.not_ge <| · z x)
  exact ⟨an.imp fun _ e => e.subset fun w d => (h Ω m Y k an z w d x).1, fun w d => Rigid.eq_right ((h Ω m Y k an z w d x).2.trans_le le)⟩

variable (m) in
def coordinateWallSum : Divisor (m + 1) := ∑ p : Fin 2 × Fin (m + 1), .single (.coord p.1 p.2) 1

open Classical in
def wallsOf (D : Divisor (m + 1)) : Finset (Wall (m + 1)) := D.support ∪ .image (Function.uncurry Wall.coord) .univ

theorem mem_wallsOf {l} : l ∈ wallsOf D ↔ l ∈ D.support ∨ l ∈ range (Function.uncurry Wall.coord) := by simp [wallsOf]
theorem support_subset (D : Divisor (m + 1)) : D.support ⊆ wallsOf D := fun _ h => mem_wallsOf.2 (.inl h)

theorem support_coordWallDivisor_subset (D : Divisor (m + 1)) : (coordinateWallSum m).support ⊆ wallsOf D := fun _ h =>
  let ⟨p, _, i⟩ := Finsupp.mem_support_finsetSum _ h; mem_wallsOf.2 (.inr ⟨p, ((Finsupp.mem_support_single ..).1 i).1.symm⟩)

theorem sum_ord_le_ordAt_coordWallDivisor (o : Roots.log z.base ≠ 0) (s : Finset (Fin 2 × Fin (m + 1))) : ∑ p ∈ s, (Wall.coord p.1 p.2).ord z ≤ ordAt z (coordinateWallSum m) := by
  simpa [coordinateWallSum, ordAt] using s.sum_le_univ_sum_of_nonneg fun p : Fin 2 × _ => show 0 ≤ (Wall.coord p.1 p.2).ord z from
    neg_nonneg.2 (Real.logb_nonpos one_lt (by simp) ((Wall.isGreatest_abs o p.1).2 ⟨p.2, rfl⟩))

theorem ordAt_coordWallDivisor_nonneg (o : Roots.log z.base ≠ 0) : 0 ≤ ordAt z (coordinateWallSum m) := sum_ord_le_ordAt_coordWallDivisor o ∅

theorem ordAt_std_le_mul_coordWallDivisor (o : Roots.log z.base ≠ 0) (h : t ∈ Ioo 0 η) : ordAt z (.std _ fun _ => t) ≤ η * ordAt z (coordinateWallSum m) := by
  obtain ⟨_, _⟩ := And.intro h.1 (ordAt_coordWallDivisor_nonneg o)
  grw [← h.2, ← sum_ord_le_ordAt_coordWallDivisor o {(0, 0), (1, 0)}]; simp [Divisor.std_apply, ordAt, mul_add]

theorem bound_rpow (D : Divisor (m + 1)) (t z) (k : ℝ) : D.bound t z ^ k = (pw (t - ordAt z D) ^ k : ℝ≥0) := by
  rw [NNReal.coe_rpow, coe_power₂, neg_sub]; rfl

theorem bound_smul (D : Divisor (m + 1)) (t z) (k : ℝ) : (k • D).bound (k * t) z = (pw (t - ordAt z D) ^ k : ℝ≥0) := by
  rw [← bound_rpow, Divisor.bound, Divisor.bound, ← Real.rpow_mul pos.le, map_smul, smul_eq_mul]; ring_nf

theorem root_le {a : ℝ≥0} {s r} (p : 0 < k) (h : a ≤ pw t ^ k) (l : r ≤ t + s) : a ^ k⁻¹ * pw s ≤ pw r := by
  grw [(NNReal.rpow_inv_le_iff p).2 h, ← pw_add, ← l]

theorem log_ne {μ} (h : z.base ∈ P.area.set μ) (p : 0 ≤ μ := by positivity) : Roots.log z.base ≠ 0 := Filling.Stokes.log_ne_of_mem h p

variable (P q) in
def weight (D : Divisor (m + 1)) (t w : ℝ) (z : Pt (m + 1)) : ℝ≥0 := pw (t - ordAt z D - w * P.rise q z)

theorem weight_move (o : Roots.log z.base ≠ 0) (γ : SL(m + 1, ℚ_[ℓ])) {w} : weight q P D t w (γ • z) = weight q P D t w z := by
  simp only [weight, ordAt_move o, Outline.rise, base_move]

theorem isPeriod_weight {W} {r : ℝ≥0} {w} (s : D.support ⊆ W) (nef : 0 ≤ Divisor.deg D) (o : 0 ≤ w) (p : 0 < r) :
    IsPeriod (P.area.zone 0 (fence W) r) (weight q P D t w) := by
  obtain ⟨B, g, b, -, e⟩ := Grids.period_bound (v := P.vertex (1, 0)) (A := P.area) (V := ∅) (d := 0) (β := .single (P.frameCircle q) w) (hasPoles s)
    (fun c l => (l.not_ge (Finsupp.single_nonneg.2 o c)).elim) p (by simpa [sides] using And.intro (nef 0) (nef 1))
  refine ((IsPeriod.const (pw (t - (P.frameCircle q).depth * w))).mul b).congr fun z m => ?_
  have := P.bound_eq (1, 0) (log_ne m.1) (fun l k => p.trans_le (m.2 _ ((hasPoles s).mem l k))) q w
  rw [Pi.mul_apply, show B z = _ by simpa using (e z m).symm, this, P.weight_gauss (log_ne m.1), ← pw_add, weight]; ring_nf

variable (P) in
theorem exists_le_ordAt (D : Divisor (m + 1)) {W} {r : ℝ≥0} (s : D.support ⊆ W) (p : 0 < r) : ∃ t, ∀ z ∈ P.area.zone 0 (fence W) r, t ≤ ordAt z D := by
  choose C h using fun l : Wall (m + 1) => (P.exists_abs_le l).exists
  refine ⟨∑ l ∈ D.support, min (D l * -Real.logb ℓ r) (D l * -Real.logb ℓ (C l)), fun z m => Finset.sum_le_sum fun l k => ?_⟩
  have a : r ≤ l.abs z := m.2 _ ((hasPoles s).mem l k)
  obtain o | o := le_total (D l) 0
  exacts [min_le_of_left_le (mul_le_mul_of_nonpos_left (neg_le_neg (Real.logb_le_logb_of_le one_lt p a)) o),
    min_le_of_right_le (mul_le_mul_of_nonneg_left (neg_le_neg (Real.logb_le_logb_of_le one_lt (p.trans_le a) (h l z m.1))) o)]

theorem exists_cut {G : Type} [Group G] [TopologicalSpace G] {Γ y} {Z : Set G} (h : Filling.IsBump Γ y (k • D) (k * c) Z f) (centre : P.area.centre = Roots.up y)
    (p : 0 < k) (c0 : 0 < c) (η0 : 0 < η) (Q : ℕ) : ∃ F V X, IsFn F ∧
      (F.support ⊆ f.support ∩ V ∧ (∀ z, ‖F z‖₊ ≤ pw (0 - ordAt z D) ^ k) ∧ ∃ r > 0, V ⊆ P.area.zone 0 (fence (wallsOf D)) r) ∧
      Special V ∧ Patched V (fun z => pw (c - ordAt z D) ^ k) F ∧
      (∀ R < 1, ∀ᶠ Q in atTop, ∀ z ∈ V, ‖z.entry‖ ≤ R → z ∈ P.zone (wallsOf D) Q) ∧ ∀ᶠ q : ℕ in atTop, ∃ w ≥ 1, (w - 1) * (2 + q) ≤ c + η ∧
        (∀ z ∈ P.zone (wallsOf D) Q, z.base ∈ P.disc q → ∀ γ : SL(m + 1, ℚ_[ℓ]), F (γ • z) = f (γ • z)) ∧
        Cut V X k (weight q P (η • coordinateWallSum m) (-η) 1) (weight q P (D + (2 * η) • coordinateWallSum m) (c - η) w) F := by
  classical
  obtain ⟨⟨U, u, cov⟩, s, fn⟩ := And.intro h.analytic h.stage
  obtain ⟨ρ, ρ0, u⟩ := Metric.mem_nhds_iff.1 u
  have ev {δ : ℝ} (p : 0 < δ) : ∀ᶠ j : ℕ in atTop, pw j < δ := by
    simpa [← NNReal.coe_pow, negPower_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one (pw 1).coe_nonneg (powNeg_lt_one_iff.2 one_pos)).eventually_lt_const p
  obtain ⟨j, j1, jρ, jQ, jc, jD⟩ := ((eventually_ge_atTop 1).and <| (ev ρ0).and <| (ev (Nat.one_div_pos_of_nat (n := Q))).and <|
    ((tendsto_natCast_atTop_atTop.const_mul_atTop η0).eventually_ge_atTop c).and <| D.support.eventually_all.2 fun l i =>
      let ⟨_, p, h⟩ := h.walls l (by simpa [p.ne'] using i)
      show ∀ᶠ j : ℕ in atTop, ∀ z, f z ≠ 0 → pw j < l.abs z from (ev p).mono fun _ l z o => l.trans_le (h z o)).exists
  let V := {z : Pt (m + 1) | z.base ∈ P.area.set j ∧ ∀ l ∈ wallsOf D, pw j ≤ l.abs z}
  have abs (l : Wall (m + 1)) (z) : l.abs z = z.wall l.side l.form := rfl
  have sV : Special V := by
    convert ((vertical_dist P.area.centre (P.area.depth + j)).special (.pw (P.area.depth + j))).inter
      (.biInter (s := wallsOf D) fun l _ => (Vertical.pw j).special (vertical_wall l.side l.form (j + 1)))
    ext; simp [V, P.mem_set, abs, zero_lt_one.not_ge]
  have inv (γ : SL(m + 1, ℚ_[ℓ])) {z} (m : z ∈ V) : γ • z ∈ V := by simpa only [V, mem_ofPred, base_move, Wall.abs_sl_smul (log_ne m.1)] using m
  have le (z) : ‖f z‖₊ ≤ pw (0 - ordAt z D) ^ k := by simpa only [mul_zero, ← NNReal.coe_le_coe, ← bound_smul, coe_nnnorm] using h.le z
  have inner : V ⊆ P.area.zone 1 (fence (wallsOf D)) (pw j) := fun z m => ⟨P.mem_set.2 ((P.mem_set.1 m.1).trans (negPower_anti (by simpa))), Finset.forall_mem_union.2
    ⟨Finset.forall_mem_image.2 m.2, Finset.forall_mem_image.2 fun p _ => m.2 (.coord p.1 p.2) (mem_wallsOf.2 (.inr ⟨p, rfl⟩))⟩⟩
  have patch : Patched V (fun z => pw (c - ordAt z D) ^ k) (V.indicator f) := fun Ω i aff => by
    obtain ⟨t, a, b⟩ := cov Ω aff fun z m => u (mem_ball_iff_norm.2 <|
      centre ▸ jρ.trans_le' ((P.mem_set.1 (i m).1).trans (negPower_anti (v := j) (by simp [P.area.pos.le]))))
    refine ⟨t.image (Ω ∩ ·), fun z m => let ⟨_, x, y⟩ := a m; ⟨_, Finset.mem_image_of_mem _ x, m, y⟩, Finset.forall_mem_image.2 fun Y x =>
      ⟨aff.inter (b Y x).1, (b Y x).2.imp (·.imp fun _ e => (e.subset inter_subset_right).congr fun z m => (indicator_of_mem (i m.1) f).symm) fun l z m => ?_⟩⟩
    rw [indicator_of_mem (i m.1)]; exact (l z m.2).trans_eq (bound_smul ..)
  have fix : IsFn (V.indicator f) := by
    obtain ⟨⟨t, l⟩, B, aff, i⟩ := And.intro (exists_le_ordAt P (-D) (by simpa using support_subset D) (negPower_pos j)) h.bounded.exists_affinoid
    obtain ⟨s', e, ss⟩ := (((Special.inter (U := B) (fun U h => ⟨{U ∩ B}, by simp, by simpa using h.inter aff⟩) sV).fixes
      (aff.bounded.subset inter_subset_left)).and (eventually_ge_atTop s)).exists
    refine ⟨s', pw t ^ k, ?_, fun z => ?_⟩
    · rw [← indicator_eq_self.2 i, indicator_indicator, inter_comm]
      intro τ y z c; by_cases m : y ∈ B ∩ V
      exacts [by rw [indicator_of_mem m, indicator_of_mem (by simpa only [e c] using m), Stage.functions_mono ss fn c],
        by rw [indicator_of_notMem m, indicator_of_notMem (by simpa only [e c] using m), map_zero]]
    · rw [nnnorm_indicator_eq_indicator_nnnorm]
      exact indicator_apply_le' (fun m => (le z).trans (NNReal.rpow_le_rpow (negPower_anti (v := t)
        (by simpa using l z (P.area.zone_mono zero_le_one le_rfl (inner m)))) p.le)) fun _ => zero_le
  refine ⟨_, V, {z | pw (P.area.depth + j) ≤ ‖z.base - P.area.centre‖₊} ∪ (wallsOf D).sup fun l => {z | l.abs z ≤ pw j}, fix,
    ⟨by simp, fun z => le_trans (norm_indicator_le_norm_self f z) (le z), _, negPower_pos j, inner.trans (P.area.zone_mono zero_le_one le_rfl)⟩, sV, patch, fun R l => ?_, ?_⟩
  · obtain ⟨_, _, _, p, st⟩ := (P.area.steady (fence (wallsOf D)) (pw j)).1
    exact (Outline.eventually_zone (Y := {z ∈ V | ‖z.entry‖ ≤ R}) ⟨⟨R, l, _, p, fun z m => ⟨m.2, (st z (P.area.zone_mono zero_le_one le_rfl (inner m.1))).2⟩⟩,
      _, negPower_pos j, fun _ m => inner m.1⟩).mono fun _ h z a b => h ⟨a, b⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (j + c * j / η)] with q big
  have gap : (0 : ℝ) < 2 + q - j := by linarith [show 0 ≤ c * j / η by positivity]
  have κ0 := div_pos c0 gap; have κ := div_mul_cancel₀ c gap.ne'
  refine ⟨1 + c / (2 + q - j), by linarith, ?_, fun z a b γ => indicator_of_mem (inv γ ⟨P.mem_set.2 ((P.mem_set.1 b).trans (negPower_anti (by linarith))),
    fun l i => le_trans (mod_cast jQ.le) ((Outline.mem_zone.1 a).2.1 l (.inl i))⟩) f, sV, special_union ?_ ?_, fun z => ?_,
    fun γ z o => by simpa only [inv_smul_smul] using inv γ⁻¹ (mem_of_indicator_ne_zero o), fun γ z ⟨a, b⟩ => ?_,
    fun γ z m => ⟨inv γ m, weight_move (log_ne m.1) γ, weight_move (log_ne m.1) γ⟩, fun Ω i a => (patch Ω i a).imp fun _ => .imp_right fun h Y m =>
      (h Y m).imp_right <| .imp_right fun h z m => root_le p (h z m.1) ?_⟩
  · have : c / (2 + q - j) * j ≤ η := by rw [div_mul_eq_mul_div, div_le_comm₀ gap η0]; linarith
    linarith
  · simpa [zero_lt_one.not_ge] using (Vertical.pw (n := m + 1) (P.area.depth + j)).special (vertical_dist P.area.centre (P.area.depth + j + 1))
  · exact Finset.sup_induction (fun _ _ => ⟨∅, by simp⟩) (fun _ a _ => special_union a) fun l _ => by
      simpa [abs] using (vertical_wall l.side l.form j).special (.pw j)
  · simp only [V, P.mem_set, Finset.sup_set_eq_biUnion, mem_union, mem_iUnion, mem_ofPred]; clear * -; grind
  · rw [indicator_of_mem (inv γ a)]
    by_cases o : f (γ • z) = 0; · simp [o, p.ne']
    have n := log_ne a.1
    refine root_le p (le _) ?_
    simp only [ordAt_move n, map_add, map_smul, smul_eq_mul]
    obtain b | b := b
    · have := negPower_le_negPower.1 ((le_max_of_le_left b).trans_eq (P.size_eq q z))
      rw [P.depth_circle_eq_add] at this
      linarith [mul_le_mul_of_nonneg_left this κ0.le, mul_nonneg η0.le (ordAt_coordWallDivisor_nonneg n)]
    rw [Finset.sup_set_eq_biUnion] at b
    obtain ⟨l, i, b⟩ := mem_iUnion₂.1 b
    obtain ⟨x, rfl⟩ := (mem_wallsOf.1 i).resolve_left fun i => (jD l i _ o).not_ge (by rwa [Wall.abs_sl_smul n])
    have : j ≤ ordAt z (coordinateWallSum m) := le_trans (by
      rw [Finset.sum_singleton, ← negPower_le_negPower]; exact (pw_neg_logb_of_pos ((negPower_pos j).trans_le (a.2 _ i))).trans_le b) (sum_ord_le_ordAt_coordWallDivisor n {x})
    linarith [mul_le_mul_of_nonneg_left this η0.le, mul_nonneg κ0.le (P.rise_nonneg q z)]
  · simp only [map_add, map_smul, smul_eq_mul]
    linarith [mul_nonneg η0.le (ordAt_coordWallDivisor_nonneg (log_ne m.2.1)), mul_nonneg κ0.le (P.rise_nonneg q z)]

end SteinbergForms.Leaf.Bumps
