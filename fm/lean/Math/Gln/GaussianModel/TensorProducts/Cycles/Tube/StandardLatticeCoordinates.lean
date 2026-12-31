import Gln.GaussianModel.TensorProducts.Cycles.Tube.Label
import Gln.GaussianModel.TensorProducts.Cycles.Wall.OneChart

noncomputable section
namespace GaussianTensorProducts.Cycle.Tube
open Grand Grand.𝔸 Grand.Limit MeasureTheory
open Grand.Chain (join origin)
open FormsAsCovers.Tube (diag age start stop)
open scoped Matrix

section
variable {n q : ℕ} {c : Chain n} {g g' : GL (Fin n) ℝ} {k : GL (Fin n) Zhat} {a b t : ℝ} {j : Fin n} {v : Fin n → ℤ} {A A' : Matrix (Fin n) (Fin n) ℝ}

def bump (j : Fin n) : ContDiffBump (column 1 j) := ⟨1 / 4, 1 / 2, by simp, by norm_num⟩

def probe (j : Fin n) : Test (Fin n) ℝ := Test.mirror (Test.cell ((4 : ℝ) • (bump j).hasCompactSupport.toSchwartzMap (bump j).contDiff) 0 1)

theorem level_testFunction₂ : (probe j).level = 1 := Nat.dvd_one.1 ((Test.level_mirror_dvd _).trans (by simp))

variable (n) in
def fine : ℝ := (4 * (n + 1))⁻¹

theorem fine_pos : 0 < fine n := by unfold fine; positivity

theorem mul_fine : n * fine n ≤ 1 / 4 := by rw [fine, mul_inv_le_iff₀ (by positivity)]; linarith

theorem Within.transpose (h : Within a (A - 1)) : Within a (Aᵀ - 1) := fun i j => by simpa [Matrix.one_apply, eq_comm] using h j i

theorem bump_column (h : Within (fine n) (A - 1)) : bump j (column A j) = 1 :=
  (bump j).one_of_mem_closedBall (mem_closedBall_iff_norm.2 ((norm_le_of_abs (u := column A j - column 1 j) (h · j)).trans mul_fine))

theorem near_of_bump {u} (z : bump j u ≠ 0) : ‖u - column 1 j‖ < 1 / 2 := mem_ball_iff_norm.1 ((bump j).support_eq.le z)

theorem norm_column : ‖column (1 : Matrix (Fin n) (Fin n) ℝ) j‖ = 1 := by simp [EuclideanSpace.norm_eq, Matrix.one_apply]

theorem eq_of_bump (e : A' * A = 1) (h : Within (fine n) (A' - 1)) (z : bump j (WithLp.toLp 2 (A *ᵥ FormsAsCovers.Tube.ι v)) ≠ 0) : v = Pi.single j 1 := funext fun i => by
  have near (l) : |(A *ᵥ FormsAsCovers.Tube.ι v) l - (1 : Matrix _ _ ℝ) l j| < 1 / 2 := (abs_le_norm _ l).trans_lt (near_of_bump z)
  have : |((A' - 1) *ᵥ A *ᵥ FormsAsCovers.Tube.ι v) i| ≤ _ := norm_sum_le_of_le (E := ℝ) .univ fun l _ =>
    norm_mul_le_of_le (r₂ := 3 / 2) (h i l) (by have := near l; have := within_one l j; rw [Real.norm_eq_abs]; grind)
  rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, e, Matrix.one_mulVec, Matrix.one_mulVec] at this
  simp only [Pi.sub_apply, FormsAsCovers.Tube.ι_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [← sub_eq_zero, ← Int.abs_lt_one_iff, ← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_sub, Int.cast_one,
    show (((Pi.single j 1 : Fin n → ℤ) i : ℤ) : ℝ) = (1 : Matrix _ _ ℝ) i j by simp [Matrix.one_apply, Pi.single_apply]]
  linarith [abs_sub_le (v i : ℝ) ((A *ᵥ FormsAsCovers.Tube.ι v) i) ((1 : Matrix _ _ ℝ) i j), near i, mul_fine (n := n)]

theorem integral_testFunction : ∫ x, probe j x = 0 := by
  rw [probe, Test.integral_mirror, Test.cell_of_mem _ one_ne_zero (by simp)]
  exact mul_eq_zero_of_right (4 : ℝ) (by_contra fun z => by have := near_of_bump z; norm_num [norm_column] at this)

theorem mirror_testFunction_nonneg (ξ) : 0 ≤ Test.mirror (probe j) ξ := by
  rw [probe, Test.mirror_mirror]
  refine div_nonneg (add_nonneg ?_ ?_) zero_le_two <;> rw [Test.cell_apply _ _ one_ne_zero] <;> split_ifs
  exacts [mul_nonneg zero_le_four (bump j).nonneg, le_rfl, mul_nonneg zero_le_four (bump j).nonneg, le_rfl]

theorem after_nonneg (c : Chain n) (t) : 0 ≤ c.G (probe j) - c.before 1 t (probe j) := by
  linarith [c.G_eq 1 t (integral_testFunction (j := j)), c.tailPart_nonneg (integral_testFunction (j := j)) fun ξ _ => mirror_testFunction_nonneg ξ,
    integral_nonneg (μ := volume.restrict (.Ioi t)) (f := (c.mass 1 · (probe j))) fun t => c.mass_nonneg_of_mirror 1 t (mirror_testFunction_nonneg (j := j))]

theorem mirror_testFunction_diag : Test.mirror ((join g k)⁻¹ • probe j) (diag v) =
    2 * Real.exp (site g.1) * (bump j (WithLp.toLp 2 (g⁻¹.1ᵀ *ᵥ FormsAsCovers.Tube.ι v)) + bump j (WithLp.toLp 2 (g⁻¹.1ᵀ *ᵥ FormsAsCovers.Tube.ι (-v)))) := by
  have e (f : SchwartzMap _ ℝ) (v) : Test.cell f 0 1 ((dualGL (join g k)⁻¹)⁻¹.1 *ᵥ diag v) = f (WithLp.toLp 2 (g⁻¹.1ᵀ *ᵥ FormsAsCovers.Tube.ι v)) := by
    rw [Test.cell_of_mem _ one_ne_zero, real_mulVec, FormsAsCovers.Tube.real_diag]; rfl
    rw [sub_zero, finite_mulVec]; exact mulVec_mem_of_integral (fun i j => (k⁻¹.1 j i).2) (FormsAsCovers.Tube.finite_diag_mem v)
  rw [Test.mirror_act, Test.smul_apply, Test.act_apply, probe, Test.mirror_mirror, ← Matrix.mulVec_neg, ← map_neg, e, e, site, ← position_join (k := k),
    FormsAsCovers.Tube.position, Real.exp_neg, Real.exp_log (absDet_pos _), map_inv]
  show _ * ((4 * bump j _ + 4 * bump j _) / 2) = _
  ring

theorem level_moved : ((join g k)⁻¹ • probe j).level ∣ 1 := (Test.level_act_dvd ⟨k⁻¹, rfl⟩ _).trans level_testFunction₂.dvd

theorem hasSum_mirror_testFunction (A : At c (join g k)) (pos : 0 < c.zp q) (m : t ∈ timesAt c (site g.1)) :
    HasSum (fun v => Test.mirror ((join g k)⁻¹ • probe j) (diag v)) (c.mass 1 t (probe j)) := by
  rw [← (A.hasSum_mass pos (by rwa [position_join]) level_testFunction₂.dvd (one_away pos)).tsum_eq]
  simpa only [FormsAsCovers.Tube.tsum_mirror, Test.act_apply, inv_inv] using FormsAsCovers.Tube.hasSum_diag ((Test.level_mirror_dvd _).trans (level_moved (g := g) (k := k) (j := j)))

structure Plain (g : GL (Fin n) ℝ) : Prop where
  val : Within (fine n) (g.1 - 1)
  inv : Within (fine n) (g⁻¹.1 - 1)
  site : |site g.1| ≤ 1 / 400

def Coords (c : Chain n) (σ : ℝ) (a b : Fin n → ℝ) : Prop := ∃ h : GL (Fin n) 𝔸, At c h ∧ position h = σ ∧
  ∀ j, a j = duration (h⁻¹ • c) + age (h⁻¹ • c) (Pi.single j 1) ∧ b j = age (h⁻¹ • c).mirror (Pi.single j 1)

namespace Lasts

theorem smul (h : Lasts c (g * g') a b) (pos : 0 < c.zp q) : Lasts ((join g 1)⁻¹ • c) g' (a - c.G (join g 1 • origin n)) (b - c.G (join g 1 • origin n)) :=
  ⟨by simp [h.sharp], by simp [h.lt], fun l => (den_join.mem_times pos (one_away pos)).2 (h.time (by linarith)), fun k l => Set.ext fun u => by
    rw [SetLike.mem_coe, FormsAsCovers.Tube.mem_points_inv, ← SetLike.mem_coe, h.eq (by linarith) (by linarith)]
    refine exists_congr fun v => ?_
    simp only [← (WithLp.ofLp_injective 2).eq_iff, Units.val_mul, ← Matrix.mulVec_mulVec, (Matrix.mulVec_injective_of_isUnit g.isUnit).eq_iff]⟩

variable (h : Lasts c g a b) (p : Plain g)
include h p

theorem only {x} (l : t < b) (m : x ∈ c.group 1 t) (i : finite x ∈ lattice (Fin n) 1) (z : bump j (real x) ≠ 0) : real x = column g.1 j := by
  obtain ⟨v, e⟩ := (h.eq le_rfl h.lt).le (h.le l ⟨x, m, rfl, i⟩)
  rw [← e] at z ⊢
  rw [eq_of_bump g.inv_mul p.inv z, column_eq]

theorem one_le_mass (pos : 0 < c.zp q) : 1 ≤ c.mass 1 a (probe j) := by
  obtain ⟨k, A, -⟩ := h.exists_frame pos
  refine le_trans ?_ (le_hasSum (hasSum_mirror_testFunction A pos (h.mem le_rfl h.lt)) (Pi.single j 1) fun _ _ => ?_) <;> rw [mirror_testFunction_diag]
  · rw [← column_eq, bump_column p.inv.transpose]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.add_one_le_exp (site g.1), abs_le.1 p.site]) (le_add_of_nonneg_right (bump j).nonneg)
  exact mul_nonneg (by positivity) (add_nonneg (bump j).nonneg (bump j).nonneg)

theorem ages_eq : ages c b (fun v => bump j (real v)) = ageOf c b (column g.1 j) := by
  rw [ages_eq_single (u := column g.1 j), real_located, bump_column p.val, one_mul]
  exact fun u o z => real_located.symm.trans (h.only p (sub_lt_self _ o) (located_mem_of_ageOf o).2 (located_mem_of_ageOf o).1 z)

theorem coords (pos : 0 < c.zp q) (e : b = finish c (site g.1)) :
    Coords c (site g.1) (fun j => ages c b fun v => bump j (real v)) fun j => (c.G (probe j) - c.before 1 b (probe j)) / c.mass 1 a (probe j) := by
  obtain ⟨k, A, -⟩ := h.exists_frame pos
  have s := A.stays
  have o : position (join g k) = site g.1 := position_join
  have d := o ▸ A.dwell_eq pos
  have last := (den_join (a := g) (k := k)).finish pos (one_away pos) ((FormsAsCovers.Graph.GraphBandOrders.densityTime_zero s).trans_ne s.duration_pos.ne')
  rw [zero_add, o, ← e, finish, FormsAsCovers.Graph.GraphBandOrders.timesAt_zero s, csSup_Ico s.start_lt] at last
  have first : start ((join g k)⁻¹ • c) + c.G (join g k • origin n) = b - duration ((join g k)⁻¹ • c) := by unfold FormsAsCovers.Tube.duration; linarith
  refine ⟨_, A, o, fun j => ⟨(h.ages_eq p).trans ?_, (div_eq_iff (one_pos.trans_le (h.one_le_mass p pos)).ne').2 ?_⟩⟩
  · rw [ageOf, ite_eq_left ⟨column_ne j, FormsAsCovers.Tube.points_mono c h.lt.le (span_le.1 (h.eq le_rfl h.lt).ge j)⟩, FormsAsCovers.Tube.enter,
      show {t | column g.1 j ∈ points c t} = .Ici (b - (duration ((join g k)⁻¹ • c) + age ((join g k)⁻¹ • c) (Pi.single j 1))) from Set.ext fun t => ?_]
    · simp
    have := s.mem_points (v := Pi.single j 1) (t := t - c.G (join g k • origin n)) (by simp)
    rw [FormsAsCovers.Tube.mem_points_inv, sub_add_cancel, ← column_eq] at this
    exact this.trans (by rw [Set.mem_Ici]; constructor <;> intro <;> linarith)
  have sum := hasSum_mirror_testFunction (j := j) A pos (h.mem le_rfl h.lt)
  have G := s.G_eq (level_moved (g := g) (k := k) (j := j))
  obtain ⟨r, atomic, time⟩ := Chain.exists_time _ s.start_mem.1
  have atomic' := FormsAsCovers.Tube.atomic_smul.1 atomic
  have early : ((join g k)⁻¹ • c).before 1 (start ((join g k)⁻¹ • c)) ((join g k)⁻¹ • probe j) =
      c.before 1 (b - duration ((join g k)⁻¹ • c)) (probe j) - probe j 0 * c.G (join g k • origin n) := by
    rw [← first, ← time, (Ages.off pos (one_away pos)).hour den_join atomic', Chain.before_eq_upto _ 1 (atomic.time_mem 1), Chain.before_eq_upto _ 1 (atomic'.time_mem 1),
      atomic.radius_time 1, atomic'.radius_time 1, FormsAsCovers.Tube.upto_smul, inv_smul_smul, FormsAsCovers.Tube.act_zero, inv_inv]
  have late : ∑' v, age ((join g k)⁻¹ • c).mirror v * Test.mirror ((join g k)⁻¹ • probe j) (diag v) = age ((join g k)⁻¹ • c).mirror (Pi.single j 1) * c.mass 1 a (probe j) :=
    ((sum.mul_left _).congr_fun fun v => mul_eq_mul_right_iff.2 <| or_iff_not_imp_left.2 fun ne => by
      have key {v} := not_imp_comm.1 (eq_of_bump (j := j) (v := v) (A := g⁻¹.1ᵀ) (by rw [← Matrix.transpose_mul, g.inv_mul, Matrix.transpose_one]) p.val.transpose)
      rw [mirror_testFunction_diag, key fun e => ne (e ▸ rfl), key fun e => ne (by rw [← e]; simp [age, FormsAsCovers.Tube.enter]), add_zero, mul_zero]).tsum_eq
  rw [late, (s.hasSum_age level_moved).tsum_eq, early, (FormsAsCovers.Tube.hasSum_diag level_moved).tsum_eq, ← FormsAsCovers.Tube.tsum_mirror,
    ← sum.unique (FormsAsCovers.Tube.hasSum_diag ((Test.level_mirror_dvd _).trans level_moved)), Chain.smul_G, inv_smul_smul, FormsAsCovers.Tube.integral_act, integral_testFunction,
    FormsAsCovers.Tube.act_zero, inv_inv] at G
  have le := sub_le_self b s.duration_pos.le
  have middle := intervalIntegral.integral_Ioi_sub_Ioi (c.integrableOn_Ioi 1 _ (integral_testFunction (j := j))) le
  rw [intervalIntegral.integral_of_le le, integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo (g := fun _ => c.mass 1 a (probe j))
    fun t m => (hasSum_mirror_testFunction A pos (mem_timesAt.2 (by rw [← e, d]; exact ⟨m.1.le, m.2⟩))).unique sum, setIntegral_const, Real.volume_real_Ioo_of_le le, smul_eq_mul] at middle
  linarith [c.G_eq 1 b (integral_testFunction (j := j)), c.G_eq 1 (b - duration ((join g k)⁻¹ • c)) (integral_testFunction (j := j))]

end Lasts

theorem exists_young (s : Stays c) : ∃ j, age c (Pi.single j 1) = 0 := by
  have : NeZero n := ⟨c.dim_ne_zero⟩
  obtain ⟨j, l⟩ := Finite.exists_min fun j => age c (Pi.single j 1)
  refine ⟨j, le_antisymm ((le_sub_self_iff _).1 (s.grid_le_iff.1 (FormsAsCovers.Graph.GraphBandOrders.spanOf_one.ge.trans (span_le.2 fun k => ?_)))) (s.age_nonneg _)⟩
  rw [column_eq, Matrix.one_mulVec, s.mem_points (by simp)]; linarith [l k]

end

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R : ι → ℝ} {𝒯 : Theory R P} {n : ℕ} {c : ι → P → Chain n} {x U : ι → P → ℝ}
  (h : 𝒯.IsCut c (fun i => big (R i)) x) (s : 𝒯.Slim U) (lasts : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → ∃ g, Plain g ∧ Lasts (c i p) g (x i p - U i p) (x i p))
include h s lasts

omit s lasts in
theorem isLevel_one : 𝒯.IsLevel c fun _ => 1 := ⟨.const _, fun i => ⟨one_ne_zero, fun p m => (one_away (h.sharp.pos i p m).choose_spec).2⟩⟩

theorem isAge (j) : 𝒯.IsAge U x fun i p => ages (c i p) (x i p) fun v => bump j (real v) := by
  obtain ⟨K, lip⟩ := ((bump j).contDiff (n := 1)).lipschitzWith_of_hasCompactSupport (bump j).hasCompactSupport one_ne_zero
  have rough : 𝒯.Rough c (fun i => big (R i)) fun _ v => bump j (real v) := ⟨_, fun _ => K + 1, isLevel_one h, .const _, fun i =>
    ⟨fun _ => (abs_of_nonneg (bump j).nonneg).trans_le ((bump j).le_one.trans (by simp)),
      fun {u} z => by linarith [near_of_bump z, norm_sub_norm_le (real u) (column 1 j), norm_column (j := j), two_le_big (R i)],
      fun k => (lip.norm_sub_le _ _).trans (mul_le_mul (by linarith [Real.add_one_le_exp (K + 1)]) k.1 (norm_nonneg _) (Real.exp_nonneg _))⟩⟩
  refine ⟨_, h.good_ages rough, ((h.null_age (θ := fun _ _ => 1) rough (.const 1) s fun i p m z => ?_).2).congr (by simp),
    fun _ _ _ => ⟨ages_nonneg fun _ => (bump j).nonneg, fun _ => rfl⟩⟩
  obtain ⟨g, plain, L⟩ := lasts i p m z
  obtain ⟨v, mem, re, int⟩ := span_le.1 (L.eq le_rfl L.lt).ge j
  exact ⟨_, L.lt, by simp, v, mem, int, re ▸ column_ne j, by rw [re, bump_column plain.val], fun _ l _ m i _ z => (L.only plain l m i z).trans re.symm⟩

theorem isTailHalfBelow_coordinate (j) : 𝒯.IsTailHalfBelow U x fun i p => ((c i p).G (probe j) - (c i p).before 1 (x i p) (probe j)) / (c i p).mass 1 (x i p - U i p) (probe j) := by
  have k : 𝒯.Probes c (fun i => big (R i)) fun _ => probe j := ⟨by simpa only [level_testFunction₂] using isLevel_one h, fun _ => .const _, by
    refine (exists_negligible (Q := fun i δ => ∀ u, big (R i) ≤ (probe j).level * ‖real u‖ + 1 → |probe j u| ≤ δ) (fun _ _ _ l k u z => (k u z).trans l)
      fun K => ⟨(probe j).seminorm K, fun i u l => ?_⟩).imp fun _ => .imp_right (·.2)
    have := big_pos (R i)
    grw [le_div_iff₀' (by positivity), l, ← (probe j).le_seminorm K u]; simp [level_testFunction₂, add_comm]⟩
  have old := And.intro (h.null_before (θ := fun i p => (c i p).mass 1 (x i p - U i p) (probe j)) k (.const 1) .zero s ?old) (h.label_inv k (.const 1) .zero s ?old)
  case old =>
    intro i p m z
    obtain ⟨g, -, L⟩ := lasts i p m z
    refine ⟨_, L.lt, by simp, by simp, fun t l v mem z => ?_⟩
    rw [level_testFunction₂, one_smul]
    exact L.le l ⟨v, mem, rfl, by simpa [level_testFunction₂] using (probe j).hasLevel.support (abs_pos.1 z)⟩
  have one (i p) (m : p ∈ 𝒯.good i) (z : 0 < U i p) : 1 ≤ (c i p).mass 1 (x i p - U i p) (probe j) :=
    let ⟨_, plain, L⟩ := lasts i p m z; L.one_le_mass plain (h.sharp.pos i p m).choose_spec
  have size := h.chains.size (φ := fun _ => probe j) fun _ => .const _
  refine ⟨_, _, _, (Theory.Actual.unit (h.chains.unit · _) size).good.sub (h.good_before k), old.1.1, old.2.congr fun i p m z => by rw [max_eq_right (one i p m z)],
    (((Theory.Null.unit (h.chains.unit · _) size).mul (.cut s)).sub old.1.2).congr fun i => by rw [divisor_sub₂]; ring, .zero, fun i p m => ⟨after_nonneg .., fun z => ?_⟩⟩
  exact ⟨one_pos.trans_le (one i p m z), div_nonneg (after_nonneg ..) (zero_le_one.trans (one i p m z)), by simp⟩

end GaussianTensorProducts.Cycle.Tube
