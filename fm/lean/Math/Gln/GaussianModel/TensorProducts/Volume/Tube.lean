import Gln.GaussianModel.TensorProducts.Volume.Cusp
import Gln.GaussianModel.TensorProducts.Hodge.LatticeGaussians
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Points
import Gln.GaussianModel.TensorProducts.Cycles.Lattices
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.VanishingRelations

noncomputable section
namespace GaussianTensorProducts.Volume
open Grand Grand.𝔸 Set Filter Topology Real
open Grand.Chain (join origin perp)
open FormsAsCovers.Tube (ι diag points_mono)
open FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders
open scoped Matrix

variable {n : ℕ} {c : Chain n} {t t' r x σ w B : ℝ} {φ : Test (Fin n) ℝ} {g : GL (Fin n) ℝ} {u : Euc (Fin n)}

structure IsLevelOneBump (u : Euc (Fin n)) (r : ℝ) (φ : Test (Fin n) ℝ) : Prop where
  level : φ.level ∣ 1
  nonneg (v) : 0 ≤ φ v
  support {v} : φ v ≠ 0 → finite v ∈ lattice (Fin n) 1 ∧ ‖real v - u‖ < r
  one : φ (vec u 0) = 1

theorem exists_spike (u : Euc (Fin n)) (pos : 0 < r) : ∃ φ, IsLevelOneBump u r φ := by
  classical
  let f : ContDiffBump u := ⟨r / 2, r, half_pos pos, half_lt_self pos⟩
  let F := f.hasCompactSupport.toSchwartzMap f.contDiff
  refine ⟨.cell F 0 1, by simpa using Label.level_wide F 1, fun v => ?_, fun {v} ne => ?_, ?_⟩
  · rw [Label.cell_one_apply]; exact ite_nonneg f.nonneg le_rfl
  · rw [Label.cell_one_apply, ite_ne_right_iff] at ne; exact ⟨ne.1, mem_ball_iff_norm.1 (f.support_eq.le ne.2)⟩
  · rw [Label.cell_one_apply, ite_eq_left (by simp)]; exact f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)

theorem hasSum_points (z : c.z = 0) (T : t ∈ c.times 1) (l : φ.level ∣ 1) : HasSum (fun u : points c t => φ (vec u 0)) (c.mass 1 t φ) :=
  let e : points c t ≃ c.atoms (.sym 1) t := ⟨fun u => ⟨(u, 0), FormsAsCovers.Tube.mem_atoms.2 u.2⟩, fun x => ⟨_, FormsAsCovers.Tube.mem_atoms.1 x.2⟩, fun _ => rfl,
    fun _ => Subtype.ext (Prod.ext rfl (FormsAsCovers.Tube.cell_eq _).symm)⟩
  (e.hasSum_iff.2 (c.hasSum_mass (.sym 1) z T (FormsAsCovers.Tube.fits l))).congr_fun fun u => congrArg φ (FormsAsCovers.Tube.point_eq (u.1, 0)).symm

theorem mass_eq (a : t ∈ timesAt c σ) (b : t' ∈ timesAt c σ) (l : φ.level ∣ 1) : c.mass 1 t φ = c.mass 1 t' φ :=
  (hasSum_points a.1 a.2.1 l).unique (points_eq b a ▸ hasSum_points a.1 b.2.1 l)

abbrev onset (c : Chain n) (σ : ℝ) : ℝ := finish c σ - densityTime c σ

theorem before_eq (h : Reaches B c σ) (l : φ.level ∣ 1) (m : t ∈ Icc (onset c σ) (finish c σ)) :
    c.before 1 t φ = c.before 1 (onset c σ) φ + c.mass 1 (onset c σ) φ * (t - onset c σ) :=
  Label.before_eq_add h.start_mem.2.1 m.1 fun _ k => mass_eq (timesAt_eq c σ ▸ ⟨k.1.le, k.2.trans_le m.2⟩) h.start_mem l

theorem hasSum_dual (z : c.z = 0) (T : t ∈ c.times 1) (e : (points c t : Set (Euc (Fin n))) = spanOf g.1) (l : φ.level ∣ 1) :
    HasSum (fun v => Test.mirror φ (vec (WithLp.toLp 2 (g.1⁻¹ᵀ *ᵥ ι v)) 0)) (|g.1.det| * c.mass 1 t φ) := by
  have frame {φ : Test (Fin n) ℝ} (l : φ.level ∣ 1) (g : GL (Fin n) ℝ) : HasSum (fun v => φ (vec (WithLp.toLp 2 (g.1 *ᵥ ι v)) 0)) (∑' v, φ ((join g 1).1 *ᵥ rat v)) := by
    have := FormsAsCovers.Tube.hasSum_diag (Horoball.level_join (g := g) l)
    simp only [Test.act_apply, inv_inv] at this
    exact this.congr_fun fun v => (FormsAsCovers.Tube.fits l).periodic (by rw [Horoball.join_apply]; simp; rfl) (by simp [Horoball.join_apply, FormsAsCovers.Tube.finite_diag_mem])
  let f : (Fin n → ℤ) ≃ points c t := .ofBijective (fun v => ⟨_, e.ge ⟨v, rfl⟩⟩)
    ⟨fun a b h => FormsAsCovers.Tube.ι_injective (WithLp.ofLp_injective 2 (Matrix.mulVec_injective_of_isUnit g.isUnit congr(($h).1.ofLp))),
      fun u => (e.le u.2).imp fun _ => Subtype.ext⟩
  have b := FormsAsCovers.Tube.tsum_mirror ((join g 1)⁻¹ • φ)
  have d : (join g 1)⁻¹.1ᵀ = (join (Horoball.dual g) 1).1 := congrArg Units.val Horoball.join_dual
  simp only [Chain.mirror_act_apply, Test.act_apply, inv_inv, tsum_mul_left, d] at b
  rw [(f.hasSum_iff.2 (hasSum_points z T l)).unique (frame l g), ← b, map_inv, Horoball.absDet_join, mul_inv_cancel_left₀ (abs_ne_zero.2 g.det_ne_zero),
    ← Matrix.coe_units_inv]
  exact frame ((Test.level_mirror_dvd φ).trans l) (Horoball.dual g)

namespace IsLevelOneBump
variable (h : IsLevelOneBump u r φ)
include h

theorem level_mirror : (Test.mirror φ).level ∣ 1 := (Test.level_mirror_dvd φ).trans h.level

theorem mirror_nonneg (v) : 0 ≤ Test.mirror (Test.mirror φ) v := by rw [Test.mirror_mirror]; linarith [h.nonneg v, h.nonneg (-v)]

theorem mass_nonneg (m : t ∈ timesAt c σ) : 0 ≤ c.mass 1 t φ ∧ 0 ≤ c.mass 1 t (Test.mirror φ) :=
  let ⟨g, _, e⟩ := exists_stays m
  ⟨(hasSum_points m.1 m.2.1 h.level).nonneg fun _ => h.nonneg _,
    nonneg_of_mul_nonneg_right ((hasSum_dual m.1 m.2.1 e h.level_mirror).nonneg fun _ => h.mirror_nonneg _) (abs_pos.2 g.det_ne_zero)⟩

theorem exists_of_before (z : c.z = 0) (T : t ∈ c.times 1) (o : φ 0 = 0) (ne : c.before 1 t φ ≠ 0) : ∃ a < t, ∃ v ∈ points c a, ‖v - u‖ < r := by
  contrapose! ne
  rw [Chain.before, MeasureTheory.integral_Iic_eq_integral_Iio, MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (t := Iio t) fun a (l : a < t) => ?_]; · simp [o]
  rw [o, sub_zero]
  exact (hasSum_points z (c.isLowerSet_times 1 l.le T) h.level).unique (hasSum_zero.congr_fun fun v => by_contra fun k => (ne a l v v.2).not_gt (h.support k).2)

end IsLevelOneBump

theorem dwell_frame (s : Stays ((join g 1)⁻¹ • c)) : densityTime c (position (join g 1)) = duration ((join g 1)⁻¹ • c) := by
  rw [← densityTime_zero s, ← densityTime_join (c := c) g⁻¹ 1, position_join]; simp [FormsAsCovers.Tube.join_inv]

theorem reaches_mirror : Reaches B c σ → Reaches B c.mirror (-σ) ∧ densityTime c σ = exp (-σ) * densityTime c.mirror (-σ) := by
  rintro ⟨g, small, s, rfl⟩
  obtain ⟨s', e, -⟩ := s.mirror.dualGL_inv_smul_mirror
  rw [Horoball.join_dual] at s' e
  have p : position (join (Horoball.dual g) 1) = -position (join g 1) := by simp [← Horoball.join_dual, position]
  refine ⟨⟨_, fun i j => (small j i).symm, s', p⟩, ?_⟩
  rw [dwell_frame s, ← s.duration_mirror, ← e, ← dwell_frame s', p, position, neg_neg, exp_log (absDet_pos _)]

theorem flip_mem (a : t' ∈ timesAt c σ) (b : t ∈ timesAt c σ) (l : t' < t) : c.mirror.Atomic (-c.radius 1 t) ∧ c.flip 1 t ∈ timesAt c.mirror (-σ) := by
  obtain ⟨g, p, e⟩ := exists_stays a
  have s := stays_join a.1 a.2.1 e
  have move {c : Chain n} {r} (R : c.Atomic r) (g : GL (Fin n) ℝ) : ((join g 1)⁻¹ • c).time 1 r ∈ timesAt ((join g 1)⁻¹ • c) 0 ↔ c.time 1 r ∈ timesAt c (-log |g.1.det|) := by
    rw [FormsAsCovers.Tube.join_inv, ← (c.carries_smul _).time_eq (Chain.preimage_join 1 g⁻¹ 1⁻¹) R, ← mem_preimage (f := (· + _)), ← timesAt_join]; simp
  have ⟨_, ⟨r, R, e⟩, _⟩ := b; subst e
  have ⟨_, ⟨r', R', e⟩, _⟩ := a; subst e
  rw [← neg_neg σ, ← p, ← move ‹_›, timesAt_zero s] at a b
  have lt := a.1.trans_lt ((FormsAsCovers.Tube.time_lt s.sharp (by simpa) (by simpa)).2 ((FormsAsCovers.Tube.time_lt ‹_› R' R).1 l))
  have M := s.atomic_mirror (r := r) (by simpa) lt
  have k := (s.flip_mem (s.mem b.1 b.2) lt).1.2
  rw [Chain.flip, (FormsAsCovers.Tube.atomic_smul.2 R).radius_time 1] at k
  have stab := FormsAsCovers.Tube.mirror_stab (g := (join g 1)⁻¹) (c := c) (r := -r)
  rw [map_inv, Horoball.join_dual] at stab
  have M' : ((join (Horoball.dual g) 1)⁻¹ • c.mirror).Atomic (-r) := by rwa [Chain.Atomic, ← stab]
  have s' := Horoball.join_dual ▸ s.mirror.dualGL_inv_smul_mirror.1
  have := (move (FormsAsCovers.Tube.atomic_smul.1 M') (Horoball.dual g)).1 <| by
    rw [timesAt_zero s', ← s'.stay_eq]
    exact ⟨M'.time_mem 1, Eq.trans (by simp only [points, M'.group_time 1, M.group_time 1, stab]) k⟩
  rw [Chain.flip, R.radius_time 1, ← p]
  exact ⟨FormsAsCovers.Tube.atomic_smul.1 M', by simpa [Horoball.dual] using this⟩

theorem onset_add (h : Reaches B c σ) (k : IsLevelOneBump 0 (Hodge.scale n B)⁻¹ φ) : onset c σ + c.mirror.before 1 (finish c.mirror (-σ)) (Test.mirror φ) = c.G φ := by
  have h' := (reaches_mirror h).1
  have pos := (k.mass_nonneg h'.start_mem).2
  have key {t} (m : t ∈ timesAt c σ) (m' : c.flip 1 t ∈ timesAt c.mirror (-σ)) (M : c.mirror.Atomic (-c.radius 1 t)) :
      t + c.mirror.before 1 (finish c.mirror (-σ)) (Test.mirror φ) = c.G φ + c.mirror.mass 1 (onset c.mirror (-σ)) (Test.mirror φ) * (finish c.mirror (-σ) - c.flip 1 t) := by
    have e : c.G φ = c.before 1 t φ + c.mirror.before 1 (c.flip 1 t) (Test.mirror φ) := by
      rw [c.before_eq_upto 1 m.2.1, c.mirror.before_eq_upto 1 m'.2.1, Chain.flip, M.radius_time 1, c.upto_add_mirror]
    rw [FormsAsCovers.Tube.before_narrow m.1 m.2.1 k.level fun u a => not_imp_comm.1 fun b => (h.tidy t (timesAt_eq c σ ▸ m).2).2 u a (by simpa using (k.support b).2.le),
      before_eq h' k.level_mirror (Ico_subset_Icc_self (timesAt_eq c.mirror _ ▸ m')), show φ 0 = 1 from k.one] at e
    rw [e, before_eq h' k.level_mirror ⟨sub_le_self _ (densityTime_nonneg ..), le_rfl⟩]; ring
  refine le_antisymm (ge_of_tendsto (x := 𝓝[<] finish c.mirror (-σ)) (f := fun s => c.G φ + c.mirror.mass 1 (onset c.mirror (-σ)) (Test.mirror φ) * (finish c.mirror (-σ) - s))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_)
    (ge_of_tendsto (x := 𝓝[>] onset c σ) (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.add_const _)) ?_)
  · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self _ h'.dwell_pos)] with s m
    have m' : s ∈ timesAt c.mirror (-σ) := timesAt_eq c.mirror _ ▸ Ioo_subset_Ico_self m
    obtain ⟨a, b⟩ := flip_mem h'.start_mem m' m.1
    rw [neg_neg] at b
    have r : -c.radius 1 (c.mirror.flip 1 s) = c.mirror.radius 1 s := neg_eq_iff_eq_neg.2 (Chain.Atomic.radius_time 1 a)
    have e : c.flip 1 (c.mirror.flip 1 s) = s := by rw [Chain.flip, r, c.mirror.time_radius m'.2.1]
    have := key b (e.symm ▸ m') (r ▸ c.mirror.atomic_radius m'.2.1)
    rw [e] at this
    linarith [(timesAt_eq c σ ▸ b).1]
  · filter_upwards [Ioo_mem_nhdsGT (sub_lt_self _ h.dwell_pos)] with t m
    have m' : t ∈ timesAt c σ := timesAt_eq c _ ▸ Ioo_subset_Ico_self m
    obtain ⟨a, b⟩ := flip_mem h.start_mem m' m.1
    exact (key m' b a).ge.trans' (le_add_of_nonneg_right (mul_nonneg pos (sub_nonneg.2 (timesAt_eq c.mirror _ ▸ b).2.le)))

theorem exists_multiple (y : Fin n → ℝ) {J : ℕ} (z : 0 < J) : ∃ m > 0, m ≤ J ^ n ∧ ∃ v : Fin n → ℤ, ∀ i, |m * y i - v i| ≤ (J : ℝ)⁻¹ := by
  have J0 : (0 : ℝ) < J := mod_cast z
  obtain ⟨a, b, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (k : Fin (J ^ n + 1)) i => (⟨⌊J * Int.fract (k * y i)⌋₊,
    (Nat.floor_lt' z.ne').2 (mul_lt_of_lt_one_right J0 (Int.fract_lt_one _))⟩ : Fin J)) (by simp)
  wlog l : a < b; · exact this y z J0 b a ne.symm e.symm (by omega)
  refine ⟨b.1 - a.1, by omega, by omega, fun i => ⌊b * y i⌋ - ⌊a * y i⌋, fun i => ?_⟩
  have := Int.abs_sub_lt_one_of_floor_eq_floor (a := J * Int.fract (b * y i)) (b := J * Int.fract (a * y i)) <| by
    rw [← Int.natCast_floor_eq_floor (by positivity), ← Int.natCast_floor_eq_floor (by positivity)]; exact congrArg (fun f => ((f i).1 : ℤ)) e.symm
  rw [← mul_sub, abs_mul, abs_of_pos J0, ← lt_inv_mul_iff₀ J0, mul_one] at this
  refine this.le.trans' (congrArg abs ?_).le
  rw [Nat.cast_sub l.le, Int.fract, Int.fract]; push_cast; ring

theorem finish_eq (h : Reaches B c σ) (pos : 0 < w) (clean : Clean c w x) (dirty : Dirty c (Hodge.scale n B)⁻¹ x) (big : (Hodge.scale n B / w + 1) ^ n < c.leg) :
    finish c σ = x := by
  refine (Clean.le h.tidy dirty).antisymm (clean.le fun T => ?_)
  have m := h.start_mem
  have ⟨g, small, s, p⟩ := h
  have mem {u} := Hodge.mem_points_iff (u := u) s (p ▸ m)
  rw [p] at mem
  have le := points_mono c (sub_le_self (finish c σ) (densityTime_nonneg c σ))
  obtain ⟨u, a, b⟩ := SetLike.exists_of_lt (le.lt_of_ne fun e => ((timesAt_eq c σ).le ⟨m.1, T, e ▸ m.2.2⟩).2.false)
  have z := div_pos (Hodge.scale_pos (n := n) (B := B)) pos
  obtain ⟨k, k0, l, v, near⟩ := exists_multiple (g⁻¹.1 *ᵥ u) (Nat.ceil_pos.2 z)
  have e : k • u - Cross.act g.1 (ι v) = Cross.act g.1 ((k : ℝ) • g⁻¹.1 *ᵥ u - ι v) := by
    rw [map_sub, map_smul, Nat.cast_smul_eq_nsmul, Cross.act_eq (v := _ *ᵥ _)]; simp [-Matrix.coe_units_inv]
  refine ⟨_, sub_mem (nsmul_mem a k) (le (mem.2 ⟨v, rfl⟩)), fun e => b (Ages.Off.mem_points ⟨m.1, Nat.not_dvd_of_pos_of_lt k0 (l.trans_lt ?_)⟩ T a
    (mem.2 ⟨v, (sub_eq_zero.1 e).symm⟩)), e ▸ ?_⟩
  · rify; exact (pow_le_pow_left₀ (by simp) (Nat.ceil_lt_add_one z.le).le n).trans_lt big
  have := Limit.big_pos B
  grw [Cross.norm_act_le this.le fun i j => (small i j).1.trans (Limit.le_big B), (pi_norm_le_iff_of_nonneg (inv_nonneg.2 z.le)).2 fun i =>
    (near i).trans (inv_anti₀ z (Nat.le_ceil _))]
  rw [inv_div, mul_comm, div_eq_mul_inv, mul_assoc]
  exact mul_le_of_le_one_right pos.le Hodge.inv_scale_mul.le

end GaussianTensorProducts.Volume
