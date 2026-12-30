import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Periods
import Gln.GaussianModel.AllRanks.EntryTimes.AdelicBumps

namespace FormsAsCovers.Graph.Horoball
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory Tube
open Matrix hiding vec diag
noncomputable section
variable {n : ℕ} {c : Chain n} {r s s' t : ℝ} {u w : Fin n → ℝ} {v : Fin n → ℤ} {x y : Fin n → 𝔸} {g h : GL (Fin n) ℝ}

def re : (Fin n → 𝔸) →+ Fin n → ℝ := .mk' (fun x a => (x a).1) fun _ _ => rfl

def int : (Fin n → ℤ) →+ Fin n → ℝ := .mk' (fun v a => v a) fun _ _ => by ext; simp

theorem re_apply (a) : re x a = (x a).1 := rfl
@[simp] theorem int_apply (a) : int v a = v a := rfl
@[simp] theorem int_single (a : Fin n) : int (Pi.single a 1) = Pi.single a 1 := by ext; simp [Pi.single_apply]
theorem int_injective : Function.Injective (int (n := n)) := fun _ _ e => funext fun a => by simpa using congrFun e a
@[simp] theorem int_eq_zero : int v = 0 ↔ v = 0 := map_eq_zero_iff _ int_injective
theorem re_eq_zero : re x = 0 ↔ real x = 0 := (WithLp.toLp_eq_zero 2).symm
theorem re_dot : (y ⬝ᵥ x).1 = re y ⬝ᵥ re x := Prod.fst_sum

variable (c) in
def ball (r : ℝ) : AddSubgroup (Fin n → ℝ) := (c.fwd.stab r ⊓ (lattice (Fin n) 1).comap finite.toAddMonoidHom).map re

def lat (g : Matrix (Fin n) (Fin n) ℝ) : AddSubgroup (Fin n → ℝ) := (g.mulVecLin.toAddMonoidHom.comp int).range

theorem mem_lat {g : Matrix (Fin n) (Fin n) ℝ} : u ∈ lat g ↔ ∃ v, g *ᵥ int v = u := .rfl

theorem mem_ball : u ∈ ball c r ↔ ∃ x, (x ∈ c.fwd.stab r ∧ finite x ∈ lattice (Fin n) 1) ∧ re x = u := .rfl

theorem ball_mono : Monotone (ball c) := fun _ _ l _ ⟨x, m, e⟩ => ⟨x, ⟨c.stab_mono l m.1, m.2⟩, e⟩

theorem mem_points (R : c.Atomic r) : WithLp.toLp 2 u ∈ points c (c.time 1 r) ↔ u ∈ ball c r :=
  exists_congr fun x => by
    rw [R.group_time 1]
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, congrArg WithLp.ofLp h.2.1⟩, fun h => ⟨h.1.1, congrArg (WithLp.toLp 2) h.2, h.1.2⟩⟩

theorem exists_nsmul_mem (m : x ∈ c.fwd.stab r) : ∃ N : ℕ, N ≠ 0 ∧ N • re x ∈ ball c r := by
  obtain ⟨N, z, l⟩ := (divisible_ne_zero.and (eventually_mem_lattice (finite x))).exists
  refine ⟨N, z, mem_ball.2 ⟨N • x, ⟨nsmul_mem m N, ?_⟩, map_nsmul ..⟩⟩
  rwa [← Nat.cast_smul_eq_nsmul ℚ, map_smul, smul_mem_lattice_iff (Nat.cast_ne_zero.2 z), mul_one]

theorem finite_ball (R : c.Atomic r) {K : Set (Fin n → ℝ)} (k : IsCompact K) : (K ∩ ball c r).Finite := by
  obtain ⟨C, l⟩ := k.exists_bound_of_continuousOn (PiLp.continuous_toLp 2 _).continuousOn
  refine ((finite_real_image R.lineless.closed R.lineless.no_line C 1).image WithLp.ofLp).subset ?_
  rintro _ ⟨k, x, m, rfl⟩
  exact ⟨_, ⟨x, ⟨m.1, l _ k, m.2⟩, rfl⟩, rfl⟩

theorem isClosed_radii (u) : IsClosed {r | u ∈ ball c r} := by
  refine isClosed_of_closure_subset fun r m => ?_
  have : Nonempty (Ioi r) := nonempty_Ioi_subtype
  have cl (s : Ioi r) : IsClosed {y : Fin n → 𝔸f | vec (WithLp.toLp 2 u) y ∈ c.fwd.stab s} := (c.isClosed_stab s).preimage (by fun_prop)
  have cp (s) := (isCompact_lattice (ι := Fin n) (q := 1)).inter_right (cl s)
  obtain ⟨y, k⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun s : Ioi r => ↑(lattice (Fin n) 1) ∩ {y : Fin n → 𝔸f | vec (WithLp.toLp 2 u) y ∈ c.fwd.stab s})
    (Monotone.directed_ge fun a b (l : a ≤ b) => fun _ m => ⟨m.1, c.stab_mono (a := a.1) l m.2⟩) (fun s : Ioi r => by
      obtain ⟨t, l, x, k, rfl⟩ := mem_closure_iff.1 m _ isOpen_Iio s.2
      exact ⟨finite x, k.2, c.stab_mono (le_of_lt l) k.1⟩) cp fun s => (cp s).isClosed
  rw [mem_iInter] at k
  exact ⟨vec (WithLp.toLp 2 u) y, ⟨c.mem_stab_of_forall_gt fun a l => (k ⟨a, l⟩).2, (k (Classical.arbitrary _)).1⟩, rfl⟩

theorem exists_dot (l : s + s' < 0) (m : u ∈ ball c s) (k : w ∈ ball c.mirror s') : ∃ m : ℤ, m = w ⬝ᵥ u := by
  rw [mem_ball] at m k
  obtain ⟨x, m, rfl⟩ := m
  obtain ⟨y, k, rfl⟩ := k
  have := orthogonal (by linarith) m.1 k.1
  rwa [psi_of_mem (by simpa [𝔸.dotProduct_eq] using dotProduct_mem k.2 m.2), 𝔸.fourierChar_eq_one, re_dot] at this

theorem mem_mirror_stab (z : c.z = 0) (R : c.Atomic r) (o : ∀ u ∈ ball c r, w ⬝ᵥ u = 0) : vec (WithLp.toLp 2 w) 0 ∈ c.mirror.fwd.stab (-r) := by
  intro a b l
  rw [(c.mirror.isTransform a b).map_add_iff]
  have e := ae_early z (R.time_mem 1)
  rw [R.radius_time 1, R.group_time 1] at e
  refine (e.filter_mono (ae_mono (c.fwd.green_le_early (by linarith)))).mono fun x m => ?_
  obtain ⟨N, z, k⟩ := exists_nsmul_mem m
  have k : w ⬝ᵥ re x = 0 := by simpa only [dotProduct_smul, smul_eq_zero, z, false_or] using o _ k
  rw [show x ⬝ᵥ vec (WithLp.toLp 2 w) 0 = 0 from Prod.ext (by rwa [re_dot, dotProduct_comm]) (by simp [𝔸.dotProduct_eq]), AddChar.map_zero_eq_one]

abbrev move (c : Chain n) (g : GL (Fin n) ℝ) : Chain n := (join g 1)⁻¹ • c

def dual (g : GL (Fin n) ℝ) : GL (Fin n) ℝ := ⟨g⁻¹.1ᵀ, g.1ᵀ, by rw [← transpose_mul, g.mul_inv, transpose_one], by rw [← transpose_mul, g.inv_mul, transpose_one]⟩

@[simp] theorem dual_dual : dual (dual g) = g := rfl

theorem join_eq : join g 1 = joinGL g 1 := by simp [Chain.join]

theorem join_mul : join (g * h) 1 = join g 1 * join h 1 := by simp [join_eq, joinGL_mul]

theorem join_inv : (join g 1)⁻¹ = join g⁻¹ 1 := by simp [join_eq, joinGL_inv]

theorem join_dual : dualGL (join g 1) = join (dual g) 1 := by
  rw [join_eq, join_eq]
  exact Units.ext (Matrix.ext fun a b => Prod.ext rfl (congrFun₂ transpose_one a b))

theorem absDet_join : absDet (join g 1) = |g.1.det| := by rw [join_eq, absDet_joinGL _ (one_mem _)]

theorem move_move : move (move c g) h = move c (g * h) := by simp only [move, join_mul, _root_.mul_inv_rev, mul_smul]

theorem join_apply : (join g 1).1 *ᵥ x = vec (WithLp.toLp 2 (g.1 *ᵥ re x)) (finite x) := by
  rw [join_eq, joinGL_mulVec, Units.val_one, one_mulVec]; rfl

theorem ball_of_stab {c' : Chain n} (e : ∀ x, x ∈ c'.fwd.stab r ↔ (join g 1).1 *ᵥ x ∈ c.fwd.stab r) : u ∈ ball c' r ↔ g.1 *ᵥ u ∈ ball c r := by
  simp only [mem_ball, e, join_apply]
  exact ⟨fun ⟨x, m, e⟩ => ⟨_, ⟨m.1, m.2⟩, e ▸ rfl⟩, fun ⟨x, m, e⟩ => ⟨vec (WithLp.toLp 2 u) (finite x), ⟨show vec (WithLp.toLp 2 (g.1 *ᵥ u)) _ ∈ _ from e ▸ m.1, m.2⟩, rfl⟩⟩

theorem mirror_stab (g : GL (Fin n) 𝔸) : (g • c).mirror.fwd.stab r = (dualGL g • c.mirror).fwd.stab r := by
  ext x
  refine forall₃_congr fun a b _ => ?_
  have p := (ENNReal.ofReal_pos.2 (absDet_pos g⁻¹)).ne'
  simp only [mirror_green, Measure.ext_iff]
  exact forall₂_congr fun S m => by
    simp only [Measure.map_apply (measurable_const_add x) m, Measure.smul_apply, smul_eq_mul, ENNReal.mul_right_inj p ENNReal.ofReal_ne_top]

theorem move_mirror_stab : (move c g).mirror.fwd.stab r = (move c.mirror (dual g)).fwd.stab r := by rw [mirror_stab, map_inv, join_dual]

theorem ball_move : u ∈ ball (move c g) r ↔ g.1 *ᵥ u ∈ ball c r := ball_of_stab fun _ => mem_stab_inv

theorem ball_move_mirror : u ∈ ball (move c g).mirror r ↔ (dual g).1 *ᵥ u ∈ ball c.mirror r :=
  ball_of_stab fun _ => by rw [move_mirror_stab, mem_stab_inv]

@[simp] theorem atomic_smul_mirror (g : GL (Fin n) 𝔸) : (g • c).mirror.Atomic r ↔ c.mirror.Atomic r := by
  rw [Atomic, mirror_stab, ← Atomic, atomic_smul]

theorem mirror_anomaly (g : GL (Fin n) 𝔸) {q : ℚ} (z : q ≠ 0) : (g⁻¹ • c).mirror.anomaly q = absDet g * c.mirror.anomaly q := by
  have i : ∫ x, Test.mirror (origin n) x = 1 := by simp
  have o : Test.mirror (origin n) 0 = 0 := by simp [integral_origin c.dim_ne_zero]
  have e : g • shrink q (Test.mirror (origin n)) = shrink q (g • Test.mirror (origin n)) := by
    ext x; exact (shrink_apply z _ _).trans ((congrArg _ (mulVec_smul g⁻¹.1 q x).symm).trans (shrink_apply z (g • Test.mirror (origin n)) x).symm)
  have a := c.smul_G g⁻¹ (shrink q (Test.mirror (origin n)))
  rw [integral_shrink z] at a
  simp only [inv_inv, e, G_shrink _ z, shrink_apply z, smul_zero, act_zero, integral_act, i, o, G_mirror_origin] at a
  linarith

@[simp] theorem mirror_sharp (g : GL (Fin n) 𝔸) : (g⁻¹ • c).mirror.z = 0 ↔ c.mirror.z = 0 := by
  simp [Chain.z, mirror_anomaly g two_ne_zero, mul_nonneg_iff_of_pos_left (absDet_pos g)]

theorem mirror_fibreWeight (g : GL (Fin n) 𝔸) {N : ℕ} (z : N ≠ 0) : (g⁻¹ • c).mirror.zp N = 0 ↔ c.mirror.zp N = 0 := by
  simp [Chain.zp, mirror_anomaly g (Nat.cast_ne_zero.2 z), ← not_lt, mul_pos_iff_of_pos_left (absDet_pos g)]

structure At (c : Chain n) (g : GL (Fin n) ℝ) (r : ℝ) : Prop where
  sharp : c.z = 0
  atomic : c.Atomic r
  eq : ball c r = lat g.1

theorem ball_move_eq {c' : Chain n} (e : ∀ u, u ∈ ball c' r ↔ g.1 *ᵥ u ∈ ball c r) : ball c' r = lat 1 ↔ ball c r = lat g.1 := by
  have i := mulVec_injective_of_isUnit g.isUnit
  simp only [SetLike.ext_iff, e, mem_lat, one_mulVec]
  conv_rhs => rw [(mulVec_surjective_iff_isUnit.2 g.isUnit).forall]
  simp only [i.eq_iff]

theorem mem_stay (R : c.Atomic r) : c.time 1 r ∈ stay c (grid n) ↔ ball c r = lat 1 := by
  refine (and_iff_right (R.time_mem 1)).trans ?_
  rw [SetLike.ext_iff, SetLike.ext_iff, (WithLp.toLp_surjective 2).forall]
  simp only [mem_points R, mem_lat, one_mulVec]
  exact forall_congr' fun u => iff_congr .rfl (exists_congr fun v => (WithLp.toLp_injective 2).eq_iff)

theorem stays_iff : Stays c ↔ ∃ r, At c 1 r := by
  refine ⟨fun ⟨z, t, m⟩ => ?_, fun ⟨r, a⟩ => ⟨a.sharp, _, (mem_stay a.atomic).2 a.eq⟩⟩
  obtain ⟨r, R, rfl⟩ := c.exists_time m.1
  exact ⟨r, z, R, (mem_stay R).1 m⟩

theorem at_move : At (move c g) 1 r ↔ At c g r :=
  have e := ball_move_eq (c := c) (g := g) (r := r) fun _ => ball_move
  ⟨fun a => ⟨by simpa using a.sharp, atomic_smul.1 a.atomic, e.1 a.eq⟩, fun a => ⟨by simpa using a.sharp, atomic_smul.2 a.atomic, e.2 a.eq⟩⟩

theorem stays_move : Stays (move c g) ↔ ∃ r, At c g r := by simp only [stays_iff, at_move]

theorem At.stays (a : At c g r) : Stays (move c g) := stays_move.2 ⟨r, a⟩

theorem stays_dual (s : Stays (move c g)) : Stays (move c.mirror (dual g)) := by
  obtain ⟨r, a⟩ := stays_iff.1 s.mirror
  refine At.stays (r := r) ⟨?_, (atomic_smul_mirror _).1 a.atomic, (ball_move_eq fun _ => ball_move_mirror).1 a.eq⟩
  exact (mirror_sharp _).1 a.sharp

def Overlaps (c : Chain n) : Prop := ∃ r, c.Atomic r ∧ c.mirror.Atomic (-r)

theorem Overlaps.mirror : Overlaps c → Overlaps c.mirror | ⟨r, a, b⟩ => ⟨-r, b, by simpa⟩

theorem overlaps_of_stays (s : Stays (move c g)) : Overlaps c := by
  obtain ⟨t, m⟩ := exists_between s.start_lt
  obtain ⟨r, R, rfl⟩ := (move c g).exists_time (s.mem_times m.2)
  exact ⟨r, atomic_smul.1 R, (atomic_smul_mirror _).1 (s.flip_time R m).1⟩

theorem overlaps_of_span (z : c.z = 0) (R : c.Atomic r) (f : realSpan (c.fwd.stab r) = ⊤) : Overlaps c :=
  let ⟨s, l, S⟩ := R.exists_gt
  ⟨s, S, (Inner.mirror (c := c) ⟨S, r, l, (c.full_of_sharp (.sym 1) z R).2 f⟩).1.1⟩

open Entry in
theorem exists_atom_le : ∃ κ > 0, ∀ (c : Chain n) (g : GL (Fin n) ℝ) (a b), c.z = 0 → c.Atomic b → (∀ u, ‖u‖ < 1 → g.1 *ᵥ u ∈ ball c b → u = 0) →
    κ * |g.1.det| * (c.mirror.fwd.green (-b) (-a)).real (fibre 0) ≤ (c.fwd.green a b).real (fibre 0) := by
  obtain ⟨f, hf⟩ := Entry.exists_bump (Euc (Fin n))
  refine ⟨_, hf.integral_pos, fun c g a b z R k => ?_⟩
  have e := ae_early z (R.time_mem 1)
  rw [R.radius_time 1, R.group_time 1] at e
  have fin (c : Chain n) (a b) (C : ℝ) : Integrable ((fibre 0).indicator fun _ => C) (c.fwd.green a b) :=
    (integrable_indicator_iff (measurableSet_fibre _)).2 (integrableOn_const (box_eq (n := n) ▸ (isCompact_box _ _).measure_ne_top))
  calc _ = ∫ x, (fibre 0).indicator (fun _ => (∫ u, f u) * |g.1.det|) x ∂c.mirror.fwd.green (-b) (-a) := by
        rw [integral_indicator_const _ (measurableSet_fibre _), smul_eq_mul, mul_comm]
    _ ≤ ∫ x, Test.mirror (join g 1 • bump f 1 0) x ∂c.mirror.fwd.green (-b) (-a) := integral_mono (fin ..) (Radii.integrable ..) fun x => by
        simp only [mirror_act_apply, absDet_join, mirror_cell hf.even]
        by_cases m : x ∈ fibre 0
        · have q : (join g 1).1ᵀ *ᵥ x = x := by
            rw [show (join g 1).1ᵀ = (dualGL (join g 1))⁻¹.1 from rfl, join_dual, join_inv, join_apply, re_eq_zero.2 m.1]
            exact ext_parts (by simp [m.1]) rfl
          simp [m, q, m.1, m.2, cosine, mul_comm]
        · rw [indicator_of_notMem m]
          exact mul_nonneg (abs_nonneg _) (mul_nonneg (by simp) (by split_ifs; exacts [hf.definite _, le_rfl]))
    _ = _ := (c.isTransform a b).eq' _
    _ ≤ ∫ x, (fibre 0).indicator (fun _ => (1 : ℝ)) x ∂c.fwd.green a b := integral_mono_ae (Radii.integrable ..) (fin ..) <|
      (e.filter_mono (ae_mono (c.fwd.green_le_early le_rfl))).mono fun x m => by
        have l := hf.lives 1 0
        change bump f 1 0 ((join g 1)⁻¹.1 *ᵥ x) ≤ _
        by_cases o : bump f 1 0 ((join g 1)⁻¹.1 *ᵥ x) = 0
        · exact o.trans_le (indicator_nonneg (by simp) _)
        rw [join_inv, join_apply] at o ⊢
        have i : finite x ∈ lattice (Fin n) 1 := by simpa using l.mem o
        rw [bump_of_mem (l.mem o), real_vec, map_zero, sub_zero] at o
        have q : g.1 *ᵥ g⁻¹.1 *ᵥ re x = re x := by rw [mulVec_mulVec, g.mul_inv, one_mulVec]
        have := k (g⁻¹.1 *ᵥ re x) ((pi_norm_lt_iff one_pos).2 fun a => (PiLp.norm_apply_le (WithLp.toLp 2 (g⁻¹.1 *ᵥ re x)) a).trans_lt (not_le.1 (mt hf.support o)))
          (q.symm ▸ mem_ball.2 ⟨x, ⟨m, i⟩, rfl⟩)
        rw [this, mulVec_zero] at q
        rw [indicator_of_mem (show x ∈ fibre 0 from ⟨re_eq_zero.1 q.symm, i⟩)]
        exact le_of_abs_le (l.abs_le _)
    _ = _ := by rw [integral_indicator_const _ (measurableSet_fibre _), smul_eq_mul, mul_one]

theorem exists_long (a : Fin n) {δ : ℝ} (p : 0 < δ) : ∃ R, ∀ (c : Chain n) s s', c.z = 0 → c.mirror.z = 0 → c.Atomic s → c.mirror.Atomic s' →
    (∀ u ∈ ball c s, ‖u‖ ≤ R → (∀ b ≠ a, |u b| < δ) → u = 0) → (∀ u ∈ ball c.mirror s', ‖u‖ < δ → u = 0) → s + s' ≤ 0 := by
  obtain ⟨κ, k, le⟩ := exists_atom_le (n := n)
  obtain ⟨R, one, big⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((tendsto_id.const_mul_atTop (show 0 < κ * δ ^ n * κ * δ ^ n by positivity)).eventually_gt_atTop 1)).exists
  refine ⟨δ * R, fun c s s' z z' S S' long short => not_lt.1 fun l => ?_⟩
  have d : (δ • diagonal (Function.update (1 : Fin n → ℝ) a R)).det = δ ^ n * R := by simp [Finset.prod_update_of_mem]
  have d' : (δ • 1 : Matrix (Fin n) (Fin n) ℝ).det = δ ^ n := by simp
  have A := le c (.mkOfDetNeZero _ (d.trans_ne (by positivity))) (-s') s z S fun u l m => by
    have l (b) : |u b| < 1 := (norm_le_pi_norm u b).trans_lt l
    refine eq_zero_of_mulVec_eq_zero (d.trans_ne (by positivity)) (long _ m ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_) fun b e => by simpa [smul_mulVec, mulVec_diagonal, e, abs_of_pos p, p] using l b)
    rw [smul_mulVec, Pi.smul_apply, norm_smul, Real.norm_of_nonneg p.le]
    gcongr
    obtain rfl | e := eq_or_ne b a
    · simpa [mulVec_diagonal, abs_of_nonneg (zero_le_one.trans one)] using mul_le_of_le_one_right (zero_le_one.trans one) (l b).le
    · simpa [mulVec_diagonal, e] using (l b).le.trans one
  have A' := le c.mirror (.mkOfDetNeZero _ (d'.trans_ne (by positivity))) (-s) s' z' S' fun u l m =>
    eq_zero_of_mulVec_eq_zero (d'.trans_ne (by positivity)) (short _ m (by simpa [smul_mulVec, norm_smul, abs_of_pos p, p] using l))
  simp only [GeneralLinearGroup.val_mkOfDetNeZero, d, d', neg_neg, mirror_mirror, abs_mul, abs_of_pos (pow_pos p n), abs_of_nonneg (zero_le_one.trans one), id] at A A' big
  have pos : 0 < (c.fwd.green (-s') s).real (fibre 0) := by
    have l : -s' < s := by linarith
    have := (c.timed 1).mono (S.mono l.le) S l
    rw [measureReal_def, green_fibre z S l.le, ENNReal.toReal_ofReal] <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left A' (show 0 ≤ κ * (δ ^ n * R) by positivity), mul_lt_mul_of_pos_right big pos]

end
end FormsAsCovers.Graph.Horoball
