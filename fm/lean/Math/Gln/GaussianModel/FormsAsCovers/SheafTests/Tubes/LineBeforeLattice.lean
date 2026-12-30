import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.CornerPeriod

noncomputable section
namespace FormsAsCovers.Tube
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory
open Matrix hiding vec diag
variable {n N : ℕ} {c c' : Chain n} {a b r t z z' : ℝ} {x y : Fin n → 𝔸} {g h : GL (Fin n) 𝔸} {A : Matrix (Fin n) (Fin n) ℤ} {φ : Test (Fin n) ℝ}

theorem exists_hour_le (g : GL (Fin n) 𝔸) : ∃ K > 0, ∀ {c : Chain n} {a b}, c.z = 0 → c.Atomic b → a ≤ b →
    hour c g b - hour c g a ≤ K * (c.time 1 b - c.time 1 a) := by
  obtain ⟨D, k, o⟩ := ((eventually_subset_lattice ((isCompact_lattice (q := 1)).image (f := (g.1.map Prod.snd *ᵥ ·)) (by fun_prop))).and
    divisible_ne_zero).exists
  have : NeZero D := ⟨o⟩
  refine ⟨Fintype.card ((Window.of D 1).Cell n), by positivity, fun {c a b} s B l => ?_⟩
  rw [(latticeParameter_adelicLattice s g).sub B l, (latticeParameter_box_zero s 1).sub B l, ← nsmul_eq_mul, measureReal_def, measureReal_def, ← ENNReal.toReal_nsmul]
  refine ENNReal.toReal_mono (by rw [nsmul_eq_mul, box_eq, green_fibre s B l]; finiteness) ?_
  refine le_trans (measure_mono fun x ⟨e, m⟩ => ?_) ((measure_iUnion_fintype_le _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => (c.beginsSharp s).above_le (N := .of D 1) B (0, i)))
  obtain ⟨i, m⟩ := (Window.exists_inCell (N := .of D 1)).2 (k (finite x) ⟨_, mem_window_iff_mem_lattice.1 m, (finite_mulVec ..).symm.trans (by rw [mulVec_inv])⟩)
  exact mem_iUnion.2 ⟨i, e, m⟩

theorem exists_le_hour (g : GL (Fin n) 𝔸) : ∃ K > 0, ∀ {c : Chain n} {a b}, c.z = 0 → c.Atomic b → a ≤ b →
    c.time 1 b - c.time 1 a ≤ K * (hour c g b - hour c g a) := by
  obtain ⟨K, p, k⟩ := exists_hour_le g⁻¹
  exact ⟨K, p, fun {c a b} s B l => by simpa [hour] using k (c := g⁻¹ • c) (by simpa) (atomic_smul.2 B) l⟩

variable (n) in
theorem exists_le_flip : ∃ K > 0, ∀ {c : Chain n} {a b}, Stays c → c.Atomic b → a ≤ b → start c < c.time 1 a →
    c.time 1 b - c.time 1 a ≤ K * (c.mirror.time 1 (-a) - c.mirror.time 1 (-b)) := by
  obtain ⟨φ, k, o, p, -⟩ := Flip.exists_narrow n 1 (one_pos (α := ℝ))
  have S : Summable fun v => ‖Test.mirror φ (diag v)‖ := (hasSum_diag (φ.level_mirror_dvd.trans k)).summable.norm
  refine ⟨max 1 (∑' v, ‖Test.mirror φ (diag v)‖), by positivity, fun {c a b} s B l i => ?_⟩
  have A := s.atomic_mirror (B.mono l) i
  have lt : c.mirror.time 1 (-a) < stop c.mirror := by
    obtain ⟨t, i, j⟩ := exists_between (lt_min i s.start_lt)
    obtain ⟨r, R, rfl⟩ := c.exists_time (s.mem_times (lt_min_iff.1 j).2)
    obtain ⟨R', -, f⟩ := s.flip_time R ⟨i, (lt_min_iff.1 j).2⟩
    linarith [(time_lt s.mirror.sharp A R').2 (neg_lt_neg ((time_lt s.sharp R (B.mono l)).1 (lt_min_iff.1 j).1))]
  rw [(latticeParameter_box_zero s.sharp 1).sub B l, (latticeParameter_box_zero s.mirror.sharp 1).sub A (neg_le_neg l), box_eq]
  calc _ = ∫ x in fibre 0, φ x ∂c.fwd.green a b := by
          rw [← map_zero ι, setIntegral_congr_fun (measurableSet_fibre _) fun _ => apply_fibre k]; simp [o]
    _ ≤ ∫ x, φ x ∂c.fwd.green a b := setIntegral_le_integral (c.fwd.integrable ..) (.of_forall p)
    _ = ∫ x, Test.mirror φ x ∂c.mirror.fwd.green (-b) (-a) := by rw [c.mirror.dual, neg_neg, neg_neg]; rfl
    _ ≤ _ := le_trans (hasSum_le (fun v => ?_) (hasSum_fibres (s.mirror.points_le lt) (A.group_time 1 ▸ (c.mirror.beginsSharp s.mirror.sharp).ae_mem A _)
      (φ.level_mirror_dvd.trans k) (c.mirror.fwd.integrable ..)) (S.hasSum.mul_right _)) (mul_le_mul_of_nonneg_right (le_max_right ..) measureReal_nonneg)
  refine (mul_comm ..).trans_le (mul_le_mul (le_abs_self _) (ENNReal.toReal_mono ?_ (green_fibre_le s.mirror.sharp A)) measureReal_nonneg (norm_nonneg _))
  simp [green_fibre s.mirror.sharp A (neg_le_neg l)]

theorem IsInt.exists_early (i : IsInt g A) : ∃ K > 0, ∀ {c : Chain n} {z z'}, Fixes c g z z' → Stays c → K * z' < z →
    ∃ x ∈ c.group 1 (start c - z / K), 𝔸.real x = 0 ∧ finite x ∉ lattice (Fin n) 1 := by
  obtain ⟨K, p, k⟩ := exists_le_hour g
  obtain ⟨L, q, l⟩ := exists_le_flip n
  refine ⟨K + K * K * L, by positivity, fun {c z z'} f s big => ?_⟩
  by_contra! no
  have z'0 := f.nonneg'
  have pos : 0 < z := lt_of_le_of_lt (by positivity) big
  obtain ⟨r₁, R₁, e⟩ := c.exists_time (s.mem_times ((sub_lt_self _ (by positivity : 0 < z / (K + K * K * L))).trans s.start_lt))
  obtain ⟨r₀, m₀⟩ := exists_match f.same.symm R₁
  replace m₀ := m₀.symm
  have R₀ := m₀.atomic'.1 R₁
  obtain ⟨r₂, m₁⟩ := f.exists_next R₁
  have R₂ := m₁.atomic'.2 R₁
  obtain ⟨r₃, m₂⟩ := f.exists_next R₂
  have R₃ := m₂.atomic'.2 R₂
  have t₀ := Inside.hour (fun x m o _ => no _ (by rwa [← e, R₁.group_time 1, m₀.mem, mulVec_inv]) (real_eq_zero.2 o)) i s.sharp R₀
  have t₁ := f.time_next m₀ R₀
  have t₂ := f.time_next m₁ R₁
  have t₃ := f.time_next m₂ R₂
  have p₁ : z ≤ K * (c.time 1 r₂ - c.time 1 r₁) := by
    convert k s.sharp R₁ ((time_lt s.sharp R₀ R₁).1 (by linarith)).le using 2 <;> linarith
  have q₁ := pos_of_mul_pos_right (pos.trans_le p₁) p.le
  have p₂ : c.time 1 r₂ - c.time 1 r₁ ≤ K * (c.time 1 r₃ - c.time 1 r₂) := by
    convert k s.sharp R₂ ((time_lt s.sharp R₁ R₂).1 (sub_pos.1 q₁)).le using 2; linarith
  have q₂ := pos_of_mul_pos_right (q₁.trans_le p₂) p.le
  have late : start c < c.time 1 r₂ := by
    linarith [(div_le_iff₀' p).2 p₁, div_lt_div_of_pos_left pos p (lt_add_of_pos_right K (by positivity : 0 < K * K * L))]
  have p₃ := l s R₃ ((time_lt s.sharp R₂ R₃).1 (sub_pos.1 q₂)).le late
  have p₄ := sub_le_iff_le_add'.2 (f.mirror.time_le i.transpose s.mirror.sharp (f.next_mirror m₂) (s.atomic_mirror R₃ (by linarith)))
  grw [p₂, p₃, p₄] at p₁
  nlinarith

theorem G_translate (s : c.z = 0) (T : t ∈ c.times 1) (l : φ.level ∣ 1) (d : ∀ u ∈ points c t, u ≠ 0 → φ (vec u 0) = 0) (m : y ∈ c.group 1 t) (e : x - y ∈ fibre 0)
    (first : ∀ a < t, ∀ y ∈ c.group 1 a, φ (y - x) = 0) : c.G (φ - Test.translate x φ) = φ 0 * t := by
  obtain ⟨r, R, rfl⟩ := c.exists_time T
  have k : Test.translate x φ = Test.translate y φ := Test.ext fun u =>
    ((fits l).periodic (by have := e.1; simp_all [sub_eq_zero]) (by simpa using e.2)).symm
  have o : c.upto r (Test.translate x φ) = 0 := tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[<] r) (c.continuous_upto _).continuousWithinAt tendsto_const_nhds <|
    eventually_nhdsWithin_of_forall fun a (i : a < r) => by
      have A := R.mono i.le
      have f := first _ ((time_lt s A R).2 i)
      exact (c.upto_of_zero (f 0 (zero_mem _)) a).trans (integral_eq_zero_of_ae (A.radius_time 1 ▸ (ae_early s (A.time_mem 1)).mono f))
  have p := c.mem_stab_iff_upto.1 (R.group_time 1 ▸ m) φ
  rw [← before_narrow s T l d, c.before_eq_upto 1 T, R.radius_time 1]
  simp only [← k, map_sub] at p ⊢
  linarith

theorem exists_narrow (s : c.z = 0) (R : c.Atomic r) : ∃ φ : Test (Fin n) ℝ, φ.level ∣ 1 ∧ φ 0 = 1 ∧
    ∀ {c' : Chain n} {a}, c'.z = 0 → c'.Atomic a → points c' (c'.time 1 a) ≤ points c (c.time 1 r) → c'.upto a φ = c'.time 1 a := by
  obtain ⟨ε, p, e⟩ := ((((c.finite_atoms (.sym 1) s (R.time_mem 1) 1).image Prod.fst).inter_of_left {0}ᶜ).eventually_all.2
    (fun u m => eventually_lt_nhds (norm_pos_iff.2 m.2)) |>.and (eventually_le_nhds one_pos)).exists_gt
  obtain ⟨φ, l, o, -, k⟩ := Flip.exists_narrow n 1 p
  refine ⟨φ, l, o, fun {c' a} s A i => ?_⟩
  have := before_narrow s (A.time_mem 1) l fun u m z => by_contra fun f =>
    (e.1 u ⟨⟨(u, 0), ⟨mem_atoms.2 (i m), (k _ f).1.trans e.2⟩, rfl⟩, z⟩).not_ge (k _ f).1
  rwa [c'.before_eq_upto 1 (A.time_mem 1), A.radius_time 1, o, one_mul] at this

theorem mirror_upto (φ) : (g⁻¹ • c).mirror.upto b φ - (g⁻¹ • c).mirror.upto a φ =
    absDet g * (c.mirror.upto b (dualGL g • φ) - c.mirror.upto a (dualGL g • φ)) := by
  have e (c : Chain n) (r φ) := eq_sub_of_add_eq (c.mirror.upto_add_mirror r φ)
  simp only [mirror_mirror] at e
  simp only [e, upto_smul, Test.mirror_act, map_smul, dualGL_dualGL, absDet_dualGL, inv_inv, smul_eq_mul]
  field_simp [(absDet_pos g).ne']; ring

structure Widens (c : Chain n) (g : GL (Fin n) 𝔸) (r : ℝ) : Prop where
  sharp : c.z = 0
  atomic : c.Atomic r
  real_eq : realGL g = 1
  le : win 1 ≤ win g
  ge : ∀ y ∈ win g, ∃ x ∈ c.fwd.stab r, real x = 0 ∧ y - x ∈ win 1

theorem real_of_one (e : realGL g = 1) (x) : real (g.1 *ᵥ x) = real x := by rw [← joinGL_parts g, joinGL_mulVec, e]; simp

namespace Widens
variable (w : Widens c g r)
include w

theorem points (A : c.Atomic a) (l : r ≤ a) : points (g⁻¹ • c) ((g⁻¹ • c).time 1 a) = points c (c.time 1 a) := by
  simp only [Tube.points, A.group_time 1, (atomic_smul.2 A).group_time 1, mem_stab_inv]
  refine le_antisymm (fun u ⟨x, m, e, i⟩ => ?_) fun u ⟨x, m, e, i⟩ =>
    ⟨g⁻¹.1 *ᵥ x, by rwa [mulVec_inv], by rwa [real_of_one (by simp [w.real_eq])], w.le (mem_adelicLattice_one_iff.2 i)⟩
  obtain ⟨y, k, o, j⟩ := w.ge _ (mulVec_mem_adelicLattice_iff.2 i)
  exact ⟨_, sub_mem m (c.stab_mono l k), by simp [real_of_one w.real_eq, e, o], mem_adelicLattice_one_iff.1 j⟩

theorem dual (m : x ∈ perp (c.fwd.stab r)) : x ∈ win (dualGL g) ↔ finite x ∈ lattice (Fin n) 1 := by
  have e (g : GL (Fin n) 𝔸) : x ∈ win (dualGL g) ↔ ∀ y ∈ win g, real y = 0 → psi (x ⬝ᵥ y) = 1 := by
    have k (y) : (dualGL g)⁻¹.1 *ᵥ x ⬝ᵥ y = x ⬝ᵥ g.1 *ᵥ y := by rw [← map_inv, val_dualGL, inv_inv, mulVec_transpose, dotProduct_mulVec]
    refine ⟨fun i y j o => ?_, fun i => mem_window_iff_mem_lattice.2 (inv_one (G := ℚ) ▸ (mem_lattice_inv one_ne_zero).2 fun y j => ?_)⟩
    · rw [← mulVec_inv g y, ← k, psi_integral (mem_window_iff_mem_lattice.1 i) (mem_window_iff_mem_lattice.1 j), real_eq_zero.2 o]; simp
    · have := i _ (mulVec_mem_adelicLattice_iff (x := vec 0 y) |>.2 j) (real_eq_zero.2 rfl)
      rw [← k, psi_dotProduct] at this; simpa using this
  rw [← mem_adelicLattice_one_iff, ← map_one dualGL, e, e]
  refine ⟨fun i y j => i y (w.le j), fun i y j o => ?_⟩
  obtain ⟨u, k, p, j⟩ := w.ge y j
  simpa [AddChar.map_sub_eq_div, m u k] using i _ j (by simp [o, p])

theorem upto_mirror (k : φ.level ∣ 1) (l : a ≤ b) (i : b ≤ -r) :
    (g⁻¹ • c).mirror.upto b φ - (g⁻¹ • c).mirror.upto a φ = absDet g * (c.mirror.upto b φ - c.mirror.upto a φ) := by
  rw [mirror_upto, upto_sub _ l, upto_sub _ l]
  refine congrArg _ (integral_congr_ae (mem_of_superset Measure.support_mem_ae fun x m => ?_))
  have e := w.dual (c.support_subset_perp i m)
  by_cases o : finite x ∈ lattice (Fin n) 1
  · exact (fits k).periodic (real_of_one (by rw [← map_inv, Units.ext_iff]; exact (congrArg (·.1ᵀ) w.real_eq).trans transpose_one) _)
      (by rw [Nat.cast_one]; exact sub_mem (mem_window_iff_mem_lattice.1 (e.2 o)) o)
  · have z {x} (o : finite x ∉ lattice (Fin n) 1) : φ x = 0 := by_contra fun p => o (by simpa using (fits k).support p)
    exact (z (mt e.1 o)).trans (z o).symm

theorem time (A : c.Atomic a) (l : r ≤ a) : (g⁻¹ • c).time 1 a - (g⁻¹ • c).time 1 r = absDet g * (c.time 1 a - c.time 1 r) := by
  obtain ⟨φ, k, -, t⟩ := exists_narrow w.sharp A
  have s : (g⁻¹ • c).z = 0 := by simp [w.sharp]
  have i := points_mono c (((c.beginsSharp w.sharp).timed 1).mono.monotoneOn w.atomic A l)
  rw [← t w.sharp A le_rfl, ← t w.sharp w.atomic i, ← t s (atomic_smul.2 A) (w.points A l).le,
    ← t s (atomic_smul.2 w.atomic) ((w.points w.atomic le_rfl).trans_le i)]
  simpa [eq_sub_of_add_eq' (upto_add_mirror ..)] using w.upto_mirror (φ.level_mirror_dvd.trans k) (neg_le_neg l) le_rfl

theorem mirror_points (A : c.mirror.Atomic a) (l : a < -r) :
    (g⁻¹ • c).mirror.Atomic a ∧ Tube.points (g⁻¹ • c).mirror ((g⁻¹ • c).mirror.time 1 a) = Tube.points c.mirror (c.mirror.time 1 a) := by
  have A' : (g⁻¹ • c).mirror.Atomic a := by rw [Atomic, mirror_stab]; exact atomic_smul.2 A
  have e : realGL (dualGL g)⁻¹ = 1 := by rw [← map_inv, Units.ext_iff]; exact (congrArg (·.1ᵀ) w.real_eq).trans transpose_one
  simp only [Tube.points, A.group_time 1, A'.group_time 1, mirror_stab, map_inv, mem_stab_inv]
  have d {x} (m : x ∈ c.mirror.fwd.stab a) := w.dual fun _ k => orthogonal l k m
  exact ⟨A', le_antisymm (fun u ⟨x, m, o, i⟩ => ⟨_, m, by rwa [real_of_one (by simpa using e)], (d m).1 (mulVec_mem_adelicLattice_iff.2 i)⟩)
    fun u ⟨x, m, o, i⟩ => ⟨(dualGL g)⁻¹.1 *ᵥ x, by rwa [mulVec_inv], by rwa [real_of_one e], (d m).2 i⟩⟩

theorem mirror_time (s : c.mirror.z = 0) (s' : (g⁻¹ • c).mirror.z = 0) (B : c.mirror.Atomic b) (l : a ≤ b) (lt : b < -r) :
    (g⁻¹ • c).mirror.time 1 b - (g⁻¹ • c).mirror.time 1 a = absDet g * (c.mirror.time 1 b - c.mirror.time 1 a) := by
  obtain ⟨φ, k, -, t⟩ := exists_narrow s B
  have i := points_mono c.mirror (((c.mirror.beginsSharp s).timed 1).mono.monotoneOn (B.mono l) B l)
  obtain ⟨A', p⟩ := w.mirror_points (B.mono l) (l.trans_lt lt)
  obtain ⟨B', q⟩ := w.mirror_points B lt
  rw [← t s B le_rfl, ← t s (B.mono l) i, ← t s' B' q.le, ← t s' A' (p.trans_le i), w.upto_mirror k l lt.le]

theorem mem_stay (A : c.Atomic a) (l : r ≤ a) : (g⁻¹ • c).time 1 a ∈ stay (g⁻¹ • c) (grid n) ↔ c.time 1 a ∈ stay c (grid n) := by
  simp [stay, w.points A l, A.time_mem, (atomic_smul.2 A).time_mem]

theorem stays_of (s : Stays (g⁻¹ • c)) (l : (g⁻¹ • c).time 1 r < start (g⁻¹ • c)) : Stays c ∧ c.time 1 r < start c := by
  obtain ⟨a, A, e⟩ := exists_time _ s.start_mem.1
  have k := (time_lt s.sharp (atomic_smul.2 w.atomic) A).1 (e ▸ l)
  have s' : Stays c := ⟨w.sharp, _, (w.mem_stay (atomic_smul.1 A) k.le).1 (e ▸ s.start_mem)⟩
  exact ⟨s', by rwa [← not_le, ← s'.grid_le_iff, ← w.points w.atomic le_rfl, s.grid_le_iff, not_le]⟩

theorem stays (s : Stays c) (l : c.time 1 r < start c) : Stays (g⁻¹ • c) ∧ start (g⁻¹ • c) - (g⁻¹ • c).time 1 r = absDet g * (start c - c.time 1 r) ∧
    duration (g⁻¹ • c) = absDet g * duration c ∧
    (∀ v, min (age (g⁻¹ • c) v) (absDet g * (start c - c.time 1 r)) = absDet g * min (age c v) (start c - c.time 1 r)) ∧
    ∀ v, age (g⁻¹ • c).mirror v = absDet g * age c.mirror v := by
  have q := absDet_pos g
  have R := w.atomic
  have z : (g⁻¹ • c).z = 0 := by simp [w.sharp]
  obtain ⟨κ, hκ⟩ : ∃ κ, (g⁻¹ • c).time 1 r = absDet g * c.time 1 r + κ := ⟨_, (add_sub_cancel ..).symm⟩
  let f : ℝ ≃o ℝ := (OrderIso.mulLeft₀ _ q).trans (.addRight κ)
  have hf (t) : f t = absDet g * t + κ := rfl
  have time {a} (A : c.Atomic a) (l : r ≤ a) : (g⁻¹ • c).time 1 a = f (c.time 1 a) := by linarith [w.time A l, hf (c.time 1 a)]
  have rad {t} (k : c.time 1 r ≤ t) (m : t ∈ c.times 1 ∨ f t ∈ (g⁻¹ • c).times 1) : ∃ a, c.Atomic a ∧ r ≤ a ∧ c.time 1 a = t := by
    obtain ⟨a, A, e⟩ | ⟨a, A, e⟩ := m
    · exact ⟨a, A, le_of_not_gt fun i => k.not_gt (e ▸ (time_lt w.sharp A R).2 i), e⟩
    have i := le_of_not_gt fun i => (f.monotone k).not_gt (time R le_rfl ▸ e ▸ (time_lt z A (atomic_smul.2 R)).2 i)
    exact ⟨a, atomic_smul.1 A, i, f.injective (time (atomic_smul.1 A) i ▸ e)⟩
  have iff {t} (k : c.time 1 r ≤ t) : f t ∈ stay (g⁻¹ • c) (grid n) ↔ t ∈ stay c (grid n) := by
    constructor <;> intro m <;> obtain ⟨a, A, i, rfl⟩ := rad k (by simp [m.1])
    exacts [(w.mem_stay A i).1 (time A i ▸ m), time A i ▸ (w.mem_stay A i).2 m]
  have s' : Stays (g⁻¹ • c) := ⟨z, _, (iff l.le).2 s.start_mem⟩
  have pts {t} (k : c.time 1 r ≤ t) (j : t ≤ start c) : Tube.points (g⁻¹ • c) (f t) = Tube.points c t := by
    obtain ⟨a, A, i, rfl⟩ := rad k (.inl (s.mem_times (j.trans_lt s.start_lt)))
    rw [← time A i, w.points A i]
  obtain ⟨α, hα⟩ := f.surjective (start (g⁻¹ • c))
  obtain ⟨β, hβ⟩ := f.surjective (stop (g⁻¹ • c))
  simp only [s.stay_eq, s'.stay_eq, ← hα, ← hβ, mem_Ico, f.le_iff_le, f.lt_iff_lt] at iff
  obtain ⟨rfl, rfl⟩ : α = start c ∧ β = stop c := by
    obtain ⟨i, j⟩ := (iff l.le).2 ⟨le_rfl, s.start_lt⟩
    have k := ((iff (le_max_right α _)).1 ⟨le_max_left .., (max_le i l.le).trans_lt j⟩).1
    exact ⟨i.antisymm ((le_max_iff.1 k).resolve_right l.not_ge), le_antisymm
      (le_of_not_gt fun k => ((iff (l.trans s.start_lt).le).1 ⟨i.trans s.start_lt.le, k⟩).2.false)
      (le_of_not_gt fun k => ((iff (l.trans j).le).2 ⟨j.le, k⟩).2.false)⟩
  refine ⟨s', by rw [← hα, hf, hκ]; ring, by simp only [duration, ← hα, ← hβ, hf]; ring, fun v => ?_, fun v => ?_⟩ <;> obtain rfl | o := eq_or_ne v 0
  · simp [mul_min_of_nonneg _ _ q.le]
  · obtain ⟨γ, hγ⟩ := mul_left_surjective₀ q.ne' (age (g⁻¹ • c) v)
    have e {d} (k : d ≤ start c - c.time 1 r) (j : 0 ≤ d) : d ≤ γ ↔ d ≤ age c v := by
      have := congrArg (ι v ∈ ·) (pts (le_sub_comm.1 k) (sub_le_self _ j))
      simp only [s.mem_points o, s'.mem_points o, ← hα, ← hγ, hf, eq_iff_iff, sub_le_sub_iff_left] at this
      rw [← this, ← mul_le_mul_iff_right₀ q]; constructor <;> intro <;> linarith
    have p : 0 ≤ γ := nonneg_of_mul_nonneg_right ((s'.age_nonneg v).trans hγ.ge) q
    rw [← hγ, ← mul_min_of_nonneg _ _ q.le]
    exact congrArg _ (le_antisymm (le_min ((e inf_le_right (le_min p (sub_pos.2 l).le)).1 inf_le_left) inf_le_right)
      (le_min ((e inf_le_right (le_min (s.age_nonneg v) (sub_pos.2 l).le)).2 inf_le_left) inf_le_right))
  · simp
  obtain ⟨t, m⟩ := nonempty_Ioo.2 s.start_lt
  obtain ⟨b, B, i, rfl⟩ := rad (l.trans m.1).le (.inl (s.mem_times m.2))
  have lt := neg_lt_neg ((time_lt w.sharp R B).1 (l.trans m.1))
  obtain ⟨B₁, f₁, -⟩ := s.flip_time B m
  obtain ⟨B₂, f₂, -⟩ := s'.flip_time (atomic_smul.2 B) (by simpa [time B i, ← hα, ← hβ] using m)
  rw [time B i, ← hβ, hf, hf] at f₂
  have e {a} (k : a ≤ -b) : (g⁻¹ • c).mirror.time 1 a - start (g⁻¹ • c).mirror = absDet g * (c.mirror.time 1 a - start c.mirror) := by
    linear_combination f₂ - absDet g * f₁ - w.mirror_time s.mirror.sharp s'.mirror.sharp B₁ k lt
  have p {a} (k : a ≤ -b) := congrArg (ι v ∈ ·) (w.mirror_points (B₁.mono k) (k.trans_lt lt)).2
  simp only [s.mirror.mem_points o, s'.mirror.mem_points o, eq_iff_iff] at p
  obtain ⟨a₁, A₁, e₁⟩ := exists_time _ (s.mirror.mem_times ((sub_le_self _ (s.mirror.age_nonneg v)).trans_lt s.mirror.start_lt))
  obtain ⟨a₂, A₂, e₂⟩ := exists_time _ (s'.mirror.mem_times ((sub_le_self _ (s'.mirror.age_nonneg v)).trans_lt s'.mirror.start_lt))
  have k₁ := ((time_lt s.mirror.sharp A₁ B₁).1 (by linarith [s.mirror.age_nonneg v, m.2])).le
  have k₂ := ((time_lt s'.mirror.sharp A₂ B₂).1 (by linarith [s'.mirror.age_nonneg v, mul_lt_mul_of_pos_left m.2 q])).le
  linarith [e k₁, e k₂, (p k₁).2 e₁.ge, mul_le_mul_of_nonneg_left ((p k₂).1 e₂.ge) q.le, congrArg (absDet g * ·) e₁]

theorem accurate (s : Stays c) (l : c.time 1 r < start c) (d : ¬c.leg ∣ N) (loc : ∀ x, IsLocal c.leg (finite (g.1 *ᵥ x - x))) :
    Accurate (g⁻¹ • c) N ↔ Accurate c N := by
  obtain ⟨s', e', -⟩ := w.stays s l
  obtain ⟨a, A, e⟩ := c.exists_time s.start_mem.1
  have k := w.time A ((time_lt s.sharp w.atomic A).1 (e ▸ l)).le
  rw [e, ← e', sub_left_inj] at k
  have key {x y} (m : x ∈ (g⁻¹ • c).group 1 (start (g⁻¹ • c))) (m' : y ∈ c.group 1 (start c)) (o : real x = real y)
      (i : finite x ∈ lattice (Fin n) 1) (j : finite y ∈ lattice (Fin n) 1) : finite x - finite y ∈ lattice (Fin n) N := by
    rw [← k, (atomic_smul.2 A).group_time 1, mem_stab_inv, ← A.group_time 1, e] at m
    have := Tendsto.sub (c.isLocal_of_mem_group 1 s.sharp s.start_mem.1 (sub_mem m m') (by simp [real_of_one w.real_eq, o])) (loc x)
    exact IsLocal.mem_lattice (by simpa only [IsLocal, ← smul_sub, map_sub, sub_sub_sub_cancel_left, sub_zero] using this) c.leg_prime (sub_mem i j) d
  refine forall_congr' fun v => ⟨fun ⟨x, m, o, i⟩ => ?_, fun ⟨y, m', o', j⟩ => ?_⟩
  · obtain ⟨y, m', o', j⟩ := s.start_mem.2.ge (ι_mem v)
    exact ⟨y, m', o', by simpa using sub_mem i (key m m' (o.trans o'.symm) (integral_of_sub i) j)⟩
  · obtain ⟨x, m, o, i⟩ := s'.start_mem.2.ge (ι_mem v)
    exact ⟨x, m, o, by simpa using add_mem (key m m' (o.trans o'.symm) i (integral_of_sub j)) j⟩

end Widens
end FormsAsCovers.Tube
