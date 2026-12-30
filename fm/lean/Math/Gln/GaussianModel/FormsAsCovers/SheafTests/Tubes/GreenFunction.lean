import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Basic
import Gln.GaussianModel.AllRanks.TestFunctions.Poisson

noncomputable section
namespace FormsAsCovers.Tube
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory
open Matrix hiding vec diag
variable {n : ℕ} {c : Chain n} {a b t t' : ℝ} {u : Euc (Fin n)} {v w : Fin n → ℤ} {x : Fin n → 𝔸} {φ : Test (Fin n) ℝ}

def fibre (u : Euc (Fin n)) : Set (Fin n → 𝔸) := {x | real x = u ∧ finite x ∈ lattice (Fin n) 1}

theorem measurableSet_fibre (u : Euc (Fin n)) : MeasurableSet (fibre u) :=
  ((isClosed_eq (by fun_prop) continuous_const).inter (isCompact_lattice.isClosed.preimage (f := finite) (by fun_prop))).measurableSet

theorem box_eq : box 0 (1 : ℕ) = fibre (0 : Euc (Fin n)) := by ext; simp [mem_box_zero, fibre]

theorem green_fibre (z : c.z = 0) (B : c.Atomic b) (l : a ≤ b) : c.fwd.green a b (fibre 0) = .ofReal (c.time 1 b - c.time 1 a) := by
  rw [(c.beginsSharp z).time_sub 1 B l, ofReal_measureReal ((c.fwd.finiteOnCompacts a b).1 (isCompact_box ..)).ne, box_eq]

theorem green_fibre_le (z : c.z = 0) (B : c.Atomic b) : c.fwd.green a b (fibre u) ≤ c.fwd.green a b (fibre 0) :=
  box_eq (n := n) ▸ ((c.beginsSharp z).above_le (N := .sym 1) B (u, 0)).trans' (measure_mono fun _ f => ⟨f.1, Window.inCell_zero.2 (by simpa using f.2)⟩)

theorem ae_early (z : c.z = 0) (h : t ∈ c.times 1) : ∀ᵐ x ∂c.fwd.early (c.radius 1 t), x ∈ c.group 1 t := Measure.ae_sum_iff.2 fun k =>
  have l : c.radius 1 t - k ≤ c.radius 1 t := by simp
  ((c.beginsSharp z).ae_mem ((c.atomic_radius h).mono l) _).mono fun _ m => c.group_of_mem h ▸ c.stab_mono l m

theorem early_fibre (z : c.z = 0) (h : t ∈ c.times 1) (o : u ≠ 0) (m : u ∈ points c t) :
    (c.fwd.early (c.radius 1 t)).real (fibre u) = t - enter c u := by
  have l := (mem_points_iff o m).1 m
  have e := c.isLowerSet_times 1 l h
  have g {a b} (l : a ≤ b) (h : b ∈ c.times 1) : c.fwd.green (c.radius 1 a) (c.radius 1 b) (fibre 0) = .ofReal (b - a) := by
    rw [green_fibre z (c.atomic_radius h) (c.radius_le_radius 1 l h), c.time_radius h, c.time_radius (c.isLowerSet_times 1 l h)]
  have first : c.fwd.early (c.radius 1 (enter c u)) (fibre u) = 0 := by
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_)
    have k : enter c u - ε < enter c u := sub_lt_self _ p
    rw [← c.fwd.early_add (c.radius_le_radius 1 k.le e), Measure.add_apply]
    refine add_le_add (measure_eq_zero_iff_ae_notMem.2 ?_).le ?_
    · exact (ae_early z (c.isLowerSet_times 1 k.le e)).mono fun x i f => k.not_ge ((mem_points_iff o m).1 ⟨x, i, f⟩)
    simpa [g k.le e] using green_fibre_le (a := c.radius 1 (enter c u - ε)) z (c.atomic_radius e)
  obtain ⟨x, i, r, f⟩ := (mem_points_iff o m).2 le_rfl
  have p : (x + ·) ⁻¹' fibre u = fibre 0 := by ext; simp [fibre, r, add_mem_cancel_left f]
  rw [c.group_of_mem e] at i
  rw [measureReal_def, ← c.fwd.early_add (c.radius_le_radius 1 l h), Measure.add_apply, first, zero_add, ← i _ _ le_rfl,
    Measure.map_apply (by fun_prop) (measurableSet_fibre u), p, g l h, ENNReal.toReal_ofReal (sub_nonneg.2 l)]

theorem fits (l : φ.level ∣ 1) : (Window.sym 1).Fits φ := Window.fits_of_level l l

theorem apply_fibre (l : φ.level ∣ 1) (m : x ∈ fibre (ι v)) : φ x = φ (diag v) :=
  (fits l).periodic (by simp [m.1]) (by simpa using sub_mem m.2 (finite_diag_mem v))

theorem hasSum_fibres {μ : Measure (Fin n → 𝔸)} (h : points c t ≤ grid n) (m : ∀ᵐ x ∂μ, x ∈ c.group 1 t) (l : φ.level ∣ 1) (i : Integrable φ μ) :
    HasSum (fun v => μ.real (fibre (ι v)) * φ (diag v)) (∫ x, φ x ∂μ) := by
  have k := hasSum_integral_iUnion (fun v => measurableSet_fibre (ι v)) (fun v w e => disjoint_left.2 fun x a b => e (ι_injective (a.1.symm.trans b.1))) i.integrableOn
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero] at k
  · exact k.congr_fun fun v => by rw [setIntegral_congr_fun (measurableSet_fibre _) fun _ => apply_fibre l, setIntegral_const, smul_eq_mul]
  refine m.mono fun x m e => by_contra fun p => e ?_
  have i : finite x ∈ lattice (Fin n) 1 := by simpa using (fits l).support p
  obtain ⟨v, r⟩ := h ⟨x, m, rfl, i⟩
  exact mem_iUnion.2 ⟨v, r.symm, i⟩

theorem hasSum_before_of_zero (z : c.z = 0) (h : t ∈ stay c (grid n)) (l : φ.level ∣ 1) (o : φ 0 = 0) :
    HasSum (fun v => (age c v + t - start c) * φ (diag v)) (c.before 1 t φ) := by
  rw [c.before_eq_upto 1 h.1, c.upto_of_zero o]
  refine (hasSum_fibres h.2.le (ae_early z h.1) l (c.fwd.integrable_early o _)).congr_fun fun v => ?_
  obtain rfl | e := eq_or_ne v 0
  · simp [o]
  · rw [early_fibre z h.1 (by simpa) (h.2.ge (ι_mem v)), age_eq e]; ring

variable (n) in
theorem exists_delta : ∃ φ : Test (Fin n) ℝ, φ.level ∣ 1 ∧ φ 0 = 1 ∧ ∀ v ≠ 0, φ (diag v) = 0 := by
  obtain ⟨φ, l, o, -, h⟩ := Flip.exists_narrow n 1 (one_half_pos (α := ℝ))
  refine ⟨φ, l, o, fun v z => by_contra fun e => z (funext fun i => Int.abs_lt_one_iff.1 ?_)⟩
  have := ((PiLp.norm_apply_le _ i).trans (h _ e).1).trans_lt one_half_lt_one
  rw [real_diag, ι_apply, Real.norm_eq_abs] at this
  exact_mod_cast this

theorem point_eq (x : (Window.sym 1).Point n) : (Window.sym 1).point x = vec x.1 0 := by rw [Window.point, cell_eq x.2, Window.lift_zero]

theorem before_narrow (z : c.z = 0) (h : t ∈ c.times 1) (l : φ.level ∣ 1) (d : ∀ u ∈ points c t, u ≠ 0 → φ (vec u 0) = 0) : c.before 1 t φ = φ 0 * t := by
  rw [before, setIntegral_eq_zero_of_forall_eq_zero, add_zero]
  refine fun a k => sub_eq_zero.2 (((c.hasSum_mass (.sym 1) z (c.isLowerSet_times 1 k h) (fits l)).unique (hasSum_single 0 fun x e => ?_)).trans (by simp))
  exact point_eq x.1 ▸ d _ (points_mono c k (mem_atoms.1 x.2)) fun o => e (Subtype.ext (Prod.ext o (cell_eq _)))

theorem before_delta (z : c.z = 0) (h : t ∈ stay c (grid n)) (l : φ.level ∣ 1) (d : ∀ v ≠ 0, φ (diag v) = 0) : c.before 1 t φ = φ 0 * t :=
  before_narrow z h.1 l fun u m o => let ⟨v, r⟩ := h.2.le m; (apply_fibre (x := vec u 0) l ⟨r.symm, zero_mem _⟩).trans (d v (by simpa [← r] using o))

theorem hasSum_before (z : c.z = 0) (h : t ∈ stay c (grid n)) (l : φ.level ∣ 1) :
    HasSum (fun v => (age c v + t - start c) * φ (diag v)) (c.before 1 t φ - start c * φ 0) := by
  obtain ⟨δ, k, o, d⟩ := exists_delta n
  convert (hasSum_before_of_zero (φ := φ - φ 0 • δ) z h (Test.level_sub_dvd l ((Test.level_smul_dvd ..).trans k)) (by simp [o])).add
    (hasSum_ite_eq (0 : Fin n → ℤ) ((t - start c) * φ 0)) using 1
  · ext v; by_cases e : v = 0 <;> simp [e, o, d]
  · simp only [c.before_eq_upto 1 h.1, map_sub, map_smul]
    rw [← c.before_eq_upto 1 h.1 δ, before_delta z h k d, o, smul_eq_mul]; ring

theorem hasSum_diag (l : φ.level ∣ 1) : HasSum (fun v => φ (diag v)) (∑' v, φ (rat v)) := by
  simp only [diag_eq]
  refine (Function.Injective.hasSum_iff (g := fun (v : Fin n → ℤ) i => (v i : ℚ)) Int.cast_injective.comp_left fun v m => by_contra fun e => m ?_).2
    φ.summable_rat.of_norm.hasSum
  choose w h using ratToFinite_mem_lattice.1 (finite_rat v ▸ (fits l).support e)
  exact ⟨w, funext (by simpa using h)⟩

theorem tsum_mirror (φ : Test (Fin n) ℝ) : ∑' v, Test.mirror φ (rat v) = ∑' v, φ (rat v) := by
  have a := Complex.hasSum_re (Test.transform (Test.toComplex φ)).summable_rat.of_norm.hasSum
  have b := Complex.hasSum_re (Test.toComplex φ).summable_rat.of_norm.hasSum
  simp only [Test.mirror_apply]
  rw [a.tsum_eq, Test.poisson, ← b.tsum_eq]; rfl

theorem before_sub (z : c.z = 0) (h : t ∈ stay c (grid n)) (h' : t' ∈ stay c (grid n)) (l : φ.level ∣ 1) :
    c.before 1 t φ - c.before 1 t' φ = (t - t') * ∑' v, φ (rat v) := by
  have := ((hasSum_before z h l).sub (hasSum_before z h' l)).unique (((hasSum_diag l).mul_left (t - t')).congr_fun fun _ => by ring)
  linarith

theorem fourierChar_eq_one : Real.fourierChar a = 1 ↔ ∃ m : ℤ, m = a := by
  rw [Real.fourierChar_apply', Circle.exp_eq_one]
  exact exists_congr fun m => by rw [mul_comm, eq_comm]; simp [Real.pi_ne_zero]

theorem inner_ι : inner ℝ u (ι v) = ∑ i, v i * u i := by simp [PiLp.inner_apply]

theorem mem_grid_iff : u ∈ grid n ↔ ∀ v, Real.fourierChar (inner ℝ u (ι v)) = 1 := by
  simp only [fourierChar_eq_one, inner_ι]
  refine ⟨fun ⟨w, e⟩ v => ⟨∑ i, v i * w i, by simp [← e]⟩, fun h => ?_⟩
  choose w h using fun i => h (Pi.single i 1)
  exact ⟨w, by ext i; simp [h, Pi.single_apply]⟩

theorem full_of_le (z : c.z = 0) (h : t ∈ c.times 1) (l : a < t) (g : grid n ≤ points c a) : t ∈ c.fullTimes 1 := by
  obtain ⟨s, S, rfl⟩ := c.exists_time (c.isLowerSet_times 1 l.le h)
  refine ⟨h, _, l, (c.full_of_sharp (.sym 1) z S).2 (top_unique ?_)⟩
  rw [← (PiLp.basisFun 2 ℝ (Fin n)).span_eq]
  refine Submodule.span_mono (range_subset_iff.2 fun i => ?_)
  obtain ⟨x, m, r, -⟩ := g (ι_mem (Pi.single i 1))
  exact ⟨x, S.group_time 1 ▸ m, r.trans (by ext; simp [Pi.single_apply])⟩

namespace Stays
variable (s : Stays c)
include s

theorem full (h : t ∈ c.times 1) (l : start c < t) : t ∈ c.fullTimes 1 := full_of_le s.sharp h l s.start_mem.2.ge

theorem exists_flip (h : b ∈ stay c (grid n)) (k : start c ≤ a) (l : a < b) : ∃ t ∈ Ioo a b, c.flip 1 t ∈ stay c.mirror (grid n) := by
  obtain ⟨t, e, m⟩ := (Measure.dense_of_ae (c.atoms_flip 1 s.sharp)).exists_between l
  have i : t ∈ stay c (grid n) := ordConnected_stay.out s.start_mem h ⟨k.trans m.1.le, m.2.le⟩
  have f := s.full i.1 (k.trans_lt m.1)
  refine ⟨t, m, (c.flip_mem 1 f).1, AddSubgroup.ext fun u => (mem_atoms (x := (u, 0))).symm.trans ((e f _).trans ?_)⟩
  simp only [mem_grid_iff (u := u), mem_atoms, i.2, point_eq, psi_dotProduct, real_vec, finite_vec, dotProduct_zero, Prod.mk_zero_zero,
    AddChar.map_zero_eq_one, mul_one]
  exact ⟨fun h v => h (ι v, 0) (ι_mem v), fun h x ⟨v, e⟩ => e ▸ h v⟩

theorem flip_mem (h : t ∈ stay c (grid n)) (l : start c < t) : c.flip 1 t ∈ stay c.mirror (grid n) ∧ start c.mirror < c.flip 1 t := by
  obtain ⟨a, i, ha⟩ := s.exists_flip h le_rfl l
  obtain ⟨d, k, hd⟩ := exists_gt_stay s.sharp h
  obtain ⟨b, j, hb⟩ := s.exists_flip hd l.le k
  have e := c.strictAntiOn_flip 1 (s.full h.1 l) (s.full (c.isLowerSet_times 1 j.2.le hd.1) (l.trans j.1)) j.1
  exact ⟨ordConnected_stay.out hb ha ⟨e.le, (c.strictAntiOn_flip 1 (s.full (c.isLowerSet_times 1 i.2.le h.1) i.1) (s.full h.1 l) i.2).le⟩,
    (start_le hb).trans_lt e⟩

protected theorem mirror : Stays c.mirror :=
  let ⟨_, l, h⟩ := exists_gt_stay s.sharp s.start_mem
  ⟨(c.mirror_z_eq_zero ⟨_, s.full h.1 l⟩).2 s.sharp, _, (s.flip_mem h l).1⟩

theorem flip_add_eq (h : t ∈ stay c (grid n)) (l : start c < t) (h' : t' ∈ stay c (grid n)) (l' : start c < t') : c.flip 1 t + t = c.flip 1 t' + t' := by
  obtain ⟨δ, k, o, d⟩ := exists_delta n
  have a := c.before_flip 1 (s.full h.1 l) δ
  have b := c.before_flip 1 (s.full h'.1 l') δ
  have e := before_sub s.sharp h h' (δ.level_mirror_dvd.trans k)
  rw [before_delta s.mirror.sharp (s.flip_mem ‹_› ‹_›).1 k d, o] at a b
  rw [tsum_mirror, (hasSum_diag k).unique (hasSum_single 0 d), map_zero, o] at e
  linarith

theorem stay_eq : stay c (grid n) = Ico (start c) (stop c) := by
  obtain ⟨a, l, h⟩ := exists_gt_stay s.sharp s.start_mem
  have b : BddAbove (stay c (grid n)) := ⟨c.flip 1 a + a - start c.mirror, fun t m => by
    obtain k | k := le_total t a
    · linarith [(s.flip_mem h l).2]
    · linarith [(s.flip_mem m (l.trans_le k)).2, s.flip_add_eq h l m (l.trans_le k)]⟩
  refine Set.ext fun t => ⟨fun m => ⟨start_le m, ?_⟩, fun m => ?_⟩
  · obtain ⟨a, l, h⟩ := exists_gt_stay s.sharp m
    exact l.trans_le (le_csSup b h)
  · obtain ⟨a, h, l⟩ := exists_lt_of_lt_csSup s.nonempty m.2
    exact ordConnected_stay.out s.start_mem h ⟨m.1, l.le⟩

theorem mem (k : start c ≤ t) (l : t < stop c) : t ∈ stay c (grid n) := s.stay_eq.ge ⟨k, l⟩
theorem start_lt : start c < stop c := (s.stay_eq.le s.start_mem).2
theorem duration_pos : 0 < duration c := sub_pos.2 s.start_lt
theorem mem_times (l : t < stop c) : t ∈ c.times 1 := c.isLowerSet_times 1 (le_max_left ..) (s.mem (le_max_right ..) (max_lt l s.start_lt)).1
theorem points_le (l : t < stop c) : points c t ≤ grid n := (s.mem (le_max_right ..) (max_lt l s.start_lt)).2 ▸ points_mono c (le_max_left ..)

theorem lt_stop (h : t ∈ c.times 1) (l : points c t ≤ grid n) : t < stop c :=
  (le_total t _).elim (·.trans_lt s.start_lt) fun k => (s.stay_eq.le ⟨h, l.antisymm (s.grid_le_iff.2 k)⟩).2

theorem flip_mem_Ioo (h : t ∈ Ioo (start c) (stop c)) : c.flip 1 t ∈ Ioo (start c.mirror) (stop c.mirror) :=
  have k := s.flip_mem (s.mem h.1.le h.2) h.1
  ⟨k.2, (s.mirror.stay_eq.le k.1).2⟩

theorem flip_le (h : t ∈ Ioo (start c) (stop c)) : c.flip 1 t + t - stop c.mirror ≤ start c ∧ stop c ≤ c.flip 1 t + t - start c.mirror :=
  (Ioo_subset_Ioo_iff s.start_lt).1 fun a k => by
    have := s.flip_add_eq (s.mem h.1.le h.2) h.1 (s.mem k.1.le k.2) k.1
    obtain ⟨_, _⟩ := s.flip_mem_Ioo k
    constructor <;> linarith

theorem flip_eq (h : t ∈ Ioo (start c) (stop c)) : c.flip 1 t + t = stop c + start c.mirror ∧ c.flip 1 t + t = start c + stop c.mirror := by
  have a := s.flip_le h
  have b := s.mirror.flip_le (s.flip_mem_Ioo h)
  rw [c.flip_flip 1 (s.full (s.mem_times h.2) h.1), mirror_mirror] at b
  constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem duration_mirror : duration c.mirror = duration c := by
  obtain ⟨a, b⟩ := s.flip_eq (nonempty_Ioo.2 s.start_lt).some_mem
  unfold duration; linarith

theorem hasSum_age (l : φ.level ∣ 1) : HasSum (fun v => age c v * φ (diag v)) (c.before 1 (start c) φ - start c * φ 0) := by
  simpa using hasSum_before s.sharp s.start_mem l

theorem summable_age (l : φ.level ∣ 1) : Summable fun v => age c v * φ (diag v) := (s.hasSum_age l).summable

theorem G_eq (l : φ.level ∣ 1) : c.G φ = start c * φ 0 + start c.mirror * (∫ x, φ x) + duration c * ∑' v, φ (diag v) +
    ∑' v, age c v * φ (diag v) + ∑' v, age c.mirror v * Test.mirror φ (diag v) := by
  obtain ⟨t, h⟩ := nonempty_Ioo.2 s.mirror.start_lt
  have m := s.mirror.mem h.1.le h.2
  have k := φ.level_mirror_dvd.trans l
  have e := c.mirror.before_flip 1 (s.mirror.full m.1 h.1) φ
  have a := before_sub s.mirror.sharp m s.mirror.start_mem k
  have b := before_sub s.sharp (s.mirror.flip_mem m h.1).1 s.start_mem l
  have f := (s.mirror.flip_eq h).2
  rw [← mirror_G, mirror_mirror] at e
  rw [mirror_mirror] at f
  rw [tsum_mirror] at a
  rw [(s.hasSum_age l).tsum_eq, (s.mirror.hasSum_age k).tsum_eq, (hasSum_diag l).tsum_eq, Test.mirror_apply_zero, duration]
  linear_combination a + b - e + (∑' v, φ (rat v)) * f

end Stays
end FormsAsCovers.Tube
