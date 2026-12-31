import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.LatticeParameters
import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.LatticePackingSums

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Real Set Filter Topology MeasureTheory
open FormsAsCovers.Tube (points_mono mem_points_iff latticeParameter_box_zero)

variable {n N M d q : ℕ} {c : Chain n} {w w' x y t r B ε ε' : ℝ} {u u' : Euc (Fin n)} {v v' v'' : Fin n → 𝔸} {φ : (Fin n → 𝔸) → ℝ}

namespace Close
theorem refl (v : Fin n → 𝔸) (h : 0 ≤ ε) : Close N ε v v := ⟨by simpa, by simp⟩
theorem symm (h : Close N ε v v') : Close N ε v' v := ⟨norm_sub_rev (real v) _ ▸ h.le, sub_mem_comm_iff.1 h.mem⟩
theorem mono (h : Close N ε v v') (l : ε ≤ ε') : Close N ε' v v' := ⟨h.le.trans l, h.mem⟩
theorem nonneg (h : Close N ε v v') : 0 ≤ ε := (norm_nonneg _).trans h.le
theorem of_dvd (h : Close N ε v v') (l : M ∣ N) : Close M ε v v' := ⟨h.le, lattice_le_of_dvd l h.mem⟩

theorem trans (h : Close N ε v v') (k : Close N ε' v' v'') : Close N (ε + ε') v v'' :=
  ⟨(norm_sub_le_norm_sub_add_norm_sub _ (real v') _).trans (add_le_add h.le k.le), by simpa using add_mem h.mem k.mem⟩
end Close

structure Ages.Off (c : Chain n) (N : ℕ) : Prop where
  sharp : c.z = 0
  leg : ¬c.leg ∣ N

open Ages

theorem Ages.off (pos : 0 < c.zp q) (a : N ∈ away c) : Off c N := by
  have s := (mul_eq_zero.1 (c.z_mul_fibreWeight q)).resolve_right pos.ne'
  have mul {a b : ℕ} (z : a * b ≠ 0) : c.zp (a * b) = c.zp a + c.zp b := by
    obtain ⟨x, y⟩ := mul_ne_zero_iff.1 z
    have := c.anomaly_mul (k := a) (l := b) (by simpa) (by simpa)
    rw [← Nat.cast_mul, c.anomaly_nat z, c.anomaly_nat x, c.anomaly_nat y] at this
    simpa [s] using this
  have zero : c.zp 0 = 0 := by simp [Chain.zp, Chain.anomaly, Chain.shrink]
  refine ⟨s, fun ⟨m, e⟩ => pos.ne' ?_⟩
  subst e; clear pos
  induction q using Nat.recOnMul with
  | zero => exact zero
  | one => exact c.fibreWeight_eq_zero c.leg_prime.not_dvd_one
  | prime p pr =>
    by_cases h : c.leg ∣ p
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq c.leg_prime pr).1 h
      linarith [mul a.1, a.2, c.fibreWeight_nonneg m, c.fibreWeight_nonneg c.leg]
    exact c.fibreWeight_eq_zero h
  | mul a b x y => by_cases h : a * b = 0 <;> [rwa [h]; rw [mul h, x, y, add_zero]]

namespace Ages.Off
variable (h : Off c N)
include h

theorem ne_zero : N ≠ 0 := fun e => h.leg (e ▸ dvd_zero _)
theorem of_dvd (l : M ∣ N) : Off c M := ⟨h.sharp, fun k => h.leg (k.trans l)⟩
theorem mul (k : Off c M) : Off c (N * M) := ⟨h.sharp, c.leg_prime.not_dvd_mul h.leg k.leg⟩
theorem pow (k : ℕ) : Off c (N ^ k) := ⟨h.sharp, fun l => h.leg (c.leg_prime.dvd_of_dvd_pow l)⟩
theorem away : N ∈ away c := ⟨h.ne_zero, c.fibreWeight_eq_zero h.leg⟩

theorem mem_lattice (T : t ∈ c.times 1) (m : v ∈ c.group 1 t) (e : real v = 0) (i : finite v ∈ lattice (Fin n) 1) : finite v ∈ lattice (Fin n) N := by
  obtain ⟨k, hk⟩ := ((c.isLocal_of_mem_group 1 h.sharp T m e).eventually_mem
    ((isOpen_lattice (q := N) (by simpa using h.ne_zero)).mem_nhds (zero_mem _))).exists
  obtain ⟨a, b, e⟩ := (Nat.Coprime.pow_left k (c.leg_prime.coprime_iff_not_dvd.2 h.leg)).isCoprime
  have j : N • finite v ∈ lattice (Fin n) N := by simpa only [mul_one, Nat.cast_smul_eq_nsmul] using smul_mem_lattice N i
  have := add_mem (zsmul_mem hk a) (zsmul_mem j b)
  rwa [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e, one_smul] at this

theorem close (T : t ∈ c.times 1) (m : v ∈ c.group 1 t) (m' : v' ∈ c.group 1 t) (i : finite v - finite v' ∈ lattice (Fin n) 1) (e : real v = real v') :
    Close N 0 v v' := ⟨by simp [e], h.mem_lattice T (sub_mem m m') (by simp [e]) i⟩

theorem time (A : c.Atomic r) : c.time N r = c.time 1 r := by
  have : NeZero N := ⟨h.ne_zero⟩
  refine le_antisymm ((latticeParameter_box_zero h.sharp N).le (latticeParameter_box_zero h.sharp 1) A fun v _ b => ⟨b.1, lattice_le_of_dvd (one_dvd _) b.2⟩)
    ((latticeParameter_box_zero h.sharp 1).le (latticeParameter_box_zero h.sharp N) A fun v m b => ⟨b.1, ?_⟩)
  exact h.mem_lattice (A.time_mem 1) (A.group_time 1 ▸ m) (norm_le_zero_iff.1 b.1) b.2

theorem times : c.times N = c.times 1 := image_congr fun _ => h.time

theorem group : c.group N t = c.group 1 t := by
  have : NeZero N := ⟨h.ne_zero⟩
  by_cases T : t ∈ c.times 1
  · obtain ⟨r, A, rfl⟩ := c.exists_time T
    rw [A.group_time 1, ← h.time A, A.group_time N]
  rw [c.group_of_notMem _ T, c.group_of_notMem _ (h.times ▸ T)]

theorem mass (ψ) : c.mass N t ψ = c.mass 1 t ψ := by
  have : NeZero N := ⟨h.ne_zero⟩
  by_cases T : t ∈ c.times 1
  swap
  · rw [c.mass_of_notMem _ T, c.mass_of_notMem _ (h.times ▸ T)]
  have e {t} (T : t ∈ c.times 1) : c.upto (c.radius N t) ψ = c.upto (c.radius 1 t) ψ := by
    obtain ⟨r, A, rfl⟩ := c.exists_time T
    rw [A.radius_time 1, ← h.time A, A.radius_time N]
  exact (uniqueDiffWithinAt_Ioi t).eq_deriv _ (c.hasDerivWithinAt_upto N (h.times ▸ T) ψ) ((c.hasDerivWithinAt_upto 1 T ψ).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_eventually_nhds (((c.isOpen_times 1).eventually_mem T).mono fun _ => e)) (e T))

theorem mass_shrink (ψ) : c.mass 1 t (Chain.shrink N ψ) = c.mass 1 t ψ := by
  simpa [c.anomaly_nat h.ne_zero, h.sharp, h.away.2, h.mass] using (c.mass_mul 1 h.ne_zero t ψ).symm

theorem smul_mem : (N : ℚ) • v ∈ c.group 1 t ↔ v ∈ c.group 1 t :=
  ⟨fun m => by simpa [h.ne_zero] using c.inv_smul_mem_group 1 h.sharp h.leg m, fun m => by rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem m _⟩

theorem mem_points (T : y ∈ c.times 1) (m : u ∈ points c y) (k : N • u ∈ points c t) : u ∈ points c t := by
  obtain l | l := le_total y t
  · exact points_mono c l m
  obtain ⟨v, m, rfl, i⟩ := m
  obtain ⟨v', m', e, i'⟩ := k
  have z : (N : ℚ) ≠ 0 := by simpa using h.ne_zero
  have j : (N : ℚ) • finite v ∈ lattice (Fin n) N := by simpa using smul_mem_lattice N i
  rw [← Nat.cast_smul_eq_nsmul ℚ] at e
  have := (h.close T (c.group_mono 1 l m') (h.smul_mem.2 m) (sub_mem i' (lattice_le_one j)) e).mem
  refine ⟨(N : ℚ)⁻¹ • v', c.inv_smul_mem_group 1 h.sharp h.leg m', by simp [e, z], ?_⟩
  simpa [z] using smul_mem_lattice (N : ℚ)⁻¹ (add_mem this j)

end Ages.Off

theorem close_of_real_eq (pos : 0 < c.zp q) (a : N ∈ away c) (T : t ∈ c.times 1) (m : v ∈ c.group 1 t) (m' : v' ∈ c.group 1 t)
    (i : finite v - finite v' ∈ lattice (Fin n) 1) (e : real v = real v') : Close N 0 v v' := (off pos a).close T m m' i e

theorem Clean.mono (h : Clean c w x) (a : w' ≤ w) (b : y ≤ x) : Clean c w' y := fun t l => (h t (l.trans_le b)).imp_right fun k u m s => k u m (s.trans a)

theorem Dirty.mono (h : Dirty c w x) (a : w ≤ w') (b : x ≤ y) : Dirty c w' y := fun T =>
  (h (c.isLowerSet_times 1 b T)).imp fun _ k => ⟨points_mono c b k.1, k.2.1, k.2.2.trans a⟩

theorem Clean.le (h : Clean c w x) (k : Dirty c w y) : x ≤ y := le_of_not_gt fun l => let ⟨u, m, z, s⟩ := k (h y l).1; z ((h y l).2 u m s)

theorem ageOf_nonneg (c : Chain n) (x u) : 0 ≤ ageOf c x u := by
  unfold ageOf; split_ifs with h
  exacts [sub_nonneg.2 ((mem_points_iff h.1 h.2).1 h.2), le_rfl]

@[simp] theorem ageOf_zero : ageOf c x 0 = 0 := by simp [ageOf]

theorem le_ageOf_iff (z : u ≠ 0) (l : t < x) : x - t ≤ ageOf c x u ↔ u ∈ points c t := by
  unfold ageOf; split_ifs with h
  · rw [mem_points_iff z h.2, sub_le_sub_iff_left]
  exact iff_of_false (by linarith) fun m => h ⟨z, points_mono c l.le m⟩

theorem le_ageOf (z : u ≠ 0) (m : u ∈ points c t) : x - t ≤ ageOf c x u :=
  (lt_or_ge t x).elim (fun l => (le_ageOf_iff z l).2 m) fun l => (sub_nonpos.2 l).trans (ageOf_nonneg ..)

theorem ne_zero_of_ageOf (h : 0 < ageOf c x u) : u ≠ 0 := by rintro rfl; simp at h

theorem mem_points_of_ageOf (h : 0 < ageOf c x u) : u ∈ points c (x - ageOf c x u) := (le_ageOf_iff (ne_zero_of_ageOf h) (sub_lt_self x h)).1 (by simp)

theorem ageOf_pos_iff : 0 < ageOf c x u ↔ u ≠ 0 ∧ ∃ t < x, u ∈ points c t :=
  ⟨fun h => ⟨ne_zero_of_ageOf h, _, sub_lt_self x h, mem_points_of_ageOf h⟩, fun ⟨z, _, l, m⟩ => (sub_pos.2 l).trans_le (le_ageOf z m)⟩

theorem ageOf_sub (l : 0 ≤ y) : ageOf c (x - y) u = max (ageOf c x u - y) 0 := by
  refine le_antisymm ?_ (max_le ?_ (ageOf_nonneg ..))
  · obtain h | h := le_or_gt (ageOf c (x - y) u) 0
    exacts [le_max_of_le_right h, le_max_of_le_left (by linarith [le_ageOf (x := x) (ne_zero_of_ageOf h) (mem_points_of_ageOf h)])]
  obtain h | h := le_or_gt (ageOf c x u) 0
  · linarith [ageOf_nonneg c (x - y) u]
  linarith [le_ageOf (x := x - y) (ne_zero_of_ageOf h) (mem_points_of_ageOf h)]

@[simp] theorem real_located : real (located c u) = u := rfl

theorem located_mem (z : u ≠ 0) (m : u ∈ points c t) : finite (located c u) ∈ lattice (Fin n) 1 ∧ located c u ∈ c.group 1 t := by
  obtain ⟨v, a, e, i⟩ := (mem_points_iff z m).2 le_rfl
  exact (Classical.epsilon_spec (p := fun y => y ∈ lattice (Fin n) 1 ∧ vec u y ∈ c.group 1 (enter c u)) ⟨finite v, i, by subst e; exact a⟩).imp_right
    fun k => c.group_mono 1 ((mem_points_iff z m).1 m) k

theorem located_mem_of_ageOf (h : 0 < ageOf c x u) : finite (located c u) ∈ lattice (Fin n) 1 ∧ located c u ∈ c.group 1 (x - ageOf c x u) :=
  located_mem (ne_zero_of_ageOf h) (mem_points_of_ageOf h)

theorem Ages.Off.located (h : Off c N) (T : t ∈ c.times 1) (m : v ∈ c.group 1 t) (i : finite v ∈ lattice (Fin n) 1) (z : real v ≠ 0) :
    Close N 0 (located c (real v)) v := let ⟨a, b⟩ := located_mem z ⟨v, m, rfl, i⟩; h.close T b m (sub_mem a i) rfl

theorem Clean.eq (h : Clean c w x) (a : 0 < ageOf c x u) (b : 0 < ageOf c x u') (l : ‖u - u'‖ ≤ w) : u = u' :=
  sub_eq_zero.1 <| (h _ (max_lt (sub_lt_self x a) (sub_lt_self x b))).2 _
    (sub_mem (points_mono c (le_max_left ..) (mem_points_of_ageOf a)) (points_mono c (le_max_right ..) (mem_points_of_ageOf b))) l

theorem Clean.lt (h : Clean c w x) (a : 0 < ageOf c x u) : w < ‖u‖ :=
  lt_of_not_ge fun l => ne_zero_of_ageOf a ((h _ (sub_lt_self x a)).2 _ (mem_points_of_ageOf a) l)

theorem Clean.summable (h : Clean c w x) (wp : 0 < w) {f : Euc (Fin n) → ℝ} (e : 0 ≤ ε) (z : ∀ u, ageOf c x u = 0 → f u = 0)
    (le : ∀ u, 0 < ageOf c x u → (1 + ‖u‖) ^ (n + 2) * |f u| ≤ ε) : Summable f ∧ |∑' u, f u| ≤ ε * (2 * (2 / w + 1) ^ n) := by
  classical
  have key (s : Finset (Euc (Fin n))) : ∑ u ∈ s, |f u| ≤ ε * (2 * (2 / w + 1) ^ n) := by
    rw [← Finset.sum_filter_of_ne (p := fun u => 0 < ageOf c x u) fun u _ k => (ageOf_nonneg ..).lt_of_ne' fun e => k (by simp [z u e])]
    grw [← Entry.sum_le_of_apart (s := s.filter fun u => 0 < ageOf c x u) (p := id) (d := n) 0 (by simp) wp
      fun a m b m' ne => le_of_not_ge fun l => ne (h.eq (Finset.mem_filter.1 m).2 (Finset.mem_filter.1 m').2 l), Finset.mul_sum]
    refine Finset.sum_le_sum fun u m => ?_
    rw [id, sub_zero, le_mul_inv_iff₀' (by positivity)]; exact le u (Finset.mem_filter.1 m).2
  have s := summable_of_sum_le (fun u => abs_nonneg (f u)) key
  exact ⟨s.of_abs, (norm_tsum_le_tsum_norm (f := f) s).trans (s.tsum_le_of_sum_le key)⟩

theorem Clean.finite (h : Clean c w x) (wp : 0 < w) (r : ℝ) : {u | 0 < ageOf c x u ∧ ‖u‖ ≤ r}.Finite := by
  refine Set.not_infinite.1 fun i => ?_
  obtain ⟨m, lt⟩ := exists_nat_gt ((2 * |r| / w + 1) ^ n)
  obtain ⟨s, sub, rfl⟩ := i.exists_subset_card_eq m
  exact lt.not_ge (Entry.card_le_of_apart (p := id) (x := 0) (by simp) wp (abs_nonneg r)
    (fun a m b m' ne => le_of_not_ge fun l => ne (h.eq (sub m).1 (sub m').1 l)) fun u m => by simpa using (sub m).2.trans (le_abs_self r))

theorem Clean.summable_mul (h : Clean c w x) (wp : 0 < w) (s : ∀ {v}, φ v ≠ 0 → ‖real v‖ ≤ r) (f : ℝ → ℝ) (z : f 0 = 0) :
    Summable fun u => φ (located c u) * f (ageOf c x u) := by
  refine summable_of_hasFiniteSupport ((h.finite wp r).subset fun u m => ?_)
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 m
  exact ⟨(ageOf_nonneg c x u).lt_of_ne' fun e => b (by rw [e, z]), s (v := located c u) a⟩

theorem ages_nonneg (h : ∀ v, 0 ≤ φ v) : 0 ≤ ages c x φ := tsum_nonneg fun _ => mul_nonneg (h _) (ageOf_nonneg ..)

theorem ages_const_mul (a : ℝ) : ages c x (fun v => a * φ v) = a * ages c x φ := by simp only [ages, mul_assoc, tsum_mul_left]

theorem ages_eq_zero (h : ∀ u, 0 < ageOf c x u → φ (located c u) = 0) : ages c x φ = 0 :=
  (tsum_congr fun u => mul_eq_zero.2 ((ageOf_nonneg ..).lt_or_eq'.imp_left (h u))).trans tsum_zero

theorem ages_eq_single (h : ∀ u', 0 < ageOf c x u' → φ (located c u') ≠ 0 → u' = u) : ages c x φ = φ (located c u) * ageOf c x u :=
  tsum_eq_single u fun u' ne => mul_eq_zero.2 ((ageOf_nonneg ..).lt_or_eq'.imp_left fun l => not_imp_comm.1 (h u' l) ne)

theorem exists_of_ages_ne_zero (h : ages c x φ ≠ 0) : ∃ t < x, ∃ v ∈ c.group 1 t, finite v ∈ lattice (Fin n) 1 ∧ real v ≠ 0 ∧ φ v ≠ 0 := by
  contrapose! h
  exact ages_eq_zero fun u a => h _ (sub_lt_self x a) _ (located_mem_of_ageOf a).2 (located_mem_of_ageOf a).1 (ne_zero_of_ageOf a)

theorem IsRough.eq (h : IsRough N r B φ) (k : Close N 0 v v') : φ v = φ v' := by simpa [sub_eq_zero] using h.lipschitz k

theorem IsRough.located (h : IsRough N r B φ) (o : Off c N) (T : t ∈ c.times 1) (m : v ∈ c.group 1 t) (i : finite v ∈ lattice (Fin n) 1) :
    φ (located c (real v)) * ageOf c x (real v) = φ v * ageOf c x (real v) := by
  by_cases z : real v = 0
  · simp [z]
  rw [h.eq (o.located T m i z)]

theorem IsRough.le_ages (h : IsRough N r B φ) (pos : 0 < c.zp q) (a : N ∈ away c) (k : Clean c w x) (wp : 0 < w) (z : ∀ v, 0 ≤ φ v) (l : t < x)
    (m : v ∈ c.group 1 t) (i : finite v ∈ lattice (Fin n) 1) : φ v * ageOf c x (real v) ≤ ages c x φ :=
  h.located (off pos a) (k t l).1 m i ▸ (k.summable_mul wp h.support id rfl).le_tsum _ fun _ _ => mul_nonneg (z _) (ageOf_nonneg ..)

theorem IsRough.ages_eq (h : IsRough N r B φ) (pos : 0 < c.zp q) (a : N ∈ away c) (T : t ∈ c.times 1) (m : v ∈ c.group 1 t) (i : finite v ∈ lattice (Fin n) 1)
    (only : ∀ s < x, ∀ v' ∈ c.group 1 s, finite v' ∈ lattice (Fin n) 1 → real v' ≠ 0 → φ v' ≠ 0 → real v' = real v) :
    ages c x φ = φ v * ageOf c x (real v) :=
  (ages_eq_single fun _ a => only _ (sub_lt_self x a) _ (located_mem_of_ageOf a).2 (located_mem_of_ageOf a).1 (ne_zero_of_ageOf a)).trans
    (h.located (off pos a) T m i)

namespace Ages
variable {ψ : Test (Fin n) ℝ}

def cleared (ψ : Test (Fin n) ℝ) (v : Fin n → 𝔸) : ℝ := ψ ((ψ.level : ℚ)⁻¹ • v)

theorem fits_cleared (ψ : Test (Fin n) ℝ) : (Window.int (ψ.level * ψ.level)).Fits (cleared ψ) := by
  have z : (ψ.level : ℚ) ≠ 0 := by simp
  refine ⟨fun h => by simpa [z] using smul_mem_lattice ψ.level (ψ.hasLevel.support h), fun e m => ψ.hasLevel.periodic (by simp [e]) ?_⟩
  simpa [z, smul_sub] using smul_mem_lattice (ψ.level : ℚ)⁻¹ m

open Classical in
theorem Off.hasSum (h : Off c ψ.level) (T : t ∈ c.times 1) (l : t < x) :
    HasSum (fun u => if x - t ≤ ageOf c x u then cleared ψ (GaussianTensorProducts.located c u) else 0) (c.mass 1 t ψ - ψ 0) := by
  have k := h.mul h
  have z : (ψ.level : ℚ) ≠ 0 := by simp
  have e : ⇑(Chain.shrink (ψ.level : ℚ)⁻¹ ψ) = cleared ψ := funext (Chain.shrink_apply (inv_ne_zero z) ψ)
  have s := c.hasSum_mass (.int (ψ.level * ψ.level)) h.sharp (k.times ▸ T) (e ▸ fits_cleared ψ)
  rw [k.mass, ← h.mass_shrink, show Chain.shrink _ (Chain.shrink _ ψ) = ψ by ext; simp [Chain.shrink_apply z, e, cleared], e] at s
  have inj : Function.Injective fun a : c.atoms (.int (ψ.level * ψ.level)) t => a.1.1 := fun ⟨a, y, i, m⟩ ⟨b, y', i', m'⟩ e => Subtype.ext <| Prod.ext e <|
    i.unique (i'.of_sub (k.close (v := vec a.1 y) (v' := vec b.1 y') T (k.group ▸ m) (k.group ▸ m') (by simpa using sub_mem i.mem i'.mem) e).mem)
  refine (inj.hasSum_iff fun u out => ite_eq_right fun le => out ?_).1 ((s.sub (hasSum_ite_eq 0 (ψ 0))).congr_fun fun a => ?_)
  · have z := ne_zero_of_ageOf ((sub_pos.2 l).trans_le le)
    obtain ⟨v, m, rfl, i⟩ := (le_ageOf_iff z l).1 le
    obtain ⟨a, j⟩ := (Window.exists_inCell (N := .int (ψ.level * ψ.level)) (y := finite v)).2 (by simpa)
    exact ⟨⟨(real v, a), finite v, j, k.group ▸ m⟩, rfl⟩
  obtain rfl | ne := eq_or_ne a 0
  · simp [l.not_ge, cleared]
  have z : a.1.1 ≠ 0 := inj.ne ne
  obtain ⟨y, i, m⟩ := a.2
  rw [k.group] at m
  have j : y ∈ lattice (Fin n) 1 := by simpa using i.mem
  rw [Function.comp, ite_eq_left (le_ageOf z ⟨_, m, rfl, j⟩), ite_eq_right ne, sub_zero, ← (fits_cleared ψ).eq i]
  exact (fits_cleared ψ).periodic rfl (k.located T m j z).mem

theorem Off.before (h : Off c ψ.level) (k : Clean c w x) (s : Summable fun u => cleared ψ (GaussianTensorProducts.located c u) * ageOf c x u) :
    c.before 1 x ψ = ψ 0 * x + ages c x (cleared ψ) := by
  set f := fun u => cleared ψ (GaussianTensorProducts.located c u) * ageOf c x u
  have := s.countable_support.to_subtype
  let F (u : Euc (Fin n)) := (Ico (x - ageOf c x u) x).indicator fun _ => cleared ψ (GaussianTensorProducts.located c u)
  have sum := hasSum_integral_of_summable_integral_norm (μ := volume) (F := fun u : f.support => F u)
    (fun u => (integrable_indicator_iff measurableSet_Ico).2 (by simp))
    (by simpa [F, norm_indicator_eq_indicator_norm, -norm_eq_abs, ageOf_nonneg, f, mul_comm, norm_of_nonneg, Function.comp_def] using! s.norm.subtype (· ∈ f.support))
  have a : HasSum (fun u : f.support => ∫ t, F u t) (ages c x (cleared ψ)) := by
    simpa [F, ageOf_nonneg, mul_comm, f, Function.comp_def, ages] using hasSum_subtype_support.2 s.hasSum
  rw [Chain.before, a.unique sum, integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  congr with t
  obtain l | l := le_or_gt x t
  · simp [F, l, l.not_gt]
  rw [indicator_of_mem (mem_Iio.2 l), ← (h.hasSum (k t l).1 l).tsum_eq, tsum_subtype_eq_of_support_subset (f := (F · t))]
  · simp [F, indicator, l, add_comm]
  intro u m
  obtain ⟨m, z⟩ := indicator_apply_ne_zero.1 m
  exact mul_ne_zero z (by linarith [m.1])

end Ages
end GaussianTensorProducts
