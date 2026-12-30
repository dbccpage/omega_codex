import Gln.GaussianModel.LanglandsGroup.CountableCovers.Seminorms
import Gln.GaussianModel.LanglandsGroup.CountableCovers.PullbackEnergy

namespace LanglandsGroupTheory.Countable
open GaussianFoundations GaussianFoundations.Zeros GaussianFoundations.Galois GaussianFoundations.Integers MeasureTheory Filter Topology Set
open Maass.Legs (Restricts)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z Y : Flow} {M : Cover Θ Z} {N : Cover Θ Y} {s : GroupSeminorm Y} {C : ℕ} {r : ℝ} {z : Y}

structure IsMetric (s : GroupSeminorm Y) : Prop where
  continuous : Continuous s
  comm (x y) : s (x * y) = s (y * x)
  real (z t) : s (z * Y.real t) = s z
  small (H : Subgroup Y) : (∀ h ∈ H, Y.pos h = 0 ∧ s h ≤ 20) → H = ⊥

theorem exists_metric (lie : Y.Lie) : ∃ s : GroupSeminorm Y, IsMetric s := by
  obtain ⟨V, n, h⟩ := lie
  obtain ⟨δ, p, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 n
  let s : GroupSeminorm Y := ⟨fun z => 20 / δ * dist (Y.phase z) 1, by simp, fun x y => by
    rw [← mul_add]; gcongr; simpa using Y.dist_mul_mul_le (Y.phase x) (Y.phase y) 1 1, fun x => by rw [← dist_inv_inv]; simp⟩
  have e (z) : s z = 20 / δ * dist (Y.phase z) 1 := rfl
  refine ⟨s, by rw [funext e]; fun_prop, fun x y => ?_, fun z t => by rw [e, map_mul]; simp [e, Y.phase_apply, Y.real_neg],
    fun H k => h H fun z m => sub ?_⟩
  · rw [e, e, ← GaussianFoundations.Crossings.dist_conj (Y.phase y)]; simp [mul_assoc]
  · simpa [e, Y.phase_apply, (k z m).1, div_mul_eq_mul_div, div_le_iff₀ p] using (k z m).2

def boxCutoff (s : GroupSeminorm Y) (r : ℝ) (z : Y) : ℝ := max 0 (min 1 (r + 1 - max |Y.pos z| (s z)))

theorem boxCutoff_nonneg : 0 ≤ boxCutoff s r := fun _ => le_max_left ..

theorem boxCutoff_le_one : boxCutoff s r z ≤ 1 := by simp [boxCutoff]

theorem tent_eq_one_of_mem_box (m : z ∈ box s r) : boxCutoff s r z = 1 := by rw [boxCutoff, min_eq_left (by linarith [max_le m.1 m.2])]; simp

theorem mem_box_of_boxCutoff_ne_zero (n : boxCutoff s r z ≠ 0) : z ∈ box s (r + 1) :=
  max_le_iff.1 (not_lt.1 fun l => n (max_eq_left (min_le_of_right_le (by linarith))))

namespace IsMetric
variable (h : IsMetric s)
include h

theorem continuous_boxCutoff (r) : Continuous (boxCutoff s r) := by have := h.continuous; unfold boxCutoff; fun_prop

theorem hasCompactSupport_boxCutoff (r) : HasCompactSupport (boxCutoff s r) := .of_support_subset_isCompact (isCompact_box h.continuous _) fun _ => mem_box_of_boxCutoff_ne_zero

theorem eventually_bump (𝓔 : Energy Y) (r) : ∀ᶠ C in atTop, ∃ A, Bump 𝓔 s r C A := by
  obtain ⟨A, t, l, g⟩ := 𝓔.exists_tame_le (F := fun z => 2 * boxCutoff s r z) ((h.continuous_boxCutoff r).const_mul 2) (h.hasCompactSupport_boxCutoff r).mul_left
    (fun z => mul_nonneg zero_le_two (boxCutoff_nonneg z)) one_pos
  refine (tendsto_natCast_atTop_atTop.eventually_ge_atTop (𝓔.E A)).mono fun C e =>
    ⟨A, t, e, fun {z} m => by linarith [g z, tent_eq_one_of_mem_box m], fun z => (l z).trans (by simpa using boxCutoff_le_one), fun {z} n => mem_box_of_boxCutoff_ne_zero fun e => ?_⟩
  exact n (le_antisymm (by simpa [e] using l z) (t.nonneg z))

theorem exists_gauge (𝓔 : Energy Y) : ∃ C, Gauge 𝓔 s C := by
  suffices ∀ᶠ C in atTop, ∃ c : Y → Fin C, ∀ a b, c a = c b → s (a / b) ≤ 1 from
    (this.and ((h.eventually_bump 𝓔 1).and (h.eventually_bump 𝓔 4))).exists.imp fun _ k => ⟨h.continuous, k.1, k.2.1, k.2.2⟩
  have := h.continuous
  obtain ⟨T, cover⟩ := Y.isCompact_ker.elim_finite_subcover (fun t => {z | s (z / t) < 1 / 2}) (fun t => isOpen_lt (by fun_prop) continuous_const)
    fun z _ => mem_iUnion.2 ⟨z, by simp⟩
  have (z : Y) : ∃ t : T, s (z / t) < 1 / 2 := by
    obtain ⟨t, m, l⟩ := mem_iUnion₂.1 (cover (Y.pos_phase z))
    exact ⟨⟨t, m⟩, by rw [← h.real _ (-Y.pos z), h.comm, ← mul_div_assoc]; exact l⟩
  choose c l using this
  refine (eventually_ge_atTop T.card).mono fun C le => ⟨fun z => (T.equivFin (c z)).castLE le, fun a b e => ?_⟩
  have := l a
  rw [T.equivFin.injective (Fin.castLE_injective le e)] at this
  linarith [le_map_div_add_map_div s a (c b) b, map_div_rev s b (c b), l b]

theorem exists_primes [Integers.Large L] (N : Cover Θ Y) (lie : Y.Lie) : ∃ c > 0, ∀ᶠ x in atTop, ∃ P : Finset Nat.Primes,
    c * Real.exp x ≤ ∑ p ∈ P, Real.log p ∧ ∀ p ∈ P, |Real.log p - x| ≤ 1 ∧ ∀ z, IsFrobenius N p z → s z ≤ 1 := by
  obtain ⟨Fr, fr⟩ : ∃ Fr : ℕ → Y, ∀ p : Nat.Primes, IsFrobenius N p (Fr p) :=
    ⟨fun p => if h : p.Prime then frob N ⟨p, h⟩ else 1, fun p => by simp only [p.2, ↓reduceDIte]; exact isFrobenius_frob N p⟩
  obtain ⟨_, euler⟩ := (eventually_euler lie (.of_forall fr)).exists
  have pos : 0 < ∫ z, boxCutoff s 0 z := (h.continuous_boxCutoff 0).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (h.hasCompactSupport_boxCutoff 0) boxCutoff_nonneg
    (by simp [boxCutoff])
  obtain ⟨B, bad⟩ := ((eventually_cofinite.1 (eventually_conj N (.id Y) lie)).image fun p => Real.log p.1).bddAbove
  obtain ⟨c, p, l⟩ := exists_between pos
  refine ⟨c * Real.exp (-1), by positivity, ?_⟩
  filter_upwards [(euler.chebotarev _ (h.continuous_boxCutoff 0) (h.hasCompactSupport_boxCutoff 0) fun x y => by
    simp only [boxCutoff, h.comm x, Y.pos_mul, add_comm]).eventually_const_lt l, eventually_gt_atTop (B + 1)] with x many big
  have sum : Summable _ := by_contra fun n => (p.trans many).ne' (tsum_eq_zero_of_not_summable n)
  obtain ⟨P, l⟩ := (sum.hasSum.eventually_const_lt many).exists
  have near {p : Nat.Primes} (n : Real.log p / p * boxCutoff s 0 (Fr p * Y.real (-x)) ≠ 0) : |Real.log p - x| ≤ 1 ∧ s (Fr p) ≤ 1 := by
    simpa [box, Y.pos_mul, (fr p).pos, h.real, sub_eq_add_neg] using mem_box_of_boxCutoff_ne_zero (right_ne_zero_of_mul n)
  rw [← Finset.sum_filter_ne_zero] at l
  refine ⟨{p ∈ P | Real.log p / p * boxCutoff s 0 (Fr p * Y.real (-x)) ≠ 0}, ?_, fun p m => ?_⟩
  · grw [mul_assoc, ← Real.exp_add, l, Finset.sum_mul]
    refine Finset.sum_le_sum fun p m => ?_
    have le : Real.exp (-1 + x) ≤ p := (Real.exp_le_exp.2 (by linarith [(abs_le.1 (near (Finset.mem_filter.1 m).2).1).1])).trans
      (GaussianFoundations.Crossings.exp_log p).le
    grw [boxCutoff_le_one, le]; simp [p.2.ne_zero]
  · obtain ⟨a, b⟩ := near (Finset.mem_filter.1 m).2
    refine ⟨a, fun z k => ?_⟩
    obtain ⟨g, (rfl : z = _)⟩ := (by_contra fun n => by linarith [bad ⟨p, n, rfl⟩, (abs_le.1 a).1] :
      ∀ z z', IsFrobenius N p z → IsFrobenius N p z' → ∃ g, z' = g * z * g⁻¹) _ _ (fr p) k
    rwa [h.comm, inv_mul_cancel_left]

end IsMetric

variable [Integers.Large L]

theorem Gauge.comp {c' : Crossings N} (h : Gauge c'.𝓔 s C) (c : Crossings M) {f} (res : Restricts M N f) (lie : Y.Lie) : Gauge c.𝓔 (s.comp f.1) C := by
  have box {z r} : z ∈ box (s.comp f.1) r ↔ f z ∈ box s r := and_congr_left' (by rw [res.pos_eq])
  have {r} : (∃ A, Bump c'.𝓔 s r C A) → ∃ A, Bump c.𝓔 (s.comp f.1) r C A := fun ⟨A, a⟩ =>
    have t := c.tame_comp c' res lie a.tame
    ⟨_, t.1, t.2.trans_le a.energy, fun m => a.one_le (box.1 m), fun _ => a.le_two _, fun n => box.2 (a.mem n)⟩
  obtain ⟨k, n⟩ := h.net
  exact ⟨h.continuous.comp f.2, ⟨k ∘ f, fun a b e => by simpa using n _ _ e⟩, this h.narrow, this h.wide⟩

variable (Θ) in
def nearlySplit (C : ℕ) (P : Finset Nat.Primes) : Set (SubField L) := {F | ∃ (Y : Flow) (N : Cover Θ Y) (c : Crossings N) (s : _),
  N.field = F ∧ Y.Lie ∧ IsMetric s ∧ Gauge c.𝓔 s C ∧ ∀ p ∈ P, ∀ z, IsFrobenius N p z → s z ≤ 1}

theorem eventually_finite {c : ℝ} (p : 0 < c) (C : ℕ) : ∀ᶠ x in atTop, ∀ P : Finset Nat.Primes, c * Real.exp x ≤ ∑ p ∈ P, Real.log p →
    (∀ p ∈ P, |Real.log p - x| ≤ 1) → (nearlySplit Θ C P).Finite := by
  obtain ⟨m, big⟩ := exists_nat_gt (4 * Real.exp 1 * Real.exp 5 ^ 2 * 10 / c)
  obtain ⟨C', join⟩ := exists_gauge_ge C (2 ^ m)
  refine (eventually_le_volume p C').mp ((eventually_gt_atTop 1).mono fun x one small P many near => not_infinite.1 fun infinite => ?_)
  let F := (Fin.valEmbedding (n := 2 ^ m + 1)).trans (infinite.natEmbedding _)
  choose Y N k s field lie metric gauge split using fun i => (F i).2
  obtain ⟨⟨Z, M⟩, le⟩ := Maass.Legs.exists_cover_ge fun i => ⟨Y i, N i⟩
  choose q r using fun i => Motives.GaloisCurveConstruction.exists_restricts M (N i) (le i)
  have res (i) : Restricts M (N i) (q i).hom := ⟨le i, (q i).surjective, (q i).pos_hom, fun u _ m => (r i).act m u⟩
  obtain ⟨K⟩ : Nonempty (Crossings M) := inferInstance
  obtain ⟨S, g, sup⟩ := join _ fun i => (gauge i).comp K (res i) (lie i)
  have vol := small K.crosses g <| many.trans <| K.sum_log_le
    ((K.crosses.finite (Z.isCompact_setOf_pos_mem_Icc (x - 1) (x + 1)) (by simp [one.not_ge])).trans_le' (measure_mono fun z h => by
      have := abs_le.1 h.1; constructor <;> linarith [this.1, this.2])).ne
    fun p m z h => ⟨h.pos ▸ near p m, (sup ..).2 fun i => split i p m _ (h.restrict (res i))⟩
  obtain ⟨i, j, n, h⟩ := exists_pair (m := m) g.continuous (lt_of_mul_lt_mul_left (a := 4 * Real.exp 1 * Real.exp 5 ^ 2)
    (by linarith [(div_lt_iff₀ p).1 big, mul_le_mul_of_nonneg_left vol m.cast_nonneg]) (by positivity)) _ fun i z => (sup z _).1 le_rfl i
  have sub (i j) (h : ∀ z, Z.pos z = 0 → s i (q i z) = 0 → s j (q j z) ≤ 20) : (F j).1 ≤ F i := by
    have ker := (Subgroup.map_eq_bot_iff _).1 <| (metric j).small ((q i).hom.1.ker.map (q j).hom.1) <| by
      rintro _ ⟨z, (e : q i z = 1), rfl⟩
      have zero : Z.pos z = 0 := ((q i).pos_hom z).symm.trans ((congrArg _ e).trans (Y i).pos_one)
      exact ⟨((q j).pos_hom z).trans zero, h z zero (by simp [e])⟩
    rw [← field, ← field]
    exact fun _ _ _ x => (r i).mem.2 (((r j).mem.1 x).imp_right fun h u e => h u (ker e))
  exact n (F.injective (Subtype.ext ((sub j i fun z e => (h z e).2).antisymm (sub i j fun z e => (h z e).1))))

theorem countable_covers (Θ : Integers.Theta L) : {F | ∃ (Y : Flow) (N : Cover Θ Y), Y.Lie ∧ N.field = F}.Countable := by
  refine (countable_iUnion fun a : {a : ℕ × Finset Nat.Primes // (nearlySplit Θ a.1 a.2).Finite} => a.2.countable).mono ?_
  rintro _ ⟨Y, N, lie, rfl⟩
  obtain ⟨s, h⟩ := exists_metric lie
  obtain ⟨k⟩ : Nonempty (Crossings N) := inferInstance
  obtain ⟨C, g⟩ := h.exists_gauge k.𝓔
  obtain ⟨c, p, many⟩ := h.exists_primes N lie
  obtain ⟨x, ⟨P, l, near⟩, finite⟩ := (many.and (eventually_finite (Θ := Θ) p C)).exists
  exact mem_iUnion.2 ⟨⟨(C, P), finite P l fun p m => (near p m).1⟩, Y, N, k, s, rfl, lie, h, g, fun p m => (near p m).2⟩

theorem exists_absolute (Θ : Integers.Theta L) : ∃ (Z : Flow) (M : Cover Θ Z), IsAbsolute M := by
  have := (countable_covers Θ).to_subtype
  choose Y N _ e using fun F : {F | ∃ (Y : Flow) (N : Cover Θ Y), Y.Lie ∧ N.field = F} => F.2
  obtain ⟨⟨Z, M⟩, le⟩ := (eventually_countable_forall.2 fun F => Maass.Legs.eventually_le_covers (N F)).exists
  obtain ⟨Ω, cl⟩ := Maass.Legs.exists_isClosure Θ
  suffices M.field = Ω from ⟨Z, M, by rwa [IsAbsolute, this]⟩
  refine le_antisymm (le_closure_of_galois cl ⟨_, _, _, inferInstance, inferInstance, inferInstance, ⟨M.galExt⟩⟩) ?_
  intro ι (_ : Finite ι) X m
  obtain ⟨⟨_, M'⟩, m⟩ := (Maass.Legs.eventually_mem_covers cl m).exists
  refine (M.field.closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨Y, -, N, lie, -, -, A, a, d⟩ := M'.exists_lie m p
  exact ⟨A, le ⟨_, Y, N, lie, rfl⟩ ((e _).ge a), d⟩

instance : CountablyMany := ⟨countable_covers, exists_absolute⟩

end LanglandsGroupTheory.Countable
