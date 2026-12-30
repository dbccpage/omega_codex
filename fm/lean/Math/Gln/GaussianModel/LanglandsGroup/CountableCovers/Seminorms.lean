import Gln.GaussianModel.LanglandsGroup.CountableCovers.WeilInequality

namespace LanglandsGroupTheory.Countable
open GaussianFoundations GaussianFoundations.Zeros MeasureTheory Set Filter Topology

variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {A B : Z → ℝ} {s s' : GroupSeminorm Z} {z z' : Z} {r r' : ℝ} {C C' : ℕ}

def box (s : GroupSeminorm Z) (r : ℝ) : Set Z := {z | |Z.pos z| ≤ r ∧ s z ≤ r}

theorem box_mono (l : r ≤ r') : box s r ⊆ box s r' := fun _ h => ⟨h.1.trans l, h.2.trans l⟩

theorem mem_box_sup : z ∈ box (s ⊔ s') r ↔ z ∈ box s r ∧ z ∈ box s' r := by simp [box]; tauto

theorem mul_mem_box (h : z ∈ box s r) (k : z' ∈ box s r') : z * z' ∈ box s (r + r') :=
  ⟨Z.pos_mul .. ▸ (abs_add_le ..).trans (add_le_add h.1 k.1), (map_mul_le_add ..).trans (add_le_add h.2 k.2)⟩

theorem isCompact_box (c : Continuous s) (r) : IsCompact (box s r) := by
  simp only [box, abs_le]; exact (Z.isCompact_setOf_pos_mem_Icc (-r) r).inter_right (isClosed_le c (continuous_const (y := r)))

theorem volume_abs_pos_le (r : ℝ) : volume {z | |Z.pos z| ≤ r} = .ofReal (2 * r) := by simp only [abs_le, Z.volume_pos_mem_Icc]; congr 1; ring

theorem volume_le_of_subset {T : Set Z} (p : 0 ≤ r) (h : ∀ z ∈ T, |Z.pos z| ≤ r) : volume.real T ≤ 2 * r :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono h).trans (volume_abs_pos_le r).le)

structure Bump (𝓔 : Energy Z) (s : GroupSeminorm Z) (r : ℝ) (C : ℕ) (A : Z → ℝ) : Prop where
  tame : 𝓔.Tame A
  energy : 𝓔.E A ≤ C
  one_le {z : Z} : z ∈ box s r → 1 ≤ A z
  le_two (z : Z) : A z ≤ 2
  mem {z : Z} : A z ≠ 0 → z ∈ box s (r + 1)

namespace Bump
variable (h : Bump 𝓔 s r C A)
include h

theorem mono (l : C ≤ C') : Bump 𝓔 s r C' A := { h with energy := h.energy.trans (mod_cast l) }

theorem le_mass (c : Continuous s) : volume.real (box s r) ≤ mass A := by
  rw [← integral_indicator_one (isCompact_box c r).measurableSet]
  exact integral_mono_of_nonneg (.of_forall (indicator_nonneg fun _ _ => zero_le_one)) h.tame.integrable
    (.of_forall (indicator_le' (fun _ => h.one_le) fun z _ => h.tame.nonneg z))

variable (l : r ≤ 4)
include l

theorem mem_five (n : A z ≠ 0) : z ∈ box s 5 := box_mono (by linarith) (h.mem n)

theorem mass_le (c : Continuous s) : mass A ≤ 2 * volume.real (box s 5) := by
  have k := isCompact_box c 5
  rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ k.measurableSet]
  exact integral_mono h.tame.integrable ((integrable_indicator_iff k.measurableSet).2 (integrableOn_const k.measure_ne_top))
    (le_indicator (fun z _ => h.le_two z) fun z n => (not_not.1 (mt (h.mem_five l) n)).le)

theorem comass_le : comass A ≤ Real.exp 5 * mass A := by
  rw [mass, ← integral_const_mul]
  refine integral_mono h.tame.integrable_exp (h.tame.integrable.const_mul _) fun z => ?_
  by_cases n : A z = 0
  · simp [n]
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (le_of_abs_le (h.mem_five l n).1)) (h.tame.nonneg z)

theorem mass_le_comass : mass A ≤ Real.exp 5 * comass A := by
  rw [comass, ← integral_const_mul]
  refine integral_mono h.tame.integrable (h.tame.integrable_exp.const_mul _) fun z => ?_
  by_cases n : A z = 0
  · simp [n]
  simp only [← mul_assoc, Flow.exp, ← Real.exp_add]
  exact le_mul_of_one_le_left (h.tame.nonneg z) (Real.one_le_exp (by linarith [(abs_le.1 (h.mem_five l n).1).1]))

theorem mass_le_twenty (c : Continuous s) : mass A ≤ 20 := by
  linarith [h.mass_le l c, volume_le_of_subset (T := box s 5) (by norm_num) fun _ m => m.1]

theorem abs_pos_le (m : z ∈ tsupport A) : |Z.pos z| ≤ 5 :=
  closure_minimal (t := {z | |Z.pos z| ≤ 5}) (fun _ n => (h.mem_five l n).1) (isClosed_le (by fun_prop) continuous_const) m

theorem inf (k : Bump 𝓔 s' r C' B) (c : Continuous s) (c' : Continuous s') : Bump 𝓔 (s ⊔ s') r (C + C' + ⌈3200 * Real.exp 5⌉₊) (A ⊓ B) where
  tame := h.tame.inf k.tame
  one_le m := le_inf (h.one_le (mem_box_sup.1 m).1) (k.one_le (mem_box_sup.1 m).2)
  le_two z := inf_le_left.trans (h.le_two z)
  mem {z} n := have p := lt_inf_iff.1 (((h.tame.inf k.tame).nonneg z).lt_of_ne' n); mem_box_sup.2 ⟨h.mem p.1.ne', k.mem p.2.ne'⟩
  energy := by
    have a := h.tame; have b := k.tame
    have {F} (f : 𝓔.Tame F) (le : F ≤ A + B) : mass F * comass F ≤ (20 + 20) * (Real.exp 5 * 20 + Real.exp 5 * 20) := by
      refine mul_le_mul ((integral_mono f.integrable (a.add b).integrable le).trans ((a.mass_add b).trans_le ?_))
        ((integral_mono f.integrable_exp (a.add b).integrable_exp fun z => mul_le_mul_of_nonneg_left (le z) (Z.exp_pos z).le).trans
          ((a.comass_add b).trans_le ?_)) (comass_nonneg f.nonneg) (by norm_num)
      · grw [h.mass_le_twenty l c, k.mass_le_twenty l c']
      · grw [h.comass_le l, k.comass_le l, h.mass_le_twenty l c, k.mass_le_twenty l c']
    have le : A ⊔ B ≤ A + B := sup_le (le_add_of_nonneg_right b.nonneg) (le_add_of_nonneg_left a.nonneg)
    push_cast
    linarith [(𝓔.lattice a.1 b.1).2.2, this (a.sup b) le, this (a.inf b) (inf_le_sup.trans le), 𝓔.nonneg (a.sup b).1, h.energy, k.energy,
      Nat.le_ceil (3200 * Real.exp 5), mul_nonneg (mass_nonneg a.nonneg) (comass_nonneg a.nonneg),
      mul_nonneg (mass_nonneg b.nonneg) (comass_nonneg b.nonneg)]

end Bump

structure Gauge (𝓔 : Energy Z) (s : GroupSeminorm Z) (C : ℕ) : Prop where
  continuous : Continuous s
  net : ∃ c : Z → Fin C, ∀ a b, c a = c b → s (a / b) ≤ 1
  narrow : ∃ α, Bump 𝓔 s 1 C α
  wide : ∃ ψ, Bump 𝓔 s 4 C ψ

theorem Gauge.sup (h : Gauge 𝓔 s C) (k : Gauge 𝓔 s' C') : Gauge 𝓔 (s ⊔ s') (C * C' + (C + C' + ⌈3200 * Real.exp 5⌉₊)) := by
  obtain ⟨co, ⟨c, n⟩, ⟨α, a⟩, ⟨ψ, b⟩⟩ := h
  obtain ⟨co', ⟨c', n'⟩, ⟨α', a'⟩, ⟨ψ', b'⟩⟩ := k
  refine ⟨co.sup co', ⟨fun z => Fin.castAdd _ (finProdFinEquiv (c z, c' z)), fun a b e => ?_⟩,
    ⟨_, (a.inf (by norm_num) a' co co').mono le_add_self⟩, ⟨_, (b.inf le_rfl b' co co').mono le_add_self⟩⟩
  have := Prod.ext_iff.1 (finProdFinEquiv.injective (Fin.castAdd_injective _ _ e))
  exact sup_le (n a b this.1) (n' a b this.2)

theorem exists_gauge_ge (C n : ℕ) : ∃ C', ∀ {Z : Flow} {𝓔 : Energy Z} (s : Fin (n + 1) → GroupSeminorm Z), (∀ i, Gauge 𝓔 (s i) C) →
    ∃ S, Gauge 𝓔 S C' ∧ ∀ z r, S z ≤ r ↔ ∀ i, s i z ≤ r := by
  induction n with
  | zero => exact ⟨C, fun s h => ⟨_, h 0, by simp⟩⟩
  | succ n ih =>
    obtain ⟨C', ih⟩ := ih
    exact ⟨_, fun s h => (ih _ fun i => h i.succ).elim fun S k => ⟨_, (h 0).sup k.1, fun z r => by rw [Fin.forall_fin_succ, ← k.2]; simp⟩⟩

theorem Gauge.one_le_volume (h : Gauge 𝓔 s C) : 1 ≤ C * volume.real (box s 1) := by
  obtain ⟨c, n⟩ := h.net
  have each (i) : volume {z | Z.pos z ∈ Icc 0 1 ∧ c z = i} ≤ volume (box s 1) := by
    obtain e | ⟨b, m, rfl⟩ := eq_empty_or_nonempty {z | Z.pos z ∈ Icc 0 1 ∧ c z = i}
    · rw [e]; simp
    refine le_trans (measure_mono fun a k => ?_) (measure_preimage_mul_right _ b⁻¹ _).le
    rw [mem_preimage, ← div_eq_mul_inv]
    exact ⟨by rw [Z.pos_div, abs_le]; constructor <;> linarith [m.1, m.2, k.1.1, k.1.2], n _ _ k.2⟩
  have : 1 ≤ C * volume (box s 1) := calc
    _ = volume {z | 0 ≤ Z.pos z ∧ Z.pos z ≤ 1} := by simp [Z.volume_pos_mem_Icc]
    _ ≤ volume (⋃ i, {z | Z.pos z ∈ Icc 0 1 ∧ c z = i}) := measure_mono fun z m => mem_iUnion.2 ⟨_, m, rfl⟩
    _ ≤ _ := (measure_iUnion_fintype_le ..).trans ((Finset.sum_le_sum fun i _ => each i).trans (by simp))
  simpa [Measure.real] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (isCompact_box h.continuous 1).measure_ne_top) this

theorem eventually_le_volume {c : ℝ} (p : 0 < c) (C : ℕ) : ∀ᶠ x in atTop, ∀ {Z : Flow} {𝓔 : Energy Z} {κ s}, 𝓔.Crosses κ → Gauge 𝓔 s C →
    c * Real.exp x ≤ κ.real {z | |Z.pos z - x| ≤ 1 ∧ s z ≤ 1} → c ≤ 4 * Real.exp 1 * Real.exp 5 ^ 2 * volume.real (box s 5) := by
  set K := Real.exp 5 * C
  obtain ⟨t, pt, small⟩ := exists_pos_mul_lt (div_pos p four_pos) (K * Real.exp 1 * C)
  filter_upwards [eventually_gt_atTop 11, (Real.tendsto_exp_atTop.const_mul_atTop (div_pos p four_pos)).eventually_ge_atTop (20 + K * (C / t))]
    with x big large Z 𝓔 κ s k g many
  obtain ⟨u, near, unit⟩ := nonempty_of_measureReal_ne_zero (many.trans_lt' (by positivity)).ne'
  obtain ⟨α, a⟩ := g.narrow
  obtain ⟨ψ, b⟩ := g.wide
  have l : (1 : ℝ) ≤ 4 := by norm_num
  rw [abs_le] at near
  have w := weil (u := u) (T := {z | |Z.pos z - x| ≤ 1 ∧ s z ≤ 1}) k a.tame b.tame (disjoint_left.2 fun z m n => by
    rw [tsupport_shift] at n
    have := (abs_le.1 (b.abs_pos_le le_rfl n)).1
    simp only [Z.pos_mul, Z.pos_inv] at this
    linarith [le_of_abs_le (a.abs_pos_le l m), near.1]) pt fun θ m σ n => b.one_le <| mul_assoc σ .. ▸
      box_mono (by norm_num) (mul_mem_box (r' := 2) (a.mem n) ⟨by
        have := abs_le.1 m.1
        rw [Z.pos_mul, Z.pos_inv, abs_le]; constructor <;> linarith [this.1, this.2, near.1, near.2], by
        linarith [map_mul_le_add s θ u⁻¹, map_inv_eq_map s u, m.2]⟩)
  have one : 1 ≤ K * comass α := by
    grw [g.one_le_volume, a.le_mass g.continuous, a.mass_le_comass l]; exact le_of_eq (by ring)
  have pos : 0 < comass α := pos_of_mul_pos_right (one_pos.trans_le one) (by positivity)
  have e : Z.exp u ≤ Real.exp 1 * Real.exp x := Real.exp_add .. ▸ Real.exp_le_exp.2 (by linarith [near.2])
  have := mass_nonneg a.tame.nonneg; have := comass_nonneg b.tame.nonneg; have := 𝓔.nonneg b.tame.1
  grw [← many, e, a.mass_le_comass l, b.mass_le_twenty le_rfl g.continuous, b.comass_le le_rfl, b.mass_le le_rfl g.continuous, a.energy, b.energy] at w
  have rest := le_mul_of_one_le_left (by positivity : 0 ≤ C / t + t * (Real.exp 1 * Real.exp x) * C) one
  refine le_of_mul_le_mul_left ?_ (mul_pos pos (Real.exp_pos x))
  linarith [mul_le_mul_of_nonneg_left large pos.le, mul_le_mul_of_nonneg_left small.le (mul_pos pos (Real.exp_pos x)).le]

theorem exists_centres (c : Continuous s) {m : ℕ} (big : 10 < m * volume.real (box s 5)) :
    ∃ T : Finset Z, T.card < m ∧ ∀ h, Z.pos h = 0 → ∃ t ∈ T, s (t⁻¹ * h) ≤ 10 := by
  classical
  by_contra! far
  have (k) (l : k ≤ m) : ∃ T : Finset Z, T.card = k ∧ (∀ t ∈ T, Z.pos t = 0) ∧ (T : Set Z).PairwiseDisjoint fun t => (t⁻¹ * ·) ⁻¹' box s 5 := by
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨T, rfl, z, d⟩ := ih (by omega)
      obtain ⟨h, e, f⟩ := far T l
      refine ⟨insert h T, Finset.card_insert_of_notMem fun m => by simpa using (f h m).trans' (by norm_num : (0 : ℝ) < 10), by simpa [e], ?_⟩
      rw [Finset.coe_insert]
      refine d.insert fun t m _ => disjoint_left.2 fun z a b => (f t m).not_ge ?_
      rw [show t⁻¹ * h = t⁻¹ * z * (h⁻¹ * z)⁻¹ by group]
      linarith [map_mul_le_add s (t⁻¹ * z) (h⁻¹ * z)⁻¹, map_inv_eq_map s (h⁻¹ * z), a.2, b.2]
  obtain ⟨T, rfl, z, d⟩ := this m le_rfl
  have k := isCompact_box c 5
  have := volume_le_of_subset (T := ⋃ t ∈ T, (t⁻¹ * ·) ⁻¹' box s 5) (r := 5) (by norm_num) fun x m => by
    obtain ⟨t, m, b⟩ := mem_iUnion₂.1 m
    simpa [z t m] using b.1
  rw [measureReal_biUnion_finset d (fun _ _ => k.measurableSet.preimage (by fun_prop)) fun _ _ => by simpa using k.measure_ne_top] at this
  simp only [Measure.real, measure_preimage_mul, Finset.sum_const, nsmul_eq_mul] at this big
  linarith

theorem exists_pair (c : Continuous s) {m : ℕ} (big : 10 < m * volume.real (box s 5)) (f : Fin (2 ^ m + 1) → GroupSeminorm Z) (l : ∀ i z, f i z ≤ s z) :
    ∃ i j, i ≠ j ∧ ∀ h, Z.pos h = 0 → (f i h = 0 → f j h ≤ 20) ∧ (f j h = 0 → f i h ≤ 20) := by
  classical
  obtain ⟨T, few, near⟩ := exists_centres c big
  obtain ⟨i, j, n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i (t : T) => f i t ≤ 10) (by
    simpa using Nat.pow_le_pow_right two_pos few.le)
  refine ⟨i, j, n, fun h z => ?_⟩
  obtain ⟨t, m, d⟩ := near h z
  have same := iff_of_eq (congrFun e ⟨t, m⟩)
  have a (i) : f i h ≤ f i t + 10 := by simpa using (map_mul_le_add (f i) t (t⁻¹ * h)).trans (add_le_add le_rfl ((l i _).trans d))
  have b (i) : f i t ≤ f i h + 10 := by
    simpa using (map_mul_le_add (f i) h (t⁻¹ * h)⁻¹).trans (add_le_add le_rfl ((map_inv_eq_map ..).trans_le ((l i _).trans d)))
  exact ⟨fun z => by linarith [a j, same.1 (by linarith [b i])], fun z => by linarith [a i, same.2 (by linarith [b j])]⟩

end LanglandsGroupTheory.Countable
