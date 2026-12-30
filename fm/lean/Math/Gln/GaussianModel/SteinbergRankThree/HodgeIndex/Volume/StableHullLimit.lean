import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Stability
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.HullLimitsPrice

noncomputable section

namespace SteinbergRankThree.Hodge.Family
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓢} (𝓕 : Family V 𝓢) {X Y Z : ℕ → Sys Ω} {η Λ c ε : ℝ} {P : ℕ × Sys Ω × ℝ → Prop}

def term (X : ℕ → Sys Ω) (Λ : ℝ) (i : ℕ × Sys Ω × ℝ) : ℝ :=
  (i.2.1 * X i.1).hull V.const (i.2.2 * 𝓕.unit i.1 ^ 2 * Λ) / (i.2.2 * 𝓕.unit i.1 ^ 2)

def late : Filter (ℕ × Sys Ω × ℝ) :=
  (𝓝[>] (0 : ℝ)).bind fun η => (𝓕.𝒰 : Filter ℕ).bind fun n => (V.pads (η * 𝓕.unit n)).map (n, ·)

theorem eventually_iff_eventually_pads : (∀ᶠ i in 𝓕.late, P i) ↔ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), P (n, p) := .rfl

theorem eventually_of_forall_eventually_pads (h : ∀ η > 0, ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), P (n, p)) : ∀ᶠ i in 𝓕.late, P i :=
  𝓕.eventually_iff_eventually_pads.2 (eventually_nhdsWithin_of_forall h)

theorem pads_neBot (w : 0 < η) (n) : (V.pads (η * 𝓕.unit n)).NeBot := V.pads_neBot (mul_pos w (𝓕.unit_pos n))
theorem pad_over (w : 0 < η) (n) : ∀ᶠ p in V.pads (η * 𝓕.unit n), p.1.Over V.const V.field ∧ 0 < p.2 := V.pad_over (mul_pos w (𝓕.unit_pos n))

instance : 𝓕.late.NeBot := (frequently_true_iff_neBot _).1 fun h => by
  obtain ⟨η, h, w⟩ := ((𝓕.eventually_iff_eventually_pads.1 h).and self_mem_nhdsWithin).exists
  obtain ⟨n, h⟩ := h.exists
  have := 𝓕.pads_neBot w n
  simpa using h.exists

theorem tendsto_fst_ultrafilter : Tendsto Prod.fst 𝓕.late 𝓕.𝒰 :=
  fun _ h => 𝓕.eventually_of_forall_eventually_pads fun _ _ => Eventually.mono h fun _ h => .of_forall fun _ => h

theorem eventually_over_and_pos : ∀ᶠ i in 𝓕.late, i.2.1.Over V.const V.field ∧ 0 < i.2.2 := 𝓕.eventually_of_forall_eventually_pads fun _ w => .of_forall (𝓕.pad_over w)

variable {𝓕}

theorem isHull_term {i : ℕ × Sys Ω × ℝ} (x : V.const (X i.1).source) (p : i.2.1.Over V.const V.field ∧ 0 < i.2.2) : IsHull (𝓕.term X · i) :=
  isHull_sys (Sys.source_mem_mul p.1.source x) (mul_pos p.2 (𝓕.sq_unit_pos _))

section
variable (x : 𝓕.Sourced X) (w : 0 < η) (l : 0 ≤ Λ)
include x w l

theorem term_mem : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), 𝓕.term X Λ (n, p) ∈ Set.Icc 0 Λ :=
  Eventually.mono x fun n x => (𝓕.pad_over w n).mono fun p o => have i := isHull_term (𝓕 := 𝓕) (i := (n, p)) x o; ⟨i.nonneg l, i.le l⟩

theorem tendsto_limsup_term : Tendsto (fun n => limsup (fun p => 𝓕.term X Λ (n, p)) (V.pads (η * 𝓕.unit n))) 𝓕.𝒰 (𝓝 (𝓕.hullAt X η Λ)) :=
  𝓕.tendsto_lim (a := 0) (b := Λ) <| (term_mem x w l).mono fun n h => have := 𝓕.pads_neBot w n
    ⟨le_limsup_of_frequently_le (h.mono fun _ h => h.1).frequently ⟨Λ, h.mono fun _ h => h.2⟩,
      limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (h.mono fun _ h => h.1)) (h.mono fun _ h => h.2)⟩

theorem hullAt_le_of_eventually (h : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), 𝓕.term X Λ (n, p) ≤ c) : 𝓕.hullAt X η Λ ≤ c := by
  refine le_of_tendsto (tendsto_limsup_term x w l) ?_
  filter_upwards [term_mem x w l, h] with n m
  have := 𝓕.pads_neBot w n
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (m.mono fun _ h => h.1))

theorem eventually_term_lt (h : 𝓕.hullAt X η Λ < c) : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), 𝓕.term X Λ (n, p) < c := by
  filter_upwards [term_mem x w l, (tendsto_limsup_term x w l).eventually_lt_const h] with n m h
  exact eventually_lt_of_limsup_lt h ⟨Λ, m.mono fun _ h => h.2⟩

theorem le_hullAt_of_frequently (h : ∀ᶠ n in 𝓕.𝒰, ∃ᶠ p in V.pads (η * 𝓕.unit n), c ≤ 𝓕.term X Λ (n, p)) : c ≤ 𝓕.hullAt X η Λ :=
  not_lt.1 fun lt => let ⟨_, a, b⟩ := (h.and (eventually_term_lt x w l lt)).exists; a (b.mono fun _ => not_le.2)

theorem le_hullAt_of_eventually (h : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), c ≤ 𝓕.term X Λ (n, p)) : c ≤ 𝓕.hullAt X η Λ :=
  le_hullAt_of_frequently x w l (h.mono fun n h => have := 𝓕.pads_neBot w n; h.frequently)

theorem hullAt_nonneg : 0 ≤ 𝓕.hullAt X η Λ := le_hullAt_of_eventually x w l ((term_mem x w l).mono fun _ h => h.mono fun _ h => h.1)
theorem price_hullAt_le_parameter₂ : 𝓕.hullAt X η Λ ≤ Λ := hullAt_le_of_eventually x w l ((term_mem x w l).mono fun _ h => h.mono fun _ h => h.2)

theorem hull_le_hullAt : 𝓕.hull X Λ ≤ 𝓕.hullAt X η Λ :=
  ciInf_le (f := fun η : Set.Ioi (0 : ℝ) => 𝓕.hullAt X η Λ) ⟨0, Set.forall_mem_range.2 fun η => hullAt_nonneg x η.2 l⟩ ⟨η, w⟩

end

theorem hullAt_congr (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.hullAt X = 𝓕.hullAt Y :=
  funext₂ fun _ _ => 𝓕.lim_congr (e.mono fun _ e => by rw [e])

theorem hull_congr (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.hull X = 𝓕.hull Y := by unfold hull; rw [hullAt_congr e]

variable [Complete Ω]

variable (𝓕) in
theorem eventually_controls (e : 0 < ε) : ∃ δ > 0, ∀ η > 0, ∀ η' ∈ Set.Ioc 0 (δ * η), ∀ᶠ n in 𝓕.𝒰, ∀ Z, V.Width Z (δ * η * 𝓕.unit n) →
    ∀ᶠ p in V.pads (η * 𝓕.unit n), ∀ᶠ q in V.pads (η' * 𝓕.unit n), V.Controls ε p (q.1 * Z, q.2) :=
  have := 𝓕.scales
  (V.stable e 𝓢).imp fun δ ⟨d, h⟩ => ⟨d, fun η w η' ⟨a, b⟩ =>
    (𝓕.large.eventually (V.mul_scale w (h (η' / η) ⟨div_pos a w, (div_le_iff₀ w).2 b⟩))).mono fun n h => by
      simpa only [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt w)] using h⟩

variable (𝓕) in
theorem hullAt_mul_le_term (e : 0 < ε) : ∃ δ > 0, ∀ η > 0, ∀ η' ∈ Set.Ioc 0 (δ * η), ∀ X Z, 𝓕.Sourced X →
    (∀ᶠ n in 𝓕.𝒰, V.Narrow (Z n) (δ * η * 𝓕.unit n) δ) → ∀ Λ ≥ 0,
      ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), 𝓕.hullAt (X * Z) η' Λ - ε * Λ ≤ 𝓕.term X Λ (n, p) := by
  obtain ⟨δ, d, h⟩ := 𝓕.eventually_controls (ε := ε / 3) (by positivity)
  refine ⟨min δ (ε / 3), by positivity, fun η w η' ⟨w', le⟩ X Z x z Λ l => ?_⟩
  have s : 𝓕.Sourced (X * Z) := x.mul (z.mono fun _ z => z.1.source)
  obtain rfl | l0 := l.le.eq_or_lt
  · exact (term_mem x w l).mono fun _ h => h.mono fun _ h => by linarith [h.1, price_hullAt_le_parameter₂ s w' l]
  by_contra no
  suffices 𝓕.hullAt (X * Z) η' Λ ≤ 𝓕.hullAt (X * Z) η' Λ - ε * Λ / 3 by linarith [mul_pos e l0]
  refine hullAt_le_of_eventually s w' l ?_
  filter_upwards [Ultrafilter.eventually_not.2 no, h η w η' ⟨w', by grw [le, min_le_left]⟩, x, z] with n no h x ⟨_, G, g, c⟩
  have u := 𝓕.unit_pos n
  obtain ⟨p, no, h, op⟩ := ((not_eventually.1 no).and_eventually ((h G (V.width_mono g (by grw [min_le_left]))).and (𝓕.pad_over w n))).exists
  filter_upwards [h, 𝓕.pad_over w' n] with q h ⟨oq, q0⟩
  have a := h.hull_le (Λ := 𝓕.unit n ^ 2 * Λ) op ⟨oq.mul (V.width_over g), q0⟩ x (by positivity) (by positivity)
  have b : (q.1 * (X n * Z n)).hull V.const (q.2 * (𝓕.unit n ^ 2 * Λ)) ≤
      (q.1 * G * X n).hull V.const (q.2 * (𝓕.unit n ^ 2 * Λ)) + ε / 3 * (q.2 * (𝓕.unit n ^ 2 * Λ)) := by
    obtain r | r := (X n).rank_nonneg.eq_or_lt'
    · simp only [Sys.hull, Sys.rank_mul, r, mul_zero, zero_mul, div_zero]; positivity
    convert c.mono (min_le_right ..) (q.1 * X n) (oq.top.mul ⟨x, trivial, r⟩) (q.2 * (𝓕.unit n ^ 2 * Λ)) (by positivity) using 2 <;> ac_rfl
  have := op.2
  simp only [term, not_le, Pi.mul_apply, mul_assoc p.2, mul_assoc q.2] at no a ⊢
  linear_combination (norm := (apply le_of_eq; field)) (a + b / q.2) / 𝓕.unit n ^ 2 + no.le

variable (𝓕) in
theorem hullAt_mul_le (e : 0 < ε) : ∃ δ > 0, ∀ η > 0, ∀ η' ∈ Set.Ioc 0 (δ * η), ∀ X Z, 𝓕.Sourced X →
    (∀ᶠ n in 𝓕.𝒰, V.Narrow (Z n) (δ * η * 𝓕.unit n) δ) → ∀ Λ ≥ 0, 𝓕.hullAt (X * Z) η' Λ ≤ 𝓕.hullAt X η Λ + ε * Λ :=
  (𝓕.hullAt_mul_le_term e).imp fun _ ⟨d, h⟩ => ⟨d, fun η w η' w' X Z x z Λ l =>
    sub_le_iff_le_add.1 (le_hullAt_of_eventually x w l (h η w η' w' X Z x z Λ l))⟩

theorem eventually_hullAt_mul_le (x : 𝓕.Sourced X) (l : 0 ≤ Λ) (e : 0 < ε) : ∃ δ > 0, ∀ η ∈ Set.Ioc 0 δ, ∀ Z : ℕ → Sys Ω,
    (∀ᶠ n in 𝓕.𝒰, V.Narrow (Z n) (δ * 𝓕.unit n) δ) → 𝓕.hullAt (X * Z) η Λ < 𝓕.hull X Λ + ε := by
  obtain ⟨⟨η, w⟩, lt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (𝓕.hull X Λ) (half_pos e))
  obtain ⟨θ, t, lt'⟩ := exists_pos_mul_lt (half_pos e) Λ
  obtain ⟨δ, d, h⟩ := 𝓕.hullAt_mul_le t
  refine ⟨min (δ * η) δ, lt_min (mul_pos d w) d, fun η' w' Z z => ?_⟩
  linarith [h η w η' ⟨w'.1, w'.2.trans (min_le_left ..)⟩ X Z x
    (z.mono fun n z => z.mono (mul_le_mul_of_nonneg_right (min_le_left ..) (𝓕.unit_pos n).le) (min_le_right ..)) Λ l]

theorem tendsto_hullAt (x : 𝓕.Sourced X) (l : 0 ≤ Λ) : Tendsto (𝓕.hullAt X · Λ) (𝓝[>] 0) (𝓝 (𝓕.hull X Λ)) := by
  refine tendsto_order.2 ⟨fun c lt => eventually_nhdsWithin_of_forall fun η w => lt.trans_le (hull_le_hullAt x w l), fun c lt => ?_⟩
  obtain ⟨δ, d, h⟩ := eventually_hullAt_mul_le x l (sub_pos.2 lt)
  filter_upwards [Ioc_mem_nhdsGT d] with η w
  simpa using h η w 1 (.of_forall fun n => .one (mul_pos d (𝓕.unit_pos n)).le d.le)

theorem eventually_lt_term (x : 𝓕.Sourced X) (w : 0 < η) (l : 0 ≤ Λ) (lt : c < 𝓕.hull X Λ) :
    ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), c < 𝓕.term X Λ (n, p) := by
  obtain ⟨θ, t, lt'⟩ := exists_pos_mul_lt (sub_pos.2 lt) Λ
  obtain ⟨δ, d, h⟩ := 𝓕.hullAt_mul_le_term t
  have z := mul_pos d w
  refine (h η w _ ⟨z, le_rfl⟩ X 1 x (.of_forall fun n => .one (mul_pos z (𝓕.unit_pos n)).le d.le) Λ l).mono fun n h => h.mono fun p h => ?_
  rw [mul_one] at h
  linarith [hull_le_hullAt x z l]

theorem tendsto_term (x : 𝓕.Sourced X) (l : 0 ≤ Λ) : Tendsto (𝓕.term X Λ) 𝓕.late (𝓝 (𝓕.hull X Λ)) := by
  refine tendsto_order.2 ⟨fun c lt => 𝓕.eventually_of_forall_eventually_pads fun η w => eventually_lt_term x w l lt, fun c lt => 𝓕.eventually_iff_eventually_pads.2 ?_⟩
  filter_upwards [(tendsto_hullAt x l).eventually_lt_const lt, self_mem_nhdsWithin] with η h w using eventually_term_lt x w l h

end SteinbergRankThree.Hodge.Family
