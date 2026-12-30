import Gln.Reciprocity.FontaineMazur.Local.Transport.Hypotheses
import Gln.Reciprocity.FontaineMazur.WittVectors.Ground

noncomputable section

open MeasureTheory Set Real Filter Topology Function FontaineMazurTheory.Fine
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Local

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} [Registers G] (T : Sites K Λ) {q : ℕ}
  {V : ℕ → Type} [∀ k, Finite (V k)]

variable {T} in
theorem Sites.IsBand.smul_pos {A} (h : T.IsBand q A) {δ : ℝ} (pos : 0 < δ) : 0 < δ • T.depth A :=
  (smul_nonneg pos.le h.depth_pos.le).lt_of_ne' (smul_ne_zero pos.ne' h.depth_pos.ne')

namespace Transport

variable {W : Type} [Finite W] [Nonempty W] (y x : G.points.Point W) {δ δ' : ℝ} {A B : Set T.Place}

def surplus (δ : ℝ) (A : Set T.Place) : ℝ :=
  pairing (δ • T.depth A) (Registers.Point.filt y) (Registers.Point.filt x) / δ - volume.real A * ⟪y, x⟫

theorem surplus_eq (h : T.IsBand q A) (pos : 0 < δ) :
    surplus T y x δ A = volume.real A * ((G.pairingAt (δ • T.depth A)).pair y x - ⟪y, x⟫) := by
  have := h.real_pos
  rw [Ground.pairingAt_pair (h.smul_pos pos), size_smul, h.size_depth, surplus]
  field_simp

theorem surplus_nonneg (hq : q.Prime) (pos : 0 < δ) (hA : MeasurableSet A) (sub : A ⊆ {v | T.prime v = q}) :
    0 ≤ surplus T y x δ A := by
  by_cases null : volume A = 0
  · have : T.depth A = 0 := by
      rw [← T.chart.map_zero]
      exact (T.chart.congr_ae (integrable_zero ..) (indicator_meas_zero null).symm).symm
    have zero := pairing_add_depth (inf_idem (0 : Λ)) (Registers.Point.filt y) (Registers.Point.filt x)
    simp only [add_zero, left_eq_add] at zero
    simp [surplus, this, Measure.real, null, zero]
  · rw [surplus_eq T y x ⟨hq, hA, sub, null⟩ pos]
    exact mul_nonneg measureReal_nonneg (sub_nonneg.2 (Traces.Points.Pairing.inner_le_pair ..))

theorem surplus_union (pos : 0 < δ) (hA : MeasurableSet A) (hB : MeasurableSet B) (fin : volume (A ∪ B) ≠ ⊤)
    (dj : Disjoint A B) : surplus T y x δ (A ∪ B) = surplus T y x δ A + surplus T y x δ B := by
  have fA := ne_top_of_le_ne_top fin (measure_mono subset_union_left)
  have fB := ne_top_of_le_ne_top fin (measure_mono subset_union_right)
  have iA : Integrable (A.indicator fun _ => δ) := (integrable_indicator_iff hA).2 (integrableOn_const fA)
  have iB : Integrable (B.indicator fun _ => δ) := (integrable_indicator_iff hB).2 (integrableOn_const fB)
  simp only [surplus, Sites.depth, ← T.chart.indicator_const hA fA, ← T.chart.indicator_const hB fB,
    ← T.chart.indicator_const (hA.union hB) fin]
  rw [indicator_union_of_disjoint dj, T.chart.fun_add iA iB, pairing_add_depth, measureReal_union dj hB fA fB]
  · ring
  refine T.chart.inf_eq_zero iA iB (funext fun v => ?_)
  by_cases a : v ∈ A
  · simp [a, dj.notMem_of_mem_left a, pos.le]
  · by_cases b : v ∈ B <;> simp [a, b, pos.le]

theorem sum_surplus_le (hq : q.Prime) (pos : 0 < δ) (t : Finset ℕ) {A : ℕ → Set T.Place} (dj : Pairwise (Disjoint on A))
    (hB : MeasurableSet B) (sub : B ⊆ {v | T.prime v = q}) (hA : ∀ i ∈ t, MeasurableSet (A i) ∧ A i ⊆ B) :
    ∑ i ∈ t, surplus T y x δ (A i) ≤ surplus T y x δ B := by
  induction t using Finset.induction generalizing B with
  | empty => exact surplus_nonneg T y x hq pos hB sub
  | insert i t out ih =>
    obtain ⟨⟨meas, le⟩, rest⟩ := Finset.forall_mem_insert .. |>.1 hA
    have := surplus_union T y x pos meas (hB.diff meas)
    rw [union_diff_cancel le] at this
    rw [Finset.sum_insert out, this (ne_top_of_le_ne_top (T.isBand_over hq).ne_top (measure_mono sub)) disjoint_sdiff_right,
      add_le_add_iff_left]
    exact ih (hB.diff meas) (fun _ h => sub h.1) fun j hj =>
      ⟨(rest j hj).1, subset_diff.2 ⟨(rest j hj).2, dj (ne_of_mem_of_not_mem hj out)⟩⟩

end Transport

open Transport

theorem Sites.generic_pair [∀ k, Nonempty (V k)] (test y : ∀ k, ℝ → G.points.Point (V k)) (u₀ : ℕ → ℝ)
    (h : ∀ s : Situation T q, (∀ k, u₀ k ≤ s.u k) → s.scale.Small fun k =>
      (G.pairingAt (s.δ k • T.primes q)).pair (test k (s.u k)) (y k (s.u k)) - ⟪test k (s.u k), y k (s.u k)⟫) :
    ∀ᶠ s in T.generic q, s.scale.Small fun k =>
      (s.pairing G k).pair (test k (s.u k)) (y k (s.u k)) - ⟪test k (s.u k), y k (s.u k)⟫ := by
  by_cases hq : q.Prime
  swap
  · exact .of_forall fun s => (hq (s.isBand 0).prime).elim
  have all := T.isBand_over hq
  let ex (k : ℕ) u := surplus T (test k u) (y k u) (exp (u - 1 - √k))
  have key (ε : ℝ) (pos : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ u ≥ u₀ k, ex k u {v | T.prime v = q} ≤ ε * k := by
    by_contra! bad
    obtain ⟨U, le⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 bad)
    obtain ⟨u, hu⟩ := Eventually.choice (le_principal_iff.1 (le.trans inf_le_right))
    let s : Situation T q := ⟨U, le.trans inf_le_left, fun k => max (u₀ k) (u k), _, fun _ => le_rfl,
      fun k => by simp, _, fun _ => all⟩
    obtain ⟨k, ⟨ge, lt⟩, small⟩ := (hu.and ((h s fun _ => le_max_left ..).const_mul _ all.real_pos.le ε pos)).exists
    simp only [ex, surplus_eq T _ _ all (exp_pos _), Sites.depth, T.chart_prime hq] at lt
    simp only [s, max_eq_right ge] at small
    exact lt.not_ge small
  refine ⟨⟨u₀, 0, fun _ => measurable_const, ex, fun k u A h => surplus_nonneg T _ _ hq (exp_pos _) h.measurableSet h.subset,
    fun ε pos => (key ε pos).mono fun k h u le t A hA dj => (h u le).trans' ?_⟩, fun s m => m.excess.mono fun k => ?_⟩
  · exact sum_surplus_le T _ _ hq (exp_pos _) t dj all.measurableSet all.subset fun i hi => ⟨(hA i hi).2, (hA i hi).3⟩
  rw [le_div_iff₀' (s.isBand k).real_pos]
  exact (surplus_eq T _ _ (s.isBand k) (s.δ_pos k)).ge.trans (sub_le_sub_right
    (antitoneOn_pairing_div (s.isBand k).depth_pos.le _ _ (exp_pos _) (s.δ_pos k) (s.le_δ k)) _)

local instance Transport.isDef_ker {S : Scale ℕ} {β : ℕ → G.points.Pairing} (E : Elements S β) [∀ k, AddCommGroup (V k)]
    [S.Moderate V] {W : ℕ → Type} [∀ k, AddCommGroup (W k)] (f : ∀ k, V k →+ W k) : E.IsDef (E.map f).ker :=
  E.isDef_of_iff (E.map fun k => QuotientAddGroup.mk' (f k).ker).ker fun _ =>
    ⟨E.map_eq_zero_of_ker_le (by simp), E.map_eq_zero_of_ker_le (by simp)⟩

theorem Sites.generic_injOn [∀ k, AddCommGroup (V k)] [∀ s : Situation T q, s.scale.Moderate V] {W : ℕ → Type}
    [∀ k, AddCommGroup (W k)] (f : ∀ k, V k →+ W k) (y : ∀ k, ℝ → G.points.Point (V k)) (u₀ : ℕ → ℝ)
    (crude : ∀ s : Situation T q, (∀ k, u₀ k ≤ s.u k) → s.scale.IsCrudeSubgroup₂ fun k => y k (s.u k))
    (h : ∀ s : Situation T q, (∀ k, u₀ k ≤ s.u k) → ∀ E : Elements s.scale fun k => G.pairingAt (s.δ k • T.primes q),
      ∀ x ∈ E.group fun k => y k (s.u k), E.map f x = 0 → x = 0) :
    ∀ᶠ s in T.generic q, ∀ E : s.Model G, ∀ x ∈ E.group fun k => y k (s.u k), E.map f x = 0 → x = 0 := by
  have zero (s : Situation T q) le : s.scale.Small fun k =>
      (G.pairingAt (s.δ k • T.primes q)).pair (G.points.noise (f k)) (y k (s.u k)) :=
    Scale.small_of_elements (fun k => G.pairingAt (s.δ k • T.primes q)) fun E => by
      have := crude s le
      rw [← E.dim_group_inf_ker, E.dim_nonpos_iff, eq_bot_iff]
      exact fun x hx => h s le E x hx.1 hx.2
  have nonneg (s : Situation T q) le : s.scale.Small fun k => -⟪G.points.noise (f k), y k (s.u k)⟫ :=
    Scale.small_of_elements (fun _ => G.points.innerPairing) fun E => by
      have := crude s le
      have := E.dim_nonneg ((E.group fun k => y k (s.u k)) ⊓ (E.map f).ker)
      rw [E.dim_group_inf_ker] at this
      simpa using this
  filter_upwards [T.generic_le q u₀, T.generic_pair (fun k _ => G.points.noise (f k)) y u₀
    fun s le => (zero s le).add (nonneg s le)] with s le small E x mem e
  have := crude s le
  have := E.value_nonpos (small.add ((zero s le).mono fun k => Traces.Points.Pairing.inner_le_pair ..))
  simp only [sub_add_cancel] at this
  rw [← E.dim_group_inf_ker, E.dim_nonpos_iff, eq_bot_iff] at this
  exact this ⟨mem, e⟩

variable {T} in
theorem Situation.exists_model (s : Situation T q) (G : Ground Λ) [Registers G] :
    ∃ E : s.Model G, ∀ f, E.value f ≤ 0 ↔ s.scale.Small f := Scale.exists_elements_littleO ..

end FontaineMazurTheory.Local
