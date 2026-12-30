import Gln.GaussianModel.TensorProducts.Base.RankOneVertical

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Real Theory
open Base.Infinity (line)

variable {I P ι κ : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R α L L' t : ι → ℝ} {ρ : ℝ}

theorem Base.roofed_flow {𝒯 : Theory R P} (h : 𝒯.HasVerticalGraphs L) (z : ∀ i, 0 ≤ L' i) (l : ∀ i, L' i + |t i| ≤ L i) : (𝒯.flow t).HasVerticalGraphs L' := by
  have b : Bounded R fun i => exp |t i| := h.bounded.of_nonneg (fun _ => exp_nonneg _) fun i => exp_le_exp.2 (by linarith [z i, l i])
  obtain ⟨C, le⟩ := majorant_flow P
  refine ⟨fun i p m => (z_flow _ p).symm.trans (h.sharp i _ m), z, (h.lower z fun i => by linarith [l i, abs_nonneg (t i)]).bounded,
    (Below.of_le_mul (((Bounded.const |C|).mul (b.pow ⌈C⌉₊)).max (.const 1)) fun i p _ => ?_).trans (h.vertical.flow b)⟩
  have back : flow (-t i) (flow (t i) p) = p := by rw [flow_flow, neg_add_cancel, flow_zero]
  have pos := majorant_pos (flow (t i) p)
  rw [abs_of_nonneg (baseUpperBound_nonneg (z i) p)]
  simp only [GaussianTensorProducts.baseUpperBound, z'_flow, mul_eq_zero, exp_ne_zero, false_or]; split_ifs
  · have := back ▸ ceiling_flow_le (t := -t i) (z i) (abs_neg (t i) ▸ l i) (flow (t i) p)
    exact this.trans (le_mul_of_one_le_left ((ceiling_nonneg (z i) p).trans this) (le_max_right ..))
  refine (congrArg majorant back).ge.trans ?_
  grw [le, abs_neg, ← le_max_left, ← exp_nat_mul]; gcongr; exacts [le_abs_self C, Nat.le_ceil C]

def IsProfile (R α : ι → ℝ) (χ : ι → ℝ → ℂ) : Prop := ∃ K : ι → ℝ, Bounded R K ∧
  ∀ i σ, |σ - α i| < 1 / 4 → ‖χ i σ‖ ≤ K i ∧ ∀ s, |s - α i| < 1 / 4 → ‖χ i s - χ i σ‖ ≤ exp (K i) * |s - σ|

theorem Base.exp_quarter {σ : ℝ} (h : |σ| < 1 / 4) : 3 / 4 < exp (-σ) ∧ exp (-σ) < 4 / 3 :=
  ⟨by linarith [add_one_le_exp (-σ), abs_lt.1 h], by rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by simp)]; linarith [add_one_le_exp σ, abs_lt.1 h]⟩

variable (P R) in
theorem Base.exists_label_zero : ∃ L : ι → ℝ, (∀ i, 1 ≤ L i) ∧ Bounded R (fun i => exp (L i)) ∧
    ∀ {𝒯 : Theory R P} {ρ χ}, 𝒯.HasVerticalGraphs L → (∀ i, 𝒯.good i ⊆ placesOver {q | 5 ≤ q}) → 0 < ρ → ρ ≤ 1 / 8 → IsProfile R (fun _ => 0) χ →
      𝒯.Label (fun _ => strip ρ 0) fun i p => χ i (spot 0 p) := by
  obtain ⟨L, x, one, bL, st, short, cut⟩ := exists_isCut P R
  refine ⟨L, one, bL, fun {𝒯 ρ χ} h five r r' ⟨K, bK, lip⟩ => ?_⟩
  simp only [sub_zero] at lip
  have cut := cut h ⟨fun i p m => (five i m).imp fun _ k => k.2.2, fun i p m => let ⟨q, l, pr, o⟩ := five i m; (det p).fibreWeight_eq_zero fun d => by
    rw [leg_eq_of_zp_pos pr o] at d
    obtain d | d := (pr.dvd_mul (m := 2) (n := 3)).1 d <;> linarith [l.out, Nat.le_of_dvd (by simp) d]⟩
  have level : 𝒯.IsLevel (fun _ => det) fun _ => 1 := ⟨.const _, fun _ => ⟨one_ne_zero, fun p _ => (det p).fibreWeight_eq_zero (det p).leg_prime.not_dvd_one⟩⟩
  obtain ⟨D, slim, spec⟩ := cut.exists_detector (k := 1) (fun _ => {v | ∀ j, finite (v j) ∈ lattice (Fin 1) 1 ∧ ‖real (v j)‖ ∈ Set.Icc (1 / 3) (2 / 3)}) level
    (.const (log 20)) h.slim_ceilingFunction fun _ v m j => let ⟨a, b, c⟩ := m j; ⟨a, norm_pos_iff.1 (by linarith), by linarith⟩
  have small : exp (-log 20) = 20⁻¹ := by rw [exp_neg, exp_log (by simp)]
  have clean (i p) (m : p ∈ 𝒯.good i) : Clean (det p) (2 / 3) (x i p - D i p) := fun t l => by
    obtain ⟨_, -, -, k⟩ := st.clean
    refine ⟨(k i p (h.sharp i p m) t (by linarith [slim.nonneg i p m])).1, fun u mem le => by_contra fun ne => ?_⟩
    have pos := norm_pos_iff.2 ne
    obtain ⟨v, a, e, b⟩ := nsmul_mem mem ⌊2 / 3 / ‖u‖⌋₊
    have shell : ‖real v‖ ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
      rw [e, RCLike.norm_nsmul ℝ, nsmul_eq_mul]
      exact ⟨(div_le_iff₀ pos).1 (le_of_eq_of_le (by ring) (Nat.div_two_lt_floor ((one_le_div pos).2 le)).le), (le_div_iff₀ pos).1 (Nat.floor_le (by positivity))⟩
    have := (spec i p m).2.1 t (fun _ => v) (fun _ => ⟨b, shell⟩) fun _ => a
    rw [min_eq_right (short i p t (h.sharp i p m) _ ⟨v, a, rfl, b⟩ (norm_pos_iff.1 (by linarith [shell.1])) (by linarith [shell.2]))] at this; linarith
  have old (i p) (m : p ∈ 𝒯.good i) (pos : 0 < strip ρ 0 p) : ∃ t, strip ρ 0 p ≤ x i p - D i p - t ∧ line (exp (-spot 0 p)) ∈ points (det p) t := by
    obtain ⟨σ, l, ne, le⟩ := exists_of_strip r r' pos.ne'
    rw [spot_eq ne (by linarith)]
    have long := (exp_quarter (σ := σ) (by rw [sub_zero] at l; linarith)).1
    obtain ⟨a, b, e⟩ := FormsAsCovers.Graph.GraphBandOrders.exists_Ico (det p) σ
    have lt : a < b := Set.nonempty_Ico.1 (e ▸ FormsAsCovers.Graph.GraphBandOrders.densityTime_ne_zero.1 ne)
    refine ⟨a, le.trans ?_, line_mem (e ▸ Set.left_mem_Ico.2 lt)⟩
    rw [tau, densityTime, e, volume_real_Ico_of_le lt.le, sub_le_sub_iff_right]
    by_contra! late
    have at' := e.ge ⟨le_max_left a (x i p - D i p), max_lt lt late⟩
    suffices ∃ u ∈ points (det p) (x i p - D i p), u ≠ 0 ∧ ‖u‖ ≤ 3 / 4 by
      obtain ⟨u, m, z, l⟩ := this; linarith [exp_le_norm at' (FormsAsCovers.Tube.points_mono _ (le_max_right ..) m) z]
    obtain z | z := (slim.nonneg i p m).eq_or_lt'
    · rw [z, sub_zero] at at' ⊢
      exact (st.dirty i p (h.sharp i p m)).mono (by norm_num) le_rfl ((det p).isLowerSet_times 1 (le_max_right ..) at'.2.1)
    obtain ⟨v, k, near⟩ := (spec i p m).2.2 z
    obtain ⟨u, mem, c⟩ := near 0
    obtain ⟨int, lo, hi⟩ := k 0
    have := abs_le.1 ((abs_norm_sub_norm_le ..).trans (c.le.trans_eq small))
    exact ⟨_, ⟨u, mem, rfl, sub_add_cancel (finite u) _ ▸ add_mem (Nat.cast_one (R := ℚ) ▸ c.mem) int⟩, norm_pos_iff.1 (by linarith), by linarith⟩
  have quarter (p : P) : |spot 0 p| < 1 / 4 := by simpa using abs_spot_sub 0 p
  refine (cut.sub slim).label (k := 1) level (bK.abs.add (.const 20)) (h.slim_strip_of_le r fun i => by rw [abs_zero]; linarith [one i]) fun i p m pos => ?_
  have K0 := abs_nonneg (K i); have K1 := le_abs_self (K i)
  obtain ⟨t, l, v, mem, e, int⟩ := old i p m pos
  have g := exp_quarter (quarter p)
  refine ⟨by linarith [(lip i _ (quarter p)).1], t, by nlinarith, fun _ => v, fun _ => ⟨mem, int, by simp [e], by rw [e, line.norm_map, norm_eq_abs, abs_exp]; linarith⟩,
    fun q m' pos' t' l' ε ε0 le near => ?_⟩
  obtain ⟨u, mem', c⟩ := near 0
  obtain ⟨s, l, own⟩ := old i q m' pos'
  have g' := exp_quarter (quarter q)
  have le := (le.trans (exp_le_exp.2 (by linarith [log_le_self (x := 20) (by simp)]))).trans_eq small
  have dist := e ▸ c.le
  have := abs_le.1 ((norm_eq _).ge.trans dist)
  simp only [PiLp.sub_apply, Infinity.line_apply] at this
  have same := (clean i q m' (max t' s) (max_lt l' (by linarith))).2 (real u - line (exp (-spot 0 q)))
    (sub_mem (FormsAsCovers.Tube.points_mono _ (le_max_left ..) ⟨u, mem', rfl, sub_add_cancel (finite u) _ ▸ add_mem (Nat.cast_one (R := ℚ) ▸ c.mem) int⟩)
      (FormsAsCovers.Tube.points_mono _ (le_max_right ..) own)) (by rw [norm_eq, PiLp.sub_apply, Infinity.line_apply]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  rw [sub_eq_zero.1 same, Infinity.line_apply] at this
  have slope {a b} (k : 3 / 4 < exp (-a)) (l : exp (-b) - exp (-a) ≤ ε) : a - b ≤ 2 * ε := by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (a - b)) (exp_nonneg (-a))
    rw [← exp_add, show -a + (a - b) = -b by ring] at this; nlinarith
  grw [(lip i _ (quarter p)).2 _ (quarter q), abs_sub_le_iff.2 ⟨slope g'.1 (by linarith), slope g.1 (by linarith)⟩, exp_add, mul_assoc]
  gcongr; linarith [add_one_le_exp 20]

variable (P) in
theorem exists_label_strip (b : Bounded R fun i => exp |α i|) : ∃ L : ι → ℝ, (∀ i, |α i| + 1 ≤ L i) ∧ Bounded R (fun i => exp (L i)) ∧
    ∀ {𝒯 : Theory R P} {ρ χ}, 𝒯.HasVerticalGraphs L → (∀ i, 𝒯.good i ⊆ placesOver {q | 5 ≤ q}) → 0 < ρ → ρ ≤ 1 / 8 → IsProfile R α χ →
      𝒯.Label (fun i => strip ρ (α i)) fun i p => χ i (spot (α i) p) := by
  obtain ⟨L, one, bL, h⟩ := Base.exists_label_zero P R
  refine ⟨fun i => L i + |α i|, fun i => by linarith [one i], (bL.mul b).congr fun _ => (exp_add ..).symm, fun {𝒯 ρ χ} roof five r r' ⟨K, bK, lip⟩ => ?_⟩
  have k := (h (χ := fun i σ => χ i (σ + α i)) (Base.roofed_flow (t := fun i => -α i) roof (fun i => zero_le_one.trans (one i)) (by simp))
    (fun i p m => (flow_mem_over (p := p) (-α i)).1 (five i m)) r r' ⟨K, bK, fun i σ l =>
      (lip i (σ + α i) (by simpa using l)).imp_right fun k s l => by simpa using k (s + α i) (by simpa using l)⟩).flow b
  rw [show (𝒯.flow fun i => -α i).flow α = 𝒯 by simp only [Theory.flow, Set.preimage_preimage, flow_flow, neg_add_cancel, flow_zero]; rfl] at k
  simpa only [strip_flow, spot_flow, zero_add, sub_add_cancel] using k

theorem label_full {𝒯 : Theory R P} {χ} (b : Bounded R fun i => exp |α i|) (g : ∀ i, 𝒯.good i ⊆ placesOver {q | 5 ≤ q}) (r : 0 < ρ) (r' : ρ ≤ 1 / 8)
    (k : IsProfile R α χ) : 𝒯.full.Label (fun i => strip ρ (α i)) fun i p => χ i (spot (α i) p) :=
  let ⟨_, l, b, h⟩ := exists_label_strip P b
  h (Theory.hasVerticalGraphs_full (fun i _ m => z_of_over (g i m)) (fun i => le_trans (by positivity) (l i)) b) g r r' k

end GaussianTensorProducts
