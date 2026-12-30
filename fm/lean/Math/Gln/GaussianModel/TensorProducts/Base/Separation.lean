import Gln.GaussianModel.TensorProducts.Base.Infinity.LargeOrder
import Gln.GaussianModel.TensorProducts.Base.GoodBands
import Gln.GaussianModel.TensorProducts.Polarisation.Defs

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Real Finset Base.Infinity

variable {I P ι J : Type} {n : I → ℕ} {ρ α : ℝ} {q : ℕ} {R : ι → ℝ}

section
variable [Factors I n P] {T : Finset ℕ} {p : P}

namespace Base.Infinity

variable (P ρ α) in
theorem exists_strip : ∃ M ≥ 0, ∃ H : P → ℝ, IsConvex H ∧ (0 < ρ → Tracks M (plateau (α - ρ) (α + ρ) ρ) H) := by
  by_cases r : 0 < ρ
  · obtain ⟨H, c, t⟩ := (exists_tracks P r).choose_spec.2 (α - ρ) (α + ρ) 1 (by linarith) abs_one
    exact ⟨_, t.size.nonneg, H, c, fun _ => by simpa only [one_mul] using t⟩
  · exact ⟨0, le_rfl, _, .zero, (absurd · r)⟩

variable (P) in
def depth (α : ℝ) : ℝ := (exists_outweighs P (|α| + 1)).choose

theorem one_le_depth : 1 ≤ depth P α := (exists_outweighs P _).choose_spec.1

end Base.Infinity

@[irreducible] def actual (ρ α : ℝ) (T : Finset ℕ) (p : P) : ℝ :=
  max ((exists_strip P ρ α).choose_spec.2.choose p - (exists_strip P ρ α).choose * (z p + z' p) - depth P α * (z p + z' p + zs T p)) 0

variable (P ρ α) in
theorem actual_spec : ∃ M ≥ 0, ∃ H : P → ℝ, IsConvex H ∧ (0 < ρ → Tracks M (plateau (α - ρ) (α + ρ) ρ) H) ∧
    ∀ T p, actual ρ α T p = max (H p - M * (z p + z' p) - depth P α * (z p + z' p + zs T p)) 0 :=
  let h := (exists_strip P ρ α).choose_spec; ⟨_, h.1, _, h.2.choose_spec.1, h.2.choose_spec.2, fun _ _ => by rw [actual]⟩

theorem actual_nonneg (p : P) : 0 ≤ actual ρ α T p := by rw [actual]; exact le_max_right ..

theorem Base.Infinity.depth_mul_nonneg (α T) (p : P) : 0 ≤ depth P α * (z p + z' p + zs T p) :=
  mul_nonneg (zero_le_one.trans one_le_depth) (add_nonneg (legs_nonneg p) (setFibre_nonneg T p))

theorem actual_le_strip (r : 0 < ρ) (f : z p = 0 ∨ z' p = 0) : actual ρ α T p ≤ strip ρ α p := by
  obtain ⟨M, -, H, -, t, e⟩ := actual_spec P ρ α
  exact (e T p).trans_le (max_le (by unfold strip; linarith [abs_le.1 ((t r).finite f), depth_mul_nonneg α T p]) (strip_nonneg r p))

theorem actual_eq_strip (r : 0 < ρ) (f : z p = 0) (g : zs T p = 0) : actual ρ α T p = strip ρ α p := by
  refine (actual_le_strip r (.inl f)).antisymm ((eq_or_ne _ 0).elim (·.trans_le (actual_nonneg p)) fun ne => ?_)
  obtain ⟨M, -, H, -, t, e⟩ := actual_spec P ρ α
  have f' := (z_eq_zero_of_band_ne_zero ne).2
  simp [e, f, f', g, show H p = strip ρ α p by simpa [f, f', sub_eq_zero, strip] using (t r).finite (.inl f)]

theorem actual_of_good {A : Set ℕ} (r : 0 < ρ) (h : ∀ q ∈ T, q.Prime ∧ q ∉ A) : p ∈ placesOver A → actual ρ α T p = strip ρ α p
  | ⟨q, m, pr, o⟩ => actual_eq_strip r (z_eq_zero_of_zp_pos o) (setFibre_eq_zero_of_not_mem (fun q m => (h q m).1) pr (fun k => (h q k).2 m) o)

theorem actual_legs (r : 0 < ρ) (pr : q.Prime) (h : 0 < actual ρ α T p) : 0 < zp' q p ↔ 0 < zp q p :=
  have k (f) := zp'_pos_iff pr (exists_tau_ne_zero_of_band_ne_zero (h.trans_le (actual_le_strip r f)).ne').choose_spec.1
  ⟨fun o => (k (.inr (z_eq_zero_of_zp_pos o))).1 o, fun o => (k (.inl (z_eq_zero_of_zp_pos o))).2 o⟩

variable (P α) in
theorem exists_actual_le (r : 0 < ρ) : ∃ u ∈ units P, ∃ C ≥ 0, ∀ T p, actual ρ α T p ≤ u p + C * (z p + z' p) := by
  obtain ⟨M, -, H, -, t, e⟩ := actual_spec P ρ α
  obtain ⟨A, A0, le⟩ := FormsAsCovers.Graph.GraphBandOrders.exists_le_profile (d := 1) one_le_two (contDiff_plateau (k := 0)).continuous (plateau_compact (show α - ρ ≤ α + ρ by linarith) r)
  have k := (riemann_tracks (P := P)).mul A
  refine ⟨fun p => A * riemann P p, Submodule.smul_mem _ A riemann_unit, _, k.size.nonneg, fun T p => (e T p).trans_le (max_le ?_ ?_)⟩
  · have := (k.add ((t r).mul (-1))).nonneg (fun σ => by linarith [le_of_abs_le (le σ)]) p
    rw [abs_neg, abs_one] at this; linarith [depth_mul_nonneg α T p]
  · linarith [k.nonneg (fun σ => mul_nonneg A0 (profile_pos σ).le) p]

theorem Base.Infinity.exists_of_actual (r : 0 < ρ) (r' : ρ ≤ 1 / 8) {τ} (o : IsOrder (det p) τ) (h : 0 < actual ρ α T p) :
    ∃ σ, |σ| ≤ |α| + 1 ∧ actual ρ α T p + depth P α * (z p + z' p + zs T p) ≤ τ σ := by
  obtain ⟨M, -, H, -, t, e⟩ := actual_spec P ρ α
  obtain ⟨u, s, l⟩ := (t r).eq o
  have le : actual ρ α T p + depth P α * (z p + z' p + zs T p) ≤ u := by
    rw [e] at h ⊢; rw [max_eq_left ((lt_max_iff.1 h).resolve_right (lt_irrefl _)).le]; linarith [abs_le.1 l]
  obtain ⟨σ, ne⟩ : ∃ σ, τ σ * plateau (α - ρ) (α + ρ) ρ σ ≠ 0 := not_forall.1 fun k => by linarith [s.unique (hasSum_zero.congr_fun k), depth_mul_nonneg α T p]
  have near := abs_lt_of_plateau r (right_ne_zero_of_mul ne)
  refine ⟨σ, by linarith [abs_sub_abs_le_abs_sub σ α], le.trans ((s.unique (hasSum_single σ fun x k => by_contra fun e => k ?_)).trans_le
    (mul_le_of_le_one_right (o.nonneg σ) plateau_le_one))⟩
  exact o.apart (left_ne_zero_of_mul e) (left_ne_zero_of_mul ne) (by linarith [abs_lt_of_plateau r (right_ne_zero_of_mul e), abs_sub_le x α σ, abs_sub_comm α σ])

end

variable [Fintype I] [Setting I n P] {𝒯 : Theory R P} {L Q : ι → ℝ}

variable (P R α) in
theorem actual_linear (r : 0 < ρ) (T : ι → Finset ℕ) : ∃ L : ι → P → ℝ, IsLinear R L ∧ ∀ i p, actual ρ α (T i) p ≤ L i p := by
  obtain ⟨u, m, C, C0, le⟩ := exists_actual_le P α r
  obtain ⟨M, s⟩ := ((IsConvex.of_unit m).add ((convex_z.add convex_z').const_mul C0)).exists_size
  exact ⟨_, ⟨⟨_, .const M, fun _ => s⟩, _, _, .const C, .const C, fun _ => by convert m; ring⟩, fun _ => le _⟩

theorem Theory.HasVerticalGraphs.actual_band_of_bounded_primes (h : 𝒯.HasVerticalGraphs L) (r : 0 < ρ) (l : ∀ i, |α| + 2 * ρ ≤ L i) {T : ι → Finset ℕ} (b : Bounded R Q)
    (m : ∀ i, ∀ q ∈ T i, q.Prime ∧ q ≤ Q i) : 𝒯.Actual fun i => actual ρ α (T i) := by
  obtain ⟨M, M0, H, c, t, e⟩ := actual_spec P ρ α
  have a : 𝒯.Actual fun _ => H := .of_convex (fun _ => c) ⟨_, .const M, fun _ => (t r).size⟩ <| .trans (.of_le_mul (.const (M + 1)) fun i p g => by
    unfold GaussianTensorProducts.baseUpperBound; split_ifs with f
    · rw [show H p = strip ρ α p by simpa [f, h.sharp i p g, sub_eq_zero, strip] using (t r).finite (.inr f), abs_of_nonneg (strip_nonneg r p)]
      exact (strip_le_ceiling r (l i) p).trans (le_mul_of_one_le_left (ceiling_nonneg (h.nonneg i) p) (by simpa))
    · linarith [(t r).size.abs_le p, majorant_pos p]) h.vertical
  have s : 𝒯.Actual fun i => zs (T i) := .sum_finset (u := fun _ q => zp q) (Base.bounded_card b fun i q k => (m i q k).2) <|
    (h.comp Sigma.fst).actual_fibreAt ((b.comp _).of_nonneg (fun _ => Nat.cast_nonneg _) fun x => (m _ _ x.2.2).2) fun x => (m _ _ x.2.2).1.ne_zero
  have legs := h.actual_z.add h.actual_z'
  refine (((a.sub (legs.const_mul (.const M))).sub ((legs.add s).const_mul (.const (depth P α)))).max .zero (h.vertical.of_le fun i p g => ?_)).congr fun i p => (e ..).symm
  grw [← e, abs_of_nonneg (actual_nonneg p), actual_le_strip r (.inl (h.sharp i p g)), strip_le_ceiling r (l i), ceiling_le_baseUpperBound]

namespace Base.Infinity
variable {t : ι → ℝ} (b : Bounded R fun i => exp |t i|)
include b

theorem size_lower : BoundedSize R fun i (p : P) => lower (flow (t i) p) := by
  obtain ⟨M, s⟩ := (convex_z.add convex_z' (P := P)).exists_size
  obtain ⟨C, le⟩ := majorant_flow P
  have : Bounded R fun i => exp (C * |t i|) := (b.rpow (abs_nonneg C)).of_nonneg (fun _ => (exp_pos _).le) fun i => by
    rw [← exp_mul, mul_comm]; gcongr; exact le_abs_self C
  exact ⟨_, by bounded, fun i => (riemann_tracks.size.sub (s.mul_left (margin P))).comp (le (t i))⟩

theorem linear_lower : IsLinear R fun i (p : P) => lower (flow (t i) p) := by
  have : Bounded R fun i => exp (-t i) := b.of_nonneg (fun _ => (exp_pos _).le) fun _ => exp_le_exp.2 (neg_le_abs _)
  refine ⟨size_lower b, fun _ => -margin P, fun i => -margin P * exp (-t i), by bounded, by bounded, fun i => ?_⟩
  convert (isMap_flow P (t i)).unit riemann_unit using 2
  rw [lower, z_flow, z'_flow]; ring

theorem vertical_lower (h : 𝒯.HasVerticalGraphs L) (l : ∀ i, |t i| + log (big (R i)) ≤ L i) : 𝒯.Vertical fun i p => lower (flow (t i) p) := by
  obtain ⟨B, B0, total⟩ := exists_total_le
  obtain ⟨M, dec⟩ := FormsAsCovers.Graph.GraphBandOrders.decays_profile 1 0
  obtain ⟨δ, small, tail⟩ := exists_tail P 0 b
  obtain ⟨Q, q, size⟩ := size_lower (P := P) b
  refine .trans ⟨fun i => M + Q i, fun i => δ i * B, by bounded, by bounded, fun i p g => ?_⟩ h.vertical
  have M0 := dec.nonneg; have Q0 := (size i).nonneg; have δ0 := (tail i).1; have h0 := majorant_pos p; have L0 := neg_le_self (h.nonneg i)
  dsimp only
  rw [abs_of_nonneg (baseUpperBound_nonneg (h.nonneg i) p), baseUpperBound]
  split_ifs with f
  · obtain ⟨τ, o, all⟩ := exists_orders p
    obtain ⟨u, s, e⟩ := riemann_tracks.flow (all (t i))
    obtain rfl := o.eq_dwell (.inr f)
    rw [show lower (flow (t i) p) = u by simpa [lower, z'_flow, f, h.sharp i p g, sub_eq_zero] using e,
      abs_of_nonneg (s.nonneg fun σ => mul_nonneg (o.nonneg σ) (profile_pos _).le)]
    have nn (σ) := mul_nonneg (mul_nonneg (tau_nonneg p σ) (plateau_nonneg (σ := σ) L0 one_pos)) M0
    have : u ≤ ceiling (L i) p * M + _ := total (t := t i) (Z := δ i * majorant p) o s ((summable_tau_mul (plateau_compact L0 one_pos) p).hasSum.mul_right M) nn (by positivity)
      fun σ _ => (le_total (log (big (R i))) |σ - t i|).elim (fun k => le_add_of_nonneg_of_le (nn σ) ((tail i).2 p σ (by simpa))) fun k => by
        have m := abs_le.1 (show |σ| ≤ L i by linarith [l i, abs_sub_abs_le_abs_sub σ (t i)])
        rw [plateau_eq_one one_pos m.1 m.2, mul_one]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by simpa using le_of_abs_le (dec.abs_le _)) (o.nonneg σ)) (by positivity)
    linarith [mul_nonneg Q0 (ceiling_nonneg (h.nonneg i) p)]
  · exact le_add_of_le_of_nonneg ((size i).mono (le_add_of_nonneg_left M0) p) (by positivity)

end Base.Infinity

variable (P) in
theorem separate [Finite J] (r : 0 < ρ) (r' : ρ ≤ 1 / 8) (α : J → ℝ) : ∃ C ≥ 0, ∀ {ι : Type} {R : ι → ℝ} {t : Bool → ι → ℝ} {S T : ι → Finset ℕ},
    (∀ σ, Bounded R fun i => exp |t σ i|) → (∀ i, C ≤ |t true i - t false i|) →
    (∀ i (q : ℕ), q.Prime → q ≤ exp |t true i - t false i| * big (R i) → q ∈ S i ∨ q ∈ T i) →
    ∃ (U : ι → P → ℝ) (δ : ι → ℝ), IsLinear R U ∧ (∀ {𝒮 : Theory R P} {L}, 𝒮.HasVerticalGraphs L → (∀ σ i, |t σ i| + log (big (R i)) ≤ L i) → 𝒮.Vertical U) ∧
      Negligible R δ ∧ ∀ σ j i p, C * zs (S i) p < 3 * actual ρ (α j) (T i) (flow (t σ i) p) →
        actual ρ (α j) (T i) (flow (t σ i) p) ≤ (bif σ then U i p else -U i p) + δ i * majorant p := by
  have := Fintype.ofFinite J
  obtain ⟨C, C0, le⟩ := ((Filter.eventually_ge_atTop 0).and (Filter.eventually_all.2 fun j => Filter.eventually_ge_atTop (depth P (α j)))).exists
  refine ⟨3 * C, by positivity, fun {ι R t S T} b gap primes => ?_⟩
  have e (σ i) : |t σ i - t (!σ) i| = |t true i - t false i| := by cases σ; exacts [abs_sub_comm .., rfl]
  have out (j) := @(exists_outweighs P (|α j| + 1)).choose_spec.2
  choose δ small h using fun x : Bool × J => out x.2 (a := t x.1) (b !x.1)
    fun i => (le x.2).trans (by linarith [e x.1 i, gap i])
  refine ⟨fun i p => C * (lower (flow (t true i) p) - lower (flow (t false i) p)), fun i => C * ∑ x, δ x i, ?_,
    fun h l => ((vertical_lower (b _) h (l _)).sub (vertical_lower (b _) h (l _))).const_mul (.const C),
    (Bounded.const C).mul_negligible (.sum fun x _ => small x), fun σ j i p deep => ?_⟩
  · obtain ⟨s, x, y, hx, hy, u⟩ := linear_lower (P := P) (b true)
    obtain ⟨s', x', y', hx', hy', u'⟩ := linear_lower (P := P) (b false)
    refine ⟨(s.sub s').mul (.const C), fun i => C * (x i - x' i), fun i => C * (y i - y' i), by bounded, by bounded, fun i => ?_⟩
    convert Submodule.smul_mem _ C (sub_mem (u i) (u' i)) using 2; dsimp; ring
  obtain ⟨τ, o, all⟩ := exists_orders p
  have S0 := setFibre_nonneg (S i) p; have T0 := setFibre_nonneg (T i) p; have h0 := majorant_pos p
  obtain ⟨s, near, big⟩ := exists_of_actual (α := α j) (T := T i) r r' (all (t σ i)) (by nlinarith)
  rw [setFibre_flow] at big
  have k : _ ≤ depth P (α j) * _ := (h (σ, j) i).2 p τ (s + t σ i) (zs (S i) p + zs (T i) p) all (by simpa) (by positivity)
    (fun q pr l => by obtain m | m := primes i q pr (e σ i ▸ l) <;> linarith [primeFibre_le_setFibre m p])
    (show depth P (α j) * _ < _ by linarith [mul_le_mul_of_nonneg_right (le j) S0])
  have nn := nonneg_of_mul_nonneg_right ((o.nonneg _).trans k) (one_pos.trans_le one_le_depth)
  dsimp only at k nn ⊢
  grw [← single_le_sum (f := (δ · i)) (fun x _ => (h x i).1) (mem_univ (σ, j))]
  refine ((le_of_add_le_of_nonneg_left big (by simpa using depth_mul_nonneg (α j) (T i) (flow (t σ i) p))).trans
    (k.trans (mul_le_mul_of_nonneg_right (le j) nn))).trans_eq ?_
  cases σ <;> simp only [cond, Bool.not_false, Bool.not_true] <;> ring

variable (P) in
theorem deep_apart [Finite J] (r : 0 < ρ) (r' : ρ ≤ 1 / 8) (α : J → ℝ) : ∃ C ≥ 0, ∀ {ι : Type} {R t : ι → ℝ} {S T : ι → Finset ℕ},
    (Bounded R fun i => exp |t i|) → (∀ i, C ≤ |t i|) → (∀ i (q : ℕ), q.Prime → q ≤ exp |t i| * big (R i) → q ∈ S i ∨ q ∈ T i) →
    ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ j k i, ∀ ω ≥ C,
      SizeLE (fun p : P => min (deep (S i) ω (actual ρ (α j) (T i)) p) (deep (S i) ω (fun p => actual ρ (α k) (T i) (flow (t i) p)) p)) (δ i) := by
  obtain ⟨C, C0, h⟩ := separate P r r' α
  refine ⟨C, C0, fun {ι R t S T} b gap primes => ?_⟩
  obtain ⟨U, δ, -, -, small, h⟩ := h (R := R) (t := fun σ i => bif σ then t i else 0) (S := S) (T := T) (Bool.forall_bool.2 ⟨.const (exp |0|), b⟩) (by simpa) (by simpa)
  refine ⟨_, small.abs, fun j k i ω l p => ?_⟩
  have x := h false j i p; have y := h true k i p
  have := mul_le_mul_of_nonneg_right l (setFibre_nonneg (S i) p); have := mul_nonneg C0 (setFibre_nonneg (S i) p)
  simp only [cond, flow_zero, deep] at x y ⊢
  rw [norm_eq_abs, ← abs_of_pos (majorant_pos p), ← abs_mul]
  grind only [= abs.eq_1, = max_def, = min_def]

end GaussianTensorProducts
