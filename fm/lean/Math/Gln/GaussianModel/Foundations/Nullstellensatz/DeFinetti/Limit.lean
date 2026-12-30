import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.ConditionalStates
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.HahnBanachMeasures

noncomputable section
namespace GaussianFoundations.Nullstellensatz.DeFinettiTheory
open Galois Filter Topology GaussianFoundations.Flag Finset

variable {K : Lin} [Tensor K] {P : Spins} {a b : ℝ} {σ : ℕ → RankOneConstantFlag K} {𝒰 : Ultrafilter ℕ}

theorem entropy_one {N : Lin} [Ranked N] : entropy (const 1 : RankOneConstantFlag N) = 0 := by rw [entropy, const, integral_comp _ _ _]; simp

theorem entropy_empty {ρ : RankOneConstantFlag K} (h : IsState ∅ ρ) : entropy ρ = 0 := by
  obtain ⟨c, rfl⟩ := eq_const (y := ρ) fun t => or_iff_not_imp_right.2 fun n =>
    eq_of_le_of_rk_le le_top (Eq.ge (by simpa [n] using (On.indep (h.on t) (h.on t) (by simp)).rk_inf))
  obtain rfl : c = 1 := by simpa using h.mean
  exact entropy_one

theorem le_sum_key {H : ℕ → ℝ} {m n j : ℕ} {c : ℝ} (h : ∀ k < m, |H (k + 1) - H k| ≤ c) (l : n + j ≤ m) :
    -(j * (j + 1) * c) ≤ ∑ k ∈ range n, (j * H (k + j + 1) - (j + 1) * H (k + j) + H k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_congr rfl (g := fun k => (j * H (k + j + 1) - (j + 1) * H (k + j) + H k) + (j + 1) * (H (k + 1 + j + 1) - H (k + 1 + j) - (H (k + j + 1) - H (k + j))))
      fun k _ => by push_cast; ring_nf, sum_add_distrib, ← mul_sum, sum_range_sub fun k => H (k + j + 1) - H (k + j)]
    push_cast
    linear_combination ih (by omega) + (j + 1 : ℝ) * ((abs_le.1 (h (n + j) l)).1 + (abs_le.1 (h (0 + j) (by omega))).2)

theorem exists_limit_law [FlatTheory] [Complete K] (rich : Rich K) (a0 : 0 < a) (ab : a ≤ b) (top : ↑𝒰 ≤ (atTop : Filter ℕ))
    (h : ∀ᶠ m in 𝒰, P.Exchangeable a b m (σ m)) : ∃ ν : Law (Model (shape P a0 ab) K), (∀ o, ν.mean (fun M => (M.y o).mean) = 1) ∧ (∀ j, 0 ≤ ν.mean (key j)) ∧
      Tendsto (fun m => entropy (σ m) / m) 𝒰 (𝓝 (ν.mean (fun M => entropy (M.y (some 1))) - ν.mean fun M => entropy (M.y (some 0)))) ∧
      ∀ d C, P.IsTest d C → ∃ c ≤ ν.mean fun M => pair (M.y (some d)) (img M.i.toEmb C), Tendsto (fun m => pair (σ m) C) 𝒰 (𝓝 c) := by
  have q2 (m : ℕ) : (1 + 1 / (m + 1) : ℝ) ≤ 2 := by linarith [div_le_self zero_le_one (by simp : (1 : ℝ) ≤ m + 1)]
  choose E mono c using fun m k : ℕ => show ∃ E : _ →ₗ[ℝ] ℝ, Monotone E ∧
      (P.Exchangeable a b m (σ m) → k < m → Conditioned (P := P) m (σ m) a0 ab k (1 + 1 / (m + 1)) E) by
    by_cases h : P.Exchangeable a b m (σ m) ∧ k < m
    · exact (exists_conditioned h.1 a0 ab rich h.2 (lt_add_of_pos_right _ (by positivity)) (q2 m)).imp fun E c => ⟨c.mono, fun _ _ => c⟩
    · exact ⟨0, monotone_const, by tauto⟩
  have big n := (eventually_ge_atTop n).filter_mono top
  have inv (x : ℝ) := (tendsto_const_div_atTop_nhds_zero_nat x).mono_left top
  obtain ⟨A, e⟩ : ∃ A : ℕ → _ →ₗ[ℝ] ℝ, ∀ m f, A m f = (∑ k ∈ range m, E m k f) / m :=
    ⟨fun m => (m : ℝ)⁻¹ • ∑ k ∈ range m, E m k, by simp [div_eq_inv_mul]⟩
  obtain ⟨ν, lim⟩ := exists_limit Model.inducing 𝒰 A (fun m f g l => by rw [e, e]; gcongr with k; exact mono m k l) <| by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left top).const_add (1 : ℝ)).trans_eq (by simp)) ?_ ?_ <;> filter_upwards [h, big 1] with m h l
    · rw [e, le_div_iff₀' (by positivity)]; exact le_trans (by simp) (sum_le_sum fun k l => (c m k h (mem_range.1 l)).one.1)
    · rw [e, div_le_iff₀' (by positivity)]; exact (sum_le_sum fun k l => (c m k h (mem_range.1 l)).one.2).trans (by simp [mul_add])
  simp only [e] at lim
  have bound {f : Model (shape P a0 ab) K → ℝ} (k : Continuous f) : ∃ B, ∀ m k, P.Exchangeable a b m (σ m) → k < m → |E m k f| ≤ B := by
    obtain ⟨B, B0, l⟩ := (isCompact_range k).isBounded.exists_pos_norm_le
    replace l M := abs_le.1 (l _ ⟨M, rfl⟩)
    refine ⟨B * 2, fun m k h n => ?_⟩
    have u := mono m k (show f ≤ B • 1 from fun M => by simpa using (l M).2)
    have v := mono m k (show (-B) • 1 ≤ f from fun M => by simpa using (l M).1)
    rw [map_smul, smul_eq_mul] at u v
    have := (c m k h n).one.2.trans (q2 m)
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have most {f} (k : Continuous f) (j : ℕ) (x : ℝ) {g : ℕ → ℝ} (t : Tendsto (fun m => g m / m) 𝒰 (𝓝 x))
      (l : ∀ n, P.Exchangeable a b (n + j) (σ (n + j)) → g (n + j) ≤ ∑ k ∈ range n, E (n + j) k f) : x ≤ ν.mean f := by
    obtain ⟨B, u⟩ := bound k
    refine (sub_zero x).ge.trans (le_of_tendsto_of_tendsto (t.sub (inv (j * B))) (lim f k) ?_)
    filter_upwards [h, big j] with m h le
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' le
    rw [← sub_div, sum_range_add, sub_eq_add_neg]; gcongr
    exacts [l n h, le_trans (by simp) (sum_le_sum fun k m => (abs_le.1 (u _ _ h (by simpa using m))).1)]
  refine ⟨ν, fun o => tendsto_nhds_unique_of_eventuallyEq (lim _ (Rising.mean (.var o)).1) tendsto_const_nhds ?_, fun j => ?_,
    ((lim _ (Rising.entropy _).1).sub (lim _ (Rising.entropy _).1)).congr' (h.mono fun m h => ?_), fun d C t => ?_⟩
  · filter_upwards [h, big 1] with m h l
    rw [div_eq_one_iff_eq (by positivity)]; exact (sum_congr rfl fun k l => (c m k h (mem_range.1 l)).mean o).trans (by simp)
  · obtain ⟨B, u⟩ := bound ((Rising.entropy (some 1)).1.sub (Rising.entropy (some 0)).1)
    refine most (rising_key j).1 j 0 (inv (-(j * (j + 1) * B))) fun n h => (le_sum_key (fun k l => ?_) le_rfl).trans
      (sum_le_sum fun k m => (c _ k h (by grind)).key (by simpa using m))
    rw [← (c _ k h l).entropy, ← map_sub]; exact u _ k h l
  · dsimp only
    rw [← sub_div, ← sum_sub_distrib, sum_congr rfl fun k l => (c m k h (mem_range.1 l)).entropy, sum_range_sub (H P m (σ m)), H, H, marginal_range h,
      entropy_empty (ρ := marginal P m (σ m) (range 0)) (by simpa using isState_marginal h (A := ∅) (by simp)), sub_zero]
  obtain ⟨u, v, s⟩ := t.bounded
  obtain ⟨x, -, k⟩ := (isCompact_Icc (a := u) (b := v)).ultrafilter_le_nhds' (𝒰.map fun m => pair (σ m) C) <| h.mono fun m h => by
    have p := marginal_range h ▸ pos_marginal h (card_range m).le
    rw [lawSupportedIn_Icc_iff] at s
    have l := p.pair_mono (y := const u) (z := C) fun t => by
      dsimp only; rw [const_apply]; split_ifs with l; exacts [s.1 ▸ C.antitone l, bot_le]
    have l' := p.pair_mono (y := C) (z := const v) fun t => by
      dsimp only; rw [const_apply]; split_ifs with l; exacts [le_top, (s.2 t (not_le.1 l)).le]
    simpa [h.state.mean] using And.intro l l'
  refine ⟨x, most (Rising.pair (.var (some d)) (.const C t.bounded)).1 d x (g := fun m => (m - d) * pair (σ m) C) ?_ fun n h =>
    le_trans (by simp) (sum_le_sum fun k m => (c _ k h (by grind)).pair t (by grind)), k⟩
  refine Tendsto.congr' ((big 1).mono fun m l => ?_) (by simpa using ((inv d).const_sub 1).mul k)
  have : (0 : ℝ) < m := by positivity
  field_simp

end GaussianFoundations.Nullstellensatz.DeFinettiTheory
