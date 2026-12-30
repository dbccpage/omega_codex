import Gln.GaussianModel.QuaternionForms.Cover.ValuationExtension.Estimates
import Gln.GaussianModel.QuaternionForms.Galois.Theorems
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Ultraproduct.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory

variable {F L E N G : Type} [VField F] [VComplete F] [VField L] [VField E] [OpField N] [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]

theorem Ultra.diag_mem_range_map {ι : Type} (U : Ultrafilter ι) [GaussianFoundations.Unbounded (U : Filter ι)] (φ : F →ᵥ L) (a : L) :
    diag U a ∈ range (map U fun _ => φ) ↔ a ∈ range φ :=
  ⟨fun ⟨_, e⟩ => (exists_of_map_eq_diag e).imp fun _ h => h.2, fun ⟨x, e⟩ => ⟨diag U x, by simp [e]⟩⟩

namespace Extend

theorem rank_le_of_events {σ : OpAction G N} {u : Label N G} (n : σ.IsNormal u) {e : N} (f : ∀ g, σ g e = e) {W : Set G} (o : IsOpen W) (i : 1 ∈ W)
    {ε : ℝ} (h : ∀ V ⊆ W, MeasurableSet V → ‖u V * e‖ ≤ ε * ‖u V‖) : ‖e‖ ≤ ε := by
  obtain ⟨T, -, l, k⟩ : ∃ T, MeasurableSet T ∧ univ ⊆ T ∧ ∀ V ⊆ T, MeasurableSet V → ‖u V * e‖ ≤ ε * ‖u V‖ := by
    refine isCompact_univ.induction_on ⟨∅, by simp⟩ (fun _ _ l ⟨T, m, l', k⟩ => ⟨T, m, l.trans l', k⟩) ?_ fun g _ => ?_
    · refine fun _ _ ⟨S, s, l, k⟩ ⟨T, t, l', k'⟩ => ⟨_, s.union t, union_subset_union l l', fun V l m => ?_⟩
      have := norm_add_le_of_le (k _ inter_subset_right (m.inter s)) (k' _ (Set.sdiff_subset_iff.2 l) (m.diff s))
      rwa [← mul_add, u.rank (m.inter s), u.rank (m.diff s), measureReal_inter_add_sdiff s, ← u.rank m, u.diff m s, ← add_mul, add_sub_cancel] at this
    have p : IsOpen ((· * g⁻¹) ⁻¹' W) := o.preimage (by fun_prop)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (p.mem_nhds (by simpa)), _, p.measurableSet, subset_rfl, fun V l m => ?_⟩
    have := h ((· * g) ⁻¹' V) (fun x k => by simpa using l k) (measurable_mul_const g m)
    rwa [← show σ g (u V) = u ((· * g) ⁻¹' V) by simpa [m] using congrArg (·.toFun V) (n g), ← f g, ← map_mul, OpHom.rank_map, OpHom.rank_map] at this
  simpa using k _ l .univ

local notation "𝒰" => (hyperfilter ℕ : Filter ℕ)

variable {φ : F →ᵥ L} {ρ : OpAction G L} (o : ρ.Over φ.toOpHom) (f : ρ.Faithful) {τ : L →ₒ E} (ext : ∀ x, v (τ (φ x)) = v x) {a : ℕ → L}
include o f ext

theorem tendstoM_of_equicontinuous (eq : ∀ ε > 0, ∃ W ∈ 𝓝 1, ∀ᶠ m in 𝒰, ∀ g ∈ W, ‖ρ g⁻¹ (a m) - a m‖ ≤ ε) (z : TendstoM a 𝒰 0) :
    TendstoM (fun m => τ (a m)) 𝒰 0 := by
  obtain ⟨u, n, p⟩ := o.exists_isNormal f a
  choose x hx using fun m => n.directIntegral_mem_range o (p.symm.apply m)
  have near ε (e : 0 < ε) : ∃ W, IsOpen W ∧ 1 ∈ W ∧ ∀ᶠ m in 𝒰, ∀ V ⊆ W, MeasurableSet V → ‖u V * (φ (x m) - a m)‖ ≤ ε * ‖u V‖ := by
    obtain ⟨W, w, h⟩ := eq ε e
    refine ⟨_, isOpen_interior, mem_interior_iff_mem_nhds.2 w, h.mono fun m h V l k => ?_⟩
    have := (ρ.integrand_conj (p.symm.apply m)).hasDirectIntegral_iff.2 (hx m).symm 1 V k
    simp only [inv_one, ρ.one_apply] at this
    rw [u.rank k]
    exact this.trans <| (le_abs_self _).trans <| norm_setIntegral_le_of_norm_le_const (E := ℝ) (measure_lt_top ..) fun g i => by
      simpa using h g (interior_subset (l i))
  have zero s : Tendsto (fun m => rks s (x m)) 𝒰 (𝓝 0) := by
    choose b S using fun m => exists_splits s (x m)
    have t : Tight 𝒰 fun m => x m * b m := .of_v (s := 0) fun m => (S m).left
    have lim := ((ulim _).lawTo t).tendsto_rank_idem (.of_forall fun m => (S m).idem_left)
    suffices h : ‖ulim (hyperfilter ℕ) fun m => x m * b m‖ ≤ 0 by simpa only [(S _).rank_left, h.antisymm (norm_nonneg _)] using lim
    refine le_of_forall_gt_imp_ge_of_dense fun ε e => ?_
    obtain ⟨W, w, one, h⟩ := near ε e
    obtain ⟨N, _, j, i, k, σ, kj, ki, o', c⟩ := o.exists_baseChange f (Ultra.diag (hyperfilter ℕ)).toOpHom (Ultra.map _ fun _ => φ).toOpHom
      (Ultra.diag_mem_range_map _ φ)
    rw [← i.rank_map]
    refine rank_le_of_events (σ := σ) (u := u.image j) (fun g => Label.ext fun V m => by simpa [c, m] using congrArg (j <| ·.toFun V) (n g))
      (o'.fixes · _) w one fun V l m => ?_
    rw [← k.rank_map, map_mul, Label.image_apply, ← OpHom.comp_apply, ← OpHom.comp_apply, kj, ki, j.rank_map, ValuedFieldHom.coe_toOpHom, ValuedFieldHom.coe_toOpHom,
      Ultra.map_ultralimit, ← Ultra.ultralimit_const₃, ← (ulim _).map_mul (.const _) (t.map _)]
    refine le_of_tendsto' (tendsto_rks_atTop _) fun r => le_of_forall_pos_le_add fun η q =>
      ((ulim _).lawTo ((Tight.const _).mul (t.map _))).rks_le (lt_add_one r) ?_
    filter_upwards [h, (((tendstoM_const (a := u V)).mul z) (r + 1 - -s)).eventually_le_const q] with n h k
    rw [show u V * φ (x n * b n) = u V * (φ (x n) - a n) * φ (b n) + u V * a n * φ (b n) by rw [map_mul]; noncomm_ring]
    exact (rks_add_le ..).trans (add_le_add ((rks_le_rank ..).trans ((rank_mul_le_left ..).trans (h V l m)))
      ((rks_mul_le_of_right ((S n).map φ).inv ..).trans (by simpa using k)))
  refine fun s => tendsto_order.2 ⟨fun r l => .of_forall fun m => l.trans_le (rks_nonneg ..), fun ε e => ?_⟩
  obtain ⟨W, w, one, h⟩ := near _ (half_pos e)
  have pos : 0 < ‖u W‖ := by
    rw [u.rank w.measurableSet, n.law]; exact ENNReal.toReal_pos (w.measure_ne_zero _ ⟨1, one⟩) (measure_ne_top _ _)
  have q : τ (u W) ⫫ a := by apart
  obtain ⟨d, S, q'⟩ := exists_splits_apart 0 q
  filter_upwards [h, (zero s).eventually_lt_const (mul_pos (half_pos e) pos)] with m h k
  have h₁ := rks_idem_mul (τ.apart ((q'.mul q).symm.apply m)).symm S.idem_right S.right s
  rw [S.rank_right, rks_idem (e := τ (u W)) (by rw [← map_mul, u.idem]) le_rfl, τ.rank_map,
    show d * τ (u W) * τ (a m) = d * τ (u W) * τ (φ (x m)) - d * τ (u W * (φ (x m) - a m)) by rw [map_mul, map_sub]; noncomm_ring] at h₁
  have h₂ := h₁.ge.trans <| (rks_sub_le ..).trans <| add_le_add ((rks_int_mul_le S.right ..).trans_eq (ValuedFieldHom.rks_map ⟨τ.comp φ.toOpHom, ext⟩))
    ((rks_le_rank ..).trans ((rank_mul_le_right ..).trans ((τ.rank_map _).trans_le (h W subset_rfl w.measurableSet))))
  rw [sub_zero]; nlinarith

theorem false_of_equicontinuous {ν : ℕ → ℝ} (pos : ∀ m, 0 < ν m) (one : ∀ m, ν m ≤ 1) (le : ∀ m, ‖a m‖ ≤ ν m)
    (eq : ∀ ε > 0, ∃ W ∈ 𝓝 1, ∀ᶠ m in 𝒰, ∀ g ∈ W, ‖ρ g⁻¹ (a m) - a m‖ ≤ ε * ν m)
    (z : ∀ s, ∀ ε > 0, ∀ᶠ m in 𝒰, rks s (a m) ≤ ε * ν m) (big : ∀ᶠ m in 𝒰, ν m / 2 ≤ rks 0 (τ (a m))) : False := by
  have count m : ∃ k : ℕ, 1 / 8 ≤ k * ν m ∧ (k - 1) * ν m ≤ 1 / 8 := ⟨⌈1 / 8 / ν m⌉₊, (div_le_iff₀ (pos m)).1 (Nat.le_ceil _),
    (le_div_iff₀ (pos m)).1 (sub_le_iff_le_add.2 (Nat.ceil_lt_add_one (by have := pos m; positivity)).le)⟩
  choose k lo hi using count
  choose g l using fun m => exists_copies (τ (a m)) (k m)
  have bound m {r ε : ℝ} (e : 0 < ε) (h : r ≤ ε / 2 * ν m) : k m * r < ε := by
    nlinarith [hi m, one m, mul_le_mul_of_nonneg_left h (k m).cast_nonneg]
  have := tendstoM_of_equicontinuous o f ext (a := fun m => ∑ i, g m i • a m) (fun ε e => ?_) (fun s => ?_) 0
  · obtain ⟨m, b, c⟩ := (big.and (this.eventually_lt_const (show (0 : ℝ) < 1 / 32 by norm_num))).exists
    simp only [map_sum, map_smul, sub_zero] at c
    have k1 : (1 : ℝ) ≤ k m := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun e => by have := lo m; norm_num [e] at this)
    have s : (k m - 1) * ‖τ (a m)‖ ^ 2 ≤ (k m - 1) * ν m ^ 2 := by have := sub_nonneg.2 k1; gcongr; simpa using le m
    have t : ν m / 4 ≤ rks 0 (τ (a m)) - 2 * (k m - 1) * ‖τ (a m)‖ ^ 2 := by nlinarith [hi m, pos m]
    nlinarith [l m, lo m, mul_le_mul_of_nonneg_left t (k m).cast_nonneg]
  · obtain ⟨W, w, h⟩ := eq _ (half_pos e)
    refine ⟨W, w, h.mono fun m h x i => ?_⟩
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact (norm_sum_le ..).trans (by simpa [← smul_sub] using (bound m e (h x i)).le)
  · refine tendsto_order.2 ⟨fun r l => .of_forall fun m => l.trans_le (rks_nonneg ..), fun ε e => (z s _ (half_pos e)).mono fun m h => ?_⟩
    rw [sub_zero]
    exact (rks_sum_le ..).trans_lt (by simpa using bound m e h)

end QuaternionForms.Extend
