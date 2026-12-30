import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.Basic
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.DiskantUnordered

noncomputable section
namespace RankTwoForms.Hybrid.NS
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
open Cyc (deg Moving)
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {ξ η : NS 𝓕} {ε : ℝ} {α : Type*} {l : Filter α} {x : α → NS 𝓕}

local notation "d" => Fintype.card ι

open DiskantInequality (Close)

theorem eventually_close {A : Type} [CommRing A] {f : A → ℝ} {x y : α → A} {a b : A} {m : ℕ} (c : Close f m ε a b)
    (h : ∀ i ≤ m, Tendsto (fun j => f (x j ^ i * y j ^ (m - i))) l (𝓝 (f (a ^ i * b ^ (m - i))))) : ∀ᶠ j in l, Close f m ε (x j) (y j) := by
  have ⟨s, t⟩ := And.intro (h 0 m.zero_le) (h m le_rfl)
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, mul_one] at s t
  exact ((s.const_mul _).eventually_lt t c.1).and ((Set.finite_Iic m).eventually_all.2 fun i l => (h i l).eventually_lt (s.const_mul _) (c.2 i l))

variable (𝓕) in
theorem exists_close {T : ℝ} (t0 : 0 ≤ T) (t1 : T < 1) : ∃ e > 0, ∀ {ξ η : NS 𝓕}, ξ.Nef → η.Nef → Close (deg 𝓕) d e ξ η → T • η ≤ ξ := by
  obtain ⟨e, e0, h⟩ := DiskantInequality.exists_close 𝓕 t0 t1
  refine ⟨e, e0, fun x y c => ?_⟩
  obtain ⟨⟨a, p, s⟩, b, q, t⟩ := And.intro x.exists_tendsto y.exists_tendsto
  refine le_of_tendsto_of_tendsto (t.const_smul T) s ?_
  filter_upwards [eventually_close c fun i _ => (((Cyc.Tends.of (.of_forall fun m => nef_mk (p m)) s).pow _).mul
    ((Cyc.Tends.of (.of_forall fun m => nef_mk (q m)) t).pow _)).deg] with m k c v
  simp only [Close, coe_smul, smul_mul_assoc, map_smul, coe_mk, ← map_pow, ← map_mul, Cyc.deg_mk] at k ⊢
  exact h (p m) (q m) k c v

theorem tendsto_of_mixed (n : ∀ᶠ a in l, (x a).Nef) (y : η.Nef) (p : 0 < η.vol)
    (h : ∀ i ≤ d, Tendsto (fun a => deg 𝓕 (x a ^ (d - i) * η ^ i)) l (𝓝 (deg 𝓕 (η ^ (d - i) * η ^ i)))) : Tendsto x l (𝓝 η) := by
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨t, t0, small⟩ := exists_pos_mul_lt pos ‖η‖
  obtain ⟨e, e0, near⟩ := exists_close 𝓕 (T := (1 + t)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ (by simpa))
  have c : Close (deg 𝓕) d e η η := by
    have := mul_pos e0 ((div_pos_iff_of_pos_right (by positivity)).1 p)
    exact ⟨by linarith, fun i l => by rw [pow_mul_pow_sub _ l]; linarith⟩
  filter_upwards [n, eventually_close (l := l) (x := fun a => (x a : Cyc 𝓕)) (y := fun _ => η) c fun i l => by
      simpa only [Nat.sub_sub_self l] using h (d - i) (by omega),
    eventually_close (l := l) (y := fun a => (x a : Cyc 𝓕)) (x := fun _ => η.cyc) c fun i l => by simpa only [mul_comm] using h i l] with a n u v
  have b := smul_le_smul_of_nonneg_left η.le_norm t0.le
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ small
  rw [norm_le_iff, mul_comm, mul_smul, neg_le, neg_sub]
  refine ⟨le_trans (sub_le_comm.1 ?_) b, le_trans (sub_le_iff_le_add'.2 ?_) b⟩
  · simpa [sub_smul] using (smul_le_smul_of_nonneg_right (show 1 - t ≤ (1 + t)⁻¹ by field_simp; nlinarith) y.nonneg).trans (near n y u)
  · simpa [add_smul] using (inv_smul_le_iff_of_pos (by positivity)).1 (near y n v)

theorem tendsto_of_vol (n : ∀ᶠ a in l, (x a).Nef) (y : η.Nef) (p : 0 < η.vol)
    (h : ∀ s ≥ (0 : ℝ), Tendsto (fun a => (x a + s • η).vol) l (𝓝 (η + s • η).vol)) : Tendsto x l (𝓝 η) := tendsto_of_mixed n y p fun i le => by
  obtain ⟨w, e⟩ := DiskantInequality.exists_weights le
  simp only [e, map_sum, map_smul]
  exact tendsto_finsetSum _ fun k _ => .const_smul (by simpa [vol, Nat.factorial_ne_zero] using (h (k + 1) (by positivity)).mul_const ((d).factorial : ℝ)) _

theorem tendsto_of_le {δ : α → ℝ} (y : η.Nef) (p : 0 < η.vol) (t : Tendsto δ l (𝓝 0))
    (h : ∀ᶠ a in l, (x a).Nef ∧ x a ≤ η + δ a • H 𝓕 ∧ η.vol - δ a ≤ (x a).vol) : Tendsto x l (𝓝 η) := by
  refine tendsto_of_vol (h.mono fun _ h => h.1) y p fun s s0 => ?_
  have n := y.smul s0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun a => ((η.vol - δ a) ^ (d : ℝ)⁻¹ + (s • η).vol ^ (d : ℝ)⁻¹) ^ d)
    (h := fun a => (η + s • η + |δ a| • H 𝓕).vol) ?_ (by simpa [Function.comp_def] using ((continuous_vol_line (η + s • η) (H 𝓕)).tendsto _).comp t.abs) ?_ ?_
  · convert (((t.const_sub η.vol).rpow_const (p := (d : ℝ)⁻¹) (.inr (by positivity))).add_const _).pow d
    rw [sub_zero, vol_smul, Real.mul_rpow (by positivity) p.le, Real.pow_rpow_inv_natCast s0 Fintype.card_ne_zero, ← one_add_mul, mul_pow,
      Real.rpow_inv_natCast_pow p.le Fintype.card_ne_zero, ← vol_smul, add_smul, one_smul]
  · filter_upwards [h, t.eventually_le_const p] with a ⟨k, _, v⟩ l
    have := n.vol_nonneg
    have := k.vol_nonneg
    have := sub_nonneg.2 l
    rw [← Real.rpow_inv_natCast_pow (k.add n).vol_nonneg (Fintype.card_ne_zero (α := ι))]
    grw [← minkowski k n]; gcongr
  · filter_upwards [h] with a ⟨k, l, _⟩
    refine (k.add n).vol_mono ((y.add n).add (nef_H.smul (abs_nonneg _))) ?_
    grw [l, add_right_comm, smul_le_smul_of_nonneg_right (le_abs_self (δ a)) H_nonneg]

theorem diskant (y : η.Nef) (p : 0 < η.vol) (e : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ ξ : NS 𝓕, ξ.Nef → ξ ≤ η + δ • H 𝓕 → η.vol - δ ≤ ξ.vol → ‖ξ - η‖ ≤ ε := by
  by_contra! h
  choose x n l v far using fun m : ℕ => h _ (Nat.one_div_pos_of_nat (n := m))
  obtain ⟨m, k⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_of_le y p tendsto_one_div_add_atTop_nhds_zero_nat
    (.of_forall fun m => ⟨n m, l m, v m⟩))).eventually_le_const e).exists
  exact (far m).not_ge k

theorem eq_of_le_of_vol (x : ξ.Nef) (y : η.Nef) (p : 0 < η.vol) (l : ξ ≤ η) (h : η.vol ≤ ξ.vol) : ξ = η :=
  tendsto_const_nhds_iff.1 (tendsto_of_le (l := (atTop : Filter ℕ)) y p tendsto_const_nhds (.of_forall fun _ => ⟨x, by simpa, by simpa⟩))

end RankTwoForms.Hybrid.NS
