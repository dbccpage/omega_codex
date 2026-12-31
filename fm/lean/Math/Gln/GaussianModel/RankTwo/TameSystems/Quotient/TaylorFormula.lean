import Gln.GaussianModel.MaassForms.Variety.Cut.Existence
import Gln.GaussianModel.MaassForms.Variety.Roof.CoveringPowers

namespace Maass.Varieties.Quotients
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Real
open scoped Nat

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X V : ∀ n, Sys (Ω n)} {j : I → ℕ} {κ : I → ℝ} {τ η σ c c' Λ D S : ℝ}

variable (𝓕 V j κ) in
def Bounds (X : ∀ n, Sys (Ω n)) (η Λ c : ℝ) : Prop :=
  ∀ᶠ n in 𝓕.𝒰, ∀ C, Sys.IsCut (𝓕.const n) (V n) (j n) η C (X n) → C.raw (𝓕.const n) (Λ * κ n) ≤ c * κ n * (X n).rank

variable (x : 𝓕.Over X) (p : ∀ n, 0 < κ n)
include x p

theorem bounds_of_lt (l : 0 ≤ Λ) (h : 𝓕.hullIn X κ Λ < c) : Bounds 𝓕 V j κ X η Λ c := by
  filter_upwards [x, (tendsto_hullIn x p l).eventually_le_const h] with n x h C c
  grw [c.isSub.raw_le_raw (mul_nonneg l (p n).le), x.raw_eq_rank_mul_hull, mul_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (p n)).1 h) x.pos.le

theorem exists_bounds (bound : ∀ Λ, 0 ≤ Λ → 𝓕.hullIn X κ Λ ≤ D) (le : ∀ σ C, 𝓕.IsCut V j σ C X → ∀ Λ, 0 ≤ Λ → σ * 𝓕.hullIn C κ Λ ≤ c) (lt : c < c') :
    ∃ η > 0, ∀ᶠ Λ in atTop, Bounds 𝓕 V j κ X η Λ c' := by
  obtain ⟨d, lo, hi⟩ := exists_between lt
  obtain ⟨L, near⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ Λ : NNReal, 𝓕.hullIn X κ Λ) (sub_pos.2 hi))
  have price (n) := mul_nonneg L.coe_nonneg (p n).le
  obtain ⟨η, η0, b⟩ : ∃ η > 0, Bounds 𝓕 V j κ X η L d := by
    by_contra! n
    simp only [Bounds, ← Ultrafilter.eventually_not, not_forall, exists_prop, not_le] at n
    obtain ⟨η, -, e, n⟩ := exists_slow_pos n
    obtain ⟨σ, C, c, q⟩ := x.exists_isCut n e
    have s : Tendsto _ _ (𝓝 (𝓕.hullIn C κ L)) := 𝓕.tendsto_lim (a := 0) (b := L) <| c.isSub.mono fun n c =>
      ⟨div_nonneg (Sys.hull_nonneg (price n)) (p n).le, (div_le_iff₀ (p n)).2 (Sys.hull_le c.source (price n))⟩
    refine ((le σ C c L L.2).trans_lt lo).not_ge (ge_of_tendsto (c.share.mul s) ?_)
    filter_upwards [q, x, c.isSub] with n q o c
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos o.pos (p n)), Sys.rank_mul_hull c.source (price n)]
    linarith
  refine ⟨η, η0, (eventually_ge_atTop (L : ℝ)).mono fun Λ l => ?_⟩
  have l0 := L.coe_nonneg.trans l
  have : 𝓕.hullIn X κ Λ ≤ _ := le_ciSup (f := fun Λ : NNReal => 𝓕.hullIn X κ Λ) ⟨D, Set.forall_mem_range.2 fun Λ => bound Λ Λ.2⟩ ⟨Λ, l0⟩
  filter_upwards [x, b, ((tendsto_hullIn x p l0).sub (tendsto_hullIn x p L.coe_nonneg)).eventually_le_const (u := c' - d) (by linarith)] with n x b h C c
  rw [← sub_div, div_le_iff₀ (p n)] at h
  have := c.isSub.unnormalisedHull_sub_le x.source (price n) (mul_le_mul_of_nonneg_right l (p n).le)
  rw [x.raw_eq_rank_mul_hull, x.raw_eq_rank_mul_hull] at this
  linarith [b C c, mul_le_mul_of_nonneg_left h x.pos.le]

variable (t : 𝓕.Timed V j τ)
include t

theorem taylor (l : 0 < Λ) (s : 0 ≤ σ) (m : ℕ) (f : ℕ → ℝ) (h : ∀ r < m, 𝓕.hullIn (X * V ^ (r + 1)) κ Λ < σ * Λ)
    (b : ∀ r < m, ∃ η > τ * σ, Bounds 𝓕 V j κ (X * V ^ r) η Λ (f r)) : 𝓕.hullIn X κ Λ ≤ exp τ * Λ - ∑ r ∈ range m, τ ^ r / r ! * (Λ - f r) := by
  have time : Tendsto (fun n => (j n + m : ℕ) * (V n).rank) 𝓕.𝒰 (𝓝 τ) := by simpa [add_mul] using t.time.add (t.thin.const_mul (m : ℝ))
  refine le_of_tendsto_of_tendsto (tendsto_hullIn x p l.le) (((Cut.tendsto_pow t.thin time).mul_const Λ).sub
    (tendsto_finsetSum _ fun r _ => (Cut.tendsto_choose t.thin time r).mul_const _)) ?_
  choose! η lt b using b
  filter_upwards [x, t.over, (eventually_all_finite (Set.finite_Iio m)).2 fun r i => (b r i).and (((time.mul_const σ).eventually_le_const (lt r i)).and
    ((tendsto_hullIn (x.mul (t.over.pow _)) p l.le).eventually_le_const (h r i)))] with n x v b
  have := Cut.taylor (𝓕.term n).rich v.source x (j n) m le_rfl (mul_pos l (p n)) s (f · * κ n)
    (fun r i => by simpa [mul_assoc] using (div_le_iff₀ (p n)).1 (b r i).2.2)
    fun r i C c => (Sys.rank_mul_hull c.isSub.source (mul_pos l (p n)).le).trans_le ((b r i).1 C (Roofs.isCut_mono c (b r i).2.1))
  simp only [← sub_mul, ← mul_assoc, ← sum_mul] at this
  rw [div_le_iff₀ (p n)]
  linarith

theorem le_of_cuts {f : ℕ → ℝ} (bound : ∀ (r : ℕ) Λ, 0 ≤ Λ → 𝓕.hullIn (X * V ^ r) κ Λ < D * 4 ^ r)
    (le : ∀ r σ C, 𝓕.IsCut V j σ C (X * V ^ r) → ∀ Λ, 0 ≤ Λ → σ * 𝓕.hullIn C κ Λ ≤ f r) (s : HasSum (fun r => τ ^ r / r ! * f r) S) (l : 0 ≤ Λ) :
    𝓕.hullIn X κ Λ ≤ S := by
  have D0 : 0 < D := by simpa using bound 0 0 le_rfl
  have all : HasSum (fun r : ℕ => τ ^ r / r ! * (D * 4 ^ r)) (D * exp (τ * 4)) := by
    convert (Cut.hasSum_exp (τ * 4)).mul_left D using 2; ring
  refine (ge_of_tendsto' ((s.sub all).tendsto_sum_nat.add_const (D * exp (τ * 4))) fun a => ?_).trans_eq (by simp)
  refine Degree.le_of_small (fun δ => ∑ r ∈ range a, τ ^ r / r ! * (f r + δ - D * 4 ^ r) + D * exp (τ * 4)) (fun δ d => ?_) (by simp [mul_sub])
  choose η η0 b using fun r => exists_bounds (x.mul (t.over.pow r)) p (fun Λ l => (bound r Λ l).le) (le r) (lt_add_of_pos_right _ d)
  have high := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 5 by simp)
  have low := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 / 5 : ℝ)) (by norm_num) (by norm_num)).const_mul D).const_mul τ
  refine (ge_of_tendsto ((all.tendsto_sum_nat.const_add _).add (Cut.tendsto_tail (y := 5) t.nonneg (by simp))) ?_).trans_eq (add_zero _)
  filter_upwards [eventually_ge_atTop a, high.eventually_ge_atTop Λ, (eventually_all_finite (Set.finite_Iio a)).2 fun r _ =>
    (low.eventually_lt_const (u := η r) (by simpa using η0 r)).and (high.eventually (b r))] with m big l' b
  have := taylor (Λ := 5 ^ m) (σ := D * (4 / 5) ^ m) x p t (by positivity) (by positivity) m (fun r => D * 4 ^ r + if r ∈ range a then f r + δ - D * 4 ^ r else 0)
    (fun r i => (bound _ _ (by positivity)).trans_le (by rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ (by simp)]; gcongr; exacts [by simp, i])) fun r _ => by
      split_ifs with i
      · exact ⟨η r, by simpa using b r (mem_range.1 i)⟩
      · exact ⟨_, lt_add_one _, bounds_of_lt (x.mul (t.over.pow r)) p (by positivity) (by simpa using bound r _ (by positivity))⟩
  simp only [mul_sub _ (5 ^ m : ℝ), mul_add _ (D * _), mul_ite, mul_zero, sum_sub_distrib, sum_add_distrib, sum_ite_mem,
    inter_eq_right.2 (range_mono big), ← sum_mul] at this
  linarith [hullIn_mono x p l l']

end Maass.Varieties.Quotients
