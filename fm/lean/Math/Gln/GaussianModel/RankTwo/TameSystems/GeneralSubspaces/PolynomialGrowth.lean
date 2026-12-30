import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.HallPetridis
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.Submodularity
import Gln.GaussianModel.MaassForms.Variety.StableHull.Basic

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology General

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {N A G G' : ∀ n, (Ω n).Sub Unit} {X : ∀ n, Sys (Ω n)} {S : I → Set Site} {u c s : ℝ}

theorem IsGeneral.ideal (g : 𝓕.IsGeneral N A G) (x : 𝓕.Over fun n => sys (N n) (A n)) : 𝓕.IsSubsystem N A G 1 := by
  obtain ⟨σ, h⟩ := exists_isSubsystem g.const g.le A
  rwa [h.le_one.antisymm (le_of_forall_sub_le fun θ p => ?_)] at h
  obtain ⟨X, r, f⟩ := g.fills θ p
  refine ge_of_tendsto h.share ?_
  filter_upwards [x, r.over, f] with n x r f using (le_div_iff₀ (Sys.over_sys.1 x).2.2).2 (f.le_excess_of_fills r.pos)

theorem IsGeneral.copy (g : 𝓕.IsGeneral N A G) (σ : I → Equiv.Perm Site) :
    𝓕.IsGeneral (fun n => perm (σ n) (N n)) (fun n => perm (σ n) (A n)) fun n => perm (σ n) (G n) :=
  ⟨g.const.mono fun n => (𝓕.const n).perm_mem _, g.le.mono fun _ l => (perm _).mono l,
    fun θ p => (g.fills θ p).imp fun _ h => ⟨h.1, h.2.mono fun _ f => f.copy _⟩⟩

variable (𝓕) in
def HasPolynomialGrowthBound (X : ∀ n, Sys (Ω n)) (u c : ℝ) : Prop := ∀ (T : 𝓕.Pad) (t σ Λ Λ' : ℝ), T.width = (fun _ => t) → 𝓕.Absorbed (T.sys * X) T.κ → 0 < σ →
  (t + u + c / σ) ^ 2 ≤ Λ → Λ ≤ Λ' → 𝓕.hullIn (T.sys * X) T.κ Λ' ≤ 𝓕.hullIn (T.sys * X) T.κ Λ + σ * (Λ' - Λ)

variable [∀ n, Complete (Ω n)]

theorem Rational.uncrowded (x : 𝓕.Rational X) (d : ∀ i, 𝓕.deg X i ≤ c) : 𝓕.HasPolynomialGrowthBound X 0 c := fun T t σ Λ Λ' w a p l l' => by
  have t0 : 0 < t := by simpa [w] using T.width_pos 0
  refine a.even_mul T.κ_pos T.even x p (le_trans ?_ l) l'
  have := deg_nonneg (𝓕 := 𝓕) X 1
  have := this.trans (d 1)
  simp only [w, Fin.prod_univ_two, add_zero, sq]
  gcongr <;> apply d

theorem HasPolynomialGrowthBound.eventually_hasRatioModuloSubsystem (h : 𝓕.HasPolynomialGrowthBound (fun n => sys (N n) (A n)) u c) (x : 𝓕.Over fun n => sys (N n) (A n)) (u0 : 0 ≤ u) (c0 : 0 < c) (s1 : 1 < s)
    (o : ∀ᶠ n in 𝓕.𝒰, (S n).Countable ∧ On (S n) (N n) ∧ On (S n) (A n)) : ∀ᶠ t : ℝ in atTop,
      ∃ X, 𝓕.Rational X ∧ (∀ i, 𝓕.deg X i ≤ 8 * t) ∧ ∀ᶠ n in 𝓕.𝒰, HasRatioModuloSubsystem (𝓕.const n) (S n) s (40 * c / t) (X n) (N n) (A n) := by
  obtain ⟨σ, σ0, σ1, small⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 10 ∧ 50 * σ ≤ s - 1 :=
    ⟨min (1 / 10) ((s - 1) / 50), lt_min (by simp) (by linarith), min_le_left .., by linarith [min_le_right (1 / 10) ((s - 1) / 50)]⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((u + c / σ) / σ)] with t t0 big
  rw [div_le_iff₀ σ0] at big
  obtain ⟨T, w, a⟩ := exists_pad (fun _ : Unit => x) (a := fun _ => t) fun _ => t0
  have q := sq_pos_of_pos t0
  have y := T.over.mul x
  have mean := h T t σ ((1 + σ) ^ 2 * t ^ 2) (4 * t ^ 2) w (a ()) σ0 (by rw [← mul_pow]; gcongr; linarith) (by gcongr; nlinarith)
  grw [hullIn_le y T.κ_pos (Λ := (1 + σ) ^ 2 * t ^ 2) (by positivity)] at mean
  have tail := h T t (4 * c / t) (2 * t ^ 2) (4 * t ^ 2) w (a ()) (by positivity) (by
    rw [show c / (4 * c / t) = t / 4 by field_simp]
    have : u ≤ t / 10 := by nlinarith [div_pos c0 σ0]
    nlinarith) (by linarith)
  rw [show 4 * c / t * (4 * t ^ 2 - 2 * t ^ 2) = 8 * (c * t) by field_simp; ring] at tail
  have A₀ := tendsto_hullIn T.over T.κ_pos (Λ := 4 * t ^ 2) (by positivity)
  rw [T.isPad.hullIn_eq (by positivity), w, Fin.prod_const, min_eq_left (by linarith)] at A₀
  have A₄ := tendsto_hullIn y T.κ_pos (Λ := 4 * t ^ 2) (by positivity)
  have A₂ := tendsto_hullIn y T.κ_pos (Λ := 2 * t ^ 2) (by positivity)
  obtain ⟨X, spec⟩ : ∃ X : ∀ n, Sys (Ω n), ∀ᶠ n in 𝓕.𝒰, ((X n).IsSub (𝓕.const n) (T.sys n) ∧ 1 / 8 * (T.sys n).rank ≤ (X n).rank) ∧
      HasRatioModuloSubsystem (𝓕.const n) (S n) s (40 * c / t) (X n) (N n) (A n) := by
    refine (Filter.skolem (P := fun n (X : Sys (Ω n)) => (X.IsSub (𝓕.const n) (T.sys n) ∧ 1 / 8 * (T.sys n).rank ≤ X.rank) ∧
      HasRatioModuloSubsystem (𝓕.const n) (S n) s (40 * c / t) X (N n) (A n))).1 ?_
    filter_upwards [o, x, T.over, A₀.eventually_const_le (u := 4 / 5 * t ^ 2) (by linarith),
      (A₄.sub A₀).eventually_le_const (u := (s - 1) * t ^ 2 / 5) (by nlinarith [mul_pos σ0 q, mul_pos σ0 (mul_pos σ0 q), mul_pos σ0 (mul_pos σ0 (mul_pos σ0 q))]),
      (A₄.sub A₂).eventually_le_const (u := 10 * (c * t)) (by linarith [mul_pos c0 t0])] with n o x pad full growth tail
    have κ := T.κ_pos n
    rw [Sys.over_sys] at x
    rw [le_div_iff₀ κ] at full
    rw [← sub_div, div_le_iff₀ κ, Pi.mul_apply, mul_comm (T.sys n)] at growth tail
    refine exists_hasRatioModuloSubsystem (Λ := 4 * t ^ 2 * T.κ n) (𝓕.term n).rich o.1 x.1 o.2.1 o.2.2 x.2.2 pad (by positivity) s1 (by linarith) (by linarith) ?_
    rw [show 4 * t ^ 2 * T.κ n / 2 = 2 * t ^ 2 * T.κ n by ring]
    exact tail.trans_eq (by field_simp; ring)
  obtain ⟨r, d⟩ := T.rational.of_share (by simp) (spec.mono fun _ h => h.1)
  exact ⟨X, r, fun i => (d i).trans_eq (by rw [T.even.deg_eq, w]; ring), spec.mono fun _ h => h.2⟩

end Maass.Varieties
