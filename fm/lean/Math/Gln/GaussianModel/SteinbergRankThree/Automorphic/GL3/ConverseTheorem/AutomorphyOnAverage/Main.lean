import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.AutomorphyOnAverage.Coefficients
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.AutomorphyOnAverage.NoGrowth
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.Main

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement Filter Set Real Topology
open MvPolynomial (eval)

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {F : Forms k}
  (P : F.ImaginaryQuadraticCuspFormHypotheses) (sq : HasMeanSquares F)

namespace Average
variable {K : ℕ} [NeZero K] {A B θ ε : ℝ}

variable (F K A ε) in
def Vanishes (N : ℕ) (ex : Finset ℕ) (θ : ℝ) (M : Power k → ℂ) : Prop :=
  ∀ᶠ D in atTop, ∀ y R b, IsNarrowOfSize F K N ex θ D y R b → ‖eval (shift M (1 / 2)) b‖ ≤ R * exp (A * D - 10 * ε * y)

include P sq

theorem linear_le (hθ : θ ∈ Ioc 0 1) (hε : 0 < ε) (hK : 14 * A ≤ ε * K) :
    ∀ᶠ θ' in 𝓝[>] 0, ∀ N ex M, Vanishes F K A ε N ex θ' M → ∀ᶠ x in atTop, ∀ u,
      IsOrthogonal F K ex (exp (θ / (2 * K) * x)) x u →
      ‖eval (shift M (1 / 2)) (lin (bin k K ex x) u)‖ ≤ exp (-9 * ε * x) * len (bin k K ex x) u := by
  have K1 : (1 : ℝ) ≤ K := mod_cast NeZero.one_le
  filter_upwards [narrow_orthogonal P sq (K := K) NeZero.one_le (β := θ / 6) (by linarith [hθ.1])] with θ' h N ex M van
  filter_upwards [(tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 3 / K)).eventually ((h N).and van),
    eventually_ge_atTop 0, (tendsto_exp_mul (half_pos hε)).eventually_ge_atTop ((K * j₀ K) ^ K)] with x ⟨h, van⟩ x0 big u hu
  have e : θ / 6 * (3 / K * id x) = θ / (2 * K) * x := by rw [id]; ring
  have := len_nonneg (bin k K ex x) u
  have le : A / K ≤ ε / 14 := by rw [div_le_iff₀ (by positivity)]; linarith
  grw [van _ _ _ (h ex _ x u (by rw [e]) ⟨by grw [e, hθ.2, ← K1]; linarith, by rw [id]; field_simp; rfl⟩ hu),
    mul_right_comm, big, ← exp_add, id]
  gcongr exp ?_ * _
  linear_combination 3 * x * le + 2 / 7 * mul_nonneg hε.le x0

theorem frobenius_le (hθ : θ ∈ Ioc 0 1) (hε : ε ∈ Ioc 0 1) (K2 : 2 ≤ K) (hK : 14 * A ≤ ε * K) (B0 : 0 ≤ B)
    (hB : 2 * K * B * θ ≤ ε) : ∀ᶠ θ' in 𝓝[>] 0, ∀ N ex M (U : ℝ → _), Vanishes F K A ε N ex θ' M →
      (∀ᶠ x in atTop, IsDual F K ex B (exp (θ * x)) x (U x)) →
      ∀ᶠ x in atTop, ∀ τ ∈ F.small K (exp (θ * left K x)), ∀ y : Fin K → ℝ, (∀ i, y i ∈ Icc x (2 * x)) →
        ‖Fr (boosted F K ex M U ε τ) .univ y‖ ≤ exp (-ε * x) := by
  replace K2 : (2 : ℝ) ≤ K := mod_cast K2
  obtain ⟨θ0, θ1⟩ := hθ
  obtain ⟨ε0, ε1⟩ := hε
  filter_upwards [narrow_Fr P sq NeZero.one_le (Finset.card_fin K).le (β := θ / 14) (by positivity)] with θ' h N ex M U van dual
  filter_upwards [(tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 7)).eventually ((h N).and van), eventually_ge_atTop 2,
    (tendsto_exp_mul ε0).eventually_ge_atTop (Narrow.frSize (.univ : Finset (Fin K)) * (K * j₀ K) ^ K),
    eventually_forall_ge_atTop.2 ((tendsto_left K).eventually dual)] with x ⟨h, van⟩ x2 big dual τ hτ y hy
  rw [id] at h van
  have y0 (i) : 0 ≤ y i := by linarith [(hy i).1]
  have := van _ _ _ <| h ex B τ y (fun ξ => lin (bin k K ex (left K ξ)) (U (left K ξ) τ ξ)) (exp (ε * x))
    ⟨one_le_exp (by positivity), exp_le_exp.2 (by nlinarith)⟩ (fun i _ => ⟨by nlinarith [(hy i).1], by linarith [(hy i).2]⟩)
    fun c _ ⟨i, hi⟩ => by
      have lo := (hy i).1.trans (Finset.single_le_sum (fun i _ => y0 i) hi)
      have hi : ∑ i ∈ c, y i ≤ K * (2 * x) := by
        grw [Finset.sum_le_card_nsmul c y _ fun i _ => (hy i).2, nsmul_eq_mul, card_finset_fin_le c]
      refine ⟨_, _, _, dual _ lo, exp_le_exp.2 ?_, ?_, F.small_mono le_rfl (by grw [left_mono K lo]) hτ, mem_left K _, rfl⟩
      · grw [← le_left, ← lo]; nlinarith
      · grw [← exp_mul, left_le, hi, ← hB]; apply le_of_eq; ring_nf
  have lo : K * x ≤ ∑ i, y i := by simpa using Finset.card_nsmul_le_sum .univ y x fun i _ => (hy i).1
  rw [map_Fr, mul_pow, ← mul_assoc] at this
  unfold boosted share
  rw [Fr_scale (χ := fun ξ => (exp (7 * ε * ξ) : ℂ)) _ _ _ (by simp) (by simp [mul_add, exp_add]), norm_mul,
    Complex.norm_of_nonneg (exp_pos _).le]
  grw [this, big]
  simp only [← exp_nat_mul, ← exp_add, exp_le_exp]
  have x0 : 0 ≤ x := by positivity
  linear_combination 3 * ε * lo + x / 2 * hK + 3 / 2 * ε * x * K2 + mul_nonneg ε0.le x0

end Average

include P sq in
open Average in
theorem averageTheorem (dual : HasDualSums F) (fam : HasFamilies F) : F.AverageTheorem := by
  intro δ hδ A A0
  obtain ⟨ε, rfl⟩ : ∃ ε, δ = 10 * ε := ⟨δ / 10, by ring⟩
  have hε : ε ∈ Ioc 0 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  obtain ⟨K, K2, hK⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_natCast_atTop_atTop.const_mul_atTop hε.1).eventually_ge_atTop (14 * (2 * A + 2)))).exists
  have : NeZero K := ⟨by omega⟩
  obtain ⟨B, B1, hB⟩ := dual K NeZero.one_le
  obtain ⟨θ, θ0, lt⟩ := exists_pos_mul_lt hε.1 (2 * K * B)
  have le : θ * B ≤ ε := by grw [← lt.le, ← K2]; push_cast; nlinarith
  have hθ : θ ∈ Ioc 0 1 := ⟨θ0, by nlinarith [hε.2]⟩
  obtain ⟨θ', ⟨li, fr⟩, pos⟩ := (((linear_le P sq hθ hε.1 hK).and
    (frobenius_le P sq hθ hε K2 hK (by positivity) lt.le)).and self_mem_nhdsWithin).exists
  filter_upwards [fam K K2 θ' pos] with N hN odd M ⟨T, hM⟩ hol
  obtain ⟨p, big, hp⟩ := Nat.exists_infinite_primes ((NumberField.discr k).natAbs + 1)
  obtain ⟨ex, -, hex⟩ := hN odd p hp fun h =>
    (Nat.le_of_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero k)) (Int.natCast_dvd.1 h)).not_gt big
  obtain ⟨c, c1, hc⟩ := nearly_vanishes ex P hM hδ hol A0 K
  have van : Vanishes F K (2 * A + 2) ε N ex θ' M := (hc.and (hex c c1)).mono fun D ⟨h, w, hw⟩ => h _ w hw
  have (x : ℝ) : ∃ U : F.Form → ℝ → Power k → ℂ, (∀ τ n, Continuous (U τ · n)) ∧
      ((∃ U, IsDual F K ex B (exp (θ * x)) x U) → IsDual F K ex B (exp (θ * x)) x U) := by
    by_cases h : ∃ U, IsDual F K ex B (exp (θ * x)) x U
    · refine h.imp fun U hU => ⟨fun τ n => ?_, fun _ => hU⟩
      obtain ⟨φ, -, e⟩ := hU.poly τ n
      simp only [e]; fun_prop
    · exact ⟨0, fun _ _ => continuous_const, (absurd · h)⟩
  choose U cont hU using this
  have all : ∀ᶠ x in atTop, (F.small K (exp (θ * x))).Finite ∧ (F.small K (exp (θ * x))).ncard ≤ exp (θ * x) ^ B ∧
      IsDual F K ex B (exp (θ * x)) x (U x) := by
    filter_upwards [(tendsto_exp_mul θ0).eventually (hB ex), eventually_ge_atTop 0, eventually_mul_le_exp θ0 1] with x h x0 x1
    exact ⟨h.1, h.2.1, hU x (h.2.2 x ⟨by rw [log_exp]; nlinarith [le.trans hε.2], by linarith⟩)⟩
  obtain ⟨Y, Z, hZ, h⟩ := Setup.decays
    ⟨hθ, hε.1, le, cont, all, li N ex M van, fr N ex M U van (all.mono fun _ h => h.2.2)⟩ hM sq
  exact h.conclude sq dual hM hZ hε.1 P

end AutomorphicGLn.Converse
