import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Tate.IdeleClassContinuation
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Tate.SymplecticTransform

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped SchwartzMap Classical Matrix
variable {F : Type} [Field F] [NumberField F]

theorem rapid_dual (h k : 𝓢(mixedSpace F, ℂ)) (a b : Idele F) : Tate.Rapid (Tate.symplectic (test h k a b)) := (bruhat_test h k a b).symplectic.1

theorem symplectic_seed (h k : mixedSpace F → ℂ) : ∃ f, ∀ y, Tate.symplectic (seed h k) y = Tate.basic₂ f ((Tate.different F).1 • y) := by
  have : seed h k = Tate.basic₂ fun u => h (u 0) * k (u 1) := by
    ext y; simp only [seed, Tate.basic, Tate.basic₂, Fin.forall_fin_two, ite_zero_mul_ite_zero]
  exact this ▸ ⟨_, Tate.symplectic_basic₂ _⟩

theorem plain_dual (h k : mixedSpace F → ℂ) {a b : Idele F} {S} (p : ∀ v ∉ S, ‖ev v a.1‖ = 1) (q : ∀ v ∉ S, ‖ev v b.1‖ = 1) :
    Plain S fun y => Tate.symplectic (test h k a b) ((Tate.different F)⁻¹.1 • y) := by
  obtain ⟨f, e⟩ := symplectic_seed h k
  obtain ⟨t, u, w⟩ : ∃ t : Fin 2 → Adele F, (∀ v ∉ S, ∀ i, ‖ev v (t i)‖ = 1) ∧ ∀ y : Fin 2 → Adele F, ![b⁻¹.1 * y 0, a⁻¹.1 * y 1] = t * y :=
    ⟨![b⁻¹.1, a⁻¹.1], fun v n => by simp [p v n, q v n], fun y => by ext1 i; fin_cases i <;> rfl⟩
  simp only [symplectic_test, w, e]; simp only [mul_smul_comm, smul_smul, Units.mul_inv, one_smul]
  refine ⟨fun {y} n v s i => ?_, fun y v s l => ?_⟩
  · simpa [u v s] using (ite_ne_right_iff.1 (left_ne_zero_of_mul n)).1 i v
  have o : ‖ev v (primeIdele v).1‖ ≤ 1 := by simpa using Nat.cast_inv_le_one _
  congr 1
  · have (i) (v' : Place F) : ‖ev v' ((primeIdele v).1 * (t i * y i))‖ ≤ 1 ↔ ‖ev v' (t i * y i)‖ ≤ 1 := by
      obtain rfl | n := eq_or_ne v' v
      · simp only [map_mul, norm_mul, u _ s, one_mul, l, (mul_le_of_le_one_left (norm_nonneg _) o).trans (l i)]
      rw [map_mul, ev_primeIdele_ne n, one_mul]
    rw [mul_smul_comm]; exact if_congr (forall_congr' fun i => forall_congr' (this i)) (by simp) rfl
  have z := Tate.psi_finite_iff (z := (Tate.different F)⁻¹.1).2 (by simp) ((1 - (primeIdele v).1) * y 0) ⟨by simp, fun v' => by
    obtain rfl | n := eq_or_ne v' v
    · rw [map_mul, norm_mul, sub_eq_add_neg, map_add]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((IsUltrametricDist.norm_add_le_max ..).trans (by simpa using o))).trans (l 0)
    simp [ev_primeIdele_ne n]⟩
  rw [← mul_one (Tate.psi (-(_ • y) 0)), ← z, ← AddChar.map_add_eq_mul]
  congr 2; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem exists_continuation (h k : 𝓢(mixedSpace F, ℂ)) (C : ℕ → ℝ) (A : ℕ) : ∃ D, ∀ {H : GA F → ℂ} {χ : Class F →ₜ* Circle} {τ : ℝ} {a b : Idele F},
    Decays H C → (∀ t, χ (real F t) = Circle.exp (τ * t)) → b⁻¹.1 ∈ cube F 1 → (a⁻¹ * b).1 ∈ cube F 1 → ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
      (E (1 + τ * I) ≠ 0 → ∀ c, χ c ^ 2 = Circle.exp (2 * τ * pos c)) ∧
      (∀ s : ℂ, s.re = 4 → E s = poles τ s * pairing H (test h k a b) χ s ∧
        E (1 - s) = poles τ (1 - s) * pairing H (Tate.symplectic (test h k a b)) χ⁻¹ s) ∧
      ∀ s : ℂ, |s.re| ≤ A → ‖E s‖ ≤ D * inorm a ^ (2 * A + 12) * (1 + |s.im - τ|) ^ 2 := by
  obtain ⟨M, m⟩ := exists_spread (bruhat_seed h k).1 (A + 5)
  obtain ⟨N, n⟩ := exists_spread (bruhat_seed h k).symplectic.1 (A + 5)
  obtain ⟨P, p⟩ : ∃ P, ∀ y, ‖seed h k y‖ ≤ P := by simpa using (bruhat_seed h k).decay 0
  refine ⟨(A + 1) ^ 2 * (C (A + 5) * ((2 ^ Module.finrank ℚ F) ^ (2 * (A + 5)) * M + N) * (∫ c : Class F, Real.exp (-1 * |pos c|)) +
    C 0 * (‖Tate.symplectic (seed h k) ![0, 0]‖ + P)), fun {H χ τ a b} d e hb hab => ?_⟩
  have ha : a⁻¹.1 ∈ cube F 1 := by simpa using mul_mem_unitCube hab hb
  have B := bruhat_test h k a b
  obtain ⟨μ, mean, le⟩ := exists_hasMean (u := fun c => cosetMean H c * power χ (τ * I) c) (M := C 0) (d.continuous_cosetMean.mul (continuous_power ..)).measurable
    (fun c => by simpa [norm_power] using d.norm_cosetMean_le c) fun t c => by
      rw [← d.cosetMean_sq (real F (t / 2)) c, sq, ← real_add, add_halves, map_mul, power_apply, e]
      simp [← Complex.exp_add, mul_right_comm]
  have mean' : HasMean (fun c => cosetMean H c * power χ⁻¹ (↑(-τ) * I) c) μ := by
    convert mean.inv using 2 with c
    rw [d.cosetMean_inv, power_apply, power_apply, show χ⁻¹ c = (χ c)⁻¹ from rfl]; simp
  have R (χ) {Φ} (r : Tate.Bruhat Φ) := half_regular χ (d.measurable_theta r.1) fun A => ⟨_, d.norm_theta_le (exists_spread r.1 A).choose_spec⟩
  refine ⟨fun s => poles τ s * (half χ (theta H (test h k a b)) s + half χ⁻¹ (theta H (Tate.symplectic (test h k a b))) (1 - s)) +
    μ * (Tate.symplectic (test h k a b) 0 * (s - τ * I) - test h k a b 0 * (s - τ * I - 1)), ?_, fun z c => ?_, fun s l => ?_, fun s l => ?_⟩
  · have : Differentiable ℂ _ := fun s => (R χ B s).2
    have : Differentiable ℂ _ := fun s => (R χ⁻¹ B.symplectic s).2
    unfold poles; fun_prop
  · have := mean.eq_one (fun h => z (by simp [h, poles])) (d := c ^ 2) (z := power χ (τ * I) c ^ 2) fun x => by rw [d.cosetMean_sq, map_mul, map_pow]; ring
    rw [power_apply, mul_pow, neg_mul, Complex.exp_neg, inv_pow, ← Complex.exp_nat_mul, mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at this
    ext; rw [Circle.coe_pow, this, Circle.coe_exp]; congr 1; push_cast; ring
  · have l : 1 < s.re := by linarith
    have o : poles τ (1 - s) = poles (-τ) s := by simp only [poles, Complex.ofReal_neg]; ring
    dsimp only
    rw [o, d.pairing_eq χ l B.1, d.pairing_eq χ⁻¹ l B.symplectic.1, integral_halves χ (R χ B s).1 (R χ⁻¹ B.symplectic _).1 mean l (d.theta_eq B),
      integral_halves χ⁻¹ (R _ B.symplectic s).1 (R _ B.symplectic.symplectic _).1 mean' l (d.theta_eq B.symplectic), B.involution, inv_inv]
    exact ⟨rfl, by push_cast [sub_sub_cancel]; ring⟩
  have := inorm_pos a; have := inorm_pos b; have := d.nonneg 0; have := d.nonneg (A + 5); have := m.nonneg; have := n.nonneg
  have := (norm_nonneg _).trans (p 0)
  have a1 := inorm_le_of_unitCube ha; have ba := inorm_le_of_unitCube hab
  rw [map_inv, inv_le_one₀ (inorm_pos a)] at a1; rw [map_mul, map_inv, inv_mul_le_one₀ (inorm_pos a)] at ba
  have h1 := norm_half_le χ (s := s) (d.norm_theta_le ((m.test ha hb).mono le_rfl
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := 2 * A + 12) a1)))) (by push_cast; linarith [abs_le.1 l])
  have h2 := norm_half_le χ⁻¹ (s := 1 - s) (d.norm_theta_le (n.dual ha hab)) (by rw [Complex.sub_re, Complex.one_re]; push_cast; linarith [abs_le.1 l])
  have h3 : ‖test h k a b 0‖ ≤ inorm a ^ (2 * A + 12) * P := by
    simp only [test_eq_seed, norm_mul, Complex.norm_of_nonneg (inorm_pos _).le]
    grw [p, ba, ← sq]; gcongr; omega
  have h4 : ‖Tate.symplectic (test h k a b) 0‖ ≤ inorm a ^ (2 * A + 12) * ‖Tate.symplectic (seed h k) ![0, 0]‖ := by
    grw [← a1]; simp [symplectic_test]
  have h5 : ‖s - τ * I‖ + 1 ≤ (A + 1) * (1 + |s.im - τ|) := by
    have : ‖s - τ * I‖ ≤ |s.re| + |s.im - τ| := by simpa using Complex.norm_le_abs_re_add_abs_im (s - τ * I)
    nlinarith [abs_nonneg (s.im - τ), A.cast_nonneg (α := ℝ)]
  have h6 := (norm_sub_le (s - τ * I) 1).trans (by simpa using h5)
  have h7 := (le_add_of_nonneg_right zero_le_one).trans h5
  have h8 := le_self_pow₀ ((le_add_of_nonneg_left (norm_nonneg _)).trans h5) two_ne_zero
  exact (norm_add_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le h7 h6) (norm_add_le_of_le h1 h2))
    (norm_mul_le_of_le le (norm_sub_le_of_le (norm_mul_le_of_le h4 (h7.trans h8)) (norm_mul_le_of_le h3 (h6.trans h8))))).trans_eq (by ring)

end Automorphic.Rankin
