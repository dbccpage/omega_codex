import Gln.GaussianModel.RankTwo.Automorphic.Covers.Conductor.MaximumPrinciple
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Conductor.BesselInequality
import Gln.GaussianModel.RankTwo.Automorphic.Twists.CoverEquations

noncomputable section
namespace Automorphic.Conductor
open Filter Topology Finset NumberField Real Module
open Complex (I)
variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (W : Weil F G) [W.HasLocal] {f : G → ℂ}

theorem eventually_height (h : IsChar 2 f) : ∀ᶠ k : ℕ in atTop, ∀ᶠ B : ℝ in atTop, ∃ T ∈ Set.Icc (B ^ k) (2 * B ^ k), ∃ c, ∀ {𝔮 χ}, Twist W 𝔮 B χ →
    ∀ t : ℝ, |t - T| ≤ B ^ 2 → |W.conductor (f * χ) (1 / 2 + t * I) - W.conductor (f * χ) (exp B) - c| ≤ (B ^ 9)⁻¹ := by
  let e := 14 * Fintype.card (Option (InfinitePlace F)) + 13
  filter_upwards [eventually_ge_atTop (2 * e * 4)] with k large
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop (88 * (2 * finrank ℚ F) : ℝ),
    (Polynomial.tendsto_div_exp_atTop ((.X ^ 2) ^ e + 1)).eventually_le_const one_pos] with B three big far
  have lo := Nat.le_ceil B
  have hi : ⌈B⌉₊ ≤ B ^ 2 := by nlinarith [Nat.ceil_lt_add_one (a := B) (by positivity)]
  obtain ⟨T, mem, z, near⟩ := exists_drop (ι := {x : _ × Hecke F × Place F × ℝ // W.Matches x.1 x.2.1 ∧ Admissible x.2.2.1 B x.2.1 ∧ |x.2.2.2| ≤ B ^ 2})
    (a := fun i => W.terms (f * i.1.1)) (t := fun i (v : Option _) => v.elim i.1.2.2.2 i.1.2.1.t) (b := ⌈B⌉₊) (y := exp B) none
    (fun i => measurable_terms W (h.mul i.2.1.1)) (fun i => W.norm_terms_le (h.mul i.2.1.1).norm_le) (mod_cast three.trans lo) (big.trans lo)
    (fun i v => by grw [← lo]; cases v; exacts [i.2.2.2, (i.2.2.1.le _).trans (lo.trans hi)])
    (fun i j η p le => terms_sub_le h i.2.1 j.2.1 (funext fun v => by
      by_cases e : v = Units.dirichletUnitTheorem.w₀ <;> simp [e, i.2.2.1.odd, j.2.2.1.odd, i.2.2.1.even, j.2.2.1.even]) p fun v => le v)
    (by grw [hi]; simpa [div_le_one (exp_pos B), e] using far) (B ^ k)
  refine ⟨T, ⟨mem.1, ?_⟩, z.re, fun {𝔮 χ} ⟨ψ, a, m⟩ t le => ?_⟩
  · grw [mem.2, hi, ← pow_mul, ← pow_mul, ← mul_assoc, two_mul (B ^ k)]; gcongr; linarith
  have := (Complex.abs_re_le_norm _).trans ((dist_eq_norm _ _).ge.trans (near ⟨(χ, ψ, 𝔮, t - T), m, a, le⟩))
  refine (le_of_eq_of_le (by simp [drop, LGroup.conductor]) this).trans ?_
  grw [← lo]; field_simp; linarith

instance hasConductors : W.HasConductors := .mk fun {f c} h one le co => by
  obtain ⟨C, size⟩ := exists_size W h
  filter_upwards [eventually_height W h, eventually_ge_atTop 21,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * |C| + 576 * finrank ℚ F)] with k height large huge
  filter_upwards [reflects_of_steady one le (2 * finrank ℚ F) k, eventually_ne_atTop 0] with l reflects l0
  obtain ⟨Q, good⟩ := ((eventually_cofinite.1 (Filter.Eventually.and co (eventually_poles W h))).image fun 𝔮 => (pnorm 𝔮 : ℝ)).bddAbove
  filter_upwards [height, reflects, size l, eventually_conductor_twist_sub_le W h l, eventually_ge_atTop 6, (tendsto_pow_atTop l0).eventually_gt_atTop Q]
    with B ⟨T, mem, z, near⟩ reflects size ⟨bad, few, far⟩ six lt
  have B1 : 1 ≤ B := by linarith
  refine ⟨T, mem, bad, by grw [few]; gcongr, fun 𝔮 m n => ?_⟩
  obtain e | ⟨θ, b⟩ := em' (∃ θ, Twist W 𝔮 B θ)
  · exact reflects T mem 𝔮 m (2 * log (pnorm 𝔮)) (by simpa using mul_nonneg (sq_nonneg (k : ℝ)) (log_nonneg B1))
      fun ψ a => (W.hecke ψ).elim fun χ m => (e ⟨χ, ψ, a, m⟩).elim
  refine reflects T mem 𝔮 m (2 * W.conductor (f * θ) (1 / 2 + T * I)) ?_ fun ψ a => ?_
  · have p := one_le_pow₀ (n := k) B1
    have move {s : ℂ} (re : 1 / 2 ≤ s.re) (le : ‖s‖ ≤ 4 * B ^ k) := abs_le.1 (abs_conductor_sub W (h.mul b.choose_spec.2.1) (R := B ^ (k + 1)) re
      (by rw [pow_succ]; nlinarith) (by rw [pow_succ]; nlinarith))
    have u := move (s := (4 : ℝ)) (by norm_num) (by simpa)
    have v := move (s := 1 / 2 + T * I) (by simp) (by grw [norm_add_le]; simp [abs_of_nonneg (show 0 ≤ T by linarith [mem.1])]; linarith [mem.2])
    have : 2 * C + 288 * finrank ℚ F * (k + 1) ≤ (k : ℝ) ^ 2 := by
      nlinarith [le_abs_self C, abs_nonneg C, (finrank ℚ F).cast_nonneg (α := ℝ), show (21 : ℝ) ≤ k from mod_cast large]
    simp only [log_pow, Nat.cast_succ, mul_one, Nat.cast_zero] at u v
    rw [abs_le]; constructor <;> linarith [abs_le.1 (size 𝔮 m θ b), mul_le_mul_of_nonneg_right this (log_nonneg B1)]
  obtain ⟨χ, hχ⟩ := W.hecke ψ
  obtain ⟨sum, poles⟩ := not_not.1 fun k => (good ⟨𝔮, k, rfl⟩).not_gt (lt.trans_le (mem_moduli.1 m).2.1)
  obtain ⟨Λ, done⟩ := W.completed (h.mul hχ.1)
  refine ⟨W.terms (f * χ), _, Λ, poles χ ψ hχ a.primitive a.modulus ▸ done, W.norm_terms_le (h.mul hχ.1).norm_le,
    sum χ ψ hχ a.primitive a.modulus, fun t le => ?_⟩
  change |2 * W.conductor (f * χ) _ - _| ≤ _
  have : 6 * (B ^ 9)⁻¹ ≤ (B ^ 8)⁻¹ := by field_simp; exact six
  replace a : Twist W 𝔮 B χ := ⟨ψ, a, hχ⟩
  rw [abs_le]; constructor <;> linarith [abs_le.1 (near a t le), abs_le.1 (near b T (by simp [sq_nonneg])), far 𝔮 m n a b, far 𝔮 m n b a]

end Automorphic.Conductor
