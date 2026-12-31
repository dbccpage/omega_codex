import Gln.GaussianModel.RankTwo.Automorphic.Shimura.UnitaryAxis
import Gln.GaussianModel.RankTwo.Automorphic.Shimura.Mellin.TestFunction
import Gln.GaussianModel.RankTwo.Automorphic.Shimura.Mellin.EulerProduct
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Existence

noncomputable section
namespace Automorphic.Shimura
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open MeasureTheory hiding integral
open mixedEmbedding (mixedSpace)
open scoped Classical ContDiff Matrix
variable {F : Type} [Field F] [NumberField F]

theorem exists_place (T : Finset (Place F)) : ∃ v, v ∉ T := by
  let N := ∏ v ∈ T, pnorm v
  have n : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => (one_lt_pnorm v).ne_zero
  obtain ⟨𝔪, m, l⟩ := (Ideal.span {((N + 1 : ℕ) : 𝓞 F)}).exists_le_maximal <| mt Ideal.absNorm_eq_one_iff.2 <| by
    rw [Ideal.absNorm_span_natCast]; simp [n, Module.finrank_pos.ne']
  refine ⟨⟨𝔪, m.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField m (RingOfIntegers.not_isField F)⟩, fun i => m.ne_top ?_⟩
  rwa [Ideal.span_singleton_le_iff_mem, Nat.cast_succ, 𝔪.add_mem_iff_right (𝔪.mem_of_dvd (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem pnorm i)) 𝔪.absNorm_mem),
    ← Ideal.eq_top_iff_one] at l

theorem exists_class (ψ : Hecke F) : ∃ χ : Class F →ₜ* Circle, ∀ v : Place F, ¬v.asIdeal ∣ ψ.𝔪 →
    χ (primeClass v) = ψ.χ v.asIdeal ∧ ∀ u, ‖u.val‖ = 1 → χ (atFin v u) = 1 := by
  obtain ⟨χ, triv, e, -⟩ := GaussianFoundations.HeckeCharacters₂.exists_idelic ψ
  refine ⟨⟨QuotientGroup.lift _ χ.toMonoidHom (by rintro _ ⟨a, rfl⟩; exact triv a), continuous_quot_lift _ χ.continuous⟩, fun v n =>
    ⟨(e v _ (isCoprime_place.2 n)).trans ?_, fun u o => Circle.ext ((e v u (isCoprime_place.2 n)).trans (by simp [GaussianFoundations.HeckeCharacters₂.ord_eq_zero o]))⟩⟩
  rw [GaussianFoundations.HeckeCharacters₂.ord, Units.val_mk0, valued_prime]; simp

theorem no_poles [HasSaving] (f : Eigenform F) : ∀ᶠ S in .atTop, ∀ (ψ : Hecke F) (L : ℂ → ℂ), MeromorphicOn L .univ →
    (∀ s : ℂ, 3 < s.re → L s = twisted (adjoint f S) ψ s) → ∀ s : ℂ, s.re = 1 / 2 → 0 ≤ meromorphicOrderAt (fun s => (s - drift ψ * .I - 1 / 2) ^ 2 * L s) s := by
  obtain ⟨R, φ, has, -, y, ne⟩ := Vectors.exists_space f
  filter_upwards [eventually_outside (eventually_not_dvd f.level_ne_bot), eventually_outside (eventually_localLevel (diagonalGL y 1) ⊤),
    eventually_outside (eventually_unit (different F)), eventually_outside (eventually_unit (diag (.mk0 (2 : F) two_ne_zero)))]
    with S level near dif odd ψ L mero eq s line
  obtain ⟨T, t⟩ : ∃ T : Finset _, ∀ v, v ∈ T ↔ v ∈ S ∨ v.asIdeal ∣ ψ.𝔪 := ⟨S ∪ primeFactors ψ.𝔪, by simp [mem_primeFactors ψ.ne_bot]⟩
  have out {v} (n : v ∉ T) := not_or.1 (mt (t v).2 n)
  have m := (has.toIsVector.mono T.empty_subset).right fun v n _ => near v (out n).1
  obtain ⟨χ, same⟩ := exists_class ψ
  obtain ⟨ψ₂, two, val, power⟩ := exists_square (T := T) fun _ n => (out n).2
  obtain ⟨k, τ, E, e⟩ := ψ₂.exists_E
  obtain ⟨Φ, c, entire, nz⟩ := exists_local m (fun v n => level v (out n).1) (fun v n => (same v (out n).2).2) (by simpa [Vectors.W_rightBy]) s
  let X : Tensor F := ⟨_, Φ, fun γ _ => m.left γ, c.toTest⟩
  have fit {v} (n : v ∉ T) : Fit v X := by
    obtain ⟨𝔫, -, d, g⟩ := m.level
    refine ⟨by simpa only [fin_diag, Units.val_mk0, map_ofNat] using odd v (out n).1, dif v (out n).1, m.smooth,
      ⟨𝔫, mt (d v n) (level v (out n).1), fun k i => BoundedContinuousFunction.ext fun x => g.right x i⟩,
      fun x u l => c.off n (by simp) (by simp +contextual) (by simpa using l), fun x l => by_contra fun z => l.not_ge ((c.mem z).2 v)⟩
  let Z (s) := ∫ y in unitsOff T, integrand X.φ Φ χ s y
  let M (s : ℂ) := (2 * s - τ * .I - 1) ^ k * L s
  have den : Differentiable ℂ fun s => E (2 * s) := e.mild.1.comp (by fun_prop)
  have key {v} (n : v ∉ T) : (-1 : ℤ) ≤ meromorphicOrderAt M s ∧ (ψ.χ v.asIdeal ^ 2 ≠ (pnorm v : ℂ) ^ (2 * s - 1) → 0 ≤ meromorphicOrderAt M s) := by
    rw [← (same v (out n).2).1, ← meromorphicOrderAt_mul_of_ne_zero (g := fun s => Z s / E (2 * s))
      ((entire.analyticAt s).div (den.analyticAt s) (e.ne_zero (by simp [line]))) (div_ne_zero nz (e.ne_zero (by simp [line])))]
    have u (s : ℂ) : (fun x => classSum (fun t => Φ t.1 * torus X.φ t) x * χ x * Complex.exp ((1 - s) * pos x)) = classSum (integrand X.φ Φ χ s) := by
      ext x; simp [classSum, integrand, tsum_mul_right]
    have cts := c.continuous
    refine (fit n).order (a := classSum fun t => Φ t.1 * torus X.φ t) (.tsum fun a => (Continuous.measurable (f := fun t : Idele F => Φ t.1 * torus X.φ t)
      (by fun_prop)).comp (by fun_prop)) (const_eq m c.zero) (c.vanish _) χ (σ := 3)
      (fun z _ => ((entire.analyticAt z).meromorphicAt.div (den.analyticAt z).meromorphicAt).mul (.fun_mul (by fun_prop) (mero z trivial)))
      (fun z l => u z ▸ (integral_classSum (c.integrable χ _ (by linarith))).1) (fun z l => ?_) line
    rw [u, (integral_classSum (c.integrable χ _ (by linarith))).2, c.integral_eq χ m (fun v n => ⟨level v (out n).1, dif v (out n).1⟩)
      (fun v n k => by rw [(same v (out n).2).1]; rfl) (by linarith) (hasProd_square level t val (by linarith)), ← eq z l, Pi.mul_apply, Pi.div_apply, e.eq (by simp; linarith)]
    have := GaussianFoundations.Statement.Hecke.den_ne (s := 2 * z) (τ := τ) (m := k) (by simp; linarith)
    field_simp
  by_cases p : ψ₂.IsPower (2 * s - 1)
  · obtain ⟨v, n⟩ := exists_place T
    obtain ⟨rfl, a⟩ := e.isPower_iff.1 p
    have b : 2 * s - 1 = 2 * drift ψ * Complex.I := by simpa [two] using eq_drift p
    rw [show (fun z => (z - drift ψ * .I - 1 / 2) ^ 2 * L z) = (fun _ => 2⁻¹) * ((· - s) * M) by
        ext z; simp only [M, Pi.mul_apply, ← a, show drift ψ * Complex.I = s - 1 / 2 by linear_combination -b / 2]; ring,
      meromorphicOrderAt_mul_of_ne_zero analyticAt_const (by simp), meromorphicOrderAt_mul (by fun_prop) (.fun_mul (by fun_prop) (mero s trivial)),
      meromorphicOrderAt_id_sub_const]
    exact le_trans (by decide) (add_le_add le_rfl (key n).1)
  obtain ⟨v, n, z⟩ := not_forall₂.1 (mt (power _).2 p)
  rw [← meromorphicOrderAt_mul_of_ne_zero (g := fun s : ℂ => (2 * s - τ * .I - 1) ^ k) (by fun_prop) (e.den_ne p), Pi.mul_def]
  simp only [mul_left_comm _ (_ ^ 2)]
  rw [← Pi.mul_def, meromorphicOrderAt_mul (by fun_prop) (.fun_mul (by fun_prop) (mero s trivial))]
  exact add_nonneg (AnalyticAt.meromorphicOrderAt_nonneg (by fun_prop)) ((key n).2 z)

instance [HasSaving] : HasNoPoles := ⟨no_poles⟩

end Automorphic.Shimura
