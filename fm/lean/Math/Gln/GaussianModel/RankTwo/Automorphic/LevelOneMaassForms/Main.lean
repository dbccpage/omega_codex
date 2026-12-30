import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.HeckeOperator
import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.PlaneLattices.OddEigenform
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Main

noncomputable section
namespace Automorphic.Example
open NumberField Matrix.GeneralLinearGroup RankTwoForms.Statement Rat.HeightOneSpectrum
open GaussianFoundations.Ideles (Place pnorm pnorm_pos)
open Maass.Statement (IsEigenform ObeysRiemann)
open scoped MatrixGroups UpperHalfPlane
variable {f : ℍ → ℂ} {a : ℕ → ℂ}

theorem exists_roots (t : ℂ) : ∃ α β, α + β = t ∧ α * β = 1 := by
  obtain ⟨s, e⟩ := IsAlgClosed.exists_eq_mul_self (t ^ 2 / 4 - 1)
  exact ⟨t / 2 + s, t / 2 - s, by ring, by linear_combination e⟩

theorem exists_eigenform (h : IsEigenform 1 f a) :
    ∃ E : Eigenform ℚ, E.φ = lift f ∧ E.level = ⊤ ∧ E.ω = 1 ∧ ∀ v, E.α v + E.β v = a (pnorm v) ∧ E.α v * E.β v = 1 := by
  have c := (Maass.Automorphic.Lift.isSmooth_iff.2 h.smooth).continuous
  have m (s : SL(2, ℤ)) := h.invariant s (CongruenceSubgroup.Gamma0_mem.2 (Subsingleton.elim ..))
  choose α β e using fun v : Place ℚ => exists_roots (a (pnorm v))
  refine ⟨{
    φ := lift f, ω := 1, level := ⊤, α, β
    ne_zero := fun z => h.ne_zero (funext fun x => ?_)
    continuous := continuous_lift m c
    bounded := (h.bounded one_ne_zero).imp fun _ l _ => l _
    left := lift_left m
    central := fun z g => (lift_central m z g).trans (one_mul _).symm
    level_ne_bot := top_ne_bot
    right := lift_level m
    cuspidal := lift_cuspidal m c fun z => by simpa using h.cuspidal 1 z
    hecke := fun v ϖ _ k g => ?_
    det := fun v _ _ _ => (e v).2 }, rfl, rfl, rfl, e⟩
  · obtain ⟨u, r, rfl⟩ := exists_point x
    exact (lift_reduced m r).symm.trans (congrFun z u)
  · obtain ⟨γ, u, r, rfl⟩ := exists_reduced g
    have p := prime_pnorm v
    have q := congrFun (h.eigen _ p.pos) (point u)
    rw [Maass.Automorphic.Lift.hecke_eq p p.not_dvd_one, div_eq_iff (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pnorm_pos v)).ne'),
      ← lift_hecke m k r, Pi.smul_apply, smul_eq_mul] at q
    simp only [mul_assoc, lift_left m, lift_reduced m r, e] at q ⊢
    exact q.trans (by ring)

theorem nonempty_eigenform : Nonempty (Eigenform ℚ) := let ⟨_, _, h⟩ := Plain.eigenformExists; (exists_eigenform h).nonempty

theorem classical_claims (c : Claims) (h : IsEigenform 1 f a) : ObeysRiemann a ∧ ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 2 := by
  obtain ⟨E, -, l, -, e⟩ := exists_eigenform h
  obtain ⟨⟨L, d, p, z⟩, r, -⟩ := c ℚ E
  have n (v : Place ℚ) : ¬v.asIdeal ∣ E.level := by rw [l, Ideal.dvd_iff_le, top_le_iff]; exact v.isPrime.ne_top
  refine ⟨⟨L, d, fun s k => ?_, z⟩, fun p P => ?_⟩
  · have S := Maass.Automorphic.Series.lSeriesSummable h one_ne_zero s k
    have := ((Equiv.subtypeUnivEquiv n).trans primesEquiv).hasProd_iff.2 (Maass.Automorphic.Series.hasProd_factor h one_ne_zero S)
    rw [HasProd.unique (p s k) (this.congr_fun fun v => ?_)]
    · exact S.LSeriesHasSum
    change _ = (Maass.Automorphic.Series.factor 1 a (primesEquiv v.1) s)⁻¹
    rw [← pnorm_rat, eulerFactor, Finset.prod_inv_distrib, inv_inj, Finset.prod_range_succ, Finset.prod_range_one, Maass.Automorphic.Series.factor,
      ite_eq_right (prime_pnorm _).not_dvd_one, ← (e _).1]
    linear_combination ((pnorm v.1 : ℂ) ^ (-s)) ^ 2 * (e v).2
  · obtain ⟨v, rfl⟩ : ∃ v : Place ℚ, pnorm v = p := ⟨primesEquiv.symm ⟨p, P⟩, (pnorm_rat _).trans (congrArg Subtype.val (Equiv.apply_symm_apply ..))⟩
    grw [← (e v).1, norm_add_le, (r v (n v)).1, (r v (n v)).2, one_add_one_eq_two]

end Automorphic.Example
