import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.DivisionAlgebra.CyclicAlgebra
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.PadicCompletion

noncomputable section
namespace SteinbergForms

open NumberField GaussianFoundations GaussianFoundations.Ideles in
theorem exists_datum (p : ℕ) [P : Fact p.Prime] : ∃ d : SteinbergRankThree.Datum, d.ℓ = p := by
  have d {I : Ideal (𝓞 ℚ)} (h : (p : 𝓞 ℚ) ∈ I) : I.absNorm ∣ p := by
    have := Ideal.absNorm_dvd_absNorm_of_le (I.span_singleton_le_iff_mem.2 h)
    rwa [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one] at this
  obtain ⟨v, h⟩ := SteinbergRankThree.Example.exists_place ℚ P.1.one_lt
  have r : v.asIdeal.absNorm = p := ((Nat.dvd_prime P.1).1 (d h)).resolve_left (one_lt_pnorm v).ne'
  obtain ⟨ψ, iso⟩ := SteinbergRankThree.Places.exists_padicEquiv (v := v) r <| by
    have k := norm_le_pow_iff v p
    obtain ⟨n, e⟩ := exists_norm_eq_zpow (Nat.cast_ne_zero (R := v.adicCompletion ℚ).2 P.1.ne_zero)
    simp only [map_natCast, e, ← zpow_natCast, _root_.inv_zpow', zpow_le_zpow_iff_right₀ (one_lt_pnorm' v)] at k
    have a := (k 1).2 (by simpa)
    have b := mt (k 2).1 fun h => absurd (Nat.le_of_dvd P.1.pos (d h)) (by rw [map_pow, r]; nlinarith [P.1.one_lt])
    rw [e, show n = -1 by lia, _root_.zpow_neg_one, ← r]
  obtain ⟨D, _, _, _, d, m, h⟩ := SteinbergRankThree.Example.exists_algebra (Rat.castHom ℚ_[p])
  exact ⟨⟨ℚ, D, d, p, v, _, fun a => by simp [← iso], m, h⟩, rfl⟩

@[reducible] def atPrime (p : ℕ) [Fact p.Prime] : SteinbergRankThree.Datum :=
  let d := (exists_datum p).choose
  have h : ∃ (e : d.E →+* ℚ_[p]) (m : d.D →+* Matrix (Fin 3) (Fin 3) ℚ_[p]),
      (∀ a, ‖e a‖ = ‖algebraMap d.E (d.lam.adicCompletion d.E) a‖) ∧ ∀ a, m (algebraMap d.E d.D a) = algebraMap _ _ (e a) := by
    have e : d.ℓ = p := (exists_datum p).choose_spec
    clear_value d; subst e; exact ⟨d.embL, d.matL, d.norm_embL, d.matL_algebraMap⟩
  { d with ℓ := p, prime := ‹_›, embL := h.choose, matL := h.choose_spec.choose
           norm_embL := h.choose_spec.choose_spec.1, matL_algebraMap := h.choose_spec.choose_spec.2 }

@[simp] theorem ell_atPrime (p : ℕ) [Fact p.Prime] : (atPrime p).ℓ = p := rfl

end SteinbergForms
