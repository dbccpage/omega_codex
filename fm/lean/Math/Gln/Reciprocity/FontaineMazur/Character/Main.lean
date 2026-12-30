import Gln.Reciprocity.FontaineMazur.Character.TraceIsCharacter
import Gln.Reciprocity.FontaineMazur.Character.Continuation
import Gln.Reciprocity.FontaineMazur.Character.Reduction
import Gln.Reciprocity.FontaineMazur.Character.Pole.PoleOrderImplication

open MeasureTheory

namespace FontaineMazurTheory

theorem Character.IsArithmetic.continues {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ}
    [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {bad : Finset ℕ} {H : Subgroup Gal(Ω/ℚ)} {w : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}
    {b : ℕ → ℕ → ℂ} (h : IsArithmetic bad H w τ) (hb : IsPowerSums σ bad H w τ b) :
    ∃ m, Continues b m ∧ IsTateMultiplicity H w τ m := by
  obtain ⟨Q, K, _, _, _, _, q, S, bad', R, f, sub, rfl, hf, tr, -⟩ := h.exists_character σ
  have := finiteIndex_comap_finite q S
  obtain ⟨n, x, hx⟩ := exists_isTransversal (le_top (a := S.comap q))
  obtain ⟨κ, e, hκ⟩ := R.exists_isTransversal (S := ⊤) hx
  have induced := Realisation.Realises.sum fun i => hf.conj (e i)
  obtain ⟨N, U, cont, hU⟩ := IsTrace.exists_unitary (tr.sum_conj hκ) induced.continuous
  obtain ⟨m, hm, continues⟩ := R.hasCurve.continues U cont
  simp only [← hU] at hm continues
  have eq {p} (good : R.law.Good p) {j} (pos : 0 < j) : 
      integral (R.law.measure p) (fun k => ∑ i, f ((κ i)⁻¹ * k ^ j * κ i)) = b p j := by
    refine integral_law_eq _ good ((R.ae_over p).mono fun k ⟨φ, ov⟩ => ?_)
    rw [hb.eq ⟨good.1, mt (@sub p) (R.good ov).2, (R.good ov).3⟩ j pos, hx.ind_eq h.isTrace.conj]
    exact induced.eq ov j
  have mean {c} (hc : HasMean (normalTrace σ w (ind (S.comap q) τ)) c) : m = c :=
    hm.trans <| integral_eq_of_hasMean R.law induced.continuous (fun p => (R.ae_over p).mono fun k ⟨φ, ov⟩ => by
      rw [(h.mono sub).induce.normalTrace_eq σ (R.good ov), hx.ind_eq h.isTrace.conj]
      exact induced.apply ov) hc
  refine ⟨m, continues.congr R.law.bad ?_ hb.bounded fun p good prime j => eq ⟨prime, good⟩,
    fun odd => mod_cast mean (h.induce.hasMean_odd odd σ), ?_⟩
  · obtain ⟨C, hC⟩ := hb.bounded
    refine ⟨C, fun p prime j pos => le_trans ?_ (hC p prime j pos)⟩
    by_cases good : R.law.Good p
    · rw [eq good pos]
    · simp [R.law.measure_eq_zero good]
  · rintro k rfl
    obtain ⟨m', avg⟩ := (h.induce.isTrace.mul (isTrace_monoidHom (inverseCyclotomic Ω ℓ ^ k)).dual).exists_average_nat
    obtain rfl : m = m' := by simpa using mean (h.induce.hasMean_even (isTate_inverseCyclotomic Ω ℓ) σ avg)
    exact avg

theorem riemannHypothesisWithOrderOfPole : RiemannHypothesisWithOrderOfPole :=
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  Character.riemannHypothesis_of_continues (AlgebraicClosure ℚ) fun _ _ _ _ _ _ _ _ h => h.continues

theorem riemannHypothesisForPureRepresentations : RiemannHypothesisForPureRepresentations :=
  riemannHypothesisWithOrderOfPole.forPureRepresentations

end FontaineMazurTheory
