import Gln.GaussianModel.QuaternionForms.Statement.Modularity
import Gln.GaussianModel.QuaternionForms.Cone.WeightTwoForms.Defs
import Gln.GaussianModel.Foundations.Motives.EllipticExample.RiemannHypothesis

noncomputable section
namespace QuaternionForms.Cone.Forms
open WeierstrassCurve Polynomial IsLocalRing Filter GaussianFoundations.Motives.Series NumberField IsDedekindDomain

def tate (p : ℕ) : WeierstrassCurve ℤ := ⟨1, 0, 0, 0, p⟩

theorem tate_Δ (p : ℕ) : (tate p).Δ = p * -(1 + 432 * p) := by simp [tate, Δ, b₂, b₄, b₆, b₈]; ring
theorem tate_c₄ (p : ℕ) : (tate p).c₄ = 1 := by simp [tate, c₄, b₂, b₄]
theorem tate_ne {p : ℕ} (hp : p.Prime) : (tate p).Δ ≠ 0 := tate_Δ p ▸ mul_ne_zero (mod_cast hp.ne_zero) (by omega)

theorem multiplicative {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {V : WeierstrassCurve R} (c : V.c₄ = 1) (d : V.Δ ∈ maximalIdeal R) (n : V.Δ ≠ 0) : ((V⁄K).minimal R).HasMultiplicativeReduction R := by
  have int : (V⁄K).IsIntegral R := ⟨V, rfl⟩
  have min : ((V⁄K).minimal R).IsMinimal R := inferInstance
  obtain ⟨C, e⟩ : ∃ C : VariableChange K, (V⁄K).minimal R = C • (V⁄K) := ⟨_, rfl⟩
  rw [e] at min ⊢
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have e₄ : v (C • (V⁄K)).c₄ = v ↑C.u⁻¹ ^ 4 := by simp [variableChange_c₄, baseChange, c]
  have e₁₂ : v (C • (V⁄K)).Δ = v ↑C.u⁻¹ ^ 12 * v (V⁄K).Δ := by simp [variableChange_Δ]
  have le : v ↑C.u⁻¹ ≤ 1 := (pow_le_one_iff (n := 4) (by simp)).1 (by
    rw [← e₄, ← integralModel_c₄_eq R (C • (V⁄K))]; exact HeightOneSpectrum.valuation_le_one ..)
  have := @min.1.2 C⁻¹
  simp only [inv_smul_smul, one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral] at this
  have one : v ↑C.u⁻¹ = 1 := le.antisymm <| (one_le_pow_iff (n := 12) (by simp)).1 <| (le_mul_iff_one_le_left (zero_lt_iff.2 (by simpa [baseChange]))).1 <|
    (this int (e₁₂.trans_le (mul_le_of_le_one_left' (pow_le_one' le _)))).trans_eq e₁₂
  refine ⟨e₁₂.trans_lt ?_, e₄.trans (by rw [one, one_pow])⟩
  rw [one, one_pow, one_mul, baseChange, map_Δ]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem ..).2 d

theorem exists_weightTwo (m : Modularity) {p : ℕ} (hp : p.Prime) :
    ∃ c N, WeightTwo c N ∧ p ∣ N ∧ ‖c p‖ = 1 ∧ ∀ᶠ q in atTop, q.Prime → c q = frobTrace (tate p) q := by
  classical
  let E := (tate p).map (Int.castRingHom ℚ)
  have : E.IsElliptic := ⟨by simpa [E] using tate_ne hp⟩
  obtain ⟨M, w, Λ, pos, ent, sym, eq⟩ := m E
  let e := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
  have _ (p : Nat.Primes) := Fact.mk p.2
  let P (v : HeightOneSpectrum (𝓞 ℚ)) := (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)
  have res (v : HeightOneSpectrum (𝓞 ℚ)) : ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (e v) :=
    (ResidueField.mapEquiv (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans PadicInt.residueField
  have cases (v) := local_cases _ (res v) (E.baseChange (v.adicCompletion ℚ))
  have H (v) : Hasse (e v) (P v) := by
    have one : (1 : ℝ) ≤ √(e v).1 := Real.one_le_sqrt.2 (mod_cast (e v).2.one_le)
    rcases cases v with ⟨V, d, k⟩ | k | k | k <;> rw [show P v = _ from k]
    exacts [hasse_good V d, ⟨1, 0, by rwa [norm_one], by simp, by simp⟩, ⟨-1, 0, by rwa [norm_neg, norm_one], by simp, by simp⟩, ⟨0, 0, by simp⟩]
  let N := (tate p).Δ.natAbs
  have form (q : ℕ) : ∃ c : ℂ, ∀ h : q.Prime, (if q ∣ N then ‖c‖ = 1 else c = frobTrace (tate p) q) ∧
      ∀ x : ℂ, aeval x (P (e.symm ⟨q, h⟩)) = 1 - c * x + if q ∣ N then 0 else q * x ^ 2 := by
    by_cases h : q.Prime
    swap; · simp [h]
    obtain ⟨v, rfl⟩ : ∃ v, (e v).1 = q := ⟨_, congrArg Subtype.val (e.apply_symm_apply ⟨q, h⟩)⟩
    have back (h) : e.symm ⟨(e v).1, h⟩ = v := e.symm_apply_apply v
    simp only [back]
    split_ifs with d
    · have k := multiplicative (K := v.adicCompletion ℚ) (V := (tate p).map (Int.castRingHom (v.adicCompletionIntegers ℚ))) (by simp [tate_c₄])
        (by rw [← residue_eq_zero_iff, ← (res v).map_eq_zero_iff]; simpa [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd])
        (by rw [← (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv.map_ne_zero_iff]; simpa using tate_ne hp)
      rw [show ((tate p).map _)⁄(v.adicCompletion ℚ) = E⁄(v.adicCompletion ℚ) by simp only [E, baseChange, WeierstrassCurve.map_map]; congr 1; exact Subsingleton.elim ..] at k
      simp only [P, localPolynomial, k, k.not_hasGoodReduction, ite_true, ite_false]
      split_ifs; exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
    have k := local_model _ (res v) (E.baseChange (v.adicCompletion ℚ)) (tate p) 1
      (by simp only [E, baseChange, WeierstrassCurve.map_map, one_smul]; congr 1; exact Subsingleton.elim ..) (Int.natCast_dvd.not.2 d)
    exact ⟨_, fun _ => ⟨rfl, by simp [show P v = _ from k, frobTrace, count]⟩⟩
  choose c form using form
  have dvd : p ∣ N := Int.natCast_dvd.1 ⟨_, tate_Δ p⟩
  have n : 0 < N := Int.natAbs_pos.2 (tate_ne hp)
  refine ⟨c, N, ⟨n, Λ, w, Complex.log M / 2 - Complex.log (2 * Real.pi), 3 / 2, ent, sym, fun s l => ?_⟩, dvd, by simpa [dvd] using (form p hp).1,
    (eventually_gt_atTop N).mono fun q l h => by simpa [Nat.not_dvd_of_pos_of_lt n l] using (form q h).1⟩
  convert euler_hasProd e P H l using 2 with q
  · rw [show aeval _ (P (e.symm q)) = _ from (form q q.2).2 ((q : ℂ) ^ (-s)), sub_eq_add_neg 1 (2 * s), Complex.cpow_add _ _ (mod_cast q.2.ne_zero),
      ← Complex.cpow_nat_mul]; simp
  have card (v) := (Nat.card_congr (res v).toEquiv).trans (Nat.card_zmod _)
  rw [eq s l, Complex.cpow_def_of_ne_zero (mod_cast pos.ne'), Complex.cpow_def_of_ne_zero (by simp), ← Complex.exp_add,
    show _ * (s / 2) + _ * -s = (Complex.log M / 2 - Complex.log (2 * Real.pi)) * s by ring,
    mul_div_cancel_left₀ _ (mul_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero_of_re_pos (by linarith)))]
  simp only [WeierstrassCurve.LSeries, LFunction, localEulerFactor, localPowerSeries, card, P]

end QuaternionForms.Cone.Forms
