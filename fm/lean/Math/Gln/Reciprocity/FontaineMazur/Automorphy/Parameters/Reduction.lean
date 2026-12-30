import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Blocks
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModels
import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.TateModuleLine
import Gln.Functoriality.SmallRank.Statements.EllipticCurves.HasseWeil
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount

noncomputable section

open NumberField IsDedekindDomain WeierstrassCurve IsLocalRing

namespace FontaineMazurTheory.Automorphy.Parameters.Curves

open TotallyRealModularity.FormalGroupBadReduction in
theorem isSplit {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F} (h : IntegralMultiplicativeReduction v W) (ne : W.Δ ≠ 0)
    (root : v.valuation F ((pf W).eval 0) < 1) : (TotallyRealModularity.minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers F) := by
  obtain ⟨C, model, iff⟩ := TotallyRealModularity.FormalGroupBadReduction.near v W (up v W 1 (by rwa [one_smul]) (by rwa [one_smul]))
  obtain ⟨x, small⟩ : ∃ x, v.valuation F ((pf (C • W)).eval x) < 1 := by
    have unit := model.c₄
    rw [variableChange_c₄, map_mul, h.c₄, mul_one, map_pow, pow_eq_one_iff_of_nonneg zero_le (by simp)] at unit
    have eq : (pf (C • W)).eval (-((C.u⁻¹).val * C.s)) = (C.u⁻¹).val ^ 6 * (pf W).eval 0 := by
      simp only [splittingPolynomial_eval, variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂, variableChange_b₄, variableChange_b₆]
      simp only [c₄, b₂, b₄, b₆]; ring
    exact ⟨_, by rwa [eq, map_mul, map_pow, unit, one_pow, one_mul]⟩
  refine iff.2 ⟨x, not_lt.1 fun big => ?_, small⟩
  generalize C • W = V at model small
  have const : v.valuation F ((pf V).eval 0) ≤ 1 := by
    let V₀ : WeierstrassCurve (v.valuation F).integer := ⟨⟨_, model.a₁⟩, ⟨_, model.a₂⟩, ⟨_, model.a₃⟩, ⟨_, model.a₄⟩, ⟨_, model.a₆⟩⟩
    rw [show V = V₀.map (Subring.subtype _) from rfl, ← splittingPolynomial_map, Polynomial.eval_zero_map]
    exact ((pf V₀).eval 0).2
  have le := (v.valuation F).map_sub_le small.le const
  rw [show (pf V).eval x - (pf V).eval 0 = V.c₄ * (x * (x + V.a₁)) by simp only [splittingPolynomial_eval]; ring, map_mul, map_mul, model.c₄, one_mul,
    Valuation.map_add_eq_of_lt_left _ (model.a₁.trans_lt big)] at le
  exact (one_lt_mul_of_lt_of_le big big.le).not_ge le

theorem card_map {K L : Type} [Field K] [Field L] (e : K ≃+* L) (W : WeierstrassCurve K) :
    Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point :=
  Nat.card_congr <| (Affine.nonsingularPointEquiv _).trans <| .symm <| (Affine.nonsingularPointEquiv _).trans <| Equiv.optionCongr <|
    (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun z => (W.toAffine.map_nonsingular (f := e.toRingHom) e.injective z.1 z.2).symm

variable {p : Nat.Primes} {W : WeierstrassCurve ℤ} {n : ℤ}

abbrev curve (W : WeierstrassCurve ℤ) : WeierstrassCurve rationals := W.map (Int.castRingHom _)

theorem curve_ne_zero (ne : W.Δ ≠ 0) : (curve W).Δ ≠ 0 := by rw [map_Δ]; exact Int.cast_ne_zero.2 ne

theorem valuation_le (p : Nat.Primes) (n : ℤ) : (placeAt p).valuation rationals (Int.castRingHom _ n) ≤ 1 := by
  rw [eq_intCast, ← map_intCast (algebraMap (𝓞 rationals) rationals)]
  exact (placeAt p).valuation_le_one _

theorem valuation_lt (d : ((p : ℕ) : ℤ) ∣ n) : (placeAt p).valuation rationals (Int.castRingHom _ n) < 1 := by
  rw [eq_intCast, ← map_intCast (algebraMap (𝓞 rationals) rationals)]
  exact ((placeAt p).valuation_lt_one_iff_mem _).2 (Ideal.mem_span_singleton.2 (by simpa using (Int.castRingHom (𝓞 rationals)).map_dvd d))

theorem card_residueField (p : Nat.Primes) : Nat.card (ResidueField ((placeAt p).adicCompletionIntegers rationals)) = p :=
  (AutomorphyLiftingStatement.card_res _).trans (absNorm_placeAt p)

theorem good (ne : W.Δ ≠ 0) (no : ¬((p : ℕ) : ℤ) ∣ W.Δ) : TotallyRealModularity.Good (curve W) (placeAt p) ∧
    TotallyRealModularity.a (curve W) (placeAt p) = (p : ℕ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
  have : (curve W).IsElliptic := ⟨(curve_ne_zero ne).isUnit⟩
  have := Fact.mk p.2
  obtain ⟨e⟩ : Nonempty (ZMod p ≃+* ResidueField ((placeAt p).adicCompletionIntegers rationals)) :=
    have := Nat.finite_of_card_ne_zero ((card_residueField p).trans_ne p.2.ne_zero)
    let := Fintype.ofFinite (ResidueField ((placeAt p).adicCompletionIntegers rationals))
    ⟨ZMod.ringEquivOfPrime _ p.2 (Fintype.card_eq_nat_card.trans (card_residueField p))⟩
  obtain ⟨iff, eq⟩ := (TotallyRealModularity.gm rationals (curve W)).1 (placeAt p)
  suffices model : TotallyRealModularity.GoodM (curve W) (placeAt p) _ from ⟨iff.2 ⟨_, model⟩, (eq _ model).symm⟩
  refine ⟨W.map (Int.castRingHom _), 1, ?_, ?_, ?_⟩
  · rwa [← residue_ne_zero_iff_isUnit, map_Δ, eq_intCast, map_intCast, ← map_intCast e, e.map_ne_zero_iff, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  · simp only [one_smul, baseChange, map_map, RingHom.eq_intCast']
  · rw [TotallyRealModularity.q, absNorm_placeAt, ← card_map e, map_map, map_map, RingHom.eq_intCast' (.comp _ _), RingHom.eq_intCast' (.comp _ _)]

theorem split (ne : W.Δ ≠ 0) (eq : W = ⟨1, 0, 0, 0, (p : ℕ)⟩) : ¬TotallyRealModularity.IsJIntegralAt₂ (curve W) (placeAt p) ∧
    (TotallyRealModularity.minEq (curve W) (placeAt p)).HasSplitMultiplicativeReduction ((placeAt p).adicCompletionIntegers rationals) := by
  have one : (curve W).c₄ = 1 := by rw [map_c₄, show W.c₄ = 1 by simp [eq, c₄, b₂, b₄], map_one]
  have bad : (placeAt p).valuation rationals (curve W).Δ < 1 :=
    map_Δ W (Int.castRingHom rationals) ▸ valuation_lt ⟨-1 - 432 * (p : ℕ), by simp only [eq, Δ, b₂, b₄, b₆, b₈]; ring⟩
  refine ⟨?_, isSplit ⟨valuation_le .., valuation_le .., valuation_le .., valuation_le .., valuation_le .., by rw [one, map_one], bad⟩
    (curve_ne_zero ne) ?_⟩
  · rwa [TotallyRealModularity.IsJIntegralAt₂, one, one_pow, one_div, map_inv₀, not_le, one_lt_inv₀ ((Valuation.pos_iff _).2 (curve_ne_zero ne))]
  · rw [← TotallyRealModularity.FormalGroupBadReduction.splittingPolynomial_map, Polynomial.eval_zero_map]
    exact valuation_lt ⟨-216, by simp only [eq, TotallyRealModularity.FormalGroupBadReduction.splittingPolynomial_eval, c₄, b₂, b₄, b₆]; ring⟩

end FontaineMazurTheory.Automorphy.Parameters.Curves
