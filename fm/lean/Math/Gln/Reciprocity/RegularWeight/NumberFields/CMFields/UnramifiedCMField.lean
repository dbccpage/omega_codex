import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
open NumberField IsDedekindDomain
noncomputable section
namespace UnitaryCusps
namespace UnramifiedCMNotQuadratic
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def integerConj (x : 𝓞 F) : 𝓞 F := IsCMField.ringOfIntegersComplexConj F x

theorem integerConj_add (x y : 𝓞 F) : integerConj (x + y) = integerConj x + integerConj y := map_add _ x y
theorem integerConj_sub (x y : 𝓞 F) : integerConj (x - y) = integerConj x - integerConj y := map_sub _ x y
theorem integerConj_mul (x y : 𝓞 F) : integerConj (x * y) = integerConj x * integerConj y := map_mul _ x y
theorem integerConj_neg (x : 𝓞 F) : integerConj (-x) = -integerConj x := map_neg _ x
theorem integerConj_one : integerConj (1 : 𝓞 F) = 1 := map_one _
theorem integerConj_pow (x : 𝓞 F) (k : ℕ) : integerConj (x ^ k) = integerConj x ^ k := map_pow _ x k

theorem integerConj_integerConj (x : 𝓞 F) : integerConj (integerConj x) = x :=
  RingOfIntegers.ext (IsCMField.complexConj_apply_apply F (x : F))

theorem finrank_eq_two (h : ¬ 1 < Fintype.card (InfinitePlace F)) : Module.finrank ℚ F = 2 := by
  have h1 : 0 < Fintype.card (InfinitePlace F) := Fintype.card_pos
  have h2 : Fintype.card (InfinitePlace F) = 1 := by omega
  have h3 := IsTotallyComplex.finrank (K := F)
  have h4 : InfinitePlace.nrComplexPlaces F = Fintype.card (InfinitePlace F) := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero,
      zero_add]
  rw [h3, h4, h2]

theorem fixed_int (h : Module.finrank ℚ F = 2) (x : 𝓞 F) (hx : integerConj x = x) :
    ∃ n : ℤ, x = (n : 𝓞 F) := by
  have hfix : IsCMField.complexConj F (x : F) = x := congrArg (fun y : 𝓞 F => (y : F)) hx
  have hmem : (x : F) ∈ maximalRealSubfield F := (IsCMField.complexConj_eq_self_iff F x).1 hfix
  have h1 : Module.finrank ℚ (maximalRealSubfield F) = 1 := by
    have h2 := Module.finrank_mul_finrank ℚ (maximalRealSubfield F) F
    have h3 : Module.finrank (maximalRealSubfield F) F = 2 := Algebra.IsQuadraticExtension.finrank_eq_two _ _
    rw [h, h3] at h2
    omega
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : maximalRealSubfield F) one_ne_zero).1 h1
    ⟨x, hmem⟩
  have hc2 : (x : F) = algebraMap ℚ F c := by
    have := congrArg (fun y : maximalRealSubfield F => (y : F)) hc
    simpa [Algebra.smul_def] using this.symm
  have hint : IsIntegral ℤ c := by
    have : IsIntegral ℤ (algebraMap ℚ F c) := hc2 ▸ x.isIntegral_coe
    exact (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ F).injective).1 this
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨n, RingOfIntegers.ext ?_⟩
  rw [hc2, ← hn]
  simp

def integerConjSubSelf : 𝓞 F →ₗ[ℤ] 𝓞 F :=
  AddMonoidHom.toIntLinearMap (IsCMField.ringOfIntegersComplexConj F).toRingEquiv.toAddMonoidHom
    - LinearMap.id

theorem integerConjSubSelf_apply (b : 𝓞 F) : integerConjSubSelf b = integerConj b - b := rfl

theorem exists_gen (h : Module.finrank ℚ F = 2) :
    ∃ θ : 𝓞 F, ∀ b : 𝓞 F, ∃ m : ℤ, integerConj b - b = m • (integerConj θ - θ) := by
  have h1 : Module.finrank ℤ (𝓞 F) = 2 := by rw [RingOfIntegers.rank, h]
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (integerConjSubSelf (F := F)))
  rw [(integerConjSubSelf (F := F)).quotKerEquivRange.finrank_eq] at h2
  have h3 : 0 < Module.finrank ℤ (LinearMap.ker (integerConjSubSelf (F := F))) := by
    have : Nontrivial (LinearMap.ker (integerConjSubSelf (F := F))) := by
      refine ⟨⟨⟨1, by simp [integerConjSubSelf_apply, integerConj_one]⟩, 0, fun e => ?_⟩⟩
      exact one_ne_zero (congrArg Subtype.val e)
    exact Module.finrank_pos
  have h4 : Module.finrank ℤ (LinearMap.range (integerConjSubSelf (F := F))) ≤ 1 := by omega
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h4
  obtain ⟨θ, hθ⟩ := v.2
  refine ⟨θ, fun b => ?_⟩
  obtain ⟨m, hm⟩ := hv ⟨integerConjSubSelf b, b, rfl⟩
  refine ⟨m, ?_⟩
  have := congrArg Subtype.val hm
  simp only [Submodule.coe_smul] at this
  rw [← hθ] at this
  exact this.symm

theorem not_all_mem (hU : UnitaryLift.Unr F) (M : Ideal (𝓞 F)) (hM : M.IsMaximal)
    (hd : ∀ b : 𝓞 F, integerConj b - b ∈ M) : False := by
  let u : HeightOneSpectrum (𝓞 F) :=
    ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField F)⟩
  by_cases hc : AutomorphyLiftingStatement.conjPlace F u = u
  · obtain ⟨b, hb⟩ := hU u hc
    have h1 : u.valuation F (algebraMap (𝓞 F) F (integerConj b - b)) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem u _).2 (hd b)
    have h2 : algebraMap (𝓞 F) F (integerConj b - b) = star (b : F) - b := rfl
    rw [h2, hb] at h1
    exact lt_irrefl _ h1
  · have hne : ¬ (AutomorphyLiftingStatement.conjPlace F u).asIdeal ≤ M := fun hle => hc (HeightOneSpectrum.ext
      ((AutomorphyLiftingStatement.conjPlace F u).isMaximal.eq_of_le hM.ne_top hle))
    obtain ⟨b, hb, hbM⟩ := Set.not_subset.1 hne
    have h1 : (AutomorphyLiftingStatement.conjPlace F u).valuation F (algebraMap (𝓞 F) F b) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 hb
    rw [← AutomorphyLiftingStatement.val_cPl] at h1
    have h2 : integerConj b ∈ M := (HeightOneSpectrum.valuation_lt_one_iff_mem u _).1 h1
    exact hbM (by simpa using M.sub_mem h2 (hd b))

theorem sq_sub_ne (t n : ℤ) : t ^ 2 - 4 * n ≠ -1 := by
  intro h
  rcases Int.even_or_odd' t with ⟨k, rfl | rfl⟩ <;> ring_nf at h <;> omega

theorem absurd_quad (hU : UnitaryLift.Unr F) (h : Module.finrank ℚ F = 2) : False := by
  obtain ⟨θ, hθ⟩ := exists_gen h
  set δ : 𝓞 F := integerConj θ - θ with hδ
  have hcδ : integerConj δ = -δ := by
    rw [hδ, integerConj_sub, integerConj_integerConj, neg_sub]
  have hunit : IsUnit δ := by
    by_contra hn
    obtain ⟨M, hM, hδM⟩ := exists_max_ideal_of_mem_nonunits hn
    refine not_all_mem hU M hM fun b => ?_
    obtain ⟨m, hm⟩ := hθ b
    rw [hm]
    exact Submodule.smul_of_tower_mem M m hδM
  obtain ⟨e, he⟩ := hunit.exists_right_inv
  have hce : integerConj e = -e := by
    have h1 : integerConj δ * integerConj e = 1 := by rw [← integerConj_mul, he, integerConj_one]
    rw [hcδ] at h1
    have h2 : δ * (integerConj e + e) = 0 := by linear_combination -h1 + he
    have hδ0 : δ ≠ 0 := hunit.ne_zero
    have := (mul_eq_zero.1 h2).resolve_left hδ0
    exact eq_neg_of_add_eq_zero_left this
  obtain ⟨t, ht⟩ := fixed_int h (θ + integerConj θ) (by
    rw [integerConj_add, integerConj_integerConj, add_comm])
  obtain ⟨n, hn⟩ := fixed_int h (θ * integerConj θ) (by
    rw [integerConj_mul, integerConj_integerConj, mul_comm])
  obtain ⟨m, hm⟩ := fixed_int h (e ^ 2) (by rw [integerConj_pow, hce]; ring)
  have hD : δ ^ 2 = ((t ^ 2 - 4 * n : ℤ) : 𝓞 F) := by
    push_cast
    rw [← ht, ← hn, hδ]
    ring
  have hmD : m * (t ^ 2 - 4 * n) = 1 := by
    have : ((m * (t ^ 2 - 4 * n) : ℤ) : 𝓞 F) = 1 := by
      rw [Int.cast_mul, ← hm, ← hD, ← mul_pow, mul_comm, he, one_pow]
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmD with ⟨_, h1⟩ | ⟨_, h1⟩
  · have h2 : (δ - 1) * (δ + 1) = 0 := by
      have : δ ^ 2 = 1 := by rw [hD, h1]; simp
      linear_combination this
    have h3 : (2 : 𝓞 F) ≠ 0 := two_ne_zero
    rcases mul_eq_zero.1 h2 with h4 | h4
    · have h5 : δ = 1 := sub_eq_zero.1 h4
      rw [h5, integerConj_one] at hcδ
      exact h3 (by linear_combination hcδ)
    · have h5 : δ = -1 := eq_neg_of_add_eq_zero_left h4
      rw [h5, integerConj_neg, integerConj_one] at hcδ
      exact h3 (by linear_combination -hcδ)
  · exact sq_sub_ne t n h1

end UnramifiedCMNotQuadratic

variable [IwahoriModel.Rank]

theorem codim_of_unr (F : Type) [Field F] [NumberField F] [IsCMField F] (hU : UnitaryLift.Unr F) :
    Codim F := by
  refine Or.inr (by_contra fun h => ?_)
  exact UnramifiedCMNotQuadratic.absurd_quad hU (UnramifiedCMNotQuadratic.finrank_eq_two h)

end UnitaryCusps
