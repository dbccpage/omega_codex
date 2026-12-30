import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.UltrametricPerturbation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.CurveWithPrescribedPoles.HodgeTateWeightUniqueness₂
open DeRhamReciprocity.N.CurveWithPrescribedPoles.RankTwoDualAdjugate

variable {p : ℕ} [Fact p.Prime]

theorem ht_uniq {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p 2} {γ : PadicHodge.Γ p} {M M' : Multiset ℤ}
    (h : PadicHodge.HasHT H ρ γ M) (h' : PadicHodge.HasHT H ρ γ M') : M = M' := by
  ext i; rw [h i, h' i]

theorem key (L : PadicHodge.T.HodgeTateDeRhamProperties p) {H : Subgroup (PadicHodge.Γ p)} {ρL : PadicHodge.LRep p 2} {N : Multiset ℤ}
    (hd : PadicHodge.DeR H ρL) (hh : PadicHodge.HasHT H ρL 1 N) (hb : ∀ a ∈ N, 0 ≤ a ∧ a ≤ 1)
    (hdet : ∀ g ∈ H, (ρL g).val.det * ((PadicHodge.epsL g : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) = 1) : N = {0, 1} := by
  have hHT := L.hodgeTateOfDeRham 2 H ρL hd
  obtain ⟨N', hc, hN'⟩ := hHT.2 1
  have hNN : N = N' := ht_uniq hh hN'
  let ρ' : PadicHodge.LRep p 2 := fun g => quarterTurnGL (PadicHodge.Qp p) * ρL (1⁻¹ * g * 1) * (quarterTurnGL (PadicHodge.Qp p))⁻¹
  have hr := (L.res 2 H H ρL ρ' (quarterTurnGL (PadicHodge.Qp p)) 1 hHT.1.1 (by intro g hg; simpa using hg)
    (fun g _ => rfl)).2.2.2.1 hHT
  have h' : PadicHodge.HasHT H ρ' 1 N := (hr.2 1 N).1 (by simpa using hh)
  let τ : PadicHodge.LRep p 2 := fun g => ⟨((ρL g)⁻¹.val)ᵀ, (ρL g).valᵀ,
    by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
  have hdu := ((L.dual 2 H ρL τ (fun g _ => rfl)).2.2 hHT).2 1 N hh
  have htw := (L.twist 2 H ρ' τ 1 (fun g hg => by
    show ((ρL g)⁻¹.val)ᵀ = _
    rw [dual_eq (ρL g) _ (hdet g hg)]
    show _ = ((PadicHodge.epsL g ^ (1 : ℤ) : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) •
      ((quarterTurnGL _).val * (ρL (1⁻¹ * g * 1)).val * (quarterTurnGL (PadicHodge.Qp p))⁻¹.val)
    rw [quarterTurnGL_val, quarterTurnGL_inv_val, zpow_one, inv_one, one_mul, mul_one])).2.2.2 1
  refine multiset_eq_zero_one_of_card_two_of_symm N (hNN ▸ hc) hb fun i => ?_
  rw [hdu i, htw i, h' (i + 1)]

end DeRhamReciprocity.N.CurveWithPrescribedPoles.HodgeTateWeightUniqueness₂
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.CurveWithPrescribedPoles.DeterminantOfDualTateModule
open DeRhamReciprocity.N.CurveWithPrescribedPoles.RankTwoDualAdjugate DeRhamReciprocity.N.CurveWithPrescribedPoles.HodgeTateWeightUniqueness₂

variable {p : ℕ} [Fact p.Prime]

theorem det_dual_mul_cyclotomic_eq_one (ρ : Rep 2 ℤ_[p]) (g : G)
    (hd : (ρ g).val.det = (cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ)) :
    (gen (EllipticTateModule.du ρ) g).val.det * AutomorphyLiftingStatement.eps p g = 1 := by
  have e1 : (gen (EllipticTateModule.du ρ) g).val =
      (algebraMap (Ol p) (Ql p)).mapMatrix ((EllipticTateModule.zO p).mapMatrix (((ρ g)⁻¹.val)ᵀ)) := rfl
  rw [e1, ← RingHom.map_det, ← RingHom.map_det, Matrix.det_transpose]
  have hu : ((ρ g)⁻¹.val).det = ((cyclotomicCharacter Qb p g.toRingEquiv)⁻¹ : ℤ_[p]ˣ) := by
    have h1 : ((ρ g)⁻¹.val).det * (ρ g).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
    rw [hd] at h1
    exact Units.eq_inv_of_mul_eq_one_right h1
  rw [hu]
  show algebraMap ℚ_[p] (Ql p) (((_ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
    algebraMap ℚ_[p] (Ql p) (((_ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1
  rw [← map_mul, ← PadicInt.coe_mul, ← Units.val_mul, inv_mul_cancel]
  simp

end DeRhamReciprocity.N.CurveWithPrescribedPoles.DeterminantOfDualTateModule

namespace DeRhamReciprocity.N.CurveWithPrescribedPoles
open DeRhamReciprocity.N.CurveWithPrescribedPoles.DeterminantOfDualTateModule

theorem ellipticCrystallineOverP_holds (hC : EllipticTateModule.T.GoodReductionCrystalline) (hD : EllipticTateModule.T.TateDeterminantCyclotomic) (hX : EllipticTateModule.T.TateModuleExistence) (hB : EllipticBigImage₂) (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) :
    EllipticCrystallineOverP := by
  intro p _ M _ U W e ρ hM hU hne hW hρ P hP hpP
  have hrep : IsRep (Gal M) (EllipticTateModule.du ρ) := (((hX M W hW.ovr).2.2.2.2 p).2 e ρ hρ).2.1
  have hirr : Irr (Gal M) (gen (EllipticTateModule.du ρ)) :=
    (h1 h0 p 2 2 M (EllipticTateModule.du ρ) (EllipticTateModule.du ρ) hW.ovr.fd hrep hrep (hB p M U W e ρ hM hU hne hW hρ)).2.1 M le_rfl
      hW.ovr.fd
  obtain ⟨a, hga⟩ := hW.ord P hP hpP
  obtain ⟨hcr, Mh, hdR, hwt⟩ := (hC p M W e ρ P a hW.ovr hρ hirr hP hga hpP).2
  refine ⟨⟨M, le_rfl, hW.ovr.fd, hcr⟩, hdR.1, fun j hj => ⟨(hdR.2 j hj).1, ?_⟩⟩
  have hdet : ∀ g ∈ PadicHodge.localGaloisComap j M P,
      (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ) g).val.det * ((PadicHodge.epsL g : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) = 1 := fun g hg => by
    rw [← (PadicHodge.trans p).eps j g]
    exact det_dual_mul_cyclotomic_eq_one ρ (PadicHodge.res j g) (hD p M W e ρ hW.ovr hρ _ hg.2)
  have hh := (hdR.2 j hj).2
  rwa [HodgeTateWeightUniqueness₂.key (PadicHodge.local_admissibility_laws p) (hdR.2 j hj).1 hh (hwt j hj) hdet] at hh

end DeRhamReciprocity.N.CurveWithPrescribedPoles
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.CurveWithPrescribedPoles.JInvariantSelection

def ExistsJInvariantWithPoles : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb)), IsInvariantPlaceSetAwayFromP p M U →
  ∃ j : Qb, j ∈ M ∧ j ≠ 0 ∧ j ≠ 1728 ∧
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
      ((∀ O : ValuationSubring Qb, EllipticTateModule.IsValuationRingOf O P → j ∈ O) ↔ P ∉ U)) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ O : ValuationSubring Qb, EllipticTateModule.IsValuationRingOf O P →
      O.valuation j = 1 ∧ O.valuation (j - 1728) = 1

end DeRhamReciprocity.N.CurveWithPrescribedPoles.JInvariantSelection
end
end
section

open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.CurveWithPrescribedPoles.JInvariantWeierstrassModel

theorem c4_div (j : Qb) (h0 : j ≠ 0) (h1 : j ≠ 1728) :
    (ofJNe0Or1728 j).c₄ ^ 3 / (ofJNe0Or1728 j).Δ = j := by
  have h1' : j - 1728 ≠ 0 := sub_ne_zero.mpr h1
  rw [ofJNe0Or1728_c₄, ofJNe0Or1728_Δ, div_eq_iff (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1'))]
  ring

theorem mem_k {M : Fld} {j : Qb} (hj : j ∈ M) : j - 1728 ∈ M :=
  M.sub_mem hj (by simpa using M.algebraMap_mem (1728 : ℚ))

theorem mem_o {O : ValuationSubring Qb} {x : Qb} (h : O.valuation x = 1) : x ∈ O :=
  (O.valuation_le_one_iff x).1 h.le

theorem c36 (O : ValuationSubring Qb) : (36 : Qb) ∈ O := by
  simpa using O.natCast_mem 36

end DeRhamReciprocity.N.CurveWithPrescribedPoles.JInvariantWeierstrassModel

namespace DeRhamReciprocity.N.CurveWithPrescribedPoles
open DeRhamReciprocity.N.CurveWithPrescribedPoles.JInvariantWeierstrassModel DeRhamReciprocity.N.CurveWithPrescribedPoles.JInvariantSelection

theorem existsCurveWithJPoles_of (hJ : ExistsJInvariantWithPoles) : ExistsCurveWithJPoles := by
  intro p _ M _ U _ hU _
  obtain ⟨j, hjM, h0, h1, hoff, hon⟩ := hJ p M U hU
  have hk := mem_k hjM
  have h36 : (36 : Qb) ∈ M := by simpa using M.algebraMap_mem (36 : ℚ)
  refine ⟨ofJNe0Or1728 j, ⟨inferInstance, hk, M.zero_mem, M.zero_mem,
    mul_mem (neg_mem h36) (pow_mem hk 3), neg_mem (pow_mem hk 5), ?_⟩, fun P hP hp => ?_, fun P hP hp => ?_⟩
  · rw [ofJNe0Or1728_Δ]
    exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (sub_ne_zero.mpr h1))
  · unfold TotallyRealModularity.IsJIntegralAt
    rw [c4_div j h0 h1, hoff P hP hp, not_not]
  · obtain ⟨O, h⟩ := EllipticTateModule.TeichmullerQuadraticTwisting.exO hP
    obtain ⟨v0, v1⟩ := hon P hP hp O h
    refine ⟨_, O, 1, _, h, ⟨M.one_mem, M.zero_mem, M.zero_mem, M.zero_mem⟩, ⟨EllipticTateModule.TeichmullerQuadraticTwisting.rdO O, ?_, rfl⟩, rfl⟩
    rw [one_smul]
    have m1 := mem_o v1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ofJNe0Or1728]; exact v1.le
    · simp [ofJNe0Or1728]
    · simp [ofJNe0Or1728]
    · simp only [ofJNe0Or1728]
      exact (O.valuation_le_one_iff _).2 (mul_mem (neg_mem (c36 O)) (pow_mem m1 3))
    · simp only [ofJNe0Or1728]
      exact (O.valuation_le_one_iff _).2 (neg_mem (pow_mem m1 5))
    · show O.valuation (ofJNe0Or1728 j).Δ = 1
      rw [ofJNe0Or1728_Δ, map_mul, map_pow, map_pow, v0, v1, one_pow, one_pow, one_mul]

end DeRhamReciprocity.N.CurveWithPrescribedPoles
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain

noncomputable section
namespace DeRhamReciprocity.N.CurveWithPrescribedPoles.JInvariantCoprimality
open DeRhamReciprocity.N.CurveWithPrescribedPoles.PrimePowerChineseRemainder

variable {M : Fld} [NumberField M]

def coH (M : Fld) [NumberField M] : 𝓞 M →+* Qb := (algebraMap Zb Qb).comp (algebraMap (𝓞 M) Zb)

theorem integerEmbedding_injective : Function.Injective (coH M) := fun a b h =>
  RingOfIntegers.ext (Subtype.ext h)

theorem integerEmbedding_mem (x : 𝓞 M) : coH M x ∈ M := (x : M).2

theorem valuation_eq_one_of_notMem_prime {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) {x : 𝓞 M}
    (hx : algebraMap (𝓞 M) Zb x ∉ P) : O.valuation (coH M x) = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 (hO _).1) (not_lt.1 fun c => hx ((hO _).2.2 c))

theorem valuation_integer_le_one {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) (x : 𝓞 M) :
    O.valuation (coH M x) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (hO _).1

theorem valuation_lt_one_of_mem_prime {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) {x : 𝓞 M}
    (hx : algebraMap (𝓞 M) Zb x ∈ P) : O.valuation (coH M x) < 1 :=
  (hO _).2.1 hx

def placeUnder₇ (P : Ideal Zb) (hP : P.IsMaximal) : HeightOneSpectrum (𝓞 M) :=
  haveI := hP
  ⟨P.under (𝓞 M), inferInstance,
    Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField M)⟩

theorem cop_not {A : Type*} [CommRing A] {I : Ideal A} (hI : I ≠ ⊤) {a b : ℕ} (h : Nat.Coprime a b)
    (ha : (a : A) ∈ I) : (b : A) ∉ I := fun hb => hI (by
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 h
  rw [Ideal.eq_top_iff_one]
  have e' := congrArg (Int.cast : ℤ → A) e
  push_cast at e'
  rw [← e']
  exact I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb))

theorem j0_cop (p : ℕ) (hp : p.Prime) :
    Nat.Coprime (if p = 11 ∨ p = 157 then 2 else 1) p ∧
      Nat.Coprime (1728 - if p = 11 ∨ p = 157 then 2 else 1) p := by
  by_cases h : p = 11 ∨ p = 157
  · rw [if_pos h]
    rcases h with rfl | rfl <;> norm_num
  · rw [if_neg h]
    refine ⟨Nat.coprime_one_left _, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => h ?_)⟩
    rw [show 1728 - 1 = 11 * 157 by norm_num] at hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with d | d
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 d)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 d)

theorem ex_over (p : ℕ) [Fact p.Prime] : ∃ v : HeightOneSpectrum (𝓞 M), ((p : ℕ) : 𝓞 M) ∈ v.asIdeal := by
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp Fact.out).irreducible
  obtain ⟨Q, hQ, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 M) (Ideal.span {(p : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (algebraMap ℤ (𝓞 M)).injective_int]; exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)⟩, ?_⟩
  have : (p : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 M)) := e ▸ Ideal.mem_span_singleton_self _
  simpa using this

end DeRhamReciprocity.N.CurveWithPrescribedPoles.JInvariantCoprimality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain

noncomputable section
namespace DeRhamReciprocity.N.CurveWithPrescribedPoles.JInvariantExistence
open DeRhamReciprocity.N.CurveWithPrescribedPoles.PrimePowerChineseRemainder DeRhamReciprocity.N.CurveWithPrescribedPoles.JInvariantCoprimality

theorem exists_j_with_poles_unit_over_p (p : ℕ) [hpF : Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb)) (hU : IsInvariantPlaceSetAwayFromP p M U) :
    ∃ j : Qb, j ∈ M ∧ j ≠ 0 ∧ j ≠ 1728 ∧
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
      ((∀ O : ValuationSubring Qb, EllipticTateModule.IsValuationRingOf O P → j ∈ O) ↔ P ∉ U)) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ O : ValuationSubring Qb, EllipticTateModule.IsValuationRingOf O P →
      O.valuation j = 1 ∧ O.valuation (j - 1728) = 1 := by
  classical
  have hp : p.Prime := hpF.out
  obtain ⟨B, hB⟩ := hU.fin
  set N0 : ℕ := ∏ l ∈ B.filter (fun l => l.Prime ∧ l ≠ p), l
  have hN0 : N0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun l hl => (Finset.mem_filter.1 hl).2.1.ne_zero
  have hcop : Nat.Coprime N0 p := Nat.Coprime.prod_left fun l hl =>
    (Nat.coprime_primes (Finset.mem_filter.1 hl).2.1 hp).2 (Finset.mem_filter.1 hl).2.2
  have F1 : ∀ P ∈ U, (N0 : Zb) ∈ P := by
    intro P hPU
    obtain ⟨l, hlB, hl, hlP⟩ : ∃ l ∈ B, l.Prime ∧ (l : Zb) ∈ P := by
      by_contra h
      exact hB P hPU fun l hl hlp hlP => h ⟨l, hl, hlp, hlP⟩
    have hlp : l ≠ p := by rintro rfl; exact (hU.max P hPU).2 hlP
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (s := B.filter (fun l => l.Prime ∧ l ≠ p)) (fun l => l)
      (Finset.mem_filter.2 ⟨hlB, hl, hlp⟩)
    rw [show N0 = l * m from hm, Nat.cast_mul]
    exact P.mul_mem_right _ hlP
  set N : 𝓞 M := (N0 : 𝓞 M)
  have hN : N ≠ 0 := Nat.cast_ne_zero.2 hN0
  have hp0 : ((p : ℕ) : 𝓞 M) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  set T := (fin_N hp0).toFinset
  have hTm : ∀ v, v ∈ T ↔ ((p : ℕ) : 𝓞 M) ∈ v.asIdeal := fun v => by simp [T]
  have hT : ∀ v ∈ T, N ∉ v.asIdeal := fun v hv hNv =>
    cop_not v.isPrime.ne_top hcop hNv ((hTm v).1 hv)
  set j0 : ℕ := if p = 11 ∨ p = 157 then 2 else 1
  have hj0 := j0_cop p hp
  have hjLe1728 : j0 ≤ 1728 := by simp only [j0]; split_ifs <;> norm_num
  let u : HeightOneSpectrum (𝓞 M) → Prop := fun v => ∃ P ∈ U, ∃ hP : P.IsMaximal, placeUnder₇ P hP = v
  obtain ⟨y, s, t, hy, hs, hst, hyc⟩ := exists_chineseRemainder_element N (N * (j0 : 𝓞 M)) hN u T hT
  have hover : ∀ v ∈ T, y ∉ v.asIdeal ∧ y - 1728 * N ∉ v.asIdeal := by
    intro v hv
    have hpv := (hTm v).1 hv
    have hNv := hT v hv
    have hyv := hyc v hv
    constructor
    · intro h
      have hc : N * (j0 : 𝓞 M) ∈ v.asIdeal := by simpa using v.asIdeal.sub_mem h hyv
      rcases v.isPrime.mem_or_mem hc with h1 | h1
      · exact hNv h1
      · exact cop_not v.isPrime.ne_top hj0.1 h1 hpv
    · intro h
      have e : N * (((1728 - j0 : ℕ) : 𝓞 M)) = -((y - 1728 * N) - (y - N * (j0 : 𝓞 M))) := by
        rw [Nat.cast_sub hjLe1728]; push_cast; ring
      have hc : N * (((1728 - j0 : ℕ) : 𝓞 M)) ∈ v.asIdeal := by
        rw [e]; exact v.asIdeal.neg_mem (v.asIdeal.sub_mem h hyv)
      rcases v.isPrime.mem_or_mem hc with h1 | h1
      · exact hNv h1
      · exact cop_not v.isPrime.ne_top hj0.2 h1 hpv
  obtain ⟨v0, hv0⟩ := ex_over (M := M) p
  have hv0T : v0 ∈ T := (hTm v0).2 hv0
  have hNQ : coH M N ≠ 0 := fun h => hN (integerEmbedding_injective (h.trans (map_zero _).symm))
  have hyQ : coH M y ≠ 0 := fun h => (hover v0 hv0T).1 (by
    rw [integerEmbedding_injective (h.trans (map_zero _).symm)]; exact v0.asIdeal.zero_mem)
  have hy1 : coH M y - 1728 * coH M N ≠ 0 := fun h => (hover v0 hv0T).2 (by
    have : coH M (y - 1728 * N) = 0 := by rw [map_sub, map_mul, map_ofNat]; exact h
    rw [integerEmbedding_injective (this.trans (map_zero _).symm)]; exact v0.asIdeal.zero_mem)
  have hjm : coH M y / coH M N - 1728 = coH M (y - 1728 * N) / coH M N := by
    rw [map_sub, map_mul, map_ofNat]; field_simp
  refine ⟨coH M y / coH M N, div_mem (integerEmbedding_mem y) (integerEmbedding_mem N), div_ne_zero hyQ hNQ, fun h => hy1 ?_, ?_, ?_⟩
  · rw [div_eq_iff hNQ] at h; rw [h]; ring
  · intro P hP hpP
    constructor
    · intro hall hPU
      obtain ⟨O, hO⟩ := EllipticTateModule.TeichmullerQuadraticTwisting.exO hP
      have hj := (O.valuation_le_one_iff _).2 (hall O hO)
      have hNP : algebraMap (𝓞 M) Zb N ∈ P := by simpa [N] using F1 P hPU
      have hyv : y ∉ (placeUnder₇ P hP).asIdeal := hy (placeUnder₇ P hP) hNP ⟨P, hPU, hP, rfl⟩
      apply hyv
      show algebraMap (𝓞 M) Zb y ∈ P
      apply (hO _).2.2
      show O.valuation (coH M y) < 1
      have e : coH M y = coH M N * (coH M y / coH M N) := by field_simp
      rw [e, map_mul]
      exact mul_lt_one_of_lt_of_le (valuation_lt_one_of_mem_prime hO hNP) hj
    · intro hPU O hO
      rw [← O.valuation_le_one_iff, map_div₀]
      by_cases hNP : algebraMap (𝓞 M) Zb N ∈ P
      · have hnu : ¬ u (placeUnder₇ P hP) := by
          rintro ⟨P', hP'U, hP', e⟩
          haveI := hP.isPrime
          haveI := hP'.isPrime
          have : P'.under (𝓞 M) = P.under (𝓞 M) := congrArg HeightOneSpectrum.asIdeal e
          obtain ⟨g, hg, rfl⟩ := trans_primes M P' P this
          exact hPU (hU.inv P' hP'U g hg)
        have hsP : algebraMap (𝓞 M) Zb s ∉ P := hs (placeUnder₇ P hP) hNP hnu
        have hsQ : coH M s ≠ 0 := fun h => hsP (by
          rw [integerEmbedding_injective (h.trans (map_zero _).symm), map_zero]; exact P.zero_mem)
        have e : coH M y / coH M N = coH M t / coH M s := by
          rw [div_eq_div_iff hNQ hsQ, ← map_mul, ← map_mul, mul_comm, hst, mul_comm]
        rw [← map_div₀, e, map_div₀, valuation_eq_one_of_notMem_prime hO hsP, div_one]
        exact valuation_integer_le_one hO t
      · rw [valuation_eq_one_of_notMem_prime hO hNP, div_one]
        exact valuation_integer_le_one hO y
  · intro P hP hpP O hO
    have hv : placeUnder₇ P hP ∈ T := (hTm _).2 (by
      show algebraMap (𝓞 M) Zb ((p : ℕ) : 𝓞 M) ∈ P
      rw [map_natCast]; exact hpP)
    have hNP : algebraMap (𝓞 M) Zb N ∉ P := hT _ hv
    refine ⟨?_, ?_⟩
    · rw [map_div₀, valuation_eq_one_of_notMem_prime hO (hover _ hv).1, valuation_eq_one_of_notMem_prime hO hNP, div_one]
    · rw [hjm, map_div₀, valuation_eq_one_of_notMem_prime hO (hover _ hv).2, valuation_eq_one_of_notMem_prime hO hNP, div_one]

end DeRhamReciprocity.N.CurveWithPrescribedPoles.JInvariantExistence

namespace DeRhamReciprocity.N.CurveWithPrescribedPoles.JInvariantSelection

theorem existsJInvariantWithPoles_holds : ExistsJInvariantWithPoles := fun p _ M _ U hU => DeRhamReciprocity.N.CurveWithPrescribedPoles.JInvariantExistence.exists_j_with_poles_unit_over_p p M U hU

end DeRhamReciprocity.N.CurveWithPrescribedPoles.JInvariantSelection
end
end
section

namespace DeRhamReciprocity.N.CurveWithPrescribedPoles

theorem existsCurveWithJPoles_holds : ExistsCurveWithJPoles := existsCurveWithJPoles_of JInvariantSelection.existsJInvariantWithPoles_holds

end DeRhamReciprocity.N.CurveWithPrescribedPoles

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace EllipticBigImage
open TateModuleNonzeroMonodromy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def EzI : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Ideal Zb), P.IsMaximal → (p : Zb) ∉ P → ∀ g ∈ Ine P, EllipticTateModule.ez p g = 1

variable {p : ℕ} [Fact p.Prime]

theorem char_kl : CharP (kl p) p := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  rw [← map_natCast (IsLocalRing.residue (Ol p)), IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff, ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]
  show Valued.v ((p : ℕ) : Ql p) < 1
  rw [PadicAlgCl.valuation_p]
  have := (Fact.out : p.Prime).one_lt
  rw [one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast this)

def fr (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* kl p := (IsLocalRing.residue (Ol p)).comp (EllipticTateModule.zO p)

theorem fr_p : fr p (p : ℤ_[p]) = 0 := by
  have := char_kl (p := p)
  rw [map_natCast]; exact CharP.cast_eq_zero _ _

theorem fr_map_one {A : GL (Fin 2) ℤ_[p]} (h : ∀ i j, (p : ℤ_[p]) ^ 1 ∣ (A.val - 1) i j) :
    (fr p).mapMatrix A.val = 1 := by
  have h0 : (fr p).mapMatrix (A.val - 1) = 0 := by
    ext i j
    obtain ⟨c, hc⟩ := h i j
    change fr p ((A.val - 1) i j) = 0
    rw [hc, map_mul, map_pow, fr_p, zero_pow one_ne_zero, zero_mul]
  rw [map_sub, map_one] at h0
  exact sub_eq_zero.1 h0

theorem reduction_dual_eq_one {ρ : Rep 2 ℤ_[p]} {g : G} (h : ∀ i j, (p : ℤ_[p]) ^ 1 ∣ ((ρ g).val - 1) i j) :
    red (EllipticTateModule.du ρ) g = 1 := by
  have h1 := fr_map_one h
  have h2 : (fr p).mapMatrix ((ρ g)⁻¹).val = 1 := by
    have t := congrArg (fr p).mapMatrix (congrArg Units.val (inv_mul_cancel (ρ g)))
    rw [Units.val_mul, map_mul, h1, mul_one, Units.val_one, map_one] at t
    exact t
  apply Units.ext
  change ((((ρ g)⁻¹).val)ᵀ.map (EllipticTateModule.zO p)).map (IsLocalRing.residue (Ol p)) = 1
  rw [Matrix.map_map, Matrix.transpose_map]
  change ((fr p).mapMatrix ((ρ g)⁻¹).val)ᵀ = 1
  rw [h2, Matrix.transpose_one]

def hQ (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* Ql p := (algebraMap (Ol p) (Ql p)).comp (EllipticTateModule.zO p)

theorem generic_dual_eq_inv_transpose (ρ : Rep 2 ℤ_[p]) (g : G) : (gen (EllipticTateModule.du ρ) g).val = (hQ p).mapMatrix (((ρ g)⁻¹).val)ᵀ := rfl

theorem gen_hom {M : Fld} {ρ : Rep 2 ℤ_[p]} (h : IsHom (Gal M) (EllipticTateModule.du ρ)) {N : Fld} (hN : M ≤ N) :
    IsHom (Gal N) (gen (EllipticTateModule.du ρ)) := by
  intro a ha b hb
  show Matrix.GeneralLinearGroup.map _ (EllipticTateModule.du ρ (a * b)) = Matrix.GeneralLinearGroup.map _ (EllipticTateModule.du ρ a) *
    Matrix.GeneralLinearGroup.map _ (EllipticTateModule.du ρ b)
  rw [h a (gal_anti hN ha) b (gal_anti hN hb), map_mul]

theorem uni_inv {A : GL (Fin 2) ℤ_[p]} (h : (A.val - 1) ^ 2 = 0) : ((A⁻¹).val - 1) ^ 2 = 0 := by
  have hc : Commute (A⁻¹).val (A.val - 1) := by
    unfold Commute SemiconjBy
    rw [mul_sub, sub_mul, mul_one, one_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, mul_inv_cancel]
  have e : (A⁻¹).val - 1 = -((A⁻¹).val * (A.val - 1)) := by
    rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, neg_sub]
  rw [e, neg_sq, hc.mul_pow, h, mul_zero]

theorem uni_gen {ρ : Rep 2 ℤ_[p]} {g : G} (h : ((ρ g).val - 1) ^ 2 = 0) :
    ((gen (EllipticTateModule.du ρ) g).val - 1) ^ 2 = 0 := by
  rw [generic_dual_eq_inv_transpose, ← map_one (hQ p).mapMatrix, ← map_sub, ← map_pow, ← Matrix.transpose_one, ← Matrix.transpose_sub,
    ← Matrix.transpose_pow, uni_inv h, Matrix.transpose_zero, map_zero]

theorem gen_ne {ρ : Rep 2 ℤ_[p]} {g : G} (h : ρ g ≠ 1) : (gen (EllipticTateModule.du ρ) g).val ≠ 1 := by
  intro t
  apply h
  refine (du_eq_one_iff ρ g).1 (Units.ext ?_)
  ext i j
  have t2 := congrArg (fun X : Matrix (Fin 2) (Fin 2) (Ql p) => X i j) t
  refine Eq.trans t2 ?_
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem tri_sq {B : Matrix (Fin 2) (Fin 2) ℤ_[p]} (h10 : B 1 0 = 0) (h00 : B 0 0 = 1) (h11 : B 1 1 = 1) :
    (B - 1) ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, h10, h00, h11]

theorem conj_sq {A X : GL (Fin 2) ℤ_[p]} (h : ((X * A * X⁻¹).val - 1) ^ 2 = 0) : (A.val - 1) ^ 2 = 0 := by
  have hA : A.val - 1 = (X⁻¹).val * ((X * A * X⁻¹).val - 1) * X.val := by
    rw [mul_sub, sub_mul, mul_one, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel]
    congr 2; group
  rw [hA, sq, show (X⁻¹).val * ((X * A * X⁻¹).val - 1) * X.val * ((X⁻¹).val * ((X * A * X⁻¹).val - 1) * X.val) =
    (X⁻¹).val * (((X * A * X⁻¹).val - 1) * ((X.val * (X⁻¹).val) * ((X * A * X⁻¹).val - 1))) * X.val by
    simp only [mul_assoc], ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, ← sq, h, mul_zero, zero_mul]

theorem uni (mZ : TotallyRealModularity.TateModuleNonIntegralJ) (eI : EzI) {M : Fld} [NumberField M] {W : WeierstrassCurve Qb}
    {e : ℕ → Fin 2 → EllipticTateModule.Pt W} {ρ : Rep 2 ℤ_[p]} (h : EllipticTateModule.IsEllipticCurveOver M W) (hρ : EllipticTateModule.Tate M W e ρ) {P : Ideal Zb}
    (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (hj : ¬ TotallyRealModularity.IsJIntegralAt W P) (N : Fld) (hN : M ≤ N) (fN : FiniteDimensional ℚ N) :
    ∃ u ∈ Gal N, (gen (EllipticTateModule.du ρ) u).val ≠ 1 ∧ ((gen (EllipticTateModule.du ρ) u).val - 1) ^ 2 = 0 := by
  haveI := cM_ell M W h
  obtain ⟨δ, -, ⟨N₀, f₀, hδ⟩, -, -, hl⟩ := mZ M (cM M W h) P hP (not_jInt_of_not_jIntP h hP hj)
  obtain ⟨⟨X, hX⟩, hK⟩ := hl p e ρ hp hρ
  obtain ⟨g, hg, hne⟩ := hK (N ⊔ N₀) (le_trans hN le_sup_left) inferInstance
  have hg' := Subgroup.mem_inf.1 hg
  have gM : g ∈ Gal M := gal_anti (le_trans hN le_sup_left) hg'.2
  have gl : g ∈ loc M P := Subgroup.mem_inf.2 ⟨Ideal.inertia_le_stabilizer P hg'.1, gM⟩
  have d1 : δ g = 1 := hδ g (Subgroup.mem_inf.2 ⟨gl, gal_anti le_sup_right hg'.2⟩)
  have e1 : EllipticTateModule.ez p g = 1 := eI p P hP hp g hg'.1
  obtain ⟨h10, h00, h11⟩ := hX g gl
  rw [d1] at h00 h11
  rw [e1] at h00
  refine ⟨g, gal_anti le_sup_left hg'.2, gen_ne hne, uni_gen (conj_sq (X := X) (tri_sq h10 ?_ ?_))⟩
  · rw [h00]; simp
  · rw [h11]; simp

theorem eBig_of (tX : EllipticTateModule.T.TateModuleExistence) (mZ : TotallyRealModularity.TateModuleNonIntegralJ) (eI : EzI) (hI : AdjointUnipotentIrreducibility.EllipticStronglyIrreducible) (hA : AdjointUnipotentIrreducibility.AdU) : CurveWithPrescribedPoles.EllipticBigImage₂ := by
  intro p _ M _ U W e ρ hM hU hne hW hρ
  have ovr := hW.ovr
  have := ovr.fd
  obtain ⟨hfd, hgo, -⟩ := (tX M W ovr).2.2.2.1 (p ^ 1) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨-, hrep, htf, -⟩ := ((tX M W ovr).2.2.2.2 p).2 e ρ hρ
  obtain ⟨P, hPU⟩ := hne
  obtain ⟨hP, hp⟩ := hU.max P hPU
  refine ⟨le_rfl, EllipticTateModule.tf M W (p ^ 1), hgo.1, hfd, ?_, ?_⟩
  · exact hA p _ _ (gen_hom hrep.1 hgo.1) (hI p M U W e ρ hM hU ⟨P, hPU⟩ hW hρ _ hgo.1 hfd)
      (uni mZ eI ovr hρ hP hp (fun t => ((hW.mul P hP hp).2 hPU) t) _ hgo.1 hfd)
  · intro g hg
    refine ⟨1, ?_⟩
    rw [reduction_dual_eq_one ((htf 1 g (gal_anti hgo.1 hg)).1 hg), Units.val_one, Matrix.charpoly_one, map_one]
    simp

end EllipticBigImage
end DeRhamReciprocity.N
end
end
