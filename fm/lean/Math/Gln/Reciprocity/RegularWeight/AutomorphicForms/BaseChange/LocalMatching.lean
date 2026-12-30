import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.AbelianDescent
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.RegularAlgebraicCuspForm
section
open scoped NumberField Classical
open NumberField Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace BaseChangeLocalMatching
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World RegularReciprocity.AlmostEverywherePowerSumMatching
open DworkFamily.St (Fld Qb Zb)

theorem sat_single {k : Fld} (π : W0.C k) (P : Ideal Zb) : satI ({π} : W0.I k) P = W0.sat π P := by
  simp [satI]

theorem sph_single {k : Fld} (π : W0.C k) (P : Ideal Zb) : isobaricSpherical ({π} : W0.I k) P ↔ W0.sph π P := by
  simp [isobaricSpherical]

theorem baseChange_matching_at_spherical_place (B : Basic) (L : W0.Laws) {p n : ℕ} [Fact p.Prime] (ι : DworkFamily.St.Ql p ≃+* ℂ) {F K : Fld} [NumberField F]
    [IsCMField F] [NumberField K] [IsCMField K] (hFK : F ≤ K) (π : W0.C F) (πK : W0.C K) (hbc : IsBC {π} {πK}) (w : ℤ)
    (ρ : DworkFamily.St.Rep p n) (hρ : DworkFamily.St.IsRep F ρ) {P : Ideal Zb} (hP : P.IsMaximal) (hs : W0.sph π P) (hu : UnrAt F P ρ)
    (hm : ∀ f, DworkFamily.St.IsFrob F P f → (ρ f⁻¹).val.charpoly =
      (((satI ({π} : W0.I F) P).map fun z => X - Polynomial.C ((Real.sqrt (DworkFamily.St.qN F P) : ℂ) ^ w * z)).prod).map
        ι.symm.toRingHom) :
    W0.sph πK P ∧ ∀ f, DworkFamily.St.IsFrob K P f → (ρ f⁻¹).val.charpoly =
      (((satI ({πK} : W0.I K) P).map fun z => X - Polynomial.C ((Real.sqrt (DworkFamily.St.qN K P) : ℂ) ^ w * z)).prod).map
        ι.symm.toRingHom := by
  have hF : Nice F := ⟨inferInstance, Or.inr inferInstance⟩
  have hK : Nice K := ⟨inferInstance, Or.inr inferInstance⟩
  have x := L.bcx F K hF hK hFK {π} {πK} hbc P hP ((sph_single π P).2 hs)
  have sK : W0.sph πK P := (sph_single πK P).1 x.1
  have h0 : 0 ∉ satI ({π} : W0.I F) P := by
    rw [sat_single]; exact ((L.bas F hF π).2.2.1 P hP hs).2.1
  have h0' : 0 ∉ satI ({πK} : W0.I K) P := by
    rw [sat_single]; exact ((L.bas K hK πK).2.2.1 P hP sK).2.1
  have hρK : DworkFamily.St.IsRep K ρ := ((B.ops p n F ρ (fin_of_nice hF) hρ).2.2.2.2.2 K (fin_of_nice hK) hFK).1
  have ps := (charpoly_eq_satake_polynomial_iff B ι w hρ (q_gt B (fin_of_nice hF) hP) h0).1 hm
  have psK := (satI_pow_iff_match_at_prime B (fin_of_nice hF) (fin_of_nice hK) hFK hρ hP hu ps h0 h0').1 x.2
  exact ⟨sK, (charpoly_eq_satake_polynomial_iff B ι w hρK (q_gt B (fin_of_nice hK) hP) h0').2 psK⟩

end BaseChangeLocalMatching
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace BaseChangeSatakeComparison
open RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb Zb)

theorem scal (q : ℕ) (hq : q ≠ 0) (m : ℕ) (hm : 0 < m) (N : ℤ) :
    (q : ℂ) ^ (((m : ℂ) - 1) / 2) * (q : ℂ) ^ (-((N : ℂ) / 2)) = ((Real.sqrt q : ℝ) : ℂ) ^ ((m : ℤ) - 1 - N) := by
  have h := NormFunctor.SemisimpleLiftConjugate.cpow_id q hq hm ((N : ℝ) / 2) N (by ring)
  have e1 : ((((m - 1 : ℕ) : ℤ) : ℂ)) / 2 = ((m : ℂ) - 1) / 2 := by
    rw [Nat.cast_sub hm]; push_cast; ring
  have e2 : (((N : ℝ) / 2 : ℝ) : ℂ) = (N : ℂ) / 2 := by push_cast; ring
  rw [e1, e2] at h
  exact h

theorem bridge (hRS : WorldLaws W0) {p : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {F K : Fld} [NumberField F] [IsCMField F]
    [NumberField K] [IsCMField K] (hFK : F ≤ K) (π : W0.C F) (πK : W0.C K) (hbc : IsBC {π} {πK}) (w : ℤ) (n : ℕ)
    (ρ : DworkFamily.St.Rep p n) (hrk : W0.rk π = n) (hA : Alg (W := W0) {π} w) (hRg : Reg (W := W0) {π})
    (hρ : DworkFamily.St.IsRep F ρ) (hss : RegularReciprocity.St.IsSemisimpleOver F ρ) (hu : RegularReciprocity.St.IsUnramifiedAlmostEverywhere F ρ) (hm : FrobeniusSatakeMatch ι {π} w ρ) :
    ∃ (P : Cusp K (Fin n)) (wt : (K →+* ℂ) → Fin n → ℤ) (r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) (X : GL (Fin n) (AutomorphyLiftingStatement.Ql p)),
      P.Wt wt ∧ AtN ι P r ∧ (∀ g ∈ CharactersWithLocalConditions.Gal K, AutomorphyLiftingStatement.gen r g = X * ρ g * X⁻¹) ∧
      ∀ (u : Pl K) (v : UnitarySimilitudeShimura.Over K u), W0.sph πK v.P → (P.loc u).Sph ∧
        (AutomorphicTensorProduct.sat (P.loc u)).map (fun a => (SymplecticTransfer.qv u : ℂ) ^ (((n : ℂ) - 1) / 2) * a) =
          (W0.sat πK v.P).map (fun z => (Real.sqrt (DworkFamily.St.qN K v.P) : ℂ) ^ w * z) := by
  obtain ⟨B, -, -, L, C⟩ := hRS
  have hF : Nice F := ⟨inferInstance, Or.inr inferInstance⟩
  have hK : Nice K := ⟨inferInstance, Or.inr inferInstance⟩
  have rk : rank ({πK} : W0.I K) = rank ({π} : W0.I F) := (((C.a F hF).2.2 K hK hFK).1 {π} {πK} hbc).1
  have hmK : FrobeniusSatakeMatch ι {πK} w ρ := (((C.m F hF p ι n {π} w ρ hρ hu).2 hm).2.2.2.1 K {πK} hK hFK).1 hbc
  have oK := (B.ops p n F ρ inferInstance hρ).2.2.2.2.2 K inferInstance hFK
  have hss' : RegularReciprocity.St.IsSemisimpleOver K ρ := (B.bn p n F ρ inferInstance hρ).2.2.1 K inferInstance hFK hss
  have hinf : ∀ j, isobaricInfinityType ({πK} : W0.I K) j = isobaricInfinityType ({π} : W0.I F) j := L.baseChangeInput F K hF hK hFK {π} {πK} hbc
  clear hbc
  have hrkK : W0.rk πK = n := by
    rw [QuadraticCuspidalBaseChange.rank_single, QuadraticCuspidalBaseChange.rank_single] at rk
    exact rk.trans hrk
  have hinf' : ∀ j, W0.inf πK j = isobaricInfinityType ({π} : W0.I F) j := fun j => by rw [← hinf j, QuadraticCuspidalBaseChange.infI_singleton]
  clear rk hinf
  obtain ⟨fd, ⟨⟨m, Q⟩, hm0, uQ⟩⟩ := πK
  have hmn : m = n := hrkK
  subst hmn
  set N : ℤ := (m : ℤ) - 1 - w with hNdef
  have hN : 2 * ((N : ℝ) / 2) = N := by ring
  have hmt : FrobeniusSatakeMatch ι {ofUnitaryCuspForm Q hm0 uQ} ((m : ℤ) - 1 - N) ρ := by
    have e : (m : ℤ) - 1 - N = w := by rw [hNdef]; ring
    rw [e]
    exact hmK
  obtain ⟨X, R, hX⟩ := DworkFamily.T.lat p m K inferInstance ρ oK.1
  have att := NormFunctor.GaM.attached_twistAbsDet_of_conj ι hm0 uQ hN oK.1 (oK.2.2.2.1 hu) hmt hX
  have ex : (((N : ℝ) / 2 : ℝ) : ℂ) = (N : ℂ) / 2 := by push_cast; ring
  rw [ex] at att
  have ra : (Q.twAbs ((N : ℂ) / 2)).IsRegularAlgebraic := by
    refine BaseChangeRegularAlgebraicTwist.twAbs_regularAlgebraic_of_distinct_integral m Q N fun τ => ?_
    obtain ⟨j, hj⟩ := BaseChangeRegularAlgebraicTwist.ext_emb τ
    have e1 : Q.inf τ = isobaricInfinityType ({π} : W0.I F) j := by
      rw [← hj]
      exact hinf' j
    rw [e1]
    refine ⟨hRg j, fun z hz => ?_⟩
    obtain ⟨m', hm'⟩ := hA j z hz
    refine ⟨-m', ?_⟩
    rw [hm', hNdef]
    push_cast
    ring
  obtain ⟨wt, hwt⟩ := ra
  refine ⟨Q.twAbs ((N : ℂ) / 2), wt, R, X, hwt, ⟨att.1, NormFunctor.SemisimpleLiftConjugate.semisimple_integral_conj hss' hX, ?_⟩, hX, fun u v h => ?_⟩
  · obtain ⟨Bb, hB⟩ := att.2
    refine Filter.eventually_cofinite.2 ((BaseChangeRegularAlgebraicTwist.fin_off Bb).subset fun u hu => ?_)
    by_contra hS
    apply hu
    intro _ v
    obtain ⟨-, fr⟩ := hB v.P v.max (BaseChangeRegularAlgebraicTwist.off_of hS v)
    convert fr using 1
    have hv : (PolarisedDeformation.pt K v.P v.max).v = u := IsDedekindDomain.HeightOneSpectrum.ext v.ov.symm
    have hq : (SymplecticTransfer.qv u : ℂ) = (GaloisComparison.qq K v.P : ℂ) := by
      have h1 := NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast (L := K) v.P v.max
      rw [show (WeilDeligneTheory.ptP K inferInstance v.P v.max).v = u from hv] at h1
      have h2 := congrArg (fun t : ℝ => (t : ℂ)) h1
      refine h2.trans ?_
      push_cast
      rfl
    have he : ((m : ℂ) - 1) / 2 = (((AutomorphyLifting.E.hf m : ℤ) : ℂ)) / 2 := by
      have hm1 : 1 ≤ m := hm0
      rw [AutomorphyLifting.E.hf, Nat.cast_sub hm1]
      push_cast
      ring
    rw [AutomorphyLifting.E.hp, UnitaryTraceFormula.NormalizedHeckePolynomial, hv, hq, he]
    exact Iff.rfl
  · obtain ⟨hP, s⟩ := h
    have hv : (WeilDeligneTheory.ptP K fd v.P hP).v = u := IsDedekindDomain.HeightOneSpectrum.ext v.ov.symm
    rw [hv] at s
    obtain ⟨s', hs⟩ := BaseChangeAndInduction.UnitarityOfLifts.sat_twAbs BaseChangeAndInduction.Main.glob CyclicBaseChange.Top.inn.exp Q hm0 uQ u s ((N : ℂ) / 2)
    refine ⟨s', ?_⟩
    have hsat : W0.sat (⟨fd, ⟨⟨m, Q⟩, hm0, uQ⟩⟩ : W0.C K) v.P = AutomorphicTensorProduct.sat (Q.loc u) := by
      show (if hP : v.P.IsMaximal then _ else 0) = _
      rw [dif_pos hP, hv]
    have hq0 : DworkFamily.St.qN K v.P ≠ 0 := by
      have := SymplecticTransfer.residueCard_pos₃ (WeilDeligneTheory.ptP K inferInstance v.P hP).v
      rw [NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast] at this
      exact_mod_cast this.ne'
    have hqv : (SymplecticTransfer.qv u : ℂ) = (DworkFamily.St.qN K v.P : ℂ) := by
      have h1 := NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast (L := K) v.P hP
      rw [show (WeilDeligneTheory.ptP K inferInstance v.P hP).v = u from hv] at h1
      exact_mod_cast h1
    have key := scal _ hq0 m hm0 N
    have ew : (m : ℤ) - 1 - N = w := by rw [hNdef]; ring
    rw [ew] at key
    rw [hs, hsat, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp_apply]
    rw [hqv, ← key]
    ring

end BaseChangeSatakeComparison
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical Matrix
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace SplitPrimeIrreducibleConj
open RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb Zb)

theorem exMax (p : ℕ) (hp : p.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P := by
  have := Fact.mk hp
  have := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, hQ, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb)
    (Ideal.span {(p : ℤ)}) (fun x hx => by
      rw [RingHom.mem_ker, eq_intCast, Int.cast_eq_zero] at hx
      rw [hx]; exact Ideal.zero_mem _)
  refine ⟨Q, hQ, ?_⟩
  have : (p : ℤ) ∈ Q.comap (algebraMap ℤ Zb) := by rw [hc]; exact Ideal.subset_span rfl
  simpa using this

theorem not_both {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) {P : Ideal Zb} (hP : P.IsMaximal)
    (h1 : (p : Zb) ∈ P) (h2 : (q : Zb) ∈ P) : False := by
  have hc : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hne)
  obtain ⟨a, b, hab⟩ := hc.map (Int.castRingHom Zb)
  have : (1 : Zb) ∈ P := by
    rw [← hab]
    simp only [eq_intCast, Int.cast_natCast]
    exact P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ h2)
  exact hP.ne_top ((Ideal.eq_top_iff_one P).2 this)

def otherP (p : ℕ) : ℕ := if p = 2 then 3 else 2

theorem otherP_prime (p : ℕ) : (otherP p).Prime := by
  unfold otherP; split_ifs
  · exact Nat.prime_three
  · exact Nat.prime_two

theorem otherP_ne (p : ℕ) : p ≠ otherP p := by
  unfold otherP; split_ifs with h <;> omega

theorem qv_eq_qN {K : Fld} [NumberField K] {u : Pl K} (v : UnitarySimilitudeShimura.Over K u) : SymplecticTransfer.qv u = (DworkFamily.St.qN K v.P : ℝ) := by
  have hv : (WeilDeligneTheory.ptP K inferInstance v.P v.max).v = u := IsDedekindDomain.HeightOneSpectrum.ext v.ov.symm
  have h1 := NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast (L := K) v.P v.max
  rw [hv] at h1
  exact h1

theorem residueCard_eq_of_split {F K : Fld} [NumberField F] [IsCMField F] [NumberField K] [IsCMField K] (h : F ≤ K) {u : Pl K}
    (v : UnitarySimilitudeShimura.Over K u) (hs : AutomorphyLiftingStatement.loc F v.P ≤ CharactersWithLocalConditions.Gal K) : DworkFamily.St.qN K v.P = DworkFamily.St.qN F v.P := by
  obtain ⟨⟨u', hu'⟩, hsp, -⟩ := UnitaryTraceFormula.pLC.2.2.2 F K h u v
  have e := (hsp hs).2
  rw [qv_eq_qN v, qv_eq_qN u', hu'] at e
  exact_mod_cast e

theorem irr_conj {p n : ℕ} [Fact p.Prime] {K : Fld} {ρ : DworkFamily.St.Rep p n} {r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)} {X : GL (Fin n) (AutomorphyLiftingStatement.Ql p)}
    (hX : ∀ g ∈ CharactersWithLocalConditions.Gal K, AutomorphyLiftingStatement.gen r g = X * ρ g * X⁻¹) (h : RegularReciprocity.St.Irr K ρ) : AutomorphyLiftingStatement.Irr (CharactersWithLocalConditions.Gal K) (AutomorphyLiftingStatement.gen r) := by
  intro V hV
  let V' : Submodule (AutomorphyLiftingStatement.Ql p) (Fin n → AutomorphyLiftingStatement.Ql p) := V.comap (Matrix.mulVecLin X.val)
  have hst : RegularReciprocity.St.Stab K ρ V' := by
    intro g hg y hy
    show X.val *ᵥ ((ρ g).val *ᵥ y) ∈ V
    have e : X.val * (ρ g).val = (AutomorphyLiftingStatement.gen r g).val * X.val := by
      rw [hX g hg]; simp [Units.val_mul, mul_assoc]
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec]
    exact hV g hg _ hy
  have key : ∀ y, y ∈ V ↔ X⁻¹.val *ᵥ y ∈ V' := by
    intro y
    show y ∈ V ↔ X.val *ᵥ (X⁻¹.val *ᵥ y) ∈ V
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  rcases h V' hst with h0 | h1
  · left
    rw [eq_bot_iff]
    intro y hy
    have h2 := (key y).1 hy
    rw [h0, Submodule.mem_bot] at h2
    have : y = X.val *ᵥ (X⁻¹.val *ᵥ y) := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    rw [this, h2, Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  · right
    rw [eq_top_iff]
    intro y _
    exact (key y).2 (h1 ▸ Submodule.mem_top)

end SplitPrimeIrreducibleConj
end NonPolarizableAndCovers
end
end
