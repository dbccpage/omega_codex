import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Patching
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriTower.QuadraticSteps
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.RegularAlgebraicCuspForm
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriTower.CountingEmbeddings
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriTower.GoodFields
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.QuadraticCuspidal
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace NonPolarizableAndCovers
namespace NormTwistIwahori
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicRepresentationsGL.Loc
variable {k : Fld} [NumberField k] {n : ℕ}

theorem iwahori_le_integralGL₆ (v : AdelicSymplecticBasics.Pl k) : AutomorphicRepresentationsGL.Iw v n ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n) :=
  Subgroup.closure_le _ |>.2 fun g hg => hg.1

theorem fixes_abs {π : Cusp k (Fin n)} (z : ℂ) {v : AdelicSymplecticBasics.Pl k} (h : AutomorphicRepresentationsGL.Fixes (π.loc v) (AutomorphicRepresentationsGL.Iw v n)) :
    AutomorphicRepresentationsGL.Fixes ((π.twAbs z).loc v) (AutomorphicRepresentationsGL.Iw v n) := by
  obtain ⟨e, he⟩ := (LocalCoefficients.locF_holds k n (π.twAbs z) v).2.2.1 _ ((LocalCoefficients.locF_holds k n π v).2.2.2.2.1 z)
  obtain ⟨y, a, b⟩ := h
  refine ⟨e y, fun z => a (e.injective (z.trans e.map_zero.symm)), fun κ hκ => (he κ y).symm.trans (congrArg e ?_)⟩
  show ((‖κ.val.det‖ : ℂ) ^ z • (π.loc v).π κ) y = y
  rw [SymplecticTransfer.norm_det_integralGLSubgroup (iwahori_le_integralGL₆ v hκ)]; simpa using b κ hκ

end NormTwistIwahori
end NonPolarizableAndCovers

namespace NonPolarizableAndCovers
namespace NormTwistIwahori
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicRepresentationsGL.Loc
variable {k : Fld} [NumberField k] {n : ℕ}

theorem tw_abs_comm (π : Cusp k (Fin n)) (z : ℂ) (η : Hecke k) : (π.twAbs z).tw η = (π.tw η).twAbs z := by
  rw [Cusp.twAbs_eq, Cusp.twAbs_eq, BaseChangeAndInduction.CuspFormLocalComponents₂.tw_mul, BaseChangeAndInduction.CuspFormLocalComponents₂.tw_mul]
  congr 1
  exact AutomorphicRepresentationsGL.Hecke.ext' fun x => by simp [AutomorphicRepresentationsGL.Hecke.mul, mul_comm]

theorem weakBaseChange_twAbs {k' : Fld} [NumberField k'] (h : k ≤ k') (hn : 0 < n) {A : Cusp k (Fin n)} {B : Cusp k' (Fin n)} (y : ℝ)
    (w : AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf A hn} {AutomorphicTensorProduct.cf B hn}) : AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf (A.twAbs y) hn} {AutomorphicTensorProduct.cf (B.twAbs y) hn} := by
  have := AutomorphicTensorProduct.Pn.isWeakBaseChange_twist CyclicBaseChange.Top.inn h y w
  simpa [AutomorphicTensorProduct.twA, AutomorphicTensorProduct.twF] using this

end NormTwistIwahori
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Polynomial Filter IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace NonPolarizableAndCovers
namespace NormTwistTower
open PolarisedDeformation
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem step_abs {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] (st : Step d K K') {π : Cusp K (Fin n)}
    {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} (hn : 0 < n) (u : π.Unitary) (r : IsRep (Gal K) R) (y : ℝ)
    (s : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ (PolarisedDeformation.Sph (π.twAbs y))) (f : AutomorphicRepresentationsGL.HasFr K ι (gen R) (BaseChangePlaces.twistedFrobeniusEigenvalues (π.twAbs y)))
    (nt : (∀ g ∈ Gal K, g ∉ Gal K' → (gen R g).val.trace = 0) → False) :
    ∃ π' : Cusp K' (Fin n), π'.Unitary ∧ IsWeakBaseChangeOf π π' := by
  obtain ⟨⟨⟨i1, c1⟩, ⟨i2, c2⟩⟩, s', σ, η, C⟩ := PolarisedDeformation.step_cyc st
  have hd : d.Prime := st.2.2.1
  have ua : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf π hn} := by simpa [AutomorphicTensorProduct.Unit] using u
  obtain ⟨A', uA, wA, -⟩ := BaseChangeAndInduction.Main.bcw K K' d s' σ η C hd c1 c2 {AutomorphicTensorProduct.cf π hn} ua
  have F := (BaseChangeAndInduction.Main.desc K K' d s' σ η C hd c1 c2).1 (AutomorphicTensorProduct.cf π hn) A' ua uA wA
  by_cases ht : AutomorphicTensorProduct.twI η {AutomorphicTensorProduct.cf π hn} = {AutomorphicTensorProduct.cf π hn}
  · exfalso
    have ht' : π.tw η = π := eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 ht))).2
    have ht'' : (π.twAbs y).tw η = π.twAbs y := by rw [NormTwistIwahori.tw_abs_comm, ht']
    obtain ⟨χ, hχ, a⟩ := C.eta
    have : Fact d.Prime := ⟨hd⟩
    exact nt (BaseChangePlaces.tr_zero' st.2.1.1.fd hn r s f hχ a ht'')
  · obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 (F.1 ht)
    have rk := PolarisedDeformation.ka.rank_eq BaseChangeAndInduction.Main.glob C.le hn b wA
    obtain ⟨⟨m, π'⟩, hm⟩ := b
    change m = n at rk
    subst rk
    exact ⟨π', uA _ (Multiset.mem_singleton_self _), C.le, hn, wA⟩

end NormTwistTower
end NonPolarizableAndCovers

namespace NonPolarizableAndCovers
namespace NormTwistTower
open PolarisedDeformation
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem tow_abs (hL : UnitaryTraceFormula.PlaceSplittingProperties) {K K₁ X : Fld} [NumberField K] [IsCMField K] (t : FieldTower₃ K K₁) (hK : Fd K)
    {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) (y : ℝ) {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}
    (rep : IsRep (Gal K) r) (A : WeakBaseChangeTower.AtWeak ι (π.twAbs y) r) (dis : LinearlyDisjointFromGalois K K₁ X)
    (hX : ∀ x ∈ Gal K, x ∈ Gal X → (gen r x).val.trace ≠ 0) :
    ∃ (_ : NumberField K₁) (_ : IsCMField K₁) (h : K ≤ K₁) (π₁ : Cusp K₁ (Fin n)), π₁.Unitary ∧
      AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hn} {AutomorphicTensorProduct.cf π₁ hn} := by
  have key : ∀ c, FieldTower₃ K c → Gal K₁ ≤ Gal c → ∃ (_ : NumberField c) (_ : IsCMField c) (h : K ≤ c)
      (π₂ : Cusp c (Fin n)), π₂.Unitary ∧ AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hn} {AutomorphicTensorProduct.cf π₂ hn} ∧ WeakBaseChangeTower.AtWeak ι (π₂.twAbs y) r := by
    intro c tc
    induction tc with
    | refl => exact fun _ => ⟨inferInstance, inferInstance, le_rfl, π, u, AutomorphicTensorProduct.isWeakBaseChange_refl _, A⟩
    | @tail b c tb st ih =>
      intro hc
      obtain ⟨d, st⟩ := st
      have hbc : b ≤ c := st.2.2.2.1
      obtain ⟨i, ib, hKb, π₂, u₂, w₂, A₂⟩ := ih (hc.trans (Gal_anti hbc))
      have : FiniteDimensional ℚ c := st.2.1.1.fd
      have : NumberField c := NumberField.mk
      obtain ⟨-, ⟨ic, -⟩⟩ := (PolarisedDeformation.step_cyc st).1
      obtain ⟨s, hs, hs'⟩ := WeakBaseChangeTower.step_ne st
      have sf := BaseChangePlaces.ae_of hL A₂
      obtain ⟨π₃, u₃, h₃, hn₃, w₃⟩ := step_abs st hn u₂ (Crystallinity.ResidualFieldFrobenius.rep_mono rep hKb) y sf.1 sf.2 fun tz =>
        BaseChangePlaces.no_tw' hc (Gal_anti hbc) (Gal_anti hKb) dis hX hs hs' tz
      exact ⟨inferInstance, ic, hKb.trans hbc, π₃, u₃, AutomorphicTensorProduct.isWeakBaseChange_trans CyclicBaseChange.Top.inn hKb hbc w₂ w₃,
        BaseChangePlaces.at_up hL hbc (Crystallinity.ResidualFieldFrobenius.rep_mono rep hKb).1 hn (NormTwistIwahori.weakBaseChange_twAbs h₃ hn y w₃) A₂⟩
  obtain ⟨i1, i2, h, π₁, u₁, w₁, -⟩ := key K₁ t le_rfl
  exact ⟨i1, i2, h, π₁, u₁, w₁⟩

end NormTwistTower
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
namespace NormTwistTransfer
open RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb Zb)
open NonPolarizableAndCovers.BaseChangeRegularAlgebraicTwist

theorem bridge_abs (hRS : WorldLaws W0) {p : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {F K : Fld} [NumberField F] [IsCMField F]
    [NumberField K] [IsCMField K] (hFK : F ≤ K) (π : W0.C F) {n : ℕ} (Q : Cusp K (Fin n)) (hm0 : 0 < n)
    (uQ : Q.Unitary) (hbc : IsBC {π} {ofUnitaryCuspForm Q hm0 uQ}) (w : ℤ) (ρ : DworkFamily.St.Rep p n) (hA : Alg (W := W0) {π} w)
    (hRg : Reg (W := W0) {π}) (hρ : DworkFamily.St.IsRep F ρ) (hss : RegularReciprocity.St.IsSemisimpleOver F ρ) (hu : RegularReciprocity.St.IsUnramifiedAlmostEverywhere F ρ)
    (hm : FrobeniusSatakeMatch ι {π} w ρ) :
    ∃ (y : ℝ) (wt : (K →+* ℂ) → Fin n → ℤ) (r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)), (Q.twAbs (y : ℂ)).Wt wt ∧
      AtN ι (Q.twAbs (y : ℂ)) r ∧ RegularReciprocity.St.Iso K (AutomorphyLiftingStatement.gen r) ρ ∧
      (∀ᶠ u in cofinite, ∀ v : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial n u (AutomorphicTensorProduct.sat ((Q.twAbs (y : ℂ)).loc u)))) ∧
      ∀ (u : Pl K) (v : UnitarySimilitudeShimura.Over K u), W0.sph π v.P → ((Q.twAbs (y : ℂ)).loc u).Sph := by
  obtain ⟨B, -, -, L, C⟩ := hRS
  have hF : Nice F := ⟨inferInstance, Or.inr inferInstance⟩
  have hK : Nice K := ⟨inferInstance, Or.inr inferInstance⟩
  have hmK : FrobeniusSatakeMatch ι {ofUnitaryCuspForm Q hm0 uQ} w ρ := (((C.m F hF p ι n {π} w ρ hρ hu).2 hm).2.2.2.1 K {ofUnitaryCuspForm Q hm0 uQ} hK hFK).1 hbc
  have oK := (B.ops p n F ρ inferInstance hρ).2.2.2.2.2 K inferInstance hFK
  have hss' : RegularReciprocity.St.IsSemisimpleOver K ρ := (B.bn p n F ρ inferInstance hρ).2.2.1 K inferInstance hFK hss
  have hinf : ∀ j, isobaricInfinityType ({ofUnitaryCuspForm Q hm0 uQ} : W0.I K) j = isobaricInfinityType ({π} : W0.I F) j := L.baseChangeInput F K hF hK hFK {π} _ hbc
  have hsph : ∀ P : Ideal Zb, P.IsMaximal → W0.sph π P → W0.sph (ofUnitaryCuspForm Q hm0 uQ) P := fun P hP h => by
    have := (L.bcx F K hF hK hFK {π} {ofUnitaryCuspForm Q hm0 uQ} hbc P hP (by simpa [isobaricSpherical] using h)).1
    simpa [isobaricSpherical] using this
  clear hbc
  have hinf' : ∀ j, W0.inf (ofUnitaryCuspForm Q hm0 uQ) j = isobaricInfinityType ({π} : W0.I F) j := fun j => by
    rw [← hinf j, QuadraticCuspidalBaseChange.infI_singleton]
  clear hinf
  set N : ℤ := (n : ℤ) - 1 - w with hNdef
  have hN : 2 * ((N : ℝ) / 2) = N := by ring
  have hmt : FrobeniusSatakeMatch ι {ofUnitaryCuspForm Q hm0 uQ} ((n : ℤ) - 1 - N) ρ := by
    have e : (n : ℤ) - 1 - N = w := by rw [hNdef]; ring
    rw [e]
    exact hmK
  obtain ⟨X, R, hX⟩ := DworkFamily.T.lat p n K inferInstance ρ oK.1
  have att := NormFunctor.GaM.attached_twistAbsDet_of_conj ι hm0 uQ hN oK.1 (oK.2.2.2.1 hu) hmt hX
  have ex : (((N : ℝ) / 2 : ℝ) : ℂ) = (N : ℂ) / 2 := by push_cast; ring
  rw [ex] at att
  refine ⟨(N : ℝ) / 2, ?_⟩
  rw [ex]
  have ra : (Q.twAbs ((N : ℂ) / 2)).IsRegularAlgebraic := by
    refine twAbs_regularAlgebraic_of_distinct_integral n Q N fun τ => ?_
    obtain ⟨j, hj⟩ := ext_emb τ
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
  have fr : ∀ᶠ u in cofinite, ∀ v : UnitarySimilitudeShimura.Over K u,
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v.P R (UnitaryTraceFormula.NormalizedHeckePolynomial n u (AutomorphicTensorProduct.sat ((Q.twAbs ((N : ℂ) / 2)).loc u))) := by
    obtain ⟨Bb, hB⟩ := att.2
    refine Filter.eventually_cofinite.2 ((fin_off Bb).subset fun u hu => ?_)
    by_contra hS
    apply hu
    intro v
    obtain ⟨-, fr⟩ := hB v.P v.max (off_of hS v)
    convert fr using 1
    have hv : (PolarisedDeformation.pt K v.P v.max).v = u := IsDedekindDomain.HeightOneSpectrum.ext v.ov.symm
    have hq : (SymplecticTransfer.qv u : ℂ) = (GaloisComparison.qq K v.P : ℂ) := by
      have h1 := NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast (L := K) v.P v.max
      rw [show (WeilDeligneTheory.ptP K inferInstance v.P v.max).v = u from hv] at h1
      have h2 := congrArg (fun t : ℝ => (t : ℂ)) h1
      refine h2.trans ?_
      push_cast
      rfl
    have he : ((n : ℂ) - 1) / 2 = (((AutomorphyLifting.E.hf n : ℤ) : ℂ)) / 2 := by
      have hm1 : 1 ≤ n := hm0
      rw [AutomorphyLifting.E.hf, Nat.cast_sub hm1]
      push_cast
      ring
    rw [AutomorphyLifting.E.hp, UnitaryTraceFormula.NormalizedHeckePolynomial, hv, hq, he]
    exact Iff.rfl
  refine ⟨wt, R, hwt, ⟨att.1, NormFunctor.SemisimpleLiftConjugate.semisimple_integral_conj hss' hX, fr.mono fun u h _ => h⟩,
    ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩, fr, fun u v h => ?_⟩
  · obtain ⟨hP, s⟩ := hsph v.P v.max h
    have hv : (WeilDeligneTheory.ptP K inferInstance v.P hP).v = u := IsDedekindDomain.HeightOneSpectrum.ext v.ov.symm
    rw [hv] at s
    exact AutomorphicTensorProduct.Sl.sph_abs _ s

end NormTwistTransfer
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
open RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb Zb)

theorem regularAlgebraicBaseChange_false_of_laws (h : WorldLaws W0) : RegularAlgebraicBaseChange False := by
  intro p _ F ι π w n ρ hNice hrk hAlg hReg hsph hρ hSS hUnr hMt
  obtain ⟨i1, i2⟩ := hNice
  have hRS := h
  obtain ⟨B, hH, hHP, L, C⟩ := h
  have hF : Nice F := ⟨inferInstance, Or.inr inferInstance⟩
  have hn : 0 < n := hrk ▸ (L.bas F hF π).1
  obtain ⟨T, hT⟩ := (L.bas F hF π).2.1
  obtain ⟨Y, fY, nY, hY⟩ := QuadraticCuspidalBaseChange.exists_nz B inferInstance ρ hρ hn
  obtain ⟨k₁, i3, i4, E₀, S₁⟩ := QuadraticTowerIteration.start (T := T) (M := 2 * n) B L C UnitaryTraceFormula.qF ι w ρ hρ hUnr hMt fY nY hY
  obtain ⟨K, i5, i6, S, hdeg, rq⟩ := QuadraticTowerIteration.iter B L C UnitaryTraceFormula.qF ι w ρ hρ hUnr hMt fY nY hY
    (4 * Module.finrank ℚ F + 2 * (2 * n) + 8) S₁
  have f1 : 0 < Module.finrank ℚ k₁ := Module.finrank_pos
  have hD : 4 * Module.finrank ℚ F + 2 * (2 * n) + 8 ≤ Module.finrank ℚ K := by
    have t1 := Nat.lt_two_pow_self (n := 4 * Module.finrank ℚ F + 2 * (2 * n) + 8 + 1)
    have t2 : 2 ^ (4 * Module.finrank ℚ F + 2 * (2 * n) + 8 + 1) ≤
        2 ^ (4 * Module.finrank ℚ F + 2 * (2 * n) + 8 + 1) * Module.finrank ℚ k₁ := Nat.le_mul_of_pos_right _ f1
    omega
  have hK : Nice K := ⟨inferInstance, Or.inr inferInstance⟩
  have hFd : PolarisedDeformation.Fd K := PolarisedDeformation.flMain.2.2.2.2.2.2.1 K ⟨S.gd.unr, E₀, S.gd.iq, S.gd.le, rq, S.gd.two⟩
  obtain ⟨πK, hbc⟩ := S.bc
  have rk : rank ({πK} : W0.I K) = rank ({π} : W0.I F) := (((C.a F hF).2.2 K hK S.le).1 {π} {πK} hbc).1
  have hrkK : W0.rk πK = n := by
    rw [QuadraticCuspidalBaseChange.rank_single, QuadraticCuspidalBaseChange.rank_single] at rk
    exact rk.trans hrk
  obtain ⟨fd, ⟨⟨m, Q⟩, hm0, uQ⟩⟩ := πK
  have hmn : m = n := hrkK
  subst hmn
  obtain _ | j := m
  · exact absurd hm0 (lt_irrefl 0)
  obtain ⟨y, wt0, r0, hwt0, hat0, hiso0, fr0, hsp0⟩ := NormTwistTransfer.bridge_abs hRS ι S.le π Q hm0 uQ hbc w ρ hAlg hReg hρ hSS hUnr hMt
  have AW : WeakBaseChangeTower.AtWeak ι (Q.twAbs (y : ℂ)) r0 := (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae (Q.twAbs (y : ℂ))).and fr0
  obtain ⟨X, K₁, N, tw, bf, dj, hX, hN, hPp⟩ := CyclicTowerAvoidance.tower K hFd uQ hat0.1 (p ^ (2 * (j + 1)))
  obtain ⟨i7, i8, hKK₁, Q₁, u₁, w₁⟩ := NormTwistTower.tow_abs UnitaryTraceFormula.pLC tw hFd hm0 uQ y hat0.1 AW dj hX
  have hFK₁ : F ≤ K₁ := S.le.trans hKK₁
  have hbc₁ : IsBC {π} {ofUnitaryCuspForm Q₁ hm0 u₁} := by
    refine (TensorDualLaws.isBaseChange_iff_weakBaseChange B hFK₁ {π} {ofUnitaryCuspForm Q₁ hm0 u₁}).2 ?_
    exact AutomorphicTensorProduct.isWeakBaseChange_trans CyclicBaseChange.Top.inn S.le hKK₁ ((TensorDualLaws.isBaseChange_iff_weakBaseChange B S.le _ _).1 hbc) w₁
  obtain ⟨y₁, wt, r, hwt, hat, hiso, -, hsp⟩ :=
    NormTwistTransfer.bridge_abs hRS ι hFK₁ π Q₁ hm0 u₁ hbc₁ w ρ hAlg hReg hρ hSS hUnr hMt
  have G₁ : UnitaryTraceFormula.Gd K₁ E₀ (2 * (j + 1)) p := SphericalAscent.good_of_le_field hKK₁ S.gd
  have rq₁ : ∃ (a : ℕ) (x : Qb), ¬ IsSquare a ∧ x ∈ K₁ ∧ x ^ 2 = a := by
    obtain ⟨a, x, ha, hx, e⟩ := rq
    exact ⟨a, x, ha, hKK₁ hx, e⟩
  have deg₁ : 2 * (2 * (j + 1)) + 8 ≤ Module.finrank ℚ K₁ :=
    le_trans (by omega) (hD.trans (IntermediateField.finrank_le_of_le_right hKK₁))
  have bl := UnitaryTraceFormula.pLC.1 K₁ E₀ (2 * (j + 1)) p Fact.out G₁ rq₁ deg₁
  have hdg : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → 2 * (j + 1) ≤ PerfectRingCohomology.deg p K₁ P := fun P hP hp =>
    GoodFieldLocalDegrees.deg_of hP hp ((hPp P hP hp).2 K₁ le_rfl inferInstance)
  have hPL := UnitaryTraceFormula.pLC.2.2.1 K₁
  refine ⟨K₁, i7, i8, ofUnitaryCuspForm Q₁ hm0 u₁, Q₁.twAbs (y₁ : ℂ), wt, r, hFK₁, hbc₁,
    ⟨⟨E₀, bl.1⟩, UnitaryTraceFormula.DefiniteSpectralSide.isLargeCMField_mono (Nat.le_succ _) bl.2.1, fun u hu => ⟨bl.2.2 u hu, ?_⟩, fun _ => ⟨fun m hm => ?_, hdg⟩⟩,
    hwt, fun u hu => ?_, hat, hiso, fun hf => hf.elim, fun a ha => ?_⟩
  · exact EmbeddingCountOverPlace.two_card ι S.le hKK₁ S.sp
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ 8) hD)) u
  · exact GoodFieldLocalDegrees.good_at UnitaryTraceFormula.pLC ι G₁ hm rq₁ (le_trans (by omega) deg₁) bf fun P hP hp => le_trans (by omega) (hdg P hP hp)
  · let v : UnitarySimilitudeShimura.Over K₁ u := Classical.choice (hPL.2.2.1 u)
    refine hsp u v ?_
    by_contra hs
    have ho : ¬ DworkFamily.St.Off T v.P := fun o => hs (hT v.P v.max o)
    simp only [DworkFamily.St.Off, not_forall, not_not] at ho
    obtain ⟨l, hl, hlp, hlv⟩ := ho
    have h1 := S.ts l hl hlp v.P v.max hlv
    have h2 := UnitaryTraceFormula.pLC.2.1 K₁ E₀ u v G₁.iq G₁.le
    exact h2.2 (h2.1 h1) hu
  · intro u hu'
    have hup : u ∈ UnitaryTraceFormula.ovP K₁ p := by
      rcases hu' with rfl | rfl
      · exact ha
      · exact (UnitarySimilitudeShimura.E.nat_mem_cPl a p).2 ha
    refine ⟨fun hf => hf.elim, NormTwistIwahori.fixes_abs _ ?_⟩
    exact SphericalAscent.fixes_iwahori_of_over₂ (fun P hP hp => hN K₁ Q₁ tw u₁ ⟨hKK₁, hm0, w₁⟩ P hP (hPp P hP hp).1) UnitaryTraceFormula.pLC u hup

end NonPolarizableAndCovers
end
end
