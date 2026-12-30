import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.LocalMatching
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriTower.CountingEmbeddings
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriTower.DeterminantTwist
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.DiagonalModule
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriTower.TraceFieldTower
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace SemistableCompatibility
namespace SatakeIwahoriEmbeddingCount
section br
open NonPolarizableAndCovers RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb Zb)

theorem bridge (hRS : WorldLaws W0) {p : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {F K : Fld} [NumberField F] [IsCMField F]
    [NumberField K] [IsCMField K] (hFK : F ≤ K) (π : W0.C F) {m : ℕ} (Q : Cusp K (Fin m)) (hm0 : 0 < m)
    (uQ : Q.Unitary) (hbc : IsBC {π} {ofUnitaryCuspForm Q hm0 uQ}) (w : ℤ) (ρ : DworkFamily.St.Rep p m) (hA : Alg (W := W0) {π} w) (hRg : Reg (W := W0) {π})
    (hρ : DworkFamily.St.IsRep F ρ) (hss : RegularReciprocity.St.IsSemisimpleOver F ρ) (hu : RegularReciprocity.St.IsUnramifiedAlmostEverywhere F ρ) (hm : FrobeniusSatakeMatch ι {π} w ρ) :
    ∃ (P : Cusp K (Fin m)) (wt : (K →+* ℂ) → Fin m → ℤ) (r : AutomorphyLiftingStatement.Rep m (AutomorphyLiftingStatement.Ol p)) (X : GL (Fin m) (AutomorphyLiftingStatement.Ql p)),
      P.Wt wt ∧ AtN ι P r ∧ (∀ g ∈ CharactersWithLocalConditions.Gal K, AutomorphyLiftingStatement.gen r g = X * ρ g * X⁻¹) ∧
      (∀ u : Pl K, AutomorphicRepresentationsGL.Fixes (Q.loc u) (AutomorphicRepresentationsGL.Iw u m) → AutomorphicRepresentationsGL.Fixes (P.loc u) (AutomorphicRepresentationsGL.Iw u m)) ∧
      ∀ (u : Pl K) (v : UnitarySimilitudeShimura.Over K u), W0.sph (ofUnitaryCuspForm Q hm0 uQ) v.P → (P.loc u).Sph ∧
        (AutomorphicTensorProduct.sat (P.loc u)).map (fun a => (SymplecticTransfer.qv u : ℂ) ^ (((m : ℂ) - 1) / 2) * a) =
          (W0.sat (ofUnitaryCuspForm Q hm0 uQ) v.P).map (fun z => (Real.sqrt (DworkFamily.St.qN K v.P) : ℂ) ^ w * z) := by
  obtain ⟨B, -, -, L, C⟩ := hRS
  have hF : Nice F := ⟨inferInstance, Or.inr inferInstance⟩
  have hK : Nice K := ⟨inferInstance, Or.inr inferInstance⟩
  have hmK : FrobeniusSatakeMatch ι {ofUnitaryCuspForm Q hm0 uQ} w ρ := (((C.m F hF p ι m {π} w ρ hρ hu).2 hm).2.2.2.1 K {ofUnitaryCuspForm Q hm0 uQ} hK hFK).1 hbc
  have oK := (B.ops p m F ρ inferInstance hρ).2.2.2.2.2 K inferInstance hFK
  have hss' : RegularReciprocity.St.IsSemisimpleOver K ρ := (B.bn p m F ρ inferInstance hρ).2.2.1 K inferInstance hFK hss
  have hinf : ∀ j, isobaricInfinityType ({ofUnitaryCuspForm Q hm0 uQ} : W0.I K) j = isobaricInfinityType ({π} : W0.I F) j := L.baseChangeInput F K hF hK hFK {π} {ofUnitaryCuspForm Q hm0 uQ} hbc
  clear hbc
  have hinf' : ∀ j, W0.inf (ofUnitaryCuspForm Q hm0 uQ) j = isobaricInfinityType ({π} : W0.I F) j := fun j => by rw [← hinf j, QuadraticCuspidalBaseChange.infI_singleton]
  clear hinf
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
  refine ⟨Q.twAbs ((N : ℂ) / 2), wt, R, X, hwt, ⟨att.1, NormFunctor.SemisimpleLiftConjugate.semisimple_integral_conj hss' hX, ?_⟩, hX,
    fun u h => NormTwistIwahori.fixes_abs _ h, fun u v h => ?_⟩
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
    have hv : (WeilDeligneTheory.ptP K inferInstance v.P hP).v = u := IsDedekindDomain.HeightOneSpectrum.ext v.ov.symm
    rw [hv] at s
    obtain ⟨s', hs⟩ := BaseChangeAndInduction.UnitarityOfLifts.sat_twAbs BaseChangeAndInduction.Main.glob CyclicBaseChange.Top.inn.exp Q hm0 uQ u s ((N : ℂ) / 2)
    refine ⟨s', ?_⟩
    have hsat : W0.sat (ofUnitaryCuspForm Q hm0 uQ) v.P = AutomorphicTensorProduct.sat (Q.loc u) := by
      show (if hP : v.P.IsMaximal then _ else 0) = _
      rw [dif_pos hP, hv]
      rfl
    have hq0 : DworkFamily.St.qN K v.P ≠ 0 := by
      have := SymplecticTransfer.residueCard_pos₃ (WeilDeligneTheory.ptP K inferInstance v.P hP).v
      rw [NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast] at this
      exact_mod_cast this.ne'
    have hqv : (SymplecticTransfer.qv u : ℂ) = (DworkFamily.St.qN K v.P : ℂ) := by
      have h1 := NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast (L := K) v.P hP
      rw [show (WeilDeligneTheory.ptP K inferInstance v.P hP).v = u from hv] at h1
      exact_mod_cast h1
    have key := BaseChangeSatakeComparison.scal _ hq0 m hm0 N
    have ew : (m : ℤ) - 1 - N = w := by rw [hNdef]; ring
    rw [ew] at key
    rw [hs, hsat, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp_apply]
    rw [hqv, ← key]
    ring

end br
section count
open CharactersWithLocalConditions NonPolarizableAndCovers NonPolarizableAndCovers.EmbeddingCountOverPlace
open AutomorphyLiftingStatement hiding Pl
variable {p : ℕ} [Fact p.Prime]
theorem mul_card {F K K₁ : Fld} [NumberField F] [NumberField K] [NumberField K₁] (ι : Ql p ≃+* ℂ)
    (hFK : F ≤ K) (hK : K ≤ K₁) (hs : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → AutomorphyLiftingStatement.loc F Q ≤ Gal K)
    (c : ℕ) (hD : c * Module.finrank ℚ F ≤ Module.finrank ℚ K) (w : Pl K₁) :
    c * (Finset.univ.filter fun τ : K₁ →+* ℂ => NonPolarizableAndCovers.OvT ι τ w).card ≤ Module.finrank ℚ K₁ := by
  letI : Algebra K K₁ := (IntermediateField.inclusion hK).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K K₁ := IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by
    show ((algebraMap ℚ K₁ x : K₁) : Qb) = ((algebraMap ℚ K x : K) : Qb)
    simp)
  haveI : FiniteDimensional K K₁ := FiniteDimensional.right ℚ K K₁
  set S := Finset.univ.filter fun τ : K₁ →+* ℂ => NonPolarizableAndCovers.OvT ι τ w with hS
  set d := Module.finrank K K₁ with hd
  have c1 : S.card ≤ d * (S.image (resE hK)).card := by
    refine Finset.card_le_mul_card_image S d fun σ _ => ?_
    refine le_trans (Finset.card_le_card fun τ hτ => ?_) (fiber_le hK σ)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hτ).2⟩
  have c2 : (S.image (resE hK)).card ≤ Module.finrank ℚ F := by
    rw [← NumberField.Embeddings.card F ℂ, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun σ => σ.comp (IntermediateField.inclusion hFK).toRingHom)
      (fun _ _ => Finset.mem_univ _) ?_
    intro σ₁ h1 σ₂ h2 e
    obtain ⟨τ₁, t1, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨τ₂, t2, rfl⟩ := Finset.mem_image.1 h2
    exact same_res ι hFK hK hs (Finset.mem_filter.1 t1).2 (Finset.mem_filter.1 t2).2 e
  have c3 := Module.finrank_mul_finrank ℚ K K₁
  rw [← hd] at c3
  calc c * S.card ≤ c * (d * Module.finrank ℚ F) := Nat.mul_le_mul_left c (c1.trans (Nat.mul_le_mul_left d c2))
    _ = c * Module.finrank ℚ F * d := by ring
    _ ≤ Module.finrank ℚ K * d := Nat.mul_le_mul_right d hD
    _ = _ := c3
end count
end SatakeIwahoriEmbeddingCount
end SemistableCompatibility
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility
namespace ConjugateTowerStep
open NonPolarizableAndCovers RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb Zb)

theorem conj_over {K : Fld} [NumberField K] [IsCMField K] (hK : PolarisedDeformation.Fd K) {u : Pl K} (v : UnitarySimilitudeShimura.Over K u)
    (vc : UnitarySimilitudeShimura.Over K (cP u)) : ∃ g ∈ GalP K, vc.P = g • v.P := by
  obtain ⟨-, -, -, sm, -⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict K hK
  obtain ⟨g, hg, e⟩ := (sm u (cP u) v.P vc.P ⟨v.max, v.ov.symm⟩ ⟨vc.max, vc.ov.symm⟩).2 (.inr rfl)
  exact ⟨g, by rw [DeRhamReciprocity.F.GaloisBridgeStatements.GaloisGroupComparison.galPlus_eq_gal_maxReal K hK]; exact hg, e⟩

theorem step (hRS : WorldLaws W0) {p : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {F K₀ : Fld} [NumberField F] [IsCMField F]
    [NumberField K₀] [IsCMField K₀] (π : W0.C F) (w : ℤ) (n : ℕ) (hn : 0 < n) (ρ : DworkFamily.St.Rep p n) (hrk : W0.rk π = n)
    (hAlg : Alg (W := W0) {π} w) (hReg : Reg (W := W0) {π}) (hρ : DworkFamily.St.IsRep F ρ) (hSS : RegularReciprocity.St.IsSemisimpleOver F ρ)
    (hUnr : RegularReciprocity.St.IsUnramifiedAlmostEverywhere F ρ) (hMt : FrobeniusSatakeMatch ι {π} w ρ) (P : Ideal Zb) (le : F ≤ K₀) (bc : ∃ πk : W0.C K₀, IsBC {π} {πk})
    (hFd : PolarisedDeformation.Fd K₀) :
    ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (Q₁ : Cusp K (Fin n)) (u₁ : Q₁.Unitary), K₀ ≤ K ∧
      IsBC {π} {ofUnitaryCuspForm Q₁ hn u₁} ∧ (P.IsMaximal → (p : Zb) ∈ P → AutomorphyLiftingStatement.loc K₀ P ≤ CharactersWithLocalConditions.Gal K) ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → (¬ ∃ g ∈ GalP F, Q = g • P) → PolarisedDeformation.HasIwahoriFixedVector Q₁ Q := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h := hRS
  obtain ⟨B, hH, hHP, L, C⟩ := h
  have hF : Nice F := ⟨inferInstance, Or.inr inferInstance⟩
  have hK : Nice K₀ := ⟨inferInstance, Or.inr inferInstance⟩
  obtain ⟨πK, hbc⟩ := bc
  have rk : rank ({πK} : W0.I K₀) = rank ({π} : W0.I F) := (((C.a F hF).2.2 K₀ hK le).1 {π} {πK} hbc).1
  have hrkK : W0.rk πK = j + 1 := by
    rw [QuadraticCuspidalBaseChange.rank_single, QuadraticCuspidalBaseChange.rank_single] at rk
    exact rk.trans hrk
  obtain ⟨fd, ⟨⟨m, Q⟩, hm0, uQ⟩⟩ := πK
  have hmn : m = j + 1 := hrkK
  subst hmn
  obtain ⟨y, wt0, r0, hwt0, hat0, hiso0, fr0, hsp0⟩ :=
    NormTwistTransfer.bridge_abs hRS ι le π Q hm0 uQ hbc w ρ hAlg hReg hρ hSS hUnr hMt
  have AW : WeakBaseChangeTower.AtWeak ι (Q.twAbs (y : ℂ)) r0 := (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae (Q.twAbs (y : ℂ))).and fr0
  obtain ⟨X, av, hX⟩ := CyclicTowerAvoidance.exists_field_trace_ne_zero hat0.1
  obtain ⟨N, fN, hN⟩ := AutomorphyLifting.potentiallyIwahoriLevel_holds (j + 1) K₀ Q hm0 hFd uQ
  obtain ⟨K₁, tw, -, dj, hB⟩ := SemistableCompatibility.P.existsDisjointFieldTower_holds p 0 0 F K₀ N X P Fact.out le hFd fN av
  obtain ⟨i7, i8, hKK₁, Q₁, u₁, w₁⟩ := NormTwistTower.tow_abs UnitaryTraceFormula.pLC tw hFd hm0 uQ y hat0.1 AW dj hX
  refine ⟨K₁, i7, i8, Q₁, u₁, hKK₁, ?_, fun hP hp => (hB P hP hp).2.1 ⟨1, one_mem _, (one_smul _ _).symm⟩,
    fun R hR hp hg => hN K₁ Q₁ tw u₁ ⟨hKK₁, hm0, w₁⟩ R hR ((hB R hR hp).2.2 hg).1⟩
  refine (TensorDualLaws.isBaseChange_iff_weakBaseChange B (le.trans hKK₁) {π} {ofUnitaryCuspForm Q₁ hm0 u₁}).2 ?_
  exact AutomorphicTensorProduct.isWeakBaseChange_trans CyclicBaseChange.Top.inn le hKK₁ ((TensorDualLaws.isBaseChange_iff_weakBaseChange B le _ _).1 hbc) w₁

end ConjugateTowerStep
end SemistableCompatibility
end
end
section
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility
namespace IwahoriEigenvalueTwist
variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem iwahori_le_integralGL (w : Pl E) : AutomorphicRepresentationsGL.Iw w N ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N) :=
  Subgroup.closure_le _ |>.2 fun g hg => hg.1

theorem norm_det_doubleCoset (w : Pl E) (a : Fin N → ℤ) (c : GLv (Fin N) w ⧸ AutomorphicRepresentationsGL.Iw w N)
    (hc : c ∈ UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w a)) : ‖(c.out : GLv (Fin N) w).val.det‖ = SymplecticTransfer.qv w ^ (-∑ i, a i) := by
  obtain ⟨u, hu, rfl⟩ := hc
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (AutomorphicRepresentationsGL.Iw w N) (u * SymplecticTransfer.tμ N w a)
  rw [hh]
  simp only [Units.val_mul, Matrix.det_mul, norm_mul]
  rw [SymplecticTransfer.norm_det_integralGLSubgroup (iwahori_le_integralGL w hu), SymplecticTransfer.norm_det_integralGLSubgroup (iwahori_le_integralGL w h.2), SymplecticTransfer.tμ_det, SymplecticTransfer.norm_unif_zpow]
  ring

theorem cpow_q (w : Pl E) (S : ℤ) (z : ℂ) :
    (((SymplecticTransfer.qv w ^ (-S) : ℝ) : ℂ)) ^ z = Complex.exp (-(S : ℂ) * (Complex.log (SymplecticTransfer.qv w : ℂ) * z)) := by
  have hq := SymplecticTransfer.residueCard_pos₃ w
  have h0 : ((SymplecticTransfer.qv w ^ (-S) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (zpow_pos hq _).ne'
  rw [Complex.cpow_def_of_ne_zero h0, ← Complex.ofReal_log (zpow_pos hq _).le, Real.log_zpow,
    ← Complex.ofReal_log hq.le]
  push_cast
  ring_nf

theorem uev_twist (w : Pl E) (α : Fin N → ℂ) (z : ℂ) (a : Fin N → ℤ) :
    NonPolarizableAndCovers.refinementEigenvalue w (fun i => (SymplecticTransfer.qv w : ℂ) ^ (-z) * α i) a =
      (((SymplecticTransfer.qv w ^ (-∑ i, a i) : ℝ) : ℂ)) ^ z * NonPolarizableAndCovers.refinementEigenvalue w α a := by
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
  simp only [NonPolarizableAndCovers.refinementEigenvalue, mul_zpow, Finset.prod_mul_distrib]
  rw [cpow_q]
  have e : ∏ i, ((SymplecticTransfer.qv w : ℂ) ^ (-z)) ^ a i =
      Complex.exp (-((∑ i, a i : ℤ) : ℂ) * (Complex.log (SymplecticTransfer.qv w : ℂ) * z)) := by
    rw [Complex.cpow_def_of_ne_zero hq]
    simp_rw [← Complex.exp_int_mul]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  ring

theorem hecke_iwahori_twist {w : Pl E} (ρ : Rp (GLv (Fin N) w)) (z : ℂ) (a : Fin N → ℤ) (y : ρ.Y) :
    UnitaryBaseChange.hk (ρ.tw z) (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w a) (show (ρ.tw z).Y from y) =
      (show (ρ.tw z).Y from (((SymplecticTransfer.qv w ^ (-∑ i, a i) : ℝ) : ℂ)) ^ z • UnitaryBaseChange.hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w a) y) := by
  simp only [UnitaryBaseChange.hk]
  refine (finsum_congr fun c => ?_).trans (smul_finsum _ _).symm
  refine (finsum_congr fun hc => ?_).trans (smul_finsum _ _).symm
  show ((‖(c.out : GLv (Fin N) w).val.det‖ : ℂ)) ^ z • ρ.π c.out y = _
  rw [norm_det_doubleCoset w a c hc]
  rfl

theorem hasIwahoriEigenvector_tw {w : Pl E} {ρ : Rp (GLv (Fin N) w)} {α : Fin N → ℂ} (h : NonPolarizableAndCovers.HasIwahoriEigenvector ρ α) (z : ℂ) :
    NonPolarizableAndCovers.HasIwahoriEigenvector (ρ.tw z) (fun i => (SymplecticTransfer.qv w : ℂ) ^ (-z) * α i) := by
  obtain ⟨h0, y, hy, hfx, hev⟩ := h
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
  refine ⟨fun i => mul_ne_zero ?_ (h0 i), y, hy, ?_, fun a ha => ?_⟩
  · rw [Complex.cpow_def_of_ne_zero hq]
    exact Complex.exp_ne_zero _
  · intro κ
    show ((‖(κ.1 : GLv (Fin N) w).val.det‖ : ℂ)) ^ z • ρ.π κ.1 y = y
    rw [SymplecticTransfer.norm_det_integralGLSubgroup (iwahori_le_integralGL w κ.2), Complex.ofReal_one, Complex.one_cpow, one_smul]
    exact hfx κ
  · rw [hecke_iwahori_twist, hev a ha, smul_smul, uev_twist]
    rfl

theorem hasIwahoriEigenvector_abs {k : CharactersWithLocalConditions.Fld} [NumberField k] {π : AutomorphicRepresentationsGL.Cusp k (Fin N)} {v : Pl k} {α : Fin N → ℂ}
    (h : NonPolarizableAndCovers.HasIwahoriEigenvector (π.loc v) α) (z : ℂ) : NonPolarizableAndCovers.HasIwahoriEigenvector ((π.twAbs z).loc v) (fun i => (SymplecticTransfer.qv v : ℂ) ^ (-z) * α i) :=
  NonPolarizableAndCovers.IwahoriEigenvectorPullback.hasIwahoriEigenvector_iso ((LocalCoefficients.locF_holds k N (π.twAbs z) v).2.2.1 _ ((LocalCoefficients.locF_holds k N π v).2.2.2.2.1 z)) (hasIwahoriEigenvector_tw h z)

end IwahoriEigenvalueTwist
end SemistableCompatibility
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace SemistableCompatibility
namespace SatakeIwahoriComparison
section br
open NonPolarizableAndCovers RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb Zb)

theorem bridgeY (hRS : WorldLaws W0) {p : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {F K : Fld} [NumberField F] [IsCMField F]
    [NumberField K] [IsCMField K] (hFK : F ≤ K) (π : W0.C F) {m : ℕ} (Q : Cusp K (Fin m)) (hm0 : 0 < m)
    (uQ : Q.Unitary) (hbc : IsBC {π} {ofUnitaryCuspForm Q hm0 uQ}) (w : ℤ) (ρ : DworkFamily.St.Rep p m) (hA : Alg (W := W0) {π} w) (hRg : Reg (W := W0) {π})
    (hρ : DworkFamily.St.IsRep F ρ) (hss : RegularReciprocity.St.IsSemisimpleOver F ρ) (hu : RegularReciprocity.St.IsUnramifiedAlmostEverywhere F ρ) (hm : FrobeniusSatakeMatch ι {π} w ρ) :
    ∃ (P : Cusp K (Fin m)) (wt : (K →+* ℂ) → Fin m → ℤ) (r : AutomorphyLiftingStatement.Rep m (AutomorphyLiftingStatement.Ol p)) (X : GL (Fin m) (AutomorphyLiftingStatement.Ql p)),
      P.Wt wt ∧ AtN ι P r ∧ (∀ g ∈ CharactersWithLocalConditions.Gal K, AutomorphyLiftingStatement.gen r g = X * ρ g * X⁻¹) ∧
      (∀ u : Pl K, AutomorphicRepresentationsGL.Fixes (Q.loc u) (AutomorphicRepresentationsGL.Iw u m) → AutomorphicRepresentationsGL.Fixes (P.loc u) (AutomorphicRepresentationsGL.Iw u m)) ∧
      (∀ (u : Pl K) (α : Fin m → ℂ), HasIwahoriEigenvector (Q.loc u) α →
        HasIwahoriEigenvector (P.loc u) (fun i => (SymplecticTransfer.qv u : ℂ) ^ (-((((m : ℤ) - 1 - w : ℤ) : ℂ) / 2)) * α i)) ∧
      ∀ (u : Pl K) (v : UnitarySimilitudeShimura.Over K u), W0.sph (ofUnitaryCuspForm Q hm0 uQ) v.P → (P.loc u).Sph ∧
        (AutomorphicTensorProduct.sat (P.loc u)).map (fun a => (SymplecticTransfer.qv u : ℂ) ^ (((m : ℂ) - 1) / 2) * a) =
          (W0.sat (ofUnitaryCuspForm Q hm0 uQ) v.P).map (fun z => (Real.sqrt (DworkFamily.St.qN K v.P) : ℂ) ^ w * z) := by
  obtain ⟨B, -, -, L, C⟩ := hRS
  have hF : Nice F := ⟨inferInstance, Or.inr inferInstance⟩
  have hK : Nice K := ⟨inferInstance, Or.inr inferInstance⟩
  have hmK : FrobeniusSatakeMatch ι {ofUnitaryCuspForm Q hm0 uQ} w ρ := (((C.m F hF p ι m {π} w ρ hρ hu).2 hm).2.2.2.1 K {ofUnitaryCuspForm Q hm0 uQ} hK hFK).1 hbc
  have oK := (B.ops p m F ρ inferInstance hρ).2.2.2.2.2 K inferInstance hFK
  have hss' : RegularReciprocity.St.IsSemisimpleOver K ρ := (B.bn p m F ρ inferInstance hρ).2.2.1 K inferInstance hFK hss
  have hinf : ∀ j, isobaricInfinityType ({ofUnitaryCuspForm Q hm0 uQ} : W0.I K) j = isobaricInfinityType ({π} : W0.I F) j := L.baseChangeInput F K hF hK hFK {π} {ofUnitaryCuspForm Q hm0 uQ} hbc
  clear hbc
  have hinf' : ∀ j, W0.inf (ofUnitaryCuspForm Q hm0 uQ) j = isobaricInfinityType ({π} : W0.I F) j := fun j => by rw [← hinf j, QuadraticCuspidalBaseChange.infI_singleton]
  clear hinf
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
  refine ⟨Q.twAbs ((N : ℂ) / 2), wt, R, X, hwt, ⟨att.1, NormFunctor.SemisimpleLiftConjugate.semisimple_integral_conj hss' hX, ?_⟩, hX,
    fun u h => NormTwistIwahori.fixes_abs _ h, fun u α h => IwahoriEigenvalueTwist.hasIwahoriEigenvector_abs h _, fun u v h => ?_⟩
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
    have hv : (WeilDeligneTheory.ptP K inferInstance v.P hP).v = u := IsDedekindDomain.HeightOneSpectrum.ext v.ov.symm
    rw [hv] at s
    obtain ⟨s', hs⟩ := BaseChangeAndInduction.UnitarityOfLifts.sat_twAbs BaseChangeAndInduction.Main.glob CyclicBaseChange.Top.inn.exp Q hm0 uQ u s ((N : ℂ) / 2)
    refine ⟨s', ?_⟩
    have hsat : W0.sat (ofUnitaryCuspForm Q hm0 uQ) v.P = AutomorphicTensorProduct.sat (Q.loc u) := by
      show (if hP : v.P.IsMaximal then _ else 0) = _
      rw [dif_pos hP, hv]
      rfl
    have hq0 : DworkFamily.St.qN K v.P ≠ 0 := by
      have := SymplecticTransfer.residueCard_pos₃ (WeilDeligneTheory.ptP K inferInstance v.P hP).v
      rw [NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast] at this
      exact_mod_cast this.ne'
    have hqv : (SymplecticTransfer.qv u : ℂ) = (DworkFamily.St.qN K v.P : ℂ) := by
      have h1 := NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast (L := K) v.P hP
      rw [show (WeilDeligneTheory.ptP K inferInstance v.P hP).v = u from hv] at h1
      exact_mod_cast h1
    have key := BaseChangeSatakeComparison.scal _ hq0 m hm0 N
    have ew : (m : ℤ) - 1 - N = w := by rw [hNdef]; ring
    rw [ew] at key
    rw [hs, hsat, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp_apply]
    rw [hqv, ← key]
    ring

end br
end SatakeIwahoriComparison
end SemistableCompatibility
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility
namespace IwahoriTowerStep
open NonPolarizableAndCovers RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb Zb)

theorem tower_step_baseChange (hRS : WorldLaws W0) {p : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {F K₀ : Fld} [NumberField F] [IsCMField F]
    [NumberField K₀] [IsCMField K₀] (π : W0.C F) (w : ℤ) (n : ℕ) (hn : 0 < n) (ρ : DworkFamily.St.Rep p n) (hrk : W0.rk π = n)
    (hAlg : Alg (W := W0) {π} w) (hReg : Reg (W := W0) {π}) (hρ : DworkFamily.St.IsRep F ρ) (hSS : RegularReciprocity.St.IsSemisimpleOver F ρ)
    (hUnr : RegularReciprocity.St.IsUnramifiedAlmostEverywhere F ρ) (hMt : FrobeniusSatakeMatch ι {π} w ρ) (P : Ideal Zb) (le : F ≤ K₀) (bc : ∃ πk : W0.C K₀, IsBC {π} {πk})
    (hFd : PolarisedDeformation.Fd K₀) :
    ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (Q₁ : Cusp K (Fin n)) (u₁ : Q₁.Unitary), K₀ ≤ K ∧
      IsBC {π} {ofUnitaryCuspForm Q₁ hn u₁} ∧ (P.IsMaximal → (p : Zb) ∈ P → AutomorphyLiftingStatement.loc K₀ P ≤ CharactersWithLocalConditions.Gal K) ∧
      AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 K ∧ (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → (∃ g ∈ GalP F, Q = g • P) → AutomorphyLiftingStatement.loc K₀ Q ≤ CharactersWithLocalConditions.Gal K) ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → (¬ ∃ g ∈ GalP F, Q = g • P) → PolarisedDeformation.HasIwahoriFixedVector Q₁ Q ∧
        p ^ (2 * n) ≤ GaloisComparison.qq K Q := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h := hRS
  obtain ⟨B, hH, hHP, L, C⟩ := h
  have hF : Nice F := ⟨inferInstance, Or.inr inferInstance⟩
  have hK : Nice K₀ := ⟨inferInstance, Or.inr inferInstance⟩
  obtain ⟨πK, hbc⟩ := bc
  have rk : rank ({πK} : W0.I K₀) = rank ({π} : W0.I F) := (((C.a F hF).2.2 K₀ hK le).1 {π} {πK} hbc).1
  have hrkK : W0.rk πK = j + 1 := by
    rw [QuadraticCuspidalBaseChange.rank_single, QuadraticCuspidalBaseChange.rank_single] at rk
    exact rk.trans hrk
  obtain ⟨fd, ⟨⟨m, Q⟩, hm0, uQ⟩⟩ := πK
  have hmn : m = j + 1 := hrkK
  subst hmn
  obtain ⟨y, wt0, r0, hwt0, hat0, hiso0, fr0, hsp0⟩ :=
    NormTwistTransfer.bridge_abs hRS ι le π Q hm0 uQ hbc w ρ hAlg hReg hρ hSS hUnr hMt
  have AW : WeakBaseChangeTower.AtWeak ι (Q.twAbs (y : ℂ)) r0 := (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae (Q.twAbs (y : ℂ))).and fr0
  obtain ⟨X, av, hX⟩ := CyclicTowerAvoidance.exists_field_trace_ne_zero hat0.1
  obtain ⟨N, fN, hN⟩ := AutomorphyLifting.potentiallyIwahoriLevel_holds (j + 1) K₀ Q hm0 hFd uQ
  obtain ⟨K₁, tw, bf, dj, hB⟩ := SemistableCompatibility.P.existsDisjointFieldTower_holds p 2 (p ^ (2 * (j + 1))) F K₀ N X P Fact.out le hFd fN av
  obtain ⟨i7, i8, hKK₁, Q₁, u₁, w₁⟩ := NormTwistTower.tow_abs UnitaryTraceFormula.pLC tw hFd hm0 uQ y hat0.1 AW dj hX
  refine ⟨K₁, i7, i8, Q₁, u₁, hKK₁, ?_, fun hP hp => (hB P hP hp).2.1 ⟨1, one_mem _, (one_smul _ _).symm⟩, bf,
    fun R hR hp hg => (hB R hR hp).2.1 hg,
    fun R hR hp hg => ⟨hN K₁ Q₁ tw u₁ ⟨hKK₁, hm0, w₁⟩ R hR ((hB R hR hp).2.2 hg).1,
      ((hB R hR hp).2.2 hg).2 K₁ le_rfl inferInstance⟩⟩
  refine (TensorDualLaws.isBaseChange_iff_weakBaseChange B (le.trans hKK₁) {π} {ofUnitaryCuspForm Q₁ hm0 u₁}).2 ?_
  exact AutomorphicTensorProduct.isWeakBaseChange_trans CyclicBaseChange.Top.inn le hKK₁ ((TensorDualLaws.isBaseChange_iff_weakBaseChange B le _ _).1 hbc) w₁

end IwahoriTowerStep
end SemistableCompatibility
end
end
