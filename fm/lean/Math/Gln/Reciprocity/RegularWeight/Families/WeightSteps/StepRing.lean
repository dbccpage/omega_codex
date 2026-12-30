import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepRing
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisPointData
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.LocalExistence
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.BlockConjugation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalDataStatements
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section

namespace UnitaryCusps.StepRingEndpoints
open ChangeOfWeight ChangeOfWeight.WeightChangeSteps
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

theorem exists_atL {m : ℕ} (D : GlobalLiftingData l E m) (hD : D.Ok) (hL : FiniteDimensional ℚ D.L)
    (hLF : ∀ g ∈ Gal D.L, g ∈ Gal D.F) :
    ∃ (Rp : CompleteNoetherianLocalAlgebra E) (ρp : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ m Rp.R) (f : Rp.R →ₐ[OE E] D.R₀.R), D.AtL Rp ρp f := by
  have := hD.fd
  have hle : ∀ P : D.PlacesAboveResidueChar₂, AutomorphyLiftingStatement.loc D.L P.1.1 ≤ AutomorphyLiftingStatement.loc D.F P.1.1 := fun P g hg => ⟨hg.1, hLF g hg.2⟩
  obtain ⟨Rp, ρp, hloc⟩ := FramedDeformation.locEx_holds l E m D.pol D.L D.a D.R' D.PlacesAboveResidueChar₂ (fun P => AutomorphyLiftingStatement.loc D.L P.1.1) hD.fd
    (fun P => ⟨LocalLiftingRing.goodLoc l D.L P.1.1 Fact.out hL (hD.reps.1 P.1.1 P.1.2),
      FramedDeformation.ChainPointScalars.isIntegralLift_mono hD.lift (fun g hg => hLF g hg.2)⟩)
  obtain ⟨f, hf, -⟩ := hloc.2 D.R₀ (fun P => D.ρ (Sum.inl P.1))
    (fun P => FramedDeformation.LiftMonotoneNilpotent.isContinuousLift_mono (hD.locR.1 (Sum.inl P.1)) (hle P))
  exact ⟨Rp, ρp, f, hloc, hf⟩

theorem mem_spanAlgebraMapPow_of_le₂ {ϖ : OE E} {c c' : ℕ} (h : c' ≤ c) {A : Type} [CommRing A] [Algebra (OE E) A] {z : A}
    (hz : z ∈ spanAlgebraMapPow ϖ c A) : z ∈ spanAlgebraMapPow ϖ c' A := by
  unfold FramedDeformation.spanAlgebraMapPow at *
  rw [Ideal.mem_span_singleton] at *
  exact (pow_dvd_pow _ h).trans hz

theorem pow_mem_spanAlgebraMapPow (ϖ : OE E) {c c' : ℕ} (h : c' ≤ c) : ϖ ^ c ∈ spanAlgebraMapPow ϖ c' (OE E) := by
  unfold FramedDeformation.spanAlgebraMapPow
  rw [Ideal.mem_span_singleton]
  exact pow_dvd_pow ϖ h

theorem genericMatrix_congr {m : ℕ} {H : Subgroup G} {f f' : G → Matrix (Fin m) (Fin m) (Ql l)} (h : ∀ g ∈ H, f g = f' g)
    (hf : FramedDeformation.GenM H f) : FramedDeformation.GenM H f' := fun X hX => hf X (fun g hg => by rw [h g hg]; exact hX g hg)

theorem step_points_generic_away (I : PatchingInputRecord L n₀ mC l ι E) (k : Fin (I.Ks + 1)) (P : I.D.T) (hP : (l : Zb) ∉ P.1) :
    FramedDeformation.OneMod (AutomorphyLiftingStatement.loc I.D.F P.1) (PolarisedDeformation.maximalIdealExtension E (OE E)) I.D.R' ∧
      FramedDeformation.BothBlocksGeneric I.D.pol (AutomorphyLiftingStatement.loc I.D.F P.1) (fun h => (I.D.ρ (Sum.inl P) h).map (I.yk k)) := by
  obtain ⟨h1, h2, h3⟩ := I.top.oneMod_awayFromPrime P hP
  exact ⟨h1, genericMatrix_congr (fun g hg => by beta_reduce; rw [I.top.off P k hP g hg]) h2,
    fun hp => genericMatrix_congr (fun g hg => by beta_reduce; rw [I.top.off P k hP g hg]) (h3 hp)⟩

theorem unram (I : PatchingInputRecord L n₀ mC l ι E) (k k' : Fin (I.Ks + 1)) (w : FramedDeformation.FramedPlace I.D.F I.D.T)
    (hw : ∀ P : I.D.T, w = Sum.inl P → (l : Zb) ∉ P.1) : ∀ h ∈ FramedDeformation.dgp I.D.F I.D.T I.D.c w,
    (I.D.ρ w h).map (I.yk k) = (I.D.ρ w h).map (I.yk k') := by
  intro h hh
  rcases w with P | v
  · exact (I.top.off P k (hw P rfl) h hh).trans (I.top.off P k' (hw P rfl) h hh).symm
  · exact (I.top.real v k h hh).trans (I.top.real v k' h hh).symm


def StepDimEq : Prop := ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
  (I : PatchingInputRecord L n₀ mC l ι E) (r : ℕ) (b : I.Base r),
  (∀ v, PadicHodge.Ind ((@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b).j v) ((@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b).P v)) →
  (∀ v, PlaceGaloisData.PT (@WeightChangeBaseData.Gl I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) v =
      (@WeightChangeBaseData.eV I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b v).1.1 ∧
    PlaceGaloisData.b (@WeightChangeBaseData.Gl I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) v =
      (@WeightChangeBaseData.eV I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b v).2) →
  PeriodModule.stepDim l I.D (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) = I.D.dim I.dp
def PathEndCongruence : Prop := ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
  (I : PatchingInputRecord L n₀ mC l ι E) (c' : ℕ), 1 ≤ c' → c' ≤ I.c → ∀ (yS : OPt I.D.R₀),
  (∀ P : I.D.T, ∀ g ∈ AutomorphyLiftingStatement.loc I.D.F P.1,
    (I.D.ρ (Sum.inl P) g).map I.x₀ = ((I.D.ρ (Sum.inl P) g).map yS).map (algebraMap (OE E) I.Λ.R)) →
  (∀ P : I.D.T, ∀ g ∈ AutomorphyLiftingStatement.loc I.D.F P.1, (I.D.ρ (Sum.inl P) g).map yS = 1) →
  (∀ k z, I.yk k z - yS z ∈ spanAlgebraMapPow I.ϖ (I.c + 1) (OE E)) →
  ∀ {Rt : CompleteNoetherianLocalAlgebra E} (v : Rt.R →ₐ[OE E] I.Λ.R) (d₀ : OPt Rt),
  (∀ (C : CompleteNoetherianLocalAlgebra E) (s : I.Λ.R →ₐ[OE E] C.R), s.comp I.x₀ = (Algebra.ofId (OE E) C.R).comp yS →
    s.comp v = (Algebra.ofId (OE E) C.R).comp d₀) →
  ∀ z a', Ideal.Quotient.mk _ a' = I.j (v z) → d₀ z - I.a₀ a' ∈ spanAlgebraMapPow I.ϖ c' (OE E)
def StepEndsAreBasePoints : Prop := ChangeOfWeight.WeightChangeSteps.T.AllR fun I r b x T => letI := I.rk; ∀ (k : Fin I.Ks) (ε : Fin 2) Sv lam u,
  (∀ v δ, (T.S v k).IsB δ ↔ b.Pd.em v δ ∈ Sv) → PeriodModule.HasHodgeTateWeightsOfStep b.Pd (fun v => T.S v k) ε lam →
  b.Pd.Ord lam (fun v a => (T.S v k).twistedFrobeniusEigenvalue ε a ^ b.Pd.f v) (fun _ => 1) u →
  b.Pd.BaseAt (OPt.pt (x.yk (k + ε)) : I.D.R₀.R →+* _) Sv lam u
def StepUValuesGeneric : Prop := ChangeOfWeight.WeightChangeSteps.T.AllR fun I r b x T => letI := I.rk; ∀ (k : Fin I.Ks) (ε : Fin 2) lam u,
  PeriodModule.HasHodgeTateWeightsOfStep b.Pd (fun v => T.S v k) ε lam → b.Pd.Ord lam (fun v a => (T.S v k).twistedFrobeniusEigenvalue ε a ^ b.Pd.f v) (fun _ => 1) u →
  x.iw ∨ BaseGenericCharacter b lam u
end UnitaryCusps.StepRingEndpoints

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section

namespace ChangeOfWeight.WeightChangeSteps
theorem ringOf_of_aux (hS : ∀ (p : ℕ) [Fact p.Prime], PeriodModule.StepRingU p) (hD : UnitaryCusps.StepRingEndpoints.StepDimEq)
    (hV : UnitaryCusps.StepRingEndpoints.PathEndCongruence) (hBa : UnitaryCusps.StepRingEndpoints.StepEndsAreBasePoints) (hG : UnitaryCusps.StepRingEndpoints.StepUValuesGeneric) : T.RingOf := by
  intro L _ _ n₀ mC l _ ι E I r b e δ c₀ hc ε₀ T hA hR
  letI := I.rk
  haveI := hA.fd
  obtain ⟨M, hM, hSt⟩ := hS l E n₀ mC I.D _ _ b.Pd T.a T.β hA.pd
  refine ⟨M, hM, fun k l₀ Sv ν₀ dir a hW => ?_⟩
  obtain ⟨hanti, hw0, hw1, hB', hoff, hdvd, hstr, hkap, hbd⟩ := hW
  have hd1 : 1 ≤ T.d := by have := hR.dep.1; omega
  obtain ⟨u₀, hu0, hord0⟩ := PeriodModule.initial_uValues_integral l E n₀ mC _ _ _ b.Pd T.d (fun v => T.S v k) T.C ν₀ hA.pd hd1 (hR.rdy k) hw0
    hA.ex hA.ex0
  obtain ⟨yS, hyS1, hyS2, hyS3⟩ := I.top.nearS
  have hck := hA.ck
  simp only [chainNumbersOf] at hck
  have hkb : (k.val + 1) * I.b ≤ (I.Ks - 1 + 6) * I.b := Nat.mul_le_mul_right _ (by omega)
  have hcs : (chainNumbersOf I e δ c₀ hc ε₀).cs k = I.c - (k.val + 1) * I.b := rfl
  have hout := hSt b.eV r I.ϖ (I.ϖ ^ (I.c + 2)) ((chainNumbersOf I e δ c₀ hc ε₀).cs k) T.d (fun v => T.S v k) T.C u₀ ν₀ dir l₀
    (fun n => IsDominatedWeight (wtN ν₀ dir n)) (I.yk k.castSucc) (I.yk k.succ) yS I.top.ok I.top.polarization_condition I.top.unif
    (b.Gl.hk.trans b.Gl.hL.symm) (fun v => (b.Gl.hP v).trans (congrArg Subtype.val (hR.eV v).1))
    (fun v h _ => by rw [b.Gl.hρ v h, (hR.eV v).1, (hR.eV v).2]) hA.tU hA.ex hA.ex0 hR.dep.2
    (UnitaryCusps.StepRingEndpoints.pow_mem_spanAlgebraMapPow I.ϖ (by rw [hcs]; try omega)) (by rw [hcs]; try omega) hR.dep.1 (hR.rdy k) hw0 hw1
    (fun i v δ' h => hoff i _ (fun hm => h ((hB' v δ').2 hm))) (fun i hi v δ' b' => hdvd i hi _ _) hord0
    (fun n w h => h) (fun e' v γ hγ => hR.real v k e' γ hγ) (UnitaryCusps.StepRingEndpoints.unram I k.castSucc k.succ)
    (fun P hP => UnitaryCusps.StepRingEndpoints.step_points_generic_away I k.castSucc P hP)
    (fun z => UnitaryCusps.StepRingEndpoints.mem_spanAlgebraMapPow_of_le₂ (c := I.c + 1) (by rw [hcs]; try omega) (by have := neg_mem (hyS3 k.castSucc z); rwa [neg_sub] at this))
    (fun P h hh s t => by
      have e2 : (I.D.ρ (Sum.inl P.1) h - 1).map yS = 0 := by
        rw [Matrix.map_sub _ (map_sub yS), Matrix.map_one _ (map_zero yS) (map_one yS),
          hyS2 P.1 h ⟨hh.1, I.top.LF h hh.2⟩, sub_self]
      exact congrFun (congrFun e2 s) t)
    (UnitaryCusps.StepRingEndpoints.exists_atL I.D I.top.ok (by rw [I.top.hL]; infer_instance) I.top.LF)
  obtain ⟨Rt, ιR, σR, bR, J₁, dg, d₀, XP, nY, tY, cY, hσm, hσv, htY, hmon, hone, hbR, hOrd1, hp0, hp1, hpS, hdd,
    htan, hk1, hrtU, hrtExt, hrtT, hrefX, hcurve⟩ := hout
  obtain ⟨yR, hyR, hyR'⟩ := (hbR b.LocalRingAtRank.t0c).2
  have hx : b.xΛ.comp b.Z.f = I.x₀ := hR.x₀
  have htriv : ∀ P : I.D.PlacesAboveResidueChar₂, ∀ h ∈ AutomorphyLiftingStatement.loc I.D.L P.1.1, ∀ s t,
      (b.xΛ.comp b.Z.f) ((I.D.ρ (Sum.inl P.1) h - 1) s t) = 0 := by
    intro P h hh s t
    have hl : h ∈ AutomorphyLiftingStatement.loc I.D.F P.1.1 := ⟨hh.1, I.top.LF h hh.2⟩
    have e2 : (I.D.ρ (Sum.inl P.1) h - 1).map I.x₀ = 0 := by
      rw [Matrix.map_sub _ (map_sub I.x₀), Matrix.map_one _ (map_zero I.x₀) (map_one I.x₀), hyS1 P.1 h hl,
        hyS2 P.1 h hl, Matrix.map_one _ (map_zero _) (map_one _), sub_self]
    rw [hx]; exact congrFun (congrFun e2 s) t
  obtain ⟨vΛ, hvι, hvd⟩ := hrtT I.Λ (b.xΛ.comp b.Z.f) htriv
  let R : WeightChangeLocalGaloisData b := WeightChangeLocalGaloisData.mk Sv ⟨ν₀, fun ε => (hanti ε).1⟩ dir (Pi.single l₀ 1) (fun ε => (hanti ε).2) a Rt ιR σR
    bR J₁ dg d₀ XP nY tY cY yR vΛ
  have hPW : ∀ ε : Fin 2, PeriodModule.HasHodgeTateWeightsOfStep b.Pd (fun v => T.S v k) ε (R.lam ε).1 ∧
      b.Pd.Ord (R.lam ε).1 (fun v a => (T.S v k).twistedFrobeniusEigenvalue ε a ^ b.Pd.f v) (fun _ => 1) (R.uE ε) := by
    intro ε
    fin_cases ε
    · refine ⟨hw0, ?_⟩
      have : (fun t => ((dg 0 (bR t) : OE E) : Ql l)) = fun t => ((u₀ t : OE E) : Ql l) :=
        funext fun t => by rw [(hbR t).1]
      show b.Pd.Ord ν₀ _ _ (fun t => ((dg 0 (bR t) : OE E) : Ql l))
      rw [this]; exact hord0
    · exact ⟨hw1, hOrd1⟩
  refine ⟨R, rfl, ?_, rfl, hPW⟩
  refine ⟨?pt, hoff, hstr, hkap, ?bd, hσm, ?σv, htY, hmon, hone, hyR, ?uy, ?ne, ?tanK, hk1, hrtU, hrtExt,
    fun n y p β _ h1 h2 h3 h4 => hrefX n y p β h1 h2 h3 h4, hcurve, hvι,
    hV I _ (by rw [hcs]; try omega) (by rw [hcs]; try omega) yS hyS1 hyS2 hyS3 vΛ d₀
      (fun C s hs => hvd C s (by rw [hx]; exact hs)),
    fun ε => hBa I r b e δ c₀ hc ε₀ T hA hR k ε Sv _ _ hB' (hPW ε).1 (hPW ε).2,
    fun ε => hG I r b e δ c₀ hc ε₀ T hA hR k ε _ _ (hPW ε).1 (hPW ε).2⟩
  case pt =>
    intro e'; fin_cases e'
    · exact hp0.trans (congrArg I.yk (Fin.ext (by simp <;> omega)))
    · exact hp1.trans (congrArg I.yk (Fin.ext (by simp <;> omega)))
  case bd => intro e' ε i; fin_cases e'; exacts [(hbd ε i).1, (hbd ε i).2]
  case σv =>
    intro e' i; fin_cases e'
    · exact (hσv i).1.trans (by simp [WeightChangeLocalGaloisData.nE])
    · exact (hσv i).2
  case uy =>
    show bR _ = algebraMap _ _ (dg 0 (bR _)) * (1 + yR)
    rw [(hbR _).1]; exact hyR'
  case tanK =>
    intro s k' hk'; have := htan s k' hk'; rwa [hD I r b hA.pd.ind hR.eV] at this
  case ne =>
    intro e' t; fin_cases e'
    · show ((dg 0 (bR t) : OE E) : Ql l) ≠ 0
      rw [(hbR t).1]; exact fun h0 => hu0 t (Subtype.ext h0)
    · obtain ⟨y, hy, hy'⟩ := (hbR t).2
      show ((dg 1 (bR t) : OE E) : Ql l) ≠ 0
      have hm : dg 1 y ∈ maximalIdeal (OE E) := by
        by_contra hn
        have hu : IsUnit (dg 1 y) := by
          by_contra h; exact hn ((IsLocalRing.mem_maximalIdeal _).2 h)
        have h2 : IsUnit (algebraMap (OE E) Rt.R (dg 1 y) - y) := by
          by_contra h3
          have h4 := (maximalIdeal Rt.R).add_mem ((IsLocalRing.mem_maximalIdeal _).2 h3) hy
          rw [sub_add_cancel] at h4
          exact (IsLocalRing.mem_maximalIdeal _).1 h4 (hu.map _)
        have h5 := h2.map (dg 1)
        rw [map_sub, AlgHom.commutes] at h5
        simp at h5
      have h1 : (1 + dg 1 y : OE E) ≠ 0 := fun h0 => (maximalIdeal.isMaximal (OE E)).ne_top
        ((Ideal.eq_top_iff_one _).2 (by
          have : (1 : OE E) = -(dg 1 y) := eq_neg_of_add_eq_zero_left h0
          rw [this]; exact neg_mem hm))
      rw [hy', map_mul, map_add, map_one, AlgHom.commutes]
      exact fun h0 => mul_ne_zero (hu0 t) h1 (Subtype.ext h0)
end ChangeOfWeight.WeightChangeSteps

end
end
