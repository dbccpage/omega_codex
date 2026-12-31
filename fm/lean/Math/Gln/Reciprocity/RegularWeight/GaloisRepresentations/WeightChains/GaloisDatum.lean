import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.FacesArgument
import Gln.Reciprocity.RegularWeight.Families.Classicality.FreeModelExactness
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Dilation
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TransportToStratum
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.IdentityTheorem
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KonigLemma
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.CoefficientMaps
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.MatrixDivisibility
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.IntegralRounding
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.ApproximatePoints
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.GaloisDatum
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeepSubgroups
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalDataStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.BlockConjugation
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open PolarisedDeformation (PS)

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace ApproximatePointInterpolation
open Classicality
theorem exG_anti {V : Type} {m : ℕ} (v : V × Bool) : StrictAnti (exG (V := V) (m := m) (.inl ()) v) := by
  intro i i' h
  have : i.val < i'.val := h
  simp only [exG]
  split <;> omega
theorem nilpotent_mono_ideal {A Δ : Type} [CommRing A] [Monoid Δ] {I J : Ideal A} (h : I ≤ J) {M : ProfiniteCoefficientModule A Δ} (hM : IsTopologicallyNilpotentOn J M) : IsTopologicallyNilpotentOn I M :=
  fun i => let ⟨k, hk⟩ := hM i; ⟨k, le_trans (Submodule.smul_mono_left (Ideal.pow_right_mono h k)) hk⟩
def idH {R : ℕ → Type} [∀ n, CommRing (R n)] (T : ComplexTower₂ R) : T.Hom T where
  σ := id
  mono := monotone_id
  f n i := T.tr n (le_refl i)
  comm n i i' h j v := by
    show (T.tr n (le_refl i)).f j ((T.tr n h).f j v) = (T.tr n h).f j ((T.tr n (le_refl i')).f j v)
    rw [T.tr_id, T.tr_id]
theorem towerId_limitMap {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) (T : ComplexTower₂ R) (j : ℕ) (x : T.L U j) :
    (idH T).lm U j x = x := by
  have := (twLaw_holds R U).2.1 T (idH T) 1 (fun i => ⟨le_refl i, Eventually.of_forall fun n j v => by
    show hm (T.tr n (le_refl i)) j v = (1 : ∀ n, R n) n • hm (T.tr n (le_refl i)) j v
    rw [Pi.one_apply, one_smul]⟩) j x
  rw [this, one_smul]
theorem cone_bdd_and_nil {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
    [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (D : ℕ) (hFA : FinAll (Y := Y) 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D)
    (M₀ : ProfiniteCoefficientModule A P.Δ) (hn : IsTopologicallyNilpotentOn 𝒳.I M₀) (a : σ) (u : A) :
    ((𝒳.cy (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀).cone (𝒳.th a u)).Bdd U ∧ ∀ x : A, IsTopologicallyNilpotentOn (Ideal.span {x}) M₀ →
      ((𝒳.cy (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀).cone (𝒳.th a u)).Nil U (𝒳.al σ x) := by
  have bnd := (brF_holds A Γ 𝒢 σ Y U R 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).1 D hFA
  have c1 := (twOf_holds towerLongExactSequence_holds twLaw_holds A Γ 𝒢 σ Y U R 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D bnd).1 M₀ hn
  have coneC := (twLaw_holds _ U).2.2.2.2.1 (𝒳.cy (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀) (𝒳.th a u)
  exact ⟨coneC.1 c1.1, fun x hx => coneC.2.2.2.1 _ (c1.2.2.2.2.1 x hx)⟩
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}
theorem ip (hFib : T.FibreTowerFinite) (hF : F.Ok) (hZ : Z.Ok) (hB : ZigzagFinitenessBounds Z) (K : ℕ) :
    ∃ x : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n) → Ql l,
      (∀ᶠ n in (U : Filter ℕ), (∀ b, ‖x n b‖ ≤ 1) ∧ ‖x n 1 - 1‖ ≤ ‖(l : Ql l)‖ ^ K ∧
        ∀ b b', ‖x n (b + b') - (x n b + x n b')‖ ≤ ‖(l : Ql l)‖ ^ K ∧ ‖x n (b * b') - x n b * x n b'‖ ≤ ‖(l : Ql l)‖ ^ K) ∧
      ∀ b, ∀ᶠ n in (U : Filter ℕ), ‖x n (b n) - Z.ζ b‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have hg : CompleteLocalCoefficient (OE E) ((PowerSeries.constantCoeff : PowerSeries (OE E) →+* OE E) (PowerSeries.C F.ϖ)) := by
    rw [PowerSeries.constantCoeff_C]; exact InflationFiniteness.goodBase_of_coefficientRingConditions hF.coefficientConditions
  have ma := monoA_holds _ (OE E) _ _ _ _ _ Z.𝔟 PowerSeries.constantCoeff hg
  obtain ⟨M₀, hM₀⟩ := ma.1
  obtain ⟨j, hj⟩ := hZ.occ M₀ hM₀
  have diag := InflationFiniteness.diag_of locIw_holds ptsId_holds hF.coefficientConditions F.PG.Δ hF.kg.2 Z.𝔟 hZ.pts (F.PG.t (.inl ()))
    (exG (.inl ())) (hF.tg _) exG_anti
  have hI : Z.Pk₂.𝒟.I = Ideal.span {F.ϖ} := Z.Pk₂.hD.I.trans (Z.Pk₂.hE.I.trans Z.Pk₂.hC.I)
  have fib := hFib l E F.ϖ _ _ _ _ _ U _ Z.Pk₂.𝒟 F.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp _ _ _ Z.𝔟 M₀ (.inl ()) Z.h Z.u₀ hF.coefficientConditions hI
    hB.g0 hM₀ diag.1 diag.2
  have hmax : IsTopologicallyNilpotentOn (IsLocalRing.maximalIdeal (OE E)) M₀ := (ma.2.2.1 _ _ hM₀).1
  have hnil : IsTopologicallyNilpotentOn Z.Pk₂.𝒟.I M₀ := nilpotent_mono_ideal (by
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    exact (IsLocalRing.mem_maximalIdeal _).2 hF.coefficientConditions.irr.not_isUnit) hmax
  have cz := cone_bdd_and_nil Z.Pk₂.𝒟 F.PG _ hB.g0 M₀ hnil (.inl ()) (F.ϖ ^ Z.h * Z.u₀)
  let α : PS E 0 →+* ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n) :=
    (Z.Pk₂.𝒟.al _).comp (MvPowerSeries.constantCoeff : PS E 0 →+* OE E)
  have hα : ∀ c, α (MvPowerSeries.C c) = Z.Pk₂.𝒟.al _ c := fun c => by
    show Z.Pk₂.𝒟.al _ ((MvPowerSeries.constantCoeff : PS E 0 →+* OE E) (MvPowerSeries.C c)) = _
    rw [MvPowerSeries.constantCoeff_C]
  have hNil : ∀ x ∈ IsLocalRing.maximalIdeal (PS E 0), ComplexTower₂.Nil U ((Z.Pk₂.𝒟.cy (Y := GLLines L Rank.r) F.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀).cone
      (Z.Pk₂.𝒟.th (.inl ()) (F.ϖ ^ Z.h * Z.u₀))) (α x) := by
    intro x hx
    have hc : (MvPowerSeries.constantCoeff : PS E 0 →+* OE E) x ∈ IsLocalRing.maximalIdeal (OE E) :=
      (IsLocalRing.mem_maximalIdeal _).2 fun hu => (IsLocalRing.mem_maximalIdeal _).1 hx
        (MvPowerSeries.isUnit_iff_constantCoeff.2 hu)
    exact cz.2 _ ((nilpotent_mono_ideal (Ideal.span_le.2 (Set.singleton_subset_iff.2 hc)) hmax))
  have hFU : IsFiniteUpToPower α l (((Z.Pk₂.𝒟.cy (Y := GLLines L Rank.r) F.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀).cone
      (Z.Pk₂.𝒟.th (.inl ()) (F.ϖ ^ Z.h * Z.u₀))).L U j) := by
    obtain ⟨c, r, y, hy⟩ := fib.2.1 j
    refine ⟨c, r, y, fun x => ?_⟩
    obtain ⟨a, ha⟩ := hy x
    exact ⟨fun k => MvPowerSeries.C (a k), ha.trans (Finset.sum_congr rfl fun k _ => by rw [hα])⟩
  have hIPt : IsIntegralPoint₂ (α.comp MvPowerSeries.C) Z.ζ :=
    ⟨fun c => by rw [RingHom.comp_apply, hα]; exact hZ.con c, ⟨E, hF.fd, fun t => hZ.val t⟩⟩
  have hZero : ¬ ZeroAt (RingHom.ker Z.ζ) (LinearMap.range ((idH ((Z.Pk₂.𝒟.cy (Y := GLLines L Rank.r) F.PG IntegralDuality.InvariantDownwardFamily.all
      IntegralDuality.InvariantDownwardFamily.emp M₀).cone (Z.Pk₂.𝒟.th (.inl ()) (F.ϖ ^ Z.h * Z.u₀)))).lm U j)) := fun hz => hj fun x => by
    obtain ⟨b, hb, hbx⟩ := hz ⟨x, x, towerId_limitMap U _ j x⟩
    exact ⟨b, hb, congrArg Subtype.val hbx⟩
  obtain ⟨i, x, hx, hy⟩ := intPt_holds smallOnImageAnnihilator_holds l E 0 _ U α _ _ (idH _) j Z.ζ hF.fd cz.1 cz.1
    tendsto_id hNil hFU hIPt hZero K
  exact ⟨x, hx.mono fun n hn => hn.2, hy⟩
end
end ApproximatePointInterpolation
end FramedDeformation
end
end
section

namespace FramedDeformation
namespace ApproximateInternalPoints

theorem ipZ_holds (hFib : Classicality.T.FibreTowerFinite) : IpZ := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 K
  exact ApproximatePointInterpolation.ip hFib hF hZ hB K

end ApproximateInternalPoints
namespace PointApproximationStatements

theorem ptInt_holds (hFib : Classicality.T.FibreTowerFinite) (hI : ApproximateInternalPoints.FromIp) : PtInt := hI (ApproximateInternalPoints.ipZ_holds hFib)

end PointApproximationStatements
end FramedDeformation

end
section

theorem Classicality.boundaryPoint_of_fibreTowerFinite (hFib : Classicality.T.FibreTowerFinite) (hV : FramedDeformation.ValuesAtEllStatements.ValEll) (hP : WeightedShifting.SymmetricBoundaryPoint) : Classicality.BoundaryPointStatements.BdPt :=
  Classicality.boundaryPoint_of_integral_of_valuesAtEll (FramedDeformation.PointApproximationStatements.ptInt_holds hFib FramedDeformation.ApproximateInternalPoints.fromIp_holds) hV hP
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace LiftChainLocalSteps
variable {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ}

def StepsLoc (L' : Fld) {E : Cf l} {ι : Type} (P : ι → Ideal Zb) (Rp : CompleteNoetherianLocalAlgebra E) (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R)
    (c₁ Ks : ℕ) (yk : Fin (Ks + 1) → OPt Rp) (ν ν' : HodgeTateWeightFamily l) : Prop :=
  ∃ (c' : ℕ) (W : Type) (_ : Fintype W) (Pw : W → ι × Bool) (jw : W → Qb →+* Ql l) (H : W → Subgroup (PadicHodge.Γ l))
    (C : W → Fin n₀ → PadicHodge.LRep l mC) (S : W → Fin Ks → SemistableCompatibility.WeightChangeStepData l n₀ mC) (cw : G),
    cw ∈ Gal (kp L') ∧ cw ∉ Gal L' ∧
    (∀ w, PadicHodge.Ind (jw w) (if (Pw w).2 then P (Pw w).1 else cw • P (Pw w).1) ∧
      PadicHodge.localGaloisComap (jw w) L' (if (Pw w).2 then P (Pw w).1 else cw • P (Pw w).1) ≤ H w ∧
      SemistableCompatibility.LocalWeightChangeData (H w) (C w) c' Ks (S w)) ∧ ‖(l : Ql l)‖ ^ c' ≤ ‖(l : Ql l)‖ ^ 2 * ‖(l : Ql l)‖ ^ c₁ ∧
    (∀ (i : ι) (s : Bool), ∃! w, Pw w = (i, s)) ∧
    (∀ w, ∃ β : GL (Fin (n₀ * mC)) (OE E), ∀ (k : Fin Ks) (e : Fin 2), ∀ γ ∈ H w ⊓
        PadicHodge.localGaloisComap (jw w) L' (if (Pw w).2 then P (Pw w).1 else cw • P (Pw w).1),
      (if (Pw w).2 then ((ρ (Pw w).1 (PadicHodge.res (jw w) γ)).map (if e = 0 then yk k.castSucc else yk k.succ)).toBlocks₁₁
      else ((ρ (Pw w).1 (cw⁻¹ * PadicHodge.res (jw w) γ * cw)).map
        (if e = 0 then yk k.castSucc else yk k.succ)).toBlocks₂₂).map ((↑) : OE E → Ql l) * β.val.map ((↑) : OE E → Ql l) =
        β.val.map ((↑) : OE E → Ql l) * ((S w k).pt (C w) (if e = 0 then 0 else 1) γ).val) ∧
    (∀ w, PeriodModule.Big (H w ⊓ PadicHodge.localGaloisComap (jw w) L' (if (Pw w).2 then P (Pw w).1 else cw • P (Pw w).1)) E ∧ (∀ (k : Fin Ks) a, (S w k).bθ a ∈ E) ∧
      ∀ (k : Fin Ks) i, (S w k).β i ∈ E) ∧
    (∃ d : ℕ, ‖(l : Ql l)‖ ^ d ≤ ‖(l : Ql l)‖ ^ 2 * ‖(l : Ql l)‖ ^ c₁ ∧
      ∀ w (k : Fin Ks), PeriodModule.StepCongruentAtDepth (S w k) (C w) (PadicHodge.localGaloisComap (jw w) L' (if (Pw w).2 then P (Pw w).1 else cw • P (Pw w).1)) E d) ∧
    (∀ w δ, (∀ k : Fin Ks, k.val = 0 → Finset.univ.val.map ((S w k).wt 0 δ) = ν' ((δ : Ql l →+* Ql l).comp (jw w))) ∧
      (∀ k : Fin Ks, k.val + 1 = Ks → Finset.univ.val.map ((S w k).wt 1 δ) = ν ((δ : Ql l →+* Ql l).comp (jw w))) ∧
      ∀ (k k' : Fin Ks), k'.val = k.val + 1 → Finset.univ.val.map ((S w k').wt 0 δ) = Finset.univ.val.map ((S w k).wt 1 δ)) ∧
    ∀ (T : Type) [Fintype T] (v : T → W) (γ : T → G) (P₀ : Ideal Zb) (N : Fld), FiniteDimensional ℚ N →
      P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ t, (if (Pw (v t)).2 then P (Pw (v t)).1 else cw • P (Pw (v t)).1) = γ t • P₀) →
      ∃ g ∈ Dec P₀ ⊓ Gal N, (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧
        (∀ t, (if (Pw (v t)).2 then γ t * g * (γ t)⁻¹ else cw⁻¹ * (γ t * g * (γ t)⁻¹) * cw) ∈
          AutomorphyLiftingStatement.loc L' (P (Pw (v t)).1)) ∧
        ∀ t (k : Fin (Ks + 1)), ∃ lam : Fin (n₀ * mC) → Ql l,
          ((if (Pw (v t)).2 then ((ρ (Pw (v t)).1 (γ t * g * (γ t)⁻¹)).map (yk k)).toBlocks₁₁
              else ((ρ (Pw (v t)).1 (cw⁻¹ * (γ t * g * (γ t)⁻¹) * cw)).map (yk k)).toBlocks₂₂).map ((↑) : OE E → Ql l)).charpoly = ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
          (∀ a b (e : ℤ), |e| ≤ 2 * (n₀ * mC) + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
          ∀ a t' x, ((if (Pw (v t')).2 then ((ρ (Pw (v t')).1 (γ t' * g * (γ t')⁻¹)).map (yk k)).toBlocks₁₁
              else ((ρ (Pw (v t')).1 (cw⁻¹ * (γ t' * g * (γ t')⁻¹) * cw)).map (yk k)).toBlocks₂₂).map ((↑) : OE E → Ql l)).charpoly.IsRoot x →
            lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l))

def FamilyJoiningPoints {E : Cf l} {ι : Type} {m : ℕ} (Rp : CompleteNoetherianLocalAlgebra E) (ρ : ι → G → BlockMatrix₃ m Rp.R) (H : ι → Subgroup G) (J : Ideal Rp.R)
    (c₁ : ℕ) (y y' : OPt Rp) : Prop :=
  ∃ (B : CompleteNoetherianLocalAlgebra E) (φ : Rp.R →ₐ[OE E] B.R) (b b' : OPt B), IsDomain B.R ∧ J ≤ RingHom.ker φ ∧
    (∀ i, ∀ g ∈ H i, ∀ s t, ((ρ i g).map φ - 1) s t ∈ Ideal.span {(l : B.R) ^ c₁}) ∧ b.comp φ = y ∧ b'.comp φ = y'

def LocalDataAtCoefficientField (L' : Fld) (a : G → Ql l) (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (𝒞 : LocalRepCondition l (n₀ * mC)) (ν ν' : HodgeTateWeightFamily l)
    (Ks c₁ : ℕ) (Nf : Fld) (E : Cf l) : Prop :=
    ∀ (ι : Type) [Fintype ι] (P : ι → Ideal Zb) (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
      (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp),
      (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ⊓ Gal Nf) →
      (∀ i j, Same (kp L') (P i) (P j) → i = j) →
      (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') →
      (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) rE r → AgreesOn₂ (Gal (kp L')) rE' r' →
      IsLoc False L' a₀ rE' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ →
      (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀ = rE' g ∧ (ρ i g).map y₁ = rE g) →
      ∃ (J : Ideal Rp.R) (yk : Fin (Ks + 1) → OPt Rp) (dp : ℕ),
        (∀ y : Pt Rp, y ∈ V Rp J ↔ ∀ i, 𝒞.up2 L' (P i) fun g => (ρ i g).map y) ∧
        dp = Nat.card (Omg (n₀ * mC) False) * Fintype.card ι +
          ∑ i, 2 * (PerfectRingCohomology.deg l L' (P i) * (n₀ * mC * (n₀ * mC - 1) / 2)) ∧
        TanLe J dp y₀ ∧ (∀ k, TanLe J dp (yk k)) ∧
        FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ y₀ (yk 0) ∧
        FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ (yk (Fin.last Ks)) y₁ ∧
        StepsLoc L' P Rp ρ c₁ Ks yk ν ν' ∧
        ∀ k i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s t, ((ρ i g).map (yk k) - 1) s t ∈ Ideal.span {(l : OE E) ^ c₁}

def LocalDataAtFinalField₂ (L : Fld) (a : G → Ql l) (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (𝒞 : LocalRepCondition l (n₀ * mC)) (ν ν' : HodgeTateWeightFamily l)
    (Ks c₁ : ℕ) (Nf : Fld) : Prop :=
  ∀ L' : Fld, FieldTower₃ L L' → Fd L' →
    ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (ι : Type) [Fintype ι] (P : ι → Ideal Zb) (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
      (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp),
      (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ⊓ Gal Nf) →
      (∀ i j, Same (kp L') (P i) (P j) → i = j) →
      (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') →
      (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) rE r → AgreesOn₂ (Gal (kp L')) rE' r' →
      IsLoc False L' a₀ rE' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ →
      (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀ = rE' g ∧ (ρ i g).map y₁ = rE g) →
      ∃ (J : Ideal Rp.R) (yk : Fin (Ks + 1) → OPt Rp) (dp : ℕ),
        (∀ y : Pt Rp, y ∈ V Rp J ↔ ∀ i, 𝒞.up2 L' (P i) fun g => (ρ i g).map y) ∧
        dp = Nat.card (Omg (n₀ * mC) False) * Fintype.card ι +
          ∑ i, 2 * (PerfectRingCohomology.deg l L' (P i) * (n₀ * mC * (n₀ * mC - 1) / 2)) ∧
        TanLe J dp y₀ ∧ (∀ k, TanLe J dp (yk k)) ∧
        FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ y₀ (yk 0) ∧
        FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ (yk (Fin.last Ks)) y₁ ∧
        StepsLoc L' P Rp ρ c₁ Ks yk ν ν' ∧
        ∀ k i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s t, ((ρ i g).map (yk k) - 1) s t ∈ Ideal.span {(l : OE E) ^ c₁}

theorem exists_localDataAtCoefficientField {L : Fld} {a : G → Ql l} {r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)} {𝒞 : LocalRepCondition l (n₀ * mC)} {ν ν' : HodgeTateWeightFamily l}
    {Ks c₁ : ℕ} {Nf L' : Fld} (h : LocalDataAtFinalField₂ L a r r' 𝒞 ν ν' Ks c₁ Nf) (h1 : FieldTower₃ L L') (h2 : Fd L') :
    ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
      LocalDataAtCoefficientField L' a r r' 𝒞 ν ν' Ks c₁ Nf E :=
  h L' h1 h2

def HodgeTateGaloisInvariant (L : Fld) (ν : HodgeTateWeightFamily l) : Prop := ∀ (j : Qb →+* Ql l) (g : G), g ∈ Gal L → ν (j.comp (g : Qb →+* Qb)) = ν j

def Blk (L : Fld) (r : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R S : Rep (n₀ * mC) (Ol l)) : Prop :=
  ∀ g ∈ Gal L, (r g).toBlocks₁₁ = (gen R g).val ∧ (r g).toBlocks₂₂ = (gen S g).val

namespace T
def LocalDataOverEll : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l) (𝒞 : LocalRepCondition l (n₀ * mC)),
  Pair False L B a r r' → Ext L r R → Ext L r' R' → IsRep (Gal L) R → 𝒞.Inv → 𝒞.Tr → 𝒞.Cut →
  SemistableCompatibility.WeightChangeHypothesisAtL L R' R ν' ν 𝒞 → HodgeTateGaloisInvariant L ν → HodgeTateGaloisInvariant L ν' →
  ∃ Ks : ℕ, ∀ c₁ : ℕ, ∃ Nf : Fld, FiniteDimensional ℚ Nf ∧ LocalDataAtFinalField₂ L a r r' 𝒞 ν ν' Ks c₁ Nf
def UnrFd : Prop := ∀ L : Fld, Fd L → ∃ (_ : NumberField L) (_ : IsCMField L), UnitaryLift.Unr L
end T
end LiftChainLocalSteps
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace LiftChainLocalSteps
open CoeffFieldChoiceStatements
variable {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ}

structure FieldChoiceData (L : Fld) (B : Finset ℕ) (a : G → Ql l) (R R' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (𝒞 : LocalRepCondition l (n₀ * mC))
    (ν ν' : HodgeTateWeightFamily l) (Ks : ℕ) (ρ₀ : ℝ → ℝ) (Y Z L' M : Fld) {u : ℕ} (h : Fin u → G) (δ : ℝ) (x : Ql l) (a₀ s c₀ N₀' c₁ N₀ : ℕ)
    (E₀ : Cf l) (σ₀ : G) (Np No : Fld) (Eo : Cf l) (T : Finset (Ideal Zb))
    (cc : InfinitePlace (kp L') → Gal (kp L')) : Prop where
  cb : (Ks + 7) * (24 * s + 18 * a₀) + 4 ≤ c₀
  cN : c₀ + 1 ≤ N₀'
  bN : 6 * (24 * s + 18 * a₀) + 6 ≤ N₀'
  rad : ‖x‖ ^ (c₀ - (Ks + 3) * (24 * s + 18 * a₀)) ≤ ρ₀ δ
  mu : DeRhamReciprocity.ContainsTwoPRootsOfUnity l L'
  k1 : ∃ k₁ : Fld, k₁ ≤ kp L' ∧ (n₀ * mC) ^ 2 + 14 ≤ Module.finrank ℚ k₁ ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₁
  twr : FieldTower₃ L L'
  fd : Fd L'
  disj : LinearlyDisjointFromGalois (kp L) (kp L') Y
  locZ : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z ⊓ Gal Np ⊓ Gal No
  fdM : FiniteDimensional ℚ M
  locM : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal M
  inertiaMem : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal (kp L'), g ∈ Gal M
  hinf : ∀ i, h i ∈ CyclotomicTowerGroup l L'
  upos : 0 < u
  del : δ = ‖x‖ ^ a₀
  spanR : Submodule.span (Ql l) ((fun g => (R g).toBlocks₁₁) '' CyclotomicTowerGroup l L') = ⊤
  spanR' : Submodule.span (Ql l) ((fun g => (R' g).toBlocks₁₁) '' CyclotomicTowerGroup l L') = ⊤
  xne : x ≠ 0
  xlt : ‖x‖ < 1
  near : ∀ g ∈ Gal (kp L), ∀ i j, ‖R g i j - R' g i j‖ ≤ ‖x‖ ^ 2
  two : ‖x‖ ^ s ≤ ‖(2 : Ql l)‖
  cl : ‖(l : Ql l)‖ ^ c₁ ≤ ‖x‖ ^ (c₀ + 2)
  galM : GalOver (kp L') M
  LM : L' ≤ M
  fdE : FiniteDimensional ℚ_[l] E₀
  xE : x ∈ E₀
  small : ∀ g ∈ Gal M, ∀ i j, ‖(R g - 1) i j‖ ≤ ‖x‖ ^ N₀' ∧
    ‖(R' g - 1) i j‖ ≤ ‖x‖ ^ N₀'
  sig : σ₀ ∈ Gal L'
  comm : ∀ g ∈ Gal L', σ₀ * g * σ₀⁻¹ * g⁻¹ ∈ Gal M
  disc : ∀ i, ∀ g ∈ Gal M, ‖x‖ ^ a₀ ≤ ‖(R' (h i * g)).toBlocks₁₁.charpoly.discr‖
  path : GtSt.DeformationPathOverField False L' M a R R' x a₀ N₀' N₀ E₀ h σ₀
  finiteDimensionalRat : FiniteDimensional ℚ Np
  holds_at_field : LocalDataAtFinalField₂ L a R R' 𝒞 ν ν' Ks c₁ Np
  fdNo : FiniteDimensional ℚ No
  finiteDimensionalPadic : FiniteDimensional ℚ_[l] Eo
  off : GtSt.OffC False L B a R R' x c₁ No Eo
  reps : GreenbergWilesCohomology.Reps (kp L') T
  ne : T.Nonempty
  max : ∀ P ∈ T, P.IsMaximal
  out : ∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out (kp L') T P ↔ Off B P)
  split : ∀ P ∈ T, AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L'
  conj : ∀ v, WeilDeligneTheory.IsConjAt (kp L') v (cc v)
  tr : TR (kp L')
  cm : CM (kp L') L'
  card_infinitePlace₂ : Nat.card (InfinitePlace (kp L')) = Module.finrank ℚ (kp L')


namespace T
def FieldsAndDepthConstants : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (R R' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (𝒞 : LocalRepCondition l (n₀ * mC)) (ν ν' : HodgeTateWeightFamily l) (Ks : ℕ) (ρ₀ : ℝ → ℝ) (Y Z : Fld),
  Pair False L B a R R' → InertiallyConjugateAwayFromEll L B R R' → FiniteDimensional ℚ Y → GalOver (kp L) Y → FiniteDimensional ℚ Z →
  DeRhamReciprocity.ContainsTwoPRootsOfUnity l L → (∀ x : ℝ, 0 < x → 0 < ρ₀ x) →
  (∃ k₁ : Fld, k₁ ≤ kp L ∧ (n₀ * mC) ^ 2 + 14 ≤ Module.finrank ℚ k₁ ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₁) →
  (∀ c₁ : ℕ, ∃ Nf : Fld, FiniteDimensional ℚ Nf ∧ LocalDataAtFinalField₂ L a R R' 𝒞 ν ν' Ks c₁ Nf) →
  ∃ (L' M : Fld) (u : ℕ) (h : Fin u → G) (δ : ℝ) (x : Ql l) (a₀ s c₀ N₀' c₁ N₀ : ℕ) (E₀ : Cf l) (σ₀ : G)
    (Np No : Fld) (Eo : Cf l) (T : Finset (Ideal Zb)) (cc : InfinitePlace (kp L') → Gal (kp L')),
    FieldChoiceData L B a R R' 𝒞 ν ν' Ks ρ₀ Y Z L' M h δ x a₀ s c₀ N₀' c₁ N₀ E₀ σ₀ Np No Eo T cc
def GlobalDataPointsExist : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (R R' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (𝒞 : LocalRepCondition l (n₀ * mC)) (ν ν' : HodgeTateWeightFamily l) (Ks : ℕ) (ρ₀ : ℝ → ℝ) (Y Z L' M : Fld) (u : ℕ)
  (h : Fin u → G) (δ : ℝ) (x : Ql l) (a₀ s c₀ N₀' c₁ N₀ : ℕ) (E₀ : Cf l) (σ₀ : G) (Np No : Fld) (Eo : Cf l)
  (T : Finset (Ideal Zb)) (cc : InfinitePlace (kp L') → Gal (kp L')) (E : Cf l) (a' : G → OE E) (r r' : G → BlockMatrix₃ (n₀ * mC) (OE E)),
  FramedDeformation.T.LocEx → GtSt.GoodDecompositionGroups → Pair False L B a R R' → 𝒞.Inv →
  FieldChoiceData L B a R R' 𝒞 ν ν' Ks ρ₀ Y Z L' M h δ x a₀ s c₀ N₀' c₁ N₀ E₀ σ₀ Np No Eo T cc →
  FiniteDimensional ℚ_[l] E → (∀ g ∈ Gal (kp L'), (a' g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) r R →
  AgreesOn₂ (Gal (kp L')) r' R' →
  (∀ i, ∃ t : Fin (n₀ * mC) → OE E, Function.Injective t ∧
      (r' (h i)).toBlocks₁₁.charpoly = ∏ k, (Polynomial.X - Polynomial.C (t k))) →
  LocalDataAtCoefficientField L' a R R' 𝒞 ν ν' Ks c₁ Np E →
  ∃ (D : GlobalLiftingData l E (n₀ * mC)) (y₀ y₁ : OPt D.R₀) (yk : Fin (Ks + 1) → OPt D.R₀) (Rp : CompleteNoetherianLocalAlgebra E)
    (ρp : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ (n₀ * mC) Rp.R) (f : Rp.R →ₐ[OE E] D.R₀.R) (Jp : Ideal Rp.R) (dp : ℕ),
    ¬ D.pol ∧ D.F = kp L' ∧ D.L = L' ∧ D.T = T ∧ D.a = a' ∧ D.R' = r' ∧ D.Ok ∧
    IsIntegralLift D.pol D.L D.a D.R' (Gal D.F) r ∧ UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) r ∧
    (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) ∧
    (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔
      ∀ P : D.T, (l : Zb) ∈ P.1 → 𝒞.up2 L' P.1 fun g => (D.ρ (Sum.inl P) g).map y) ∧
    (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map y₀ = D.R' g ∧ (D.ρ v g).map y₁ = r g) ∧
    (∀ k v, (∀ P : D.T, v = Sum.inl P → (l : Zb) ∉ P.1) → ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map (yk k) = D.R' g) ∧
    D.AtL Rp ρp f ∧ D.J = Jp.map f ∧
    dp = Nat.card (Omg (n₀ * mC) False) * Nat.card D.PlacesAboveResidueChar₂ + ∑ P : D.PlacesAboveResidueChar₂, 2 * (PerfectRingCohomology.deg l L' P.1.1 * (n₀ * mC * (n₀ * mC - 1) / 2)) ∧
    TanLe Jp dp (y₀.comp f) ∧ (∀ k, TanLe Jp dp ((yk k).comp f)) ∧
    FamilyJoiningPoints Rp ρp (fun P => AutomorphyLiftingStatement.loc D.L P.1.1) Jp c₁ (y₀.comp f) ((yk 0).comp f) ∧
    FamilyJoiningPoints Rp ρp (fun P => AutomorphyLiftingStatement.loc D.L P.1.1) Jp c₁ ((yk (Fin.last Ks)).comp f) (y₁.comp f) ∧
    StepsLoc L' (fun P : D.PlacesAboveResidueChar₂ => P.1.1) Rp ρp c₁ Ks (fun k => (yk k).comp f) ν ν' ∧
    ∀ k (P : D.PlacesAboveResidueChar₂), ∀ g ∈ AutomorphyLiftingStatement.loc D.L P.1.1, ∀ s t, ((D.ρ (Sum.inl P.1) g).map (yk k) - 1) s t ∈ Ideal.span {(l : OE E) ^ c₁}

def ChainY : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (ϖ x : OE E) (c N dp : ℕ)
  (r : G → BlockMatrix₃ m (OE E)) (A Λ : CompleteNoetherianLocalAlgebra E) (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A)
  (rt : G → BlockMatrix₃ m Λ.R) (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y₀ y₁ : OPt D.R₀) (Rp : CompleteNoetherianLocalAlgebra E) ρ f (Jp : Ideal Rp.R),
  D.Ok → Unif ϖ → 0 < c → x ≠ 0 → ϖ ^ c * x ∣ ϖ ^ N → IsDisc A t → a₀ t = x → a₁ t = 0 →
  FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt → (∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, rt g = 1) →
  (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g ∧ (D.ρ v g).map y₁ = r g) →
  (∀ v, (∀ P : D.T, v = Sum.inl P → (l : Zb) ∉ P.1) → ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map y₀ = D.R' g) →
  D.AtL Rp ρ f → D.J = Jp.map f → TanLe Jp dp (y₀.comp f) →
  (∃ (B : CompleteNoetherianLocalAlgebra E) (φ : Rp.R →ₐ[OE E] B.R) (b b' : OPt B), IsDomain B.R ∧ Jp ≤ RingHom.ker φ ∧
    (∀ P, OneMod (AutomorphyLiftingStatement.loc D.L P.1.1) (spanAlgebraMapPow ϖ c B.R) fun g => (ρ P g).map φ) ∧
    b.comp φ = y₀.comp f ∧ b'.comp φ = y₁.comp f) →
  (∀ P : D.T, (l : Zb) ∉ P.1 → BothBlocksGeneric D.pol (AutomorphyLiftingStatement.loc D.F P.1) D.R' ∧
    ∃ σ : G → BlockMatrix₃ m A.R, IsContinuousLift D.pol D.L D.a D.R' (AutomorphyLiftingStatement.loc D.F P.1) A σ ∧
      OneMod (AutomorphyLiftingStatement.loc D.F P.1) (Ideal.span {algebraMap _ A.R (ϖ ^ c * x)}) σ ∧
      (∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, (σ g).map a₁ = D.R' g) ∧
      BothBlocksGeneric D.pol (AutomorphyLiftingStatement.loc D.F P.1) (fun g => (σ g).map a₀) ∧ ∀ g ∈ Ine P.1 ⊓ Gal D.F, (σ g).map a₀ = r g) →
  TanLe D.J (D.dim dp) y₀ ∧ Chain ϖ c N D.J (D.dim dp) (j.comp x₀) (y₀, a₀) (y₁, a₁)

def LinkOverEll : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (ϖ : OE E) (c N dp c₁ : ℕ)
  (r : G → BlockMatrix₃ m (OE E)) (A Λ : CompleteNoetherianLocalAlgebra E) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A) (rt : G → BlockMatrix₃ m Λ.R)
  (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y y' : OPt D.R₀) (Rp : CompleteNoetherianLocalAlgebra E) ρ f (Jp : Ideal Rp.R),
  D.Ok → Unif ϖ → c ≤ N → ‖(l : Ql l)‖ ^ c₁ ≤ ‖(ϖ : Ql l)‖ ^ c → FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt →
  (∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, rt g = 1) → (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g) →
  (∀ v, (∀ P : D.T, v = Sum.inl P → (l : Zb) ∉ P.1) → ∀ g ∈ dgp D.F D.T D.c v,
    (D.ρ v g).map y = D.R' g ∧ (D.ρ v g).map y' = D.R' g) →
  (∀ P : D.T, (l : Zb) ∉ P.1 → OneMod (AutomorphyLiftingStatement.loc D.F P.1) (maximalIdealExtension E (OE E)) D.R' ∧ BothBlocksGeneric D.pol (AutomorphyLiftingStatement.loc D.F P.1) D.R') →
  D.AtL Rp ρ f → D.J = Jp.map f → TanLe Jp dp (y.comp f) →
  FamilyJoiningPoints Rp ρ (fun P => AutomorphyLiftingStatement.loc D.L P.1.1) Jp c₁ (y.comp f) (y'.comp f) →
  TanLe D.J (D.dim dp) y ∧ Link ϖ c N D.J (j.comp x₀) (y, a₀) (y', a₀)
def PointNearStepPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (B : Finset ℕ) (M : Fld) (ϖ : OE E)
  (d c₁ : ℕ) (Λ : CompleteNoetherianLocalAlgebra E) (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (rt : G → BlockMatrix₃ m Λ.R) (Ks : ℕ) (yk : Fin (Ks + 1) → OPt D.R₀),
  D.Ok → ¬ D.pol → 0 < d → Unif ϖ → (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) →
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc D.F P ≤ Gal M) →
  (∀ g ∈ Gal M, ∀ s t, ‖(((D.R' g - 1) s t : OE E) : Ql l)‖ ≤ ‖((ϖ : OE E) : Ql l)‖ ^ d) →
  (∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, rt g = 1) → (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g) →
  (∀ k v, (∀ P : D.T, v = Sum.inl P → (l : Zb) ∉ P.1) → ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map (yk k) = D.R' g) →
  (∀ k (P : D.PlacesAboveResidueChar₂), ∀ g ∈ AutomorphyLiftingStatement.loc D.L P.1.1, ∀ s t,
    ((D.ρ (Sum.inl P.1) g).map (yk k) - 1) s t ∈ Ideal.span {(l : OE E) ^ c₁}) →
  ‖(l : Ql l)‖ ^ c₁ ≤ ‖((ϖ : OE E) : Ql l)‖ ^ d →
  ∃ yS : OPt D.R₀, (∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1,
      (D.ρ (Sum.inl P) g).map x₀ = ((D.ρ (Sum.inl P) g).map yS).map (algebraMap (OE E) Λ.R)) ∧
    (∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, (D.ρ (Sum.inl P) g).map yS = 1) ∧
    ∀ k x, yk k x - yS x ∈ spanAlgebraMapPow ϖ d (OE E)
def TaylorWilesPrimesInjective : Prop := ∀ (p N : ℕ) (F L : Fld) (Λ ω : Type) [CommRing Λ] [Fintype ω] [DecidableEq ω]
  (a : G → Matrix ω ω Λ) (ε : G → Λ) (T : Finset (Ideal Zb)) (c : InfinitePlace F → Gal F) (u k : ℕ)
  (h : Fin u → G) (e : Fin u → Fin k → ω → Λ) (β : Λ) (σ₀ : G) (M : Fld) (K : ℕ → Fld) (q₀ : ℕ) (bad : Finset ℕ),
  IsUnramifiedTorsionGaloisModule p N F a ε T c → PolarisedDeformation.CM F L → FiniteDimensional ℚ M → GalOver F M → L ≤ M →
  (∀ g ∈ Gal M, a g = 1) → (∀ n, FiniteDimensional ℚ (K n)) →
  (∀ n, ∀ g ∈ Gal L, ∀ g' ∈ Gal L, g * g' * g⁻¹ * g'⁻¹ ∈ Gal (K n)) →
  (∀ i, h i ∈ Gal L ∧ ∀ n, h i ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ n))) → 0 < u →
  (∀ w : ω → Λ, β • w ∈ Submodule.span Λ {x | ∃ g ∈ Gal F, ∃ i b, x = a g *ᵥ e i b}) →
  σ₀ ∈ Gal L → (∀ g ∈ Gal L, σ₀ * g * σ₀⁻¹ * g⁻¹ ∈ Gal M) → a σ₀ = 1 → ε σ₀ - 1 ∣ β →
  ∃ (q : ℕ) (ι : Fin q → Fin u) (Q : ℕ → TaylorWilesPrimes q), q₀ ≤ q ∧ ∀ n, Function.Injective (Q n).φ ∧
    (Q n).Ok p (N + n) F L T ∧ (∀ i, Dec ((Q n).P i) ≤ Gal L ∧ (h (ι i))⁻¹ * (Q n).φ i ∈ Gal M ⊓ Gal (K n) ∧
      ∀ p' ∈ bad, p'.Prime → (p' : Zb) ∉ (Q n).P i) ∧
    DualKill F a ε T (Q n) (fun i => e (ι i)) ((2 * β) ^ 3)
def TaylorWilesDataForChain : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (L' M : Fld) (R' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (u : ℕ)
  (h : Fin u → G) (δ : ℝ) (E : Cf l) (D : GlobalLiftingData l E (n₀ * mC)) (rE : G → BlockMatrix₃ (n₀ * mC) (OE E)) (ϖ : OE E)
  (b c N N₀ dp : ℕ) (A Λ : CompleteNoetherianLocalAlgebra E) (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A)
  (rt : G → BlockMatrix₃ (n₀ * mC) Λ.R) (ε : G → Λ.R) (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y₀ y₁ : OPt D.R₀) (β : Λ.R) (σ₀ : G)
  (𝒞 : LocalRepCondition l (n₀ * mC)) (Ks : ℕ) (yk : Fin (Ks + 1) → OPt D.R₀) (ν ν' : HodgeTateWeightFamily l) (q₀ : ℕ) (bad : Finset ℕ),
  ChangeOfWeight.WeightChangeGaloisSetting L' M R' h δ D rE ϖ b c N N₀ dp A Λ t j a₀ a₁ rt ε x₀ y₀ y₁ β σ₀ 𝒞 Ks yk ν ν' → CM D.F D.L → 0 < u →
  (∀ i, h i ∈ CyclotomicTowerGroup l L') →
  ∀ (h' : Fin u → G) (K : ℕ → Fld), (∀ i, h' i ∈ CyclotomicTowerGroup l L' ∧ (h i)⁻¹ * h' i ∈ Gal M) →
    (∀ n, FiniteDimensional ℚ (K n)) → (∀ n, ∀ g ∈ Gal L', ∀ g' ∈ Gal L', g * g' * g⁻¹ * g'⁻¹ ∈ Gal (K n)) →
  ∃ (q : ℕ) (ι : Fin q → Fin u) (Q : ℕ → TaylorWilesPrimes q), q₀ ≤ q ∧ ∀ n, Function.Injective (Q n).φ ∧ (Q n).Ok l (N₀ + n) D.F D.L D.T ∧
    DualKill D.F (adW D.pol rt) ε D.T (Q n) (fun i => eW D.pol (fun _ : Fin 1 => 1) rt ((Q n).φ i)) ((2 * β) ^ 3) ∧
    ∀ i, Dec ((Q n).P i) ≤ Gal L' ∧ (h' (ι i))⁻¹ * (Q n).φ i ∈ Gal M ⊓ Gal (K n) ∧
      δ ≤ ‖(R' ((Q n).φ i)).toBlocks₁₁.charpoly.discr‖ ∧ ∀ p' ∈ bad, p'.Prime → (p' : Zb) ∉ (Q n).P i
end T
end LiftChainLocalSteps
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwA1
variable {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ}

theorem cm_normal {F L : Fld} (hC : CM F L) {g h : G} (hg : g ∈ Gal F) (hh : h ∈ Gal L) :
    g * h * g⁻¹ ∈ Gal L := by
  have hLF : Gal L ≤ Gal F := Gal_anti hC.le
  by_cases hgL : g ∈ Gal L
  · exact (Gal L).mul_mem ((Gal L).mul_mem hgL hh) ((Gal L).inv_mem hgL)
  · have h1 : g * h ∉ Gal L := fun h2 => hgL (by simpa using (Gal L).mul_mem h2 ((Gal L).inv_mem hh))
    have h2 : g⁻¹ ∉ Gal L := fun h3 => hgL (by simpa using (Gal L).inv_mem h3)
    exact hC.two _ ((Gal F).mul_mem hg (hLF hh)) _ ((Gal F).inv_mem hg) h1 h2

theorem dec_conj {P : Ideal Zb} {cw x : G} (hx : x ∈ Dec (cw • P)) : cw⁻¹ * x * cw ∈ Dec P := by
  have hx' : x • cw • P = cw • P := hx
  show (cw⁻¹ * x * cw) • P = P
  rw [mul_smul, mul_smul, hx', inv_smul_smul]

theorem loc_conj {F L : Fld} (hC : CM F L) {P : Ideal Zb} {cw x : G} (hcw : cw ∈ Gal F)
    (hx : x ∈ AutomorphyLiftingStatement.loc L (cw • P)) : cw⁻¹ * x * cw ∈ AutomorphyLiftingStatement.loc L P := by
  refine ⟨dec_conj hx.1, ?_⟩
  have := cm_normal hC ((Gal F).inv_mem hcw) hx.2
  simpa using this

theorem key {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} {Rp : CompleteNoetherianLocalAlgebra E} {ρ : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ m Rp.R}
    {f : Rp.R →ₐ[OE E] D.R₀.R} (hL : D.AtL Rp ρ f) (P : D.PlacesAboveResidueChar₂) {g : G} (hg : g ∈ AutomorphyLiftingStatement.loc D.L P.1.1)
    (y : OPt D.R₀) : (ρ P g).map (y.comp f) = (D.ρ (Sum.inl P.1) g).map y := by
  rw [← hL.2 P g hg]; ext; rfl

theorem key_if {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} {Rp : CompleteNoetherianLocalAlgebra E} {ρ : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ m Rp.R}
    {f : Rp.R →ₐ[OE E] D.R₀.R} (hL : D.AtL Rp ρ f) (P : D.PlacesAboveResidueChar₂) (s : Bool) (cw x : G) (y : OPt D.R₀)
    (hx : (if s then x else cw⁻¹ * x * cw) ∈ AutomorphyLiftingStatement.loc D.L P.1.1) :
    (if s then ((ρ P x).map (y.comp f)).toBlocks₁₁ else ((ρ P (cw⁻¹ * x * cw)).map (y.comp f)).toBlocks₂₂) =
    (if s then ((D.ρ (Sum.inl P.1) x).map y).toBlocks₁₁
      else ((D.ρ (Sum.inl P.1) (cw⁻¹ * x * cw)).map y).toBlocks₂₂) := by
  cases s
  · simp only [Bool.false_eq_true, if_false] at hx ⊢; rw [key hL P hx]
  · simp only [if_true] at hx ⊢; rw [key hL P hx]

end TwA1
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwA2
variable {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ}

theorem steps_of {E : Cf l} {D : GlobalLiftingData l E (n₀ * mC)} {Rp : CompleteNoetherianLocalAlgebra E} {ρp : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ (n₀ * mC) Rp.R}
    {f : Rp.R →ₐ[OE E] D.R₀.R} {c₁ c Ks : ℕ} {yk : Fin (Ks + 1) → OPt D.R₀} {ν ν' : HodgeTateWeightFamily l} {ϖ : OE E}
    (hD : D.Ok) (hL : D.AtL Rp ρp f) (hF : D.F = kp D.L) (hdiv : ϖ ^ (c + 2) ∣ (l : OE E) ^ c₁)
    (hS : LiftChainLocalSteps.StepsLoc D.L (fun P : D.PlacesAboveResidueChar₂ => P.1.1) Rp ρp c₁ Ks (fun k => (yk k).comp f) ν ν') :
    ∃ (c' : ℕ) (W : Type) (_ : Fintype W) (Pw : W → D.T × Bool) (jw : W → Qb →+* Ql l) (H : W → Subgroup (PadicHodge.Γ l))
    (C : W → Fin n₀ → PadicHodge.LRep l mC) (S : W → Fin Ks → SemistableCompatibility.WeightChangeStepData l n₀ mC) (cw : G),
    cw ∈ Gal D.F ∧ cw ∉ Gal D.L ∧
    (∀ w, (l : Zb) ∈ (Pw w).1.1 ∧ PadicHodge.Ind (jw w) (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1) ∧
      PadicHodge.localGaloisComap (jw w) D.L (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1) ≤ H w ∧
      SemistableCompatibility.LocalWeightChangeData (H w) (C w) c' Ks (S w)) ∧
    (∀ (P : D.T) (s : Bool), (l : Zb) ∈ P.1 → ∃! w, Pw w = (P, s)) ∧
    (∀ w, ∃ β : GL (Fin (n₀ * mC)) (OE E), ∀ (k : Fin Ks) (e : Fin 2), ∀ γ ∈ H w ⊓
        PadicHodge.localGaloisComap (jw w) D.L (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1),
      (if (Pw w).2 then
        ((D.ρ (Sum.inl (Pw w).1) (PadicHodge.res (jw w) γ)).map (if e = 0 then yk k.castSucc else yk k.succ)).toBlocks₁₁
      else ((D.ρ (Sum.inl (Pw w).1) (cw⁻¹ * PadicHodge.res (jw w) γ * cw)).map
        (if e = 0 then yk k.castSucc else yk k.succ)).toBlocks₂₂).map ((↑) : OE E → Ql l) * β.val.map ((↑) : OE E → Ql l) =
        β.val.map ((↑) : OE E → Ql l) * ((S w k).pt (C w) (if e = 0 then 0 else 1) γ).val) ∧
    (∀ w, PeriodModule.Big (H w ⊓ PadicHodge.localGaloisComap (jw w) D.L (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1)) E ∧ (∀ (k : Fin Ks) a, (S w k).bθ a ∈ E) ∧ ∀ (k : Fin Ks) i, (S w k).β i ∈ E) ∧
    (∃ d a : ℕ, ‖(l : Ql l)‖ ^ d ≤ ‖(l : Ql l)‖ ^ 2 * ‖(l : Ql l)‖ ^ a ∧ ϖ ^ (c + 2) ∣ (l : OE E) ^ a ∧
      ∀ w (k : Fin Ks), PeriodModule.StepCongruentAtDepth (S w k) (C w) (PadicHodge.localGaloisComap (jw w) D.L (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1)) E d) ∧
    (∀ w δ, (∀ k : Fin Ks, k.val = 0 → Finset.univ.val.map ((S w k).wt 0 δ) = ν' ((δ : Ql l →+* Ql l).comp (jw w))) ∧
      (∀ k : Fin Ks, k.val + 1 = Ks → Finset.univ.val.map ((S w k).wt 1 δ) = ν ((δ : Ql l →+* Ql l).comp (jw w))) ∧
      ∀ (k k' : Fin Ks), k'.val = k.val + 1 → Finset.univ.val.map ((S w k').wt 0 δ) = Finset.univ.val.map ((S w k).wt 1 δ)) ∧
    ∀ (T : Type) [Fintype T] (v : T → W) (γ : T → G) (P₀ : Ideal Zb) (N : Fld), FiniteDimensional ℚ N →
      P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ t, (if (Pw (v t)).2 then (Pw (v t)).1.1 else cw • (Pw (v t)).1.1) = γ t • P₀) →
      ∃ g ∈ Dec P₀ ⊓ Gal N, (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧
        ∀ t (k : Fin (Ks + 1)), ∃ lam : Fin (n₀ * mC) → Ql l,
          ((if (Pw (v t)).2 then ((D.ρ (Sum.inl (Pw (v t)).1) (γ t * g * (γ t)⁻¹)).map (yk k)).toBlocks₁₁
              else ((D.ρ (Sum.inl (Pw (v t)).1) (cw⁻¹ * (γ t * g * (γ t)⁻¹) * cw)).map (yk k)).toBlocks₂₂).map ((↑) : OE E → Ql l)).charpoly = ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
          (∀ a b (e : ℤ), |e| ≤ 2 * (n₀ * mC) + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
          ∀ a t' x, ((if (Pw (v t')).2 then ((D.ρ (Sum.inl (Pw (v t')).1) (γ t' * g * (γ t')⁻¹)).map (yk k)).toBlocks₁₁
              else ((D.ρ (Sum.inl (Pw (v t')).1) (cw⁻¹ * (γ t' * g * (γ t')⁻¹) * cw)).map (yk k)).toBlocks₂₂).map ((↑) : OE E → Ql l)).charpoly.IsRoot x →
            lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l)) := by
  obtain ⟨c', W, hW, Pw, jw, H, C, S, cw, hcw, hcw', hw, -, hu, hre, norms_le_uniformBound, ⟨d, hd, hrdy⟩, hwt, hgen⟩ := hS
  have hcF : cw ∈ Gal D.F := hF ▸ hcw
  refine ⟨c', W, hW, fun w => ((Pw w).1.1, (Pw w).2), jw, H, C, S, cw, hcF, hcw',
    fun w => ⟨(Pw w).1.2, hw w⟩, ?_, ?_, norms_le_uniformBound, ⟨d, c₁, hd, hdiv, hrdy⟩, hwt, ?_⟩
  · intro P s hP
    obtain ⟨w, hw1, hw2⟩ := hu ⟨P, hP⟩ s
    refine ⟨w, by simp only [hw1], fun w' h' => hw2 w' ?_⟩
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (Subtype.ext h'.1) h'.2
  · intro w
    obtain ⟨β, hβ⟩ := hre w
    refine ⟨β, fun k e γ hγ => ?_⟩
    have hm : (if (Pw w).2 then PadicHodge.res (jw w) γ else cw⁻¹ * PadicHodge.res (jw w) γ * cw) ∈
        AutomorphyLiftingStatement.loc D.L (Pw w).1.1.1 := by
      have h2 := hγ.2
      cases hs : (Pw w).2
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        exact TwA1.loc_conj (x := PadicHodge.res (jw w) γ) hD.cm hcF h2
      · simp only [hs, ↓reduceIte] at h2 ⊢; exact h2
    have hy : (if e = 0 then (⇑((yk k.castSucc).comp f) : Rp.R → OE E) else ⇑((yk k.succ).comp f)) =
        ⇑((if e = 0 then yk k.castSucc else yk k.succ).comp f) := by split_ifs <;> rfl
    have h3 := hβ k e γ hγ
    beta_reduce at h3
    have hy2 : (⇑(if e = 0 then yk k.castSucc else yk k.succ) : D.R₀.R → OE E) =
        if e = 0 then ⇑(yk k.castSucc) else ⇑(yk k.succ) := by split_ifs <;> rfl
    rw [hy, TwA1.key_if hL _ _ cw _ _ hm, hy2] at h3
    exact h3
  · intro T _ v γ P₀ N hN hP₀ hl hpl
    obtain ⟨g, hg, heps, hmem, hlam⟩ := hgen T v γ P₀ N hN hP₀ hl hpl
    refine ⟨g, hg, heps, fun t k => ?_⟩
    obtain ⟨lam, h1, h2, h3⟩ := hlam t k
    have conv : ∀ t', (if (Pw (v t')).2 then ((ρp (Pw (v t')).1 (γ t' * g * (γ t')⁻¹)).map ((yk k).comp f)).toBlocks₁₁
        else ((ρp (Pw (v t')).1 (cw⁻¹ * (γ t' * g * (γ t')⁻¹) * cw)).map ((yk k).comp f)).toBlocks₂₂) =
        (if (Pw (v t')).2 then ((D.ρ (Sum.inl (Pw (v t')).1.1) (γ t' * g * (γ t')⁻¹)).map (yk k)).toBlocks₁₁
        else ((D.ρ (Sum.inl (Pw (v t')).1.1) (cw⁻¹ * (γ t' * g * (γ t')⁻¹) * cw)).map (yk k)).toBlocks₂₂) :=
      fun t' => TwA1.key_if hL _ _ cw _ _ (hmem t')
    beta_reduce at h1 h3
    refine ⟨lam, ?_, h2, fun a t' x hx => h3 a t' x ?_⟩
    · rw [← conv t]; exact h1
    · rw [conv t']; exact hx

end TwA2
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwAsm
variable {l : ℕ} [Fact l.Prime]

theorem lam_R {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} {ϖ x' : OE E} {c : ℕ} {A : CompleteNoetherianLocalAlgebra E} {a₁ : OPt A}
    (hU : Unif ϖ) (hc : 0 < c) {P : D.T} {σ : G → BlockMatrix₃ m A.R}
    (h1 : OneMod (AutomorphyLiftingStatement.loc D.F P.1) (Ideal.span {algebraMap _ A.R (ϖ ^ c * x')}) σ)
    (h2 : ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, (σ g).map a₁ = D.R' g) :
    OneMod (AutomorphyLiftingStatement.loc D.F P.1) (maximalIdealExtension E (OE E)) D.R' := fun g hg i i' => by
  have := ChainThirdLink.span_pt a₁ (h1 g hg i i')
  rw [Matrix.sub_apply, map_sub, ChainThirdLink.alg_one] at this
  rw [← h2 g hg]
  exact ChainPointScalars.lam_of (ChainExistenceTangent.norm_lt hU hc) this

theorem inl_off {F : Fld} {T : Finset (Ideal Zb)} {P : T} (h : (l : Zb) ∉ P.1) :
    ∀ P' : T, (Sum.inl P : FramedPlace F T) = Sum.inl P' → (l : Zb) ∉ P'.1 := by
  intro P' e
  cases Sum.inl_injective e
  exact h

theorem rad_eq {ϖ x : ℝ} {e c₀ b₀ Ks : ℕ} (hnx : x = ϖ ^ e) :
    ϖ ^ (e * c₀ - (Ks + 3) * (e * b₀)) = x ^ (c₀ - (Ks + 3) * b₀) := by
  rw [show (Ks + 3) * (e * b₀) = e * ((Ks + 3) * b₀) by ring, ← Nat.mul_sub, pow_mul, hnx]

theorem arith {e b₀ c₀ N₀' : ℕ} (he : 0 < e) (cb : 3 * b₀ + 3 ≤ c₀) (cN : c₀ + 1 ≤ N₀')
    (bN : 6 * b₀ + 6 ≤ N₀') :
    3 * (e * b₀) + 3 ≤ e * c₀ ∧ e * c₀ ≤ e * N₀' ∧ 6 * (e * b₀) + 6 ≤ e * N₀' ∧ 0 < e * c₀ ∧
      e * c₀ + e ≤ e * N₀' := by
  have h1 := Nat.mul_le_mul_left e cb
  have h2 := Nat.mul_le_mul_left e cN
  have h3 := Nat.mul_le_mul_left e bN
  refine ⟨?_, ?_, ?_, Nat.mul_pos he (by omega), ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

theorem mem_spanAlgebraMapPow_of_mem_span_prime_pow (hLX : CoeffFieldChoiceStatements.PrimePowMemUniformiserPow) {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} {k c₁ : ℕ}
    (hϖ : Unif ϖ) (h : ‖(l : Ql l)‖ ^ c₁ ≤ ‖((ϖ : OE E) : Ql l)‖ ^ k) :
    ∀ z : OE E, z ∈ Ideal.span {(l : OE E) ^ c₁} → z ∈ spanAlgebraMapPow ϖ k (OE E) :=
  fun _ hz => hLX l E ϖ k c₁ (integersCompleteLocal E fd) hϖ h hz

theorem dvd_of {E : Cf l} {ϖ : OE E} {k c₁ : ℕ}
    (h : ∀ z : OE E, z ∈ Ideal.span {(l : OE E) ^ c₁} → z ∈ spanAlgebraMapPow ϖ k (OE E)) : ϖ ^ k ∣ (l : OE E) ^ c₁ := by
  have := h _ (Ideal.mem_span_singleton_self _)
  simpa [spanAlgebraMapPow, Ideal.mem_span_singleton] using this

theorem coe_sub_one_apply_of_map_eq {E : Cf l} {m : ℕ} {M : BlockMatrix₃ m (OE E)} {N : BlockMatrix₃ m (Ql l)} (h : M.map ((↑) : OE E → Ql l) = N)
    (s t : Fin m ⊕ Fin m) : (((M - 1) s t : OE E) : Ql l) = (N - 1) s t := by
  rw [← h, Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

end TwAsm

namespace LiftChainLocalSteps
variable {l : ℕ} [Fact l.Prime]

theorem galoisSetting_assembly (hEX : CoeffFieldChoiceStatements.CoefficientFieldChoice) (hGX : LiftChainLocalSteps.T.GlobalDataPointsExist) (hPX : CoeffFieldChoiceStatements.PathDataStatement) (hOX : CoeffFieldChoiceStatements.FamiliesAwayFromL) (hLX : CoeffFieldChoiceStatements.PrimePowMemUniformiserPow) (hAX : CoeffFieldChoiceStatements.UniformiserPowDivisibility)
    (hNX : CoeffFieldChoiceStatements.NormOfAssociatedUniformiserPow) (hCY : LiftChainLocalSteps.T.ChainY) (hLk : LiftChainLocalSteps.T.LinkOverEll) (hTB : FramedDeformation.T.TanBd) (hNS : LiftChainLocalSteps.T.PointNearStepPoints)
    (hLo : FramedDeformation.T.LocEx) (hGd : GtSt.GoodDecompositionGroups)
    {n₀ mC : ℕ} {L : Fld} {B : Finset ℕ} {a : G → Ql l} {R R' : G → BlockMatrix₃ (n₀ * mC) (Ql l)} {𝒞 : LocalRepCondition l (n₀ * mC)}
    {ν ν' : HodgeTateWeightFamily l} {Ks : ℕ} {ρ₀ : ℝ → ℝ} {Y Z L' M : Fld} {u : ℕ} {h : Fin u → G} {δ : ℝ} {x : Ql l}
    {a₀ s c₀ N₀' c₁ N₀ : ℕ} {E₀ : Cf l} {σ₀ : G} {Np No : Fld} {Eo : Cf l} {T : Finset (Ideal Zb)}
    {cc : InfinitePlace (kp L') → Gal (kp L')} (hP : Pair False L B a R R') (hI : 𝒞.Inv)
    (hF : LiftChainLocalSteps.FieldChoiceData L B a R R' 𝒞 ν ν' Ks ρ₀ Y Z L' M h δ x a₀ s c₀ N₀' c₁ N₀ E₀ σ₀ Np No Eo T cc)
    (E₁ : Cf l) (hE₁ : FiniteDimensional ℚ_[l] E₁) :
    ∃ (E : Cf l) (D : GlobalLiftingData l E (n₀ * mC)) (rE : G → BlockMatrix₃ (n₀ * mC) (OE E)) (ϖ : OE E) (b c N N₀ dp : ℕ) (A Λ : CompleteNoetherianLocalAlgebra E)
      (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ FramedDeformation.spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A) (rt : G → BlockMatrix₃ (n₀ * mC) Λ.R) (ε : G → Λ.R)
      (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y₀ y₁ : OPt D.R₀) (β : Λ.R) (σ₀ : G) (Ks : ℕ) (yk : Fin (Ks + 1) → OPt D.R₀),
      E₁ ≤ E ∧ D.F = kp L' ∧ D.L = L' ∧ (∀ g ∈ Gal (kp L'), (D.a g : Ql l) = a g) ∧
      FramedDeformation.AgreesOn₂ (Gal (kp L')) D.R' R' ∧ FramedDeformation.AgreesOn₂ (Gal (kp L')) rE R ∧
      (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) ∧
      ChangeOfWeight.WeightChangeGaloisSetting L' M (fun g => (D.R' g).map ((↑) : OE E → Ql l)) h δ D rE ϖ b c N N₀ dp A Λ t j a₀ a₁ rt ε x₀ y₀ y₁ β
        σ₀ 𝒞 Ks yk ν ν' ∧
      ‖((ϖ : OE E) : Ql l)‖ ^ (c - (Ks + 3) * b) ≤ ρ₀ δ := by
  obtain ⟨E₂, hE₂, hE₂'⟩ := LiftChainLocalSteps.exists_localDataAtCoefficientField hF.holds_at_field hF.twr hF.fd
  have fdo := hF.finiteDimensionalPadic
  have fd0 := hF.fdE
  obtain ⟨E₃, hE3⟩ : ∃ E₃ : Cf l, E₃ = E₁ ⊔ E₀ ⊔ Eo ⊔ E₂ := ⟨_, rfl⟩
  have fd3 : FiniteDimensional ℚ_[l] E₃ := by rw [hE3]; infer_instance
  have l0 : E₀ ≤ E₃ := by rw [hE3]; exact le_sup_right.trans (le_sup_left.trans le_sup_left)
  have lo : Eo ≤ E₃ := by rw [hE3]; exact le_sup_right.trans le_sup_left
  have l1 : E₁ ≤ E₃ := by rw [hE3]; exact le_sup_left.trans (le_sup_left.trans le_sup_left)
  have l2 : E₂ ≤ E₃ := by rw [hE3]; exact le_sup_right
  have x3 : x ∈ E₃ := l0 hF.xE
  have hdi : ∀ i, (R' (h i)).toBlocks₁₁.charpoly.discr ≠ 0 := by
    intro i h0
    have := hF.disc i 1 (one_mem _)
    rw [mul_one, h0, norm_zero] at this
    exact absurd this (not_le.2 (pow_pos (norm_pos_iff.2 hF.xne) _))
  obtain ⟨E, ϖ, x', e, a', r, r', h3E, fdE, hϖ, he, hx', hxa, ha', hr, hr', hreg⟩ :=
    hEX l (n₀ * mC) False L B a R R' L' u h x _ hP hF.twr hF.hinf fd3 x3 hF.xne hF.xlt hdi
  have hAt := hE₂' E (l2.trans h3E) fdE
  obtain ⟨D, y₀, y₁, yk, Rp, ρp, f, Jp, dp, dpol, dF, dL, dT, da, dR', obj60, dliftR, dunrR, dout, dV, dpts, doff,
    dAtL, dJ, ddp, dtan, dtank, dfam0, dfam1, dsteps, dlk⟩ := hGX l n₀ mC L B a R R' 𝒞 ν ν' Ks ρ₀ Y Z L' M u h δ x
      a₀ s c₀ N₀' c₁ N₀ E₀ σ₀ Np No Eo T cc E a' r r' hLo hGd hP hI hF fdE ha' hr hr' hreg hAt
  have E0E : E₀ ≤ E := l0.trans h3E
  have EoE : Eo ≤ E := lo.trans h3E
  have E1E : E₁ ≤ E := l1.trans h3E
  obtain ⟨A, Λ, t, j, a₀', a₁', rt, ε, hdisc, ha0, ha1, hfin, hchar, hlft, hrtM, hends, hcyc, hspan, hadS,
    hepS⟩ := hF.path E E0E fdE x' ϖ (e * N₀') a' r r' hx'
      (by rw [pow_mul]; exact (hxa.pow_pow).symm.dvd) ha' hr hr'
  rcases D with ⟨pol', F', L'', T', c', a'', R'', R₀, ρ, J⟩
  dsimp only at dpol dF dL dT da dR'
  have hpf : pol' = False := eq_false dpol
  subst hpf dF dL dT da dR'
  have kpL : kp L'' ≤ L'' := inf_le_left
  have hnx : ‖x‖ = ‖(ϖ : Ql l)‖ ^ e := hx' ▸ hNX l E ϖ x' e hxa
  have hϖ1 : ‖(ϖ : Ql l)‖ ≤ 1 := hϖ.1.le
  obtain ⟨bc, cN, bN, hc0, hdN'⟩ := TwAsm.arith (b₀ := 24 * s + 18 * a₀) he (by nlinarith [hF.cb]) hF.cN hF.bN
  have hcl1 : ‖(l : Ql l)‖ ^ c₁ ≤ ‖(ϖ : Ql l)‖ ^ (e * c₀ + 2 * e) := by
    refine hF.cl.trans (le_of_eq ?_)
    rw [hnx, ← pow_mul]; congr 1; ring
  have hcl : ‖(l : Ql l)‖ ^ c₁ ≤ ‖(ϖ : Ql l)‖ ^ (e * c₀) :=
    hcl1.trans (pow_le_pow_of_le_one (norm_nonneg _) hϖ1 (Nat.le_add_right _ _))
  have hc2 : ‖(l : Ql l)‖ ^ c₁ ≤ ‖(ϖ : Ql l)‖ ^ (e * c₀ + 2) :=
    hcl1.trans (pow_le_pow_of_le_one (norm_nonneg _) hϖ1 (Nat.add_le_add_left (by omega) _))
  have hc1 : ‖(l : Ql l)‖ ^ c₁ ≤ ‖(ϖ : Ql l)‖ ^ (e * c₀ + 1) :=
    hcl1.trans (pow_le_pow_of_le_one (norm_nonneg _) hϖ1 (Nat.add_le_add_left (by omega) _))
  have hcl2 : ‖(l : Ql l)‖ ^ c₁ ≤ ‖((ϖ ^ (e * c₀) * x' : OE E) : Ql l)‖ := by
    refine (hcl1.trans (pow_le_pow_of_le_one (norm_nonneg _) hϖ1
      (show e * c₀ + e ≤ e * c₀ + 2 * e by omega))).trans (le_of_eq ?_)
    push_cast
    rw [norm_mul, norm_pow, hNX l E ϖ x' e hxa, ← pow_add]
  obtain ⟨x₀, hpath, hrtT, hpts, hgs⟩ := hPX l (n₀ * mC) E _ B M r ϖ _ N₀ A Λ j a₀' a₁' rt ε y₀ y₁ obj60 hF.tr hP.ell
    dout (fun P h1 h2 => hF.locM P h1 h2) hF.inertiaMem hfin hchar hlft hrtM hends dliftR dunrR hcyc dpts
  have hx0 : x' ≠ 0 := fun h0 => hF.xne (by rw [← hx', h0]; simp)
  have hdN : ϖ ^ (e * c₀) * x' ∣ ϖ ^ (e * N₀') := by
    refine (mul_dvd_mul_left _ hxa.dvd).trans ?_
    rw [← pow_add]
    exact pow_dvd_pow _ hdN'
  have hoff := hOX l (n₀ * mC) _ L B a R R' x c₁ No Eo E _ ϖ x' _ A t a₀' a₁' r hF.off EoE fdE obj60 rfl hF.twr hF.fd
    rfl dout (fun P h1 h2 => le_inf ((hF.locZ P h1 h2).trans (inf_le_left.trans (inf_le_left.trans
      inf_le_left))) ((hF.locZ P h1 h2).trans inf_le_right)) hx' ha' hr hr' hdisc ha0 ha1 hcl2
  have hlam : ∀ P : T', (l : Zb) ∉ P.1 → OneMod (AutomorphyLiftingStatement.loc (kp L'') P.1) (maximalIdealExtension E (OE E)) R'' := fun P hP' => by
    obtain ⟨σ, -, h1, h2, -⟩ := (hoff P hP').2
    exact TwAsm.lam_R (D := ⟨False, _, L'', T', c', a'', R'', R₀, ρ, J⟩) hϖ hc0 h1 h2
  have hfam : ∀ {y y' : OPt R₀}, FamilyJoiningPoints Rp ρp (fun P => AutomorphyLiftingStatement.loc L'' P.1.1) Jp c₁ (y.comp f) (y'.comp f) →
      ∃ (B : CompleteNoetherianLocalAlgebra E) (φ : Rp.R →ₐ[OE E] B.R) (b b' : OPt B), IsDomain B.R ∧ Jp ≤ RingHom.ker φ ∧
      (∀ P, OneMod (AutomorphyLiftingStatement.loc L'' P.1.1) (spanAlgebraMapPow ϖ (e * c₀) B.R) fun g => (ρp P g).map φ) ∧
      b.comp φ = y.comp f ∧ b'.comp φ = y'.comp f := fun hy => by
    obtain ⟨B', φ, b, b', hB', hJφ, hφ, hb, hb'⟩ := hy
    exact ⟨B', φ, b, b', hB', hJφ, fun P g hg s t => hLX l E ϖ _ c₁ B' hϖ hcl (hφ P g hg s t), hb, hb'⟩
  obtain ⟨htan0, hlink⟩ := hLk l E (n₀ * mC) _ ϖ (e * c₀) (e * N₀') dp c₁ r A Λ j a₀' a₁' rt x₀ y₀ (yk 0) Rp ρp f Jp
    obj60 hϖ cN hcl hpath hrtT (fun v g hg => (hpts v g hg).1)
    (fun v hv g hg => ⟨(hpts v g hg).2.1, doff 0 v hv g hg⟩)
    (fun P hP' => ⟨hlam P hP', (hoff P hP').1⟩) dAtL dJ dtan dfam0
  obtain ⟨-, hchain⟩ := hCY l E (n₀ * mC) _ ϖ x' (e * c₀) (e * N₀') dp r A Λ t j a₀' a₁' rt x₀ (yk (Fin.last Ks)) y₁
    Rp ρp f Jp obj60 hϖ hc0 hx0 hdN hdisc ha0 ha1 hpath hrtT (fun v g hg => ⟨(hpts v g hg).1, (hpts v g hg).2.2⟩)
    (fun v hv g hg => doff _ v hv g hg) dAtL dJ (dtank _) (hfam dfam1) hoff
  have htank : ∀ k, TanLe J (GlobalLiftingData.dim ⟨False, _, L'', T', c', a'', R'', R₀, ρ, J⟩ dp) (yk k) := fun k => by
    have h0 := hTB l E (n₀ * mC) _ Rp ρp f Jp dp (yk k) obj60 dAtL
      (fun P hP' => ⟨hlam P hP', ChainPointScalars.genB_congr (fun g hg => (doff k (Sum.inl P) (TwAsm.inl_off hP') g hg).symm)
        (hoff P hP').1⟩) (dtank k)
    rw [← dJ] at h0
    exact h0
  have hspl := TwAsm.mem_spanAlgebraMapPow_of_mem_span_prime_pow hLX fdE hϖ hc2
  have hsmall : ∀ g ∈ Gal M, ∀ s t, ‖(((R'' g - 1) s t : OE E) : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ ^ (e * c₀ + 1) := by
    intro g hg s t
    have hg' : g ∈ Gal (kp L'') := Gal_anti kpL (Gal_anti hF.LM hg)
    rw [TwAsm.coe_sub_one_apply_of_map_eq (hr' g hg')]
    refine (hF.small g hg s t).2.trans ?_
    rw [hnx, ← pow_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) hϖ1 (le_trans (Nat.add_le_add_left (by omega) _) hdN')
  obtain ⟨yS, hS1, hS2, hS3⟩ := hNS l E (n₀ * mC) ⟨False, _, L'', T', c', a'', R'', R₀, ρ, J⟩ B M ϖ (e * c₀ + 1) c₁
    Λ x₀ rt Ks yk obj60 dpol (Nat.succ_pos _) hϖ dout (fun P h1 h2 => hF.locM P h1 h2) hsmall hrtT
    (fun v g hg => (hpts v g hg).1) doff dlk hc1
  have hck : (Ks + 7) * (e * (24 * s + 18 * a₀)) + 4 ≤ e * c₀ := by
    have := Nat.mul_le_mul_left e hF.cb
    nlinarith
  refine ⟨E, _, r, ϖ, e * (24 * s + 18 * a₀), e * c₀, e * N₀', N₀, dp, A, Λ, t, j, a₀', a₁', rt, ε, x₀, y₀, y₁,
    algebraMap _ Λ.R x' ^ a₀, σ₀, Ks, yk, E1E, rfl, rfl, ha', hr', hr, dout,
    { ok := obj60, polarization_condition := dpol, hF := rfl, hL := rfl, unif := hϖ, isd := hdisc, bc := bc, cN := cN, bN := bN,
      ck := hck, rtT := hrtT, tangentBound_eq := ddp,
      real := fun v k g hg => doff k (Sum.inr v) (fun P e => (Sum.inr_ne_inl e).elim) g hg,
      oneMod_awayFromPrime := fun P hP' => ⟨hlam P hP', (hoff P hP').1⟩,
      near := fun k P hP' g hg s' t' => hspl _ (dlk k ⟨P, hP'⟩ g hg s' t'),
      nearS := ⟨yS, hS1, hS2, hS3⟩,
      path := hpath, char := hchar, cyc := hcyc,
      dvd := hAX l E ϖ x' e s a₀ Λ hxa (by rw [hx']; exact hF.two), pts := hpts,
      off := fun P k hP' g hg => doff k (Sum.inl P) (TwAsm.inl_off hP') g hg, mem_zeroLocus_iff₂ := dV,
      tan₀ := htan0, tangent_le₂ := htank, ch₀ := Relation.ReflTransGen.single ⟨htan0, hlink⟩, ch₁ := hchain,
      gset := hgs, fdM := hF.fdM, galM := hF.galM, LM := hF.LM,
      rtM := fun g hg => hrtM g (Gal_anti kpL (Gal_anti hF.LM hg)) hg,
      MF := fun g hg => Gal_anti kpL (Gal_anti hF.LM hg), LF := fun g hg => Gal_anti kpL hg,
      span := hspan, sig := hF.sig, comm := hF.comm, adS := hadS, epS := hepS,
      disc := fun i g hg => by
        have hg' : h i * g ∈ Gal (kp L'') :=
          Gal_anti kpL ((Gal L'').mul_mem (hF.hinf i).1 (Gal_anti hF.LM hg))
        show δ ≤ ‖((R'' (h i * g)).map ((↑) : OE E → Ql l)).toBlocks₁₁.charpoly.discr‖
        rw [hr' _ hg', hF.del]; exact hF.disc i g hg,
      card_infinitePlace₂ := hF.card_infinitePlace₂,
      steps := TwA2.steps_of obj60 dAtL rfl (TwAsm.dvd_of hspl) dsteps }, ?_⟩
  rw [TwAsm.rad_eq hnx]; exact hF.rad

end LiftChainLocalSteps
end FramedDeformation
end
end
