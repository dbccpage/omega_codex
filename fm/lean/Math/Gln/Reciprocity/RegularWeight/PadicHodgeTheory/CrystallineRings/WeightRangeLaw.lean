import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.SemisimpleLimit
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.TransvectionPaths
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace BoxLawStatements

def BoxIsoInvariant : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ), (crystallineBoxCondition l m lo hi).Inv
def TrB : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ), (crystallineBoxCondition l m lo hi).Tr
def BoxCutOutByIdeal : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ), lo ≤ hi → (crystallineBoxCondition l m lo hi).Cut
def BoxClosedUnderTorsionLimits : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ), lo ≤ hi → (crystallineBoxCondition l m lo hi).Lim
def BoxTangentSpaces : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ), lo ≤ hi →
  ∀ k P (σ : Rep m (Ol l)) h, AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi k P σ → PadicHodge.D.dR m l k P σ h →
    m ^ 2 ≤ PerfectRingCohomology.dm m k P h ∧ (crystallineBoxCondition l m lo hi).TanAt k P σ (PerfectRingCohomology.dm m k P h - m ^ 2)

theorem boxLaw_of (h1 : BoxIsoInvariant) (h2 : TrB) (h3 : BoxCutOutByIdeal) (h4 : BoxClosedUnderTorsionLimits) (h5 : BoxTangentSpaces) : T.BoxLaw :=
  fun l _ m lo hi hlh => ⟨h1 l m lo hi, h2 l m lo hi, h3 l m lo hi hlh, h4 l m lo hi hlh, h5 l m lo hi hlh⟩

end BoxLawStatements
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation
namespace BoxLawProofs

theorem boxIsoInvariant₂ : BoxLawStatements.BoxIsoInvariant := by
  intro l _ m lo hi k P σ σ' e hb
  obtain ⟨hc, M, hd, hw⟩ := hb
  exact ⟨PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) hc.1.1 le_rfl e hc, M, PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) hc.1.1 le_rfl e hd, hw⟩

theorem boxClosedUnderTorsionLimits₂ : BoxLawStatements.BoxClosedUnderTorsionLimits := by
  intro l _ m lo hi hlh k P r d hA hR hd hd1 H
  refine CrystallineBox.ptBox l m lo hi k P r d hlh hA hR hd hd1 fun n => ?_
  obtain ⟨Δ, iΔ, J, iJ, R, ρ, σ, hσ, hg, h0, hm, hs, ht⟩ := H n
  exact ⟨Δ, iΔ, J, iJ, fun _ => m, R, ρ, σ, (loc k P : Set G), subset_rfl, subset_closure,
    fun j => (hσ j).2, hg, h0, hm, hs, ht⟩

theorem at_smul {l : ℕ} [Fact l.Prime] {k k' : Fld} {P : Ideal Zb} (γ : G) (a : LocalLiftingRing.At l k P)
    (fk : FiniteDimensional ℚ k') : LocalLiftingRing.At l k' (γ • P) := by
  refine ⟨fk, ?_, ?_⟩
  · have := a.2.1
    exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb γ)
  · have := Ideal.smul_mem_pointwise_smul γ _ _ a.2.2
    rwa [show γ • (l : Zb) = l from map_natCast (MulSemiringAction.toRingHom G Zb γ) l] at this

theorem trB : BoxLawStatements.TrB := by
  intro l _ m lo hi γ k k' P σ σ' _ fk' hg hσ hb
  obtain ⟨hc, M, hd, hw⟩ := hb
  have le : ∀ g ∈ loc k' (γ • P), γ⁻¹ * g * γ ∈ loc k P := fun g hg' =>
    ⟨mem_Dec_smul.1 hg'.1, (hg _).2 (by simpa [mul_assoc] using hg'.2)⟩
  have a : LocalLiftingRing.At l k' (γ • P) := at_smul γ ⟨hc.1.1, hc.1.2.1, hc.1.2.2.1⟩ fk'
  have mv := PadicHodge.move (PadicHodge.local_admissibility_laws l) a le σ
  have e : Iso (loc k' (γ • P)) (gen fun g => σ (γ⁻¹ * g * γ)) (gen σ') := ⟨1, fun g hg' => by
    have h2 : σ' g = σ (γ⁻¹ * g * γ) := by
      rw [← hσ _ (le g hg')]; simp [mul_assoc]
    simp [gen, h2]⟩
  exact ⟨PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fk' le_rfl e (mv.1 hc), _, PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fk' le_rfl e (mv.2 M hd),
    fun j hj x hx => hw _ (PadicHodge.Ind.smul hj) x hx⟩

end BoxLawProofs
end FramedDeformation
end
end
section

namespace FramedDeformation
namespace BoxLawStatements
theorem boxIsoInvariant_holds : BoxIsoInvariant := BoxLawProofs.boxIsoInvariant₂
theorem trB_holds : TrB := BoxLawProofs.trB
theorem boxClosedUnderTorsionLimits_holds : BoxClosedUnderTorsionLimits := BoxLawProofs.boxClosedUnderTorsionLimits₂
end BoxLawStatements
end FramedDeformation
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.DilatedDifferenceMatrices FramedDeformation.ConjugatedFamilyRepresentation Polynomial

noncomputable section
namespace FramedDeformation.ConjugatedFamilyExistence

theorem fam : CrystallineStepStatements.T.Fam := by
  intro l _ m E k P e c u v σ fd huv hu0 hco hrep hval hmd
  obtain ⟨q, hq⟩ := PolynomialMatrixLift.lift_mat e u (fun i j n => (hco i j n).1)
  obtain ⟨r, hr⟩ := PolynomialMatrixLift.lift_mat e v (fun i j n => (hco i j n).2)
  have hvu : v * u = 1 := mul_eq_one_comm.1 huv
  have hrq := PolynomialMatrixLift.lift_mul e v u hvu r q hr hq
  let B : CompleteNoetherianLocalAlgebra E := LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd Unit
  let t : B.R := MvPowerSeries.X ()
  let U := PolynomialMatrixLift.ev t q
  let V := PolynomialMatrixLift.ev t r
  have hVU : V * U = ((l : B.R) ^ (2 * e)) • 1 := by
    rw [← PolynomialMatrixLift.ev_mul, hrq]
    ext i j
    by_cases h : i = j <;> simp [PolynomialMatrixLift.ev, Matrix.one_apply, h]
  let H := loc k P
  have hy : Hyp e c H σ E := ⟨hrep.1, hval, hmd⟩
  let S := OneAddDilatedDifference e c H σ E U V
  have hS1 : S 1 = 1 := dilatedFamily_one hy U V
  have hSm : ∀ g ∈ H, ∀ h ∈ H, S (g * h) = S g * S h := fun g hg h hh => oneAddDilatedDifference_mul hy U V hVU hg hh
  let s : Rep m B.R := fun g => if hg : g ∈ H then
      ⟨S g, S g⁻¹, by rw [← hSm g hg _ (inv_mem hg), mul_inv_cancel, hS1],
        by rw [← hSm _ (inv_mem hg) g hg, inv_mul_cancel, hS1]⟩ else 1
  have hs : ∀ g ∈ H, (s g).val = S g := fun g hg => by simp only [s, dif_pos hg]
  obtain ⟨b, hb⟩ := PowerSeriesDomainLift.lift_pt fd 0 (by simp)
  obtain ⟨b', hb'⟩ := PowerSeriesDomainLift.lift_pt fd (l : OE E) norm_natCast_coefficientRing_lt_one
  have hpt : ∀ (f : B.R →ₐ[OE E] Ql l), ∀ g ∈ H, (push (f : B.R →+* Ql l) s g).val =
      u.map (eval (f t)) * (gen σ g).val * v.map (eval (f t)) := fun f g hg => by
    show (s g).val.map f = _
    rw [hs g hg]; exact MatrixPointFormula.pt_formula hy t u v huv q r hq hr f hg
  have hσ1 : σ 1 = 1 := by
    have := hrep.1 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    exact mul_eq_left.1 this.symm
  have uv : ∀ y : Ql l, u.map (eval y) * v.map (eval y) = 1 := fun y => by
    rw [show u.map (eval y) = (evalRingHom y).mapMatrix u from rfl,
      show v.map (eval y) = (evalRingHom y).mapMatrix v from rfl, ← map_mul, huv, map_one]
  have vu : ∀ y : Ql l, v.map (eval y) * u.map (eval y) = 1 := fun y => mul_eq_one_comm.1 (uv y)
  have hpt0 : ((FramedDeformation.OPt.pt (A := B) b) : B.R →ₐ[OE E] Ql l) t = 0 := by
    show ((b t : OE E) : Ql l) = 0; rw [hb]; rfl
  have hpt1 : ((FramedDeformation.OPt.pt (A := B) b') : B.R →ₐ[OE E] Ql l) t = (l : Ql l) := by
    show ((b' t : OE E) : Ql l) = _; rw [hb']; simp
  have hv0 : v.map (eval 0) = 1 := by
    have := uv 0; rwa [hu0, Matrix.one_mul] at this
  refine ⟨B, b, b', s, PowerSeriesDomainLift.psDom fd, fun g hg h hh => ?_, fun N => ?_, fun g hg a a' => ?_,
    fun g hg => ?_, fun τ hτ g hg => ?_, fun z τ hz => ?_⟩
  · apply Units.ext
    rw [Units.val_mul, hs g hg, hs h hh, hs _ (mul_mem hg hh)]
    exact hSm g hg h hh
  · obtain ⟨W, hW, hWs⟩ := MatrixPointFormula.exists_nhds_entries_mem_maximalIdeal_pow hy B hrep.2 hσ1 N
    refine ⟨W, hW, fun g hg hgH i j => ?_⟩
    rw [hs g hgH]
    simp only [S, OneAddDilatedDifference, add_sub_cancel_left]
    exact MatrixPointFormula.mat_mem _ U _ V (fun a a' => hWs g hg hgH a a') i j
  · rw [hs g hg]
    simp only [S, OneAddDilatedDifference, add_sub_cancel_left]
    refine MatrixPointFormula.mat_mem _ U _ V (fun i j => ?_) a a'
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (integralDilatedDifference_mem_span_pow hy g i j)
    refine Ideal.mem_span_singleton'.2 ⟨algebraMap (OE E) B.R w, ?_⟩
    simp only [ConjugatedFamilyRepresentation.DilatedDifferenceInAlgebra, RingHom.mapMatrix_apply, Matrix.map_apply, ← hw, map_mul, map_pow, map_natCast]
  · apply Units.ext
    rw [hpt (FramedDeformation.OPt.pt (A := B) b) g hg, hpt0, hu0, hv0, Matrix.one_mul, Matrix.mul_one]
  · apply Units.ext
    rw [hpt (FramedDeformation.OPt.pt (A := B) b') g hg, hpt1]; exact (hτ g hg).symm
  · refine ⟨⟨u.map (eval (z t)), v.map (eval (z t)), uv _, vu _⟩, fun h hh => ?_⟩
    apply Units.ext
    rw [← hz h hh, hpt z h hh]
    rfl

end FramedDeformation.ConjugatedFamilyExistence
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace LiD

theorem exists_root_det {K : Type} [Field K] [IsAlgClosed K] {m : ℕ} (X : GL (Fin m) K) :
    ∃ c : K, c ≠ 0 ∧ c ^ m = X.val.det := by
  have hu : IsUnit X.val.det := (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit
  cases m with
  | zero => exact ⟨1, one_ne_zero, by simp [Matrix.det_isEmpty]⟩
  | succ n =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq X.val.det (Nat.succ_pos n)
    refine ⟨c, fun h0 => hu.ne_zero ?_, hc⟩
    rw [← hc, h0, zero_pow (Nat.succ_ne_zero n)]

theorem scale_inv {K : Type} [Field K] {m : ℕ} {c : K} (hc : c ≠ 0) (X : GL (Fin m) K) :
    (c⁻¹ • X.val)⁻¹ = c • (X⁻¹).val := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, Units.mul_inv]

theorem scale_conj {K : Type} [Field K] {m : ℕ} {c : K} (hc : c ≠ 0) (X : GL (Fin m) K)
    (M : Matrix (Fin m) (Fin m) K) :
    (c⁻¹ • X.val) * M * (c⁻¹ • X.val)⁻¹ = X.val * M * (X⁻¹).val := by
  rw [scale_inv hc, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

theorem scale_det {K : Type} [Field K] {m : ℕ} {c : K} (hc : c ≠ 0) (X : GL (Fin m) K)
    (h : c ^ m = X.val.det) : (c⁻¹ • X.val).det = 1 := by
  rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ← h, inv_mul_cancel₀ (pow_ne_zero _ hc)]

theorem fd_adjoin {l : ℕ} [Fact l.Prime] {m : ℕ} (Y : Matrix (Fin m) (Fin m) (Ql l)) :
    FiniteDimensional ℚ_[l]
      (IntermediateField.adjoin ℚ_[l] (Set.range fun p : Fin m × Fin m => Y p.1 p.2)) :=
  IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

end LiD
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace CrystallineStepStatements

theorem conj_holds : T.Conj := by
  intro l _ m lo hi c P j a b σ τ hP hl hj hC hA hB
  obtain ⟨H, X, hcr, -, -, hX⟩ := hC
  obtain ⟨Ua, oUa, hUa⟩ := hA
  obtain ⟨Ub, oUb, hUb⟩ := hB
  obtain ⟨s, hs0, hsm⟩ := FramedDeformation.LiD.exists_root_det X
  have hT := PadicHodge.trans l
  refine ⟨s⁻¹ • X.val,
    IntermediateField.adjoin ℚ_[l] (Set.range fun p : Fin m × Fin m => (s⁻¹ • X.val) p.1 p.2),
    H ⊓ Ua ⊓ Ub, FramedDeformation.LiD.fd_adjoin _,
    fun i i' => IntermediateField.subset_adjoin _ _ ⟨(i, i'), rfl⟩,
    FramedDeformation.LiD.scale_det hs0 X hsm, ?_, ?_⟩
  · simp only [Subgroup.coe_inf]
    exact (hcr.1.1.inter oUa).inter oUb
  intro k hk hkU g hg
  have hkA : PadicHodge.localGaloisComap j k P ≤ Ua := hkU.trans (inf_le_left.trans inf_le_right)
  have hkB : PadicHodge.localGaloisComap j k P ≤ Ub := hkU.trans inf_le_right
  have hkH : PadicHodge.localGaloisComap j k P ≤ H := hkU.trans (inf_le_left.trans inf_le_left)
  have hr : g ∈ (PadicHodge.res j).range := by rw [hT.range P j hj]; exact hg.1
  obtain ⟨γ, rfl⟩ := hr
  have hγ : γ ∈ PadicHodge.localGaloisComap j k P := hg
  have e1 := (hUa k hk hkA).2 γ hγ
  have e2 := (hUb k hk hkB).2 γ hγ
  have e3 := hX γ (hkH hγ)
  have e : gen τ (PadicHodge.res j γ) = X * gen σ (PadicHodge.res j γ) * X⁻¹ := by
    show PadicHodge.localPullbackRep j τ γ = X * PadicHodge.localPullbackRep j σ γ * X⁻¹
    rw [e1, e2, e3]
  rw [e, FramedDeformation.LiD.scale_conj hs0, Units.val_mul, Units.val_mul]

end CrystallineStepStatements
end FramedDeformation

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace FamilyStepProof
open CrystallineJoinStatements DilationGlobalStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem push_sub {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ρ : Rep m A) (g : G)
    (a a' : Fin m) : ((push f ρ g).val - 1) a a' = f (((ρ g).val - 1) a a') := by
  rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, push_val_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem mem_span_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {c : ℕ} {e : A}
    (h : e ∈ Ideal.span {(l : A) ^ c}) : f e ∈ Ideal.span {(l : B) ^ c} := by
  have h4 := Ideal.mem_map_of_mem f h
  rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast] at h4
  exact h4

theorem gen_congr {σ τ : Rep m (Ol l)} {g : G} (h : σ g = τ g) : gen σ g = gen τ g := by
  simp only [gen, h]

theorem familyStepJoined_of (hD : Dil) (hG : Glob) : ChainStepStatements.FamilyStepJoined := by
  intro l _ m lo hi c P j a b σ τ hlh hP hlP hj hF ha hb hσ hτ
  obtain ⟨U, hU, hk⟩ := hG l m lo hi c P j a b σ τ hlh hP hlP hj hF ha hb hσ hτ
  refine ⟨U, hU, fun k hkf hkU => ?_⟩
  obtain ⟨gσ, gτ, X, 𝒜, t, x₀, y₀, hdom, hcl, ht, hent, h0, h1⟩ := hk k hkf hkU
  obtain ⟨Eσ, -, hEσ⟩ := JoinReflexivity.exists_finite_coeffField_of_goodPoint gσ
  obtain ⟨Eτ, -, hEτ⟩ := JoinReflexivity.exists_finite_coeffField_of_goodPoint gτ
  obtain ⟨ED, fdD, hDE⟩ := hD l m lo hi c k P hlh gσ.1
  have fd1 := @IntermediateField.finiteDimensional_sup _ _ _ _ _ _ _ (JoinReflexivity.exists_finite_coeffField_of_goodPoint gσ).choose_spec.1
      (JoinReflexivity.exists_finite_coeffField_of_goodPoint gτ).choose_spec.1
  refine ⟨((JoinReflexivity.exists_finite_coeffField_of_goodPoint gσ).choose ⊔ (JoinReflexivity.exists_finite_coeffField_of_goodPoint gτ).choose) ⊔ ED,
    @IntermediateField.finiteDimensional_sup _ _ _ _ _ _ _ fd1 fdD, fun E hE fd => ?_⟩
  have hEσ' := (JoinReflexivity.exists_finite_coeffField_of_goodPoint gσ).choose_spec.2
  have hEτ' := (JoinReflexivity.exists_finite_coeffField_of_goodPoint gτ).choose_spec.2
  obtain ⟨R, ρ, hFam, huniq, hpt, hopt, hev⟩ := hDE E (le_sup_right.trans hE) fd
  choose z hz using fun x => hpt (t x) (ht x)
  have hev' := hev X 𝒜 t z hcl (fun x => ⟨ht x, hz x⟩) hent
  haveI := hdom
  let ev : R.R →+* 𝒜 :=
    { toFun := fun f => ⟨_, hev' f⟩
      map_one' := by apply Subtype.ext; funext x; simp [PadicComplex.coe_eq]
      map_mul' := fun f g => by apply Subtype.ext; funext x; simp [PadicComplex.coe_eq]
      map_zero' := by apply Subtype.ext; funext x; simp [PadicComplex.coe_eq]
      map_add' := fun f g => by apply Subtype.ext; funext x; simp [PadicComplex.coe_eq] }
  have hq : RingHom.ker ev ≤ maximalIdeal R.R := IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top ev)
  have hzero : ∀ x f, f ∈ RingHom.ker ev → z x f = 0 := fun x f hf => by
    have h2 := congrFun (congrArg Subtype.val (RingHom.mem_ker.1 hf)) x
    have h3 : algebraMap (Ql l) ℂ_[l] (z x f) = 0 := by simpa [ev, PadicComplex.coe_eq] using h2
    exact (map_eq_zero_iff _ (algebraMap (Ql l) ℂ_[l]).injective).1 h3
  haveI : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  let B := LocalLiftingRing.A.quotientCompleteLocal R (RingHom.ker ev) hq
  let π : R.R →+* B.R := Ideal.Quotient.mk (RingHom.ker ev)
  have pt : ∀ (x : X) (ω : Rep m (Ol l)), IsGoodWeightRangePoint lo hi c k P ω → (∀ g ∈ loc k P, t x g = ω g) →
      (∀ g ∈ loc k P, ∀ a a', (gen ω g).val a a' ∈ E) →
      ∃ y : OPt B, IsPt (loc k P) (push π ρ) (y.pt : B.R →+* Ql l) ω := by
    intro x ω gω e hω
    obtain ⟨y, hy⟩ := hopt ω gω hω
    have hzx : IsPt (loc k P) ρ (z x : R.R →+* Ql l) ω := fun g hg => by
      rw [hz x g hg]; exact gen_congr (e g hg)
    have e0 : y.pt = z x := huniq _ _ ω hy hzx
    have hker : RingHom.ker ev ≤ RingHom.ker y := fun f hf => by
      have h5 : y.pt f = 0 := by rw [e0]; exact hzero x f hf
      have h6 : ((y f : OE E) : Ql l) = 0 := h5
      exact RingHom.mem_ker.2 (by exact_mod_cast h6)
    refine ⟨Ideal.Quotient.liftₐ _ y hker, fun g hg => ?_⟩
    rw [← hy g hg]
    ext a a'
    rfl
  obtain ⟨bσ, hbσ⟩ := pt x₀ σ gσ h0 fun g hg a a' => (le_sup_left.trans (le_sup_left.trans hE)) (hEσ' g hg a a')
  obtain ⟨bτ, hbτ⟩ := pt y₀ τ gτ h1 fun g hg a a' => (le_sup_right.trans (le_sup_left.trans hE)) (hEτ' g hg a a')
  obtain ⟨f1, f2, f3, f4⟩ := hFam
  refine ⟨B, bσ, bτ, fun _ => push π ρ,
    Ideal.Quotient.isDomain _, fun _ => ⟨LocalLiftingRing.IsHom.isHom_push₂ _ f1, LocalLiftingRing.Cont.push _ (fun a ha => by
      rw [LocalLiftingRing.A.quot_max]; exact Ideal.mem_map_of_mem _ ha) f2, fun g hg a a' => by
      have h7 := mem_span_map π (f3 g hg a a')
      rw [← push_sub] at h7
      exact h7, hbσ, hbτ, fun z' σ' hz' => ?_⟩⟩
  refine f4 (z'.comp (Ideal.Quotient.mkₐ (OE E) (RingHom.ker ev))) σ' fun g hg => ?_
  rw [← hz' g hg]
  ext a a'
  rfl

end FamilyStepProof
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace GluingFromLocalFamily
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

def pointLocalisationKernel (A : CompleteNoetherianLocalAlgebra E) (yA : OPt A) : Ideal A.R where
  carrier := {a | ∃ e, yA e ≠ 0 ∧ e * a = 0}
  zero_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨e, he, hea⟩ ⟨f, hf, hfb⟩
    refine ⟨e * f, by rw [map_mul]; exact mul_ne_zero he hf, ?_⟩
    calc e * f * (a + b) = f * (e * a) + e * (f * b) := by ring
      _ = 0 := by rw [hea, hfb]; ring
  smul_mem' := by
    rintro c a ⟨e, he, hea⟩
    exact ⟨e, he, by rw [smul_eq_mul, mul_left_comm, hea, mul_zero]⟩

theorem apply_eq_zero_of_mem_qI {A : CompleteNoetherianLocalAlgebra E} {yA : OPt A} {a : A.R} (h : a ∈ pointLocalisationKernel A yA) : yA a = 0 := by
  obtain ⟨e, he, hea⟩ := h
  have := congrArg yA hea
  rw [map_mul, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_left he

theorem qI_le_maximalIdeal (A : CompleteNoetherianLocalAlgebra E) (yA : OPt A) : pointLocalisationKernel A yA ≤ maximalIdeal A.R := by
  intro a ha
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have := (hu.map yA).ne_zero
  exact this (apply_eq_zero_of_mem_qI ha)

theorem isPrime_qI (A : CompleteNoetherianLocalAlgebra E) (yA : OPt A)
    (hd : ∀ a b : A.R, a * b = 0 → ∃ e, yA e ≠ 0 ∧ (e * a = 0 ∨ e * b = 0)) : (pointLocalisationKernel A yA).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    exact one_ne_zero (apply_eq_zero_of_mem_qI h |>.symm ▸ (map_one yA).symm)
  · rintro a b ⟨e, he, hab⟩
    obtain ⟨f, hf, h | h⟩ := hd (e * a) b (by rw [← hab]; ring)
    · left; exact ⟨f * e, by rw [map_mul]; exact mul_ne_zero hf he, by rw [mul_assoc]; exact h⟩
    · right; exact ⟨f, hf, h⟩

theorem qI_le_ker {A B : CompleteNoetherianLocalAlgebra E} [IsDomain B.R] {yA : OPt A} (b' : OPt B) (φ : A.R →ₐ[OE E] B.R)
    (hb : b'.comp φ = yA) : pointLocalisationKernel A yA ≤ RingHom.ker φ := by
  rintro a ⟨e, he, hea⟩
  rw [RingHom.mem_ker]
  have h1 : φ e * φ a = 0 := by rw [← map_mul, hea, map_zero]
  refine (mul_eq_zero.1 h1).resolve_left fun h0 => he ?_
  rw [← hb, AlgHom.comp_apply]
  exact (congrArg b' h0).trans (map_zero b')

end GluingFromLocalFamily
end FramedDeformation

namespace FramedDeformation
namespace GluingFromLocalFamily
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

theorem ent {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ρ : Rep m A) (g : G) (i j : Fin m) :
    ((push f ρ g).val - 1) i j = f (((ρ g).val - 1) i j) := by
  have : (push f ρ g).val - 1 = f.mapMatrix ((ρ g).val - 1) := by rw [map_sub, map_one]; rfl
  rw [this]; rfl

theorem fam_map {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →+* B.R) (hf : Function.Surjective f) {lo hi : ℤ} {c : ℕ}
    {k : Fld} {Q : Ideal Zb} {s : Rep m A.R} (hF : LocalFamilyStatements.FamAt lo hi c A k Q s)
    (hbox : ∀ z : Pt B, ∃ z' : Pt A, ∀ a, z' a = z (f a)) :
    LocalFamilyStatements.FamAt lo hi c B k Q (push f s) := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  have hm : (maximalIdeal A.R).map f = maximalIdeal B.R := map_maximalIdeal_of_surjective f hf
  refine ⟨fun a ha b hb => by simp only [push, h1 a ha b hb, map_mul], fun N => ?_, fun g hg a a' => ?_,
    fun z σ hz => ?_⟩
  · obtain ⟨U, hU, h⟩ := h2 N
    refine ⟨U, hU, fun g hg hgH i j => ?_⟩
    rw [ent, ← hm, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f (h g hg hgH i j)
  · rw [ent]
    have := Ideal.mem_map_of_mem f (h3 g hg a a')
    rwa [Ideal.map_span, Set.image_singleton, map_pow, map_natCast] at this
  · obtain ⟨z', hz'⟩ := hbox z
    refine h4 z' σ fun g hg => ?_
    rw [← hz g hg]
    ext i j
    exact hz' _

end GluingFromLocalFamily
end FramedDeformation

namespace FramedDeformation
namespace GluingFromLocalFamily

theorem glue_of_loc (hL : LocalFamilyStatements.Loc) : CrystallineJoinStatements.Glue := by
  intro l _ m lo hi c ι _ k Q x y z hlh hy h1 h2
  obtain ⟨E1, f1, H1⟩ := h1
  obtain ⟨E2, f2, H2⟩ := h2
  obtain ⟨E3, f3, H3⟩ := hL l m lo hi c ι k Q y hlh hy
  haveI := f1; haveI := f2; haveI := f3
  refine ⟨E1 ⊔ E2 ⊔ E3, inferInstance, fun E hE fE => ?_⟩
  have e1 : E1 ≤ E := le_trans (le_trans le_sup_left le_sup_left) hE
  have e2 : E2 ≤ E := le_trans (le_trans le_sup_right le_sup_left) hE
  have e3 : E3 ≤ E := le_trans le_sup_right hE
  obtain ⟨B1, b1, b1', s1, hd1, hs1⟩ := H1 E e1 fE
  obtain ⟨B2, b2, b2', s2, hd2, hs2⟩ := H2 E e2 fE
  obtain ⟨A, s, yA, hA, hdom, hU⟩ := H3 E e3 fE
  obtain ⟨φ1, q1, p1⟩ := hU B1 b1' s1 hd1 fun i =>
    ⟨⟨(hs1 i).1, (hs1 i).2.1, (hs1 i).2.2.1, (hs1 i).2.2.2.2.2⟩, (hs1 i).2.2.2.2.1⟩
  obtain ⟨φ2, q2, p2⟩ := hU B2 b2 s2 hd2 fun i =>
    ⟨⟨(hs2 i).1, (hs2 i).2.1, (hs2 i).2.2.1, (hs2 i).2.2.2.2.2⟩, (hs2 i).2.2.2.1⟩
  haveI := hd1; haveI := hd2
  have hq := isPrime_qI A yA hdom
  let B : CompleteNoetherianLocalAlgebra E := LocalLiftingRing.A.quotientCompleteLocal A (pointLocalisationKernel A yA) (qI_le_maximalIdeal A yA)
  let mk : A.R →ₐ[OE E] B.R := Ideal.Quotient.mkₐ (OE E) (pointLocalisationKernel A yA)
  let ψ1 : B.R →ₐ[OE E] B1.R := Ideal.Quotient.liftₐ (pointLocalisationKernel A yA) φ1 fun a ha => qI_le_ker b1' φ1 q1 ha
  let ψ2 : B.R →ₐ[OE E] B2.R := Ideal.Quotient.liftₐ (pointLocalisationKernel A yA) φ2 fun a ha => qI_le_ker b2 φ2 q2 ha
  refine ⟨B, b1.comp ψ1, b2'.comp ψ2, fun i => push (mk : A.R →+* B.R) (s i), ?_, fun i => ?_⟩
  · exact (Ideal.Quotient.isDomain_iff_prime _).2 hq
  · have hF := fam_map (mk : A.R →+* B.R) Ideal.Quotient.mk_surjective (hA i).1
      fun w => ⟨w.comp mk, fun _ => rfl⟩
    refine ⟨hF.1, hF.2.1, hF.2.2.1, ?_, ?_, hF.2.2.2⟩
    · intro g hg
      rw [← (hs1 i).2.2.2.1 g hg]
      ext a a'
      exact congrArg (fun u : GL (Fin m) B1.R => (b1.pt : B1.R →+* Ql l) (u.val a a')) (p1 i g hg)
    · intro g hg
      rw [← (hs2 i).2.2.2.2.1 g hg]
      ext a a'
      exact congrArg (fun u : GL (Fin m) B2.R => (b2'.pt : B2.R →+* Ql l) (u.val a a')) (p2 i g hg)

end GluingFromLocalFamily
end FramedDeformation

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace JointSmoothStatements

def BoxFormallySmooth : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (E : Cf l)
  (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep m R.R), lo ≤ hi → PerfectRingCohomology.UniversalLiftingRingData k P E (fun _ => 1) R ρ →
  ∃ I : Ideal R.R, (∀ (x : Pt R) σ, IsPt (loc k P) ρ (x : R.R →+* Ql l) σ →
    (I ≤ RingHom.ker x ↔ AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi k P σ)) ∧ FSmooth E (R.R ⧸ I)

def IsArtinianProduct {l : ℕ} [Fact l.Prime] {E : Cf l} {ι : Type} (T : ι → CompleteNoetherianLocalAlgebra E) (R : CompleteNoetherianLocalAlgebra E)
    (u : ∀ i, (T i).R →ₐ[OE E] R.R) : Prop :=
  ∀ (B C : Type) [CommRing B] [Algebra E B] [CommRing C] [Algebra E C], LiftingRingComputation.IsArtinLocalAlgebra E B → LiftingRingComputation.IsArtinLocalAlgebra E C →
    ∀ φ : B →ₐ[E] C, Function.Surjective φ → ∀ f : R.R →+* C,
    (∀ o : OE E, f (algebraMap _ R.R o) = algebraMap E C ⟨o, o.2.1⟩) → ∀ g : ∀ i, (T i).R →+* B,
    (∀ i, ∀ o : OE E, g i (algebraMap _ (T i).R o) = algebraMap E B ⟨o, o.2.1⟩) →
    (∀ i, (φ : B →+* C).comp (g i) = f.comp (u i : (T i).R →+* R.R)) →
    ∃ f' : R.R →+* B, (∀ o : OE E, f' (algebraMap _ R.R o) = algebraMap E B ⟨o, o.2.1⟩) ∧
      (φ : B →+* C).comp f' = f ∧ ∀ i, f'.comp (u i : (T i).R →+* R.R) = g i

def Cong {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} (c : ℕ) (B : CompleteNoetherianLocalAlgebra E) (H : Subgroup G)
    (s : Rep m B.R) : Prop :=
  IsHom H s ∧ Cont H (maximalIdeal B.R) s ∧
    ∀ g ∈ H, ∀ a a', ((s g).val - 1) a a' ∈ Ideal.span {(l : B.R) ^ c} * maximalIdeal B.R

def Joint : Prop := ∀ (l : ℕ) [Fact l.Prime] (m c : ℕ) (ι : Type) [Fintype ι] (k : ι → Fld)
  (Q : ι → Ideal Zb) (y : ι → Rep m (Ol l)), (∀ i, LocalLiftingRing.At l (k i) (Q i) ∧ IsRep (loc (k i) (Q i)) (y i) ∧
    ∀ g ∈ loc (k i) (Q i), ∀ a a', ((y i g).val - 1) a a' ∈ Ideal.span {(l : Ol l) ^ (c + 1)}) →
  ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
  ∃ (T : ι → CompleteNoetherianLocalAlgebra E) (ρ : ∀ i, Rep m (T i).R) (R : CompleteNoetherianLocalAlgebra E) (u : ∀ i, (T i).R →ₐ[OE E] R.R)
    (s : ι → Rep m R.R) (ξ : OPt R),
    (∀ i, PerfectRingCohomology.UniversalLiftingRingData (k i) (Q i) E (fun _ => 1) (T i) (ρ i)) ∧
    (∀ i, ∀ g ∈ loc (k i) (Q i), push (u i : (T i).R →+* R.R) (ρ i) g = s i g) ∧
    (∀ i, Cong c R (loc (k i) (Q i)) (s i)) ∧
    (∀ i, IsPt (loc (k i) (Q i)) (s i) (ξ.pt : R.R →+* Ql l) (y i)) ∧
    (∀ ξ₁ ξ₂ : OPt R, (∀ i, ∀ g ∈ loc (k i) (Q i),
      push (ξ₁.pt : R.R →+* Ql l) (s i) g = push (ξ₂.pt : R.R →+* Ql l) (s i) g) → ξ₁ = ξ₂) ∧
    (∀ (B : CompleteNoetherianLocalAlgebra E) (s' : ι → Rep m B.R), (∀ i, Cong c B (loc (k i) (Q i)) (s' i)) →
      ∃ φ : R.R →ₐ[OE E] B.R, ∀ i, ∀ g ∈ loc (k i) (Q i), push (φ : R.R →+* B.R) (s i) g = s' i g) ∧
    IsArtinianProduct T R u

end JointSmoothStatements
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace DilationRingStatements

def DilatedCoordinates {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} (c : ℕ) (R : CompleteNoetherianLocalAlgebra E) (H : Subgroup G) (ρ : Rep m R.R) :
    Set R.R := {w | ∃ g ∈ H, ∃ a a', (l : R.R) ^ c * w = ((ρ g).val - 1) a a'}

def DilCore : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (k : Fld) (P : Ideal Zb),
  lo ≤ hi → LocalLiftingRing.At l k P → ∀ E : Cf l, FiniteDimensional ℚ_[l] E → LocalLiftingRing.Large E k P →
  ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep m R.R), LocalFamilyStatements.FamAt lo hi c R k P ρ ∧
    (∀ (f : R.R) (N : ℕ), ∃ a ∈ Algebra.adjoin (OE E) (DilatedCoordinates c R (loc k P) ρ), f - a ∈ maximalIdeal R.R ^ N) ∧
    (∃ (ϖ : OE E) (F : Finset R.R), ‖(ϖ : Ql l)‖ < 1 ∧ (↑F : Set R.R) ⊆ DilatedCoordinates c R (loc k P) ρ ∧
      maximalIdeal R.R = Ideal.span (insert (algebraMap (OE E) R.R ϖ) ↑F)) ∧
    ∀ τ : Rep m (Ol l), CrystallineJoinStatements.IsGoodWeightRangePoint lo hi c k P τ → ∃ z : Pt R, IsPt (loc k P) ρ (z : R.R →+* Ql l) τ

end DilationRingStatements
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace AnalyticDilation
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

theorem pow_bd (R : CompleteNoetherianLocalAlgebra E) (x : Pt R) (s : Set R.R) (hs : Ideal.span s = maximalIdeal R.R) (c : ℝ)
    (h0 : 0 ≤ c) (hc : ∀ y ∈ s, ‖x y‖ ≤ c) : ∀ N : ℕ, ∀ r ∈ maximalIdeal R.R ^ N, ‖x r‖ ≤ c ^ N := by
  have hadd : ∀ (d : ℝ) a b, ‖x a‖ ≤ d → ‖x b‖ ≤ d → ‖x (a + b)‖ ≤ d := fun d a b ha hb => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  have h2 : ∀ r ∈ maximalIdeal R.R, ‖x r‖ ≤ c := fun r hr => by
    rw [← hs] at hr
    induction hr using Submodule.span_induction with
    | mem y hy => exact hc y hy
    | zero => simpa
    | add a b _ _ ha hb => exact hadd _ _ _ ha hb
    | smul a b _ hb =>
      rw [smul_eq_mul, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pt_le R x a)).trans hb
  intro N
  induction N with
  | zero => exact fun r _ => by simpa using pt_le R x r
  | succ N ih =>
    intro r hr
    rw [pow_succ] at hr ⊢
    refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) (hadd _)
    rw [map_mul, norm_mul]
    exact mul_le_mul (ih a ha) (h2 b hb) (norm_nonneg _) (pow_nonneg h0 _)

theorem zero_of_pow {d q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (hd : 0 ≤ d) (h : ∀ N : ℕ, d ≤ q ^ N) : d = 0 :=
  le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1) h) hd

theorem ent_pt {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρ : Rep m R.R} {z : Pt R} {τ : Rep m (Ol l)}
    (hz : IsPt H ρ (z : R.R →+* Ql l) τ) {g : G} (hg : g ∈ H) (a a' : Fin m) :
    z (((ρ g).val - 1) a a') = ((((τ g).val - 1) a a' : Ol l) : Ql l) := by
  have h1 := GluingFromLocalFamily.ent (z : R.R →+* Ql l) ρ g a a'
  have h2 := GluingFromLocalFamily.ent (algebraMap (Ol l) (Ql l)) τ g a a'
  have h3 : push (z : R.R →+* Ql l) ρ g = push (algebraMap (Ol l) (Ql l)) τ g := hz g hg
  rw [h3] at h1
  exact h1.symm.trans h2

theorem points_eq_on_dilation_coords {c : ℕ} {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρ : Rep m R.R} {z z' : Pt R} {τ : Rep m (Ol l)}
    (hz : IsPt H ρ (z : R.R →+* Ql l) τ) (hz' : IsPt H ρ (z' : R.R →+* Ql l) τ) {w : R.R}
    (hw : w ∈ DilationRingStatements.DilatedCoordinates c R H ρ) : z w = z' w := by
  obtain ⟨g, hg, a, a', e⟩ := hw
  have h := (congrArg z e).trans ((ent_pt hz hg a a').trans (ent_pt hz' hg a a').symm)
  rw [← e, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast] at h
  exact mul_left_cancel₀ (pow_ne_zero _ l_ne) h

theorem adj_eq {c : ℕ} {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρ : Rep m R.R} {z z' : Pt R} {τ : Rep m (Ol l)}
    (hz : IsPt H ρ (z : R.R →+* Ql l) τ) (hz' : IsPt H ρ (z' : R.R →+* Ql l) τ) {a : R.R}
    (ha : a ∈ Algebra.adjoin (OE E) (DilationRingStatements.DilatedCoordinates c R H ρ)) : z a = z' a :=
  (Algebra.adjoin_le (S := AlgHom.equalizer z z') fun _ hw => points_eq_on_dilation_coords hz hz' hw) ha

end AnalyticDilation
end FramedDeformation

namespace FramedDeformation
namespace AnalyticDilation
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

theorem norm_sub_le {u v : Ql l} : ‖u - v‖ ≤ max ‖u‖ ‖v‖ := by
  rw [sub_eq_add_neg, ← norm_neg v]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem pts_eq {c : ℕ} {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρ : Rep m R.R}
    (hgen : ∀ (f : R.R) (N : ℕ), ∃ a ∈ Algebra.adjoin (OE E) (DilationRingStatements.DilatedCoordinates c R H ρ),
      f - a ∈ maximalIdeal R.R ^ N) {z z' : Pt R} {τ : Rep m (Ol l)}
    (hz : IsPt H ρ (z : R.R →+* Ql l) τ) (hz' : IsPt H ρ (z' : R.R →+* Ql l) τ) : z = z' := by
  obtain ⟨c1, h1, h10, hc1⟩ := pt_pow R z
  obtain ⟨c2, h2, h20, hc2⟩ := pt_pow R z'
  ext f
  have key : ∀ N : ℕ, ‖z f - z' f‖ ≤ (max c1 c2) ^ N := fun N => by
    obtain ⟨a, ha, hfa⟩ := hgen f N
    have e : z f - z' f = z (f - a) - z' (f - a) := by
      rw [map_sub, map_sub, adj_eq hz hz' ha]; ring
    rw [e]
    exact norm_sub_le.trans (max_le ((hc1 N _ hfa).trans (pow_le_pow_left₀ h10 (le_max_left _ _) N))
      ((hc2 N _ hfa).trans (pow_le_pow_left₀ h20 (le_max_right _ _) N)))
  exact sub_eq_zero.1 (norm_eq_zero.1
    (zero_of_pow (le_max_of_le_left h10) (max_lt h1 h2) (norm_nonneg _) key))

theorem good_bd {lo hi : ℤ} {c : ℕ} {R : CompleteNoetherianLocalAlgebra E} {k : Fld} {P : Ideal Zb} {ρ : Rep m R.R} {z : Pt R}
    {τ : Rep m (Ol l)} (hτ : CrystallineJoinStatements.IsGoodWeightRangePoint lo hi c k P τ) (hz : IsPt (loc k P) ρ (z : R.R →+* Ql l) τ)
    {w : R.R} (hw : w ∈ DilationRingStatements.DilatedCoordinates c R (loc k P) ρ) : ‖z w‖ ≤ ‖(l : Ql l)‖ := by
  obtain ⟨g, hg, a, a', e⟩ := hw
  have h := (congrArg z e).trans (ent_pt hz hg a a')
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (hτ.2.2.2 g hg a a')
  rw [← ht, map_mul, map_pow, map_natCast] at h
  push_cast at h
  have hn := congrArg norm h
  simp only [norm_mul, norm_pow] at hn
  have ht1 : ‖(t : Ql l)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 t.2
  have hl : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 l_ne
  have : ‖(l : Ql l)‖ ^ c * ‖z w‖ ≤ ‖(l : Ql l)‖ ^ c * ‖(l : Ql l)‖ := by
    rw [hn, ← pow_succ]
    exact mul_le_of_le_one_left (pow_nonneg hl.le _) ht1
  exact le_of_mul_le_mul_left this (pow_pos hl c)

theorem unif_bd {lo hi : ℤ} {c : ℕ} {R : CompleteNoetherianLocalAlgebra E} {k : Fld} {P : Ideal Zb} {ρ : Rep m R.R} {z : Pt R}
    {τ : Rep m (Ol l)} {ϖ : OE E} {F : Finset R.R} (hF : (↑F : Set R.R) ⊆ DilationRingStatements.DilatedCoordinates c R (loc k P) ρ)
    (hm : maximalIdeal R.R = Ideal.span (insert (algebraMap (OE E) R.R ϖ) ↑F))
    (hτ : CrystallineJoinStatements.IsGoodWeightRangePoint lo hi c k P τ) (hz : IsPt (loc k P) ρ (z : R.R →+* Ql l) τ) :
    ∀ N : ℕ, ∀ r ∈ maximalIdeal R.R ^ N, ‖z r‖ ≤ (max ‖(ϖ : Ql l)‖ ‖(l : Ql l)‖) ^ N :=
  pow_bd R z _ hm.symm _ (le_max_of_le_left (norm_nonneg _)) fun y hy => by
    rcases hy with rfl | hy
    · rw [z.commutes]; exact le_max_left _ _
    · exact (good_bd hτ hz (hF hy)).trans (le_max_right _ _)

end AnalyticDilation
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace AnalyticDilation
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

def coeffFieldSubalgebra (E : Cf l) : Subalgebra (OE E) (Ql l) where
  carrier := (E : Set (Ql l))
  mul_mem' := fun ha hb => E.mul_mem ha hb
  add_mem' := fun ha hb => E.add_mem ha hb
  algebraMap_mem' := fun o => o.2.1

theorem one_mem_E (a a' : Fin m) : (1 : Matrix (Fin m) (Fin m) (Ql l)) a a' ∈ E := by
  rw [Matrix.one_apply]; split_ifs
  · exact E.one_mem
  · exact E.zero_mem

theorem point_apply_eq_inv_pow_mul_entry {c : ℕ} {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρ : Rep m R.R} {z : Pt R} {τ : Rep m (Ol l)}
    (hz : IsPt H ρ (z : R.R →+* Ql l) τ) {g : G} (hg : g ∈ H) {a a' : Fin m} {w : R.R}
    (e : (l : R.R) ^ c * w = ((ρ g).val - 1) a a') :
    z w = ((l : Ql l) ^ c)⁻¹ * ((gen τ g).val a a' - (1 : Matrix (Fin m) (Fin m) (Ql l)) a a') := by
  have h := (congrArg z e).trans (ent_pt hz hg a a')
  rw [map_mul, map_pow, map_natCast] at h
  have h2 := GluingFromLocalFamily.ent (algebraMap (Ol l) (Ql l)) τ g a a'
  have h3 : (((l : Ql l) ^ c) * z w) = ((gen τ g).val - 1) a a' := h.trans h2.symm
  rw [← Matrix.sub_apply, ← h3, inv_mul_cancel_left₀ (pow_ne_zero _ l_ne)]

theorem pt_mem_E {c : ℕ} {R : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρ : Rep m R.R}
    (hgen : ∀ (f : R.R) (N : ℕ), ∃ a ∈ Algebra.adjoin (OE E) (DilationRingStatements.DilatedCoordinates c R H ρ),
      f - a ∈ maximalIdeal R.R ^ N) {z : Pt R} {τ : Rep m (Ol l)}
    (hz : IsPt H ρ (z : R.R →+* Ql l) τ) (hE : ∀ g ∈ H, ∀ a a', (gen τ g).val a a' ∈ E)
    (fE : FiniteDimensional ℚ_[l] E) (f : R.R) : z f ∈ E := by
  have hadj : ∀ a ∈ Algebra.adjoin (OE E) (DilationRingStatements.DilatedCoordinates c R H ρ), z a ∈ E := fun a ha =>
    (Algebra.adjoin_le (S := (coeffFieldSubalgebra E).comap z) (fun w hw => by
      obtain ⟨g, hg, a, a', e⟩ := hw
      show z w ∈ E
      rw [point_apply_eq_inv_pow_mul_entry hz hg e]
      exact E.mul_mem (E.inv_mem (pow_mem (E.natCast_mem l) c)) (E.sub_mem (hE g hg a a') (one_mem_E a a'))))
      ha
  have : FiniteDimensional ℚ_[l] (Subalgebra.toSubmodule E.toSubalgebra) := fE
  have hcl := Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule E.toSubalgebra)
  show z f ∈ ((Subalgebra.toSubmodule E.toSubalgebra : Submodule ℚ_[l] (Ql l)) : Set (Ql l))
  obtain ⟨c1, h1, h10, hc1⟩ := pt_pow R z
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε h1
  obtain ⟨a, ha, hfa⟩ := hgen f N
  refine ⟨z a, hadj a ha, ?_⟩
  rw [dist_eq_norm, ← map_sub]
  exact (hc1 N _ hfa).trans_lt hN

def toIntegralPoint {R : CompleteNoetherianLocalAlgebra E} (z : Pt R) (h : ∀ f, z f ∈ OE E) : OPt R where
  toFun f := ⟨z f, h f⟩
  map_one' := Subtype.ext (map_one z)
  map_mul' a b := Subtype.ext (map_mul z a b)
  map_zero' := Subtype.ext (map_zero z)
  map_add' a b := Subtype.ext (map_add z a b)
  commutes' o := Subtype.ext (z.commutes o)

theorem toIntegralPoint_pt {R : CompleteNoetherianLocalAlgebra E} (z : Pt R) (h : ∀ f, z f ∈ OE E) : (toIntegralPoint z h).pt = z :=
  AlgHom.ext fun _ => rfl

end AnalyticDilation
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace AnalyticDilation
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

theorem algebraMap_padicComplex_eq_coe (q : Ql l) : algebraMap (Ql l) ℂ_[l] q = (q : ℂ_[l]) := rfl

theorem point_eval_mem_of_entries_mem {lo hi : ℤ} {c : ℕ} {R : CompleteNoetherianLocalAlgebra E} {k : Fld} {P : Ideal Zb} {ρ : Rep m R.R}
    (hgen : ∀ (f : R.R) (N : ℕ), ∃ a ∈ Algebra.adjoin (OE E) (DilationRingStatements.DilatedCoordinates c R (loc k P) ρ),
      f - a ∈ maximalIdeal R.R ^ N) {ϖ : OE E} {F : Finset R.R}
    (hF : (↑F : Set R.R) ⊆ DilationRingStatements.DilatedCoordinates c R (loc k P) ρ)
    (hm : maximalIdeal R.R = Ideal.span (insert (algebraMap (OE E) R.R ϖ) ↑F)) (hϖ : ‖(ϖ : Ql l)‖ < 1)
    (X : Type) (𝒜 : Subalgebra (Ql l) (X → ℂ_[l])) (τ : X → Rep m (Ol l)) (z : X → Pt R)
    (hcl : LocalLiftingRing.Closed 𝒜) (hx : ∀ x, CrystallineJoinStatements.IsGoodWeightRangePoint lo hi c k P (τ x) ∧ IsPt (loc k P) ρ (z x : R.R →+* Ql l) (τ x))
    (hent : ∀ g ∈ loc k P, ∀ a a', (fun x => (((gen (τ x) g).val a a' : Ql l) : ℂ_[l])) ∈ 𝒜)
    (f : R.R) : (fun x => ((z x f : Ql l) : ℂ_[l])) ∈ 𝒜 := by
  have hadj : ∀ a ∈ Algebra.adjoin (OE E) (DilationRingStatements.DilatedCoordinates c R (loc k P) ρ),
      (fun x => ((z x a : Ql l) : ℂ_[l])) ∈ 𝒜 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨g, hg, a, a', e⟩ := hw
      have : (fun x => ((z x w : Ql l) : ℂ_[l])) = ((l : Ql l) ^ c)⁻¹ •
          ((fun x => (((gen (τ x) g).val a a' : Ql l) : ℂ_[l])) -
            algebraMap (Ql l) (X → ℂ_[l]) ((1 : Matrix (Fin m) (Fin m) (Ql l)) a a')) := by
        funext x
        rw [point_apply_eq_inv_pow_mul_entry (hx x).2 hg e]
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.algebraMap_apply, Algebra.smul_def, algebraMap_padicComplex_eq_coe,
          UniformSpace.Completion.coe_mul, UniformSpace.Completion.coe_sub]
      rw [this]
      exact 𝒜.smul_mem (𝒜.sub_mem (hent g hg a a') (𝒜.algebraMap_mem _)) _
    | algebraMap o =>
      have : (fun x => ((z x (algebraMap (OE E) R.R o) : Ql l) : ℂ_[l])) =
          algebraMap (Ql l) (X → ℂ_[l]) (o : Ql l) := by
        funext x
        rw [(z x).commutes]
        rfl
      rw [this]
      exact 𝒜.algebraMap_mem _
    | add a b _ _ ha hb =>
      have : (fun x => ((z x (a + b) : Ql l) : ℂ_[l])) =
          (fun x => ((z x a : Ql l) : ℂ_[l])) + (fun x => ((z x b : Ql l) : ℂ_[l])) := by
        funext x
        simp only [map_add, Pi.add_apply, UniformSpace.Completion.coe_add]
      rw [this]
      exact 𝒜.add_mem ha hb
    | mul a b _ _ ha hb =>
      have : (fun x => ((z x (a * b) : Ql l) : ℂ_[l])) =
          (fun x => ((z x a : Ql l) : ℂ_[l])) * (fun x => ((z x b : Ql l) : ℂ_[l])) := by
        funext x
        simp only [map_mul, Pi.mul_apply, UniformSpace.Completion.coe_mul]
      rw [this]
      exact 𝒜.mul_mem ha hb
  apply hcl
  intro ε hε
  have hq1 : max ‖(ϖ : Ql l)‖ ‖(l : Ql l)‖ < 1 := max_lt hϖ norm_l
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hq1
  obtain ⟨a, ha, hfa⟩ := hgen f N
  refine ⟨_, hadj a ha, fun x => ?_⟩
  show ‖((z x f : Ql l) : ℂ_[l]) - ((z x a : Ql l) : ℂ_[l])‖ ≤ ε
  rw [← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends, ← map_sub]
  exact (unif_bd hF hm (hx x).1 (hx x).2 N _ hfa).trans hN.le

end AnalyticDilation

theorem AnalyticDilation.dil_of (h : DilationRingStatements.DilCore) : DilationGlobalStatements.Dil := fun l _ m lo hi c k P hlh hat => by
  obtain ⟨E₁, f₁, hL⟩ := largeEx l k P hat.1
  refine ⟨E₁, f₁, fun E hE fE => ?_⟩
  obtain ⟨R, ρ, hF, hgen, ⟨ϖ, F, hϖ, hFZ, hm⟩, hpt⟩ :=
    h l m lo hi c k P hlh hat E fE fun j hj a ha => hE (hL j hj a ha)
  refine ⟨R, ρ, hF, fun z z' τ hz hz' => AnalyticDilation.pts_eq hgen hz hz', hpt, fun τ hτ hE' => ?_,
    fun X 𝒜 τ z hcl hx hent f => AnalyticDilation.point_eval_mem_of_entries_mem hgen hFZ hm hϖ X 𝒜 τ z hcl hx hent f⟩
  obtain ⟨z, hz⟩ := hpt τ hτ
  refine ⟨AnalyticDilation.toIntegralPoint z fun f => mem_coefficientRing_iff.2 ⟨AnalyticDilation.pt_mem_E hgen hz hE' fE f, pt_le R z f⟩, ?_⟩
  rw [AnalyticDilation.toIntegralPoint_pt]
  exact hz

end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace BlockLiftStatements

def blk {m : ℕ} {A : Type} (M : Matrix (Fin (m + m)) (Fin (m + m)) A) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) A :=
  M.submatrix finSumFinEquiv finSumFinEquiv

def GoodPointLift : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (k : Fld) (P : Ideal Zb)
  (τ : Rep m (Ol l)), CrystallineJoinStatements.IsGoodWeightRangePoint lo hi c k P τ →
  ∃ σ : Rep (m + m) (Ol l), σ ∈ Lifts (loc k P) (fun _ => 1) ∧ ∀ g ∈ loc k P,
    (blk (gen σ g).val).toBlocks₁₁ = (gen τ g).val ∧
    (l : Ql l) ^ c • (blk (gen σ g).val).toBlocks₁₂ = (gen τ g).val - 1 ∧
    (blk (gen σ g).val).toBlocks₂₁ = 0 ∧ (blk (gen σ g).val).toBlocks₂₂ = 1

def MaxGen : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R : CompleteNoetherianLocalAlgebra E) (S : Set R.R),
  FiniteDimensional ℚ_[l] E → S ⊆ maximalIdeal R.R →
  (∀ (f : R.R) (N : ℕ), ∃ a ∈ Algebra.adjoin (OE E) S, f - a ∈ maximalIdeal R.R ^ N) →
  ∃ (ϖ : OE E) (F : Finset R.R), ‖(ϖ : Ql l)‖ < 1 ∧ (↑F : Set R.R) ⊆ S ∧
    maximalIdeal R.R = Ideal.span (insert (algebraMap (OE E) R.R ϖ) ↑F)

end BlockLiftStatements
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace TriangularBlockAlgebra
open BlockLiftStatements
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem blk_mul {m : ℕ} {A : Type} [CommRing A] (M N : Matrix (Fin (m + m)) (Fin (m + m)) A) :
    blk (M * N) = blk M * blk N :=
  (Matrix.submatrix_mul_equiv M N _ finSumFinEquiv _).symm

theorem blk_map {m : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (M : Matrix (Fin (m + m)) (Fin (m + m)) A) : blk (M.map f) = (blk M).map f := rfl

theorem blk_one {m : ℕ} {A : Type} [CommRing A] : blk (1 : Matrix (Fin (m + m)) (Fin (m + m)) A) = 1 :=
  Matrix.submatrix_one_equiv _

theorem mul₁₁ {m : ℕ} {A : Type} [CommRing A] (X Y : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) A) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ + X.toBlocks₁₂ * Y.toBlocks₂₁ := by
  ext i j; simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.mul_apply,
    Fintype.sum_sum_type]

theorem mul₁₂ {m : ℕ} {A : Type} [CommRing A] (X Y : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) A) :
    (X * Y).toBlocks₁₂ = X.toBlocks₁₁ * Y.toBlocks₁₂ + X.toBlocks₁₂ * Y.toBlocks₂₂ := by
  ext i j; simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply,
    Fintype.sum_sum_type]

theorem over_one (k : Fld) (hk : FiniteDimensional ℚ k) (H : Subgroup G) (n : ℕ) :
    Over E H (fun _ => (1 : GL (Fin n) (kl l))) := by
  refine ⟨fun _ _ _ _ => (mul_one _).symm, ⟨k, hk, fun _ _ _ => rfl⟩, fun g _ i j => ?_⟩
  by_cases h : i = j
  · exact ⟨1, by simp [h]⟩
  · exact ⟨0, by simp [h]⟩

theorem ent_mem {n : ℕ} {H : Subgroup G} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
    (h : IsLift E H (fun _ => (1 : GL (Fin n) (kl l))) (maximalIdeal R.R) ρ) {g : G} (hg : g ∈ H)
    (i j : Fin n) : ((ρ g).val - 1) i j ∈ maximalIdeal R.R := by
  obtain ⟨o, h1, h2⟩ := h.red g hg i j
  rw [Matrix.sub_apply]
  by_cases e : i = j
  · subst e
    have : rs E (o - 1) = 0 := by simp [h2]
    have h3 := R.lam _ (coefficientResidue_eq_zero_iff.1 this)
    rw [map_sub, map_one] at h3
    simpa using add_mem h1 h3
  · have : rs E o = 0 := by simp [h2, e]
    have h3 := R.lam _ (coefficientResidue_eq_zero_iff.1 this)
    simpa [e] using add_mem h1 h3

end TriangularBlockAlgebra
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace BlockEntryFormulas
open BlockLiftStatements TriangularBlockAlgebra
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem e11 {A : Type} [CommRing A] (M : Matrix (Fin (m + m)) (Fin (m + m)) A) (a b : Fin m) :
    (blk M).toBlocks₁₁ a b - (1 : Matrix (Fin m) (Fin m) A) a b =
      (M - 1) (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inl b)) := by
  simp [blk, Matrix.toBlocks₁₁, Matrix.one_apply]

theorem e22 {A : Type} [CommRing A] (M : Matrix (Fin (m + m)) (Fin (m + m)) A) (a b : Fin m) :
    (blk M).toBlocks₂₂ a b - (1 : Matrix (Fin m) (Fin m) A) a b =
      (M - 1) (finSumFinEquiv (.inr a)) (finSumFinEquiv (.inr b)) := by
  simp [blk, Matrix.toBlocks₂₂, Matrix.one_apply]

theorem e12 {A : Type} [CommRing A] (M : Matrix (Fin (m + m)) (Fin (m + m)) A) (a b : Fin m) :
    (blk M).toBlocks₁₂ a b = (M - 1) (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inr b)) := by
  simp [blk, Matrix.toBlocks₁₂, Matrix.one_apply, Fin.ext_iff]
  rw [if_neg (by omega), sub_zero]

theorem e21 {A : Type} [CommRing A] (M : Matrix (Fin (m + m)) (Fin (m + m)) A) (a b : Fin m) :
    (blk M).toBlocks₂₁ a b = (M - 1) (finSumFinEquiv (.inr a)) (finSumFinEquiv (.inl b)) := by
  simp [blk, Matrix.toBlocks₂₁, Matrix.one_apply, Fin.ext_iff]
  rw [if_neg (by omega), sub_zero]

end BlockEntryFormulas
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace BlockQuotientRepresentation
open BlockLiftStatements TriangularBlockAlgebra BlockEntryFormulas
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def gens (c : ℕ) (H : Subgroup G) {T : CompleteNoetherianLocalAlgebra E} (ρ : Rep (m + m) T.R) : Set T.R :=
  {r | ∃ g ∈ H, ∃ a b, r = (blk (ρ g).val).toBlocks₁₁ a b - (1 : Matrix (Fin m) (Fin m) T.R) a b -
      (l : T.R) ^ c * (blk (ρ g).val).toBlocks₁₂ a b ∨ r = (blk (ρ g).val).toBlocks₂₁ a b ∨
      r = (blk (ρ g).val).toBlocks₂₂ a b - (1 : Matrix (Fin m) (Fin m) T.R) a b}

theorem gens_le (c : ℕ) {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} {ρ : Rep (m + m) T.R}
    (hρ : IsLift E H (fun _ => 1) (maximalIdeal T.R) ρ) :
    Ideal.span (gens c H ρ) ≤ maximalIdeal T.R := by
  rw [Ideal.span_le]
  rintro r ⟨g, hg, a, b, h | h | h⟩ <;> subst h
  · rw [e11]
    exact sub_mem (ent_mem hρ hg _ _) (Ideal.mul_mem_left _ _ (by rw [e12]; exact ent_mem hρ hg _ _))
  · rw [e21]; exact ent_mem hρ hg _ _
  · rw [e22]; exact ent_mem hρ hg _ _

def pq (c : ℕ) (H : Subgroup G) {T : CompleteNoetherianLocalAlgebra E} (ρ : Rep (m + m) T.R) : Rep (m + m) (T.R ⧸ Ideal.span (gens c H ρ)) :=
  push (Ideal.Quotient.mk _) ρ

def QuotientUpperLeftBlock (c : ℕ) (H : Subgroup G) {T : CompleteNoetherianLocalAlgebra E} (ρ : Rep (m + m) T.R) (g : G) :
    Matrix (Fin m) (Fin m) (T.R ⧸ Ideal.span (gens c H ρ)) := (blk (pq c H ρ g).val).toBlocks₁₁

def QuotientUpperRightBlock (c : ℕ) (H : Subgroup G) {T : CompleteNoetherianLocalAlgebra E} (ρ : Rep (m + m) T.R) (g : G) :
    Matrix (Fin m) (Fin m) (T.R ⧸ Ideal.span (gens c H ρ)) := (blk (pq c H ρ g).val).toBlocks₁₂

section
variable (c : ℕ) {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} (ρ : Rep (m + m) T.R) {g : G}

theorem q21 (hg : g ∈ H) : (blk (pq c H ρ g).val).toBlocks₂₁ = 0 := by
  ext a b
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨g, hg, a, b, Or.inr (Or.inl rfl)⟩)

theorem q22 (hg : g ∈ H) : (blk (pq c H ρ g).val).toBlocks₂₂ = 1 := by
  ext a b
  have h := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (s := gens c H ρ)
    ⟨g, hg, a, b, Or.inr (Or.inr rfl)⟩)
  rw [map_sub] at h
  have e : (Ideal.Quotient.mk (Ideal.span (gens c H ρ))) ((1 : Matrix (Fin m) (Fin m) T.R) a b) =
      (1 : Matrix (Fin m) (Fin m) _) a b := by
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [e] at h
  exact sub_eq_zero.1 h

theorem q11 (hg : g ∈ H) (a b : Fin m) : QuotientUpperLeftBlock c H ρ g a b - (1 : Matrix (Fin m) (Fin m) _) a b =
    (l : T.R ⧸ Ideal.span (gens c H ρ)) ^ c * QuotientUpperRightBlock c H ρ g a b := by
  have h := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (s := gens c H ρ)
    ⟨g, hg, a, b, Or.inl rfl⟩)
  rw [map_sub, map_sub, map_mul, map_pow, map_natCast] at h
  have e : (Ideal.Quotient.mk (Ideal.span (gens c H ρ))) ((1 : Matrix (Fin m) (Fin m) T.R) a b) =
      (1 : Matrix (Fin m) (Fin m) _) a b := by
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [e] at h
  exact sub_eq_zero.1 h

theorem blk_eq (hg : g ∈ H) : blk (pq c H ρ g).val = Matrix.fromBlocks (QuotientUpperLeftBlock c H ρ g) (QuotientUpperRightBlock c H ρ g) 0 1 := by
  rw [← q21 c ρ hg, ← q22 c ρ hg, QuotientUpperLeftBlock, QuotientUpperRightBlock, Matrix.fromBlocks_toBlocks]

theorem det_unit (hg : g ∈ H) : IsUnit (QuotientUpperLeftBlock c H ρ g).det := by
  have h1 : (blk (pq c H ρ g).val).det = (pq c H ρ g).val.det := Matrix.det_submatrix_equiv_self _ _
  have h3 := (Matrix.isUnit_iff_isUnit_det _).1 (pq c H ρ g).isUnit
  rwa [← h1, blk_eq c ρ hg, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at h3

end

def upperLeftBlockRep (c : ℕ) (H : Subgroup G) {T : CompleteNoetherianLocalAlgebra E} (ρ : Rep (m + m) T.R) : Rep m (T.R ⧸ Ideal.span (gens c H ρ)) :=
  fun g => if h : IsUnit (QuotientUpperLeftBlock c H ρ g).det then ((Matrix.isUnit_iff_isUnit_det _).2 h).unit else 1

theorem upperLeftBlockRep_val (c : ℕ) {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} (ρ : Rep (m + m) T.R) {g : G} (hg : g ∈ H) :
    (upperLeftBlockRep c H ρ g).val = QuotientUpperLeftBlock c H ρ g := by
  simp [upperLeftBlockRep, dif_pos (det_unit c ρ hg)]

end BlockQuotientRepresentation
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace BlockQuotientLift
open BlockLiftStatements TriangularBlockAlgebra BlockEntryFormulas BlockQuotientRepresentation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def R1 (c : ℕ) {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} {ρ : Rep (m + m) T.R}
    (hρ : IsLift E H (fun _ => 1) (maximalIdeal T.R) ρ) : CompleteNoetherianLocalAlgebra E :=
  quotientCompleteLocal T (Ideal.span (gens c H ρ)) (gens_le c hρ)

section
variable (c : ℕ) {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} {ρ : Rep (m + m) T.R}
  (hρ : IsLift E H (fun _ => 1) (maximalIdeal T.R) ρ)

theorem mk_max {r : T.R} (h : r ∈ maximalIdeal T.R) :
    Ideal.Quotient.mk (Ideal.span (gens c H ρ)) r ∈ maximalIdeal (R1 c hρ).R := by
  exact (Ideal.ext_iff.1 (quot_max T _ (gens_le c hρ)) _).2 (Ideal.mem_map_of_mem _ h)

theorem upperLeftBlockRep_sub_one_apply {g : G} (hg : g ∈ H) (a b : Fin m) :
    ((upperLeftBlockRep c H ρ g).val - 1) a b = ((pq c H ρ g).val - 1) (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inl b)) := by
  rw [Matrix.sub_apply, upperLeftBlockRep_val c ρ hg, QuotientUpperLeftBlock, e11]

theorem upperLeftBlockRep_sub_one_mem_maximalIdeal {g : G} (hg : g ∈ H) (a b : Fin m) :
    ((upperLeftBlockRep c H ρ g).val - 1) a b ∈ maximalIdeal (R1 c hρ).R := by
  rw [upperLeftBlockRep_sub_one_apply c hg]
  have := mk_max c hρ (ent_mem hρ hg (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inl b)))
  convert this using 1
  simp only [pq, Matrix.sub_apply, push_val_apply, map_sub]
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

include hρ in
theorem upperLeftBlockRep_isHom : IsHom H (upperLeftBlockRep c H ρ) := fun a ha b hb => by
  apply Units.ext
  have hp := LocalLiftingRing.IsHom.isHom_push₂ (Ideal.Quotient.mk (Ideal.span (gens c H ρ))) hρ.hom a ha b hb
  rw [Units.val_mul, upperLeftBlockRep_val c ρ (mul_mem ha hb), upperLeftBlockRep_val c ρ ha, upperLeftBlockRep_val c ρ hb, QuotientUpperLeftBlock, QuotientUpperLeftBlock, QuotientUpperLeftBlock]
  change (blk (pq c H ρ (a * b)).val).toBlocks₁₁ = _
  rw [show pq c H ρ (a * b) = pq c H ρ a * pq c H ρ b from hp, Units.val_mul, blk_mul, mul₁₁,
    q21 c ρ hb, Matrix.mul_zero, add_zero]

theorem upperLeftBlockRep_cont : Cont H (maximalIdeal (R1 c hρ).R) (upperLeftBlockRep c H ρ) := fun N => by
  obtain ⟨U, hU, h⟩ := LocalLiftingRing.Cont.push (Ideal.Quotient.mk (Ideal.span (gens c H ρ)))
    (𝔟 := maximalIdeal (R1 c hρ).R) (fun a ha => mk_max c hρ ha) hρ.cont N
  exact ⟨U, hU, fun g hgU hg a b => by erw [upperLeftBlockRep_sub_one_apply c hg]; exact h g hgU hg _ _⟩

theorem upperLeftBlockRep_isLift : IsLift E H (fun _ => 1) (maximalIdeal (R1 c hρ).R) (upperLeftBlockRep c H ρ) := by
  refine ⟨upperLeftBlockRep_isHom c hρ, upperLeftBlockRep_cont c hρ, fun g hg a b => ⟨if a = b then 1 else 0, ?_, ?_⟩⟩
  · have := upperLeftBlockRep_sub_one_mem_maximalIdeal c hρ hg a b
    rw [Matrix.sub_apply, Matrix.one_apply] at this
    split_ifs at this ⊢ with h
    · simp only [map_one]; exact this
    · simp only [map_zero, sub_zero] at this ⊢; exact this
  · split_ifs with h <;> simp [h]

theorem upperLeftBlockRep_sub_one_eq_pow_mul {g : G} (hg : g ∈ H) (a b : Fin m) :
    ((upperLeftBlockRep c H ρ g).val - 1) a b = (l : T.R ⧸ Ideal.span (gens c H ρ)) ^ c * QuotientUpperRightBlock c H ρ g a b := by
  rw [Matrix.sub_apply, upperLeftBlockRep_val c ρ hg]; exact q11 c ρ hg a b

end

end BlockQuotientLift
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace PointCongruencePushforward
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem push_push {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C)
    (ρ : Rep m A) (x : G) : push g (push f ρ) x = push (g.comp f) ρ x :=
  Units.ext (by ext i j; rfl)

theorem sub_one_push {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ρ : Rep m A) (g : G)
    (i j : Fin m) : ((push f ρ g).val - 1) i j = f (((ρ g).val - 1) i j) := by
  by_cases h : i = j <;> simp [LocalLiftingRing.push_val, Matrix.sub_apply, h]

theorem hom_push {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {H : Subgroup G}
    {ρ : Rep m A} (h : IsHom H ρ) : IsHom H (push f ρ) := fun a ha b hb => by
  simp only [LocalLiftingRing.push, h a ha b hb, map_mul]

theorem span_push {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {c : ℕ} {x : A}
    (h : x ∈ Ideal.span {(l : A) ^ c}) : f x ∈ Ideal.span {(l : B) ^ c} := by
  have := Ideal.mem_map_of_mem f h
  rwa [Ideal.map_span, Set.image_singleton, map_pow, map_natCast] at this

theorem cont_push {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) {H : Subgroup G} {ρ : Rep m A.R}
    (h : Cont H (maximalIdeal A.R) ρ) : Cont H (maximalIdeal B.R) (push (f : A.R →+* B.R) ρ) := by
  intro N
  obtain ⟨U, hU, hs⟩ := h N
  refine ⟨U, hU, fun g hg hH i j => ?_⟩
  rw [sub_one_push]
  have hle : (maximalIdeal A.R ^ N).map (f : A.R →+* B.R) ≤ maximalIdeal B.R ^ N := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun r hr => Ideal.mem_comap.2 (LocalLiftingRing.A.map_max f hr)) N
  exact hle (Ideal.mem_map_of_mem _ (hs g hg hH i j))

theorem max_of_norm (B : CompleteNoetherianLocalAlgebra E) (b : OPt B) {r : B.R} (h : ‖((b r : OE E) : Ql l)‖ < 1) :
    r ∈ maximalIdeal B.R := by
  by_contra hr
  have u : IsUnit r := notMem_maximalIdeal.1 hr
  exact (LocalLiftingRing.unit_iff.1 (u.map b)) h

theorem l_ne_pt {B : CompleteNoetherianLocalAlgebra E} (b : OPt B) : (l : B.R) ≠ 0 := by
  intro h
  have := congrArg (fun z => ((b z : OE E) : Ql l)) h
  simp [(Fact.out : l.Prime).ne_zero] at this

theorem ker_le_max {B : CompleteNoetherianLocalAlgebra E} (b : OPt B) : RingHom.ker (b : B.R →+* OE E) ≤ maximalIdeal B.R :=
  fun r hr => max_of_norm B b (by
    rw [RingHom.mem_ker] at hr
    rw [show b r = 0 from hr]; simp)

theorem cong_of_pt (B : CompleteNoetherianLocalAlgebra E) (b : OPt B) {H : Subgroup G} {s : Rep m B.R} {σ : Rep m (Ol l)} {c : ℕ}
    (hp : IsPt H s (b.pt : B.R →+* Ql l) σ)
    (hσ : ∀ g ∈ H, ∀ a a', ((σ g).val - 1) a a' ∈ Ideal.span {(l : Ol l) ^ (c + 1)})
    (hs : ∀ g ∈ H, ∀ a a', ((s g).val - 1) a a' ∈ Ideal.span {(l : B.R) ^ c}) :
    ∀ g ∈ H, ∀ a a', ((s g).val - 1) a a' ∈ Ideal.span {(l : B.R) ^ c} * maximalIdeal B.R := by
  intro g hg a a'
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (hs g hg a a')
  obtain ⟨t', ht'⟩ := Ideal.mem_span_singleton'.1 (hσ g hg a a')
  have key : (b.pt : B.R →+* Ql l) (((s g).val - 1) a a') = (t' : Ql l) * (l : Ql l) ^ (c + 1) := by
    have : ((push (b.pt : B.R →+* Ql l) s g).val - 1) a a' = ((gen σ g).val - 1) a a' := by
      rw [hp g hg]
    rw [sub_one_push] at this
    rw [this, show gen σ g = push (algebraMap (Ol l) (Ql l)) σ g from rfl, sub_one_push, ← ht']
    simp
  have hl : ‖(l : Ql l)‖ < 1 := LocalLiftingRing.norm_l
  have hl0 : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 LocalLiftingRing.l_ne
  have ht1 : ‖(t' : Ql l)‖ ≤ 1 := by
    have := t'.2
    rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe] at this
    exact this
  have hbt : ‖((b t : OE E) : Ql l)‖ < 1 := by
    have e2 : (b.pt : B.R →+* Ql l) (((s g).val - 1) a a') = ((b t : OE E) : Ql l) * (l : Ql l) ^ c := by
      rw [← ht, map_mul, map_pow, map_natCast]; rfl
    rw [key] at e2
    have := congrArg norm e2
    rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_succ] at this
    have hc : 0 < ‖(l : Ql l)‖ ^ c := pow_pos hl0 c
    have h3 : ‖((b t : OE E) : Ql l)‖ = ‖(t' : Ql l)‖ * ‖(l : Ql l)‖ :=
      mul_right_cancel₀ hc.ne' (by rw [← this]; ring)
    rw [h3]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht1) hl
  rw [← ht, mul_comm t]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (max_of_norm B b hbt)

end PointCongruencePushforward
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation
namespace GoodPointLiftProof
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem norm_lt : ‖(l : Ql l)‖ < 1 := by
  have : (l : Ql l) = ((l : ℚ_[l]) : Ql l) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

theorem prime_cast_integers_ne_zero : (l : Ol l) ≠ 0 := fun h =>
  (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero : (l : Ql l) ≠ 0) (by simpa using congrArg Subtype.val h)

theorem l_max : (l : Ol l) ∈ maximalIdeal (Ol l) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h1 := congrArg (fun x : Ol l => ‖(x : Ql l)‖) hv
  simp only [MulMemClass.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at h1
  have h2 := WeightBoxInvariance.norm_le v
  have h3 : ‖((l : Ol l) : Ql l)‖ < 1 := by simpa using (norm_lt (l := l))
  nlinarith [norm_nonneg ((l : Ol l) : Ql l), norm_nonneg (v : Ql l)]

def DividedRepDifference (τ : Rep m (Ol l)) (c : ℕ) (g : G) : Matrix (Fin m) (Fin m) (Ol l) := fun a b =>
  if h : (l : Ol l) ^ c ∣ ((τ g).val - 1) a b then h.choose else 0

theorem dividedRepDifference_spec {τ : Rep m (Ol l)} {c : ℕ} {g : G}
    (h : ∀ a a', ((τ g).val - 1) a a' ∈ Ideal.span {(l : Ol l) ^ (c + 1)}) (a b : Fin m) :
    (l : Ol l) ^ c * DividedRepDifference τ c g a b = ((τ g).val - 1) a b ∧ (l : Ol l) ∣ DividedRepDifference τ c g a b := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (h a b)
  have hd : (l : Ol l) ^ c ∣ ((τ g).val - 1) a b := ⟨l * y, by rw [hy]; ring⟩
  have hs := hd.choose_spec
  simp only [DividedRepDifference, dif_pos hd]
  refine ⟨hs.symm, ⟨y, mul_left_cancel₀ (pow_ne_zero c prime_cast_integers_ne_zero) ?_⟩⟩
  rw [← hs, hy]; ring

theorem pow_smul_dividedRepDifference {τ : Rep m (Ol l)} {c : ℕ} {g : G}
    (h : ∀ a a', ((τ g).val - 1) a a' ∈ Ideal.span {(l : Ol l) ^ (c + 1)}) :
    (l : Ol l) ^ c • DividedRepDifference τ c g = (τ g).val - 1 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  exact (dividedRepDifference_spec h a b).1

def DilationBlockMatrix (τ : Rep m (Ol l)) (c : ℕ) (g : G) : Matrix (Fin (m + m)) (Fin (m + m)) (Ol l) :=
  (Matrix.fromBlocks (τ g).val (DividedRepDifference τ c g) 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem isUnit_det_dilationBlockMatrix (τ : Rep m (Ol l)) (c : ℕ) (g : G) : IsUnit (DilationBlockMatrix τ c g).det := by
  rw [DilationBlockMatrix, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  exact Matrix.isUnits_det_units (τ g)

def DilationBlockLift (τ : Rep m (Ol l)) (c : ℕ) : Rep (m + m) (Ol l) := fun g => Matrix.nonsingInvUnit _ (isUnit_det_dilationBlockMatrix τ c g)

theorem val_eq_dilationBlockMatrix (τ : Rep m (Ol l)) (c : ℕ) (g : G) : (DilationBlockLift τ c g).val = DilationBlockMatrix τ c g := rfl

theorem dilationBlockMatrix_map {B : Type} [CommRing B] (f : Ol l →+* B) (τ : Rep m (Ol l)) (c : ℕ) (g : G) :
    (DilationBlockMatrix τ c g).map f = (Matrix.fromBlocks ((τ g).val.map f) ((DividedRepDifference τ c g).map f) 0 1).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [DilationBlockMatrix, ← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero f),
    Matrix.map_one _ (map_zero f) (map_one f)]

theorem blk_gen (τ : Rep m (Ol l)) (c : ℕ) (g : G) :
    BlockLiftStatements.blk (gen (DilationBlockLift τ c) g).val = Matrix.fromBlocks ((τ g).val.map (algebraMap (Ol l) (Ql l)))
      ((DividedRepDifference τ c g).map (algebraMap (Ol l) (Ql l))) 0 1 := by
  show ((DilationBlockMatrix τ c g).map (algebraMap (Ol l) (Ql l))).submatrix finSumFinEquiv finSumFinEquiv = _
  rw [dilationBlockMatrix_map, Matrix.submatrix_submatrix]
  simp

theorem pow_mul_coe_dividedRepDifference {τ : Rep m (Ol l)} {c : ℕ} {g : G}
    (h : ∀ a a', ((τ g).val - 1) a a' ∈ Ideal.span {(l : Ol l) ^ (c + 1)}) (a b : Fin m) :
    (l : Ql l) ^ c * ((DividedRepDifference τ c g a b : Ol l) : Ql l) = ((gen τ g).val - 1) a b := by
  have := congrArg (fun x : Ol l => (x : Ql l)) (dividedRepDifference_spec h a b).1
  by_cases e : a = b
  · subst e; simpa [gen, Matrix.one_apply] using this
  · simpa [gen, Matrix.one_apply, e] using this

theorem goodPointLift_holds : BlockLiftStatements.GoodPointLift := by
  intro l _ m lo hi c k P τ hG
  have hmod := hG.2.2.2
  have hrep := hG.2.1
  have hl0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  refine ⟨DilationBlockLift τ c, ⟨⟨fun a ha b hb => ?_, ?_⟩, fun g hg => ?_⟩, fun g hg => ?_⟩
  · have e1 : (τ (a * b)).val = (τ a).val * (τ b).val := by rw [hrep.1 a ha b hb]; rfl
    have e2 : DividedRepDifference τ c (a * b) = (τ a).val * DividedRepDifference τ c b + DividedRepDifference τ c a := by
      have hc : ((l : Ol l) ^ c) ≠ 0 := pow_ne_zero c prime_cast_integers_ne_zero
      apply smul_right_injective (Matrix (Fin m) (Fin m) (Ol l)) hc
      show (l : Ol l) ^ c • DividedRepDifference τ c (a * b) = (l : Ol l) ^ c • ((τ a).val * DividedRepDifference τ c b + DividedRepDifference τ c a)
      rw [smul_add, ← Matrix.mul_smul, pow_smul_dividedRepDifference (hmod _ (mul_mem ha hb)), pow_smul_dividedRepDifference (hmod a ha),
        pow_smul_dividedRepDifference (hmod b hb), e1, Matrix.mul_sub, Matrix.mul_one]
      abel
    apply Units.ext
    simp only [Units.val_mul, val_eq_dilationBlockMatrix, DilationBlockMatrix]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, e1, e2]
    simp
  · let F : Matrix (Fin m) (Fin m) (Ql l) → Matrix (Fin (m + m)) (Fin (m + m)) (Ql l) := fun A =>
      (Matrix.fromBlocks A (((l : Ql l) ^ c)⁻¹ • (A - 1)) 0 1).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm
    have hF : Continuous F := by
      refine Continuous.matrix_submatrix ?_ _ _
      exact Continuous.matrix_fromBlocks continuous_id
        (by fun_prop : Continuous fun A : Matrix (Fin m) (Fin m) (Ql l) => ((l : Ql l) ^ c)⁻¹ • (A - 1))
        continuous_const continuous_const
    refine (hF.comp_continuousOn hrep.2).congr fun g hg => ?_
    show (DilationBlockMatrix τ c g).map (algebraMap (Ol l) (Ql l)) = F (gen τ g).val
    rw [dilationBlockMatrix_map]
    have hz : (DividedRepDifference τ c g).map (algebraMap (Ol l) (Ql l)) = ((l : Ql l) ^ c)⁻¹ • ((gen τ g).val - 1) :=
      Matrix.ext fun a b => by
        rw [Matrix.smul_apply, ← pow_mul_coe_dividedRepDifference (hmod g hg) a b, smul_eq_mul,
          inv_mul_cancel_left₀ (pow_ne_zero _ hl0)]; rfl
    rw [hz]; rfl
  · apply Units.ext
    show (DilationBlockMatrix τ c g).map (residue (Ol l)) = 1
    rw [dilationBlockMatrix_map]
    have hA : (τ g).val.map (residue (Ol l)) = 1 := Matrix.ext fun a b => by
      have hx : ((τ g).val - 1) a b ∈ maximalIdeal (Ol l) := by
        obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (hmod g hg a b)
        rw [hy, pow_succ, mul_assoc]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ l_max)
      rw [Matrix.map_apply, show (τ g).val a b = ((τ g).val - 1) a b +
        (1 : Matrix (Fin m) (Fin m) (Ol l)) a b by simp, map_add, (residue_eq_zero_iff _).2 hx, zero_add]
      by_cases h : a = b <;> simp [Matrix.one_apply, h]
    have hZ : (DividedRepDifference τ c g).map (residue (Ol l)) = 0 := Matrix.ext fun a b => by
      rw [Matrix.map_apply, Matrix.zero_apply, residue_eq_zero_iff]
      obtain ⟨y, hy⟩ := (dividedRepDifference_spec (hmod g hg) a b).2
      rw [hy]; exact Ideal.mul_mem_right _ _ l_max
    rw [hA, hZ, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  · refine ⟨by rw [blk_gen, Matrix.toBlocks_fromBlocks₁₁]; rfl, ?_,
      by rw [blk_gen, Matrix.toBlocks_fromBlocks₂₁], by rw [blk_gen, Matrix.toBlocks_fromBlocks₂₂]⟩
    rw [blk_gen, Matrix.toBlocks_fromBlocks₁₂]
    exact Matrix.ext fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]; exact pow_mul_coe_dividedRepDifference (hmod g hg) a b

end GoodPointLiftProof
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace ArtinianFinitenessStatements

def ArtFin : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Type) [Fintype ι] (R : ι → CompleteNoetherianLocalAlgebra E) (N : ℕ)
  (B : Type) [CommRing B] [Algebra E B], FiniteDimensional ℚ_[l] E → LiftingRingComputation.IsArtinLocalAlgebra E B →
  ∀ (f : ∀ i, (R i).R →+* B) (z : Fin N → B),
    (∀ i, ∀ o : OE E, f i (algebraMap _ (R i).R o) = algebraMap E B ⟨o, o.2.1⟩) →
    (∀ (π : B →ₐ[E] E) k, ‖((π (z k) : E) : Ql l)‖ < 1) →
    ∃ (B₀ : CompleteNoetherianLocalAlgebra E) (j : B₀.R →+* B) (f₀ : ∀ i, (R i).R →ₐ[OE E] B₀.R) (z₀ : Fin N → B₀.R),
      Function.Injective j ∧ (∀ o : OE E, j (algebraMap _ B₀.R o) = algebraMap E B ⟨o, o.2.1⟩) ∧
      (∀ i, j.comp (f₀ i : (R i).R →+* B₀.R) = f i) ∧ (∀ k, j (z₀ k) = z k) ∧
      ∀ k, z₀ k ∈ maximalIdeal B₀.R

def HomFin : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (T : CompleteNoetherianLocalAlgebra E), FiniteDimensional ℚ_[l] E →
  ∃ h : ℕ, ∀ A : CompleteNoetherianLocalAlgebra E, maximalIdeal A.R ^ 2 = ⊥ → lam A = ⊥ →
    Nat.card A.R = Nat.card (rs E).range ^ 2 →
    (Set.univ : Set (T.R →ₐ[OE E] A.R)).Finite ∧
      (Set.univ : Set (T.R →ₐ[OE E] A.R)).ncard ≤ Nat.card (rs E).range ^ h

end ArtinianFinitenessStatements
end FramedDeformation
end
end
