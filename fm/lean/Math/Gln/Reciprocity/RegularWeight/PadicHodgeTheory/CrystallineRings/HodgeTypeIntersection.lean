import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.WeightRangeLaw
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.TransvectionPaths
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Ideal
open PerfectRingCohomology PerfectRingCohomology.CrystallineLiftingDimension AutomorphyLifting.X.TameUnipotentConjugacy

namespace FramedDeformation.BoxRingIntersection
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {E : Cf l} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl l)} {P : Ideal Zb} {k : Fld}

theorem core (S : UniversalLiftingRingData k P E ρb R ρ) (lo hi : ℤ) (hlh : lo ≤ hi) :
    ∃ (ι : Type) (_ : Finite ι) (h : ι → HodgeTateWeightFamily l) (I : ι → Ideal R.R),
      (∀ i, IsQuot (loc k P) R ρ (PadicHodge.D.S k k P (h i)) (I i)) ∧
      (∀ (x : PolarisedDeformation.Pt R) σ, IsPt (loc k P) ρ (x : R.R →+* Ql l) σ →
        (x ∈ PolarisedDeformation.V R (⨅ i, I i) ↔ AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi k P σ)) := by
  have fin := finEmb (p := l) (P := P) S.at'.1
  have := fin.to_subtype
  obtain ⟨b, hb⟩ : ∃ b : ℕ, lo + b = hi := ⟨(hi - lo).toNat, by omega⟩
  choose I q s _ using fun i : Emb l k P → Fin n → Fin (b + 1) => BreuilKisin.kisin_potentially_crystalline_lifting_rings n l k P E ρb R ρ (boxHodgeType lo i)
    S.at'.1 S.at'.2.1 S.at'.2.2 S.fd S.large S.univ k le_rfl S.at'.1
  refine ⟨_, inferInstance, fun i => boxHodgeType lo i, I, q, fun x σ hσ => ⟨fun hy => ?_, fun hS => ?_⟩⟩
  · obtain ⟨i, hi'⟩ := prime_inf (RingHom.ker_isPrime x) hy
    have e := ((q i).pts x σ hσ).1 hi'
    refine ⟨e.2, _, e.1, fun j hj a ha => ?_⟩
    rw [boxHodgeType, dif_pos hj] at ha
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
    have := (i (restrictedEmbedding₂ hj) c).isLt
    omega
  · obtain ⟨c, M, d, hM⟩ := hS
    choose i hi' using fun τ : Emb l k P => ex_sh (n := n) (b := b) (lo := lo) (M := M (ext k P τ)) (by
      obtain ⟨M', a, a'⟩ := ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (d.2 _ (ext_spec τ.2).1).1).2 1
      rw [(d.2 _ (ext_spec τ.2).1).2.uniq a', a]) (fun a ha => by
        have := hM _ (ext_spec τ.2).1 a ha
        omega)
    refine (iInf_le _ i).trans (((q i).pts x σ hσ).2 (S_congr (fun j hj => ?_) _ ⟨d, c⟩))
    rw [boxHodgeType, dif_pos hj, ← hi']
    exact PadicHodge.laws'.dep n l k P _ M S.at' d.1.2.2.2 d _ _ hj (ext_spec (restrictedEmbedding₂ hj).2).1 fun a ha =>
      ((ext_spec (restrictedEmbedding₂ hj).2).2 ⟨a, ha⟩).symm

end FramedDeformation.BoxRingIntersection
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Ideal
open PerfectRingCohomology PerfectRingCohomology.CrystallineLiftingDimension

namespace FramedDeformation.BoxCuttingElement
variable {l : ℕ} [Fact l.Prime]

theorem cut : BoxLawStatements.BoxCutOutByIdeal := fun l _ m lo hi hlh k P E R ρ S => by
  obtain ⟨ι, _, h, I, -, e⟩ := BoxRingIntersection.core S lo hi hlh
  exact ⟨_, e⟩

theorem ex_f {E : Cf l} {R : CompleteNoetherianLocalAlgebra E} {ι : Type} [Finite ι] (I : ι → Ideal R.R) (y : PolarisedDeformation.Pt R) (i₀ : ι)
    (good : ∀ i, I i ≤ RingHom.ker y → I i₀ ≤ I i) :
    ∃ f : R.R, y f ≠ 0 ∧ ∀ x ∈ PolarisedDeformation.V R (⨅ i, I i), ∀ a ∈ I i₀, f * a ∈ RingHom.ker x := by
  classical
  have := Fintype.ofFinite ι
  have hb : ∀ i, ∃ f : R.R, (I i ≤ RingHom.ker y → f = 1) ∧ y f ≠ 0 ∧ (¬ I i ≤ RingHom.ker y → f ∈ I i) := by
    intro i
    by_cases hi : I i ≤ RingHom.ker y
    · exact ⟨1, fun _ => rfl, by simp, fun h => absurd hi h⟩
    · obtain ⟨f, hf, hy⟩ := Set.not_subset.1 hi
      exact ⟨f, fun h => absurd h hi, hy, fun _ => hf⟩
  choose f h1 h2 h3 using hb
  refine ⟨∏ i, f i, ?_, fun x hx a ha => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => h2 i
  · obtain ⟨i, hi⟩ := prime_inf (RingHom.ker_isPrime x) hx
    by_cases hg : I i ≤ RingHom.ker y
    · exact Ideal.mul_mem_left _ _ (hi (good i hg ha))
    · refine Ideal.mul_mem_right _ _ ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact Ideal.mul_mem_right _ _ (hi (h3 i hg))

end FramedDeformation.BoxCuttingElement
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Ideal
open PerfectRingCohomology PerfectRingCohomology.CrystallineLiftingDimension

namespace FramedDeformation.BoxTangentBound
variable {l : ℕ} [Fact l.Prime]

theorem tan_le {E : Cf l} {R : CompleteNoetherianLocalAlgebra E} {I J : Ideal R.R} (y : PolarisedDeformation.Pt R) (f : R.R) (hf : y f ≠ 0)
    (hyJ : J ≤ RingHom.ker y) (hk : ∀ a ∈ J, f * a ∈ I) : PolarisedDeformation.Tan R I y ≤ PolarisedDeformation.Tan R J y := by
  intro D hD
  refine ⟨hD.1, fun a ha => ?_⟩
  have h0 := hD.2 _ (hk a ha)
  rw [hD.1] at h0
  have ya : y a = 0 := RingHom.mem_ker.1 (hyJ ha)
  rw [ya, zero_mul, add_zero] at h0
  exact (mul_eq_zero.1 h0).resolve_left hf

theorem tan : BoxLawStatements.BoxTangentSpaces := fun l _ m lo hi hlh k P σ h hB d => by
  refine ⟨Nat.le_add_right _ _, fun E R ρ I y S hI hy => ?_⟩
  obtain ⟨ι, _, hh, Ii, q, e⟩ := BoxRingIntersection.core S lo hi hlh
  have hV : PolarisedDeformation.V R I = PolarisedDeformation.V R (⨅ i, Ii i) := by
    ext x
    obtain ⟨σ', hσ'⟩ := ((ptInt l E R x S.fd).2.2 m _ _ ρ S.univ.1).1
    exact (hI x σ' hσ').trans (e x σ' hσ').symm
  have hyJ : y ∈ PolarisedDeformation.V R (⨅ i, Ii i) := (e y σ hy).2 hB
  obtain ⟨i₀, hi₀⟩ := prime_inf (RingHom.ker_isPrime y) hyJ
  have s₀ := ((q i₀).pts y σ hy).1 hi₀
  have good : ∀ i, Ii i ≤ RingHom.ker y → Ii i₀ ≤ Ii i := fun i hi =>
    quot_le S.fd S.univ (q i) (q i₀) (S_congr (S_uniq (((q i).pts y σ hy).1 hi).1 s₀.1))
  obtain ⟨f, hf, hk⟩ := BoxCuttingElement.ex_f Ii y i₀ good
  have le : PolarisedDeformation.Tan R (PolarisedDeformation.van R (PolarisedDeformation.V R I)) y ≤ PolarisedDeformation.Tan R (Ii i₀) y := tan_le y f hf hi₀ fun a ha => by
    simp only [PolarisedDeformation.van, Submodule.mem_iInf]
    intro x hx
    exact hk x (hV ▸ hx) a ha
  have := PolarisedDeformation.ca2.tan_fin (A := R) (I := Ii i₀) (y := y) hi₀
  have hd := PerfectRingCohomology.dimAll.1 m l k P E _ R ρ (hh i₀) (Ii i₀) S (q i₀) y hi₀
  have hdm : PerfectRingCohomology.dm m k P (hh i₀) = PerfectRingCohomology.dm m k P h := by
    unfold PerfectRingCohomology.dm
    congr 1
    refine finsum_mem_congr rfl fun τ hτ => ?_
    rw [S_uniq s₀.1 d _ (ext_spec hτ).1]
  have h1 := (Submodule.finrank_mono le).trans (hd.trans hdm.le)
  have h2 : m ^ 2 ≤ PerfectRingCohomology.dm m k P h := Nat.le_add_right _ _
  omega

end FramedDeformation.BoxTangentBound
end
section

namespace FramedDeformation
theorem boxCutOutByIdeal_holds : BoxLawStatements.BoxCutOutByIdeal := BoxCuttingElement.cut
theorem boxTangentSpaces_holds : BoxLawStatements.BoxTangentSpaces := BoxTangentBound.tan
theorem boxLaw_holds : T.BoxLaw :=
  BoxLawStatements.boxLaw_of BoxLawStatements.boxIsoInvariant_holds BoxLawStatements.trB_holds boxCutOutByIdeal_holds BoxLawStatements.boxClosedUnderTorsionLimits_holds boxTangentSpaces_holds
end FramedDeformation

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.CrystallineStepAssembly
open CrystallineJoinStatements ChainStepStatements

theorem conjugationStepJoined_of (h1 : CrystallineStepStatements.T.Fam) (h2 : CrystallineStepStatements.T.FldOf) (h3 : CrystallineStepStatements.T.EventuallyCongruentOne) (h4 : CrystallineStepStatements.T.Conj) :
    ChainStepStatements.ConjugationStepJoined := by
  intro l _ m lo hi c P j a b σ τ hlh hP hlP hj hcs hia hib hda hdb
  obtain ⟨X, E₀, U₀, fE₀, hXE, hdet, hU₀, hconj⟩ := h4 l m lo hi c P j a b σ τ hP hlP hj hcs hda hdb
  obtain ⟨e, u, v, huv, hu0, hux, hco⟩ :=
    FramedDeformation.elemPath_holds l m E₀ (l : Ql l) X l_ne (natCast_mem E₀ l) hXE hdet
  obtain ⟨Ua, hUa, hGa⟩ := hda
  obtain ⟨k₀, -, fk₀, hk₀⟩ := ((PadicHodge.trans l).op P j ⊥ hj inferInstance).2.2 Ua hUa
  have hr₀ := ((hGa k₀ fk₀ hk₀).1).2.1
  obtain ⟨Us, hUs, hsm⟩ := h3 l m k₀ P j σ fk₀ hP hlP hj hr₀ (2 * e + c)
  refine ⟨U₀ ⊓ Ua ⊓ Us, ?_, fun k hk hle => ?_⟩
  · simp only [Subgroup.coe_inf]; exact (hU₀.inter hUa).inter hUs
  have hle₀ : PadicHodge.localGaloisComap j k P ≤ U₀ := hle.trans (inf_le_left.trans inf_le_left)
  have hleA : PadicHodge.localGaloisComap j k P ≤ Ua := hle.trans (inf_le_left.trans inf_le_right)
  have hleS : PadicHodge.localGaloisComap j k P ≤ Us := hle.trans inf_le_right
  obtain ⟨⟨-, hrk, hbox, -⟩, -⟩ := hGa k hk hleA
  obtain ⟨E₁, hE₀₁, fE₁, hval⟩ := h2 l m k P σ hk hP hlP hrk E₀ fE₀
  refine ⟨E₁, fE₁, fun E hE fE => ?_⟩
  have hOE : ∀ y : Ql l, y ∈ OE E₀ → y ∈ OE E := fun y hy =>
    mem_coefficientRing_iff.2 ⟨hE (hE₀₁ (mem_coefficientRing_iff.1 hy).1), (mem_coefficientRing_iff.1 hy).2⟩
  obtain ⟨B, bb, bb', s, hdom, hhom, hcont, hmod, hpt, hpt', hiso⟩ :=
    h1 l m E k P e c u v σ fE huv hu0 (fun i i' n => ⟨hOE _ (hco i i' n).1, hOE _ (hco i i' n).2⟩) hrk
      (fun g hg i i' => hE (hval g hg i i')) (hsm k hk hleS)
  have hvx : v.map (Polynomial.eval (l : Ql l)) = X⁻¹ := by
    have e1 : u.map (Polynomial.eval (l : Ql l)) * v.map (Polynomial.eval (l : Ql l)) = 1 := by
      rw [show u.map (Polynomial.eval (l : Ql l)) = (Polynomial.evalRingHom (l : Ql l)).mapMatrix u
        from rfl, show v.map (Polynomial.eval (l : Ql l)) =
          (Polynomial.evalRingHom (l : Ql l)).mapMatrix v from rfl, ← map_mul, huv, map_one]
    rw [hux] at e1
    exact (Matrix.inv_eq_right_inv e1).symm
  refine ⟨B, bb, bb', fun _ => s, hdom, fun _ => ⟨hhom, hcont, hmod, hpt, hpt' τ fun g hg => ?_,
    fun z τ' hz => ?_⟩⟩
  · rw [hux, hvx]; exact hconj k hk hle₀ g hg
  · exact (FramedDeformation.boxLaw_holds l m lo hi hlh).1 k P σ τ' (hiso z τ' hz) hbox

end FramedDeformation.CrystallineStepAssembly
end
end
section

namespace FramedDeformation.CrystallineStepStatements

theorem fam_holds : FramedDeformation.CrystallineStepStatements.T.Fam := FramedDeformation.ConjugatedFamilyExistence.fam

theorem conjugationStepJoined_holds : FramedDeformation.ChainStepStatements.ConjugationStepJoined :=
  FramedDeformation.CrystallineStepAssembly.conjugationStepJoined_of fam_holds FramedDeformation.FieldOfDefinitionProof.fldOf_holds FramedDeformation.FieldOfDefinitionProof.eventuallyCongruentOne_holds FramedDeformation.CrystallineStepStatements.conj_holds

end FramedDeformation.CrystallineStepStatements

end
section

namespace FramedDeformation
namespace ChainOfDilation
open ChainStepStatements

theorem chainAt_of_steps (hRL : RelLoc) (hEq : StepEq) (hC : ConjugationStepJoined) (hF : FamilyStepJoined) : CrystallineJoinStatements.ChainAt :=
  ChainAtPlaceAssembly.chainAt WeightBoxInvariance.boxInv_holds ChainEndsLifting.ends_holds hRL ChainEndsLifting.lift_holds hEq hC hF

theorem chainAt_of_dil (hD : DilationGlobalStatements.Dil) : CrystallineJoinStatements.ChainAt :=
  chainAt_of_steps OfR1.relLoc_holds OfR2.stepEq_holds CrystallineStepStatements.conjugationStepJoined_holds
    (FamilyStepProof.familyStepJoined_of hD GlobalWeightTransfer.glob_holds)

end ChainOfDilation
end FramedDeformation

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Ideal
open PerfectRingCohomology PerfectRingCohomology.CrystallineLiftingDimension AutomorphyLifting.X.TameUnipotentConjugacy

namespace FramedDeformation.BoxFormalSmoothness
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {E : Cf l} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl l)} {P : Ideal Zb} {k : Fld}

theorem exists_formallySmooth_quotients_iInf_cuts_box (S : UniversalLiftingRingData k P E ρb R ρ) (lo hi : ℤ) (hlh : lo ≤ hi) :
    ∃ (ι : Type) (_ : Finite ι) (h : ι → HodgeTateWeightFamily l) (I : ι → Ideal R.R),
      (∀ i, IsQuot (loc k P) R ρ (PadicHodge.D.S k k P (h i)) (I i)) ∧ (∀ i, FSmooth E (R.R ⧸ I i)) ∧
      (∀ (x : PolarisedDeformation.Pt R) σ, IsPt (loc k P) ρ (x : R.R →+* Ql l) σ →
        (x ∈ PolarisedDeformation.V R (⨅ i, I i) ↔ AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi k P σ)) := by
  have fin := finEmb (p := l) (P := P) S.at'.1
  have := fin.to_subtype
  obtain ⟨b, hb⟩ : ∃ b : ℕ, lo + b = hi := ⟨(hi - lo).toNat, by omega⟩
  choose I q s _ using fun i : Emb l k P → Fin n → Fin (b + 1) => BreuilKisin.kisin_potentially_crystalline_lifting_rings n l k P E ρb R ρ (boxHodgeType lo i)
    S.at'.1 S.at'.2.1 S.at'.2.2 S.fd S.large S.univ k le_rfl S.at'.1
  refine ⟨_, inferInstance, fun i => boxHodgeType lo i, I, q, s, fun x σ hσ => ⟨fun hy => ?_, fun hS => ?_⟩⟩
  · obtain ⟨i, hi'⟩ := prime_inf (RingHom.ker_isPrime x) hy
    have e := ((q i).pts x σ hσ).1 hi'
    refine ⟨e.2, _, e.1, fun j hj a ha => ?_⟩
    rw [boxHodgeType, dif_pos hj] at ha
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
    have := (i (restrictedEmbedding₂ hj) c).isLt
    omega
  · obtain ⟨c, M, d, hM⟩ := hS
    choose i hi' using fun τ : Emb l k P => ex_sh (n := n) (b := b) (lo := lo) (M := M (ext k P τ)) (by
      obtain ⟨M', a, a'⟩ := ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (d.2 _ (ext_spec τ.2).1).1).2 1
      rw [(d.2 _ (ext_spec τ.2).1).2.uniq a', a]) (fun a ha => by
        have := hM _ (ext_spec τ.2).1 a ha
        omega)
    refine (iInf_le _ i).trans (((q i).pts x σ hσ).2 (S_congr (fun j hj => ?_) _ ⟨d, c⟩))
    rw [boxHodgeType, dif_pos hj, ← hi']
    exact PadicHodge.laws'.dep n l k P _ M S.at' d.1.2.2.2 d _ _ hj (ext_spec (restrictedEmbedding₂ hj).2).1 fun a ha =>
      ((ext_spec (restrictedEmbedding₂ hj).2).2 ⟨a, ha⟩).symm

end FramedDeformation.BoxFormalSmoothness

namespace FramedDeformation
open BoxFormalSmoothness in
theorem boxFormallySmooth_holds : JointSmoothStatements.BoxFormallySmooth := fun l _ m lo hi k P E R ρ hlh S => by
  obtain ⟨ι, fι, h, I, q, s, e⟩ := exists_formallySmooth_quotients_iInf_cuts_box S lo hi hlh
  refine ⟨⨅ i, I i, fun x σ hσ => e x σ hσ, formallySmooth_quotient_iInf s fun x i i' hi hi' => ?_⟩
  obtain ⟨σ, hσ⟩ := ((ptInt l E R x S.fd).2.2 m _ _ ρ S.univ.1).1
  have a := ((q i).pts x σ hσ).1 hi
  have a' := ((q i').pts x σ hσ).1 hi'
  exact quot_le S.fd S.univ (q i') (q i) fun τ t =>
    S_congr (fun j hj => S_uniq a'.1 a.1 j hj) τ t
end FramedDeformation
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace DilationDatum
open BlockLiftStatements TriangularBlockAlgebra BlockEntryFormulas BlockQuotientRepresentation BlockQuotientLift
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

structure Dat (l : ℕ) [Fact l.Prime] (m c : ℕ) (E : Cf l) (H : Subgroup G) where
  T2 : CompleteNoetherianLocalAlgebra E
  ρ2 : Rep (m + m) T2.R
  u2 : IsUniv E H (fun _ => 1) T2 ρ2
  T1 : CompleteNoetherianLocalAlgebra E
  ρT : Rep m T1.R
  uT : IsUniv E H (fun _ => 1) T1 ρT
  I : Ideal T1.R
  v : T1.R →ₐ[OE E] (R1 c u2.1).R
  hv : ∀ g ∈ H, push (v : T1.R →+* (R1 c u2.1).R) ρT g = (upperLeftBlockRep c H ρ2 g : GL (Fin m) (R1 c u2.1).R)

namespace Dat
variable {c : ℕ} {H : Subgroup G} (D : Dat l m c E H)

def r1 : Rep m (R1 c D.u2.1).R := upperLeftBlockRep c H D.ρ2

def K : Ideal (R1 c D.u2.1).R := (D.I ⊓ maximalIdeal D.T1.R).map (D.v : D.T1.R →+* (R1 c D.u2.1).R)

theorem K_le : D.K ≤ maximalIdeal (R1 c D.u2.1).R :=
  Ideal.map_le_iff_le_comap.2 fun r hr => Ideal.mem_comap.2 (map_max D.v hr.2)

def R : CompleteNoetherianLocalAlgebra E := quotientCompleteLocal (R1 c D.u2.1) D.K D.K_le

def p2 : (R1 c D.u2.1).R →ₐ[OE E] D.R.R := Ideal.Quotient.mkₐ (OE E) D.K

def rho : Rep m D.R.R := push (D.p2 : (R1 c D.u2.1).R →+* D.R.R) D.r1

theorem p2_max {r : (R1 c D.u2.1).R} (h : r ∈ maximalIdeal (R1 c D.u2.1).R) :
    D.p2 r ∈ maximalIdeal D.R.R :=
  (Ideal.ext_iff.1 (quot_max (R1 c D.u2.1) D.K D.K_le) _).2 (Ideal.mem_map_of_mem _ h)

theorem rho_hom : IsHom H D.rho := LocalLiftingRing.IsHom.isHom_push₂ _ (upperLeftBlockRep_isHom c D.u2.1)

theorem rho_cont : Cont H (maximalIdeal D.R.R) D.rho :=
  LocalLiftingRing.Cont.push _ (fun _ h => D.p2_max h) (upperLeftBlockRep_cont c D.u2.1)

theorem rho_cong {g : G} (hg : g ∈ H) (a b : Fin m) :
    ((D.rho g).val - 1) a b = (l : D.R.R) ^ c * D.p2 (QuotientUpperRightBlock c H D.ρ2 g a b) := by
  have e : ((D.rho g).val - 1) a b = D.p2 (((D.r1 g).val - 1) a b) := by
    simp only [rho, Matrix.sub_apply, push_val_apply, map_sub, Matrix.one_apply]
    split_ifs <;> simp
  rw [e, show ((D.r1 g).val - 1) a b = (l : (R1 c D.u2.1).R) ^ c * (show (R1 c D.u2.1).R from QuotientUpperRightBlock c H D.ρ2 g a b) from
    upperLeftBlockRep_sub_one_eq_pow_mul c hg a b, map_mul, map_pow, map_natCast]

theorem rho_span {g : G} (hg : g ∈ H) (a b : Fin m) :
    ((D.rho g).val - 1) a b ∈ Ideal.span {(l : D.R.R) ^ c} := by
  rw [D.rho_cong hg]; exact Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩

theorem pt_T1 (z : Pt D.R) {σ : Rep m (Ol l)} (h : IsPt H D.rho (z : D.R.R →+* Ql l) σ) :
    IsPt H D.ρT (((z.comp D.p2).comp D.v : D.T1.R →ₐ[OE E] Ql l) : D.T1.R →+* Ql l) σ := by
  intro g hg
  rw [← h g hg, rho]
  ext i j
  change z (D.p2 (D.v ((D.ρT g).val i j))) = z (D.p2 ((D.r1 g).val i j))
  have e : (push (D.v : D.T1.R →+* (R1 c D.u2.1).R) D.ρT g).val i j = (D.r1 g).val i j :=
    congrArg (fun M : GL (Fin m) (R1 c D.u2.1).R => M.val i j) (D.hv g hg)
  rw [← e]; rfl

theorem pt_I (z : Pt D.R) : D.I ≤ RingHom.ker ((z.comp D.p2).comp D.v : D.T1.R →ₐ[OE E] Ql l) := by
  intro r hr
  have hl : (l : D.T1.R) ∈ maximalIdeal D.T1.R := by
    have := D.T1.lam (l : OE E) (by
      have h := GoodPointLiftProof.norm_lt (l := l)
      simpa using h)
    simpa using this
  have h1 : D.v (r * l) ∈ D.K := Ideal.mem_map_of_mem _ ⟨D.I.mul_mem_right _ hr, Ideal.mul_mem_left _ _ hl⟩
  have h2 : D.p2 (D.v (r * l)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h1
  have h3 : z (D.p2 (D.v r)) * (l : Ql l) = 0 := by
    have := congrArg z h2
    rw [map_mul, map_mul, map_natCast, map_natCast, map_mul, map_natCast, map_zero] at this
    exact this
  rw [RingHom.mem_ker]
  exact (mul_eq_zero.1 h3).resolve_right (by exact_mod_cast (Fact.out : l.Prime).ne_zero)

end Dat
end DilationDatum
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace DilationCoordinateGenerators
open BlockLiftStatements TriangularBlockAlgebra BlockEntryFormulas BlockQuotientRepresentation BlockQuotientLift DilationDatum
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m c : ℕ} {H : Subgroup G}

def DilatedCoordinateImage (D : Dat l m c E H) : Set D.R.R :=
  {w | ∃ g ∈ H, ∃ a b, w = D.p2 (QuotientUpperRightBlock c H D.ρ2 g a b)}

def pi (D : Dat l m c E H) : D.T2.R →ₐ[OE E] D.R.R :=
  D.p2.comp (Ideal.Quotient.mkₐ (OE E) (Ideal.span (gens c H D.ρ2)))

variable (D : Dat l m c E H)

def quotientPresentationHom : D.T2.R ⧸ Ideal.span (gens c H D.ρ2) →+* D.R.R := (D.p2 : (R1 c D.u2.1).R →+* D.R.R)

theorem pi_surj : Function.Surjective (pi D) := fun f => by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := D.K) f
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span (gens c H D.ρ2)) y
  exact ⟨x, rfl⟩

theorem pi_pow {r : D.T2.R} {N : ℕ} (h : r ∈ maximalIdeal D.T2.R ^ N) :
    pi D r ∈ maximalIdeal D.R.R ^ N := by
  have hle : (maximalIdeal D.T2.R ^ N).map (pi D : D.T2.R →+* D.R.R) ≤ maximalIdeal D.R.R ^ N := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun r hr => Ideal.mem_comap.2 (map_max (pi D) hr)) N
  exact hle (Ideal.mem_map_of_mem _ h)

theorem zset_subset_zs : DilatedCoordinateImage D ⊆ DilationRingStatements.DilatedCoordinates c D.R H D.rho := by
  rintro w ⟨g, hg, a, b, rfl⟩
  exact ⟨g, hg, a, b, (D.rho_cong hg a b).symm⟩

theorem zset_subset_maximalIdeal : DilatedCoordinateImage D ⊆ maximalIdeal D.R.R := by
  rintro w ⟨g, hg, a, b, rfl⟩
  apply D.p2_max
  have h := mk_max c D.u2.1 (ent_mem D.u2.1 hg (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inr b)))
  convert h using 1
  rw [QuotientUpperRightBlock, e12]
  simp only [pq, Matrix.sub_apply, push_val_apply, map_sub, Matrix.one_apply]
  split_ifs <;> simp

theorem gens_in {g : G} (hg : g ∈ H) (i j : Fin (m + m)) :
    pi D ((D.ρ2 g).val i j) ∈ Algebra.adjoin (OE E) (DilatedCoordinateImage D) := by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective j
  have e : pi D ((D.ρ2 g).val (finSumFinEquiv s) (finSumFinEquiv t)) =
      D.p2 ((blk (pq c H D.ρ2 g).val) s t) := rfl
  rw [e]
  change quotientPresentationHom D _ ∈ _
  rw [blk_eq c D.ρ2 hg]
  rcases s with a | a <;> rcases t with b | b
  · simp only [Matrix.fromBlocks_apply₁₁]
    have h := q11 c D.ρ2 hg a b
    rw [show QuotientUpperLeftBlock c H D.ρ2 g a b = (1 : Matrix (Fin m) (Fin m) _) a b +
      (l : D.T2.R ⧸ Ideal.span (gens c H D.ρ2)) ^ c * QuotientUpperRightBlock c H D.ρ2 g a b by rw [← h]; ring]
    rw [map_add, map_mul, map_pow, map_natCast]
    refine add_mem ?_ (mul_mem (pow_mem (Subalgebra.natCast_mem _ _) _)
      (Algebra.subset_adjoin ⟨g, hg, a, b, rfl⟩))
    rw [Matrix.one_apply]; split_ifs
    · rw [map_one]; exact one_mem _
    · rw [map_zero]; exact zero_mem _
  · simp only [Matrix.fromBlocks_apply₁₂]; exact Algebra.subset_adjoin ⟨g, hg, a, b, rfl⟩
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero]; exact zero_mem _
  · simp only [Matrix.fromBlocks_apply₂₂]; rw [Matrix.one_apply]; split_ifs
    · rw [map_one]; exact one_mem _
    · rw [map_zero]; exact zero_mem _

theorem gen (fd : FiniteDimensional ℚ_[l] E) (hH : IsClosed (H : Set G)) (f : D.R.R) (N : ℕ) :
    ∃ a ∈ Algebra.adjoin (OE E) (DilatedCoordinateImage D), f - a ∈ maximalIdeal D.R.R ^ N := by
  obtain ⟨r, rfl⟩ := pi_surj D f
  obtain ⟨a, ha, h⟩ := (LocalLiftingRing.A.alg.extendedUniversalProperty₂ l (m + m) E H (fun _ => 1) D.T2 D.ρ2 fd hH D.u2).1 r N
  refine ⟨pi D a, ?_, by rw [← map_sub]; exact pi_pow D h⟩
  have : Algebra.adjoin (OE E) {e | ∃ g ∈ H, ∃ i j, e = (D.ρ2 g).val i j} ≤
      (Algebra.adjoin (OE E) (DilatedCoordinateImage D)).comap (pi D) :=
    Algebra.adjoin_le (by rintro e ⟨g, hg, i, j, rfl⟩; exact gens_in D hg i j)
  exact this ha

end DilationCoordinateGenerators
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace DilationPointStatement

def Pts : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (k : Fld) (P : Ideal Zb) (E : Cf l)
  (D : DilationDatum.Dat l m c E (loc k P)), FiniteDimensional ℚ_[l] E → Good l (loc k P) →
  (∀ (x : Pt D.T1) σ, IsPt (loc k P) D.ρT (x : D.T1.R →+* Ql l) σ → (x ∈ V D.T1 D.I ↔ crystallineBoxCondition l m lo hi k P σ)) →
  ∀ τ : Rep m (Ol l), CrystallineJoinStatements.IsGoodWeightRangePoint lo hi c k P τ → ∃ z : Pt D.R, IsPt (loc k P) D.rho (z : D.R.R →+* Ql l) τ

end DilationPointStatement
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace DilationPointProof
open BlockLiftStatements BlockQuotientRepresentation BlockQuotientLift DilationDatum

theorem pts : DilationPointStatement.Pts := by
  intro l _ m lo hi c k P E D fd hGd hI τ hG
  obtain ⟨σ, hσ, hb⟩ := GoodPointLiftProof.goodPointLift_holds l m lo hi c k P τ hG
  obtain ⟨x, hx⟩ := LocalLiftingRing.Alg.pt_ex LocalLiftingRing.A.alg fd hGd D.u2 hσ
  have hxe : ∀ g ∈ loc k P, ∀ i j, x ((D.ρ2 g).val i j) = (gen σ g).val i j := fun g hg i j =>
    congrArg (fun M : GL (Fin (m + m)) (Ql l) => M.val i j) (hx g hg)
  have x11 : ∀ g ∈ loc k P, ∀ a b, x ((blk (D.ρ2 g).val).toBlocks₁₁ a b) = (gen τ g).val a b :=
    fun g hg a b => by rw [← (hb g hg).1]; exact hxe g hg _ _
  have x12 : ∀ g ∈ loc k P, ∀ a b,
      (l : Ql l) ^ c * x ((blk (D.ρ2 g).val).toBlocks₁₂ a b) = ((gen τ g).val - 1) a b :=
    fun g hg a b => by
      rw [← (hb g hg).2.1, Matrix.smul_apply, smul_eq_mul]; congr 1; exact hxe g hg _ _
  have x21 : ∀ g ∈ loc k P, ∀ a b, x ((blk (D.ρ2 g).val).toBlocks₂₁ a b) = 0 := fun g hg a b => by
    have := hxe g hg (finSumFinEquiv (.inr a)) (finSumFinEquiv (.inl b))
    have h0 := congrFun (congrFun (hb g hg).2.2.1 a) b
    exact this.trans h0
  have x22 : ∀ g ∈ loc k P, ∀ a b, x ((blk (D.ρ2 g).val).toBlocks₂₂ a b) =
      (1 : Matrix (Fin m) (Fin m) (Ql l)) a b := fun g hg a b => by
    rw [← (hb g hg).2.2.2]; exact hxe g hg _ _
  have x1m : ∀ a b : Fin m, x ((1 : Matrix (Fin m) (Fin m) D.T2.R) a b) =
      (1 : Matrix (Fin m) (Fin m) (Ql l)) a b := fun a b => by
    by_cases h : a = b <;> simp [Matrix.one_apply, h]
  have hker : ∀ r ∈ Ideal.span (gens c (loc k P) D.ρ2), x r = 0 := by
    intro r hr
    refine Submodule.span_induction (p := fun r _ => x r = 0) ?_ (by simp)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun a r _ h => by rw [smul_eq_mul, map_mul, h, mul_zero]) hr
    rintro r ⟨g, hg, a, b, h | h | h⟩ <;> subst h
    · rw [map_sub, map_sub, map_mul, map_pow, map_natCast, x11 g hg, x1m, x12 g hg,
        Matrix.sub_apply, sub_self]
    · exact x21 g hg a b
    · rw [map_sub, x22 g hg, x1m, sub_self]
  let x1 : (R1 c D.u2.1).R →ₐ[OE E] Ql l := Ideal.Quotient.liftₐ _ x hker
  have hx1 : ∀ g ∈ loc k P, ∀ a b, x1 ((D.r1 g).val a b) = (gen τ g).val a b := fun g hg a b => by
    have e : (D.r1 g).val = QuotientUpperLeftBlock c (loc k P) D.ρ2 g := upperLeftBlockRep_val c D.ρ2 hg
    rw [e]
    exact x11 g hg a b
  have hT1 : IsPt (loc k P) D.ρT ((x1.comp D.v : D.T1.R →ₐ[OE E] Ql l) : D.T1.R →+* Ql l) τ :=
    fun g hg => Units.ext (Matrix.ext fun a b => by
      have e : (push (D.v : D.T1.R →+* (R1 c D.u2.1).R) D.ρT g).val a b = (D.r1 g).val a b :=
        congrArg (fun M : GL (Fin m) (R1 c D.u2.1).R => M.val a b) (D.hv g hg)
      rw [← hx1 g hg a b, ← e]; rfl)
  have hV : x1.comp D.v ∈ V D.T1 D.I := (hI _ τ hT1).2 hG.2.2.1
  have hK : ∀ r ∈ D.K, x1 r = 0 := fun r hr => by
    have h1 : D.K ≤ RingHom.ker (x1 : (R1 c D.u2.1).R →+* Ql l) :=
      Ideal.map_le_iff_le_comap.2 fun r hr => hV hr.1
    exact h1 hr
  let z : D.R.R →ₐ[OE E] Ql l := Ideal.Quotient.liftₐ D.K x1 hK
  refine ⟨z, fun g hg => Units.ext (Matrix.ext fun a b => ?_)⟩
  rw [← hx1 g hg a b]; rfl

end DilationPointProof
end FramedDeformation
end
end
