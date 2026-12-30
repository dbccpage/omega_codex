import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AnisotropicGroup
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.Statements.Ramanujan.Temperedness
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.WeakInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.SupercuspidalBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.Families
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.InducedIrreducible
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open DworkFamily.St (Fld Zb Qb)
structure UnitaryCuspForm (k : Fld) : Type where
  fd : FiniteDimensional ℚ k
  π : @AutomorphicRepresentationsGL.UC k _ { to_finiteDimensional := fd }
theorem UnitaryCuspForm.nf {k : Fld} (π : UnitaryCuspForm k) : NumberField k := { to_finiteDimensional := π.fd }
def W0 : World where
  C := UnitaryCuspForm
  rk π := π.π.1.1
  sph {k} π P := letI := π.nf; ∃ hP : P.IsMaximal, (π.π.1.2.loc (WeilDeligneTheory.ptP k π.fd P hP).v).Sph
  sat {k} π P := letI := π.nf; if hP : P.IsMaximal then AutomorphicTensorProduct.sat (π.π.1.2.loc (WeilDeligneTheory.ptP k π.fd P hP).v) else 0
  inf {k} π j := letI := π.nf; π.π.1.2.inf (j.comp (algebraMap k Qb))
def ofUnitaryCuspForm {k : Fld} [NumberField k] {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hn : 0 < n) (u : π.Unitary) : W0.C k :=
  ⟨inferInstance, ⟨⟨n, π⟩, hn, u⟩⟩
open UnitaryTraceFormula in
def GalCore : Prop := ∃ c : ℕ → ℕ, AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : AutomorphicRepresentationsGL.Cusp k (Fin N)), 0 < N → IsLargeBaseField k E₀ (c N) p → P.IsRegularAlgebraic →
  SphIn P → ∃ r : AutomorphyLiftingStatement.Rep N (AutomorphyLiftingStatement.Ol p),
    AtS ι E₀ (ovP k p ∪ {w | ¬ ((P.loc w).Sph ∧ (P.loc (UnitaryLift.cP w)).Sph)}) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r
def GalUp : Prop := GalCore → St.GaloisRepExistsConjUnramified
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace TensorDualLaws
open DworkFamily.St (Fld Zb Qb Off)
open World
variable {k : Fld} [NumberField k]
def toF (π : W0.C k) : AutomorphicTensorProduct.CF k := TotallyRealFunctoriality.ofUnitaryCusp π.π
def toI (A : W0.I k) : AutomorphicTensorProduct.Isob k := A.map toF
def ofF (π : AutomorphicTensorProduct.CF k) (u : π.f.Unitary) : W0.C k := ⟨inferInstance, ⟨π.1, π.2, u⟩⟩
abbrev pl (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : AutomorphicTensorProduct.Pl k := (WeilDeligneTheory.ptP k inferInstance P hP).v
theorem place_asIdeal_eq_under (P : Ideal Zb) (hP : P.IsMaximal) : (pl k P hP).asIdeal = P.under (𝓞 k) := rfl
theorem toF_f (π : W0.C k) : (toF π).f = π.π.1.2 := rfl
theorem toF_rank (π : W0.C k) : (toF π).rk = W0.rk π := rfl
theorem toF_ofF (π : AutomorphicTensorProduct.CF k) (u : π.f.Unitary) : toF (ofF π u) = π := rfl
theorem toF_injective : Function.Injective (toF (k := k)) := by
  rintro ⟨f, ⟨a, ha⟩⟩ ⟨g, ⟨b, hb⟩⟩ e
  have : a = b := congrArg (fun x : AutomorphicTensorProduct.CF k => x.1) e
  subst this
  rfl
theorem toF_unitary (π : W0.C k) : (toF π).f.Unitary := π.π.2.2
theorem toI_injective : Function.Injective (toI (k := k)) := Multiset.map_injective toF_injective
theorem toI_add (A B : W0.I k) : toI (A + B) = toI A + toI B := Multiset.map_add _ _ _
theorem toI_singleton (π : W0.C k) : toI {π} = {toF π} := Multiset.map_singleton _ _
theorem toI_unitary (A : W0.I k) : AutomorphicTensorProduct.Unit (toI A) := by
  intro π m
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 m
  exact toF_unitary a
theorem exists_toI_eq_of_unitary (B : AutomorphicTensorProduct.Isob k) (u : AutomorphicTensorProduct.Unit B) : ∃ A : W0.I k, toI A = B := by
  have u' : ∀ π ∈ B, π.f.Unitary := fun π m => u π m
  refine ⟨B.pmap ofF u', ?_⟩
  rw [toI, Multiset.map_pmap]
  exact (Multiset.pmap_eq_map _ (fun a => a) B u').trans (Multiset.map_id' B)
theorem sat_eq (π : W0.C k) (P : Ideal Zb) (hP : P.IsMaximal) :
    W0.sat π P = AutomorphicTensorProduct.sat ((toF π).f.loc (pl k P hP)) := by
  show (if hP : P.IsMaximal then _ else 0) = _
  rw [dif_pos hP]; rfl
theorem sat_of_not (π : W0.C k) (P : Ideal Zb) (hP : ¬ P.IsMaximal) : W0.sat π P = 0 := by
  show (if hP : P.IsMaximal then _ else 0) = _
  rw [dif_neg hP]
theorem sph_iff (π : W0.C k) (P : Ideal Zb) (hP : P.IsMaximal) :
    W0.sph π P ↔ ((toF π).f.loc (pl k P hP)).Sph :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hP, h⟩⟩
theorem inf_eq (π : W0.C k) (j : Qb →+* ℂ) : W0.inf π j = (toF π).f.inf (j.comp (algebraMap k Qb)) := rfl
theorem satake_eq_satake_toI (A : W0.I k) (P : Ideal Zb) (hP : P.IsMaximal) : satI A P = AutomorphicTensorProduct.satI (toI A) (pl k P hP) := by
  rw [satI, AutomorphicTensorProduct.satI, toI, Multiset.bind_map]
  exact Multiset.bind_congr fun π _ => sat_eq π P hP
theorem satake_of_not_isMaximal (A : W0.I k) (P : Ideal Zb) (hP : ¬ P.IsMaximal) : satI A P = 0 := by
  rw [satI]; simp [sat_of_not _ _ hP]
theorem spherical_iff_spherical_toI (A : W0.I k) (P : Ideal Zb) (hP : P.IsMaximal) : isobaricSpherical A P ↔ AutomorphicTensorProduct.SphI (toI A) (pl k P hP) := by
  rw [isobaricSpherical, AutomorphicTensorProduct.SphI, toI]; simp only [Multiset.forall_mem_map_iff]
  exact forall₂_congr fun π _ => sph_iff π P hP
theorem infinityType_eq_bind_toI (A : W0.I k) (j : Qb →+* ℂ) :
    isobaricInfinityType A j = (toI A).bind fun π => π.f.inf (j.comp (algebraMap k Qb)) := by
  rw [isobaricInfinityType, toI, Multiset.bind_map]; rfl
theorem rank_eq (A : W0.I k) : rank A = AutomorphicTensorProduct.rank (toI A) := by
  rw [rank, AutomorphicTensorProduct.rank, toI, Multiset.map_map]; rfl
theorem innerProduct_eq_innerProduct_toI (A B : W0.I k) : ip A B = BaseChangeAndInduction.ipI (toI A) (toI B) := by
  unfold ip BaseChangeAndInduction.ipI toI
  rw [Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun a _ => (Multiset.count_map_eq_count' _ _ toF_injective _).symm
theorem aEv_iff_eventually_cofinite {Q : AutomorphicTensorProduct.Pl k → Prop} : AEv (fun P => ∀ hP : P.IsMaximal, Q (pl k P hP)) ↔ ∀ᶠ v in cofinite, Q v :=
  ⟨fun ⟨B, h⟩ => LocalLanglandsCorrespondence.pg.ev_of_off fun P hP o => h P hP o hP, fun h =>
    let ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev h; ⟨B, fun P hP o _ => hB P hP o⟩⟩
theorem almostEvery_of_eventually_cofinite {Q : AutomorphicTensorProduct.Pl k → Prop} {q : Ideal Zb → Prop} (h : ∀ᶠ v in cofinite, Q v)
    (g : ∀ P hP, Q (pl k P hP) → q P) : AEv q :=
  let ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev h; ⟨B, fun P hP o => g P hP (hB P hP o)⟩
theorem cof_of {Q : AutomorphicTensorProduct.Pl k → Prop} {q : Ideal Zb → Prop} (h : AEv q)
    (g : ∀ P hP, q P → Q (pl k P hP)) : ∀ᶠ v in cofinite, Q v :=
  let ⟨B, hB⟩ := h; LocalLanglandsCorrespondence.pg.ev_of_off fun P hP o => g P hP (hB P hP o)
theorem nice_iff : Nice k ↔ TotallyRealFunctoriality.IsTotallyRealOrCM₂ k := ⟨fun ⟨_, h⟩ => h, fun h => ⟨inferInstance, h⟩⟩
variable {K : Fld} [NumberField K]
theorem under_place_eq_place (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) : AutomorphicTensorProduct.und h (pl K P hP) = pl k P hP :=
  IsDedekindDomain.HeightOneSpectrum.ext (AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := h) (w := pl K P hP) rfl).symm
theorem absNorm_place_eq_qN (P : Ideal Zb) (hP : P.IsMaximal) : Ideal.absNorm (pl k P hP).asIdeal = DworkFamily.St.qN k P := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
theorem fd_eq (B : Basic) (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) :
    resDeg K P / resDeg k P = AutomorphicTensorProduct.fd h (pl K P hP) := by
  obtain ⟨q1, qk, r0, -, hK, -⟩ := (B.frob k inferInstance).1 P hP
  obtain ⟨-, qK, -, -, -, -⟩ := (B.frob K inferInstance).1 P hP
  obtain ⟨dv, -⟩ := hK K inferInstance h
  obtain ⟨c, hc⟩ := dv
  rw [AutomorphicTensorProduct.fd, under_place_eq_place, absNorm_place_eq_qN, absNorm_place_eq_qN, qk, qK, hc, pow_mul, Nat.log_pow (Nat.one_lt_pow r0.ne' q1),
    Nat.mul_div_cancel_left _ r0]
theorem isBaseChange_iff_weakBaseChange (B : Basic) (h : k ≤ K) (A : W0.I k) (A' : W0.I K) : IsBC A A' ↔ AutomorphicTensorProduct.WBC h (toI A) (toI A') := by
  constructor
  · intro e
    exact cof_of e fun P hP e => by rw [← satake_eq_satake_toI, under_place_eq_place, ← satake_eq_satake_toI, ← fd_eq B h, e]
  · intro e
    exact almostEvery_of_eventually_cofinite e fun P hP e => by rw [satake_eq_satake_toI _ _ hP, satake_eq_satake_toI _ _ hP, fd_eq B h, e, under_place_eq_place]
theorem isTen_iff (A A' T : W0.I k) : IsSatakeTensor₂ A A' T ↔ AutomorphicTensorProduct.IsWeakTensorProduct₂ (toI A) (toI A') (toI T) := by
  constructor
  · intro e
    exact cof_of e fun P hP e => by rw [← satake_eq_satake_toI, ← satake_eq_satake_toI, ← satake_eq_satake_toI, e]; rfl
  · intro e
    exact almostEvery_of_eventually_cofinite e fun P hP e => by rw [satake_eq_satake_toI _ _ hP, satake_eq_satake_toI _ _ hP, satake_eq_satake_toI _ _ hP, e]; rfl
theorem isSatakeDual_iff (A A' : W0.I k) : IsSatakeDual A A' ↔ ∀ᶠ v in cofinite, AutomorphicTensorProduct.satI (toI A') v = (AutomorphicTensorProduct.satI (toI A) v).map (·⁻¹) := by
  constructor
  · intro e
    exact cof_of e fun P hP e => by rw [← satake_eq_satake_toI, ← satake_eq_satake_toI, e]
  · intro e
    exact almostEvery_of_eventually_cofinite e fun P hP e => by rw [satake_eq_satake_toI _ _ hP, satake_eq_satake_toI _ _ hP, e]
theorem tempered_iff_temperedAE_toI (I : AutomorphicTensorProduct.In) (A : W0.I k) : IsTemperedAlmostEverywhere₂ A ↔ CMBaseChange.IsTemperedAlmostEverywhere₃ (toI A) := by
  constructor
  · intro e
    have := cof_of (Q := fun v => ∀ z ∈ AutomorphicTensorProduct.satI (toI A) v, ‖z‖ = 1) e fun P hP e => by rw [← satake_eq_satake_toI]; exact e
    filter_upwards [this, AutomorphicTensorProduct.sph_ev I (toI A)] with v a b
    exact ⟨b, a⟩
  · intro e
    exact almostEvery_of_eventually_cofinite e fun P hP e => by rw [satake_eq_satake_toI _ _ hP]; exact e.2
end TensorDualLaws
end RegularReciprocity
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace TensorDualLaws
open DworkFamily.St (Fld Zb Qb AbsGaloisRat Off)
open World
def CardInf : Prop := ∀ (k : Fld) [NumberField k] (π : AutomorphicTensorProduct.CF k), π.f.Unitary → ∀ τ : k →+* ℂ, Multiset.card (π.f.inf τ) = π.rk
theorem under_smul {k : Fld} {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal k) (P : Ideal Zb) : (g • P).under (𝓞 k) = P.under (𝓞 k) := by
  ext x
  simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • algebraMap (𝓞 k) Zb x = algebraMap (𝓞 k) Zb x :=
    NumberField.RingOfIntegers.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).1 (inv_mem hg) _ (x : k).2)
  rw [this]
theorem max_smul {P : Ideal Zb} (g : AbsGaloisRat) (h : P.IsMaximal) : (g • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb g)
variable {k : Fld} [NumberField k]
theorem place_smul_of_mem_gal₂ {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal k) {P : Ideal Zb} (hP : P.IsMaximal) (h' : (g • P).IsMaximal) :
    pl k (g • P) h' = pl k P hP :=
  IsDedekindDomain.HeightOneSpectrum.ext (under_smul hg P)
theorem norm_prod_of (s : Multiset ℂ) (h0 : (0 : ℂ) ∉ s) (h : s.map (starRingEnd ℂ) = s.map (·⁻¹)) : ‖s.prod‖ = 1 := by
  have e : starRingEnd ℂ s.prod = s.prod⁻¹ := by rw [map_multiset_prod, h, Multiset.prod_map_inv, Multiset.map_id']
  have n0 : s.prod ≠ 0 := Multiset.prod_ne_zero h0
  have : Complex.normSq s.prod = 1 := by
    rw [← Complex.ofReal_inj, ← Complex.mul_conj, e, mul_inv_cancel₀ n0, Complex.ofReal_one]
  rw [Complex.normSq_eq_norm_sq] at this
  nlinarith [norm_nonneg s.prod, sq_nonneg (‖s.prod‖ - 1)]
theorem satake_toI_singleton (π : W0.C k) (v : AutomorphicTensorProduct.Pl k) : AutomorphicTensorProduct.satI (toI {π}) v = AutomorphicTensorProduct.sat ((toF π).f.loc v) := by
  rw [toI_singleton]; exact LocalLanglandsCorrespondence.pg.satake_isobaric_singleton₂ _ _
theorem sph_single (π : W0.C k) (v : AutomorphicTensorProduct.Pl k) : AutomorphicTensorProduct.SphI (toI {π}) v ↔ ((toF π).f.loc v).Sph := by
  rw [toI_singleton]; simp [AutomorphicTensorProduct.SphI]
theorem strongMultiplicityOneLaw_of_In (I : AutomorphicTensorProduct.In) : W0.StrongMultiplicityOneLaw := by
  rintro k ⟨_, -⟩ A B e
  apply toI_injective
  exact I.smo k _ _ (toI_unitary A) (toI_unitary B) (cof_of e fun P hP e => by rw [← satake_eq_satake_toI, ← satake_eq_satake_toI, e])
theorem w0_bas' (I : AutomorphicTensorProduct.In) (E : BaseChangeAndInduction.LocalExponentBounds) (ci : CardInf) : W0.CuspFormBasicLaws := by
  rintro k ⟨_, -⟩ π
  refine ⟨π.π.2.1, ?_, fun P hP s => ?_, fun P hP g hg => ?_, fun j => ⟨?_, fun j' h => ?_⟩⟩
  · exact almostEvery_of_eventually_cofinite (AutomorphicTensorProduct.sph_ev I (toI {π})) fun P hP s => (sph_iff π P hP).2 ((sph_single π _).1 s)
  · have s' := (sph_iff π P hP).1 s
    have s1 : AutomorphicTensorProduct.SphI (toI {π}) (pl k P hP) := (sph_single π _).2 s'
    rw [sat_eq π P hP]
    refine ⟨?_, fun m => LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric I s1 0 (by rw [satake_toI_singleton]; exact m) rfl, ?_⟩
    · have := AutomorphicTensorProduct.card_isobaricSatake_of_spherical I s1
      rw [satake_toI_singleton, ← rank_eq] at this
      rw [this]; simp only [World.rank, Multiset.map_singleton, Multiset.sum_singleton]
    · refine norm_prod_of _ (fun m => LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric I s1 0 (by rw [satake_toI_singleton]; exact m) rfl) ?_
      exact ((E k _ (toF π).f (pl k P hP) π.π.2.1 π.π.2.2).1 s').2
  · have h' := max_smul g hP
    rw [sph_iff π _ h', sph_iff π _ hP, sat_eq π _ h', sat_eq π _ hP, place_smul_of_mem_gal₂ hg hP h']
    exact ⟨Iff.rfl, rfl⟩
  · exact ci k (toF π) π.π.2.2 _
  · rw [inf_eq, inf_eq]
    congr 1
    exact RingHom.ext fun x => h x x.2
end TensorDualLaws
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace TensorDualLaws
theorem w0_down' (D : RamanujanSelberg.DnF) : W0.LDown := by
  intro F _ n φ hc hn cf
  obtain ⟨π, hr, hs, hi, -⟩ := D F ⟨n, hn, φ, cf⟩
  refine ⟨⟨inferInstance, π⟩, hr, fun P v a hP hv sa => ?_, fun j l hl => hi _ l hl⟩
  obtain ⟨s, e⟩ := hs v a sa
  have ev : v = pl F P hP := IsDedekindDomain.HeightOneSpectrum.ext hv
  subst ev
  exact ⟨⟨hP, s⟩, (sat_eq _ P hP).trans e⟩
theorem w0_up' (U : RamanujanSelberg.Up) : W0.LUp := by
  intro F _ n π hc hr
  subst hr
  obtain ⟨⟨m, pos, φ, cusp⟩, hm, hs, hi⟩ := U F π.π
  dsimp only at hm
  subst hm
  refine ⟨φ, cusp, fun P v hP hv s => ?_, fun j => hi _⟩
  have ev : v = pl F P hP := IsDedekindDomain.HeightOneSpectrum.ext hv
  subst ev
  rw [sat_eq _ P hP]
  exact hs _ ((sph_iff _ P hP).1 s)
end TensorDualLaws
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace TensorDualLaws
open DworkFamily.St (Fld Zb Qb AbsGaloisRat Off)
open World
variable {k : Fld} [NumberField k]
theorem alg_at {π : W0.C k} {w : ℤ} (a : Alg {π} w) (j : Qb →+* ℂ) :
    ∀ z ∈ π.π.1.2.inf (j.comp (algebraMap k Qb)), ∃ m : ℤ, z = (w : ℂ) / 2 - m := fun z hz =>
  a j z (by rw [isobaricInfinityType, Multiset.singleton_bind]; exact hz)
theorem exps (T : TotallyRealAndCMFunctoriality.Tempered π) (τ : k →+* ℂ) : ∀ b ∈ (π : AutomorphicRepresentationsGL.UC k).1.2.parameterAtEmbedding τ, b.2.re = 0 := by
  intro b hb
  rcases AutomorphicRepresentationsGL.GaloisRepresentationBasics.emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_real _ h] at hb
    obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.1 hb
    have a0 : a.2 = 0 := T.2.1 _ a ha
    rcases a with ⟨c | c, x⟩
    · have x0 : x = 0 := a0
      simp only [Multiset.mem_singleton] at hb; subst hb; simp [x0]
    · have x0 : x = 0 := a0
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp [x0]
  · rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_complex] at hb; exact T.2.2 w b hb
  · rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_conj_complex] at hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    exact T.2.2 w a ha
open DworkFamily.St (Qb)
theorem w0_ram' (R : CyclicBaseChange.RamAlg) (U : RamanujanSelberg.Up) (PI : CyclicBaseChange.TemperedOfCongruentAtInfinity) : W0.RamanujanPurityLaw := by
  rintro k ⟨_, hc⟩ π w a
  have j0 : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  refine ⟨fun P hP s z hz => ?_, fun j => ?_⟩
  · obtain ⟨f, hn, hs, hi⟩ := U k π.π
    have T := R k hc f ⟨_, _, hi (j0.comp (algebraMap k Qb)), fun x hx y hy => by
      obtain ⟨m, rfl⟩ := alg_at a j0 x hx
      obtain ⟨m', rfl⟩ := alg_at a j0 y hy
      exact ⟨m' - m, by simp⟩⟩
    rw [sat_eq π P hP] at hz
    exact T.2.2.2.1 _ _ (hs _ ((sph_iff π P hP).1 s)) z hz
  · have T := PI k hc π.π ⟨j.comp (algebraMap k Qb), fun x hx y hy => by
      obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.1 hy
      obtain ⟨m, rfl⟩ := alg_at a j x' hx'
      obtain ⟨m', rfl⟩ := alg_at a j y' hy'
      exact ⟨m' - m, by simp⟩⟩
    rw [inf_eq, inf_eq]
    show π.π.1.2.inf (AutomorphicRepresentationsGL.GaloisRepresentationBasics.conjugateEmbedding₄ (j.comp (algebraMap k Qb))) = _
    rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_conj]
    simp only [AutomorphicRepresentationsGL.pz, Multiset.map_map, Function.comp]
    refine Multiset.map_congr rfl fun b hb => ?_
    have re0 := exps T _ b hb
    obtain ⟨m, hm⟩ := alg_at a j _ (by rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq]; exact Multiset.mem_map_of_mem _ hb)
    have im0 : b.2.im = 0 := by
      have := congrArg Complex.im hm
      simpa using this
    have b0 : b.2 = 0 := Complex.ext re0 im0
    rw [b0]; push_cast; ring
end TensorDualLaws
end RegularReciprocity
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace TensorDualLaws
open DworkFamily.St (Fld Zb Qb AbsGaloisRat Off)
open World
theorem map_eq (B : Basic) {k K : Fld} {s : AbsGaloisRat} (m : Moves s k K) : k.map (s : Qb →ₐ[ℚ] Qb) = K := by
  have hG : ∀ g, g ∈ DworkFamily.St.Gal (k.map (s : Qb →ₐ[ℚ] Qb)) ↔ g ∈ DworkFamily.St.Gal K := by
    intro g
    rw [m g]
    simp only [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      have := h (s x) ⟨x, hx, rfl⟩
      show s.symm (g (s x)) = x
      rw [this]; exact s.symm_apply_apply x
    · rintro h _ ⟨x, hx, rfl⟩
      have : s.symm (g (s x)) = x := h x hx
      show g (s x) = s x
      calc g (s x) = s (s.symm (g (s x))) := (s.apply_symm_apply _).symm
        _ = s x := by rw [this]
  exact le_antisymm ((B.gal.1 _ K).1.1 fun g hg => (hG g).2 hg) ((B.gal.1 K _).1.1 fun g hg => (hG g).1 hg)
def sE (B : Basic) {k K : Fld} {s : AbsGaloisRat} (m : Moves s k K) : k ≃+* K :=
  ((IntermediateField.equivMap k (s : Qb →ₐ[ℚ] Qb)).trans (IntermediateField.equivOfEq (map_eq B m))).toRingEquiv
theorem coe_sE_apply (B : Basic) {k K : Fld} {s : AbsGaloisRat} (m : Moves s k K) (y : k) : ((sE B m y : K) : Qb) = s y := rfl
theorem coe_sE_symm_apply (B : Basic) {k K : Fld} {s : AbsGaloisRat} (m : Moves s k K) (x : K) : (((sE B m).symm x : k) : Qb) = s.symm x := by
  have := coe_sE_apply B m ((sE B m).symm x)
  rw [RingEquiv.apply_symm_apply] at this
  rw [this, s.symm_apply_apply]
def mkC {k : Fld} [NumberField k] (π : AutomorphicRepresentationsGL.UC k) : W0.C k := ⟨inferInstance, π⟩
open DworkFamily.St (Qb)
theorem w0_cj' (B : Basic) (T : RamanujanSelberg.Tr) : W0.LCj := by
  rintro k K s ⟨_, -⟩ ⟨_, -⟩ m π
  obtain ⟨pl', hpl, H⟩ := T K k (sE B m).symm
  obtain ⟨π', e1, e2, e3⟩ := H π.π
  refine ⟨mkC π', e1, fun P hP => ?_, fun j => ?_⟩
  · have hP' := max_smul s hP
    have ep : pl' (pl k P hP) = pl K (s • P) hP' := by
      refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
      rw [hpl, place_asIdeal_eq_under, place_asIdeal_eq_under]
      simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have : algebraMap (𝓞 k) DworkFamily.St.Zb (RingOfIntegers.mapRingHom ((sE B m).symm : K →+* k) x) =
          s⁻¹ • algebraMap (𝓞 K) DworkFamily.St.Zb x :=
        RingOfIntegers.ext (coe_sE_symm_apply B m (x : K))
      rw [this]
    rw [sph_iff _ _ hP', sph_iff π P hP, sat_eq _ _ hP', sat_eq π P hP, ← ep]
    exact ⟨(e3 _).1, (e3 _).2.1⟩
  · rw [inf_eq, inf_eq]
    refine Eq.trans ?_ (e2 ((j.comp (s : Qb →+* Qb)).comp (algebraMap k Qb)))
    show π'.1.2.inf _ = π'.1.2.inf _
    congr 1
    refine RingHom.ext fun x => ?_
    show j (x : Qb) = j (s (((sE B m).symm x : k) : Qb))
    rw [coe_sE_symm_apply, s.apply_symm_apply]
end TensorDualLaws
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace ExactBaseChange
open DworkFamily.St (Fld Zb Qb qN)
open St
open World TensorDualLaws AlmostEverywherePowerSumMatching

def WeakBaseChangeExactAtSpherical : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (A : AutomorphicTensorProduct.Isob k) (A' : AutomorphicTensorProduct.Isob K)
  (P : Ideal Zb) (hP : P.IsMaximal), TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → TotallyRealFunctoriality.IsTotallyRealOrCM₂ K → AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → AutomorphicTensorProduct.WBC h A A' →
  AutomorphicTensorProduct.SphI A (pl k P hP) → ∃ Y : Multiset ℂ, AutomorphicTensorProduct.SphI A' (pl K P hP) ∧
    AutomorphicTensorProduct.satI A (pl k P hP) = Y.map (fun z => (SymplecticTransfer.qv (pl k P hP) : ℂ) ^ (-z)) ∧
    AutomorphicTensorProduct.satI A' (pl K P hP) = Y.map (fun z => (SymplecticTransfer.qv (pl K P hP) : ℂ) ^ (-z))
def BaseChangeDictionary : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (A : W0.I k) (A' : W0.I K),
  World.IsBC A A' → AutomorphicTensorProduct.WBC h (toI A) (toI A')

theorem qv_pl_eq_qN {k : Fld} [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : SymplecticTransfer.qv (pl k P hP) = (qN k P : ℝ) := by
  rw [SymplecticTransfer.qv, place_asIdeal_eq_under, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rfl

theorem qN_eq_pow_resDeg_div₂ (B : Basic) {k K : Fld} (hk : IsFiniteOverRat k) (hK : IsFiniteOverRat K) (h : k ≤ K) {P : Ideal Zb} (hP : P.IsMaximal) :
    qN K P = qN k P ^ (resDeg K P / resDeg k P) := by
  obtain ⟨c, hc⟩ := deg_dvd B hk hK h hP
  rw [q_eq B hK hP, q_eq B hk hP, hc, pow_mul, Nat.mul_div_cancel_left _ (deg_pos B hk hP)]

theorem natCast_pow_cpow₂ {q : ℕ} (h : 0 < q) (e : ℕ) (z : ℂ) : (((q ^ e : ℕ) : ℝ) : ℂ) ^ z = (((q : ℝ) : ℂ) ^ z) ^ e := by
  rw [← Complex.cpow_nat_mul]
  push_cast
  have hl : (Complex.log (q : ℂ)).im = 0 := by
    have := Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) q)
    rw [Complex.ofReal_natCast] at this
    rw [← this, Complex.ofReal_im]
  rw [← Complex.cpow_natCast, ← Complex.cpow_mul, mul_comm]
  all_goals simp [Complex.mul_im, hl, Real.pi_pos, Real.pi_pos.le]

theorem bcx (B : Basic) (X : WeakBaseChangeExactAtSpherical) (D : BaseChangeDictionary) : W0.BaseChangeExactSpherical := by
  intro k K hk hK hkK A A' hb P hP hs
  obtain ⟨i1, c1⟩ := hk
  obtain ⟨i2, c2⟩ := hK
  obtain ⟨Y, s', e1, e2⟩ := X k K hkK (toI A) (toI A') P hP c1 c2 (toI_unitary A) (toI_unitary A') (D k K hkK A A' hb)
    ((spherical_iff_spherical_toI A P hP).1 hs)
  refine ⟨(spherical_iff_spherical_toI A' P hP).2 s', ?_⟩
  rw [satake_eq_satake_toI A' P hP, satake_eq_satake_toI A P hP, e1, e2, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  rw [qv_pl_eq_qN, qv_pl_eq_qN, qN_eq_pow_resDeg_div₂ B inferInstance inferInstance hkK hP]
  exact natCast_pow_cpow₂ (by have := q_gt B (inferInstance : IsFiniteOverRat k) hP; omega) _ _

end ExactBaseChange
end RegularReciprocity
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace PrimeDegreeCyclicDescent
open DworkFamily.St (Fld Zb Qb AbsGaloisRat Gal IsFrob)
open World TensorDualLaws
variable {k K : Fld} [NumberField k] [NumberField K]
theorem conj_fixed_of_galois_invariant (I : AutomorphicTensorProduct.In) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) {d : ℕ} {s : AbsGaloisRat} {σ : K ≃+* K}
    {η : AutomorphicRepresentationsGL.Hecke k} (C : AutomorphicRepresentationsGL.CycExt k K d s σ η) (π' : W0.C K) (hinv : ∀ g ∈ Gal k, IsGaloisConjugate₂ (W := W0) g {π'} {π'}) :
    BaseChangeAndInduction.cjI σ {toF π'} = {toF π'} := by
  have ub : AutomorphicTensorProduct.Unit ({toF π'} : AutomorphicTensorProduct.Isob K) := fun x m => by
    rw [Multiset.mem_singleton] at m; subst m; exact toF_unitary π'
  have uc : AutomorphicTensorProduct.Unit (BaseChangeAndInduction.cjI σ {toF π'}) := fun x m => by
    simp only [BaseChangeAndInduction.cjI, Multiset.map_singleton, Multiset.mem_singleton] at m; subst m
    exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary (toF_unitary π') σ
  have sph : AEv fun P => ∀ hP : P.IsMaximal, AutomorphicTensorProduct.SphI {toF π'} (pl K P hP) :=
    almostEvery_of_eventually_cofinite (AutomorphicTensorProduct.sph_ev I {toF π'}) fun P hP h _ => h
  obtain ⟨B1, h1⟩ := sph
  obtain ⟨B2, h2⟩ := hinv s C.mem
  refine smo K _ _ uc ub (cof_of (q := fun P => (∀ hP : (s • P).IsMaximal, AutomorphicTensorProduct.SphI {toF π'} (pl K (s • P) hP)) ∧
      satI {π'} (s • P) = satI {π'} P) ⟨B1 ∪ B2, fun P hP o => ⟨fun hP' => h1 _ hP'
        (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul fun p hp => o p (Finset.mem_union_left _ hp)) hP', h2 P hP fun p hp => o p (Finset.mem_union_right _ hp)⟩⟩
    fun P hP ⟨hs, he⟩ => ?_)
  have hsP : (s • P).IsMaximal := WeilDeligneTheory.smul_max hP s
  have bp := PolarisedDeformation.ka.below_pt C.res P hP
  have e1 := BaseChangeAndInduction.UnitarityOfLifts.isobaricSatake_conj_below hG hE σ {toF π'} ub (pl K (s • P) hsP) (hs hsP)
  change AutomorphicTensorProduct.satI (BaseChangeAndInduction.cjI σ {toF π'}) (PolarisedDeformation.pt K P hP).v = AutomorphicTensorProduct.satI {toF π'} (pl K P hP)
  rw [← bp]
  refine e1.trans ?_
  rw [← toI_singleton, ← satake_eq_satake_toI, ← satake_eq_satake_toI, he]
end PrimeDegreeCyclicDescent
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Classical
open NumberField Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RegularAlgebraicWeight
open DworkFamily.St (Fld Zb Qb)
open AdelicSymplecticBasics (Pl)
def WeightedCharPolyAtPlace {k : Fld} [NumberField k] (e : ℤ) (N : ℕ) (w : Pl k) (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun α => X - C (((Real.sqrt (SymplecticTransfer.qv w) : ℝ) : ℂ) ^ ((N : ℤ) - 1 - e) * α)).prod
def IsRegularAlgebraicOfWeight {k : Fld} [NumberField k] {N : ℕ} (P : AutomorphicRepresentationsGL.Cusp k (Fin N)) (e : ℤ) : Prop :=
  ∀ τ, Multiset.card (P.inf τ) = N ∧ (P.inf τ).Nodup ∧ ∀ z ∈ P.inf τ, ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((N : ℂ) - 1) / 2
def HasAttachedIntegralRep {k : Fld} [NumberField k] (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {N : ℕ} (P : AutomorphicRepresentationsGL.Cusp k (Fin N)) (e : ℤ) : Prop :=
  ∃ r : AutomorphyLiftingStatement.Rep N (AutomorphyLiftingStatement.Ol p), AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (CharactersWithLocalConditions.Gal k) (AutomorphyLiftingStatement.gen r) ∧
    ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ UnitaryTraceFormula.ovP k p → (P.loc w).Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (WeightedCharPolyAtPlace e N w (AutomorphicTensorProduct.sat (P.loc w)))
def CoreCM : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (N : ℕ)
  (P : AutomorphicRepresentationsGL.Cusp k (Fin N)) (e : ℤ) (ω : AutomorphicRepresentationsGL.Hecke (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k)), 0 < N → P.Unitary → (∀ x, ‖(ω.χ x : ℂ)‖ = 1) →
  (∃ s : ℂ, ∀ w, ((ω.re w (-1) : ℂˣ) : ℂ) = s) →
  P.cj (IsCMField.complexConj k).toRingEquiv = P.dual.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) ω) → IsRegularAlgebraicOfWeight P e → HasAttachedIntegralRep p ι P e
def CoreTR : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (N : ℕ)
  (P : AutomorphicRepresentationsGL.Cusp k (Fin N)) (e : ℤ) (ω : AutomorphicRepresentationsGL.Hecke k), 0 < N → P.Unitary → (∀ x, ‖(ω.χ x : ℂ)‖ = 1) →
  (∃ s : ℂ, ∀ w, ((ω.re w (-1) : ℂˣ) : ℂ) = s) → P.dual.tw ω = P → IsRegularAlgebraicOfWeight P e → HasAttachedIntegralRep p ι P e
end RegularAlgebraicWeight
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Classical Pointwise
open NumberField Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RegularAlgebraicWeight
open DworkFamily.St
open World St
def InfCard : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (P : AutomorphicRepresentationsGL.Cusp k (Fin N)), 0 < N → ∀ τ : k →+* ℂ,
  Multiset.card (P.inf τ) = N
def UnitaryCuspSphericalAE : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (P : AutomorphicRepresentationsGL.Cusp k (Fin N)), 0 < N → P.Unitary →
  ∀ᶠ w in Filter.cofinite, (P.loc w).Sph
abbrev cf {k : Fld} [NumberField k] (π : W0.C k) : AutomorphicRepresentationsGL.Cusp k (Fin (W0.rk π)) := π.π.1.2
theorem cf_unitary {k : Fld} [NumberField k] (π : W0.C k) : (cf π).Unitary := π.π.2.2
theorem cuspForm_rank_pos {k : Fld} (π : W0.C k) : 0 < W0.rk π := π.π.2.1
theorem ext_emb {k : Fld} (τ : k →+* ℂ) : ∃ j : Qb →+* ℂ, j.comp (algebraMap k Qb) = τ := by
  let _ := τ.toAlgebra
  have : Algebra.IsAlgebraic k Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  refine ⟨(IsAlgClosed.lift : Qb →ₐ[k] ℂ).toRingHom, ?_⟩
  ext x
  exact (IsAlgClosed.lift : Qb →ₐ[k] ℂ).commutes x
theorem reg_of (hI : InfCard) {k : Fld} [NumberField k] (π : W0.C k) (w : ℤ) (ha : Alg (W := W0) {π} w)
    (hr : Reg (W := W0) {π}) : IsRegularAlgebraicOfWeight (cf π) ((W0.rk π : ℤ) - 1 - w) := by
  intro τ
  obtain ⟨j, hj⟩ := ext_emb τ
  have hi : isobaricInfinityType (W := W0) {π} j = (cf π).inf τ := by
    rw [← hj]
    simp only [isobaricInfinityType, Multiset.singleton_bind]
    rfl
  refine ⟨hI k _ _ (cuspForm_rank_pos π) τ, hi ▸ hr j, fun z hz => ?_⟩
  obtain ⟨m, hm⟩ := ha j z (hi ▸ hz)
  refine ⟨-m, ?_⟩
  rw [hm]
  push_cast
  ring
theorem cof_of {k : Fld} [NumberField k] (B : Finset ℕ) (q : AdelicSymplecticBasics.Pl k → Prop)
    (h : ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, Off B P → q (WeilDeligneTheory.ptP k inferInstance P hP).v) : ∀ᶠ w in Filter.cofinite, q w := by
  refine Filter.eventually_cofinite.2 (Set.Finite.subset (Set.Finite.biUnion (s := {x ∈ (B : Set ℕ) | x.Prime})
    (B.finite_toSet.subset fun x hx => hx.1) fun x hx => Ideal.finite_factors
      (I := Ideal.span {(x : 𝓞 k)}) ?_) fun w hw => ?_)
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hx.2.ne_zero
  · obtain ⟨P, hP, hu⟩ := WeilDeligneTheory.exists_over k w
    have hv : (WeilDeligneTheory.ptP k inferInstance P hP).v = w := IsDedekindDomain.HeightOneSpectrum.ext hu
    by_contra hn
    refine hw (hv ▸ h P hP fun x hx hxp hxP => hn (Set.mem_biUnion ⟨hx, hxp⟩ ?_))
    show w.asIdeal ∣ Ideal.span {(x : 𝓞 k)}
    rw [Ideal.dvd_span_singleton, ← hu]
    show algebraMap (𝓞 k) Zb (x : 𝓞 k) ∈ P
    rwa [map_natCast]
def HeckeCM : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (η : AbsGaloisRat → ℂˣ), IsConstantSignCharacter k η →
    ∃ ω : AutomorphicRepresentationsGL.Hecke (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k), (∀ x, ‖(ω.χ x : ℂ)‖ = 1) ∧ (∃ s : ℂ, ∀ v, ((ω.re v (-1) : ℂˣ) : ℂ) = s) ∧
      AEv fun P => ∀ hP : P.IsMaximal, (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) ω).Unr (WeilDeligneTheory.ptP k inferInstance P hP).v ∧
        ∀ f, IsFrob k P f →
          (((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) ω).loc (WeilDeligneTheory.ptP k inferInstance P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) = η f⁻¹
def ConjSelfDualUpToTwist : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (P : AutomorphicRepresentationsGL.Cusp k (Fin N)) (ψ : AutomorphicRepresentationsGL.Hecke k), 0 < N →
  P.Unitary → (∀ x, ‖(ψ.χ x : ℂ)‖ = 1) → (∀ᶠ w in Filter.cofinite, ∃ (a : Multiset ℂ) (c : ℂ), (P.loc w).Sph ∧
    AutomorphicTensorProduct.sat (P.loc w) = a ∧ (P.loc (UnitaryLift.cP w)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (UnitaryLift.cP w)) = a.map (fun z => c * z⁻¹) ∧ ψ.Unr w ∧
      ((ψ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) = c) → P.cj (IsCMField.complexConj k).toRingEquiv = P.dual.tw ψ
def UnderC : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (c : AbsGaloisRat), AutomorphicRepresentationsGL.IsCx c → ∀ (P : Ideal Zb)
  (w : IsDedekindDomain.HeightOneSpectrum (𝓞 k)), P.under (𝓞 k) = w.asIdeal → (c⁻¹ • P).under (𝓞 k) = (AutomorphyLiftingStatement.conjPlace k w).asIdeal
def plW (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : AdelicSymplecticBasics.Pl k := (WeilDeligneTheory.ptP k inferInstance P hP).v
theorem conjPlace_injective {k : Fld} [NumberField k] [IsCMField k] : Function.Injective (UnitaryLift.cP (E := k)) := by
  intro a b h
  apply IsDedekindDomain.HeightOneSpectrum.ext
  have h2 := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h
  exact Ideal.comap_injective_of_surjective _ (IsCMField.ringOfIntegersComplexConj k).surjective h2
theorem conjSelfDual_of_polarised₂ (hC : ConjSelfDualUpToTwist) (hU : UnderC) (hS : UnitaryCuspSphericalAE) (B : Basic) {k : Fld} [NumberField k] [IsCMField k] (π : W0.C k) (η : AbsGaloisRat → ℂˣ) (ω : AutomorphicRepresentationsGL.Hecke (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k))
    (u : ∀ x, ‖(ω.χ x : ℂ)‖ = 1)
    (hω : AEv fun P => ∀ hP : P.IsMaximal, (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) ω).Unr (WeilDeligneTheory.ptP k inferInstance P hP).v ∧
        ∀ f, IsFrob k P f →
          (((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) ω).loc (WeilDeligneTheory.ptP k inferInstance P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) = η f⁻¹)
    (hp : IsConjugateSelfDualTwist (W := W0) {π} η) :
    (cf π).cj (IsCMField.complexConj k).toRingEquiv = (cf π).dual.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) ω) := by
  obtain ⟨c, hc⟩ := B.cm.1
  have hcc : c⁻¹ = c := inv_eq_of_mul_eq_one_right (B.cm.2.1 c hc).1
  obtain ⟨B1, h1⟩ := hω
  obtain ⟨B2, h2⟩ := hp c hc
  set ψ := LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) ω
  suffices H : ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, Off (B1 ∪ B2) P → (fun w => ψ.Unr w ∧
      AutomorphicTensorProduct.sat ((cf π).loc (UnitaryLift.cP w)) = (AutomorphicTensorProduct.sat ((cf π).loc w)).map fun z => ((ψ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * z⁻¹)
      (WeilDeligneTheory.ptP k inferInstance P hP).v by
    have s1 := hS k _ (cf π) (cuspForm_rank_pos π) (cf_unitary π)
    have s2 := conjPlace_injective.tendsto_cofinite.eventually s1
    refine hC k _ (cf π) ψ (cuspForm_rank_pos π) (cf_unitary π) (fun x => u _) ?_
    filter_upwards [s1, s2, cof_of (B1 ∪ B2) (fun w => ψ.Unr w ∧
      AutomorphicTensorProduct.sat ((cf π).loc (UnitaryLift.cP w)) = (AutomorphicTensorProduct.sat ((cf π).loc w)).map fun z => ((ψ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * z⁻¹) H]
      with w a b d using ⟨_, _, a, rfl, b, d.2, d.1, rfl⟩
  intro P hP hO
  have o1 : Off B1 P := fun x hx => hO x (Finset.mem_union_left _ hx)
  have o2 : Off B2 P := fun x hx => hO x (Finset.mem_union_right _ hx)
  obtain ⟨f, hf⟩ := ((B.frob k inferInstance).1 P hP).2.2.2.1
  refine ⟨(h1 P hP o1 hP).1, ?_⟩
  have e1 := h2 P hP o2 f hf
  have hs : ∀ Q : Ideal Zb, ∀ hQ : Q.IsMaximal, satI (W := W0) {π} Q = AutomorphicTensorProduct.sat ((cf π).loc (plW k Q hQ)) :=
    fun Q hQ => by
      simp only [satI, Multiset.singleton_bind]
      show (if hQ : Q.IsMaximal then _ else 0) = _
      rw [dif_pos hQ]
      rfl
  have hm : (c • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb c)
  have hv : plW k (c • P) hm = UnitaryLift.cP (plW k P hP) := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    have := hU k c hc P (WeilDeligneTheory.ptP k inferInstance P hP).v rfl
    rw [hcc] at this
    exact this
  show AutomorphicTensorProduct.sat ((cf π).loc (UnitaryLift.cP (plW k P hP))) = (AutomorphicTensorProduct.sat ((cf π).loc (plW k P hP))).map
    fun z => ((ψ.loc (plW k P hP) (SymplecticTransfer.unif _) : ℂˣ) : ℂ) * z⁻¹
  rw [← hv, ← hs _ hm, e1, hs P hP]
  have e4 : ((ψ.loc (plW k P hP) (SymplecticTransfer.unif (plW k P hP)) : ℂˣ) : ℂ) = η f⁻¹ := (h1 P hP o1 hP).2 f hf
  rw [e4]
theorem rel_cm (hH : HeckeCM) (hC : ConjSelfDualUpToTwist) (hU : UnderC) (hS : UnitaryCuspSphericalAE) (B : Basic) {k : Fld} [NumberField k] [IsCMField k] (π : W0.C k) (η : AbsGaloisRat → ℂˣ) (hη : IsConstantSignCharacter k η)
    (hp : IsConjugateSelfDualTwist (W := W0) {π} η) : ∃ ω : AutomorphicRepresentationsGL.Hecke (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k), (∀ x, ‖(ω.χ x : ℂ)‖ = 1) ∧
      (∃ s : ℂ, ∀ v, ((ω.re v (-1) : ℂˣ) : ℂ) = s) ∧
      (cf π).cj (IsCMField.complexConj k).toRingEquiv = (cf π).dual.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) ω) := by
  obtain ⟨ω, u, s, h⟩ := hH k η hη
  exact ⟨ω, u, s, conjSelfDual_of_polarised₂ hC hU hS B π η ω u h hp⟩
def HeckeTR : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (η : AbsGaloisRat → ℂˣ), IsConstantSignCharacter k η →
    ∃ ω : AutomorphicRepresentationsGL.Hecke k, (∀ x, ‖(ω.χ x : ℂ)‖ = 1) ∧ (∃ s : ℂ, ∀ v, ((ω.re v (-1) : ℂˣ) : ℂ) = s) ∧
      AEv fun P => ∀ hP : P.IsMaximal, ω.Unr (WeilDeligneTheory.ptP k inferInstance P hP).v ∧ ∀ f, IsFrob k P f →
        ((ω.loc (WeilDeligneTheory.ptP k inferInstance P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) = η f⁻¹
def DualTw : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (P : AutomorphicRepresentationsGL.Cusp k (Fin N)) (ω : AutomorphicRepresentationsGL.Hecke k), 0 < N → P.Unitary →
  (∀ x, ‖(ω.χ x : ℂ)‖ = 1) → (∀ᶠ w in Filter.cofinite, (P.loc w).Sph ∧ ω.Unr w ∧
    AutomorphicTensorProduct.sat (P.loc w) = (AutomorphicTensorProduct.sat (P.loc w)).map fun z => ((ω.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * z⁻¹) → P.dual.tw ω = P
theorem dual_tr (hD : DualTw) (hS : UnitaryCuspSphericalAE) (hb : W0.CuspFormBasicLaws) (B : Basic) {k : Fld} [NumberField k] [IsTotallyReal k] (π : W0.C k) (η : AbsGaloisRat → ℂˣ) (ω : AutomorphicRepresentationsGL.Hecke k)
    (u : ∀ x, ‖(ω.χ x : ℂ)‖ = 1) (hω : AEv fun P => ∀ hP : P.IsMaximal, ω.Unr (WeilDeligneTheory.ptP k inferInstance P hP).v ∧
      ∀ f, IsFrob k P f → ((ω.loc (WeilDeligneTheory.ptP k inferInstance P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) = η f⁻¹)
    (hp : IsConjugateSelfDualTwist (W := W0) {π} η) : (cf π).dual.tw ω = cf π := by
  obtain ⟨c, hc⟩ := B.cm.1
  have hck : c ∈ Gal k := ((B.cm.2.2.2.2 k inferInstance).2.1.1 ⟨inferInstance, inferInstance⟩) c hc
  obtain ⟨B1, h1⟩ := hω
  obtain ⟨B2, h2⟩ := hp c hc
  suffices H : ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, Off (B1 ∪ B2) P → (fun w => ω.Unr w ∧
      AutomorphicTensorProduct.sat ((cf π).loc w) = (AutomorphicTensorProduct.sat ((cf π).loc w)).map fun z => ((ω.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * z⁻¹)
      (WeilDeligneTheory.ptP k inferInstance P hP).v by
    refine hD k _ (cf π) ω (cuspForm_rank_pos π) (cf_unitary π) u ?_
    filter_upwards [hS k _ (cf π) (cuspForm_rank_pos π) (cf_unitary π), cof_of (B1 ∪ B2) (fun w => ω.Unr w ∧
      AutomorphicTensorProduct.sat ((cf π).loc w) = (AutomorphicTensorProduct.sat ((cf π).loc w)).map fun z => ((ω.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * z⁻¹) H] with w a b using ⟨a, b⟩
  intro P hP hO
  have o1 : Off B1 P := fun x hx => hO x (Finset.mem_union_left _ hx)
  have o2 : Off B2 P := fun x hx => hO x (Finset.mem_union_right _ hx)
  obtain ⟨f, hf⟩ := ((B.frob k inferInstance).1 P hP).2.2.2.1
  refine ⟨(h1 P hP o1 hP).1, ?_⟩
  have e1 := h2 P hP o2 f hf
  have e2 := ((hb k ⟨inferInstance, Or.inl inferInstance⟩ π).2.2.2.1 P hP c hck).2
  have hs : ∀ Q : Ideal Zb, ∀ hQ : Q.IsMaximal, satI (W := W0) {π} Q = AutomorphicTensorProduct.sat ((cf π).loc (plW k Q hQ)) :=
    fun Q hQ => by
      simp only [satI, Multiset.singleton_bind]
      show (if hQ : Q.IsMaximal then _ else 0) = _
      rw [dif_pos hQ]
      rfl
  have e3 : satI (W := W0) {π} (c • P) = satI (W := W0) {π} P := by
    simp only [satI, Multiset.singleton_bind]
    exact e2
  rw [e3, hs P hP, ← (h1 P hP o1 hP).2 f hf] at e1
  exact e1
theorem rel_tr (hH : HeckeTR) (hD : DualTw) (hS : UnitaryCuspSphericalAE) (hb : W0.CuspFormBasicLaws) (B : Basic) {k : Fld} [NumberField k] [IsTotallyReal k] (π : W0.C k) (η : AbsGaloisRat → ℂˣ) (hη : IsConstantSignCharacter k η)
    (hp : IsConjugateSelfDualTwist (W := W0) {π} η) : ∃ ω : AutomorphicRepresentationsGL.Hecke k, (∀ x, ‖(ω.χ x : ℂ)‖ = 1) ∧
      (∃ s : ℂ, ∀ v, ((ω.re v (-1) : ℂˣ) : ℂ) = s) ∧ (cf π).dual.tw ω = cf π := by
  obtain ⟨ω, u, s, h⟩ := hH k η hη
  exact ⟨ω, u, s, dual_tr hD hS hb B π η ω u h hp⟩
theorem prime_mem (P : Ideal Zb) (hP : P.IsMaximal) (n : ℕ) (hn : (n : Zb) ∈ P) (h0 : n ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ (q : Zb) ∈ P := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl h0
  | one => exact absurd ((Ideal.eq_top_iff_one P).2 (by simpa using hn)) hP.ne_top
  | prime q hq => exact ⟨q, hq, dvd_rfl, hn⟩
  | mul a b ha hb =>
    rw [Nat.cast_mul] at hn
    rcases hP.isPrime.mem_or_mem hn with h | h
    · obtain ⟨q, hq, hd, hm⟩ := ha h (left_ne_zero_of_mul h0)
      exact ⟨q, hq, hd.mul_right b, hm⟩
    · obtain ⟨q, hq, hd, hm⟩ := hb h (right_ne_zero_of_mul h0)
      exact ⟨q, hq, hd.mul_left a, hm⟩
theorem place (hS : UnitaryCuspSphericalAE) {k : Fld} [NumberField k] (p : ℕ) [Fact p.Prime] {N : ℕ} {P₀ : AutomorphicRepresentationsGL.Cusp k (Fin N)} (hN : 0 < N)
    (hU : P₀.Unitary) : ∃ B : Finset ℕ, ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, Off B P →
      (P₀.loc (WeilDeligneTheory.ptP k inferInstance P hP).v).Sph ∧ (WeilDeligneTheory.ptP k inferInstance P hP).v ∉ UnitaryTraceFormula.ovP k p := by
  have hfin := Filter.eventually_cofinite.1 (hS k N P₀ hN hU)
  refine ⟨insert p (hfin.toFinset.biUnion fun v => (Ideal.absNorm v.asIdeal).primeFactors), fun P hP hO => ⟨?_, ?_⟩⟩
  · by_contra hns
    have hv : (WeilDeligneTheory.ptP k inferInstance P hP).v ∈ hfin.toFinset := hfin.mem_toFinset.2 hns
    have hmem : ((Ideal.absNorm (WeilDeligneTheory.ptP k inferInstance P hP).v.asIdeal : ℕ) : Zb) ∈ P := by
      have := Ideal.absNorm_mem (WeilDeligneTheory.ptP k inferInstance P hP).v.asIdeal
      have h3 : algebraMap (𝓞 k) Zb (Ideal.absNorm (WeilDeligneTheory.ptP k inferInstance P hP).v.asIdeal : 𝓞 k) ∈ P := this
      rwa [map_natCast] at h3
    have hne : Ideal.absNorm (WeilDeligneTheory.ptP k inferInstance P hP).v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact (WeilDeligneTheory.ptP k inferInstance P hP).v.ne_bot
    obtain ⟨q, hq, hqd, hqP⟩ := prime_mem P hP _ hmem hne
    exact hO q (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨_, hv, Nat.mem_primeFactors.2 ⟨hq, hqd, hne⟩⟩)) hq hqP
  · intro hm
    have h3 : algebraMap (𝓞 k) Zb (p : 𝓞 k) ∈ P := hm
    rw [map_natCast] at h3
    exact hO p (Finset.mem_insert_self _ _) (Fact.out) h3
theorem residueCard_eq_qN {k : Fld} [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) :
    SymplecticTransfer.qv (WeilDeligneTheory.ptP k inferInstance P hP).v = (qN k P : ℝ) := by
  rw [SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rfl
theorem rep_gen {k : Fld} {p N : ℕ} [Fact p.Prime] {r : AutomorphyLiftingStatement.Rep N (AutomorphyLiftingStatement.Ol p)} (hr : AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal k) r) :
    IsRep k (AutomorphyLiftingStatement.gen r) := by
  refine ⟨fun a ha b hb => ?_, hr.2⟩
  rw [AutomorphyLiftingStatement.gen, AutomorphyLiftingStatement.gen, AutomorphyLiftingStatement.gen, hr.1 a ha b hb, map_mul]
theorem out_of (hS : UnitaryCuspSphericalAE) (B : Basic) {k : Fld} [NumberField k] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (π : W0.C k) (w : ℤ)
    (h : HasAttachedIntegralRep p ι (cf π) ((W0.rk π : ℤ) - 1 - w)) :
    ∃ ρ : Rep p (W0.rk π), IsRep k ρ ∧ IsSemisimpleOver k ρ ∧ IsUnramifiedAlmostEverywhere k ρ ∧ FrobeniusSatakeMatch ι {π} w ρ := by
  obtain ⟨r, hr, hs, hF⟩ := h
  obtain ⟨B, hB⟩ := place hS p (cuspForm_rank_pos π) (cf_unitary π)
  have key : ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, Off B P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P r
      (WeightedCharPolyAtPlace ((W0.rk π : ℤ) - 1 - w) (W0.rk π) (WeilDeligneTheory.ptP k inferInstance P hP).v
        (AutomorphicTensorProduct.sat ((cf π).loc (WeilDeligneTheory.ptP k inferInstance P hP).v))) := fun P hP hO =>
    hF _ ⟨P, hP, rfl⟩ (hB P hP hO).2 (hB P hP hO).1
  refine ⟨AutomorphyLiftingStatement.gen r, rep_gen hr, hs, ⟨B, fun P hP hO g hg => ?_⟩, ⟨B, fun P hP hO f hf => ?_⟩⟩
  · show AutomorphyLiftingStatement.gen r g = 1
    rw [AutomorphyLiftingStatement.gen, (key P hP hO).1 g hg, map_one]
  · have h2 := congrArg (Polynomial.map ι.symm.toRingHom) ((key P hP hO).2 f hf)
    rw [Polynomial.map_map] at h2
    have hid : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ := by ext x; simp
    rw [hid, Polynomial.map_id] at h2
    refine h2.trans ?_
    have hs : satI (W := W0) {π} P = AutomorphicTensorProduct.sat ((cf π).loc (WeilDeligneTheory.ptP k inferInstance P hP).v) := by
      simp only [satI, Multiset.singleton_bind]
      show (if hP : P.IsMaximal then _ else 0) = _
      rw [dif_pos hP]
      rfl
    rw [hs, WeightedCharPolyAtPlace, residueCard_eq_qN]
    have he : ((W0.rk π : ℤ) - 1 - ((W0.rk π : ℤ) - 1 - w)) = w := by ring
    rw [he]
theorem gal_of (hHC : HeckeCM) (hHT : HeckeTR) (hCM : CoreCM) (hTR : CoreTR) (hI : InfCard) (hS : UnitaryCuspSphericalAE) (hD : DualTw) (hb : W0.CuspFormBasicLaws) (hC : ConjSelfDualUpToTwist) (hU : UnderC)
    (B : Basic) : W0.GaloisRepOfForms True := by
  intro k hk p _ ι π w n hn ha hr polarization_condition
  obtain ⟨nf, hc⟩ := hk
  obtain ⟨η, hη, hp⟩ := polarization_condition trivial
  subst hn
  refine out_of hS B p ι π w ?_
  rcases hc with htr | hcm
  · obtain ⟨ω, u, s, hd⟩ := rel_tr hHT hD hS hb B π η hη hp
    exact hTR k p ι _ (cf π) _ ω (cuspForm_rank_pos π) (cf_unitary π) u s hd (reg_of hI π w ha hr)
  · obtain ⟨ω, u, s, hd⟩ := rel_cm hHC hC hU hS B π η hη hp
    exact hCM k p ι _ (cf π) _ ω (cuspForm_rank_pos π) (cf_unitary π) u s hd (reg_of hI π w ha hr)
end RegularAlgebraicWeight
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace HeckeCharacterAttachment
def DSetup : Prop := ∀ {l : ℕ} [Fact (Nat.Prime l)] {K : CharactersWithLocalConditions.Fld} [NumberField K] (ι : AutomorphyLiftingStatement.Ql l ≃+* ℂ)
  (θ : CharactersWithLocalConditions.G → (AutomorphyLiftingStatement.Ol l)ˣ), AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal K) (PolarisedDeformation.c1 θ) →
    (∀ (P : Ideal CharactersWithLocalConditions.Zb), P.IsMaximal → (l : CharactersWithLocalConditions.Zb) ∈ P → ∃ M, PadicHodge.deRhamWithHodgeTateWeights 1 l K P (PolarisedDeformation.c1 θ) M) →
      ∃ (η : AutomorphicRepresentationsGL.Hecke K) (a : (K →+* ℂ) → ℤ) (ν : CharactersWithLocalConditions.G → (AutomorphyLiftingStatement.Ol l)ˣ),
        (AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η fun g => ((θ g : AutomorphyLiftingStatement.Ol l) : AutomorphyLiftingStatement.Ql l)) ∧ (η.cusp.Wt fun τ _ => a τ) ∧ LocalCoefficients.IsRChar ι η a ν ∧
          ∀ g ∈ CharactersWithLocalConditions.Gal K, ν g = θ g
def DHt : Prop := ∀ {l : ℕ} [Fact (Nat.Prime l)] {K : CharactersWithLocalConditions.Fld} [NumberField K] {ι : AutomorphyLiftingStatement.Ql l ≃+* ℂ}
  {η : AutomorphicRepresentationsGL.Hecke K} {a : (K →+* ℂ) → ℤ} {ν θ : CharactersWithLocalConditions.G → (AutomorphyLiftingStatement.Ol l)ˣ}, LocalCoefficients.IsRChar ι η a ν → (∀ g ∈ CharactersWithLocalConditions.Gal K, ν g = θ g) →
    ∀ {w : (CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql l) → ℤ},
      (∀ (P : Ideal CharactersWithLocalConditions.Zb), P.IsMaximal → (l : CharactersWithLocalConditions.Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights 1 l K P (PolarisedDeformation.c1 θ) fun j => {w j}) →
        ∀ (j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql l), a (ι.toRingHom.comp (j.comp (algebraMap K CharactersWithLocalConditions.Qb))) = w j
def CharacterAttached : Prop := ∀ {l : ℕ} [Fact (Nat.Prime l)] {K : CharactersWithLocalConditions.Fld} [NumberField K] (ι : AutomorphyLiftingStatement.Ql l ≃+* ℂ) (e : ℤ)
  (θ : CharactersWithLocalConditions.G → (AutomorphyLiftingStatement.Ol l)ˣ) {χ : AutomorphicRepresentationsGL.Hecke K} {μ : CharactersWithLocalConditions.G → AutomorphyLiftingStatement.Ql l}, AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal K) (PolarisedDeformation.c1 θ) →
    AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι χ μ → (∀ g ∈ CharactersWithLocalConditions.Gal K, μ g = ((θ g : AutomorphyLiftingStatement.Ol l) : AutomorphyLiftingStatement.Ql l) * AutomorphyLiftingStatement.eps l g ^ e) → PolarisedDeformation.IsAttachedIntegerExponent χ.cusp ι e (PolarisedDeformation.c1 θ)
def InfinityTypeMulAbs : Prop := ∀ {L : CharactersWithLocalConditions.Fld} [NumberField L] (η : AutomorphicRepresentationsGL.Hecke L) (z : ℂ) (φ : L →+* ℂ),
  (η.mul (AutomorphicRepresentationsGL.Hecke.abs L z)).cusp.inf φ = (η.cusp.inf φ).map fun x => x + z
def SatakeTwistAbs : Prop := ∀ {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp k (Fin n)}, 0 < n → ∀ {v : AutomorphicTensorProduct.Pl k} (y : ℂ),
  (π.loc v).Sph → ((π.twAbs y).loc v).Sph → AutomorphicTensorProduct.sat ((π.twAbs y).loc v) = (AutomorphicTensorProduct.sat (π.loc v)).map fun a => (SymplecticTransfer.qv v : ℂ) ^ (-y) * a
def AlgebraicCharacterAtEmbedding : Prop := ∀ {M : Type} [Field M] [NumberField M] {η : AutomorphicRepresentationsGL.Hecke M} {a : (M →+* ℂ) → ℤ}, LocalCoefficients.Alg η a →
  ∀ (φ : M →+* ℂ) (z : ℂˣ), (η.χ (AutomorphicRepresentationsGL.iE φ z) : ℂ) = AutomorphicRepresentationsGL.chC (-a φ - -a (AutomorphicRepresentationsGL.conjugation₂ φ)) ((((-a φ : ℤ) : ℂ) + ((-a (AutomorphicRepresentationsGL.conjugation₂ φ) : ℤ) : ℂ)) / 2) z
def AbsAtEmbeddingEqNormSq : Prop := ∀ {M : Type} [Field M] [NumberField M] (φ : M →+* ℂ) (z : ℂˣ), AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.iE φ z) = ‖(z : ℂ)‖ ^ 2
def DWt : Prop := ∀ {k : CharactersWithLocalConditions.Fld} [NumberField k] {χ : AutomorphicRepresentationsGL.Hecke k} {a : (k →+* ℂ) → Fin 1 → ℤ},
  χ.cusp.Wt a → LocalCoefficients.Alg χ fun τ => a τ 0
def AbsCharacterUnramified : Prop := ∀ {K : CharactersWithLocalConditions.Fld} [NumberField K] (z : ℂ) (v : AutomorphicTensorProduct.Pl K), (AutomorphicRepresentationsGL.Hecke.abs K z).Unr v
def RankOneRepEqDet : Prop := ∀ {A : Type} [CommRing A] (ρ : AutomorphyLiftingStatement.Rep 1 A), ρ = TensorProductLifting.dg fun _ g => Matrix.GeneralLinearGroup.det (ρ g)
structure Deep : Prop where
  setup : DSetup
  ht : DHt
  att : CharacterAttached
  inf : InfinityTypeMulAbs
  sat : SatakeTwistAbs
  alg : AlgebraicCharacterAtEmbedding
  abI : AbsAtEmbeddingEqNormSq
  wt : DWt
  abs : AbsCharacterUnramified
  r1 : RankOneRepEqDet
  I : AutomorphicTensorProduct.In
  lat : DworkFamily.T.StableLatticeExists₅
  ctx : ∀ (p : ℕ) [Fact p.Prime], PadicHodgeComparison.Ctx p
theorem cusp_mul {K : CharactersWithLocalConditions.Fld} [NumberField K] (η : AutomorphicRepresentationsGL.Hecke K) (z : ℂ) :
    η.cusp.twAbs z = (η.mul (AutomorphicRepresentationsGL.Hecke.abs K z)).cusp := by
  rw [AutomorphicRepresentationsGL.Cusp.twAbs_eq, AutomorphicRepresentationsGL.Hecke.cusp_tw]; rfl
end HeckeCharacterAttachment
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace HeckeCharacterAttachment
theorem real_eq {A : ℤ} {x : ℝ} (h : (2 : ℝ) ^ (-(A : ℝ)) * ((2 : ℝ) ^ 2) ^ x = 1) : x * 2 = A := by
  have p2 : (0 : ℝ) < 2 := two_pos
  have l := congrArg Real.log h
  rw [Real.log_mul (Real.rpow_pos_of_pos p2 _).ne' (Real.rpow_pos_of_pos (by positivity) _).ne', Real.log_rpow p2,
    Real.log_rpow (by positivity), Real.log_pow, Real.log_one] at l
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have : (x * 2 - A) * Real.log 2 = 0 := by push_cast at l; linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · contradiction
theorem twist_half (D : Deep) {k : CharactersWithLocalConditions.Fld} [NumberField k] {η : AutomorphicRepresentationsGL.Hecke k} {a : (k →+* ℂ) → ℤ} (ha : LocalCoefficients.Alg η a)
    {x : ℝ} (hu : (η.cusp.twAbs x).Unitary) (τ : k →+* ℂ) : x * 2 = ((a τ + a (AutomorphicRepresentationsGL.conjugation₂ τ) : ℤ) : ℝ) := by
  rw [cusp_mul] at hu
  have u := (AutomorphicRepresentationsGL.Hecke.unitary_iff _).1 hu (AutomorphicRepresentationsGL.iE τ (Units.mk0 2 two_ne_zero))
  have e1 : (((η.mul (AutomorphicRepresentationsGL.Hecke.abs k x)).χ (AutomorphicRepresentationsGL.iE τ (Units.mk0 2 two_ne_zero)) : ℂˣ) : ℂ) =
      (η.χ (AutomorphicRepresentationsGL.iE τ (Units.mk0 2 two_ne_zero)) : ℂ) * ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.iE τ (Units.mk0 2 two_ne_zero)) : ℝ) : ℂ) ^ (x : ℂ) := rfl
  rw [e1, D.alg ha, D.abI] at u
  simp only [AutomorphicRepresentationsGL.chC, Units.val_mk0, norm_mul] at u
  have n2 : ‖(2:ℂ)‖ = 2 := by simp
  rw [n2] at u
  have c1 : (2 : ℂ) / ((2:ℝ):ℂ) = 1 := by norm_num
  have c2 : (2 : ℂ) * ((((-a τ : ℤ) : ℂ) + ((-a (AutomorphicRepresentationsGL.conjugation₂ τ) : ℤ) : ℂ)) / 2) =
      ((-((a τ + a (AutomorphicRepresentationsGL.conjugation₂ τ) : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [c1, one_zpow, norm_one, one_mul, c2, Complex.norm_cpow_eq_rpow_re_of_pos two_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.ofReal_re, Complex.ofReal_re] at u
  exact real_eq u
end HeckeCharacterAttachment
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace HeckeCharacterAttachment
open DworkFamily.St (Fld Zb Qb)
open World
theorem scal {q : ℕ} (hq : q ≠ 0) {x : ℝ} {w : ℤ} (hx : x * 2 = w) :
    ((Real.sqrt q : ℝ) : ℂ) ^ w * ((q : ℝ) : ℂ) ^ (-(x : ℂ)) = 1 := by
  have qp : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow qp.le, ← Complex.ofReal_zpow, ← Complex.ofReal_mul,
    Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul qp.le, ← Real.rpow_add qp]
  have : 1 / 2 * (w : ℝ) + -x = 0 := by rw [← hx]; ring
  rw [this, Real.rpow_zero]; simp
theorem residueCard_point_eq_qN {k : Fld} [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) :
    SymplecticTransfer.qv (WeilDeligneTheory.ptP k inferInstance P hP).v = (DworkFamily.St.qN k P : ℝ) := by
  rw [SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rfl
theorem qN_ne_zero {k : Fld} [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : DworkFamily.St.qN k P ≠ 0 := by
  rw [← TensorDualLaws.absNorm_place_eq_qN P hP, Ne, Ideal.absNorm_eq_zero_iff]
  exact (TensorDualLaws.pl k P hP).ne_bot
theorem charpoly_conj_rank_one {R : Type} [CommRing R] (X B : GL (Fin 1) R) :
    ((X * B * X⁻¹ : GL (Fin 1) R) : Matrix (Fin 1) (Fin 1) R).charpoly = (B : Matrix (Fin 1) (Fin 1) R).charpoly := by
  rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj X B.val
theorem polynomial_map_map_symm {p : ℕ} [Fact p.Prime] (ι : DworkFamily.St.Ql p ≃+* ℂ) (q : Polynomial (DworkFamily.St.Ql p)) :
    (q.map ι.toRingHom).map ι.symm.toRingHom = q := by
  rw [Polynomial.map_map]
  have : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ := by ext y; simp
  rw [this, Polynomial.map_id]
theorem sph_tw (D : Deep) {k : Fld} [NumberField k] (η : AutomorphicRepresentationsGL.Hecke k) (x : ℂ) {v : AutomorphicTensorProduct.Pl k}
    (s : (η.cusp.loc v).Sph) : ((η.cusp.twAbs x).loc v).Sph := by
  rw [cusp_mul]
  refine (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc _ _)).2 fun u hu => ?_
  rw [LocalCoefficients.Lift.mul_loc, (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc η v)).1 s u hu, D.abs x v u hu, mul_one]
end HeckeCharacterAttachment
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace HeckeCharacterAttachment
open DworkFamily.St (Fld Zb Qb)
open World
theorem char_of (D : Deep) : W0.LChar := by
  intro k hk p _ ι μ ρ g
  obtain ⟨nf, -⟩ := hk
  obtain ⟨X, r, e⟩ := D.lat p 1 k inferInstance ρ g.rep
  have hr := DeRhamCharPotCrystalline.rep_of e g.rep
  obtain ⟨θ, rfl⟩ : ∃ θ, r = PolarisedDeformation.c1 θ := ⟨fun g => Matrix.GeneralLinearGroup.det (r g), D.r1 r⟩
  have hc1 : ∀ j, ∃ m : ℤ, μ j = {m} := fun j => Multiset.card_eq_one.1 (g.card j)
  choose m hm using hc1
  obtain rfl : μ = fun j => {m j} := funext hm
  have hd : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights 1 p k P (PolarisedDeformation.c1 θ) fun j => {m j} := fun P hP hp =>
    ⟨⟨inferInstance, hP, hp, fun a ha b hb => hr.1 a ha.2 b hb.2, hr.2.mono inf_le_right⟩, fun j hj =>
      (PadicHodgeComparison.loc_move (D.ctx p) (X := X) (PadicHodgeComparison.open_loc (D.ctx p) k hj inferInstance) le_rfl (fun γ hγ =>
        e _ (PadicHodgeComparison.mem_locR.1 hγ).2)).2.2 _ ((g.loc P hP hp).2 j hj)⟩
  obtain ⟨η, a, ν, hc, hw, hν, he⟩ := D.setup ι θ hr fun P hP hp => ⟨_, hd P hP hp⟩
  have ht : ∀ j, a (ι.toRingHom.comp (j.comp (algebraMap k Qb))) = m j := D.ht hν he hd
  have ha : LocalCoefficients.Alg η a := D.wt hw
  obtain ⟨x, hu⟩ := η.cusp.exists_unitary
  let τ0 : k →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := k) (M := ℂ)).toRingHom
  have hx : x * 2 = ((a τ0 + a (AutomorphicRepresentationsGL.conjugation₂ τ0) : ℤ) : ℝ) := twist_half D ha hu τ0
  refine ⟨ofUnitaryCuspForm (η.cusp.twAbs x) one_pos hu, a τ0 + a (AutomorphicRepresentationsGL.conjugation₂ τ0), ?_, ?_⟩
  · obtain ⟨-, B, hB⟩ := D.att ι 0 θ hr hc (fun g _ => by simp)
    refine ⟨B, fun P hP hO f hf => ?_⟩
    obtain ⟨⟨hP', s⟩, hF⟩ := hB P hP hO
    have h2 := hF.2 f hf
    have c : (ρ f⁻¹).val.charpoly = (AutomorphyLiftingStatement.gen (PolarisedDeformation.c1 θ) f⁻¹).val.charpoly := by
      rw [e _ (inv_mem hf.1), charpoly_conj_rank_one]
    refine c.trans ((polynomial_map_map_symm ι _).symm.trans ((congrArg (Polynomial.map ι.symm.toRingHom) h2).trans ?_))
    congr 1
    have hs : satI (W := W0) {ofUnitaryCuspForm (η.cusp.twAbs x) one_pos hu} P =
        AutomorphicTensorProduct.sat ((η.cusp.twAbs (x : ℂ)).loc (WeilDeligneTheory.ptP k inferInstance P hP).v) := by
      simp only [satI, Multiset.singleton_bind]
      exact TensorDualLaws.sat_eq _ P hP
    have s' : (η.cusp.loc (TensorDualLaws.pl k P hP)).Sph := s
    rw [hs, D.sat one_pos _ s' (sph_tw D η _ s'), PolarisedDeformation.hp, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ => ?_)
    have q1 : ((Real.sqrt (DworkFamily.St.qN k P) : ℝ) : ℂ) ^ (a τ0 + a (AutomorphicRepresentationsGL.conjugation₂ τ0)) *
        (SymplecticTransfer.qv (TensorDualLaws.pl k P hP) : ℂ) ^ (-(x : ℂ)) = 1 := by
      rw [show SymplecticTransfer.qv (TensorDualLaws.pl k P hP) = (DworkFamily.St.qN k P : ℝ) from residueCard_point_eq_qN P hP]; exact scal (qN_ne_zero P hP) hx
    simp only [Function.comp_apply]
    rw [← mul_assoc, q1, one_mul, zpow_zero, one_mul]
  · intro j
    have hx' : (x : ℂ) = ((a τ0 + a (AutomorphicRepresentationsGL.conjugation₂ τ0) : ℤ) : ℂ) / 2 := by
      have := congrArg (fun t : ℝ => (t : ℂ)) hx
      push_cast at this ⊢; linear_combination this / 2
    show (({ofUnitaryCuspForm (η.cusp.twAbs x) one_pos hu} : W0.I k).bind fun π => W0.inf π (ι.toRingHom.comp j)) = _
    rw [Multiset.singleton_bind]
    show (η.cusp.twAbs (x : ℂ)).inf ((ι.toRingHom.comp j).comp (algebraMap k Qb)) = _
    rw [cusp_mul, D.inf, ((hw _).2), RingHom.comp_assoc]
    have u1 : (Finset.univ : Finset (Fin 1)).val = {0} := rfl
    rw [u1, Multiset.map_singleton, Multiset.map_singleton, Multiset.map_singleton, ← ht j, hx']
    congr 1
    simp [AutomorphicRepresentationsGL.rhoB]
    ring
end HeckeCharacterAttachment
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Classical
open Polynomial NumberField Filter DworkFamily.St
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace AutomorphicUniqueness
open St World TensorDualLaws
theorem prod_map_const_mul (c : ℂ) (a : Multiset ℂ) : (a.map (c * ·)).prod = c ^ Multiset.card a * a.prod := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons z a ih => simp [ih, pow_succ]; ring
theorem heckePoly_eq_prod (k : ℤ) {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) :
    heckePoly k v a = ((a.map ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ k * ·)).map fun w => X - Polynomial.C w).prod := by
  rw [heckePoly, Multiset.map_map]; rfl
theorem map_sqrt_pow_mul_eq_of_heckePoly_eq {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) (k k' : ℤ) (a a' : Multiset ℂ)
    (h : heckePoly k v a = heckePoly k' v a') :
    a.map ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ k * ·) = a'.map ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ k' * ·) := by
  rw [heckePoly_eq_prod, heckePoly_eq_prod] at h
  have := congrArg Polynomial.roots h
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
theorem heckePoly_eq_of_matchAt {p n : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] (ι : Ql p ≃+* ℂ) (e e' : ℤ) (ρ : Rep p n)
    (P : Ideal Zb) (v : RamanujanSelberg.Pl F) (a a' : Multiset ℂ) (hf : ∃ f, IsFrob F P f)
    (h : MatchAt ι e ρ P v a) (h' : MatchAt ι e' ρ P v a') :
    heckePoly ((n : ℤ) - 1 - e) v a = heckePoly ((n : ℤ) - 1 - e') v a' := by
  obtain ⟨f, hf⟩ := hf
  have := (h f hf).symm.trans (h' f hf)
  exact Polynomial.map_injective _ ι.symm.toRingHom.injective this
theorem down (D : RamanujanSelberg.DnF) {F : Fld} [NumberField F] {n : ℕ} (φ : RamanujanSelberg.G F n → ℂ) (hn : 0 < n) (cf : RamanujanSelberg.IsCuspForm φ) :
    ∃ x : W0.C F, (∀ v a, RamanujanSelberg.Sat v φ a → ((toF x).f.loc v).Sph ∧ AutomorphicTensorProduct.sat ((toF x).f.loc v) = a) ∧
      ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ φ l → (toF x).f.inf τ = l := by
  obtain ⟨π, hr, hs, hi, -⟩ := D F ⟨n, hn, φ, cf⟩
  exact ⟨⟨inferInstance, π⟩, fun v a sa => hs v a sa, fun τ l hl => hi τ l hl⟩
theorem sat_uniq (D : RamanujanSelberg.DnF) {F : Fld} [NumberField F] {n : ℕ} (φ : RamanujanSelberg.G F n → ℂ) (hn : 0 < n) (cf : RamanujanSelberg.IsCuspForm φ)
    (v : RamanujanSelberg.Pl F) (a a' : Multiset ℂ) (h : RamanujanSelberg.Sat v φ a) (h' : RamanujanSelberg.Sat v φ a') : a = a' := by
  obtain ⟨x, hx, -⟩ := down D φ hn cf
  exact (hx v a h).2.symm.trans (hx v a' h').2
theorem norm_one (I : AutomorphicTensorProduct.In) (E : BaseChangeAndInduction.LocalExponentBounds) {k : Fld} [NumberField k] (x : W0.C k) (v : AutomorphicTensorProduct.Pl k)
    (s : ((toF x).f.loc v).Sph) : ‖(AutomorphicTensorProduct.sat ((toF x).f.loc v)).prod‖ = 1 := by
  have s1 : AutomorphicTensorProduct.SphI (toI {x}) v := (sph_single x _).2 s
  refine norm_prod_of _ (fun m => LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric I s1 0 (by rw [satake_toI_singleton]; exact m) rfl) ?_
  exact ((E k _ (toF x).f v x.π.2.1 x.π.2.2).1 s).2
end AutomorphicUniqueness
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Classical
open Polynomial NumberField Filter DworkFamily.St
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace AutomorphicUniqueness
open St World TensorDualLaws
theorem off_l {B B' : Finset ℕ} {P : Ideal Zb} (h : Off (B ∪ B') P) : Off B P :=
  fun q hq => h q (Finset.mem_union_left _ hq)
theorem off_r {B B' : Finset ℕ} {P : Ideal Zb} (h : Off (B ∪ B') P) : Off B' P :=
  fun q hq => h q (Finset.mem_union_right _ hq)
theorem frob_ex (B : Basic) {F : Fld} [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) : ∃ f, IsFrob F P f :=
  ((B.frob F inferInstance).1 P hP).2.2.2.1
theorem one_lt_qN₂ (B : Basic) {F : Fld} [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) : 1 < qN F P := by
  obtain ⟨h1, h2, h3, -⟩ := (B.frob F inferInstance).1 P hP
  rw [h2]; exact Nat.one_lt_pow h3.ne' h1
theorem continuousOn_trace_of_isRep {p n : ℕ} [Fact p.Prime] {F : Fld} {ρ : Rep p n} (h : IsRep F ρ) :
    ContinuousOn (trc ρ) (Gal F) :=
  (continuous_id.matrix_trace).comp_continuousOn h.2
theorem uniqG (B : Basic) (D : RamanujanSelberg.DnF) : GaloisRepresentationUnique := by
  intro p n _ F _ ι φ e ρ ρ' cf hr hr' ss ss' ⟨B1, h1⟩ ⟨B2, h2⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, fun g _ => Units.ext (Matrix.ext fun i => Fin.elim0 i)⟩
  refine (B.bn p n F ρ inferInstance hr).1 ρ' hr' ss ss' (B.dense p F _ _ inferInstance (continuousOn_trace_of_isRep hr) (continuousOn_trace_of_isRep hr') ?_)
  refine ⟨B1 ∪ B2, fun P hP off f hf => ?_⟩
  obtain ⟨v, hv⟩ := GaloisAlmostEverywhereTransfer.exists_place_asIdeal_eq_under F hP
  obtain ⟨a, sa, ma⟩ := h1 P v hP (off_l off) hv
  obtain ⟨a', sa', ma'⟩ := h2 P v hP (off_r off) hv
  obtain rfl := sat_uniq D φ hn cf v a a' sa sa'
  have hc := (ma f hf).trans (ma' f hf).symm
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [trc, Matrix.trace_eq_neg_charpoly_coeff, hc]
theorem r_gt (B : Basic) {F : Fld} [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) :
    1 < Real.sqrt (RamanujanSelberg.q (pl F P hP)) := by
  rw [GaloisAlmostEverywhereTransfer.place_norm_eq_qN (place_asIdeal_eq_under P hP), Real.lt_sqrt zero_le_one, one_pow]; exact_mod_cast one_lt_qN₂ B hP
theorem uniqA (B : Basic) (D : RamanujanSelberg.DnF) (I : AutomorphicTensorProduct.In) (E : BaseChangeAndInduction.LocalExponentBounds) : StrongMultiplicityOneForAttached := by
  intro p n _ F _ ι φ φ' e e' ρ hn cf cf' ⟨B1, h1⟩ ⟨B2, h2⟩
  obtain ⟨x, hx, hxi⟩ := down D φ hn cf
  obtain ⟨x', hx', hxi'⟩ := down D φ' hn cf'
  have key : ∀ P (hP : P.IsMaximal), Off (B1 ∪ B2) P → ∃ a a', RamanujanSelberg.Sat (pl F P hP) φ a ∧ RamanujanSelberg.Sat (pl F P hP) φ' a' ∧
      a.map ((Real.sqrt (RamanujanSelberg.q (pl F P hP)) : ℂ) ^ ((n : ℤ) - 1 - e) * ·) =
        a'.map ((Real.sqrt (RamanujanSelberg.q (pl F P hP)) : ℂ) ^ ((n : ℤ) - 1 - e') * ·) := by
    intro P hP off
    obtain ⟨a, sa, ma⟩ := h1 P (pl F P hP) hP (off_l off) rfl
    obtain ⟨a', sa', ma'⟩ := h2 P (pl F P hP) hP (off_r off) rfl
    exact ⟨a, a', sa, sa', map_sqrt_pow_mul_eq_of_heckePoly_eq _ _ _ _ _ (heckePoly_eq_of_matchAt ι e e' ρ P _ a a' (frob_ex B hP) ma ma')⟩
  have hee : e = e' := by
    obtain ⟨P, hP, off⟩ := GaloisAlmostEverywhereTransfer.exists_off (B1 ∪ B2)
    obtain ⟨a, a', sa, sa', hm⟩ := key P hP off
    have r1 := r_gt B (F := F) hP
    have n1 := norm_one I E x _ (hx _ a sa).1
    have n2 := norm_one I E x' _ (hx' _ a' sa').1
    rw [(hx _ a sa).2] at n1
    rw [(hx' _ a' sa').2] at n2
    have hp := congrArg (fun s => ‖s.prod‖) hm
    simp only [prod_map_const_mul, norm_mul, norm_pow, n1, n2, mul_one, sa.1, sa'.1, norm_zpow,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)] at hp
    have h3 := (pow_left_inj₀ (zpow_nonneg (by linarith) _) (zpow_nonneg (by linarith) _) hn.ne').1 hp
    have h4 := zpow_right_injective₀ (by linarith : (0 : ℝ) < Real.sqrt (RamanujanSelberg.q (pl F P hP))) r1.ne' h3
    omega
  subst hee
  have cof : ∀ᶠ v in cofinite, AutomorphicTensorProduct.satI (toI {x}) v = AutomorphicTensorProduct.satI (toI {x'}) v := by
    refine (aEv_iff_eventually_cofinite (k := F)).1 ⟨B1 ∪ B2, fun P hP off hP' => ?_⟩
    obtain ⟨a, a', sa, sa', hm⟩ := key P hP' off
    have c0 : ((Real.sqrt (RamanujanSelberg.q (pl F P hP')) : ℂ) ^ ((n : ℤ) - 1 - e)) ≠ 0 :=
      zpow_ne_zero _ (Complex.ofReal_ne_zero.2 (by linarith [r_gt B (F := F) hP']))
    have hh := Multiset.map_injective (mul_right_injective₀ c0) hm
    rw [satake_toI_singleton, satake_toI_singleton, (hx _ a sa).2, (hx' _ a' sa').2, hh]
  have hxx : x = x' := by
    have := I.smo F _ _ (toI_unitary {x}) (toI_unitary {x'}) cof
    exact Multiset.singleton_inj.1 (toI_injective this)
  subst hxx
  exact ⟨rfl, fun v a a' s s' => (hx v a s).2.symm.trans (hx' v a' s').2,
    fun τ l l' i i' => (hxi τ l i).symm.trans (hxi' τ l' i')⟩
end AutomorphicUniqueness
end RegularReciprocity
end
end
