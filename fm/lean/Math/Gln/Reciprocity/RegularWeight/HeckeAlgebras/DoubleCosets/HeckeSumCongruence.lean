import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SphericalRelations.HeckeSums
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.CoefficientModule
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.DivisibilityBound
section

open ArithmeticGroupCohomology (Level)
open NormFunctor (opS)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace HeckeSumCongruence

theorem hsum_congr {G N Z : Type} [Group G] [AddCommGroup N] {H : Subgroup G} [MulAction H Z] {K : Subgroup H}
    {f : Z → N} (hf : ∀ k ∈ K, ∀ z, f (k • z) = f z) {X X' : Multiset H}
    (h : opS ℤ (X.map Subtype.val) - opS ℤ (X'.map Subtype.val) ∈ (Level.triv ℤ (K.map H.subtype)).ideal) (z : Z) :
    (X.map fun x => f (x⁻¹ • z)).sum = (X'.map fun x => f (x⁻¹ • z)).sum := by
  let F' : G → N := fun g => if hg : g ∈ H then f ((⟨g, hg⟩ : H) • z) else 0
  have hF' : ∀ k ∈ K.map H.subtype, ∀ g : G, F' (k • g) = F' g := by
    rintro _ ⟨k, hk, rfl⟩ g
    rw [smul_eq_mul]
    by_cases hg : g ∈ H
    · have hm : H.subtype k * g ∈ H := H.mul_mem k.2 hg
      simp only [F', dif_pos hg, dif_pos hm]
      rw [show (⟨H.subtype k * g, hm⟩ : H) = k * ⟨g, hg⟩ from rfl, mul_smul, hf k hk]
    · have hm : H.subtype k * g ∉ H := fun h' => hg (by
        have := H.mul_mem (H.inv_mem k.2) h'
        simpa using this)
      simp only [F', dif_neg hg, dif_neg hm]
  have key : ∀ Y : Multiset H, HeckeSumVanishing.hs G N (opS ℤ (Y.map Subtype.val)) F' 1 = (Y.map fun x => f (x⁻¹ • z)).sum := by
    intro Y
    rw [HeckeSumVanishing.heckeAction_multisetSum, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro x _
    simp only [Function.comp, smul_eq_mul, mul_one, F']
    rw [dif_pos (H.inv_mem x.2)]
    rfl
  rw [← key, ← key, HeckeSumVanishing.hs_congr hF' h]

end HeckeSumCongruence
end NonPolarizableAndCovers
end
end
section

open NumberField
open CharactersWithLocalConditions (Fld)
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level)
open NormFunctor (opS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa IsLocalUnitaryEmbedding)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace LocalOperatorUniqueness
open Classicality

theorem loc_uniq [Rank] {L : Fld} [NumberField L] [IsCMField L] {w : Pl L} {j j' : GL (Fin (2 * Rank.r)) (Fv L w) →* UUa L}
    (hj : IsLocalUnitaryEmbedding w j) (hj' : IsLocalUnitaryEmbedding w j') : j = j' :=
  MonoidHom.ext fun g => IwahoriModel.VC.UnitaryInvolutionComparison.eq_of w _ _ ((hj.self g).trans (hj'.self g).symm) fun u h1 h2 =>
    (hj.other g u h1 h2).trans (hj'.other g u h1 h2).symm

section pk
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {𝒬 : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {ix : ∀ n, 𝒬.I n → Pl L × ℕ}
  {A : Type} [CommRing A] {J' : Ideal A} {Γ : Type} [Group Γ] [MulAction Γ (AdelicUnitaryBiSet (hU l S Jt))] {h : ℕ}
  {η : Fin h → A} {O : Type} [CommRing O] [Algebra O A] {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O q (2 * Rank.r)}
  (Pk : CochainPackage 𝒬 J' Γ (AdelicUnitaryBiSet (hU l S Jt)) η c)

theorem e_inv (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk.𝒞.F n).obj X).V) :
    ∀ k ∈ (𝒬.D n).lev ⊥, ∀ z, Pk.e n X x (k • z) = Pk.e n X x z := fun k hk z =>
  (Pk.hC.rng n X _).1 ⟨x, rfl⟩ k ((inf_le_inf_left _ (Subgroup.comap_mono bot_le)) hk) z

theorem op_eq (hU : UnitaryGlobalData 𝒬 ix) {n : ℕ} {a a' : 𝒬.I n} (hix : ix n a = ix n a') (X : ModuleCat.{0} A)
    (x : ((Pk.𝒞.F n).obj X).V) : 𝒬.op J' n a • x = 𝒬.op J' n a' • x := by
  apply Pk.hC.inj n X
  funext z
  have e1 := Pk.hC.operatorDatum n X a x z
  have e2 := Pk.hC.operatorDatum n X a' x z
  refine e1.trans (Eq.trans ?_ e2.symm)
  have o1 := hU.ops n a
  have o2 := hU.ops n a'
  revert o1
  rw [hix]
  intro o1
  obtain ⟨-, -, -, j, hj, h1⟩ := o1
  obtain ⟨-, -, -, j', hj', h2⟩ := o2
  have hjj : j = j' := loc_uniq hj hj'
  subst hjj
  have h3 := sub_mem h1 h2
  rw [sub_sub_sub_cancel_right] at h3
  exact HeckeSumCongruence.hsum_congr (K := (𝒬.D n).lev ⊥) (e_inv Pk n X x) h3 z

theorem kill_pt (hU : UnitaryGlobalData 𝒬 ix) {n : ℕ} {a a' : 𝒬.I n} (hix : ix n a = ix n a') (X : ModuleCat.{0} A)
    (x : ((Pk.𝒞.F n).obj X).V) :
    algebraMap (𝒬.T J' n) (𝒬.R J' n) (MvPolynomial.X a - MvPolynomial.X a') • x = 0 := by
  have h : algebraMap (𝒬.T J' n) (𝒬.R J' n) (MvPolynomial.X a - MvPolynomial.X a') = 𝒬.op J' n a - 𝒬.op J' n a' :=
    map_sub _ _ _
  rw [h, sub_smul, op_eq Pk hU hix X x, sub_self]
end pk

end LocalOperatorUniqueness
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace UnitaryLevelSection
open Classicality Classicality.InteriorCohomologyKernel

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}
def sectionCorrectedTranslation (sp : F.Lc.G (2 * Rank.r) →* UUa L) (h : UUa L) : UUa L := (sp (F.Gl.jU h))⁻¹ * h

theorem jU_psiU_eq_one (sp : F.Lc.G (2 * Rank.r) →* UUa L) (hsp : ∀ y, F.Gl.jU (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1)
    (h : UUa L) : F.Gl.jU (sectionCorrectedTranslation sp h) = 1 := by
  rw [sectionCorrectedTranslation, map_mul, map_inv, (hsp _).1, inv_mul_cancel]

theorem cmp_psi (sp : F.Lc.G (2 * Rank.r) →* UUa L) (hsp : ∀ y, F.Gl.jU (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1)
    (h : UUa L) (w : Pl L) (hw : w ∉ UnitaryTraceFormula.ovP L l) : unitaryLocalComponent w (sectionCorrectedTranslation sp h) = unitaryLocalComponent w h := by
  rw [sectionCorrectedTranslation, map_mul, map_inv, (hsp _).2 w hw, inv_one, one_mul]

theorem mem_prod [IsDiscreteValuationRing (OE E)] (hF : F.Ok) {J : AutomorphicCohomology.LocalLevelFamily L} (x : UUa L) (h1 : F.Gl.jU x = 1)
    (h2 : ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w x ∈ J w) : x ∈ unitaryProductLevel₂ J := by
  refine Subgroup.mem_iInf.2 fun w => ?_
  show unitaryLocalComponent w x ∈ J w
  by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
  · rw [(hF.conditionAtPlace.ker x).1 h1 w hw]; exact one_mem _
  · exact h2 w hw
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (Z : TwistedFamilyData F) (D : ClassicalWeightData F) (n i : ℕ)
theorem ev_psi [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] (hF : F.Ok) (sp : F.Lc.G (2 * Rank.r) →* UUa L)
    (hsp : ∀ y, F.Gl.jU (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1) {Jn : AutomorphicCohomology.LocalLevelFamily L}
    (hK : ∀ k : unitaryProductLevel₂ Jn, F.Gl.jU k.1 ∈ F.Pt.K) (κ : Representation (OE E) (unitaryProductLevel₂ Jn) (aO D i).X)
    (ev : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V →+ (UUa L → (aO D i).X))
    (hIM : AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ Jn) κ (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)) ev)
    (hκ : ∀ (k : unitaryProductLevel₂ Jn) (hk : F.Gl.jU k.1 ∈ F.Pt.Δ), κ k = (aO D i).act ⟨_, hk⟩)
    (x0 : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V) (g h k : UUa L) (hk : ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w k ∈ Jn w) :
    ev x0 (g * sectionCorrectedTranslation sp (h * k)) = ev x0 (g * sectionCorrectedTranslation sp h) := by
  have hy1 : F.Gl.jU ((sectionCorrectedTranslation sp h)⁻¹ * sectionCorrectedTranslation sp (h * k)) = 1 := by
    rw [map_mul, map_inv, jU_psiU_eq_one sp hsp, jU_psiU_eq_one sp hsp, inv_one, one_mul]
  have hy2 : ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w ((sectionCorrectedTranslation sp h)⁻¹ * sectionCorrectedTranslation sp (h * k)) ∈ Jn w := fun w hw => by
    rw [map_mul, map_inv, cmp_psi sp hsp _ w hw, cmp_psi sp hsp _ w hw, map_mul, inv_mul_cancel_left]
    exact hk w hw
  let yk : unitaryProductLevel₂ Jn := ⟨_, mem_prod hF _ hy1 hy2⟩
  have e1 : g * sectionCorrectedTranslation sp (h * k) = (g * sectionCorrectedTranslation sp h) * yk.1 := by
    show _ = (g * sectionCorrectedTranslation sp h) * ((sectionCorrectedTranslation sp h)⁻¹ * sectionCorrectedTranslation sp (h * k))
    rw [mul_assoc, mul_inv_cancel_left]
  have e2 := (hIM.rng (ev x0)).1 ⟨x0, rfl⟩ yk (g * sectionCorrectedTranslation sp h)
  have hd : F.Gl.jU (yk⁻¹).1 ∈ F.Pt.Δ := F.Pt.le _ (hK _)
  have e4 : (⟨_, hd⟩ : F.Pt.Δ) = 1 := Subtype.ext (by
    show F.Gl.jU ((sectionCorrectedTranslation sp h)⁻¹ * sectionCorrectedTranslation sp (h * k))⁻¹ = 1
    rw [map_inv, hy1, inv_one])
  have e3 : κ yk⁻¹ = 1 := (hκ _ hd).trans ((congrArg (aO D i).act e4).trans (map_one _))
  rw [e1, e2, e3]
  rfl

theorem lev_off [IsDiscreteValuationRing (OE E)] (hF : F.Ok) {Jn : AutomorphicCohomology.LocalLevelFamily L}
    (hJt : ∀ w, (∀ j, w ≠ F.Λ.w n j) → Jn w = F.Jt w) (hJone : ∀ j, Jn (F.Λ.w n j) = NormFunctor.IwahoriPowerSubgroup (F.Λ.w n j) (2 * Rank.r) (l ^ n))
    (u : hU l F.S F.Jt) (hu : u ∈ (F.𝒬t.D n).lev ⊥) : ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w u.1 ∈ Jn w := by
  have hu1 : u ∈ F.𝒬t.K := (Subgroup.mem_inf.1 hu).1
  have hu2 : (F.𝒬t.D n).p u = 1 := (Subgroup.mem_inf.1 hu).2
  rw [hF.unitaryGlobal.K, Subgroup.mem_subgroupOf] at hu1
  intro w hw
  by_cases hq : ∃ j, w = F.Λ.w n j
  · obtain ⟨j, rfl⟩ := hq
    rw [hJone j, ← hF.unitaryGlobal.proj n u j, hu2]
    exact one_mem _
  · push Not at hq
    rw [hJt w hq]
    have h3 := Subgroup.mem_iInf.1 hu1 w
    have h4 : unitaryLocalComponent w u.1 ∈ (if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else F.Jt w) := h3
    rwa [if_neg hw] at h4
end

end UnitaryLevelSection
end NonPolarizableAndCovers
end
end
section

open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace OperatorSumEvaluation
open NonPolarizableAndCovers.FormalHeckeSumEvaluation

section
variable {α 𝒢 R N : Type} [Group 𝒢] [CommRing R] [AddCommGroup N] [Module R N]
theorem sum_single_one_eval (X : Multiset α) (ψ : α → 𝒢) (Fv : 𝒢 → N) :
    ((X.map fun x => Finsupp.single (ψ x) (1 : Module.End R N)).sum).sum (fun h A => A (Fv h)) = (X.map fun x => Fv (ψ x)).sum := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.sum_add_index' (h := fun (h : 𝒢) (A : Module.End R N) => A (Fv h))
      (fun _ => LinearMap.zero_apply _) (fun _ A B => LinearMap.add_apply A B _),
      Finsupp.sum_single_index (h := fun (h : 𝒢) (A : Module.End R N) => A (Fv h)) (LinearMap.zero_apply _), ih, Multiset.map_cons,
      Multiset.sum_cons]
    rfl

theorem sum_single_finsupp_sum_apply (s : Finset α) (ψ : α → 𝒢) (B : α → Module.End R N) (Fv : 𝒢 → N) :
    (∑ x ∈ s, Finsupp.single (ψ x) (B x)).sum (fun h A => A (Fv h)) = ∑ x ∈ s, B x (Fv (ψ x)) := by
  rw [← Finsupp.sum_finsetSum_index (h := fun (h : 𝒢) (A : Module.End R N) => A (Fv h)) (fun _ => LinearMap.zero_apply _)
    (fun _ A B => LinearMap.add_apply A B _)]
  exact Finset.sum_congr rfl fun x _ => Finsupp.sum_single_index (h := fun (h : 𝒢) (A : Module.End R N) => A (Fv h))
    (LinearMap.zero_apply _)

theorem fEval_opS (X : Multiset 𝒢) (Fv : 𝒢 → N) : fEval Fv (NormFunctor.opS ℤ X) = (X.map Fv).sum := by
  rw [NormFunctor.opS, map_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  show fEval Fv (MonoidAlgebra.single x 1) = Fv x
  rw [fZ_single, one_smul]

theorem matE_one {d : ℕ} {Λ M' : Type} [CommRing Λ] [AddCommGroup M'] [Module Λ M']
    (v : Fin d → M') : AutomorphicCohomology.matrixActionEnd (M' := M') (1 : Matrix (Fin d) (Fin d) Λ) v = v := by
  funext a
  show ∑ j, (1 : Matrix (Fin d) (Fin d) Λ) a j • v j = v a
  simp [Matrix.one_apply]
end

end OperatorSumEvaluation
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace PlacesOverOperatorCore
open Classicality Classicality.InteriorCohomologyKernel

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}
theorem conjPlace_mem_placesOver [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (u : Pl L) (hu : u ∈ UnitaryTraceFormula.ovP L l) : cP u ∈ UnitaryTraceFormula.ovP L l := by
  have h1 := (hF.loc.mem u).1 hu
  obtain ⟨v, h2 | h2⟩ := h1
  · exact (hF.loc.mem _).2 ⟨v, Or.inr (by rw [h2])⟩
  · exact (hF.loc.mem _).2 ⟨v, Or.inl (by rw [h2, UnitaryLift.conjPlace_conjPlace₆])⟩

theorem mem_S_of_mem_placesOver [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (u : Pl L) (hu : u ∈ UnitaryTraceFormula.ovP L l) : u ∈ F.S := by
  have hsh := hF.lev.shp
  obtain ⟨S₁, hS₁, hsh⟩ := hsh
  exact hsh.sub (hsh.ov hu)

theorem off_ne [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (w u : Pl L) (hw : w ∉ UnitaryTraceFormula.ovP L l) (hu : u ∈ UnitaryTraceFormula.ovP L l) :
    u ≠ w ∧ u ≠ cP w := by
  refine ⟨fun h => hw (h ▸ hu), fun h => hw ?_⟩
  have h1 := conjPlace_mem_placesOver hF u hu
  rwa [h, UnitaryLift.conjPlace_conjPlace₆] at h1
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (Z : TwistedFamilyData F) (D : ClassicalWeightData F) (n i : ℕ)
theorem opCore [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] [Algebra (OE E) (Ol l)] (hF : F.Ok)
    (sp : F.Lc.G (2 * Rank.r) →* UUa L) (hsp : ∀ y, F.Gl.jU (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1)
    {Jn : AutomorphicCohomology.LocalLevelFamily L} (hK : ∀ k : unitaryProductLevel₂ Jn, F.Gl.jU k.1 ∈ F.Pt.K)
    (hJt : ∀ w, (∀ j, w ≠ F.Λ.w n j) → Jn w = F.Jt w) (hJone : ∀ j, Jn (F.Λ.w n j) = NormFunctor.IwahoriPowerSubgroup (F.Λ.w n j) (2 * Rank.r) (l ^ n))
    {K : Option ℕ → EndValuedKernel D i} {𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L)} (e : 𝓜.V ≃+ IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i))
    (hM : IsKernelLevelModule Z D n i K 𝓜 e) (κ : Representation (OE E) (unitaryProductLevel₂ Jn) (aO D i).X)
    (ev : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V →+ (UUa L → (aO D i).X))
    (hIM : AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ Jn) κ (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)) ev)
    (hκ : ∀ (k : unitaryProductLevel₂ Jn) (hk : F.Gl.jU k.1 ∈ F.Pt.Δ), κ k = (aO D i).act ⟨_, hk⟩)
    (hop : ∀ j, AutomorphicCohomology.KerOp (Λ := OE E) (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)) ev (MvPolynomial.C (F.𝒬t.op F.I n j))
      ((F.𝒬t.X n j).map fun x => Finsupp.single ((sp (F.Gl.jU x.1))⁻¹ * x.1) 1).sum)
    (i' : F.𝒬t.I n) (hwc : cP (F.twistedPlaceIndex n i').1 ≠ (F.twistedPlaceIndex n i').1) :
    AutomorphicCohomology.OpV (Λ := OE E) D.LocalWeightRep 𝓜 (NearbyCycles.QuotientModuleTorsion.evT Z D n i e ev) (F.twistedPlaceIndex n i').1
      (ArithmeticGroupCohomology.dbl (Ql l) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (F.twistedPlaceIndex n i').1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk (F.twistedPlaceIndex n i').1 (2 * Rank.r) (F.twistedPlaceIndex n i').2))
      (PolynomialHeckeRing.c F n (MvPolynomial.X i')) := by
  have hops := hF.unitaryGlobal.ops n i'
  obtain ⟨hwS, hwQ, hk2, j, hj, hmem⟩ := hops
  have hwl : (F.twistedPlaceIndex n i').1 ∉ UnitaryTraceFormula.ovP L l := fun h => hwS (mem_S_of_mem_placesOver hF _ h)
  have hjl : ∀ x, F.Gl.jU (j x) = 1 := fun x => (hF.conditionAtPlace.ker _).2 fun u hu =>
    hj.other x u (off_ne hF _ u hwl hu).1 (off_ne hF _ u hwl hu).2
  have hpsi : ∀ x, NonPolarizableAndCovers.UnitaryLevelSection.sectionCorrectedTranslation sp (j x) = j x := fun x => by
    rw [NonPolarizableAndCovers.UnitaryLevelSection.sectionCorrectedTranslation, hjl, map_one, inv_one, one_mul]
  have pvov : F.pv F.v₀ ∈ UnitaryTraceFormula.ovP L l := (hF.loc.mem _).2 ⟨F.v₀, Or.inl rfl⟩
  have hv : ∀ x, unitaryLocalComponent (F.pv F.v₀) (j x) = 1 := fun x =>
    hj.other x _ (off_ne hF _ _ hwl pvov).1 (off_ne hF _ _ hwl pvov).2
  refine ⟨Or.inr hwl, hwc, j, hj, fun _ => 1, fun x hx => ?_, fun x0 g => ?_⟩
  · rw [hv x, map_one, (NonPolarizableAndCovers.FormalHeckeSumEvaluation.dbl_eq (S := Ql l) j _ _ (fun _ => (0 : ℤ))).1 x hx, one_smul]
    exact Matrix.map_one _ (by simp [AutomorphicCohomology.toQ]) (by simp [AutomorphicCohomology.toQ])
  · let Fv : UUa L → (aO D i).X := fun h => ev (e x0) (g * NonPolarizableAndCovers.UnitaryLevelSection.sectionCorrectedTranslation sp h)
    have h1 : e (PolynomialHeckeRing.c F n (MvPolynomial.X i') • x0) =
        algebraMap (F.𝒬t.T F.I n) (F.𝒬t.R F.I n) (MvPolynomial.X i') • e x0 := hM.con _ x0
    have h2 : (MvPolynomial.C (F.𝒬t.op F.I n i') : MvPolynomial (IxU Rank.r) (F.𝒬t.R F.I n)) •
        (show (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V from e x0) =
        (F.𝒬t.op F.I n i' • e x0 : IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i)) := NearbyCycles.QuotientModuleTorsion.indRep_C_smul Z D n i _ (e x0)
    have h3 : ev (e (PolynomialHeckeRing.c F n (MvPolynomial.X i') • x0)) g = ((F.𝒬t.X n i').map fun x => Fv x.1).sum :=
      (congrFun (congrArg ev (h1.trans h2.symm)) g).trans ((hop i' (e x0) g).trans
        (NonPolarizableAndCovers.OperatorSumEvaluation.sum_single_one_eval (F.𝒬t.X n i') (fun x => NonPolarizableAndCovers.UnitaryLevelSection.sectionCorrectedTranslation sp x.1) _))
    have h4 : ((F.𝒬t.X n i').map fun x => Fv x.1).sum = NonPolarizableAndCovers.FormalHeckeSumEvaluation.fEval Fv (NormFunctor.opS ℤ ((F.𝒬t.X n i').map Subtype.val)) := by
      rw [NonPolarizableAndCovers.OperatorSumEvaluation.fEval_opS, Multiset.map_map]
      rfl
    have hinv : ∀ h, ∀ k ∈ ((F.𝒬t.D n).lev ⊥).map (hU l F.S F.Jt).subtype, Fv (h * k) = Fv h := by
      intro h k hk
      have hk' := Subgroup.mem_map.1 hk
      obtain ⟨u, hu, rfl⟩ := hk'
      exact NonPolarizableAndCovers.UnitaryLevelSection.ev_psi Z D n i hF sp hsp hK κ ev hIM hκ (e x0) g h u.1 (NonPolarizableAndCovers.UnitaryLevelSection.lev_off n hF hJt hJone u hu)
    have h5 := NonPolarizableAndCovers.FormalHeckeSumEvaluation.fZ_ideal Fv _ hinv _ hmem
    rw [map_sub, sub_eq_zero] at h5
    have h6 := (NonPolarizableAndCovers.FormalHeckeSumEvaluation.dbl_eq (S := Ql l) j (SymplecticTransfer.IntegralGLSubgroup (F.twistedPlaceIndex n i').1 (Fin (2 * Rank.r)))
      (UnitaryTraceFormula.tk (F.twistedPlaceIndex n i').1 (2 * Rank.r) (F.twistedPlaceIndex n i').2) Fv).2
    refine (NearbyCycles.QuotientModuleTorsion.transportedEval_apply Z D n i e ev _ g).trans ?_
    refine ((congrArg (NearbyCycles.QuotientModuleTorsion.phi D i) (h3.trans (h4.trans (h5.trans h6)))).trans ?_).trans
      (NonPolarizableAndCovers.OperatorSumEvaluation.sum_single_finsupp_sum_apply _ j (fun _ => AutomorphicCohomology.matrixActionEnd (1 : Matrix (Fin D.d) (Fin D.d) (OE E)))
        (fun h => NearbyCycles.QuotientModuleTorsion.evT Z D n i e ev x0 (g * h))).symm
    refine (map_sum (NearbyCycles.QuotientModuleTorsion.phi D i) _ _).trans (Finset.sum_congr rfl fun x _ => ?_)
    show NearbyCycles.QuotientModuleTorsion.phi D i (ev (e x0) (g * NonPolarizableAndCovers.UnitaryLevelSection.sectionCorrectedTranslation sp (j x))) =
      AutomorphicCohomology.matrixActionEnd (1 : Matrix (Fin D.d) (Fin D.d) (OE E)) (NearbyCycles.QuotientModuleTorsion.phi D i (ev (e x0) (g * j x)))
    exact (congrArg (fun h => NearbyCycles.QuotientModuleTorsion.phi D i (ev (e x0) (g * h))) (hpsi x)).trans
      (NonPolarizableAndCovers.OperatorSumEvaluation.matE_one (Λ := OE E) (NearbyCycles.QuotientModuleTorsion.phi D i (ev (e x0) (g * j x)))).symm
end

end PlacesOverOperatorCore
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
open Classicality Classicality.InteriorCohomologyKernel

theorem sphericalOperatorCondition_holds : NearbyCycles.InducedGlobalDatumOperators.SphericalOperatorCondition := by
  intro hKL hI _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 S₀ sp Jn n i μ D c c' z K 𝓜 e _ κ ev hK hS₀ hsp hJt hJone htoQ hD hM
    hKz hHk htor hIM hκ hop hker y
  have hwS : y.1.1 ∉ F.PlacesWithAuxiliary n := y.1.2.1
  have hwc : cP y.1.1 ≠ y.1.1 := y.1.2.2
  have hS : y.1.1 ∉ F.S := fun h => hwS (by simp [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces, h])
  have hQ : ∀ a, y.1.1 ≠ F.Λ.w n a ∧ y.1.1 ≠ cP (F.Λ.w n a) := fun a =>
    ⟨fun h => hwS (by rw [h]; simp [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces]), fun h => hwS (by rw [h]; simp [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces])⟩
  have hex : ∃ i', F.twistedPlaceIndex n i' = (y.1.1, y.2.val) := hF.existsIndex n y.1.1 y.2.val hS hwc hQ (Nat.lt_succ_iff.mp y.2.isLt)
  have hiU : F.iU n y = MvPolynomial.X hex.choose := by rw [UnitaryHeckeFrame.iU, dif_pos hex]
  have hc := PlacesOverOperatorCore.opCore Z D n i hF sp hsp hK hJt hJone e hM κ ev hIM hκ hop hex.choose (by rw [hex.choose_spec]; exact hwc)
  rw [hex.choose_spec] at hc
  rw [hiU]
  exact hc

end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace KernelOperatorCoefficients
open Classicality Classicality.InteriorCohomologyKernel NearbyCycles.QuotientModuleTorsion

theorem scQ_coeff {p : ℕ} [Fact p.Prime] {H : Type} [Group H] (κ : Ql p) (z : MonoidAlgebra ℚ H) (g : H) :
    (scQ κ z).coeff g = κ * (z.coeff g : Ql p) := by
  have h1 : (scQ κ z).coeff = ∑ u ∈ z.coeff.support, Finsupp.single u (κ * (z.coeff u : Ql p)) :=
    map_sum (MonoidAlgebra.coeffAddEquiv (R := Ql p) (M := H)) _ _
  rw [h1, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hg
  · rfl
  · rw [Finsupp.notMem_support_iff.1 hg]; simp

theorem support_scQ_subset {p : ℕ} [Fact p.Prime] {H : Type} [Group H] (κ : Ql p) (z : MonoidAlgebra ℚ H) :
    (scQ κ z).coeff.support ⊆ z.coeff.support := by
  intro g hg
  rw [Finsupp.mem_support_iff, scQ_coeff] at hg
  rw [Finsupp.mem_support_iff]
  intro h; exact hg (by rw [h]; simp)

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}
theorem injective_of_isIn {inV : LocalGeneralLinearGroup₂ F →* F.Lc.G (2 * Rank.r)} (h : IsIn F inV) : Function.Injective inV := by
  intro g g' hg
  apply Units.ext
  ext a b
  rw [← (h g).1 a b, ← (h g').1 a b, hg]
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) (i : ℕ)
theorem matE_zero {d : ℕ} :
    (AutomorphicCohomology.matrixActionEnd (M' := CoefficientQuotientModule D i) (0 : Matrix (Fin d) (Fin d) (OE E))) = 0 := by
  refine LinearMap.ext fun x => funext fun a => ?_
  show ∑ j, (0 : Matrix (Fin d) (Fin d) (OE E)) a j • x j = 0
  simp
theorem phi_kO_eq_matE [Algebra (OE E) (Ol l)] (K : EndValuedKernel D i) (g : F.Lc.G (2 * Rank.r)) (B : Matrix (Fin D.d) (Fin D.d) (OE E))
    (hB : ∀ x : D.V.X, K g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (fun a => ∑ b, algebraMap (OE E) (PS E 2) (B a b) • x b : D.V.X)) (y : (aO D i).X) :
    phi D i (kO D i K g y) = AutomorphicCohomology.matrixActionEnd B (phi D i y) := by
  have hy := coefficient_mk_surjective D i y
  obtain ⟨x, rfl⟩ := hy
  have h1 : kO D i K g (mkA D i x) = mkA D i (fun a => ∑ b, algebraMap (OE E) (PS E 2) (B a b) • x b : D.V.X) := hB x
  refine (congrArg (phi D i) h1).trans ((phi_mk D i _).trans (funext fun a => ?_))
  have h3 : AutomorphicCohomology.matrixActionEnd B (phi D i (mkA D i x)) a = ∑ j, B a j • mkM D i (x j) := rfl
  refine Eq.trans ?_ h3.symm
  exact (quotientModule_mk_sum D i _).trans (Finset.sum_congr rfl fun j _ => (smul_quotientModule_mk D i _ _).symm)
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (Z : TwistedFamilyData F) (D : ClassicalWeightData F) (n i : ℕ)
theorem support_kO_subset (K : EndValuedKernel D i) (zz : MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (h0 : ∀ g, (∀ u ∈ zz.coeff.support, D.inV u ≠ g) → K g = 0) :
    (kO D i K).support ⊆ zz.coeff.support.image D.inV := by
  intro g hg
  rw [Finset.mem_image]
  by_contra hn
  push Not at hn
  have h1 : K g = 0 := h0 g fun u hu => hn u hu
  exact (Finsupp.mem_support_iff.1 hg) (by
    show resE (algebraMap (OE E) (PS E 2)) (D.V.q i) (K g) = 0
    rw [h1]; rfl)
theorem kO_sum_eq_sum_support (hinv : IsIn F D.inV) (K : EndValuedKernel D i) (zz : MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F))
    (h0 : ∀ g, (∀ u ∈ zz.coeff.support, D.inV u ≠ g) → K g = 0) (f : F.Lc.G (2 * Rank.r) → (aO D i).X) :
    ((kO D i K).sum fun h φ => φ (f h)) = ∑ u ∈ zz.coeff.support, kO D i K (D.inV u) (f (D.inV u)) := by
  have h1 := Finsupp.sum_of_support_subset (kO D i K) (support_kO_subset D i K zz h0) (fun h φ => φ (f h)) (fun _ _ => rfl)
  refine h1.trans ?_
  exact Finset.sum_image fun a _ b _ h => injective_of_isIn hinv h
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (Z : TwistedFamilyData F) (D : ClassicalWeightData F) (n i : ℕ)
theorem sum_single_matE_eval (S : Finset (LocalGeneralLinearGroup₂ F)) (j : LocalGeneralLinearGroup₂ F → UUa L) (A : LocalGeneralLinearGroup₂ F → Matrix (Fin D.d) (Fin D.d) (OE E))
    (f : UUa L → Fin D.d → CoefficientQuotientModule D i) :
    ((∑ x ∈ S, Finsupp.single (j x) (AutomorphicCohomology.matrixActionEnd (M' := CoefficientQuotientModule D i) (A x))).sum fun h φ => φ (f h)) =
      ∑ x ∈ S, AutomorphicCohomology.matrixActionEnd (A x) (f (j x)) := by
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => LinearMap.add_apply _ _ _)]
  exact Finset.sum_congr rfl fun u _ => Finsupp.sum_single_index (LinearMap.zero_apply _)
theorem b_zero [Algebra (OE E) (Ol l)] (htoQ : ∀ o : OE E, AutomorphicCohomology.toQ (p := l) o = o) (B : Matrix (Fin D.d) (Fin D.d) (OE E))
    (W : Matrix (Fin D.d) (Fin D.d) (Ql l)) (h2 : B.map (AutomorphicCohomology.toQ (p := l)) = (0 : Ql l) • W) : B = 0 := by
  rw [zero_smul] at h2
  ext a b
  have h3 : AutomorphicCohomology.toQ (p := l) (B a b) = 0 := congrFun (congrFun h2 a) b
  exact (htoQ _).symm.trans h3
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (Z : TwistedFamilyData F) (D : ClassicalWeightData F) (n i : ℕ)
theorem kerOp_ker [Algebra (OE E) (Ol l)] (hinv : IsIn F D.inV) (sp : F.Lc.G (2 * Rank.r) →* UUa L) (K : EndValuedKernel D i) (c : Ql l)
    (zz : MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (B : LocalGeneralLinearGroup₂ F → Matrix (Fin D.d) (Fin D.d) (OE E))
    (hB0 : ∀ g, (∀ u ∈ zz.coeff.support, D.inV u ≠ g) → K g = 0)
    (hB2 : ∀ u ∈ zz.coeff.support, ∀ x : D.V.X, K (D.inV u) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (fun a => ∑ b, algebraMap (OE E) (PS E 2) (B u a b) • x b : D.V.X))
    (hz : ∀ u ∈ zz.coeff.support, u ∉ (scQ c zz).coeff.support → B u = 0)
    {𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L)} (e : 𝓜.V ≃+ IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i))
    (ev : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V →+ (UUa L → (aO D i).X)) (t : PolynomialHeckeRing F n)
    (hvar : ∀ y g, evT Z D n i e ev (t • y) g = phi D i ((kO D i K).sum fun h φ => φ (ev (e y) (g * sp h)))) :
    AutomorphicCohomology.KerOp (Λ := OE E) 𝓜 (evT Z D n i e ev) t
      (∑ x ∈ (scQ c zz).coeff.support, Finsupp.single ((sp.comp D.inV) x) (AutomorphicCohomology.matrixActionEnd (M' := CoefficientQuotientModule D i) (B x))) := by
  intro y g
  have hR1 : (∑ x ∈ (scQ c zz).coeff.support, Finsupp.single ((sp.comp D.inV) x) (AutomorphicCohomology.matrixActionEnd (M' := CoefficientQuotientModule D i) (B x))) =
      ∑ x ∈ zz.coeff.support, Finsupp.single ((sp.comp D.inV) x) (AutomorphicCohomology.matrixActionEnd (M' := CoefficientQuotientModule D i) (B x)) :=
    Finset.sum_subset (support_scQ_subset c zz) fun u hu hn => by rw [hz u hu hn, matE_zero, Finsupp.single_zero]
  have hL := kO_sum_eq_sum_support D i hinv K zz hB0 (fun h => ev (e y) (g * sp h))
  have hR := sum_single_matE_eval D i zz.coeff.support (sp.comp D.inV) B (fun h => evT Z D n i e ev y (g * h))
  refine (hvar y g).trans ((congrArg (phi D i) hL).trans ((map_sum (phi D i) _ _).trans ?_))
  refine Eq.trans ?_ ((congrArg (fun s : UUa L →₀ Module.End (OE E) (Fin D.d → CoefficientQuotientModule D i) =>
    s.sum fun h φ => φ (evT Z D n i e ev y (g * h))) hR1).trans hR).symm
  exact Finset.sum_congr rfl fun u hu => phi_kO_eq_matE D i K (D.inV u) (B u) (hB2 u hu) _
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (Z : TwistedFamilyData F) (D : ClassicalWeightData F) (n i : ℕ)
theorem opV_of_kernel [IsDiscreteValuationRing (OE E)] [Algebra (OE E) (Ol l)] (hF : F.Ok) (hinv : IsIn F D.inV)
    (sp : F.Lc.G (2 * Rank.r) →* UUa L) (hsp : ∀ y, F.Gl.jU (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1)
    (htoQ : ∀ o : OE E, AutomorphicCohomology.toQ (p := l) o = o) (K : EndValuedKernel D i) (c : Ql l) (zz : MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F))
    (hKz : IsKernelOfTensorOperator D c zz i K) {𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L)} (e : 𝓜.V ≃+ IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i))
    (ev : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V →+ (UUa L → (aO D i).X)) (t : PolynomialHeckeRing F n)
    (hvar : ∀ y g, evT Z D n i e ev (t • y) g = phi D i ((kO D i K).sum fun h φ => φ (ev (e y) (g * sp h)))) :
    AutomorphicCohomology.OpV (Λ := OE E) D.LocalWeightRep 𝓜 (evT Z D n i e ev) (F.pv F.v₀) (scQ c zz) t := by
  have hj := NearbyCycles.LocalCharacterDepth.isLocal_section_comp_inclusion D hF hinv sp hsp
  have hk := hKz
  obtain ⟨B, hB1, hB0, hB2⟩ := hk
  have hmap : ∀ u ∈ zz.coeff.support, (B u).map (AutomorphicCohomology.toQ (p := l)) =
      (scQ c zz).coeff u • D.LocalWeightRep (unitaryLocalComponent (F.pv F.v₀) ((sp.comp D.inV) u)) := by
    intro u hu
    have e1 : (B u).map (AutomorphicCohomology.toQ (p := l)) = (B u).map (fun o : OE E => (o : Ql l)) :=
      congrArg (fun f => (B u).map f) (funext htoQ)
    refine e1.trans ((hB1 u hu).trans ?_)
    rw [scQ_coeff, hj.self u]
  have hz : ∀ u ∈ zz.coeff.support, u ∉ (scQ c zz).coeff.support → B u = 0 := fun u hu hn =>
    b_zero D htoQ (B u) _ ((hmap u hu).trans (congrArg (· • _) (Finsupp.notMem_support_iff.1 hn)))
  have hop := kerOp_ker Z D n i hinv sp K c zz B hB0 hB2 hz e ev t hvar
  exact ⟨Or.inl rfl, hF.loc.sep F.v₀ F.v₀, sp.comp D.inV, hj, B, fun u hu => hmap u (support_scQ_subset c zz hu), hop⟩
end

end KernelOperatorCoefficients
end NonPolarizableAndCovers
end
end
section

open IwahoriModel (Rank)
noncomputable section
namespace NonPolarizableAndCovers

theorem variables_act_by_operators : NearbyCycles.InducedGlobalDatumOperators.KernelOperatorCondition := by
  intro hKL hI _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 S₀ sp Jn n i μ D c c' z K 𝓜 e _ κ ev hK hS₀ hsp hJt hJone htoQ hD hM
    hKz hHk htor hIM hκ hop hker x
  have hβ := NearbyCycles.LocalCharacterDepth.ker_ex Z D n i hKL (K x) (hHk x)
  obtain ⟨β, hβ⟩ := hβ
  exact KernelOperatorCoefficients.opV_of_kernel Z D n i hF hD.inv sp hsp htoQ (K x) _ (z x) (hKz x) e ev _
    (fun y g => NearbyCycles.LocalCharacterDepth.transportedEval_variable_smul Z D n i K e hM sp ev hker x β hβ y g)

end NonPolarizableAndCovers
end
end
section

open NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace HeckeIdealAnnihilation
open Classicality Classicality.InteriorCohomologyKernel

theorem kill [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
    {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {D : ClassicalWeightData F} {n i : ℕ} {K : Option ℕ → EndValuedKernel D i} {𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L)}
    {e : 𝓜.V ≃+ IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i)} (hu : UnitaryGlobalData F.𝒬t F.twistedPlaceIndex) (hM : IsKernelLevelModule Z D n i K 𝓜 e) (a a' : F.𝒬t.I n)
    (x : 𝓜.V) (hix : F.twistedPlaceIndex n a = F.twistedPlaceIndex n a') : PolynomialHeckeRing.c F n (MvPolynomial.X a - MvPolynomial.X a') • x = 0 := by
  have h1 := hM.con (MvPolynomial.X a - MvPolynomial.X a') x
  have h2 : algebraMap (F.𝒬t.T F.I n) (F.𝒬t.R F.I n) (MvPolynomial.X a - MvPolynomial.X a') • e x = 0 := by
    apply Subtype.ext
    funext g
    exact LocalOperatorUniqueness.kill_pt Z.Pkt hu hix _ _
  exact e.injective (h1.trans (h2.trans (map_zero e).symm))

end HeckeIdealAnnihilation

theorem sameIndexOperatorsAgree_holds : NearbyCycles.InducedGlobalDatumOperators.SameIndexOperatorsAgree := by
  intro hKL hI _ l _ E L _ _ q U _ _ F Z hF hZ hBd 𝒢 h𝒢 S₀ sp Jn n i μ D c c' z K 𝓜 e _ κ ev hK hS₀ hsp hJt hJone htoQ hDk hM
    hKz hHk htor hIM hκ hop hker a a' x hix
  exact HeckeIdealAnnihilation.kill hF.unitaryGlobal hM a a' x hix

end NonPolarizableAndCovers
end
end
