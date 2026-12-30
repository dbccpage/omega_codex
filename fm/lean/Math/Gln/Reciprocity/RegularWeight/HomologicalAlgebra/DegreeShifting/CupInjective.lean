import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.DimensionShiftingFiltration
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.LatticeMonomialCochains
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CoboundaryAntisymmetrisation
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.CochainShapiro
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.ProductCochains
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CyclicQuotientRepresentation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
section
open ArithmeticGroupCohomology (IsCoc IsCob)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting

theorem cupInj_holds : CupInj := by
  intro T Λ Γ Q _ _ _ _ π R b q y e φ M hπ he hy hm hv
  let _ : Module Λ M.V := CoboundaryQuotientRestriction.moduleAlongScalarMap φ hv
  have hs : ∀ (c : Λ) (x : M.V), c • x = φ c • x := fun _ _ => rfl
  let s : IncreasingSequenceExpansion.StrictMonoSeq R b := ⟨e, he⟩
  let C : ((Fin q → Q) → M.V) →ₗ[T] ((Fin (b + q) → Γ) → (Rep.res π M).V) :=
    { toFun := fun z => LerayCupCochain.cupWithMonomial (Rep.of (CoboundaryQuotientRestriction.repAlongScalarMap φ M hs)) s π y z
      map_add' := fun z w => by
        funext γ
        show φ _ • M.ρ _ (z _ + w _) = φ _ • M.ρ _ (z _) + φ _ • M.ρ _ (w _)
        rw [map_add, smul_add]
      map_smul' := fun t z => by
        funext γ
        show φ _ • M.ρ _ (t • z _) = t • (φ _ • M.ρ _ (z _))
        rw [map_smul, smul_comm] }
  obtain ⟨α, hα, hinj⟩ := CocycleDescent.exists_desc C
    (fun z hz => (CoboundaryQuotientRestriction.isCocycle_res_iff_repAlongScalarMap φ M hs π _ _).2
      (CupProductInjective.isCocycle_cupWithMonomial (Rep.of (CoboundaryQuotientRestriction.repAlongScalarMap φ M hs)) s π y hy z ((CoboundaryQuotientRestriction.isCocycle_iff_repAlongScalarMap φ M hs q z).1 hz)))
    (fun z hz => (CoboundaryQuotientRestriction.cob_res φ M hs π _ _).2
      (CupProductInjective.cup_cob (Rep.of (CoboundaryQuotientRestriction.repAlongScalarMap φ M hs)) s π y hy z ((CoboundaryQuotientRestriction.cob_q φ M hs q z).1 hz)))
  refine ⟨α, hinj fun z hz hc => (CoboundaryQuotientRestriction.cob_q φ M hs q z).2
    (CupProductInjective.cup_inj (Rep.of (CoboundaryQuotientRestriction.repAlongScalarMap φ M hs)) s π y hy hπ hm z ((CoboundaryQuotientRestriction.isCocycle_iff_repAlongScalarMap φ M hs q z).1 hz) ((CoboundaryQuotientRestriction.cob_res φ M hs π _ _).1 hc)),
    fun z => ?_⟩
  obtain ⟨z', h1, h2⟩ := hα z
  exact ⟨z', fun γ => congrFun h1 γ, h2⟩

end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace StrictMonoSumBijection
open MonomialCochainCohomologyMap
variable {T Λ Γ Q : Type} [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) {R b : ℕ}
  (y : Γ → Fin R → Λ) (φ : Λ → T) (M : Rep.{0} T Q)

theorem sum_strict (hv : Via φ M.V) (f : (Fin b → Fin R) → M.V) (γ : Fin b → π.ker) :
    letI : Module Λ (Rep.res π.ker.subtype (Rep.res π M)).V := SameCocyclesChangeOfRing.viaMod φ hv
    (∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), mono y e (fun i => (γ i).1) • f e) =
      cE π y φ M (fun e => f e.1) γ := by
  letI : Module Λ (Rep.res π.ker.subtype (Rep.res π M)).V := SameCocyclesChangeOfRing.viaMod φ hv
  rw [Finset.sum_subtype (Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e))
    (p := fun e : Fin b → Fin R => StrictMono e) (fun e => by simp)]
  rfl

theorem phi_inj (hy : ∀ g h, y (g * h) = y g + y h) (hv : Via φ M.V) (hmb : HasMonomialCohomologyBasis Λ π.ker y) :
    Function.Injective (monomialToCohomology (b := b) π y φ M hy hv) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro g hg
  letI : Module Λ (Rep.res π.ker.subtype (Rep.res π M)).V := SameCocyclesChangeOfRing.viaMod φ hv
  have h1 : ArithmeticGroupCohomology.IsCob (Rep.res π.ker.subtype (Rep.res π M)) b (cE π y φ M g) := by
    have h0 := (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff _ b _).1 hg
    rwa [iCocycles_mk _ (isCocycle_cE π y φ M hy hv g)] at h0
  let f : (Fin b → Fin R) → M.V := fun e => if h : StrictMono e then g ⟨e, h⟩ else 0
  have hf : (fun e : {e : Fin b → Fin R // StrictMono e} => f e.1) = g := by
    funext e
    simp [f, e.2]
  have h2 := (hmb (Rep.res π.ker.subtype (Rep.res π M)).V b).1 f (by
    rw [SameCocyclesChangeOfRing.cob_same (Λ := Λ) _ (triv_ker π M)]
    convert h1 using 1
    funext γ
    rw [sum_strict π y φ M hv f γ, hf])
  funext e
  have h3 := h2 e.1 e.2
  simp only [f, dif_pos e.2] at h3
  exact h3

theorem phi_surj (hy : ∀ g h, y (g * h) = y g + y h) (hv : Via φ M.V) (hmb : HasMonomialCohomologyBasis Λ π.ker y) :
    Function.Surjective (monomialToCohomology (b := b) π y φ M hy hv) := by
  intro x
  obtain ⟨z, rfl⟩ := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj _ b x
  letI : Module Λ (Rep.res π.ker.subtype (Rep.res π M)).V := SameCocyclesChangeOfRing.viaMod φ hv
  have hc := ArithmeticGroupCohomology.CocyclesAsFunctions.d_hom_iCocycles_eq_zero _ b z
  obtain ⟨f, hf⟩ := (hmb (Rep.res π.ker.subtype (Rep.res π M)).V b).2 _
    ((SameCocyclesChangeOfRing.isCocycle_trivial_iff_of_trivial_action (Λ := Λ) _ (triv_ker π M) b _).2 hc)
  rw [SameCocyclesChangeOfRing.cob_same (Λ := Λ) _ (triv_ker π M)] at hf
  refine ⟨fun e => f e.1, ?_⟩
  have e1 : (fun γ : Fin b → π.ker => ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e),
      mono y e (fun i => (γ i).1) • f e) = cE π y φ M (fun e => f e.1) := by
    funext γ
    exact sum_strict π y φ M hv f γ
  rw [e1] at hf
  show groupCohomology.π _ b (cocyclesMk _ _) = _
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff, map_sub,
    iCocycles_mk _ (isCocycle_cE π y φ M hy hv _)]
  exact hf

end StrictMonoSumBijection
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace MonomialConjugationIdentification
open MonomialCochainCohomologyMap StrictMonoSumBijection

theorem y_conj {Λ Γ : Type} [CommRing Λ] [Group Γ] {R : ℕ} (y : Γ → Fin R → Λ)
    (hy : ∀ g h, y (g * h) = y g + y h) (γ n : Γ) : y (γ⁻¹ * n * γ) = y n := by
  have h1 : y 1 = 0 := by
    have h := hy 1 1
    rw [mul_one] at h
    exact left_eq_add.1 h
  have h0 : y γ⁻¹ + y γ = 0 := by rw [← hy, inv_mul_cancel, h1]
  rw [hy, hy]
  calc y γ⁻¹ + y n + y γ = y n + (y γ⁻¹ + y γ) := by abel
    _ = y n := by rw [h0, add_zero]

theorem ident : MonomialCocycleStatements.Ident := by
  intro T Λ Γ Q _ _ _ _ π R b y φ M B e hs hy hmb hv hB
  let Φ := LinearEquiv.ofBijective (monomialToCohomology (b := b) π y φ M hy hv) ⟨phi_inj π y φ M hy hv hmb, phi_surj π y φ M hy hv hmb⟩
  refine ⟨e.trans Φ.symm, fun γ v e' => ?_⟩
  let g := Φ.symm (e v)
  have hv' : v = e.symm (monomialToCohomology π y φ M hy hv g) := by
    show v = e.symm (Φ (Φ.symm (e v)))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  let g' : {e : Fin b → Fin R // StrictMono e} → M.V := fun e => M.ρ (π γ) (g e)
  have key : B.ρ (γ : Γ ⧸ π.ker) v = e.symm (monomialToCohomology π y φ M hy hv g') := by
    rw [hv']
    refine hB.conj γ (cocyclesMk (cE π y φ M g) (isCocycle_cE π y φ M hy hv g))
      (cocyclesMk (cE π y φ M g') (isCocycle_cE π y φ M hy hv g')) fun x => ?_
    rw [iCocycles_mk _ (isCocycle_cE π y φ M hy hv g'), iCocycles_mk _ (isCocycle_cE π y φ M hy hv g)]
    show (∑ e, φ (mono y e.1 (fun i => (x i : Γ))) • M.ρ (π γ) (g e)) =
      M.ρ (π γ) (∑ e, φ (mono y e.1 (fun i => ((MulAut.conjNormal γ⁻¹ (x i) : π.ker) : Γ))) • g e)
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hm : mono y e.1 (fun i => ((MulAut.conjNormal γ⁻¹ (x i) : π.ker) : Γ)) = mono y e.1 (fun i => (x i : Γ)) := by
      simp only [mono, MulAut.conjNormal_apply, inv_inv, y_conj y hy]
    rw [map_smul, hm]
  show Φ.symm (e (B.ρ (γ : Γ ⧸ π.ker) v)) e' = M.ρ (π γ) (g e')
  rw [key, LinearEquiv.apply_symm_apply]
  show Φ.symm (Φ g') e' = _
  rw [LinearEquiv.symm_apply_apply]

end MonomialConjugationIdentification
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem gKill_holds : ExtensionCohomologyNilpotence := GroupKillingAssembly.gKill_of ProductKillingPullback.finitePowerAlongGroupIso_holds MonomialConjugationIdentification.ident
end WeightedShifting
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace RestrictionInjectiveTrivialCharacter

theorem triv_smul {S 𝒢 N : Type} [CommRing S] [Group 𝒢] [AddCommGroup N] [Module S N] {K : Subgroup 𝒢}
    (k : (ArithmeticGroupCohomology.Level.triv S K).K) (x : N) : ((ArithmeticGroupCohomology.Level.triv S K).χ k).val • x = x := by
  exact one_smul S x

variable {S T Γ 𝒢 H : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢] [Group H]
  (K : Subgroup 𝒢) (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (j : H →* 𝒢) (o : T → MonoidAlgebra S H)
  (ho : ∀ t, a.op t - MonoidAlgebra.mapDomain j (o t) ∈ (ArithmeticGroupCohomology.Level.triv S K).ideal)

def comapLevelAction : (ArithmeticGroupCohomology.Level.triv S (K.comap j)).Act T := ArithmeticGroupCohomology.CocyclesAsFunctions.actRes a j o ho

theorem comapLevelAction_op : (comapLevelAction K a j o ho).op = o := rfl

variable (ι : Γ →* H) {N : Type} [AddCommGroup N] [Module S N] (ρ : Representation S Γ N)

def functionRestrictionHom : AutomorphicCohomology.coefficientModule a ρ (j.comp ι) ⟶ AutomorphicCohomology.coefficientModule (comapLevelAction K a j o ho) ρ ι :=
  Rep.ofHom ⟨{
    toFun := fun f : ArithmeticGroupCohomology.Fn a N => (⟨f.val ∘ j, fun k g => by
      have h1 := f.2 (j.subgroupComap K k) (j g)
      show f.val (j (g * k)) = ((ArithmeticGroupCohomology.Level.triv S (K.comap j)).χ k).val • f.val (j g)
      rw [map_mul, triv_smul]
      exact h1.trans (triv_smul _ _)⟩ : ArithmeticGroupCohomology.Fn (comapLevelAction K a j o ho) N)
    map_add' := fun _ _ => rfl
    map_smul' := fun t f => ArithmeticGroupCohomology.Fn.ext fun g =>
      (congrFun (ArithmeticGroupCohomology.Level.Act.congr N (ho t) f.2) (j g)).trans (ArithmeticGroupCohomology.CocyclesAsFunctions.transl_map j _ _ g) },
    fun γ => LinearMap.ext fun (f : ArithmeticGroupCohomology.Fn a N) => ArithmeticGroupCohomology.Fn.ext fun g => by
      show ρ γ (f.val (((j.comp ι) γ)⁻¹ * j g)) = ρ γ (f.val (j ((ι γ)⁻¹ * g)))
      simp⟩

theorem functionRestrictionHom_val (f : ArithmeticGroupCohomology.Fn a N) (h : H) :
    ArithmeticGroupCohomology.Fn.val (a := comapLevelAction K a j o ho) (N := N) ((functionRestrictionHom K a j o ho ι ρ).hom f) h = f.val (j h) := rfl

def functionExtendByZero : ArithmeticGroupCohomology.Fn (comapLevelAction K a j o ho) N →+ ArithmeticGroupCohomology.Fn a N := ArithmeticGroupCohomology.CocyclesAsFunctions.extHom a j o ho N

theorem functionRestrictionHom_functionExtendByZero (f : ArithmeticGroupCohomology.Fn (comapLevelAction K a j o ho) N) : (functionRestrictionHom K a j o ho ι ρ).hom (functionExtendByZero K a j o ho f) = f :=
  ArithmeticGroupCohomology.Fn.ext (a := comapLevelAction K a j o ho) (N := N) fun g => ArithmeticGroupCohomology.CocyclesAsFunctions.extendByZeroLevel_comp _ j f.2 g

theorem functionExtendByZero_equivariant (γ : Γ) (f : ArithmeticGroupCohomology.Fn (comapLevelAction K a j o ho) N) :
    functionExtendByZero K a j o ho ((AutomorphicCohomology.coefficientModule (comapLevelAction K a j o ho) ρ ι).ρ γ f) =
      (AutomorphicCohomology.coefficientModule a ρ (j.comp ι)).ρ γ (functionExtendByZero K a j o ho f) := by
  apply ArithmeticGroupCohomology.Fn.ext
  intro g
  show ArithmeticGroupCohomology.CocyclesAsFunctions.extendByZeroLevel (ArithmeticGroupCohomology.Level.triv S K) j (fun x => ρ γ (f.val ((ι γ)⁻¹ * x))) g =
    ρ γ (ArithmeticGroupCohomology.CocyclesAsFunctions.extendByZeroLevel (ArithmeticGroupCohomology.Level.triv S K) j f.val (((j.comp ι) γ)⁻¹ * g))
  by_cases h : ∃ (x : H) (k : (ArithmeticGroupCohomology.Level.triv S K).K), g = j x * k
  · obtain ⟨x, k, rfl⟩ := h
    have e : ((j.comp ι) γ)⁻¹ * (j x * k) = j ((ι γ)⁻¹ * x) * k := by simp [mul_assoc]
    rw [e, ArithmeticGroupCohomology.CocyclesAsFunctions.extendByZeroLevel_apply (ArithmeticGroupCohomology.Level.triv S K) j (f := fun x => ρ γ (f.val ((ι γ)⁻¹ * x))) ((AutomorphicCohomology.coefficientModule (comapLevelAction K a j o ho) ρ ι).ρ γ f).2 x k,
      ArithmeticGroupCohomology.CocyclesAsFunctions.extendByZeroLevel_apply (ArithmeticGroupCohomology.Level.triv S K) j (f := f.val) f.2 ((ι γ)⁻¹ * x) k, map_smul]
  · rw [ArithmeticGroupCohomology.CocyclesAsFunctions.extendByZeroLevel_eq_zero _ j _ h, ArithmeticGroupCohomology.CocyclesAsFunctions.extendByZeroLevel_eq_zero _ j, map_zero]
    rintro ⟨x, k, e⟩
    refine h ⟨ι γ * x, k, ?_⟩
    have e2 : g = (j.comp ι) γ * (j x * k) := by rw [← e]; simp
    rw [e2]
    simp [mul_assoc]

theorem res_inj (hc : ∀ g, ∃ h, (j h)⁻¹ * g ∈ K) : Function.Injective (functionRestrictionHom K a j o ho ι ρ).hom := by
  intro f f' hff
  apply ArithmeticGroupCohomology.Fn.ext (a := a) (N := N)
  intro g
  obtain ⟨h, hk⟩ := hc g
  have hv : ∀ F : ArithmeticGroupCohomology.Fn a N, F.val g = F.val (j h) := fun F => by
    have h1 := F.2 ⟨(j h)⁻¹ * g, hk⟩ (j h)
    have h2 := h1.trans (triv_smul _ _)
    rwa [mul_inv_cancel_left] at h2
  rw [hv f, hv f']
  exact congrArg (fun F : ArithmeticGroupCohomology.Fn (comapLevelAction K a j o ho) N => F.val h) hff

end RestrictionInjectiveTrivialCharacter

theorem resSec_holds : ResSec := by
  intro S T Γ 𝒢 H _ _ _ _ _ _ K a j ι o _ ho
  refine ⟨RestrictionInjectiveTrivialCharacter.comapLevelAction K a j o ho, rfl, fun N _ _ ρ => ⟨RestrictionInjectiveTrivialCharacter.functionRestrictionHom K a j o ho ι ρ,
    RestrictionInjectiveTrivialCharacter.functionExtendByZero K a j o ho, fun f h => rfl, RestrictionInjectiveTrivialCharacter.functionRestrictionHom_functionExtendByZero K a j o ho ι ρ,
    RestrictionInjectiveTrivialCharacter.functionExtendByZero_equivariant K a j o ho ι ρ, fun hc => ⟨RestrictionInjectiveTrivialCharacter.res_inj K a j o ho ι ρ hc, fun f =>
      ⟨RestrictionInjectiveTrivialCharacter.functionExtendByZero K a j o ho f, RestrictionInjectiveTrivialCharacter.functionRestrictionHom_functionExtendByZero K a j o ho ι ρ f⟩⟩⟩⟩

end WeightedShifting
end
end
section
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace GeometricSumReduction

variable {S : Type} [CommRing S]

abbrev rt (S : Type) [CommRing S] (N : ℕ) : ArithmeticGroupCohomology.GeometricSumRing S N := AdjoinRoot.root _

theorem geom_zero (N : ℕ) : ∑ i ∈ Finset.range N, rt S N ^ i = 0 := by
  have h := AdjoinRoot.mk_self (f := (∑ i ∈ Finset.range N, Polynomial.X ^ i : Polynomial S))
  rw [map_sum] at h
  simpa [map_pow, AdjoinRoot.mk_X] using h

def wA (S : Type) [CommRing S] (N : ℕ) : ArithmeticGroupCohomology.GeometricSumRing S N :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, rt S N ^ j

theorem root_sub_one_mul_wA_eq_neg (N : ℕ) : (rt S N - 1) * wA S N = -(N : ArithmeticGroupCohomology.GeometricSumRing S N) := by
  unfold wA
  rw [Finset.mul_sum]
  simp_rw [mul_geom_sum]
  rw [Finset.sum_sub_distrib, geom_zero]
  simp

theorem eval_one (N : ℕ) : (∑ i ∈ Finset.range N, (X : Polynomial S) ^ i).eval 1 = (N : S) := by
  simp [eval_finset_sum]

variable [IsDomain S]

theorem inj {N : ℕ} (hN : (N : S) ≠ 0) (a : ArithmeticGroupCohomology.GeometricSumRing S N) (h : (rt S N - 1) * a = 0) : a = 0 := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
  have e1 : rt S N - 1 = AdjoinRoot.mk _ (X - C 1) := by simp
  rw [e1, ← map_mul, AdjoinRoot.mk_eq_zero] at h
  obtain ⟨g, hg⟩ := h
  have h1 := congrArg (eval 1) hg
  rw [eval_mul, eval_mul, eval_one] at h1
  simp only [eval_sub, eval_X, eval_C, sub_self, zero_mul] at h1
  have hg1 : g.IsRoot 1 := (mul_eq_zero.1 h1.symm).resolve_left hN
  obtain ⟨g', rfl⟩ := (Polynomial.dvd_iff_isRoot).2 hg1
  have hne : (X - C (1 : S)) ≠ 0 := X_sub_C_ne_zero 1
  have : f = (∑ i ∈ Finset.range N, (X : Polynomial S) ^ i) * g' := by
    apply mul_left_cancel₀ hne
    rw [hg]; ring
  rw [AdjoinRoot.mk_eq_zero]
  exact ⟨g', this⟩

end GeometricSumReduction
end WeightedShifting

namespace WeightedShifting
namespace GeometricSumReduction
variable {S : Type} [CommRing S]

theorem cast_zero (p k : ℕ) : ((p ^ k : ℕ) : quotientByPow S p k) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : S) ^ k})), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
  exact Ideal.subset_span rfl

def reductionModPow (S : Type) [CommRing S] (p k : ℕ) : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k) →+* quotientByPow S p k := ArithmeticGroupCohomology.GeometricSumRing.red (cast_zero p k)

theorem reductionModPow_root (p k : ℕ) : reductionModPow S p k (rt S (p ^ k)) = 1 := by simp [reductionModPow, ArithmeticGroupCohomology.GeometricSumRing.red]

theorem red_of (p k : ℕ) (s : S) : reductionModPow S p k (AdjoinRoot.of _ s) = Ideal.Quotient.mk _ s := by simp [reductionModPow, ArithmeticGroupCohomology.GeometricSumRing.red]

theorem red_pow_mul (p k m : ℕ) (x : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) : reductionModPow S p k (rt S (p ^ k) ^ m * x) = reductionModPow S p k x := by
  rw [map_mul, map_pow, reductionModPow_root, one_pow, one_mul]

theorem red_sub_one (p k : ℕ) : reductionModPow S p k (rt S (p ^ k) - 1) = 0 := by
  rw [map_sub, reductionModPow_root, map_one, sub_self]

theorem red_geom (p k m : ℕ) : reductionModPow S p k (∑ j ∈ Finset.range m, rt S (p ^ k) ^ j) = (m : quotientByPow S p k) := by
  simp [map_sum, reductionModPow_root]

theorem reductionModPow_wA (p k : ℕ) : reductionModPow S p k (wA S (p ^ k)) = ∑ i ∈ Finset.range (p ^ k), (i : quotientByPow S p k) := by
  unfold wA
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => red_geom p k i

theorem two_mul_reductionModPow_wA (p k : ℕ) : 2 * reductionModPow S p k (wA S (p ^ k)) = 0 := by
  rw [reductionModPow_wA, mul_comm, ← Nat.cast_sum, ← Nat.cast_ofNat, ← Nat.cast_mul, Finset.sum_range_id_mul_two,
    Nat.cast_mul, cast_zero, zero_mul]

variable [IsDomain S]

theorem key {p k : ℕ} (hp : (p : S) ≠ 0) (a b : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (c : S) (m : ℕ)
    (h : (rt S (p ^ k) - 1) * a = (rt S (p ^ k) ^ m - 1) * b + AdjoinRoot.of _ c) :
    2 * reductionModPow S p k a = 2 * ((m : quotientByPow S p k) * reductionModPow S p k b) := by
  set g := ∑ j ∈ Finset.range m, rt S (p ^ k) ^ j
  have gm : (rt S (p ^ k) - 1) * g = rt S (p ^ k) ^ m - 1 := mul_geom_sum _ _
  have h0 : (rt S (p ^ k) - 1) * (a - g * b) = AdjoinRoot.of _ c := by
    rw [mul_sub, ← mul_assoc, gm, h]; ring
  have hc : Ideal.Quotient.mk (Ideal.span {(p : S) ^ k}) c = 0 := by
    rw [← red_of p k, ← h0, map_mul, red_sub_one, zero_mul]
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hc)
  have hN : ((p ^ k : ℕ) : S) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hp
  have h1 : (rt S (p ^ k) - 1) * (a - g * b + AdjoinRoot.of _ e * wA S (p ^ k)) = 0 := by
    have e2 : AdjoinRoot.of (∑ i ∈ Finset.range (p ^ k), (X : Polynomial S) ^ i) c =
        AdjoinRoot.of _ e * ((p ^ k : ℕ) : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) := by
      rw [← he, map_mul, Nat.cast_pow, map_pow, map_natCast]
    have e3 := root_sub_one_mul_wA_eq_neg (S := S) (p ^ k)
    calc (rt S (p ^ k) - 1) * (a - g * b + AdjoinRoot.of _ e * wA S (p ^ k))
        = (rt S (p ^ k) - 1) * (a - g * b) + AdjoinRoot.of _ e * ((rt S (p ^ k) - 1) * wA S (p ^ k)) := by ring
      _ = 0 := by rw [h0, e3, e2]; ring
  have ha : a = g * b - AdjoinRoot.of _ e * wA S (p ^ k) := by
    have := inj hN _ h1
    linear_combination this
  rw [ha, map_sub, map_mul, map_mul, red_geom, red_of]
  linear_combination (-(Ideal.Quotient.mk (Ideal.span {(p : S) ^ k}) e)) * two_mul_reductionModPow_wA (S := S) p k

end GeometricSumReduction
end WeightedShifting
end
end
section
open Polynomial CategoryTheory
open scoped Classical
open AutomorphicCohomology (coefficientModule)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace ReductionKernelSection
open GeometricSumReduction

variable {S : Type} [CommRing S]

theorem ker_red [IsDomain S] {p k : ℕ} (hp : (p : S) ≠ 0) (a : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (h : reductionModPow S p k a = 0) :
    ∃ b, a = (rt S (p ^ k) - 1) * b := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : S)) (p := f)
  have e1 : AdjoinRoot.mk _ f = AdjoinRoot.of _ (f.eval 1) + (rt S (p ^ k) - 1) * AdjoinRoot.mk _ q := by
    have : f = C (f.eval 1) + (X - C 1) * q := by rw [← hq]; ring
    conv_lhs => rw [this]
    simp [map_add, map_mul]
  rw [e1, map_add, map_mul, red_sub_one, zero_mul, add_zero, red_of, Ideal.Quotient.eq_zero_iff_mem] at h
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 h
  refine ⟨AdjoinRoot.mk _ q - AdjoinRoot.of _ e * wA S (p ^ k), ?_⟩
  have e3 := root_sub_one_mul_wA_eq_neg (S := S) (p ^ k)
  have e2 : AdjoinRoot.of (∑ i ∈ Finset.range (p ^ k), (X : Polynomial S) ^ i) (f.eval 1) =
      AdjoinRoot.of _ e * ((p ^ k : ℕ) : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) := by
    rw [← he, map_mul, Nat.cast_pow, map_pow, map_natCast]
  rw [e1, e2]
  linear_combination (AdjoinRoot.of (∑ i ∈ Finset.range (p ^ k), (X : Polynomial S) ^ i) e) * e3

def divRootSubOne (p k : ℕ) (v : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k) :=
  if h : ∃ b, v = (rt S (p ^ k) - 1) * b then h.choose else 0

theorem divRootSubOne_spec {p k : ℕ} {v : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)} (h : ∃ b, v = (rt S (p ^ k) - 1) * b) :
    (rt S (p ^ k) - 1) * divRootSubOne p k v = v := by
  unfold divRootSubOne; rw [dif_pos h]; exact h.choose_spec.symm

def liftModPow (p k : ℕ) (u : quotientByPow S p k) : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k) :=
  AdjoinRoot.of _ (Function.surjInv Ideal.Quotient.mk_surjective u)

theorem reductionModPow_liftModPow (p k : ℕ) (u : quotientByPow S p k) : reductionModPow S p k (liftModPow p k u) = u := by
  unfold liftModPow; rw [red_of]; exact Function.surjInv_eq _ u

theorem exists_liftModPow_eq_of (p k : ℕ) (u : quotientByPow S p k) : ∃ s, liftModPow p k u = AdjoinRoot.of _ s := ⟨_, rfl⟩

variable {T 𝒢 : Type} [CommRing T] [Algebra S T] [Group 𝒢] {K : Subgroup 𝒢} {N N' : Type}
  [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']

theorem fn_inv {a : (ArithmeticGroupCohomology.Level.triv S K).Act T} (F : ArithmeticGroupCohomology.Fn a N) (k : K) (g : 𝒢) : F.val (g * k) = F.val g := by
  have := F.2 k g
  rw [show ((ArithmeticGroupCohomology.Level.triv S K).χ k) = 1 from rfl, Units.val_one, one_smul] at this
  exact this

def fnMk (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (f : 𝒢 → N) (hf : ∀ (k : K) g, f (g * k) = f g) : ArithmeticGroupCohomology.Fn a N :=
  ⟨f, fun k g => by
    have := hf k g
    show f (g * k) = ((ArithmeticGroupCohomology.Level.triv S K).χ k).val • f g
    rw [show (ArithmeticGroupCohomology.Level.triv S K).χ k = 1 from rfl, Units.val_one, one_smul]; exact this⟩

theorem fnMk_val (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (f : 𝒢 → N) (hf) : (fnMk a f hf).val = f := rfl

def fnC (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (u : N → N') (F : ArithmeticGroupCohomology.Fn a N) : ArithmeticGroupCohomology.Fn a N' :=
  fnMk a (fun g => u (F.val g)) fun k g => by rw [fn_inv]

theorem transl_comp (φ : N →ₗ[S] N') (t : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' t (fun y => φ (f y)) g = φ (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]

def fnLin (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (φ : N →ₗ[S] N') : ArithmeticGroupCohomology.Fn a N →ₗ[T] ArithmeticGroupCohomology.Fn a N' where
  toFun := fnC a φ
  map_add' F F' := ArithmeticGroupCohomology.Fn.ext fun g => map_add φ _ _
  map_smul' t F := ArithmeticGroupCohomology.Fn.ext fun g => by
    show φ (ArithmeticGroupCohomology.transl N _ F.val g) = ArithmeticGroupCohomology.transl N' _ (fun y => φ (F.val y)) g
    exact (transl_comp φ _ F.val g).symm

theorem fnLin_val (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (φ : N →ₗ[S] N') (F : ArithmeticGroupCohomology.Fn a N) (g : 𝒢) :
    (fnLin a φ F).val g = φ (F.val g) := rfl

variable {Γ : Type} [Group Γ]

def fnHom (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (ρ : Representation S Γ N) (ρ' : Representation S Γ N')
    (φ : N →ₗ[S] N') (hφ : ∀ γ x, φ (ρ γ x) = ρ' γ (φ x)) : coefficientModule a ρ ι ⟶ coefficientModule a ρ' ι :=
  Rep.ofHom { toLinearMap := fnLin a φ, isIntertwining' := fun γ => LinearMap.ext fun F => ArithmeticGroupCohomology.Fn.ext fun g => hφ γ _ }


end ReductionKernelSection
end WeightedShifting
end
end
section
open CategoryTheory
open AutomorphicCohomology (coefficientModule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace MultiplicationReductionExact
open GeometricSumReduction ReductionKernelSection

variable {S : Type} [CommRing S]

def mulL (p k : ℕ) : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k) →ₗ[S] ArithmeticGroupCohomology.GeometricSumRing S (p ^ k) := LinearMap.mulLeft S (rt S (p ^ k) - 1)

def redL (p k : ℕ) : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k) →ₗ[S] quotientByPow S p k where
  toFun := reductionModPow S p k
  map_add' := map_add _
  map_smul' s x := by
    rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def]
    congr 1
    exact red_of p k s

theorem shortExact_of {T Γ : Type} [CommRing T] [Group Γ] (X : ShortComplex (Rep T Γ)) (hf : Function.Injective X.f.hom)
    (hex : ∀ y, X.g.hom y = 0 → ∃ x, X.f.hom x = y) (hg : Function.Surjective X.g.hom) : X.ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful X (forget₂ (Rep T Γ) (ModuleCat T)), ShortComplex.moduleCat_exact_iff]
    exact hex
  mono_f := (Rep.mono_iff_injective _).2 hf
  epi_g := (Rep.epi_iff_surjective _).2 hg

variable {T 𝒢 Γ : Type} [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  {p k : ℕ} {lam : Γ →* Multiplicative (ZMod (p ^ k))}
  {ρA : Representation S Γ (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))}

theorem mul_eqv (hρ : IsARep p k lam ρA) (γ : Γ) (x : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) :
    mulL p k (ρA γ x) = ρA γ (mulL p k x) := by
  simp only [mulL, LinearMap.mulLeft_apply]; rw [hρ, hρ]; ring

theorem red_eqv (hρ : IsARep p k lam ρA) (γ : Γ) (x : ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) :
    redL p k (ρA γ x) = (1 : Representation S Γ (quotientByPow S p k)) γ (redL p k x) := by
  show reductionModPow S p k (ρA γ x) = reductionModPow S p k x
  rw [hρ, red_pow_mul]

abbrev sc (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (hρ : IsARep p k lam ρA) : ShortComplex (Rep T Γ) :=
  ShortComplex.mk (fnHom a ι ρA ρA (mulL p k) (mul_eqv hρ)) (fnHom a ι ρA 1 (redL p k) (red_eqv hρ)) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    ext F; refine ArithmeticGroupCohomology.Fn.ext (a := a) (N := quotientByPow S p k) fun g => ?_
    show reductionModPow S p k ((rt S (p ^ k) - 1) * F.val g) = 0
    rw [map_mul, red_sub_one, zero_mul])

theorem sc_f (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (hρ : IsARep p k lam ρA) (F : ArithmeticGroupCohomology.Fn a (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) (g : 𝒢) :
    ArithmeticGroupCohomology.Fn.val (a := a) (N := ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) ((sc a ι hρ).f.hom F) g = (rt S (p ^ k) - 1) * F.val g := rfl

theorem sc_g (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (hρ : IsARep p k lam ρA) (F : ArithmeticGroupCohomology.Fn a (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) (g : 𝒢) :
    ArithmeticGroupCohomology.Fn.val (a := a) (N := quotientByPow S p k) ((sc a ι hρ).g.hom F) g = reductionModPow S p k (F.val g) := rfl

theorem sc_exact [IsDomain S] (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (hp : (p : S) ≠ 0) (hρ : IsARep p k lam ρA) : (sc a ι hρ).ShortExact := by
  refine shortExact_of _ (fun F F' hFF => ArithmeticGroupCohomology.Fn.ext (a := a) (N := ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) fun g => ?_) (fun (F : ArithmeticGroupCohomology.Fn a (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) hF => ?_) (fun (F : ArithmeticGroupCohomology.Fn a (quotientByPow S p k)) => ?_)
  · have h := congrArg (fun E : ArithmeticGroupCohomology.Fn a (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) => E.val g) hFF
    simp only [sc_f a ι hρ] at h
    have hN : ((p ^ k : ℕ) : S) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hp
    exact sub_eq_zero.1 (inj hN _ (by rw [mul_sub, h, sub_self]))
  · have h : ∀ g, ∃ b, ArithmeticGroupCohomology.Fn.val (a := a) (N := ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) F g = (rt S (p ^ k) - 1) * b := fun g =>
      ker_red hp _ (by rw [← sc_g a ι hρ, hF]; rfl)
    refine ⟨fnC a (divRootSubOne p k) F, ArithmeticGroupCohomology.Fn.ext (a := a) (N := ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) fun g => ?_⟩
    rw [sc_f a ι hρ]
    exact divRootSubOne_spec (h g)
  · refine ⟨fnC a (liftModPow p k) F, ArithmeticGroupCohomology.Fn.ext (a := a) (N := quotientByPow S p k) fun g => ?_⟩
    rw [sc_g a ι hρ]
    exact reductionModPow_liftModPow p k _

end MultiplicationReductionExact
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CoboundaryRestrictionEndomorphism
variable {T Λ : Type} [CommRing T] [CommRing Λ] (φ : Λ → T) {V : Type} [AddCommGroup V] [Module T V]

theorem phi_zero (h : Via φ V) (x : V) : φ 0 • x = 0 := by
  have e := (h.2 0 0 x).1
  rw [add_zero] at e
  have e2 := congrArg (· - φ 0 • x) e
  simpa using e2.symm

def psiEnd (h : Via φ V) : Λ →+* Module.End T V where
  toFun c := φ c • LinearMap.id
  map_one' := LinearMap.ext fun x => h.1 x
  map_mul' a b := LinearMap.ext fun x => (h.2 a b x).2
  map_zero' := LinearMap.ext fun x => phi_zero φ h x
  map_add' a b := LinearMap.ext fun x => (h.2 a b x).1

def moduleViaScalarMap (h : Via φ V) : Module Λ V := Module.compHom V (psiEnd φ h)

theorem moduleViaScalarMap_smul (h : Via φ V) (c : Λ) (x : V) :
    @HSMul.hSMul Λ V V (@instHSMul Λ V (moduleViaScalarMap φ h).toSMul) c x = φ c • x := rfl

variable {Q : Type} [Group Q]

def repViaScalarMap (M : Rep.{0} T Q) [Module Λ M.V] (hs : ∀ (c : Λ) (x : M.V), c • x = φ c • x) : Representation Λ Q M.V where
  toFun g := { toFun := M.ρ g, map_add' := map_add _,
               map_smul' := fun c x => by simp only [hs, RingHom.id_apply]; exact map_smul (M.ρ g) (φ c) x }
  map_one' := LinearMap.ext fun x => by simp
  map_mul' g g' := LinearMap.ext fun x => by simp

theorem dG_eq_of_action_eq {G : Type} [Group G] [Module Λ V] (ρ : Representation Λ G V) (ρ' : Representation T G V)
    (he : ∀ g x, ρ g x = ρ' g x) (n : ℕ) (f : (Fin n → G) → V) :
    ArithmeticGroupCohomology.LerayHirschCup.dG ρ n f = ArithmeticGroupCohomology.LerayHirschCup.dG ρ' n f := by
  funext g
  unfold ArithmeticGroupCohomology.LerayHirschCup.dG
  rw [he]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ArithmeticGroupCohomology.PolynomialOperatorMap₂.neg_pow_smul (k := T), ArithmeticGroupCohomology.PolynomialOperatorMap₂.neg_pow_smul (k := Λ)]

variable {Γ : Type} [Group Γ] (M : Rep.{0} T Q) [Module Λ M.V] (hs : ∀ (c : Λ) (x : M.V), c • x = φ c • x)

theorem d_q (n : ℕ) (f : (Fin n → Q) → M.V) :
    (inhomogeneousCochains.d M n).hom f = (inhomogeneousCochains.d (Rep.of (repViaScalarMap φ M hs)) n).hom f :=
  (dG_eq_of_action_eq (repViaScalarMap φ M hs) M.ρ (fun _ _ => rfl) n f).symm

theorem d_res (π : Γ →* Q) (n : ℕ) (f : (Fin n → Γ) → M.V) :
    (inhomogeneousCochains.d (Rep.res π M) n).hom f =
      (inhomogeneousCochains.d (Rep.res π (Rep.of (repViaScalarMap φ M hs))) n).hom f :=
  (dG_eq_of_action_eq ((repViaScalarMap φ M hs).comp π) (M.ρ.comp π) (fun _ _ => rfl) n f).symm

theorem isCocycle_iff_repViaScalarMap (n : ℕ) (f : (Fin n → Q) → M.V) : IsCoc M n f ↔ IsCoc (Rep.of (repViaScalarMap φ M hs)) n f := by
  unfold IsCoc; rw [d_q φ M hs]

theorem isCocycle_res_iff_repViaScalarMap (π : Γ →* Q) (n : ℕ) (f : (Fin n → Γ) → M.V) :
    IsCoc (Rep.res π M) n f ↔ IsCoc (Rep.res π (Rep.of (repViaScalarMap φ M hs))) n f := by
  unfold IsCoc; rw [d_res φ M hs]

theorem cob_q (n : ℕ) (f : (Fin n → Q) → M.V) : IsCob M n f ↔ IsCob (Rep.of (repViaScalarMap φ M hs)) n f := by
  cases n with
  | zero => rfl
  | succ n => exact exists_congr fun g => by rw [d_q φ M hs]

theorem cob_res (π : Γ →* Q) (n : ℕ) (f : (Fin n → Γ) → M.V) :
    IsCob (Rep.res π M) n f ↔ IsCob (Rep.res π (Rep.of (repViaScalarMap φ M hs))) n f := by
  cases n with
  | zero => rfl
  | succ n => exact exists_congr fun g => by rw [d_res φ M hs]

end CoboundaryRestrictionEndomorphism
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LerayHypothesisMonomial
open StrictMonoExpansion
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R : ℕ}

def linearMapOfMonomialValues {b : ℕ} {M : Type} [AddCommGroup M] [Module Λ M] (F : (Fin b → Fin R) → M) : (StrictMonoTuple R b → Λ) →ₗ[Λ] M where
  toFun v := ∑ s, v s • F s.1
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, mul_smul]

theorem leray_hyp (π : Γ →* Q) (y : Γ → Fin R → Λ) (hm : HasMonomialCohomologyBasis Λ π.ker y) (M : Type) [AddCommGroup M] [Module Λ M]
    (b : ℕ) :
    (∀ f : (wRep Λ Q R b).V →ₗ[Λ] M,
      IsCob (Rep.trivial Λ π.ker M) b (fun γ => f (omegaM y b fun i => (γ i).1)) → f = 0) ∧
    ∀ z, IsCoc (Rep.trivial Λ π.ker M) b z → ∃ f : (wRep Λ Q R b).V →ₗ[Λ] M,
      IsCob (Rep.trivial Λ π.ker M) b (z - fun γ => f (omegaM y b fun i => (γ i).1)) := by
  refine ⟨fun f hf => ?_, fun z hz => ?_⟩
  · let F : (Fin b → Fin R) → M := fun e => if h : StrictMono e then f (strictMonoTupleBasisVector ⟨e, h⟩) else 0
    have key : (fun γ : Fin b → π.ker => f (omegaM y b fun i => (γ i).1)) = fun γ =>
        ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), mono y e (fun i => (γ i).1) • F e := by
      funext γ
      rw [sum_sub, expand f]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [F, s.2, omegaM]
    rw [key] at hf
    have h0 := (hm M b).1 F hf
    have hb : ∀ s : StrictMonoTuple R b, f (strictMonoTupleBasisVector s) = 0 := fun s => by
      have := h0 s.1 s.2
      simpa [F, s.2] using this
    apply LinearMap.ext
    intro x
    rw [expand f x]
    simp [hb]
  · obtain ⟨F, hF⟩ := (hm M b).2 z hz
    refine ⟨linearMapOfMonomialValues F, ?_⟩
    have key : (fun γ : Fin b → π.ker => linearMapOfMonomialValues F (omegaM y b fun i => (γ i).1)) = fun γ =>
        ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), mono y e (fun i => (γ i).1) • F e := by
      funext γ
      rw [sum_sub]
      rfl
    rw [key]
    exact hF

end LerayHypothesisMonomial
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open ArithmeticGroupCohomology.LerayHirschCup (dG cupHomCochain)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LerayCupEquality
open StrictMonoExpansion
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R b : ℕ} (M : Rep.{0} Λ Q) (s : StrictMonoTuple R b)

def uCoch {q : ℕ} (z : (Fin q → Q) → M.V) : (Fin q → Q) → ((wRep Λ Q R b).V →ₗ[Λ] M.V) :=
  fun δ => LinearMap.toSpanSingleton Λ M.V (z δ) ∘ₗ LinearMap.proj s

theorem uCoch_apply {q : ℕ} (z : (Fin q → Q) → M.V) (δ : Fin q → Q) (w : StrictMonoTuple R b → Λ) :
    uCoch M s z δ w = w s • z δ := rfl

theorem uCoch_zero {q : ℕ} : uCoch M s (0 : (Fin q → Q) → M.V) = 0 := by
  funext δ; apply LinearMap.ext; intro w
  show w s • (0 : M.V) = 0
  exact smul_zero _

theorem eval_d {q : ℕ} (v : (Fin q → Q) → ((wRep Λ Q R b).V →ₗ[Λ] M.V)) (δ : Fin (q + 1) → Q) (w : StrictMonoTuple R b → Λ) :
    dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q v δ w = dG M.ρ q (fun x => v x w) δ := by
  simp [dG, Representation.linHom_apply]

theorem d_uCoch {q : ℕ} (z : (Fin q → Q) → M.V) :
    dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q (uCoch M s z) = uCoch M s (dG M.ρ q z) := by
  funext δ; apply LinearMap.ext; intro w
  rw [eval_d]
  show dG M.ρ q (fun x => w s • z x) δ = w s • dG M.ρ q z δ
  simp only [dG, smul_add, Finset.smul_sum, map_smul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem uCoch_apply_bvec_self {q : ℕ} (z : (Fin q → Q) → M.V) (δ : Fin q → Q) : uCoch M s z δ (strictMonoTupleBasisVector s) = z δ := by
  show (strictMonoTupleBasisVector (Λ := Λ) s s) • z δ = z δ
  simp [strictMonoTupleBasisVector]

def cupMonomial (π : Γ →* Q) (y : Γ → Fin R → Λ) {q : ℕ} (z : (Fin q → Q) → M.V) (γ : Fin (b + q) → Γ) : M.V :=
  mono y s.1 (fun j => γ (Fin.castAdd q j)) • M.ρ (π (headProd γ b)) (z fun i => π (γ (Fin.natAdd b i)))

theorem cupF_eq_cupMonomial (π : Γ →* Q) (y : Γ → Fin R → Λ) {q : ℕ} (z : (Fin q → Q) → M.V) :
    cupHomCochain π (wRep Λ Q R b).ρ M.ρ (omegaM y b) (uCoch M s z) = cupMonomial M s π y z := by
  funext γ
  simp only [cupHomCochain, cupMonomial]
  exact map_smul (M.ρ _) _ _

theorem leray_eq (π : Γ →* Q) (y : Γ → Fin R → Λ) {q : ℕ} (z : (Fin q → Q) → M.V) :
    (fun γ : Fin (b + q) → Γ => Representation.linHom (wRep Λ Q R b).ρ M.ρ (π (headProd γ b))
      (uCoch M s z fun i => π (γ (Fin.natAdd b i))) (omegaM y b fun j => γ (Fin.castAdd q j))) = cupMonomial M s π y z := by
  funext γ
  simp only [Representation.linHom_apply, cupMonomial]
  exact map_smul (M.ρ _) _ _

end LerayCupEquality
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open ArithmeticGroupCohomology.LerayHirschCup (dG cupHomCochain)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace MonomialCupInjective
open StrictMonoExpansion LerayCupEquality
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R b : ℕ} (M : Rep.{0} Λ Q) (s : StrictMonoTuple R b)
  (π : Γ →* Q) (y : Γ → Fin R → Λ) (hy : ∀ g h, y (g * h) = y g + y h)

theorem cob_zero {k G : Type} [CommRing k] [Group G] (A : Rep.{0} k G) (n : ℕ) :
    IsCob A n (0 : (Fin n → G) → A.V) := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0, map_zero _⟩

include hy in
theorem dG_omegaM_eq_zero : ∀ g, dG (((wRep Λ Q R b).ρ).comp π) b (omegaM y b) g = 0 := fun g =>
  congrFun (isCocycle_res_omegaM π y hy b) g

include hy in
theorem isCocycle_cupMonomial {q : ℕ} (z : (Fin q → Q) → M.V) (hz : IsCoc M q z) :
    IsCoc (Rep.res π M) (b + q) (cupMonomial M s π y z) := by
  unfold IsCoc
  funext γ
  show dG (M.ρ.comp π) (b + q) (cupMonomial M s π y z) γ = 0
  have h0 : dG M.ρ q z = 0 := hz
  rw [← cupF_eq_cupMonomial, ArithmeticGroupCohomology.LerayHirschCup.cup_d π _ _ _ (dG_omegaM_eq_zero π y hy) _ γ, d_uCoch, h0, uCoch_zero]
  simp [cupHomCochain]

include hy in
theorem cup_cob {q : ℕ} (z : (Fin q → Q) → M.V) (hz : IsCob M q z) :
    IsCob (Rep.res π M) (b + q) (cupMonomial M s π y z) := by
  cases q with
  | zero =>
    have e : z = 0 := hz
    subst e
    have e2 : cupMonomial M s π y (0 : (Fin 0 → Q) → M.V) = 0 := by funext γ; simp [cupMonomial]
    rw [e2]
    exact cob_zero _ _
  | succ q =>
    obtain ⟨v, hv⟩ := hz
    have hv' : dG M.ρ q v = z := hv
    show ∃ g, (inhomogeneousCochains.d (Rep.res π M) (b + q)).hom g = _
    refine ⟨((-1 : Λ) ^ b) • cupHomCochain π (wRep Λ Q R b).ρ M.ρ (omegaM y b) (uCoch M s v), ?_⟩
    rw [map_smul]
    funext γ
    show ((-1 : Λ) ^ b) • dG (M.ρ.comp π) (b + q) (cupHomCochain π (wRep Λ Q R b).ρ M.ρ (omegaM y b) (uCoch M s v)) γ = _
    rw [ArithmeticGroupCohomology.LerayHirschCup.cup_d π _ _ _ (dG_omegaM_eq_zero π y hy) _ γ, d_uCoch, hv', cupF_eq_cupMonomial, smul_smul, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_smul]

include hy in
theorem cup_inj (hπ : Function.Surjective π) (hm : HasMonomialCohomologyBasis Λ π.ker y) {q : ℕ} (z : (Fin q → Q) → M.V)
    (hz : IsCoc M q z) (hc : IsCob (Rep.res π M) (b + q) (cupMonomial M s π y z)) : IsCob M q z := by
  have hzU : IsCoc (Rep.of (Representation.linHom (wRep Λ Q R b).ρ M.ρ)) q (uCoch M s z) := by
    show dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q (uCoch M s z) = 0
    have h0 : dG M.ρ q z = 0 := hz
    rw [d_uCoch, h0, uCoch_zero]
  have h := ArithmeticGroupCohomology.lerayH Λ Γ Q π (fun b => wRep Λ Q R b) (fun b => omegaM y b) hπ (fun b => proj_W b)
    (fun b => isCocycle_res_omegaM π y hy b) (fun M _ _ b => LerayHypothesisMonomial.leray_hyp π y hm M b) M b q (uCoch M s z) hzU
    (by rw [leray_eq]; exact hc)
  cases q with
  | zero =>
    have h' : uCoch M s z = 0 := h
    show z = 0
    funext δ
    rw [← uCoch_apply_bvec_self M s z δ, h']
    rfl
  | succ q =>
    obtain ⟨v, hv⟩ := h
    have hv' : dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q v = uCoch M s z := hv
    refine ⟨fun x => v x (strictMonoTupleBasisVector s), ?_⟩
    funext δ
    show dG M.ρ q (fun x => v x (strictMonoTupleBasisVector s)) δ = z δ
    rw [← eval_d, hv', uCoch_apply_bvec_self]

end MonomialCupInjective
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
open AutomorphicCohomology (coefficientModule coefficientCohomology)
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CupClassExistence
open GeometricSumReduction ReductionKernelSection

variable {S T 𝒢 Γ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}

theorem nsmul_fn (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) {p k : ℕ} (m : ℕ) (F : ArithmeticGroupCohomology.Fn a (quotientByPow S p k)) (g : 𝒢) :
    ArithmeticGroupCohomology.Fn.val (a := a) (N := quotientByPow S p k) (m • F) g = m • ArithmeticGroupCohomology.Fn.val (a := a) (N := quotientByPow S p k) F g := rfl

theorem kill (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) {p k : ℕ} (F : ArithmeticGroupCohomology.Fn a (quotientByPow S p k)) : (p ^ k) • F = 0 :=
  ArithmeticGroupCohomology.Fn.ext (a := a) (N := quotientByPow S p k) fun g => by
    rw [nsmul_fn, nsmul_eq_mul, cast_zero, zero_mul]; rfl

theorem mod_smul (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) {p k : ℕ} (m : ℕ) (F : ArithmeticGroupCohomology.Fn a (quotientByPow S p k)) :
    (m : T) • F = ((m % p ^ k : ℕ) : T) • F := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  conv_lhs => rw [← Nat.div_add_mod m (p ^ k), add_nsmul, mul_nsmul', kill, zero_add]

def phi (T : Type) [CommRing T] (p k : ℕ) (c : ZMod (p ^ k)) : T := (c.val : T)

theorem via (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Via (phi T p k) (coefficientModule a (1 : Representation S Γ (quotientByPow S p k)) ι).V := by
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.one_lt⟩
  refine ⟨fun x => ?_, fun c d x => ⟨?_, ?_⟩⟩
  · show ((ZMod.val (1 : ZMod (p ^ k)) : ℕ) : T) • (x : ArithmeticGroupCohomology.Fn a (quotientByPow S p k)) = x
    rw [ZMod.val_one, Nat.cast_one, one_smul]
  · show (((c + d).val : ℕ) : T) • (x : ArithmeticGroupCohomology.Fn a (quotientByPow S p k)) = ((c.val : ℕ) : T) • x + ((d.val : ℕ) : T) • x
    rw [ZMod.val_add, ← mod_smul, Nat.cast_add, add_smul]
  · show (((c * d).val : ℕ) : T) • (x : ArithmeticGroupCohomology.Fn a (quotientByPow S p k)) = ((c.val : ℕ) : T) • ((d.val : ℕ) : T) • x
    rw [ZMod.val_mul, ← mod_smul, Nat.cast_mul, mul_smul]

variable {p k : ℕ}

theorem alpha_ex (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (hp : p.Prime) (hk : 0 < k)
    (lam : Γ →* Multiplicative (ZMod (p ^ k))) (n : ℕ) :
    ∃ α : coefficientCohomology a (1 : Representation S Γ (quotientByPow S p k)) ι n →+ coefficientCohomology a (1 : Representation S Γ (quotientByPow S p k)) ι (1 + n),
      IsCupProductAlong (MonoidHom.id Γ) (coefficientModule a (1 : Representation S Γ (quotientByPow S p k)) ι) (coefficientModule a (1 : Representation S Γ (quotientByPow S p k)) ι)
        1 n (lamCup _ p k lam) α := by
  set M := coefficientModule a (1 : Representation S Γ (quotientByPow S p k)) ι
  have hv := via a ι hp hk
  let _ : Module (ZMod (p ^ k)) M.V := CoboundaryRestrictionEndomorphism.moduleViaScalarMap (phi T p k) hv
  have hs : ∀ (c : ZMod (p ^ k)) (x : M.V), c • x = phi T p k c • x := fun _ _ => rfl
  let s : StrictMonoExpansion.StrictMonoTuple 1 1 := ⟨fun _ => 0, fun i j h => (lt_irrefl j (by rwa [Subsingleton.elim i j] at h)).elim⟩
  let y : Γ → Fin 1 → ZMod (p ^ k) := fun γ _ => Multiplicative.toAdd (lam γ)
  have hy : ∀ g h, y (g * h) = y g + y h := fun g h => funext fun _ => by simp [y]
  let C : ((Fin n → Γ) → M.V) →ₗ[T] ((Fin (1 + n) → Γ) → M.V) :=
    { toFun := fun z => LerayCupEquality.cupMonomial (Rep.of (CoboundaryRestrictionEndomorphism.repViaScalarMap (phi T p k) M hs)) s (MonoidHom.id Γ) y z
      map_add' := fun z w => by
        funext γ
        show phi T p k _ • M.ρ _ (z _ + w _) = phi T p k _ • M.ρ _ (z _) + phi T p k _ • M.ρ _ (w _)
        rw [map_add, smul_add]
      map_smul' := fun t z => by
        funext γ
        show phi T p k _ • M.ρ _ (t • z _) = t • (phi T p k _ • M.ρ _ (z _))
        rw [map_smul, smul_comm] }
  obtain ⟨α, hα, -⟩ := CocycleImageDescent.exists_desc C
    (fun z hz => (CoboundaryRestrictionEndomorphism.isCocycle_res_iff_repViaScalarMap (phi T p k) M hs (MonoidHom.id Γ) _ _).2
      (MonomialCupInjective.isCocycle_cupMonomial (Rep.of (CoboundaryRestrictionEndomorphism.repViaScalarMap (phi T p k) M hs)) s (MonoidHom.id Γ) y hy z
        ((CoboundaryRestrictionEndomorphism.isCocycle_iff_repViaScalarMap (phi T p k) M hs n z).1 hz)))
    (fun z hz => (CoboundaryRestrictionEndomorphism.cob_res (phi T p k) M hs (MonoidHom.id Γ) _ _).2
      (MonomialCupInjective.cup_cob (Rep.of (CoboundaryRestrictionEndomorphism.repViaScalarMap (phi T p k) M hs)) s (MonoidHom.id Γ) y hy z
        ((CoboundaryRestrictionEndomorphism.cob_q (phi T p k) M hs n z).1 hz)))
  refine ⟨α.toAddMonoidHom, fun z => ?_⟩
  obtain ⟨z', h1, h2⟩ := hα z
  refine ⟨z', fun γ => ?_, h2⟩
  rw [h1]
  show phi T p k (mono y s.1 (fun j => γ (Fin.castAdd n j))) • M.ρ (headProd γ 1)
      ((iCocycles M n z : (Fin n → Γ) → M.V) fun i => γ (Fin.natAdd 1 i)) = _
  simp only [lamCup, mono, Fin.prod_univ_one, phi, y, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply,
    Nat.cast_smul_eq_nsmul]
  rfl

end CupClassExistence
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
open AutomorphicCohomology (coefficientModule coefficientCohomology)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ConstantSectionSign
open GeometricSumReduction ReductionKernelSection MultiplicationReductionExact

variable {S T 𝒢 Γ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}

def cst (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (p k : ℕ) : AddSubgroup (ArithmeticGroupCohomology.Fn a (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) where
  carrier := {F | ∀ g, ∃ c : S, ArithmeticGroupCohomology.Fn.val (a := a) (N := ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) F g = AdjoinRoot.of _ c}
  zero_mem' g := ⟨0, by rw [map_zero]; rfl⟩
  add_mem' {F F'} hF hF' g := by
    obtain ⟨c, hc⟩ := hF g
    obtain ⟨c', hc'⟩ := hF' g
    exact ⟨c + c', by rw [map_add, ← hc, ← hc']; rfl⟩
  neg_mem' {F} hF g := by
    obtain ⟨c, hc⟩ := hF g
    exact ⟨-c, by rw [map_neg, ← hc]; rfl⟩

theorem sign_cst (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (p k m : ℕ) (F : ArithmeticGroupCohomology.Fn a (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) (hF : F ∈ cst a p k) :
    ((-1 : T) ^ m) • F ∈ cst a p k := by
  rcases neg_one_pow_eq_or T m with h | h <;> rw [h]
  · rw [one_smul]; exact hF
  · rw [neg_one_smul]; exact neg_mem hF

theorem fnC_liftModPow_mem_cst (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (p k : ℕ) (F : ArithmeticGroupCohomology.Fn a (quotientByPow S p k)) : fnC a (liftModPow p k) F ∈ cst a p k :=
  fun g => exists_liftModPow_eq_of p k _

variable [IsDomain S] {p k : ℕ} {lam : Γ →* Multiplicative (ZMod (p ^ k))} {ρA : Representation S Γ (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))}

theorem core (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (hp : (p : S) ≠ 0) (hρ : IsARep p k lam ρA) (n : ℕ)
    (z : cocycles (sc a ι hρ).X₃ n) :
    ∃ w : cocycles (sc a ι hρ).X₃ (n + 1),
      map (MonoidHom.id Γ) (sc a ι hρ).g (n + 1) (δ (sc_exact a ι hp hρ) n (n + 1) rfl (π _ n z)) = π _ (n + 1) w ∧
      ∀ γ g, 2 • ArithmeticGroupCohomology.Fn.val (a := a) (N := quotientByPow S p k) (iCocycles _ (n + 1) w γ) g =
        2 • ((Multiplicative.toAdd (lam (γ 0))).val •
          ArithmeticGroupCohomology.Fn.val (a := a) (N := quotientByPow S p k) (iCocycles _ n z (fun i => γ i.succ)) ((ι (γ 0))⁻¹ * g)) := by
  have hX := sc_exact a ι hp hρ
  set zc := iCocycles (sc a ι hρ).X₃ n z
  have hz : (inhomogeneousCochains (sc a ι hρ).X₃).d n (n + 1) zc = 0 := by
    rw [inhomogeneousCochains.d_def]; exact ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle (sc a ι hρ).X₃ n z
  let ys : (Fin n → Γ) → (sc a ι hρ).X₂ := fun δ' => fnC a (liftModPow p k) (zc δ')
  have hy : (cochainsMap (MonoidHom.id Γ) (sc a ι hρ).g).f n ys = zc :=
    funext fun δ' => ArithmeticGroupCohomology.Fn.ext (a := a) (N := quotientByPow S p k) fun g => reductionModPow_liftModPow p k _
  set dys := (inhomogeneousCochains (sc a ι hρ).X₂).d n (n + 1) ys
  have h0 : (cochainsMap (MonoidHom.id Γ) (sc a ι hρ).g).f (n + 1) dys = 0 := by
    have hc := congrArg (fun m => m ys) ((cochainsMap (MonoidHom.id Γ) (sc a ι hρ).g).comm n (n + 1))
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hc
    refine hc.symm.trans ?_
    show (ConcreteCategory.hom ((inhomogeneousCochains (sc a ι hρ).X₃).d n (n + 1)))
      ((ConcreteCategory.hom ((cochainsMap (MonoidHom.id Γ) (sc a ι hρ).g).f n)) ys) = 0
    rw [hy, hz]
  have hred : ∀ γ g, reductionModPow S p k (ArithmeticGroupCohomology.Fn.val (a := a) (N := ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (dys γ) g) = 0 := fun γ g => by
    have h1 := congrArg (fun E : ArithmeticGroupCohomology.Fn a (quotientByPow S p k) => ArithmeticGroupCohomology.Fn.val (a := a) (N := quotientByPow S p k) E g) (congrFun h0 γ)
    exact h1
  let xc : (Fin (n + 1) → Γ) → (sc a ι hρ).X₁ := fun γ => fnC a (divRootSubOne p k) (dys γ)
  have hx : (sc a ι hρ).f.hom ∘ xc = dys := funext fun γ => ArithmeticGroupCohomology.Fn.ext (a := a) (N := ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) fun g =>
    divRootSubOne_spec (ker_red hp _ (hred γ g))
  have hd := δ_apply hX rfl zc hz ys hy xc hx
  have hzz : cocyclesMk zc (by simpa [CochainComplex.of.d] using! hz) = z :=
    CocycleImageDescent.i_inj _ _ (iCocycles_mk _ _)
  refine ⟨cocyclesMap (MonoidHom.id Γ) (sc a ι hρ).g (n + 1) (cocyclesMkOfCompEqD hX hx), ?_, fun γ g => ?_⟩
  · rw [← hzz, hd]
    exact π_map_apply _ _ _ _
  have hi : iCocycles (sc a ι hρ).X₃ (n + 1) (cocyclesMap (MonoidHom.id Γ) (sc a ι hρ).g (n + 1)
      (cocyclesMkOfCompEqD hX hx)) = (cochainsMap (MonoidHom.id Γ) (sc a ι hρ).g).f (n + 1)
      (iCocycles (sc a ι hρ).X₁ (n + 1) (cocyclesMkOfCompEqD hX hx)) := by
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, HomologicalComplex.cyclesMap_i]
  rw [hi, iCocycles_mk]
  show 2 • reductionModPow S p k (divRootSubOne p k (ArithmeticGroupCohomology.Fn.val (a := a) (N := ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (dys γ) g)) = _
  have hv := divRootSubOne_spec (ker_red hp _ (hred γ g))
  set m := (Multiplicative.toAdd (lam (γ 0))).val
  set u := ArithmeticGroupCohomology.Fn.val (a := a) (N := quotientByPow S p k) (zc (fun i => γ i.succ)) ((ι (γ 0))⁻¹ * g)
  have hS : (∑ j : Fin (n + 1), ((-1 : T) ^ ((j : ℕ) + 1)) • ys (Fin.contractNth j (· * ·) γ)) ∈ cst a p k :=
    AddSubgroup.sum_mem _ fun j _ => sign_cst a p k _ _ (fnC_liftModPow_mem_cst a p k _)
  obtain ⟨c, hc⟩ := hS g
  obtain ⟨s, hs⟩ := exists_liftModPow_eq_of p k u
  have e1 : dys γ = (sc a ι hρ).X₂.ρ (γ 0) (ys fun i => γ i.succ) +
      ∑ j : Fin (n + 1), ((-1 : T) ^ ((j : ℕ) + 1)) • ys (Fin.contractNth j (· * ·) γ) := by
    show ConcreteCategory.hom ((inhomogeneousCochains (sc a ι hρ).X₂).d n (n + 1)) ys γ = _
    rw [inhomogeneousCochains.d_def]
    rfl
  have hdys : ArithmeticGroupCohomology.Fn.val (a := a) (N := ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (dys γ) g = rt S (p ^ k) ^ m * liftModPow p k u +
      ArithmeticGroupCohomology.Fn.val (a := a) (N := ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))
        (∑ j : Fin (n + 1), ((-1 : T) ^ ((j : ℕ) + 1)) • ys (Fin.contractNth j (· * ·) γ)) g := by
    rw [← hρ, e1]
    rfl
  have hk := key hp _ (liftModPow p k u) (c + s) m (by
    rw [hv, hdys, hc, hs, map_add]; ring)
  rw [reductionModPow_liftModPow] at hk
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  exact hk

end ConstantSectionSign
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
open AutomorphicCohomology (coefficientModule coefficientCohomology)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace DegreeShiftConnectingMap
open GeometricSumReduction ReductionKernelSection MultiplicationReductionExact ConstantSectionSign

variable {S T 𝒢 Γ : Type} [CommRing S] [IsDomain S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  {p k : ℕ} {lam : Γ →* Multiplicative (ZMod (p ^ k))} {ρA : Representation S Γ (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))}

theorem coreJ (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (hp : (p : S) ≠ 0) (hρ : IsARep p k lam ρA) (n j : ℕ)
    (hj : n + 1 = j) (z : cocycles (sc a ι hρ).X₃ n) :
    ∃ w : cocycles (sc a ι hρ).X₃ j,
      map (MonoidHom.id Γ) (sc a ι hρ).g j (δ (sc_exact a ι hp hρ) n j hj (π _ n z)) = π _ j w ∧
      ∀ (γ : Fin j → Γ) g, 2 • ArithmeticGroupCohomology.Fn.val (a := a) (N := quotientByPow S p k) (iCocycles _ j w γ) g =
        2 • ((Multiplicative.toAdd (lam (γ ⟨0, by omega⟩))).val •
          ArithmeticGroupCohomology.Fn.val (a := a) (N := quotientByPow S p k) (iCocycles _ n z (fun i => γ ⟨i.1 + 1, by omega⟩))
            ((ι (γ ⟨0, by omega⟩))⁻¹ * g)) := by
  subst hj
  obtain ⟨w, h1, h2⟩ := core a ι hp hρ n z
  exact ⟨w, h1, fun γ g => h2 γ g⟩

end DegreeShiftConnectingMap

open GeometricSumReduction ReductionKernelSection MultiplicationReductionExact ConstantSectionSign DegreeShiftConnectingMap in
theorem bock_of_intN2 (hI : IntegralDuality.InteriorConnectingNaturality) : BocksteinConnectingMap := by
  intro S T 𝒢 Γ Y _ _ _ _ _ _ _ K a ι p k lam ρA 𝒜 n hp hk hp0 hρ
  have hX := sc_exact a ι hp0 hρ
  have hj : n + 1 = 1 + n := Nat.add_comm n 1
  obtain ⟨α, hα⟩ := CupClassExistence.alpha_ex a ι hp hk lam n
  refine ⟨(δ hX n (1 + n) hj).hom, (map (MonoidHom.id Γ) (sc a ι hρ).g (1 + n)).hom, α, fun x hx => ?_, hα, fun x => ?_⟩
  · have h : ∀ j (h : n + 1 = j), (δ hX n j h).hom x ∈ IntegralDuality.InteriorCohomology 𝒜 (sc a ι hρ).X₁ j := by
      intro j h; subst h; exact hI Γ Y T 𝒜 (sc a ι hρ) hX n x hx
    exact h _ hj
  · obtain ⟨z, rfl⟩ := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj (sc a ι hρ).X₃ n x
    obtain ⟨w, hw1, hw2⟩ := coreJ a ι hp0 hρ n (1 + n) hj z
    obtain ⟨z', hz'1, hz'2⟩ := hα z
    simp only [lamCup, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, MonoidHom.id_apply] at hz'1
    have hw : (map (MonoidHom.id Γ) (sc a ι hρ).g (1 + n)).hom ((δ hX n (1 + n) hj).hom (π _ n z)) = π _ (1 + n) w := hw1
    rw [hw, hz'2, two_smul, two_smul, ← map_add, ← map_add]
    congr 1
    apply CocycleImageDescent.i_inj
    rw [map_add, map_add]
    funext γ
    refine ArithmeticGroupCohomology.Fn.ext (a := a) (N := quotientByPow S p k) fun g => ?_
    show ArithmeticGroupCohomology.Fn.val (a := a) (N := quotientByPow S p k) (iCocycles _ (1 + n) w γ) g +
        ArithmeticGroupCohomology.Fn.val (a := a) (N := quotientByPow S p k) (iCocycles _ (1 + n) w γ) g =
      ArithmeticGroupCohomology.Fn.val (a := a) (N := quotientByPow S p k) (iCocycles _ (1 + n) z' γ) g +
        ArithmeticGroupCohomology.Fn.val (a := a) (N := quotientByPow S p k) (iCocycles _ (1 + n) z' γ) g
    rw [← two_nsmul, ← two_nsmul, hw2 γ g, hz'1 γ]
    have e0 : γ (Fin.castAdd n 0) = γ ⟨0, by omega⟩ := congrArg γ (Fin.ext rfl)
    have eS : (fun i : Fin n => γ (Fin.natAdd 1 i)) = fun i => γ ⟨i.1 + 1, by omega⟩ :=
      funext fun i => congrArg γ (Fin.ext (by simp [Fin.natAdd]; omega))
    have eh : ArithmeticGroupCohomology.headProd γ 1 = γ ⟨0, by omega⟩ := by
      have h1 := ArithmeticGroupCohomology.CupProductInjectivity₂.headProd_succ γ (j := 0) (by omega)
      simp only [zero_add, ArithmeticGroupCohomology.CupProductInjectivity₂.headProd_zero, one_mul] at h1
      exact h1
    rw [e0, eS, eh]
    rfl

end WeightedShifting
end
end
section
namespace WeightedShifting
theorem cmp_proved : Cmp := cmp_holds altCoh_holds
theorem bock_holds₂ : BocksteinConnectingMap := bock_of_intN2 IntegralDuality.intN2
theorem faceKill_proved : FaceKill := faceKill_holds resSec_holds cmp_proved gKill_holds altCoh_holds
theorem interiorDegreeShifting_proved : InteriorDegreeShifting :=
  interiorDegreeShifting_holds bock_holds₂ cmp_proved resSec_holds cupInj_holds altCoh_holds IntegralDuality.intN1 IntegralDuality.intN3
end WeightedShifting
end
