import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.CupInjective
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.QuadraticCuspidal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CoefficientAnnihilator
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.ProductCochains
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CyclicQuotientRepresentation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.CochainShapiro
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.LatticeMonomialCochains
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.DimensionShiftingFiltration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.MatrixBlocks
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ScaledMultisetPolynomials
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.DoubleSumReindexing
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.NormValuationInequality
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.KernelCohomologyMonomialMap
open WeightedShifting WeightedShifting.MonomialCochainCohomologyMap WeightedShifting.StrictMonoSumBijection
variable {T Λ Γ Q : Type} [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) {R b : ℕ}
  (y : Γ → Fin R → Λ) (φ : Λ → T) (M : Rep.{0} T Q)

theorem isCoc_cE (hy : ∀ g : π.ker, ∀ h : π.ker, y ((g * h : π.ker) : Γ) = y g + y h) (hv : Via φ M.V)
    (g : {e : Fin b → Fin R // StrictMono e} → M.V) :
    ArithmeticGroupCohomology.IsCoc (Rep.res π.ker.subtype (Rep.res π M)) b (cE π y φ M g) := by
  have e1 : cE π y φ M g = ∑ e, fun γ : Fin b → π.ker => φ (mono y e.1 (fun i => (γ i : Γ))) • g e := by
    funext γ
    simp [cE, Finset.sum_apply]
  show (inhomogeneousCochains.d _ b).hom _ = 0
  rw [e1, map_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  exact MonomialCocycleProof.monoCoc T Λ π.ker (Rep.res π.ker.subtype (Rep.res π M)) R b (fun n => y n) φ e.1 (g e) hv
    (triv_ker π M) hy

def monomialCohomologyMap (hy : ∀ g : π.ker, ∀ h : π.ker, y ((g * h : π.ker) : Γ) = y g + y h) (hv : Via φ M.V) :
    ({e : Fin b → Fin R // StrictMono e} → M.V) →ₗ[T] groupCohomology (Rep.res π.ker.subtype (Rep.res π M)) b where
  toFun g := groupCohomology.π _ b (cocyclesMk (cE π y φ M g) (isCoc_cE π y φ M hy hv g))
  map_add' g₁ g₂ := by
    rw [← map_add]
    congr 1
    apply mk_eq
    rw [map_add, iCocycles_mk _ (isCoc_cE π y φ M hy hv g₁), iCocycles_mk _ (isCoc_cE π y φ M hy hv g₂)]
    funext γ
    simp [cE, Finset.sum_add_distrib, smul_add]
  map_smul' t g := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    apply mk_eq
    rw [map_smul, iCocycles_mk _ (isCoc_cE π y φ M hy hv g)]
    funext γ
    simp [cE, Finset.smul_sum, smul_comm t]

theorem phi_inj (hy : ∀ g : π.ker, ∀ h : π.ker, y ((g * h : π.ker) : Γ) = y g + y h) (hv : Via φ M.V)
    (hmb : HasMonomialCohomologyBasis Λ π.ker y) : Function.Injective (monomialCohomologyMap (b := b) π y φ M hy hv) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro g hg
  letI : Module Λ (Rep.res π.ker.subtype (Rep.res π M)).V := SameCocyclesChangeOfRing.viaMod φ hv
  have h1 : ArithmeticGroupCohomology.IsCob (Rep.res π.ker.subtype (Rep.res π M)) b (cE π y φ M g) := by
    have h0 := (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff _ b _).1 hg
    rwa [iCocycles_mk _ (isCoc_cE π y φ M hy hv g)] at h0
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

theorem phi_surj (hy : ∀ g : π.ker, ∀ h : π.ker, y ((g * h : π.ker) : Γ) = y g + y h) (hv : Via φ M.V)
    (hmb : HasMonomialCohomologyBasis Λ π.ker y) : Function.Surjective (monomialCohomologyMap (b := b) π y φ M hy hv) := by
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
    iCocycles_mk _ (isCoc_cE π y φ M hy hv _)]
  exact hf

end NonPolarizableAndCovers.J.KernelCohomologyMonomialMap
end
end
section
open CategoryTheory groupCohomology
open scoped Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.KernelCohomologyTwist
open WeightedShifting WeightedShifting.MonomialCochainCohomologyMap WeightedShifting.AlternatingMapExtension WeightedShifting.LatticeMonomialCochains
variable {T Λ Γ Q : Type} [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) {R b : ℕ}
  (y : Γ → Fin R → Λ) (A : Q →* Matrix (Fin R) (Fin R) Λ) (φ : Λ → T) (M : Rep.{0} T Q)

theorem hyk (hy : ∀ g h, y (g * h) = y g + A (π g) *ᵥ y h) :
    ∀ g : π.ker, ∀ h : π.ker, y ((g * h : π.ker) : Γ) = y g + y h := fun g h =>
  KernelCocycleTwist.y_ker_mul π y A hy g g.2 h

theorem cocycle_conj_mul_of_mem_ker (hy : ∀ g h, y (g * h) = y g + A (π g) *ᵥ y h) (γ : Γ) :
    ∀ g : π.ker, ∀ h : π.ker, y (γ⁻¹ * ((g * h : π.ker) : Γ) * γ) = y (γ⁻¹ * g * γ) + y (γ⁻¹ * h * γ) := by
  intro g h
  rw [KernelCocycleTwist.y_conj π y A hy γ _ (g * h).2, KernelCocycleTwist.y_conj π y A hy γ _ g.2, KernelCocycleTwist.y_conj π y A hy γ _ h.2,
    hyk π y A hy g h, Matrix.mulVec_add]

def extendZeroStrictMono {X : Type} [Zero X] (g : {e : Fin b → Fin R // StrictMono e} → X) (E : Fin b → Fin R) : X :=
  if h : StrictMono E then g ⟨E, h⟩ else 0

theorem sum_inc {X : Type} [AddCommMonoid X] (F : (Fin b → Fin R) → X) :
    ∑ E ∈ strictMonoTuples b R, F E = ∑ e : {e : Fin b → Fin R // StrictMono e}, F e.1 := by
  rw [Finset.sum_subtype (strictMonoTuples b R) (p := fun e : Fin b → Fin R => StrictMono e) (fun e => by simp [strictMonoTuples])]

def twG (γ : Γ) (g : {e : Fin b → Fin R // StrictMono e} → M.V) :
    {e : Fin b → Fin R // StrictMono e} → M.V :=
  fun e' => ∑ e, φ ((A (π γ)⁻¹).submatrix e.1 e'.1).det • M.ρ (π γ) (g e)

theorem cohom (hy : ∀ g h, y (g * h) = y g + A (π g) *ᵥ y h) (hlat : ∃ N₀ ≤ π.ker, ArithmeticGroupCohomology.IsLatticeSubgroup Λ N₀ y)
    (hmb : HasMonomialCohomologyBasis Λ π.ker y) (hv : Via φ M.V) (γ : Γ) (g : {e : Fin b → Fin R // StrictMono e} → M.V) :
    ArithmeticGroupCohomology.IsCob (Rep.res π.ker.subtype (Rep.res π M)) b
      (cE π (fun n => y (γ⁻¹ * n * γ)) φ M (fun e => M.ρ (π γ) (g e)) - cE π y φ M (twG π A φ M γ g)) := by
  let _ : Module Λ (Rep.res π.ker.subtype (Rep.res π M)).V := SameCocyclesChangeOfRing.viaMod φ hv
  rw [← SameCocyclesChangeOfRing.cob_same (Λ := Λ) _ (triv_ker π M)]
  have hz := (SameCocyclesChangeOfRing.isCocycle_trivial_iff_of_trivial_action (Λ := Λ) _ (triv_ker π M) b _).2
    (KernelCohomologyMonomialMap.isCoc_cE π (fun n => y (γ⁻¹ * n * γ)) φ M (cocycle_conj_mul_of_mem_ker π y A hy γ) hv (fun e => M.ρ (π γ) (g e)))
  have hw : ∀ m : Fin b → π.ker, cE π (fun n => y (γ⁻¹ * n * γ)) φ M (fun e => M.ρ (π γ) (g e)) m =
      cf π.ker (fun x => A (π γ)⁻¹ *ᵥ y x) (extendZeroStrictMono (fun e => M.ρ (π γ) (g e))) m := by
    intro m
    unfold cf
    rw [StrictMonoSumBijection.sum_strict π (fun x => A (π γ)⁻¹ *ᵥ y x) φ M hv _ m]
    unfold cE
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [extendZeroStrictMono, dif_pos e.2]
    congr 2
    unfold mono
    refine Finset.prod_congr rfl fun j _ => ?_
    show y (γ⁻¹ * (m j : Γ) * γ) (e.1 j) = (A (π γ)⁻¹ *ᵥ y (m j : Γ)) (e.1 j)
    rw [KernelCocycleTwist.y_conj π y A hy γ _ (m j).2]
  have h1 := CohomologyClassDetection.detect π.ker y hlat hmb _ hz (KernelCocycleTwist.twC (A (π γ)⁻¹) (extendZeroStrictMono (fun e => M.ρ (π γ) (g e))))
    (fun n => by
      simp_rw [hw]
      rw [alternating_sum_monomialCochain, KernelCocycleTwist.altF_mulVec_eq_altF_twC])
  convert h1 using 2
  funext m
  unfold cf
  rw [StrictMonoSumBijection.sum_strict π y φ M hv _ m]
  congr 1
  funext e'
  unfold twG KernelCocycleTwist.twC
  rw [sum_inc]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [extendZeroStrictMono, dif_pos e.2]
  rfl

end NonPolarizableAndCovers.J.KernelCohomologyTwist
end
end
section
open CategoryTheory groupCohomology
open scoped Classical Matrix
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonPolarizableAndCovers.J.KernelCohomologyIdentification
open WeightedShifting WeightedShifting.MonomialCochainCohomologyMap KernelCohomologyTwist
variable {T Λ Γ Q : Type} [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) {R b : ℕ}
  (y : Γ → Fin R → Λ) (A : Q →* Matrix (Fin R) (Fin R) Λ) (φ : Λ → T) (M : Rep.{0} T Q)

theorem identX (hy : ∀ g h, y (g * h) = y g + A (π g) *ᵥ y h) (hlat : ∃ N₀ ≤ π.ker, ArithmeticGroupCohomology.IsLatticeSubgroup Λ N₀ y)
    (hmb : HasMonomialCohomologyBasis Λ π.ker y) (hv : Via φ M.V) (B : Rep.{0} T (Γ ⧸ π.ker))
    (e : B.V ≃ₗ[T] groupCohomology (Rep.res π.ker.subtype (Rep.res π M)) b)
    (hB : ArithmeticGroupCohomology.IsConjugationCohomology π.ker (Rep.res π M) b B e) :
    ∃ L : B.V ≃ₗ[T] ({e : Fin b → Fin R // StrictMono e} → M.V),
      ∀ (γ : Γ) v, L (B.ρ (γ : Γ ⧸ π.ker) v) = twG π A φ M γ (L v) := by
  let Φ := LinearEquiv.ofBijective (KernelCohomologyMonomialMap.monomialCohomologyMap (b := b) π y φ M (hyk π y A hy) hv)
    ⟨KernelCohomologyMonomialMap.phi_inj π y φ M (hyk π y A hy) hv hmb, KernelCohomologyMonomialMap.phi_surj π y φ M (hyk π y A hy) hv hmb⟩
  refine ⟨e.trans Φ.symm, fun γ v => ?_⟩
  let g := Φ.symm (e v)
  have hv' : v = e.symm (Φ g) := by
    show v = e.symm (Φ (Φ.symm (e v)))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  let g₁ : {e : Fin b → Fin R // StrictMono e} → M.V := fun e => M.ρ (π γ) (g e)
  have hc₁ := KernelCohomologyMonomialMap.isCoc_cE π (fun n => y (γ⁻¹ * n * γ)) φ M (cocycle_conj_mul_of_mem_ker π y A hy γ) hv g₁
  have key : B.ρ (γ : Γ ⧸ π.ker) v = e.symm (Φ (twG π A φ M γ g)) := by
    rw [hv']
    have h1 := hB.conj γ (cocyclesMk (cE π y φ M g) (KernelCohomologyMonomialMap.isCoc_cE π y φ M (hyk π y A hy) hv g))
      (cocyclesMk _ hc₁) fun x => by
        rw [iCocycles_mk _ hc₁, iCocycles_mk _ (KernelCohomologyMonomialMap.isCoc_cE π y φ M (hyk π y A hy) hv g)]
        show (∑ e, φ (mono (fun n => y (γ⁻¹ * n * γ)) e.1 (fun i => (x i : Γ))) • M.ρ (π γ) (g e)) =
          M.ρ (π γ) (∑ e, φ (mono y e.1 (fun i => ((MulAut.conjNormal γ⁻¹ (x i) : π.ker) : Γ))) • g e)
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [map_smul]
        simp only [mono, MulAut.conjNormal_apply, inv_inv]
    refine h1.trans (congrArg e.symm ?_)
    show groupCohomology.π _ b (cocyclesMk _ hc₁) = groupCohomology.π _ b (cocyclesMk _ _)
    rw [← sub_eq_zero, ← map_sub, ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff, map_sub, iCocycles_mk _ hc₁, iCocycles_mk]
    exact cohom π y A φ M hy hlat hmb hv γ g
  show Φ.symm (e (B.ρ (γ : Γ ⧸ π.ker) v)) = twG π A φ M γ (Φ.symm (e v))
  rw [key, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

end NonPolarizableAndCovers.J.KernelCohomologyIdentification
end
end
section
open CategoryTheory groupCohomology
open scoped Classical Matrix
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonPolarizableAndCovers.J.KernelCohomologyRepresentation
open WeightedShifting KernelCohomologyTwist KernelCohomologyIdentification ArithmeticGroupCohomology.HochschildSerrePairMaps
variable {T Λ Γ Q : Type} [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) {R b : ℕ}

def transportedQuotientRep (hs : Function.Surjective π) (B : Rep.{0} T (Γ ⧸ π.ker)) {X : Type} [AddCommGroup X] [Module T X]
    (L : B.V ≃ₗ[T] X) : Representation T Q X where
  toFun q := L.toLinearMap ∘ₗ B.ρ ((QuotientGroup.quotientKerEquivOfSurjective π hs).symm q) ∘ₗ L.symm.toLinearMap
  map_one' := by ext x; simp
  map_mul' q r := by ext x; simp

theorem transportedQuotientRep_apply_pi (hs : Function.Surjective π) (B : Rep.{0} T (Γ ⧸ π.ker)) {X : Type} [AddCommGroup X] [Module T X]
    (L : B.V ≃ₗ[T] X) (γ : Γ) (x : X) : transportedQuotientRep π hs B L (π γ) x = L (B.ρ (γ : Γ ⧸ π.ker) (L.symm x)) := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective π hs).symm (π γ) = (γ : Γ ⧸ π.ker) := by
    rw [MulEquiv.symm_apply_eq]; rfl
  show L (B.ρ _ (L.symm x)) = _
  rw [h]

theorem transportedQuotientRep_quotient (hs : Function.Surjective π) (B : Rep.{0} T (Γ ⧸ π.ker)) {X : Type} [AddCommGroup X] [Module T X]
    (L : B.V ≃ₗ[T] X) (g : Γ ⧸ π.ker) (v : B.V) :
    L (B.ρ g v) = transportedQuotientRep π hs B L (QuotientGroup.quotientKerEquivOfSurjective π hs g) (L v) := by
  show _ = L (B.ρ _ (L.symm (L v)))
  simp

theorem gKillX (y : Γ → Fin R → Λ) (A : Q →* Matrix (Fin R) (Fin R) Λ) (φ : Λ → T) (M : Rep.{0} T Q)
    (hs : Function.Surjective π) (hy : ∀ g h, y (g * h) = y g + A (π g) *ᵥ y h)
    (hlat : ∃ N₀ ≤ π.ker, ArithmeticGroupCohomology.IsLatticeSubgroup Λ N₀ y) (hmb : HasMonomialCohomologyBasis Λ π.ker y) (hv : Via φ M.V) (I : Ideal T) (n : ℕ)
    (hk : ∀ b ≤ n, ∀ ρ' : Representation T Q ({e : Fin b → Fin R // StrictMono e} → M.V),
      (∀ q f e', ρ' q f e' = ∑ e, φ ((A q⁻¹).submatrix e.1 e'.1).det • M.ρ q (f e)) →
        ∀ j ≤ n, Kills I (groupCohomology (Rep.of ρ') j)) :
    Kills (I ^ (n + 1)) (groupCohomology (Rep.res π M) n) := by
  have hq : ∀ b ≤ n, Kills I (groupCohomology (cohomologyQuotientRep π.ker (Rep.res π M) b) (n - b)) := by
    intro b hb
    obtain ⟨L, hL⟩ := identX π y A φ M hy hlat hmb hv (cohomologyQuotientRep π.ker (Rep.res π M) b) (LinearEquiv.refl T _)
      (cohomologyQuotientRep_isConjugationCohomology π.ker (Rep.res π M) b)
    have hform : ∀ q f e', transportedQuotientRep π hs _ L q f e' =
        ∑ e, φ ((A q⁻¹).submatrix e.1 e'.1).det • M.ρ q (f e) := by
      intro q f e'
      obtain ⟨γ, rfl⟩ := hs q
      rw [transportedQuotientRep_apply_pi, hL, LinearEquiv.apply_symm_apply]
      rfl
    refine ProductKillingPullback.finitePowerAlongGroupIso_holds T (Γ ⧸ π.ker) Q Unit (QuotientGroup.quotientKerEquivOfSurjective π hs) _
      (Rep.of (transportedQuotientRep π hs _ L)) (L.trans (LinearEquiv.funUnique Unit T _).symm) I (n - b) ?_
      (hk b hb _ hform (n - b) (by omega))
    intro g v e'
    exact transportedQuotientRep_quotient π hs _ L g v
  intro t ht x
  rw [pow_succ] at ht
  refine Submodule.mul_induction_on (C := fun t => t • x = 0) ht (fun r hr s hs' => ?_) (fun u v hu hv => ?_)
  · obtain ⟨a, ha⟩ := IdealAnnihilatesCohomology.step π.ker I n (Rep.res π M) (fun b c e u hu z => by
      obtain rfl : c = n - (b + 1) := by omega
      exact hq (b + 1) (by omega) u hu z) r hr x
    have h0 : s • a = 0 := by
      have h1 := hq 0 (Nat.zero_le _)
      rw [Nat.sub_zero] at h1
      exact h1 s hs' a
    rw [mul_comm, mul_smul, ← ha, ← map_smul, h0, map_zero]
  · rw [add_smul, hu, hv, add_zero]

end NonPolarizableAndCovers.J.KernelCohomologyRepresentation
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.InducedFunctionEvaluation
open WeightedShifting WeightedShifting.CoefficientMapCochains
variable {S T 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] {L : ArithmeticGroupCohomology.Level S 𝒢}
  (a : L.Act T) {N : Type} [AddCommGroup N] [Module S N]

def evAt (x : 𝒢) : ArithmeticGroupCohomology.Fn a N →+ N where
  toFun f := f.val x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem val_sum {X : Type} (s : Finset X) (F : X → ArithmeticGroupCohomology.Fn a N) (x : 𝒢) :
    (∑ e ∈ s, F e).val x = ∑ e ∈ s, (F e).val x :=
  map_sum (evAt a x) F s

theorem val_alg (s : S) (f : ArithmeticGroupCohomology.Fn a N) (x : 𝒢) : (algebraMap S T s • f).val x = s • f.val x := by
  rw [algebraMap_smul T s f]
  rfl

def evE (X : Type) : ArithmeticGroupCohomology.Fn a (X → N) ≃ₗ[T] (X → ArithmeticGroupCohomology.Fn a N) :=
  { toLinearMap := LinearMap.pi fun x => inducedCoeffMap₂ a (LinearMap.proj (R := S) (φ := fun _ : X => N) x)
    invFun := pack a
    left_inv := fun _ => ArithmeticGroupCohomology.Fn.ext fun _ => rfl
    right_inv := fun _ => funext fun _ => ArithmeticGroupCohomology.Fn.ext fun _ => rfl }

theorem evE_symm_val (X : Type) (c : X → ArithmeticGroupCohomology.Fn a N) (g : 𝒢) (x : X) : ((evE a X).symm c).val g x = (c x).val g := rfl

end NonPolarizableAndCovers.J.InducedFunctionEvaluation
end
end
section
open CategoryTheory groupCohomology
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonPolarizableAndCovers.J

theorem faceVanishingWithCoefficients_holds : FaceVanishingWithCoefficients := by
  intro S T Λ ΓP ΓM 𝔊 𝔓 𝔐 N _ _ _ _ _ _ _ _ _ _ _ π ιP ιM j pr K a o aM p k R y A φ ρ I n hp hpk hφ hj hK ho hoM
    hy hPar hkill
  obtain ⟨a', ha', hres⟩ := WeightedShifting.resSec_holds S T ΓP 𝔊 𝔓 K a j ιP o hj ho
  obtain ⟨r, e, -, -, -, hbij⟩ := hres N (ρ.comp π)
  have hiso : IsIso r := WeightedShifting.AnnihilationUnderIso.isIso_rep r (hbij hK)
  obtain ⟨u, -, hE⟩ := WeightedShifting.cmp_holds WeightedShifting.altCoh_holds S T Λ ΓP ΓM 𝔓 𝔐 N ιP ιM π pr (K.comap j) p k R y φ a' aM ρ hp hpk
    hφ hPar (by rw [ha']; exact hoM)
  obtain ⟨E, -⟩ := hE n
  have hmon : WeightedShifting.HasMonomialCohomologyBasis Λ π.ker y := WeightedShifting.altCoh_holds ΓP Λ p k R π.ker y hp hpk hPar.hasLatticeOfIndexPrimeTo₂
  obtain ⟨N₀, hle, hL, -⟩ := hPar.hasLatticeOfIndexPrimeTo₂.2.2
  have hlat : ∃ N₀ ≤ π.ker, ArithmeticGroupCohomology.IsLatticeSubgroup Λ N₀ y := ⟨N₀, hle, hL⟩
  have hs := hPar.surj.1
  have hk : ∀ b ≤ n, ∀ ρb : Representation T ΓM ({e : Fin b → Fin R // StrictMono e} → ArithmeticGroupCohomology.Fn aM N),
      (∀ q f e', ρb q f e' = ∑ e, algebraMap S T (φ ((A q⁻¹).submatrix e.1 e'.1).det) • (AutomorphicCohomology.coefficientModule aM ρ ιM).ρ q (f e)) →
        ∀ i ≤ n, WeightedShifting.Kills I (groupCohomology (Rep.of ρb) i) := by
    intro b hb ρb hform i hi
    obtain ⟨L₀, hL₀⟩ := KernelCohomologyIdentification.identX π y A φ (Rep.of ρ) hy hlat hmon hφ
      (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep π.ker (Rep.res π (Rep.of ρ)) b) (LinearEquiv.refl S _)
      (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep_isConjugationCohomology π.ker (Rep.res π (Rep.of ρ)) b)
    let ρ' : Representation S ΓM (Inc b R → N) := KernelCohomologyRepresentation.transportedQuotientRep π hs _ L₀
    have hform' : ∀ q f e', ρ' q f e' = ∑ e : Inc b R, φ ((A q⁻¹).submatrix e.1 e'.1).det • ρ q (f e) := by
      intro q f e'
      obtain ⟨γ, rfl⟩ := hs q
      show KernelCohomologyRepresentation.transportedQuotientRep π hs _ L₀ (π γ) f e' = _
      rw [KernelCohomologyRepresentation.transportedQuotientRep_apply_pi, hL₀, LinearEquiv.apply_symm_apply]
      rfl
    have hK' := hkill b hb ρ' hform' i hi
    refine WeightedShifting.ProductKillingPullback.finitePowerAlongGroupIso_holds T ΓM ΓM Unit (MulEquiv.refl ΓM) (Rep.of ρb) (AutomorphicCohomology.coefficientModule aM ρ' ιM)
      ((InducedFunctionEvaluation.evE aM _).symm.trans (LinearEquiv.funUnique Unit T _).symm) I i ?_ hK'
    intro g v _
    show (InducedFunctionEvaluation.evE aM _).symm (ρb g v) = AutomorphicCohomology.coefficientRepresentation aM ρ' ιM g ((InducedFunctionEvaluation.evE aM _).symm v)
    refine ArithmeticGroupCohomology.Fn.ext fun x => funext fun e' => ?_
    rw [InducedFunctionEvaluation.evE_symm_val, hform, InducedFunctionEvaluation.val_sum]
    show _ = ρ' g (((InducedFunctionEvaluation.evE aM _).symm v).val ((ιM g)⁻¹ * x)) e'
    rw [hform']
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [InducedFunctionEvaluation.val_alg]
    rfl
  have hG := KernelCohomologyRepresentation.gKillX π y A (fun c => algebraMap S T (φ c)) (AutomorphicCohomology.coefficientModule aM ρ ιM) hs hy hlat hmon
    (WeightedShifting.AnnihilationUnderIso.via_fn aM φ hφ) I n hk
  have h1 := WeightedShifting.AnnihilationUnderIso.kills_of_equiv E _ hG
  exact WeightedShifting.AnnihilationUnderIso.kills_of_iso ((groupCohomology.functor T ΓP n).map r) _ h1

end NonPolarizableAndCovers.J
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonPolarizableAndCovers.J.ProductGroupFactorAnnihilation
open WeightedShifting.AnnihilationTranslation
open WeightedShifting (Kills)
variable {S T₁ T 𝒢 𝒬 Γ Qg N J : Type} [CommRing S] [CommRing T₁] [Algebra S T₁] [CommRing T] [Algebra S T]
  [Group 𝒢] [Group 𝒬] [Group Γ] [Group Qg] [AddCommGroup N] [Module S N]
  {K : Subgroup 𝒢} {KP : Subgroup 𝒬} {j : 𝒢 →* 𝒬}
  {b : (Level.triv S KP).Act T} {a : (Level.triv S K).Act T₁}

def cutOne (hK : ∀ k ∈ K, j k ∈ KP) (q : 𝒬) (hq : ∀ h, j h * q = q * j h) : Fn b N →+ Fn a N :=
  AddMonoidHom.mk' (fun f => ⟨fun g => f.val (j g * q), triv_mem.2 fun k hk g => by
    show f.val (j (g * k) * q) = f.val (j g * q)
    rw [map_mul, mul_assoc, hq, ← mul_assoc]
    exact triv_mem.1 f.2 _ (hK k hk) _⟩) (fun f f' => rfl)

theorem kill_rho (K : Subgroup 𝒢) (KP : Subgroup 𝒬) (j : 𝒢 →* 𝒬) (ι : Γ →* 𝒢) (ιP : Qg →* 𝒬) (e : Γ →* Qg)
    (b : (Level.triv S KP).Act T) (a : (Level.triv S K).Act T₁) (f₁ : T₁ →+* T) (ρ : Representation S Qg N) (q : J → 𝒬)
    (he : Function.Injective e) (hι : ∀ γ, ιP (e γ) = j (ι γ))
    (hq : ∀ i h, j h * q i = q i * j h) (hK : ∀ k ∈ K, j k ∈ KP)
    (hbij : ∀ F : 𝒢 → J → N, F ∈ (Level.triv S K).sub (J → N) →
      ∃! f : 𝒬 → N, f ∈ (Level.triv S KP).sub N ∧ ∀ g i, f (j g * q i) = F g i)
    (ha : ∀ t, b.op (f₁ t) - MonoidAlgebra.mapDomain j (a.op t) ∈ (Level.triv S KP).ideal)
    (k : ℕ) (I : Ideal T₁) (hk : Kills I (coefficientCohomology a (ρ.comp e) ι k)) :
    Kills (I.map f₁) (groupCohomology (Rep.res e.range.subtype (coefficientModule b ρ ιP)) k) := by
  refine kills_map f₁ I _ fun t ht y => ?_
  refine AutomorphicCohomology.CocycleAdditiveEquivalence.kill_family (Rep.res e.range.subtype (coefficientModule b ρ ιP))
    (coefficientModule a (ρ.comp e) ι) (MonoidHom.ofInjective he)
    (fun i : J => cutOne (b := b) (a := a) hK (q i) (hq i)) ?_ ?_ t (f₁ t) ?_ k (hk t ht) y
  · intro i g (f : Fn b N)
    refine Subtype.ext (funext fun y => ?_)
    show ρ (e g) (f.val ((ιP (e g))⁻¹ * (j y * q i))) = ρ (e g) (f.val (j ((ι g)⁻¹ * y) * q i))
    rw [hι, map_mul, map_inv, mul_assoc]
  · constructor
    · intro (f : Fn b N) (f' : Fn b N) h
      have hv : ∀ g i, f.val (j g * q i) = f'.val (j g * q i) := fun g i =>
        congrArg (fun u : Fn a N => u.val g) (congrFun h i)
      obtain ⟨u, -, hu⟩ := hbij (fun g i => f.val (j g * q i))
        (triv_mem.2 fun k hk g => funext fun i => triv_mem.1 (cutOne (b := b) (a := a) hK (q i) (hq i) f).2 k hk g)
      have h1 := hu f.val ⟨f.2, fun _ _ => rfl⟩
      have h2 := hu f'.val ⟨f'.2, fun g i => (hv g i).symm⟩
      exact Subtype.ext (h1.trans h2.symm)
    · intro (F : J → Fn a N)
      obtain ⟨u, ⟨hu, hu'⟩, -⟩ := hbij (fun g i => (F i).val g)
        (triv_mem.2 fun k hk g => funext fun i => triv_mem.1 (F i).2 k hk g)
      exact ⟨⟨u, hu⟩, funext fun i => Subtype.ext (funext fun g => hu' g i)⟩
  · intro i (f : Fn b N)
    refine Subtype.ext (funext fun g => ?_)
    show transl N (b.op (f₁ t)) f.val (j g * q i) = transl N (a.op t) (fun y => f.val (j y * q i)) g
    have h1 : transl N (b.op (f₁ t)) f.val = transl N (MonoidAlgebra.mapDomain j (a.op t)) f.val :=
      Level.Act.congr N (ha t) f.2
    rw [h1, transl_map (q i) (hq i)]

end NonPolarizableAndCovers.J.ProductGroupFactorAnnihilation
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonPolarizableAndCovers.J
open WeightedShifting.AnnihilationTranslation
open WeightedShifting (Kills)

namespace ScaledIdealAnnihilation
open AutomorphyLiftingStatement (Ol)
open Matrix
variable {p : ℕ} [Fact p.Prime]

def matL {α β : Type} [Fintype β] [DecidableEq β] (k : ℕ) (A : Matrix α β (Ol p)) : (β → WeightedShifting.Ok p k) →ₗ[Ol p] (α → WeightedShifting.Ok p k) :=
  (Matrix.mulVecLin (A.map (algebraMap (Ol p) (WeightedShifting.Ok p k)))).restrictScalars (Ol p)

theorem matL_apply {α β : Type} [Fintype β] [DecidableEq β] (k : ℕ) (A : Matrix α β (Ol p)) (v : β → WeightedShifting.Ok p k) :
    matL k A v = A.map (algebraMap (Ol p) (WeightedShifting.Ok p k)) *ᵥ v := rfl

theorem kill_span {T H : Type} [CommRing T] [AddCommGroup H] [Module T H] (q : T) (I : Ideal T)
    (h : ∀ t ∈ I, ∀ z : H, (q * t) • z = 0) : Kills (Ideal.span {q} * I) H := by
  intro u hu z
  refine Submodule.mul_induction_on (C := fun u => u • z = 0) hu ?_ ?_
  · intro s hs t ht
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    rw [mul_assoc, mul_smul, h t ht, smul_zero]
  · intro u v hu hv
    rw [add_smul, hu, hv, add_zero]

theorem scal_mulVec {δ : Type} [Fintype δ] [DecidableEq δ] (k c : ℕ) (v : δ → WeightedShifting.Ok p k) :
    (((p : Ol p) ^ c • (1 : Matrix δ δ (Ol p))).map (algebraMap (Ol p) (WeightedShifting.Ok p k))) *ᵥ v = ((p : Ol p) ^ c) • v := by
  funext i
  show ∑ j, algebraMap (Ol p) (WeightedShifting.Ok p k) (((p : Ol p) ^ c • (1 : Matrix δ δ (Ol p))) i j) * v j = ((p : Ol p) ^ c • v) i
  rw [Finset.sum_eq_single i]
  · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Pi.smul_apply, Algebra.smul_def]
  · intro j _ hj
    rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hj), smul_zero, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h
end ScaledIdealAnnihilation

theorem productAnnihilationWithCoefficients_holds : ProductAnnihilationWithCoefficients := by
  intro S T₁ T₂ T 𝒢₁ 𝒢₂ Γ₁ Γ₂ N _ _ _ _ _ _ _ _ _ _ _ _ _ K₁ K₂ ι₁ ι₂ a₁ a₂ b f₁ f₂ I₁ I₂ ρ n h₁ h₂ hk₁ hk₂
  have e1 : Kills ((I₁.map f₁) ^ (n + 1)) (coefficientCohomology b ρ (ι₁.prodMap ι₂) n) := by
    have := WeightedShifting.ProductFactorNormal.normal_inl (Γ := Γ₁) (Γ' := Γ₂)
    exact WeightedShifting.nilI_holds T (Γ₁ × Γ₂) (MonoidHom.inl Γ₁ Γ₂).range _ (I₁.map f₁) n fun j hj =>
      ProductGroupFactorAnnihilation.kill_rho K₁ (K₁.prod K₂) (MonoidHom.inl 𝒢₁ 𝒢₂) ι₁ (ι₁.prodMap ι₂) (MonoidHom.inl Γ₁ Γ₂) b a₁ f₁ ρ
        (fun i : 𝒢₂ ⧸ K₂ => ((1 : 𝒢₁), i.out)) (fun x y h => congrArg Prod.fst h) (fun γ => by simp)
        (fun i h => by simp) (fun k hk => ⟨hk, K₂.one_mem⟩)
        (fun F hF => WeightedShifting.ProductFactorNormal.glue_inl K₁ K₂ F hF) h₁ j I₁ (hk₁ j hj)
  have e2 : Kills ((I₂.map f₂) ^ (n + 1)) (coefficientCohomology b ρ (ι₁.prodMap ι₂) n) := by
    have := WeightedShifting.ProductFactorNormal.normal_inr (Γ := Γ₁) (Γ' := Γ₂)
    exact WeightedShifting.nilI_holds T (Γ₁ × Γ₂) (MonoidHom.inr Γ₁ Γ₂).range _ (I₂.map f₂) n fun j hj =>
      ProductGroupFactorAnnihilation.kill_rho K₂ (K₁.prod K₂) (MonoidHom.inr 𝒢₁ 𝒢₂) ι₂ (ι₁.prodMap ι₂) (MonoidHom.inr Γ₁ Γ₂) b a₂ f₂ ρ
        (fun i : 𝒢₁ ⧸ K₁ => (i.out, (1 : 𝒢₂))) (fun x y h => congrArg Prod.snd h) (fun γ => by simp)
        (fun i h => by simp) (fun k hk => ⟨K₁.one_mem, hk⟩)
        (fun F hF => WeightedShifting.ProductFactorNormal.glue_inr K₁ K₂ F hF) h₂ j I₂ (hk₂ j hj)
  have hle : (I₁.map f₁ ⊔ I₂.map f₂) ^ (2 * n + 2) ≤ (I₁.map f₁) ^ (n + 1) ⊔ (I₂.map f₂) ^ (n + 1) := by
    rw [show 2 * n + 2 = (n + 1) + (n + 1) by ring]
    exact Ideal.sup_pow_add_le_pow_sup_pow
  exact kills_mono _ hle (kills_sup _ _ _ e1 e2)

theorem coefficientDevissage_holds : CoefficientDevissage := by
  intro p _ T 𝒢 Γ δ _ _ _ _ _ _ L a ι W I k n
  refine ⟨fun J _ ε _ _ V X Y c hXW hsum hk => ?_, fun V β hβ hV => BlockDevissageAnnihilation.kills_pow_card_succ_cohW a ι W V β hβ I k n hV⟩
  refine ScaledIdealAnnihilation.kill_span _ I fun t ht z => ?_
  have h := SplitAnnihilationAdditivity.kill_split a ι (mRep p k W) (fun i => mRep p k (V i)) (fun i => ScaledIdealAnnihilation.matL k (X i))
    (fun i => ScaledIdealAnnihilation.matL k (Y i)) ?_ ?_ ((p : AutomorphyLiftingStatement.Ol p) ^ c) ?_ I n hk t ht z
  · rwa [map_pow, map_natCast] at h
  · intro i γ v
    rw [BlockTriangularLevelVanishing.flaggedMatrixRep_apply, BlockTriangularLevelVanishing.flaggedMatrixRep_apply, ScaledIdealAnnihilation.matL_apply, ScaledIdealAnnihilation.matL_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, (hXW i γ).1]
  · intro i γ v
    rw [BlockTriangularLevelVanishing.flaggedMatrixRep_apply, BlockTriangularLevelVanishing.flaggedMatrixRep_apply, ScaledIdealAnnihilation.matL_apply, ScaledIdealAnnihilation.matL_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, (hXW i γ).2]
  · intro v
    simp only [ScaledIdealAnnihilation.matL_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul]
    rw [← Matrix.sum_mulVec]
    have hm : ∑ i, (Y i * X i).map (algebraMap (AutomorphyLiftingStatement.Ol p) (WeightedShifting.Ok p k)) =
        (∑ i, Y i * X i).map (algebraMap (AutomorphyLiftingStatement.Ol p) (WeightedShifting.Ok p k)) :=
      (map_sum (RingHom.mapMatrix (algebraMap (AutomorphyLiftingStatement.Ol p) (WeightedShifting.Ok p k))) (fun i => Y i * X i) Finset.univ).symm
    rw [hm, hsum, ScaledIdealAnnihilation.scal_mulVec]

end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (hyperspecialAwayLevel)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ParabolicBlockLatticeData
abbrev FaceGroup {F : Fld} [NumberField F] [IsCMField F] (b c : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (a : Pl F) (o : Pl F → Fin (b + c) → ℕ)
    (σ : Finset ℕ) : Subgroup (GLq F (b + c)) :=
  lev (b + c) S m a o ⊓ AutomorphicCohomology.standardParabolic F (b + c) (insert b (σ.image (b + ·)))
abbrev ParabolicLeviQuotient {F : Fld} [NumberField F] [IsCMField F] (b c : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (a : Pl F) (o : Pl F → Fin (b + c) → ℕ)
    (σ : Finset ℕ) : Type := ↥(lev b S m a (firstBlockOrders o)) × ↥(lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ)
def UpperRightBlockLevel {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) {b c : ℕ} (a : Pl F) (o : Pl F → Fin (b + c) → ℕ) (m : Pl F → ℕ)
    (X : Matrix (Fin b) (Fin c) F) : Prop :=
  ∀ i j, (∀ w ∈ UnitaryTraceFormula.ovP F p, WeightedShifting.UnipotentCoordinateStatements.Sm w (m w) (X i j)) ∧
    ∀ w, (w = a ∨ w = cP a) → o w (Fin.natAdd b j) < o w (Fin.castAdd c i) → WeightedShifting.UnipotentCoordinateStatements.Sm w 1 (X i j)
def L0 {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) {b c : ℕ} (a : Pl F) (o : Pl F → Fin (b + c) → ℕ) (m : Pl F → ℕ)
    (X : Matrix (Fin b) (Fin c) F) : Prop :=
  (∀ i j w, WeightedShifting.UnipotentCoordinateStatements.Sm w 0 (X i j)) ∧ UpperRightBlockLevel p a o m X
abbrev ParabolicLevel {F : Fld} [NumberField F] (p : ℕ) [Fact p.Prime] (b c : ℕ) (S : Finset (Pl F)) :
    Subgroup (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b) :=
  (hyperspecialAwayLevel p (b + c) S).K.comap (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b).subtype
def FaceGroupLeviProjection : Prop := ForallPlaceData fun F _ _ p _ ι S a => ∀ (b c : ℕ) (o : Pl F → Fin (b + c) → ℕ) (m : Pl F → ℕ) (σ : Finset ℕ),
  0 < b → 0 < c →
  (∃ π : ↥(FaceGroup b c S m a o σ) →* ParabolicLeviQuotient b c S m a o σ, (∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1) ∧ Function.Surjective π) ∧
  (∀ γ ∈ FaceGroup b c S m a o σ, ∀ x₂ : GLq F c, (x₂.val = fun i j => γ.val (Fin.natAdd b i) (Fin.natAdd b j)) →
    UpperRightBlockLevel p a o m (AutomorphicCohomology.BlockMatrixDecomposition.tr γ.val * (x₂⁻¹).val)) ∧
  ∀ x₁ ∈ lev b S m a (firstBlockOrders o), ∀ x₂ ∈ lev c S m a (oR o), ∀ U, UpperRightBlockLevel p a o m U → UpperRightBlockLevel p a o m (x₁.val * U * (x₂⁻¹).val)
def DenseW : Prop := ForallPlaceData fun F _ _ p _ ι S a => ∀ (b c : ℕ) (o : Pl F → Fin (b + c) → ℕ) (m : Pl F → ℕ) (σ : Finset ℕ)
  (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b →* GLa F b × GLa F c) (ιP : ↥(FaceGroup b c S m a o σ) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b)
  (π : ↥(FaceGroup b c S m a o σ) →* ParabolicLeviQuotient b c S m a o σ), 0 < b → 0 < c → AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection b c pj →
  (∀ γ, (ιP γ).1 = rationalToAdelicGL₅ F (b + c) γ.1) → (∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1) →
  ∀ g, ∀ x ∈ pj.ker, ∃ γ ∈ π.ker, g⁻¹ * ((ιP γ)⁻¹ * x) * g ∈ ParabolicLevel p b c S
def CrC : Prop := ForallPlaceData fun F _ _ p _ ι S a => ∀ (b c : ℕ) (o : Pl F → Fin (b + c) → ℕ), 0 < b → 0 < c →
  ∃ (R : ℕ) (A : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o) →* Matrix (Fin R) (Fin R) ℤ_[p]),
    (∃ A' : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o) →* Matrix (Fin R) (Fin R) (Ol p), IsAlgebraicLatticeProdAt ι a A' ∧
      ∀ x i j, (A' x i j : Ql p) = algebraMap ℚ_[p] (Ql p) (A x i j)) ∧
    ∀ (k : ℕ) (m₀ m : Pl F → ℕ), 0 < k → Deep p a k m₀ m →
    ∃ cc : Matrix (Fin b) (Fin c) F → Fin R → ZMod (p ^ k),
      (∀ X X', UpperRightBlockLevel p a o m X → UpperRightBlockLevel p a o m X' → cc (X + X') = cc X + cc X') ∧
      (∀ x : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o), x.1.1 ∈ lev b S m a (firstBlockOrders o) → x.2.1 ∈ lev c S m a (oR o) →
        ∀ U, UpperRightBlockLevel p a o m U → cc (x.1.1.val * U * (x.2.1⁻¹).val) = (A x).map (PadicInt.toZModPow k) *ᵥ cc U) ∧
      ∀ (L : AddSubgroup (Matrix (Fin b) (Fin c) F)) (s : ℕ), s.Coprime p → (∀ X ∈ L, L0 p a o m X) →
        (∀ X, L0 p a o m X → s • X ∈ L) →
        ∃ (e : (Fin R → ℤ) ≃+ L) (B : Module.Basis (Fin R) (ZMod (p ^ k)) (Fin R → ZMod (p ^ k))),
          ∀ i, B i = cc (e (Pi.single i 1))
def UnipotentCoordinateLattice₂ : Prop := ForallPlaceData fun F _ _ p _ ι S a => ∀ (b c : ℕ) (o : Pl F → Fin (b + c) → ℕ) (k : ℕ) (m₀ m : Pl F → ℕ)
  (σ : Finset ℕ) (R : ℕ) (cc : Matrix (Fin b) (Fin c) F → Fin R → ZMod (p ^ k))
  (ιP : ↥(FaceGroup b c S m a o σ) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b) (π : ↥(FaceGroup b c S m a o σ) →* ParabolicLeviQuotient b c S m a o σ),
  0 < b → 0 < c → 0 < k → Deep p a k m₀ m → (∀ γ, (ιP γ).1 = rationalToAdelicGL₅ F (b + c) γ.1) →
  (∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1) →
  (∀ X X', UpperRightBlockLevel p a o m X → UpperRightBlockLevel p a o m X' → cc (X + X') = cc X + cc X') →
  (∀ (L : AddSubgroup (Matrix (Fin b) (Fin c) F)) (s : ℕ), s.Coprime p → (∀ X ∈ L, L0 p a o m X) →
    (∀ X, L0 p a o m X → s • X ∈ L) →
    ∃ (e : (Fin R → ℤ) ≃+ L) (B : Module.Basis (Fin R) (ZMod (p ^ k)) (Fin R → ZMod (p ^ k))),
      ∀ i, B i = cc (e (Pi.single i 1))) →
  WeightedShifting.HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) π.ker (fun γ => cc (AutomorphicCohomology.BlockMatrixDecomposition.tr γ.1.val)) ∧
  ∀ g, WeightedShifting.HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) (π.ker ⊓ ArithmeticGroupCohomology.stabAt ιP (ParabolicLevel p b c S) g) (fun γ => cc (AutomorphicCohomology.BlockMatrixDecomposition.tr γ.1.val))
end ParabolicBlockLatticeData
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ParabolicLatticeAssembly
open ParabolicBlockLatticeData
theorem pLat_congr_on_subgroup {Γ : Type} [Group Γ] {p : ℕ} {Λ Y : Type} [CommRing Λ] [AddCommGroup Y] [Module Λ Y]
    {N : Subgroup Γ} {y y' : Γ → Y} (h : WeightedShifting.HasLatticeOfIndexPrimeTo p Λ N y) (e : ∀ γ ∈ N, y γ = y' γ) : WeightedShifting.HasLatticeOfIndexPrimeTo p Λ N y' := by
  obtain ⟨h1, h2, N₀, hN₀, ⟨r, eq, B, hB⟩, h3⟩ := h
  refine ⟨fun x hx z hz => ⟨(h1 x hx z hz).1, ?_⟩, h2, N₀, hN₀, ⟨r, eq, B, fun i => ?_⟩, h3⟩
  · rw [← e _ (N.mul_mem hx hz), ← e x hx, ← e z hz]; exact (h1 x hx z hz).2
  · rw [hB i]; exact e _ (hN₀ (eq _).2)
theorem tr_mul {R : Type} [CommRing R] {b c : ℕ} (g h : Matrix (Fin (b + c)) (Fin (b + c)) R) :
    AutomorphicCohomology.BlockMatrixDecomposition.tr (g * h) = AutomorphicCohomology.BlockMatrixDecomposition.topLeftBlock g * AutomorphicCohomology.BlockMatrixDecomposition.tr h + AutomorphicCohomology.BlockMatrixDecomposition.tr g * AutomorphicCohomology.BlockMatrixDecomposition.bottomRightBlock h := by
  ext i j
  simp only [AutomorphicCohomology.BlockMatrixDecomposition.tr, AutomorphicCohomology.BlockMatrixDecomposition.topLeftBlock, AutomorphicCohomology.BlockMatrixDecomposition.bottomRightBlock, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_add]
def faceGroupToAdelicParabolic (F : Fld) [NumberField F] [IsCMField F] (b c : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (a : Pl F)
    (o : Pl F → Fin (b + c) → ℕ) (σ : Finset ℕ) : ↥(FaceGroup b c S m a o σ) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b :=
  (AutomorphicCohomology.RationalParabolicEmbedding.lvIota F b c σ).choose.comp (Subgroup.inclusion (inf_le_right : FaceGroup b c S m a o σ ≤ AutomorphicCohomology.ParabolicLevelStatements.RefinedParabolic F b c σ))
theorem faceGroupToAdelicParabolic_val (F : Fld) [NumberField F] [IsCMField F] (b c : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (a : Pl F)
    (o : Pl F → Fin (b + c) → ℕ) (σ : Finset ℕ) (γ : ↥(FaceGroup b c S m a o σ)) :
    (faceGroupToAdelicParabolic F b c S m a o σ γ).1 = rationalToAdelicGL₅ F (b + c) γ.1 :=
  (AutomorphicCohomology.RationalParabolicEmbedding.lvIota F b c σ).choose_spec _
theorem unipotentCrossedHomAtLevel_of (hB : FaceGroupLeviProjection) (hD : DenseW) (hC : CrC) (hL : UnipotentCoordinateLattice₂) : UnipotentCrossedHomAtLevel := by
  intro F _ _ p _ ι S a hS hp ha b c o hb hc
  obtain ⟨R, A, hA', hcc⟩ := hC F p ι S a hS hp ha b c o hb hc
  refine ⟨R, A, hA', fun k m₀ m σ pj hk hdeep hpj => ?_⟩
  obtain ⟨cc, hadd, heq, hlat⟩ := hcc k m₀ m hk hdeep
  obtain ⟨⟨π, hπ, hπs⟩, hX, hU⟩ := hB F p ι S a hS hp ha b c o m σ hb hc
  have hι := faceGroupToAdelicParabolic_val F b c S m a o σ
  have hyX : ∀ γ : ↥(FaceGroup b c S m a o σ), UpperRightBlockLevel p a o m (AutomorphicCohomology.BlockMatrixDecomposition.tr γ.1.val * (((π γ).2.1 : GLq F c)⁻¹).val) :=
    fun γ => hX γ.1 γ.2 _ (hπ γ).2
  obtain ⟨hpl, hl⟩ := hL F p ι S a hS hp ha b c o k m₀ m σ R cc (faceGroupToAdelicParabolic F b c S m a o σ) π hb hc hk hdeep hι hπ hadd hlat
  have hpe := AutomorphicCohomology.UnipotentCoordinateConjugation.p_eq pj hpj
  subst hpe
  have hker : ∀ γ ∈ π.ker, cc (AutomorphicCohomology.BlockMatrixDecomposition.tr γ.1.val) =
      cc (AutomorphicCohomology.BlockMatrixDecomposition.tr γ.1.val * (((π γ).2.1 : GLq F c)⁻¹).val) := by
    intro γ hγ
    have h1 : π γ = 1 := hγ
    rw [h1]; simp
  refine ⟨faceGroupToAdelicParabolic F b c S m a o σ, π, fun γ => cc (AutomorphicCohomology.BlockMatrixDecomposition.tr γ.1.val * (((π γ).2.1 : GLq F c)⁻¹).val), hι, hπ,
    ?_, ⟨?_, ⟨hπs, ?_⟩, pLat_congr_on_subgroup hpl hker, fun g => pLat_congr_on_subgroup (hl g) fun γ hγ => hker γ hγ.1,
      hD F p ι S a hS hp ha b c o m σ _ _ π hb hc hpj hι hπ⟩⟩
  · intro g h x hx1 hx2
    have e1 : AutomorphicCohomology.BlockMatrixDecomposition.tr (g * h).1.val * (((π (g * h)).2.1 : GLq F c)⁻¹).val =
        AutomorphicCohomology.BlockMatrixDecomposition.tr g.1.val * (((π g).2.1 : GLq F c)⁻¹).val + (π g).1.1.val *
          (AutomorphicCohomology.BlockMatrixDecomposition.tr h.1.val * (((π h).2.1 : GLq F c)⁻¹).val) * (((π g).2.1 : GLq F c)⁻¹).val := by
      have ht := tr_mul g.1.val h.1.val
      have hg1 : AutomorphicCohomology.BlockMatrixDecomposition.topLeftBlock g.1.val = (π g).1.1.val := ((hπ g).1).symm
      have hh2 : AutomorphicCohomology.BlockMatrixDecomposition.bottomRightBlock h.1.val = (π h).2.1.val := ((hπ h).2).symm
      have hm : ((π (g * h)).2.1 : GLq F c) = (π g).2.1 * (π h).2.1 := by rw [map_mul]; rfl
      have hv : (((π h).2.1 : GLq F c)).val * (((π h).2.1 : GLq F c)⁻¹).val = 1 := Units.mul_inv _
      show AutomorphicCohomology.BlockMatrixDecomposition.tr (g.1.val * h.1.val) * _ = _
      rw [hm, ht, hg1, hh2, mul_inv_rev, Units.val_mul, Matrix.add_mul, add_comm]
      congr 1
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (((π h).2.1 : GLq F c)).val, hv, Matrix.one_mul]
      · simp only [Matrix.mul_assoc]
    show cc _ = cc _ + _
    rw [e1, hadd _ _ (hyX g) (hU _ (π g).1.2 _ (π g).2.2.1 _ (hyX h))]
    congr 1
    have := heq x (hx1 ▸ (π g).1.2) (hx2 ▸ (π g).2.2.1) _ (hyX h)
    rw [hx1, hx2] at this
    exact this
  · intro γ
    refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
    · change (faceGroupToAdelicParabolic F b c S m a o σ γ).1.val (Fin.castAdd c i) (Fin.castAdd c j) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((π γ).1.1.val i j)
      rw [hι, (hπ γ).1]; rfl
    · change (faceGroupToAdelicParabolic F b c S m a o σ γ).1.val (Fin.natAdd b i) (Fin.natAdd b j) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((π γ).2.1.val i j)
      rw [hι, (hπ γ).2]; rfl
  · rintro ⟨x, z⟩
    exact ⟨⟨AutomorphicCohomology.blockDiagonalGL b c (x, z), AutomorphicCohomology.UnipotentCoordinateConjugation.blockDiagonalGL_mem_maximalParabolic x z⟩, AutomorphicCohomology.UnipotentCoordinateConjugation.leviProjection_blockDiagonalGL _ x z rfl⟩
end ParabolicLatticeAssembly
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace IntegerRingLatticeBasis
open ParabolicBlockLatticeData
theorem card_cbi (F : Type) [Field F] [NumberField F] :
    Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = Module.finrank ℚ F := by
  rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
def bZ (F : Type) [Field F] [NumberField F] : Module.Basis (Fin (Module.finrank ℚ F)) ℚ F :=
  (NumberField.integralBasis F).reindex (Fintype.equivFinOfCardEq (card_cbi F))
def mu (F : Type) [Field F] [NumberField F] : F →ₐ[ℚ] Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℚ :=
  Algebra.leftMulMatrix (bZ F)
def tp {F : Type} [Field F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) : F →+* Ql p :=
  ι.symm.toRingHom.comp τ
def req {F : Fld} [NumberField F] [IsCMField F] {b c : ℕ} (a : Pl F) (o : Pl F → Fin (b + c) → ℕ) (m : Pl F → ℕ)
    (w : Pl F) (i : Fin b) (j : Fin c) : ℕ :=
  if w = a ∨ w = cP a then (if o w (Fin.natAdd b j) < o w (Fin.castAdd c i) then 1 else 0) else m w
def HasPrescribedNorms {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) {b c : ℕ} (a : Pl F) (o : Pl F → Fin (b + c) → ℕ)
    (m : Pl F → ℕ) (θ : Fin b → Fin c → F) : Prop :=
  ∀ i j, θ i j ≠ 0 ∧ (∀ w, WeightedShifting.UnipotentCoordinateStatements.Sm w 0 (θ i j)) ∧
    ∀ w ∈ UnitaryTraceFormula.ovP F p, ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (θ i j))‖ = (SymplecticTransfer.qv w)⁻¹ ^ req a o m w i j
def idx (b c d : ℕ) : Fin (b * c * d) ≃ (Fin b × Fin c) × Fin d :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
def ccW {F : Fld} [NumberField F] (p k : ℕ) {b c : ℕ} (θ : Fin b → Fin c → F) (X : Matrix (Fin b) (Fin c) F) :
    Fin (b * c * Module.finrank ℚ F) → ZMod (p ^ k) := fun r =>
  WeightedShifting.LatticeCoordReductionModPrimePower.red p k ((bZ F).repr (X (idx b c _ r).1.1 (idx b c _ r).1.2 / θ (idx b c _ r).1.1 (idx b c _ r).1.2) (idx b c _ r).2)
def ConjugatePairIdempotentExists : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (a : Pl F),
  a ∈ UnitaryTraceFormula.ovP F p → cP a ≠ a →
  ∃ E : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p], E * E = E ∧
    (∀ α : F, E.map (fun x => (x : ℚ_[p])) * (mu F α).map (fun q => (q : ℚ_[p])) =
      (mu F α).map (fun q => (q : ℚ_[p])) * E.map (fun x => (x : ℚ_[p]))) ∧
    (∀ (k : ℕ) (z : F), (∀ w ∈ UnitaryTraceFormula.ovP F p, WeightedShifting.UnipotentCoordinateStatements.Sm w 0 z) →
      (∀ w ∈ UnitaryTraceFormula.ovP F p, w ≠ a → w ≠ cP a → WeightedShifting.UnipotentCoordinateStatements.Sm w (k * Module.finrank ℚ F) z) →
      ∃ Z : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p],
        (1 - E).map (fun x => (x : ℚ_[p])) * (mu F z).map (fun q => (q : ℚ_[p])) =
          (((p : ℤ_[p]) ^ k) • Z).map (fun x => (x : ℚ_[p]))) ∧
    ∀ (τ : F →+* ℂ) (r : Fin (Module.finrank ℚ F)),
      ∑ s, tp ι τ (bZ F s) * algebraMap ℚ_[p] (Ql p) (E s r) = (if OvB ι a τ then 1 else 0) * tp ι τ (bZ F r)
def ThEx : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a : Pl F) (b c : ℕ)
  (o : Pl F → Fin (b + c) → ℕ), a ∈ UnitaryTraceFormula.ovP F p → cP a ≠ a → ∃ θ₀ : Fin b → Fin c → F, HasPrescribedNorms p a o (fun _ => 0) θ₀ ∧
    ∀ m : Pl F → ℕ, m a = 0 → m (cP a) = 0 → ∃ t : F, HasPrescribedNorms p a o m (fun i j => t * θ₀ i j)
def IntermediateLatticeBasisImage : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a : Pl F) (b c k : ℕ)
  (o : Pl F → Fin (b + c) → ℕ) (m : Pl F → ℕ) (θ : Fin b → Fin c → F), a ∈ UnitaryTraceFormula.ovP F p → 0 < k → HasPrescribedNorms p a o m θ →
  m a = 0 → m (cP a) = 0 → ∀ (L : AddSubgroup (Matrix (Fin b) (Fin c) F)) (s : ℕ), s.Coprime p → (∀ X ∈ L, L0 p a o m X) →
    (∀ X, L0 p a o m X → s • X ∈ L) →
    ∃ (e : (Fin (b * c * Module.finrank ℚ F) → ℤ) ≃+ L)
      (B : Module.Basis (Fin (b * c * Module.finrank ℚ F)) (ZMod (p ^ k)) (Fin (b * c * Module.finrank ℚ F) → ZMod (p ^ k))),
      ∀ i, B i = ccW p k θ (e (Pi.single i 1))
end IntegerRingLatticeBasis
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace LocallyIntegralElements
open ParabolicBlockLatticeData IntegerRingLatticeBasis WeightedShifting.LatticeCoordReductionModPrimePower
variable {p : ℕ} [hp : Fact p.Prime]
theorem good_mul {q q' : ℚ} (h : Good p q) (h' : Good p q') : Good p (q * q') := by
  obtain ⟨t, ht, z, hz⟩ := h
  obtain ⟨t', ht', z', hz'⟩ := h'
  exact ⟨t * t', Nat.Coprime.mul_left ht ht', z * z', by push_cast; rw [← hz, ← hz']; ring⟩
theorem good_neg {q : ℚ} (h : Good p q) : Good p (-q) := by
  obtain ⟨t, ht, z, hz⟩ := h
  exact ⟨t, ht, -z, by push_cast; rw [← hz]; ring⟩
theorem good_zero : Good p 0 := ⟨1, Nat.coprime_one_left p, 0, by simp⟩
theorem good_one : Good p 1 := ⟨1, Nat.coprime_one_left p, 1, by simp⟩
theorem good_sum {ι : Type} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, Good p (f i)) : Good p (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using good_zero
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact good_add p (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem norm_nat_cop {t : ℕ} (ht : t.Coprime p) : ‖(t : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff]; exact Nat.coprime_comm.1 ht
theorem good_norm {q : ℚ} (h : Good p q) : ‖(q : ℚ_[p])‖ ≤ 1 := by
  obtain ⟨t, ht, z, hz⟩ := h
  have e : ((t : ℚ_[p])) * (q : ℚ_[p]) = (z : ℚ_[p]) := by exact_mod_cast congrArg (fun x : ℚ => (x : ℚ_[p])) hz
  have := congrArg norm e
  rw [norm_mul, norm_nat_cop ht, one_mul] at this
  rw [this]; exact Padic.norm_int_le_one z
def padicIntOfNormLeOne₂ (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : ℤ_[p] := ⟨x, h⟩
def zp (p : ℕ) [Fact p.Prime] (q : ℚ) : ℤ_[p] := if h : ‖(q : ℚ_[p])‖ ≤ 1 then padicIntOfNormLeOne₂ p (q : ℚ_[p]) h else 0
theorem coe_zp_eq_ratCast {q : ℚ} (h : Good p q) : ((zp p q : ℤ_[p]) : ℚ_[p]) = q := by
  unfold zp; rw [dif_pos (good_norm h)]; rfl
theorem toZModPow_zp_eq_red (k : ℕ) {q : ℚ} (h : Good p q) : PadicInt.toZModPow k (zp p q) = red p k q := by
  obtain ⟨t, ht, z, hz⟩ := h
  have e : zp p q * (t : ℤ_[p]) = (z : ℤ_[p]) := by
    apply Subtype.ext
    rw [PadicInt.coe_mul, coe_zp_eq_ratCast ⟨t, ht, z, hz⟩]
    push_cast
    rw [mul_comm]; exact_mod_cast congrArg (fun x : ℚ => (x : ℚ_[p])) hz
  apply cancel p k ht
  rw [red_mul p k ht hz]
  have := congrArg (PadicInt.toZModPow k) e
  simpa using this
theorem sm_zero_iff_valuation_le_one {F : Fld} [NumberField F] (w : Pl F) (x : F) :
    WeightedShifting.UnipotentCoordinateStatements.Sm w 0 x ↔ w.valuation F x ≤ 1 := by
  rw [WeightedShifting.UnipotentCoordinateStatements.Sm, WeightedShifting.NormValuationInequality.norm_ev_le_iff]; simp
theorem good_repr {F : Fld} [NumberField F] {x : F} (hx : ∀ w ∈ UnitaryTraceFormula.ovP F p, WeightedShifting.UnipotentCoordinateStatements.Sm w 0 x)
    (r : Fin (Module.finrank ℚ F)) : Good p ((bZ F).repr x r) := by
  obtain ⟨t, ht, y, -, hy⟩ := WeightedShifting.IntegralSmallLattice.clear_den p (K := F) (fun _ => 0) x fun w hw => by
    have := (sm_zero_iff_valuation_le_one w x).1 (hx w hw); simpa using this
  refine ⟨t, ht, (RingOfIntegers.basis F).repr y ((Fintype.equivFinOfCardEq (card_cbi F)).symm r), ?_⟩
  have e1 : (bZ F).repr ((t : F) * x) r = (t : ℚ) * (bZ F).repr x r := by
    rw [show ((t : F) * x) = (t : ℚ) • x by rw [Algebra.smul_def]; simp, map_smul]; rfl
  rw [← e1, ← hy]
  unfold bZ
  rw [Module.Basis.repr_reindex_apply, show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, integralBasis_repr_apply]
  rfl
end LocallyIntegralElements
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ParabolicInclusion
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation ParabolicBlockLatticeData
variable {F : Fld} [NumberField F] [IsCMField F] {b c : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {a : Pl F}
  {o : Pl F → Fin (b + c) → ℕ} {σ : Finset ℕ}
theorem faceGroup_le : FaceGroup b c S m a o σ ≤ AutomorphicCohomology.ParabolicLevelStatements.RefinedParabolic F b c σ := inf_le_right
def faceGroupToRationalParabolic : ↥(FaceGroup b c S m a o σ) →* parJ F (b + c) b := incl.comp (Subgroup.inclusion faceGroup_le)
def upBlk (γ : ↥(FaceGroup b c S m a o σ)) : Matrix (Fin b) (Fin c) F := tr γ.1.val
theorem eq_nG_upBlk_of_mem_ker {π : ↥(FaceGroup b c S m a o σ) →* ParabolicLeviQuotient b c S m a o σ} (hπ : ∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1)
    {γ : ↥(FaceGroup b c S m a o σ)} (hγ : γ ∈ π.ker) : γ.1 = nG (upBlk γ) := by
  have h1 := MonoidHom.mem_ker.1 hγ
  have e : leviProjection F b c (faceGroupToRationalParabolic γ) = 1 := by
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · have := (hπ γ).1; rw [h1] at this; exact this.symm
    · have := (hπ γ).2; rw [h1] at this; exact this.symm
  exact eq_unipotentBlock_of_leviProjection_eq_one _ e
theorem upBlk_eq_of_eq_nG {γ : ↥(FaceGroup b c S m a o σ)} {X : Matrix (Fin b) (Fin c) F} (h : γ.1 = nG X) : upBlk γ = X := by
  unfold upBlk; rw [h]; exact topRightBlock_unipotentBlock X
theorem upBlk_one : upBlk (1 : ↥(FaceGroup b c S m a o σ)) = 0 := WeightedShifting.UnipotentLatticeBijection.tr_one
theorem upBlk_mul_of_mem_ker {π : ↥(FaceGroup b c S m a o σ) →* ParabolicLeviQuotient b c S m a o σ} (hπ : ∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1)
    {γ δ : ↥(FaceGroup b c S m a o σ)} (hγ : γ ∈ π.ker) (hδ : δ ∈ π.ker) : upBlk (γ * δ) = upBlk γ + upBlk δ := by
  apply upBlk_eq_of_eq_nG
  show γ.1 * δ.1 = _
  rw [eq_nG_upBlk_of_mem_ker hπ hγ, eq_nG_upBlk_of_mem_ker hπ hδ, unipotentBlock_add, upBlk_eq_of_eq_nG (eq_nG_upBlk_of_mem_ker hπ hγ), upBlk_eq_of_eq_nG (eq_nG_upBlk_of_mem_ker hπ hδ)]
theorem upBlk_inv_of_mem_ker {π : ↥(FaceGroup b c S m a o σ) →* ParabolicLeviQuotient b c S m a o σ} (hπ : ∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1)
    {γ : ↥(FaceGroup b c S m a o σ)} (hγ : γ ∈ π.ker) : upBlk γ⁻¹ = -upBlk γ := by
  have := upBlk_mul_of_mem_ker hπ hγ (π.ker.inv_mem hγ)
  rw [mul_inv_cancel, upBlk_one] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm
theorem upBlk_pow_of_mem_ker {π : ↥(FaceGroup b c S m a o σ) →* ParabolicLeviQuotient b c S m a o σ} (hπ : ∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1)
    {γ : ↥(FaceGroup b c S m a o σ)} (hγ : γ ∈ π.ker) (e : ℕ) : upBlk (γ ^ e) = e • upBlk γ := by
  apply upBlk_eq_of_eq_nG
  rw [← WeightedShifting.UnipotentCoordinateKernel.nG_pow_eq_nG_nsmul, ← eq_nG_upBlk_of_mem_ker hπ hγ]; rfl
theorem cong_map_of_mem_faceGroup (γ : ↥(FaceGroup b c S m a o σ)) {w : Pl F} (hw : w ∈ S) :
    SymplecticTransfer.Cong w (m w) (γ.1.val.map (WeightedShifting.UnipotentCoordinateKernel.toLocalCompletionHom w)) :=
  ((WeightedShifting.BlockProjectionSurjective.mem_congruenceSubgroup_iff₄ γ.1).1 γ.2.1.1 w hw).1
theorem sm_one_of_valued_lt_one {w : Pl F} {x : F} (h : Valued.v (AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) x)) < 1) :
    WeightedShifting.UnipotentCoordinateStatements.Sm w 1 x := by
  unfold WeightedShifting.UnipotentCoordinateStatements.Sm
  rw [pow_one, ← SymplecticTransfer.norm_lt_one_iff]
  exact Valued.toNormedField.norm_lt_one_iff.2 h
theorem par_of (γ : ↥(FaceGroup b c S m a o σ)) {w : Pl F} (hw : w = a ∨ w = cP a) :
    localComponentGL w (rationalToAdelicGL₅ F (b + c) γ.1) ∈ TameTaylorWilesSystems.Par w (o w) := by
  have h : γ.1 ∈ ⨅ w, ⨅ _ : w = a ∨ w = cP a, (TameTaylorWilesSystems.Par w (o w)).comap ((localComponentGL w).comp (rationalToAdelicGL₅ F (b + c))) := γ.2.1.2
  exact Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 h w) hw)
theorem lp_of (p : ℕ) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (γ : ↥(FaceGroup b c S m a o σ)) : UpperRightBlockLevel p a o m (upBlk γ) := by
  intro i j
  refine ⟨fun w hw => WeightedShifting.UpperRightBlockCrossTermBound.bd_tr (cong_map_of_mem_faceGroup γ (hp hw)) i j, fun w hw hlt => ?_⟩
  have h := par_of γ hw
  rw [TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq, TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'] at h
  exact sm_one_of_valued_lt_one (h.2 (Fin.castAdd c i) (Fin.natAdd b j) hlt)
end ParabolicInclusion
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace UnipotentRadicalEntries
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation ParabolicBlockLatticeData ParabolicInclusion WeightedShifting.UnipotentCoordinateStatements WeightedShifting.SmallMatrixSubgroup
variable {F : Fld} [NumberField F] [IsCMField F] {b c : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {a : Pl F}
  {o : Pl F → Fin (b + c) → ℕ} {σ : Finset ℕ}
theorem sm_nsmul_entry {w : Pl F} {e : ℕ} (s : ℕ) {X : Matrix (Fin b) (Fin c) F} {i : Fin b} {j : Fin c} (h : Sm w e (X i j)) :
    Sm w e ((s • X) i j) := by
  show ‖_‖ ≤ _
  rw [norm_smul_ent]
  exact mul_le_of_le_one_left (norm_nonneg _) (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w s) |>.trans h
theorem lp_add {p : ℕ} {X Y : Matrix (Fin b) (Fin c) F} (hX : UpperRightBlockLevel p a o m X) (hY : UpperRightBlockLevel p a o m Y) : UpperRightBlockLevel p a o m (X + Y) :=
  fun i j => ⟨fun w hw => smallAt_add ((hX i j).1 w hw) ((hY i j).1 w hw),
    fun w hw hlt => smallAt_add ((hX i j).2 w hw hlt) ((hY i j).2 w hw hlt)⟩
theorem lp_neg {p : ℕ} {X : Matrix (Fin b) (Fin c) F} (hX : UpperRightBlockLevel p a o m X) : UpperRightBlockLevel p a o m (-X) :=
  fun i j => ⟨fun w hw => smallAt_neg ((hX i j).1 w hw), fun w hw hlt => smallAt_neg ((hX i j).2 w hw hlt)⟩
theorem lp_zero {p : ℕ} : UpperRightBlockLevel p a o m (0 : Matrix (Fin b) (Fin c) F) :=
  fun i j => ⟨fun w hw => smallAt_zero, fun w hw hlt => smallAt_zero⟩
theorem lp_smul {p : ℕ} (s : ℕ) {X : Matrix (Fin b) (Fin c) F} (hX : UpperRightBlockLevel p a o m X) : UpperRightBlockLevel p a o m (s • X) :=
  fun i j => ⟨fun w hw => sm_nsmul_entry s ((hX i j).1 w hw), fun w hw hlt => sm_nsmul_entry s ((hX i j).2 w hw hlt)⟩
theorem l0_add {p : ℕ} {X Y : Matrix (Fin b) (Fin c) F} (hX : L0 p a o m X) (hY : L0 p a o m Y) : L0 p a o m (X + Y) :=
  ⟨fun i j w => smallAt_add (hX.1 i j w) (hY.1 i j w), lp_add hX.2 hY.2⟩
theorem l0_neg {p : ℕ} {X : Matrix (Fin b) (Fin c) F} (hX : L0 p a o m X) : L0 p a o m (-X) :=
  ⟨fun i j w => smallAt_neg (hX.1 i j w), lp_neg hX.2⟩
theorem l0_zero {p : ℕ} : L0 p a o m (0 : Matrix (Fin b) (Fin c) F) := ⟨fun i j w => smallAt_zero, lp_zero⟩
theorem l0_smul {p : ℕ} (s : ℕ) {X : Matrix (Fin b) (Fin c) F} (hX : L0 p a o m X) : L0 p a o m (s • X) :=
  ⟨fun i j w => sm_nsmul_entry s (hX.1 i j w), lp_smul s hX.2⟩
theorem nG_entry_cases {R : Type} [CommRing R] (Y : Matrix (Fin b) (Fin c) R) (r s : Fin (b + c)) :
    ((nG Y).val r s = 1 ∧ r = s) ∨ (nG Y).val r s = 0 ∨
      ∃ i j, r = Fin.castAdd c i ∧ s = Fin.natAdd b j ∧ (nG Y).val r s = Y i j := by
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
  rw [unipotentBlock_val, rx_finSumFinEquiv]
  rcases r with i | i <;> rcases s with j | j
  · by_cases h : i = j
    · subst h; left; simp
    · right; left; simp [Matrix.one_apply, h]
  · right; right; exact ⟨i, j, rfl, rfl, rfl⟩
  · right; left; rfl
  · by_cases h : i = j
    · subst h; left; simp
    · right; left; simp [Matrix.one_apply, h]
theorem cmp_ent {n : ℕ} (w : Pl F) (g : GLq F n) (r s : Fin n) :
    (localComponentGL w (rationalToAdelicGL₅ F n g)).val r s = AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (g.val r s)) := rfl
end UnipotentRadicalEntries
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
open WeightedShifting (hyperspecialAwayLevel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace UnipotentEntryValuations
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation ParabolicBlockLatticeData ParabolicInclusion UnipotentRadicalEntries WeightedShifting.UnipotentCoordinateStatements WeightedShifting.SmallMatrixSubgroup
variable {F : Fld} [NumberField F] [IsCMField F] {b c : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {a : Pl F}
  {o : Pl F → Fin (b + c) → ℕ} {σ : Finset ℕ}
theorem ent_le {w : Pl F} (Y : Matrix (Fin b) (Fin c) F) (h1 : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (Y i j))‖ ≤ 1)
    (r s : Fin (b + c)) : Valued.v ((localComponentGL w (rationalToAdelicGL₅ F (b + c) (nG Y))).val r s) ≤ 1 := by
  rw [cmp_ent]
  rcases nG_entry_cases Y r s with ⟨h, -⟩ | h | ⟨i, j, -, -, h⟩ <;> rw [h]
  · simp
  · simp
  · exact Valued.toNormedField.norm_le_one_iff.1 (h1 i j)
theorem ent_lt {w : Pl F} (ob : Fin (b + c) → ℕ) (Y : Matrix (Fin b) (Fin c) F)
    (h2 : ∀ i j, ob (Fin.natAdd b j) < ob (Fin.castAdd c i) → Sm w 1 (Y i j)) (r s : Fin (b + c)) (hlt : ob s < ob r) :
    Valued.v ((localComponentGL w (rationalToAdelicGL₅ F (b + c) (nG Y))).val r s) < 1 := by
  rw [cmp_ent]
  rcases nG_entry_cases Y r s with ⟨-, hrs⟩ | h | ⟨i, j, hr, hs, h⟩
  · subst hrs; exact absurd hlt (lt_irrefl _)
  · rw [h]; simp
  · rw [h]; subst hr; subst hs
    have h3 := h2 i j hlt
    unfold Sm at h3; rw [pow_one, ← SymplecticTransfer.norm_lt_one_iff] at h3
    exact Valued.toNormedField.norm_lt_one_iff.1 h3
theorem cmpGL_nG_mem_par {w : Pl F} (ob : Fin (b + c) → ℕ) (Y : Matrix (Fin b) (Fin c) F)
    (h1 : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (Y i j))‖ ≤ 1)
    (h2 : ∀ i j, ob (Fin.natAdd b j) < ob (Fin.castAdd c i) → Sm w 1 (Y i j)) :
    localComponentGL w (rationalToAdelicGL₅ F (b + c) (nG Y)) ∈ TameTaylorWilesSystems.Par w ob := by
  rw [TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq, TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb']
  have hinv : (localComponentGL w (rationalToAdelicGL₅ F (b + c) (nG Y)))⁻¹ = localComponentGL w (rationalToAdelicGL₅ F (b + c) (nG (-Y))) := by
    rw [nG_neg_eq_inv, map_inv, map_inv]
  refine ⟨fun r s => ⟨ent_le Y h1 r s, ?_⟩, fun r s hlt => ent_lt ob Y h2 r s hlt⟩
  rw [hinv]
  exact ent_le (-Y) (fun i j => by rw [Matrix.neg_apply, map_neg, map_neg, norm_neg]; exact h1 i j) r s
theorem mk_mem (p : ℕ) {s : ℕ} (hs : ∀ w ∈ S, w ∉ UnitaryTraceFormula.ovP F p → ‖(s : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w)
    {X : Matrix (Fin b) (Fin c) F} (hX : L0 p a o m X) : nG (s • X) ∈ FaceGroup b c S m a o σ := by
  have hc : nG (s • X) ∈ WeightedShifting.cong (b + c) S m := by
    simp only [WeightedShifting.cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
    intro w hw
    have e : rationalToAdelicGL₅ F (b + c) (nG (s • X)) = nG ((s • X).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) := map_unipotentBlock _ _
    rw [e]
    refine WeightedShifting.IntegralityOffFiniteSet.cmpGL_nG_mem_km w (m w) _ fun i j => ?_
    show ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((s • X) i j))‖ ≤ _
    rw [norm_smul_ent]
    by_cases hwp : w ∈ UnitaryTraceFormula.ovP F p
    · exact mul_le_of_le_one_left (norm_nonneg _) (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w s) |>.trans ((hX.2 i j).1 w hwp)
    · have h1 : ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (X i j))‖ ≤ 1 := by simpa using hX.1 i j w
      exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hs w hw hwp)
  have hpar : nG (s • X) ∈ ⨅ w, ⨅ _ : w = a ∨ w = cP a, (TameTaylorWilesSystems.Par w (o w)).comap ((localComponentGL w).comp (rationalToAdelicGL₅ F (b + c))) := by
    refine Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun hw => Subgroup.mem_comap.2 ?_
    refine cmpGL_nG_mem_par (o w) (s • X) (fun i j => ?_) (fun i j hlt => sm_nsmul_entry s ((hX.2 i j).2 w hw hlt))
    simpa using sm_nsmul_entry (w := w) s (hX.1 i j w)
  have hl : nG (s • X) ∈ lev (b + c) S m a o := Subgroup.mem_inf.2 ⟨hc, hpar⟩
  exact Subgroup.mem_inf.2 ⟨hl, (unipotentElementOfMatrix (σ := σ) (s • X)).2⟩
def integralKernelSubgroupLattice {π : ↥(FaceGroup b c S m a o σ) →* ParabolicLeviQuotient b c S m a o σ} (hπ : ∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1) (p : ℕ) :
    Subgroup ↥(FaceGroup b c S m a o σ) where
  carrier := {γ | γ ∈ π.ker ∧ L0 p a o m (upBlk γ)}
  mul_mem' := fun {x y} hx hy => ⟨π.ker.mul_mem hx.1 hy.1, by rw [upBlk_mul_of_mem_ker hπ hx.1 hy.1]; exact l0_add hx.2 hy.2⟩
  one_mem' := ⟨π.ker.one_mem, by rw [upBlk_one]; exact l0_zero⟩
  inv_mem' := fun {x} hx => ⟨π.ker.inv_mem hx.1, by rw [upBlk_inv_of_mem_ker hπ hx.1]; exact l0_neg hx.2⟩
theorem mk_ker {π : ↥(FaceGroup b c S m a o σ) →* ParabolicLeviQuotient b c S m a o σ} (hπ : ∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1)
    {γ : ↥(FaceGroup b c S m a o σ)} {Y : Matrix (Fin b) (Fin c) F} (h : γ.1 = nG Y) : γ ∈ π.ker := by
  rw [MonoidHom.mem_ker]
  have hp1 := leviProjection_unipotentBlock (faceGroupToRationalParabolic γ) Y h
  refine Prod.ext (Subtype.ext (Units.ext ?_)) (Subtype.ext (Units.ext ?_))
  · rw [(hπ _).1]; exact congrArg (fun z => z.1.val) hp1
  · rw [(hπ _).2]; exact congrArg (fun z => z.2.val) hp1
theorem mk_N0 {π : ↥(FaceGroup b c S m a o σ) →* ParabolicLeviQuotient b c S m a o σ} (hπ : ∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1) (p : ℕ) {s : ℕ}
    (hs : ∀ w ∈ S, w ∉ UnitaryTraceFormula.ovP F p → ‖(s : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w)
    {X : Matrix (Fin b) (Fin c) F} (hX : L0 p a o m X) :
    (⟨nG (s • X), mk_mem (σ := σ) p hs hX⟩ : ↥(FaceGroup b c S m a o σ)) ∈ integralKernelSubgroupLattice hπ p ∧
      upBlk (⟨nG (s • X), mk_mem (σ := σ) p hs hX⟩ : ↥(FaceGroup b c S m a o σ)) = s • X := by
  have hb : upBlk (⟨nG (s • X), mk_mem (σ := σ) p hs hX⟩ : ↥(FaceGroup b c S m a o σ)) = s • X := upBlk_eq_of_eq_nG rfl
  exact ⟨⟨mk_ker hπ rfl, by rw [hb]; exact l0_smul s hX⟩, hb⟩
theorem pow_in {π : ↥(FaceGroup b c S m a o σ) →* ParabolicLeviQuotient b c S m a o σ} (hπ : ∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1) (p : ℕ)
    [Fact p.Prime] (hp : UnitaryTraceFormula.ovP F p ⊆ S) (γ : ↥(FaceGroup b c S m a o σ)) (hγ : γ ∈ π.ker) :
    ∃ e : ℕ, e.Coprime p ∧ γ ^ e ∈ integralKernelSubgroupLattice hπ p := by
  obtain ⟨e, he0, hcop, hoff⟩ := WeightedShifting.DenominatorPowerMembership.den_prod p WeightedShifting.PrimeToPPart.unipotentCoordinateA_holds hp fun ij : Fin b × Fin c =>
    algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (upBlk γ ij.1 ij.2)
  refine ⟨e, hcop, π.ker.pow_mem hγ _, ?_⟩
  show L0 p a o m (upBlk (γ ^ e))
  rw [upBlk_pow_of_mem_ker hπ hγ]
  refine ⟨fun i j w => ?_, lp_smul e (lp_of p hp γ)⟩
  show ‖_‖ ≤ _
  rw [norm_smul_ent, pow_zero]
  by_cases hw : w ∈ S
  · exact mul_le_one₀ (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w _) (norm_nonneg _)
      ((WeightedShifting.UpperRightBlockCrossTermBound.bd_tr (cong_map_of_mem_faceGroup γ hw) i j).trans (qv_inv_pow_le_one w _))
  · rw [← norm_mul]; exact hoff w hw (i, j)
end UnipotentEntryValuations
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
open WeightedShifting (hyperspecialAwayLevel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace UnipotentImageLattice
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation ParabolicBlockLatticeData ParabolicInclusion UnipotentRadicalEntries UnipotentEntryValuations WeightedShifting.UnipotentCoordinateStatements
variable {F : Fld} [NumberField F] [IsCMField F] {b c : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {a : Pl F}
  {o : Pl F → Fin (b + c) → ℕ} {σ : Finset ℕ} {π : ↥(FaceGroup b c S m a o σ) →* ParabolicLeviQuotient b c S m a o σ}
def imLat (hπ : ∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1) (N₀ : Subgroup ↥(FaceGroup b c S m a o σ)) (hN₀ : N₀ ≤ π.ker) :
    AddSubgroup (Matrix (Fin b) (Fin c) F) where
  carrier := upBlk '' (N₀ : Set ↥(FaceGroup b c S m a o σ))
  add_mem' := by
    rintro _ _ ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩
    exact ⟨γ * δ, N₀.mul_mem hγ hδ, upBlk_mul_of_mem_ker hπ (hN₀ hγ) (hN₀ hδ)⟩
  zero_mem' := ⟨1, N₀.one_mem, upBlk_one⟩
  neg_mem' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨γ⁻¹, N₀.inv_mem hγ, upBlk_inv_of_mem_ker hπ (hN₀ hγ)⟩
def upperBlockToImageLattice (hπ : ∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1) (N₀ : Subgroup ↥(FaceGroup b c S m a o σ)) (hN₀ : N₀ ≤ π.ker) :
    ↥N₀ →* Multiplicative ↥(imLat hπ N₀ hN₀) where
  toFun γ := Multiplicative.ofAdd ⟨upBlk γ.1, γ.1, γ.2, rfl⟩
  map_one' := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1; exact Subtype.ext (upBlk_one (S := S) (m := m) (a := a) (o := o) (σ := σ))
  map_mul' γ δ := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
    congr 1; exact Subtype.ext (upBlk_mul_of_mem_ker hπ (hN₀ γ.2) (hN₀ δ.2))
theorem upperBlockToImageLattice_bijective (hπ : ∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1) (N₀ : Subgroup ↥(FaceGroup b c S m a o σ)) (hN₀ : N₀ ≤ π.ker) :
    Function.Bijective (upperBlockToImageLattice hπ N₀ hN₀) := by
  refine ⟨fun γ δ h => ?_, fun z => ?_⟩
  · have h' : upBlk γ.1 = upBlk δ.1 := congrArg (fun z => (Multiplicative.toAdd z).1) h
    apply Subtype.ext; apply Subtype.ext
    rw [eq_nG_upBlk_of_mem_ker hπ (hN₀ γ.2), eq_nG_upBlk_of_mem_ker hπ (hN₀ δ.2), h']
  · rcases hz : Multiplicative.toAdd z with ⟨X, γ, hγ, rfl⟩
    refine ⟨⟨γ, hγ⟩, ?_⟩
    show Multiplicative.ofAdd _ = z
    rw [← ofAdd_toAdd z, hz]
theorem pLat_upBlk_of_commensurable (hπ : ∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1) (p : ℕ) (hp : UnitaryTraceFormula.ovP F p ⊆ S) {R k : ℕ}
    (cc : Matrix (Fin b) (Fin c) F → Fin R → ZMod (p ^ k))
    (hadd : ∀ X X', UpperRightBlockLevel p a o m X → UpperRightBlockLevel p a o m X' → cc (X + X') = cc X + cc X')
    (hL : ∀ (L : AddSubgroup (Matrix (Fin b) (Fin c) F)) (s : ℕ), s.Coprime p → (∀ X ∈ L, L0 p a o m X) →
      (∀ X, L0 p a o m X → s • X ∈ L) →
      ∃ (e : (Fin R → ℤ) ≃+ L) (B : Module.Basis (Fin R) (ZMod (p ^ k)) (Fin R → ZMod (p ^ k))),
        ∀ i, B i = cc (e (Pi.single i 1)))
    (N N₀ : Subgroup ↥(FaceGroup b c S m a o σ)) (hN : N ≤ π.ker) (hN₀ : N₀ ≤ N) (s : ℕ) (hs : s.Coprime p)
    (h0 : ∀ γ ∈ N₀, L0 p a o m (upBlk γ)) (h1 : ∀ X, L0 p a o m X → ∃ γ ∈ N₀, upBlk γ = s • X)
    (h2 : ∀ γ ∈ N, ∃ e : ℕ, e.Coprime p ∧ γ ^ e ∈ N₀) : WeightedShifting.HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) N (fun γ => cc (upBlk γ)) := by
  refine ⟨fun x hx z hz => ⟨?_, ?_⟩, fun x hx e he hxe => ?_, N₀, hN₀, ?_, h2⟩
  · apply Subtype.ext
    show x.1 * z.1 = z.1 * x.1
    rw [eq_nG_upBlk_of_mem_ker hπ (hN hx), eq_nG_upBlk_of_mem_ker hπ (hN hz), ← unipotentBlock_add, ← unipotentBlock_add]
    exact congrArg nG (add_comm _ _)
  · show cc (upBlk (x * z)) = cc (upBlk x) + cc (upBlk z)
    rw [upBlk_mul_of_mem_ker hπ (hN hx) (hN hz)]
    exact hadd _ _ (lp_of p hp x) (lp_of p hp z)
  · have hx1 := eq_nG_upBlk_of_mem_ker hπ (hN hx)
    have h3 : nG (e • upBlk x) = 1 := by
      rw [← WeightedShifting.UnipotentCoordinateKernel.nG_pow_eq_nG_nsmul, ← hx1]; exact congrArg Subtype.val hxe
    have h4 : e • upBlk x = 0 := by
      have := topRightBlock_unipotentBlock (e • upBlk x); rw [h3] at this; rw [← this]; exact WeightedShifting.UnipotentLatticeBijection.tr_one
    have h5 : upBlk x = 0 := by
      refine Matrix.ext fun i j => ?_
      have := congrFun (congrFun h4 i) j
      simp only [Matrix.smul_apply, Matrix.zero_apply, nsmul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 he.ne')
    apply Subtype.ext
    rw [hx1, h5, nG_zero_eq_one]; rfl
  · have hLs : N₀ ≤ π.ker := hN₀.trans hN
    obtain ⟨e, B, hB⟩ := hL (imLat hπ N₀ hLs) s hs (by rintro _ ⟨γ, hγ, rfl⟩; exact h0 γ hγ)
      (fun X hX => by obtain ⟨γ, hγ, h⟩ := h1 X hX; exact ⟨γ, hγ, h⟩)
    let E := (AddEquiv.toMultiplicative e).trans (MulEquiv.ofBijective _ (upperBlockToImageLattice_bijective hπ N₀ hLs)).symm
    refine ⟨R, E, B, fun i => ?_⟩
    have hE : upperBlockToImageLattice hπ N₀ hLs (E (Multiplicative.ofAdd (Pi.single i 1))) = Multiplicative.ofAdd (e (Pi.single i 1)) :=
      MulEquiv.apply_symm_apply (MulEquiv.ofBijective _ (upperBlockToImageLattice_bijective hπ N₀ hLs)) _
    have hE' : upBlk (E (Multiplicative.ofAdd (Pi.single i 1)) : ↥(FaceGroup b c S m a o σ)) =
        (e (Pi.single i 1) : Matrix (Fin b) (Fin c) F) :=
      congrArg (fun z => (Multiplicative.toAdd z).1) hE
    rw [hB i]
    show _ = cc (upBlk _)
    rw [hE']
theorem stab_mem (p : ℕ) [Fact p.Prime] {ιP : ↥(FaceGroup b c S m a o σ) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b}
    (hι : ∀ γ, (ιP γ).1 = rationalToAdelicGL₅ F (b + c) γ.1) (g : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b) {ng : ℕ} (hng0 : ng ≠ 0)
    (hng : ∀ w ∉ S, ∀ i j, ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w (g.1.val i j)‖ ≤ 1 ∧ ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w ((g.1⁻¹).val i j)‖ ≤ 1)
    (γ : ↥(FaceGroup b c S m a o σ)) (Y : Matrix (Fin b) (Fin c) F) (hγ : γ.1 = nG Y)
    (hY : ∀ w ∉ S, ∀ i j, ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (Y i j))‖ ≤ ‖(ng : Fv F w)‖ * ‖(ng : Fv F w)‖ * 1) :
    γ ∈ ArithmeticGroupCohomology.stabAt ιP (ParabolicLevel p b c S) g := by
  have hι' : (ιP γ).1 = nG (Y.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) := by rw [hι γ, hγ]; exact map_unipotentBlock _ Y
  have hι'' : ((ιP γ)⁻¹).1 = nG (-(Y.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))) := by
    rw [Subgroup.coe_inv, hι', nG_neg_eq_inv]
  simp only [ArithmeticGroupCohomology.stabAt, Subgroup.mem_comap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  show (g⁻¹ * ιP γ * g).1 ∈ (hyperspecialAwayLevel p (b + c) S).K
  simp only [hyperspecialAwayLevel, ArithmeticGroupCohomology.Level.triv, prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
  intro w
  by_cases hw : w ∈ S
  · simp [hw]
  simp only [hw, if_false]
  have hd : 0 < ‖(ng : Fv F w)‖ := AutomorphicCohomology.DenominatorNormBounds.natNorm_pos w hng0
  have hG : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (g.1.val i j)‖ ≤ ‖(ng : Fv F w)‖⁻¹ := fun i j =>
    AutomorphicCohomology.UnipotentEntryBounds.inv_bd hd (by rw [← norm_mul]; exact (hng w hw i j).1)
  have hG' : ∀ i j, ‖AutomorphicRepresentationsGL.ev w ((g.1⁻¹).val i j)‖ ≤ ‖(ng : Fv F w)‖⁻¹ := fun i j =>
    AutomorphicCohomology.UnipotentEntryBounds.inv_bd hd (by rw [← norm_mul]; exact (hng w hw i j).2)
  have hZ : ∀ i j, ‖AutomorphicRepresentationsGL.ev w ((Y.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) i j)‖ ≤ ‖(ng : Fv F w)‖ * ‖(ng : Fv F w)‖ * 1 :=
    fun i j => hY w hw i j
  have hZ' : ∀ i j, ‖AutomorphicRepresentationsGL.ev w ((-(Y.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))) i j)‖ ≤ ‖(ng : Fv F w)‖ * ‖(ng : Fv F w)‖ * 1 :=
    fun i j => by rw [Matrix.neg_apply, map_neg, norm_neg]; exact hZ i j
  have e : (g⁻¹ * ιP γ * g)⁻¹ = g⁻¹ * (ιP γ)⁻¹ * g := by group
  have hinv : (localComponentGL w (g⁻¹ * ιP γ * g).1)⁻¹ = localComponentGL w (g⁻¹ * (ιP γ)⁻¹ * g).1 := by
    rw [← map_inv, ← Subgroup.coe_inv, e]
  have h1 : SymplecticTransfer.Cong w 0 (localComponentGL w (g⁻¹ * ιP γ * g).1).val := by
    intro i j
    rw [AutomorphicCohomology.ConjugateLevelMembership.conj_eq, hι', pow_zero]
    exact AutomorphicCohomology.ConjugateLevelMembership.key_in w g.1 _ hd hG hG' zero_le_one hZ i j
  have h2 : SymplecticTransfer.Cong w 0 ((localComponentGL w (g⁻¹ * ιP γ * g).1)⁻¹).val := by
    rw [hinv]
    intro i j
    rw [AutomorphicCohomology.ConjugateLevelMembership.conj_eq, hι'', pow_zero]
    exact AutomorphicCohomology.ConjugateLevelMembership.key_in w g.1 _ hd hG hG' zero_le_one hZ' i j
  exact ((SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff (m := 0)).1 (SymplecticTransfer.mem_principalCongruenceSubgroupGL.2 ⟨h1, h2⟩)).1
end UnipotentImageLattice
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ParabolicBlockLatticeData
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition ParabolicInclusion UnipotentRadicalEntries UnipotentEntryValuations WeightedShifting.SmallMatrixSubgroup
theorem unipotentCoordinateLattice_holds : UnipotentCoordinateLattice₂ := by
  intro F _ _ p _ ι S a hS hp ha b c o k m₀ m σ R cc ιP π hb hc hk hD hι hπ hadd hL
  obtain ⟨s₁, hs₁0, hs₁c, -, hs₁⟩ := WeightedShifting.PrimeToPPart.unipotentCoordinateA_holds F p S hp m 0
  refine ⟨?_, fun g => ?_⟩
  · exact UnipotentImageLattice.pLat_upBlk_of_commensurable hπ p hp cc hadd hL π.ker (integralKernelSubgroupLattice hπ p) le_rfl (fun γ hγ => hγ.1) s₁ hs₁c (fun γ hγ => hγ.2)
      (fun X hX => ⟨_, (mk_N0 hπ p hs₁ hX).1, (mk_N0 hπ p hs₁ hX).2⟩) (fun γ hγ => pow_in hπ p hp γ hγ)
  · obtain ⟨ng, hng0, hngc, hng⟩ := WeightedShifting.DenominatorPowerMembership.den_prod p WeightedShifting.PrimeToPPart.unipotentCoordinateA_holds hp
      (fun ijb : Fin (b + c) × Fin (b + c) × Bool => if ijb.2.2 then g.1.val ijb.1 ijb.2.1 else (g.1⁻¹).val ijb.1 ijb.2.1)
    have hs : ∀ w ∈ S, w ∉ UnitaryTraceFormula.ovP F p → ‖((s₁ * ng * ng : ℕ) : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w := fun w hw hwp => by
      rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, mul_assoc]
      exact (mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w ng) (norm_nonneg _)
        (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w ng))).trans (hs₁ w hw hwp)
    have hsc : (s₁ * ng * ng).Coprime p := Nat.Coprime.mul_left (Nat.Coprime.mul_left hs₁c hngc) hngc
    have hg : ∀ w ∉ S, ∀ i j, ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w (g.1.val i j)‖ ≤ 1 ∧
        ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w ((g.1⁻¹).val i j)‖ ≤ 1 := fun w hw i j =>
      ⟨by simpa using hng w hw (i, j, true), by simpa using hng w hw (i, j, false)⟩
    have hN₀ : integralKernelSubgroupLattice hπ p ⊓ ArithmeticGroupCohomology.stabAt ιP (ParabolicLevel p b c S) g ≤ π.ker ⊓ ArithmeticGroupCohomology.stabAt ιP (ParabolicLevel p b c S) g :=
      inf_le_inf_right _ fun γ hγ => hγ.1
    refine UnipotentImageLattice.pLat_upBlk_of_commensurable hπ p hp cc hadd hL _ _ inf_le_left hN₀ (s₁ * ng * ng) hsc (fun γ hγ => hγ.1.2)
      (fun X hX => ?_) (fun γ hγ => ?_)
    · obtain ⟨h0, hb'⟩ := mk_N0 (σ := σ) hπ p hs hX
      refine ⟨_, ⟨h0, ?_⟩, hb'⟩
      refine UnipotentImageLattice.stab_mem p hι g hng0 hg _ ((s₁ * ng * ng) • X) rfl fun w hw i j => ?_
      rw [norm_smul_ent]
      have hX1 : ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (X i j))‖ ≤ 1 := by simpa using hX.1 i j w
      have hs1 : ‖(s₁ : Fv F w)‖ ≤ 1 := AutomorphicCohomology.DenominatorNormBounds.natNorm_le w s₁
      calc ‖((s₁ * ng * ng : ℕ) : Fv F w)‖ * ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (X i j))‖
            ≤ ‖((s₁ * ng * ng : ℕ) : Fv F w)‖ * 1 := mul_le_mul_of_nonneg_left hX1 (norm_nonneg _)
        _ = ‖(s₁ : Fv F w)‖ * (‖(ng : Fv F w)‖ * ‖(ng : Fv F w)‖) := by
            rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul]; ring
        _ ≤ ‖(ng : Fv F w)‖ * ‖(ng : Fv F w)‖ * 1 := by
            rw [mul_one]; exact mul_le_of_le_one_left (by positivity) hs1
    · obtain ⟨e, he, hpow⟩ := pow_in hπ p hp γ hγ.1
      exact ⟨e, he, hpow, Subgroup.pow_mem _ hγ.2 e⟩
end ParabolicBlockLatticeData
end NonPolarizableAndCovers.J
end
end
