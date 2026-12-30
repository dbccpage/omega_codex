import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.PairMorphismsTransfer
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Hermitian.SkewHermitianDimension
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open ArithmeticGroupCohomology (IsCob IsCoc)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.LambdaModuleCoboundary
variable {T Λ : Type} [CommRing T] [CommRing Λ] {V : Type} [AddCommGroup V] [Module T V] (c : Λ → T)
theorem zeroAct (hv : Via c V) (x : V) : c 0 • x = 0 := by
  have h := (hv.2 0 0 x).1
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)
abbrev lamMod (hv : Via c V) : Module Λ V where
  smul a x := c a • x
  one_smul := hv.1
  mul_smul a b x := (hv.2 a b x).2
  smul_zero a := smul_zero _
  smul_add a x y := smul_add _ _ _
  add_smul a b x := (hv.2 a b x).1
  zero_smul x := zeroAct c hv x
theorem negAct (hv : Via c V) (x : V) : c (-1) • x = -x := by
  have h := (hv.2 (-1) 1 x).1
  rw [neg_add_cancel, zeroAct c hv, hv.1] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm
theorem negPow (hv : Via c V) (j : ℕ) (x : V) : c ((-1) ^ j) • x = ((-1 : T) ^ j) • x := by
  induction j generalizing x with
  | zero => simpa using hv.1 x
  | succ j ih =>
    rw [pow_succ, (hv.2 _ _ x).2, negAct c hv, ih, pow_succ, mul_smul, neg_one_smul]
variable {G : Type} [Group G]
theorem piCob (A : Rep T G) (b : ℕ) (z : cocycles A b) (h : IsCob A b (iCocycles A b z)) : π A b z = 0 := by
  cases b with
  | zero =>
    have : z = 0 := (ModuleCat.mono_iff_injective (iCocycles A 0)).1 inferInstance (by rw [map_zero]; exact h)
    rw [this, map_zero]
  | succ n =>
    obtain ⟨g, hg⟩ := h
    have : z = toCocycles A n (n + 1) g := by
      apply (ModuleCat.mono_iff_injective (iCocycles A (n + 1))).1 inferInstance
      rw [← hg]
      have := congr($(HomologicalComplex.toCycles_i (inhomogeneousCochains A) n (n + 1)).hom g)
      refine Eq.trans ?_ this.symm
      rw [inhomogeneousCochains.d_def]
    rw [this]
    exact congr($(HomologicalComplex.toCycles_comp_homologyπ (inhomogeneousCochains A) n (n + 1)).hom g)
end WeightedShifting.LambdaModuleCoboundary
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open ArithmeticGroupCohomology (IsCob IsCoc)
noncomputable section
namespace WeightedShifting.KernelRestrictionCocycles
open LambdaModuleCoboundary
variable {T Λ Γ Q : Type} [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (pr : Γ →* Q) (M : Rep T Q) (c : Λ → T)
  (hv : Via c M.V)
abbrev restrictionToKernel : Rep T pr.ker := Rep.res pr.ker.subtype (Rep.res pr M)
theorem dTriv (n : ℕ) (g : (Fin n → pr.ker) → M.V) (x : Fin (n + 1) → pr.ker) :
    (inhomogeneousCochains.d (@Rep.trivial Λ pr.ker _ _ M.V _ (lamMod c hv)) n).hom g x =
      (inhomogeneousCochains.d (restrictionToKernel pr M) n).hom g x := by
  simp only [inhomogeneousCochains.d_hom_apply]
  congr 1
  · have h0 : pr (x 0).1 = 1 := (x 0).2
    simp [h0]
  · exact Finset.sum_congr rfl fun j _ => negPow c hv _ _
theorem isCocycle_trivial_of_restrict (b : ℕ) (w : (Fin b → pr.ker) → M.V) (h : IsCoc (restrictionToKernel pr M) b w) :
    @IsCoc Λ pr.ker _ _ (@Rep.trivial Λ pr.ker _ _ M.V _ (lamMod c hv)) b w := by
  unfold IsCoc at *
  funext x
  rw [dTriv]
  exact congrFun h x
theorem cobTr (b : ℕ) (w : (Fin b → pr.ker) → M.V)
    (h : @IsCob Λ pr.ker _ _ (@Rep.trivial Λ pr.ker _ _ M.V _ (lamMod c hv)) b w) : IsCob (restrictionToKernel pr M) b w := by
  cases b with
  | zero => exact h
  | succ n =>
    obtain ⟨g, hg⟩ := h
    exact ⟨g, funext fun x => (dTriv pr M c hv n g x).symm.trans (congrFun hg x)⟩
variable {G H : Type} [Group G] [Group H]
theorem isCocycle_of_isCoboundary (A : Rep.{0} T G) (b : ℕ) (w : (Fin b → G) → A.V) (h : IsCob A b w) : IsCoc A b w := by
  cases b with
  | zero =>
    subst h
    unfold IsCoc
    exact map_zero _
  | succ n =>
    obtain ⟨g, rfl⟩ := h
    unfold IsCoc
    exact congr($(inhomogeneousCochains.d_comp_d (A := A) (n := n)).hom g)
theorem pullVals {f : G →* H} {A : Rep T H} {B : Rep T G} (φ : ArithmeticGroupCohomology.HochschildSerrePairMaps.EquivariantRepMap f A B) (n : ℕ) (z : cocycles A n)
    (x : Fin n → G) : (iCocycles B n (cocyclesMap f φ.hom n z) : (Fin n → G) → B.V) x =
      φ.l ((iCocycles A n z : (Fin n → H) → A.V) fun i => f (x i)) := by
  have := congr($(HomologicalComplex.cyclesMap_i (cochainsMap f φ.hom) n).hom z)
  exact congrFun this x
end WeightedShifting.KernelRestrictionCocycles
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open ArithmeticGroupCohomology (IsCob IsCoc)
noncomputable section
namespace WeightedShifting.WeightAnnihilationStep
open LambdaModuleCoboundary KernelRestrictionCocycles ArithmeticGroupCohomology.HochschildSerrePairMaps ArithmeticGroupCohomology.HochschildSerreNaturality
variable {T Λ Γ Q : Type} [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (pr : Γ →* Q) (M : Rep T Q) (c : Λ → T)
  {R : ℕ} (y : Γ → Fin R → Λ) (t : Fin R → Λ) (e : T) {φ : Γ →* Γ}
def wt {b : ℕ} (g : (Fin b → Fin R) → M.V) (γ : Fin b → pr.ker) : M.V :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin b → Fin R => StrictMono s), c (mono y s fun i => (γ i).1) • g s
def fP (hφπ : ∀ γ, pr (φ γ) = pr γ) : EquivariantRepMap φ (Rep.res pr M) (Rep.res pr M) := ⟨e • LinearMap.id, fun g x => by
  show e • M.ρ (pr (φ g)) x = M.ρ (pr g) (e • x)
  rw [hφπ, map_smul]⟩
theorem hker (hφπ : ∀ γ, pr (φ γ) = pr γ) : ∀ x ∈ pr.ker, φ x ∈ pr.ker := fun x hx => by
  rw [MonoidHom.mem_ker, hφπ]
  exact hx
theorem isCocycle_iCocycles {G : Type} [Group G] (A : Rep.{0} T G) (b : ℕ) (z : cocycles A b) : IsCoc A b (iCocycles A b z) := by
  have := congr($(HomologicalComplex.iCycles_d (inhomogeneousCochains A) b (b + 1)).hom z)
  rw [inhomogeneousCochains.d_def] at this
  exact this
theorem step (hv : Via c M.V) (hφπ : ∀ γ, pr (φ γ) = pr γ) (hyφ : ∀ γ i, y (φ γ) i = t i * y γ i) (b : ℕ) (a : T) (g g' : (Fin b → Fin R) → M.V)
    (hg' : ∀ s, g' s = (e * c (∏ j, t (s j)) - a) • g s) (z : cocycles (restrictionToKernel pr M) b)
    (hz : (iCocycles _ b z : (Fin b → pr.ker) → M.V) = wt pr M c y g) :
    ∃ z' : cocycles (restrictionToKernel pr M) b, (iCocycles _ b z' : (Fin b → pr.ker) → M.V) = wt pr M c y g' ∧
      (restrictPair pr.ker (hker pr hφπ) (fP pr M e hφπ)).coh b (π _ b z) - a • π _ b z = π _ b z' := by
  let u := restrictPair pr.ker (hker pr hφπ) (fP pr M e hφπ)
  refine ⟨cocyclesMap _ u.hom b z - a • z, ?_, ?_⟩
  · funext γ
    rw [map_sub, map_smul]
    show (iCocycles _ b (cocyclesMap _ u.hom b z) : (Fin b → pr.ker) → M.V) γ - a • (iCocycles _ b z : (Fin b → pr.ker) → M.V) γ = _
    rw [pullVals, hz]
    show e • wt pr M c y g _ - a • wt pr M c y g γ = _
    unfold wt
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hm : mono y s (fun i => φ (γ i).1) = (∏ j, t (s j)) * mono y s (fun i => (γ i).1) := by
      simp only [mono, hyφ, Finset.prod_mul_distrib]
    show e • (c (mono y s (fun i => φ (γ i).1)) • g s) - _ = _
    rw [hm, (hv.2 _ _ _).2, hg', smul_comm (c _) (_ - a) (g s), sub_smul, mul_smul]
  · have h1 : u.coh b (π _ b z) = π _ b (cocyclesMap _ u.hom b z) := π_map_apply _ _ b z
    rw [h1, map_sub, map_smul]
theorem prodStep (hv : Via c M.V) (hφπ : ∀ γ, pr (φ γ) = pr γ) (hyφ : ∀ γ i, y (φ γ) i = t i * y γ i) (b : ℕ)
    (S : Finset (Finset (Fin R))) : ∀ (g g' : (Fin b → Fin R) → M.V)
    (hg' : ∀ s, g' s = (∏ J ∈ S, (e * c (∏ j, t (s j)) - e * c (∏ i ∈ J, t i))) • g s) (z : cocycles (restrictionToKernel pr M) b)
    (hz : (iCocycles _ b z : (Fin b → pr.ker) → M.V) = wt pr M c y g),
    ∃ z' : cocycles (restrictionToKernel pr M) b, (iCocycles _ b z' : (Fin b → pr.ker) → M.V) = wt pr M c y g' ∧
      Polynomial.aeval ((restrictPair pr.ker (hker pr hφπ) (fP pr M e hφπ)).coh b)
        (∏ J ∈ S, (Polynomial.X - Polynomial.C (e * c (∏ i ∈ J, t i)))) (π _ b z) = π _ b z' := by
  induction S using Finset.induction_on with
  | empty =>
    intro g g' hg' z hz
    obtain rfl : g' = g := funext fun s => by rw [hg', Finset.prod_empty, one_smul]
    exact ⟨z, hz, by simp⟩
  | insert J S hJ ih =>
    intro g g' hg' z hz
    obtain ⟨z1, h1, h1'⟩ := ih g _ (fun s => rfl) z hz
    obtain ⟨z2, h2, h2'⟩ := step pr M c y t e hv hφπ hyφ b (e * c (∏ i ∈ J, t i)) _ g'
      (fun s => by rw [hg', Finset.prod_insert hJ, mul_smul]) z1 h1
    refine ⟨z2, h2, ?_⟩
    rw [Finset.prod_insert hJ, map_mul, Module.End.mul_apply, h1', map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      LinearMap.sub_apply, Module.algebraMap_end_apply]
    exact h2'
end WeightedShifting.WeightAnnihilationStep
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open ArithmeticGroupCohomology (IsCob IsCoc)
noncomputable section
namespace WeightedShifting.MonomialCochainAnnihilation
open LambdaModuleCoboundary KernelRestrictionCocycles WeightAnnihilationStep ArithmeticGroupCohomology.HochschildSerrePairMaps ArithmeticGroupCohomology.HochschildSerreNaturality
variable {T Λ Γ Q : Type} [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (pr : Γ →* Q) (M : Rep T Q) (c : Λ → T)
  {R : ℕ} (y : Γ → Fin R → Λ) (t : Fin R → Λ) (e : T) {φ : Γ →* Γ}
theorem wtZero {b : ℕ} (g : (Fin b → Fin R) → M.V)
    (hg : ∀ s, StrictMono s → g s = 0) : wt pr M c y g = 0 := by
  funext γ
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [hg s (Finset.mem_filter.1 hs).2, smul_zero]
theorem subsetProduct_polynomial_annihilates (hv : Via c M.V) (hφπ : ∀ γ, pr (φ γ) = pr γ) (hyφ : ∀ γ i, y (φ γ) i = t i * y γ i)
    (hB : HasMonomialCohomologyBasis Λ pr.ker y) (b : ℕ) (v : groupCohomology (restrictionToKernel pr M) b) :
    Polynomial.aeval ((restrictPair pr.ker (hker pr hφπ) (fP pr M e hφπ)).coh b)
      (∏ I ∈ Finset.univ.filter (fun I : Finset (Fin R) => I.card = b),
        (Polynomial.X - Polynomial.C (e * c (∏ i ∈ I, t i)))) v = 0 := by
  induction v using groupCohomology_induction_on with
  | h z =>
  let _ := lamMod c hv
  obtain ⟨f0, hf0⟩ := (hB M.V b).2 (iCocycles (restrictionToKernel pr M) b z : (Fin b → pr.ker) → M.V) (isCocycle_trivial_of_restrict pr M c hv b _ (isCocycle_iCocycles _ b z))
  have hcob : IsCob (restrictionToKernel pr M) b ((iCocycles _ b z : (Fin b → pr.ker) → M.V) - wt pr M c y f0) :=
    cobTr pr M c hv b _ hf0
  have hW : IsCoc (restrictionToKernel pr M) b (wt pr M c y f0) := by
    have e1 := isCocycle_iCocycles _ b z
    have e2 := isCocycle_of_isCoboundary _ b _ hcob
    unfold IsCoc at e1 e2 ⊢
    rw [map_sub, e1, zero_sub, neg_eq_zero] at e2
    exact e2
  let z0 : cocycles (restrictionToKernel pr M) b := cocyclesMk (wt pr M c y f0) hW
  have hz0 : π _ b z = π _ b z0 := by
    rw [← sub_eq_zero, ← map_sub]
    apply piCob
    rw [map_sub, iCocycles_mk]
    exact hcob
  rw [hz0]
  obtain ⟨z', h', h''⟩ := prodStep pr M c y t e hv hφπ hyφ b _ f0 _ (fun s => rfl) z0 (iCocycles_mk _ _)
  rw [h'']
  have hz' : z' = 0 := by
    apply (ModuleCat.mono_iff_injective (iCocycles (restrictionToKernel pr M) b)).1 inferInstance
    rw [map_zero, h']
    refine wtZero pr M c y _ fun s hs => ?_
    rw [Finset.prod_eq_zero (i := Finset.univ.image s), zero_smul]
    · rw [Finset.mem_filter, Finset.card_image_of_injective _ hs.injective]
      simp
    · rw [Finset.prod_image fun a _ a' _ h => hs.injective h, sub_self]
  rw [hz', map_zero]
end WeightedShifting.MonomialCochainAnnihilation
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting
namespace WeightAnnihilationCohomology
open AnnihilatingPolynomialProduct PolynomialActionCohomology WeightAnnihilationStep MonomialCochainAnnihilation ArithmeticGroupCohomology.HochschildSerrePairMaps ArithmeticGroupCohomology.HochschildSerreNaturality
variable {T Λ Γ Q : Type} [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (pr : Γ →* Q) (M : Rep T Q) (e : T) {φ : Γ →* Γ}
theorem quotient_map_ker_eq_self (hφπ : ∀ γ, pr (φ γ) = pr γ) (x : Γ ⧸ pr.ker) : QuotientGroup.map pr.ker pr.ker φ (hker pr hφπ) x = x := by
  induction x using QuotientGroup.induction_on with
  | H γ =>
    rw [QuotientGroup.map_mk]
    exact QuotientGroup.eq.2 (by rw [MonoidHom.mem_ker, map_mul, map_inv, hφπ, inv_mul_cancel])
theorem regroup {R : ℕ} (n : ℕ) (F : Finset (Fin R) → Polynomial T) :
    ∏ I ∈ Finset.univ.filter (fun I : Finset (Fin R) => I.card ≤ n), F I =
      ∏ b ∈ Finset.range (n + 1), ∏ I ∈ Finset.univ.filter (fun I : Finset (Fin R) => I.card = b), F I := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1)) (fun I hI => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
    exact Finset.mem_range.2 (by omega))]
  refine Finset.prod_congr rfl fun b hb => ?_
  have hb' := Finset.mem_range.1 hb
  congr 1
  ext I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
theorem betaEq (hφπ : ∀ γ, pr (φ γ) = pr γ) (n : ℕ)
    (β : groupCohomology (Rep.res pr M) n →ₗ[T] groupCohomology (Rep.res pr M) n)
    (hI : ArithmeticGroupCohomology.Induces φ (Rep.res pr M) (Rep.res pr M) (DistribSMul.toAddMonoidHom M.V e) n β.toAddMonoidHom)
    (x : groupCohomology (Rep.res pr M) n) : β x = (fP pr M e hφπ).coh n x := by
  induction x using groupCohomology_induction_on with
  | h z =>
    obtain ⟨z', hz', hβ⟩ := hI z
    exact hβ.trans (coh_pi (fP pr M e hφπ) n z z' fun x => hz' x).symm
end WeightAnnihilationCohomology
open WeightAnnihilationCohomology AnnihilatingPolynomialProduct PolynomialActionCohomology WeightAnnihilationStep MonomialCochainAnnihilation ArithmeticGroupCohomology.HochschildSerreNaturality in
theorem wtKill_holds : WtKill := by
  intro T Λ Γ Q _ _ _ _ pr R n y A φ t c M e β hsurj hφπ hy hyφ hB hv hI x
  have hβ : β = (fP pr M e hφπ).coh n := LinearMap.ext (betaEq pr M e hφπ n β hI)
  subst hβ
  rw [regroup]
  exact aeval_prod_cohomology_eq_zero pr.ker (hker pr hφπ)
    (fun b => ∏ I ∈ Finset.univ.filter (fun I : Finset (Fin R) => I.card = b),
      (Polynomial.X - Polynomial.C (e * c (∏ i ∈ I, t i)))) n (Rep.res pr M) (fP pr M e hφπ)
    (fun b _ v => polyZero _ (quotient_map_ker_eq_self pr hφπ) (qPair pr.ker (hker pr hφπ) (fP pr M e hφπ) b) _
      (fun w => subsetProduct_polynomial_annihilates pr M c y t e hv hφπ hyφ hB b w) (n - b) v) x
end WeightedShifting
end
end
