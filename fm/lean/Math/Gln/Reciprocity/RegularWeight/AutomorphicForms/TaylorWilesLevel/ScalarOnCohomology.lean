import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.CentralSphericalOperator
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (coefficientModule coefficientCohomology)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.ScalarOnGroupCohomology

theorem hsmul {k : Type} [CommRing k] (K : CochainComplex (ModuleCat.{0} k) ℕ) (t : k) (n : ℕ) :
    HomologicalComplex.homologyMap (t • 𝟙 K) n = t • 𝟙 _ := by
  unfold HomologicalComplex.homologyMap
  have : (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).map (t • 𝟙 K) = t • 𝟙 _ := by
    ext <;> rfl
  rw [this, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
  rfl

variable {k G : Type} [CommRing k] [Group G] (M : Rep.{0} k G)

theorem map_smul_apply (t : k) (n : ℕ) (y : groupCohomology M n) :
    (groupCohomology.map (MonoidHom.id G) (t • 𝟙 M) n).hom y = t • y := by
  have h1 : groupCohomology.cochainsMap (MonoidHom.id G) (t • 𝟙 M) = t • 𝟙 _ := by
    ext i x; rfl
  unfold groupCohomology.map
  rw [h1, hsmul]
  rfl

theorem map_comp_apply (φ ψ : M ⟶ M) (n : ℕ) (y : groupCohomology M n) :
    (groupCohomology.map (MonoidHom.id G) (φ ≫ ψ) n).hom y =
      (groupCohomology.map (MonoidHom.id G) ψ n).hom ((groupCohomology.map (MonoidHom.id G) φ n).hom y) := by
  unfold groupCohomology.map
  rw [groupCohomology.cochainsMap_id_comp, HomologicalComplex.homologyMap_comp]
  rfl

theorem map_one_apply (φ : M ⟶ M) (h : ∀ v, φ.hom v = v) (n : ℕ) (y : groupCohomology M n) :
    (groupCohomology.map (MonoidHom.id G) φ n).hom y = y := by
  have : φ = 𝟙 M := by ext v; exact h v
  subst this
  rw [groupCohomology.map_id]
  rfl

theorem bij_of_inv (t : k) (e : M ⟶ M) (h1 : ∀ v, e.hom (t • v) = v) (h2 : ∀ v, t • e.hom v = v) (n : ℕ) :
    Function.Bijective (fun y : groupCohomology M n => t • y) := by
  have hA : ∀ y : groupCohomology M n, (groupCohomology.map (MonoidHom.id G) e n).hom (t • y) = y := by
    intro y
    rw [← map_smul_apply M t n y, ← map_comp_apply]
    exact map_one_apply M _ (fun v => h1 v) n y
  have hB : ∀ y : groupCohomology M n, t • (groupCohomology.map (MonoidHom.id G) e n).hom y = y := by
    intro y
    rw [← map_smul_apply M t n, ← map_comp_apply]
    exact map_one_apply M _ (fun v => h2 v) n y
  exact ⟨fun y y' h => by rw [← hA y, ← hA y']; exact congrArg _ h, fun y => ⟨_, hB y⟩⟩

theorem pow_fix {T : Type} [CommRing T] (H : ℕ → Type) [∀ j, AddCommGroup (H j)] [∀ j, Module T (H j)] (n : ℕ)
    (D : T) (hf : ∀ j ≤ n, Finite (H j)) (hz : ∀ j, n < j → Subsingleton (H j))
    (hb : ∀ j, Function.Bijective (fun y : H j => D • y)) : ∃ N, 0 < N ∧ ∀ j (y : H j), D ^ N • y = y := by
  classical
  let σ : ∀ j, Equiv.Perm (H j) := fun j => Equiv.ofBijective _ (hb j)
  have hσ : ∀ j k (y : H j), (σ j ^ k) y = D ^ k • y := by
    intro j k
    induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', mul_smul]; rfl
  have ho : ∀ j ≤ n, 0 < orderOf (σ j) := by
    intro j hj
    have := hf j hj
    exact orderOf_pos (σ j)
  refine ⟨∏ j ∈ Finset.range (n + 1), orderOf (σ j), Finset.prod_pos fun j hj => ho j (by
    have := Finset.mem_range.1 hj; omega), fun j y => ?_⟩
  by_cases hj : j ≤ n
  · rw [← hσ]
    have hd : orderOf (σ j) ∣ ∏ j ∈ Finset.range (n + 1), orderOf (σ j) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (by omega))
    rw [orderOf_dvd_iff_pow_eq_one.1 hd]
    rfl
  · have := hz j (by omega)
    exact Subsingleton.elim _ _

section trans
variable {S T 𝒢 Γ N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module S N]
  {L : Level S 𝒢} (a : L.Act T) (c : 𝒢) (hc : ∀ g, c * g = g * c)
include hc

def trC : ArithmeticGroupCohomology.Fn a N →ₗ[T] ArithmeticGroupCohomology.Fn a N where
  toFun f := ⟨fun x => f.val (x * c), fun k g => by
    show f.val (g * k * c) = _
    rw [mul_assoc, ← hc, ← mul_assoc]; exact f.2 k _⟩
  map_add' _ _ := rfl
  map_smul' t f := ArithmeticGroupCohomology.Fn.ext fun x => by
    show ArithmeticGroupCohomology.transl N (a.op t) f.val (x * c) = ArithmeticGroupCohomology.transl N (a.op t) (fun y => f.val (y * c)) x
    have : (fun y => f.val (y * c)) = fun y => f.val (c * y) := funext fun y => by rw [hc]
    rw [this, ArithmeticGroupCohomology.transl_left, hc]

theorem rightTranslation_val (f : ArithmeticGroupCohomology.Fn a N) (x : 𝒢) : (trC a c hc f).val x = f.val (x * c) := rfl

def trHom (ρ : Representation S Γ N) (ι : Γ →* 𝒢) : coefficientModule a ρ ι ⟶ coefficientModule a ρ ι :=
  Rep.ofHom ⟨trC a c hc, fun γ => LinearMap.ext fun F => ArithmeticGroupCohomology.Fn.ext fun g => congrArg (fun x => ρ γ (F.val x)) (mul_assoc _ _ _).symm⟩

omit hc in
theorem bij_coh (ρ : Representation S Γ N) (ι : Γ →* 𝒢) (hc : ∀ g, c * g = g * c) (t : T)
    (ht : ∀ (f : ArithmeticGroupCohomology.Fn a N) x, (t • f).val x = f.val (x * c)) (j : ℕ) :
    Function.Bijective (fun y : coefficientCohomology a ρ ι j => t • y) := by
  have hc' : ∀ g, c⁻¹ * g = g * c⁻¹ := fun g => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc, mul_inv_cancel_right]
  refine bij_of_inv (coefficientModule a ρ ι) t (trHom a c⁻¹ hc' ρ ι) (fun v => ?_) (fun v => ?_) j
  · refine ArithmeticGroupCohomology.Fn.ext (a := a) (N := N) fun x => ?_
    exact (ht v (x * c⁻¹)).trans (congrArg (ArithmeticGroupCohomology.Fn.val v) (inv_mul_cancel_right x c))
  · refine ArithmeticGroupCohomology.Fn.ext (a := a) (N := N) fun x => ?_
    exact (ht (trC a c⁻¹ hc' v) x).trans (congrArg (ArithmeticGroupCohomology.Fn.val v) (mul_inv_cancel_right x c))

end trans
end IntegralDuality.ScalarOnGroupCohomology
end
end
section
open NumberField CharactersWithLocalConditions
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localToAdelicGL)
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting

theorem central_action_unitary_holds : CentralOperatorValueIsUnit := by
  intro L _ _ m l _ E J S E₀ q n Q Y hm hE hJ hF hT d b W A _ x hx D hD
  have hgen : ∀ a : Y.I, IsUnit (x (tY Y (Y.inj a).1.1 m)) := by
    intro a
    have hb : ∀ j, Function.Bijective
        (fun y : AutomorphicCohomology.coefficientCohomology Y.a₁ (NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModPrimePow E b)) (NormFunctor.arithmeticSubgroupEmbedding l J) j => tY Y (Y.inj a).1.1 m • y) :=
      fun j => IntegralDuality.ScalarOnGroupCohomology.bij_coh Y.a₁ (localToAdelicGL _ (UnitaryTraceFormula.tk (Y.inj a).1.1 m m)) (NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModPrimePow E b)) (NormFunctor.arithmeticSubgroupEmbedding l J)
        (IntegralDuality.SphericalCentralCoset.loc_central _) _ (fun f z => IntegralDuality.SphericalCentralCoset.spherical_operator_eq_central_translation Y hm hJ hT a f z) j
    obtain ⟨N, hN, hfix⟩ := IntegralDuality.ScalarOnGroupCohomology.pow_fix (fun j => AutomorphicCohomology.coefficientCohomology Y.a₁ (NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModPrimePow E b)) (NormFunctor.arithmeticSubgroupEmbedding l J) j)
      (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1) (tY Y (Y.inj a).1.1 m)
      (fun j _ => (IntegralDuality.SphericalCentralCoset.fin_coh Y hm hJ hE hT d b W j).1)
      (fun j hj => (IntegralDuality.SphericalCentralCoset.fin_coh Y hm hJ hE hT d b W j).2 hj) hb
    have hann : AnnihilatesCohomology Y W b (tY Y (Y.inj a).1.1 m ^ N - 1) := fun j y => by
      rw [sub_smul, hfix, one_smul, sub_self]
    have h0 := hx _ hann
    rw [map_sub, map_pow, map_one, sub_eq_zero] at h0
    exact (isUnit_pow_iff hN.ne').1 (by rw [h0]; exact isUnit_one)
  induction hD using Submonoid.closure_induction with
  | mem y hy => obtain ⟨a, rfl⟩ := hy; exact hgen a
  | one => rw [map_one]; exact isUnit_one
  | mul y z _ _ hy hz => rw [map_mul]; exact hy.mul hz

end WeightedShifting

end
end
