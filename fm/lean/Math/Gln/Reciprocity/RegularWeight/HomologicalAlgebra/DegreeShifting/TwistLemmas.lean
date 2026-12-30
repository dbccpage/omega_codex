import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CoefficientAnnihilator
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
section
open MvPolynomial
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TwistedSumCongruence
theorem finsum_zero {α M N : Type} [AddCommMonoid M] [AddCommMonoid N] (ψ : M →+ N) (s : Set α) (f : α → M)
    (h : ∀ i ∈ s, ψ (f i) = 0) : ψ (∑ᶠ i ∈ s, f i) = 0 := by
  rw [finsum_mem_def]
  by_cases hf : (Function.support (s.indicator f)).Finite
  · rw [finsum_eq_sum _ hf, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ s
    · rw [Set.indicator_of_mem hi]; exact h i hi
    · rw [Set.indicator_of_notMem hi, map_zero]
  · rw [finsum_of_infinite_support hf, map_zero]
variable {S 𝒢 : Type} [CommRing S] [Group 𝒢]
theorem twist_sum {α : Type} (ν : 𝒢 →* Sˣ) (c : S) (s : Set α) (g : α → 𝒢) (hc : ∀ i ∈ s, (ν (g i) : S) = c) :
    AutomorphicCohomology.CharacterTwistCohomology.twist ν (∑ᶠ i ∈ s, MonoidAlgebra.single (g i) (1 : S)) =
      c • ∑ᶠ i ∈ s, MonoidAlgebra.single (g i) (1 : S) := by
  have key := finsum_zero ((AutomorphicCohomology.CharacterTwistCohomology.twist ν).toRingHom.toAddMonoidHom -
    DistribSMul.toAddMonoidHom (MonoidAlgebra S 𝒢) c) s (fun i => MonoidAlgebra.single (g i) (1 : S))
    (fun i hi => by
      show AutomorphicCohomology.CharacterTwistCohomology.twist ν (MonoidAlgebra.single (g i) 1) - c • MonoidAlgebra.single (g i) (1 : S) = 0
      rw [AutomorphicCohomology.CharacterTwistCohomology.twist_single, MonoidAlgebra.smul_single, hc i hi, one_mul, smul_eq_mul, mul_one, sub_self])
  exact sub_eq_zero.1 key
theorem cong_poly {σ : Type} {L : Level S 𝒢} (a₁ a₂ : L.Act (MvPolynomial σ S))
    (f : MvPolynomial σ S →ₐ[S] MvPolynomial σ S) (h : ∀ x, a₁.op (X x) - a₂.op (f (X x)) ∈ L.ideal)
    (t : MvPolynomial σ S) : a₁.op t - a₂.op (f t) ∈ L.ideal := by
  induction t using MvPolynomial.induction_on with
  | C c =>
    have h1 := a₁.alg c
    have h2 := a₂.alg c
    have hf : f (C c) = C c := f.commutes c
    rw [hf]
    have := sub_mem h1 h2
    rw [MvPolynomial.algebraMap_eq] at this
    simpa using this
  | add p q hp hq =>
    have h1 := a₁.add p q
    have h2 := a₂.add (f p) (f q)
    rw [map_add]
    convert add_mem (sub_mem h1 h2) (add_mem hp hq) using 1
    abel
  | mul_X p x hp =>
    have h1 := a₁.mul p (X x)
    have h2 := a₂.mul (f p) (f (X x))
    have h3 : (a₁.op p - a₂.op (f p)) * a₁.op (X x) ∈ L.ideal := a₁.mem (X x) _ hp
    have h4 : a₂.op (f p) * (a₁.op (X x) - a₂.op (f (X x))) ∈ L.ideal := L.ideal.mul_mem_left _ (h x)
    rw [map_mul]
    convert add_mem (sub_mem h1 h2) (add_mem h3 h4) using 1
    noncomm_ring
end TwistedSumCongruence
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.CokernelPullbackInjective
open ArithmeticGroupCohomology.HochschildSerrePairMaps WeightedShifting.CohomologyVanishingBijection

section gen
variable {T Γ : Type} [CommRing T] [Group Γ] {A B : Rep T Γ}

def cokernelShortExact (φ : EquivariantRepMap (MonoidHom.id Γ) A B) (h : Function.Injective φ.l) : RepShortExact A B (cokernelRep₂ φ) where
  i := φ
  p := ⟨(LinearMap.range φ.l).mkQ, fun _ _ => rfl⟩
  inj := h
  ex := LinearMap.exact_map_mkQ_range _
  surj := Submodule.mkQ_surjective _

theorem bij_of_N (N : Subgroup Γ) [N.Normal] (φ : EquivariantRepMap (MonoidHom.id Γ) A B) (h : Function.Injective φ.l)
    (hN : ∀ b, Function.Bijective ((φ.res N.subtype).coh b)) (n : ℕ) : Function.Bijective (φ.coh n) := by
  refine bij_of_zero (cokernelShortExact φ h) (fun m => zero_of_N N _ (fun b => ?_) m) n
  exact zero_of_bij ((cokernelShortExact φ h).res N.subtype) hN b

theorem induces (φ : EquivariantRepMap (MonoidHom.id Γ) A B) (n : ℕ) (z : cocycles A n) :
    ∃ z' : cocycles B n, (∀ γ, (iCocycles B n z' : (Fin n → Γ) → B.V) γ =
      φ.l ((iCocycles A n z : (Fin n → Γ) → A.V) fun i => γ i)) ∧ φ.coh n (π A n z) = π B n z' := by
  refine ⟨cocyclesMap (MonoidHom.id Γ) φ.hom n z, fun γ => ?_, π_map_apply _ _ n z⟩
  have := congr($(HomologicalComplex.cyclesMap_i (cochainsMap (MonoidHom.id Γ) φ.hom) n).hom z)
  exact congrFun this γ
end gen

section pull
variable {S T Λ ΓP ΓM 𝔊 𝔐 N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ΓP] [Group ΓM]
  [Group 𝔊] [Group 𝔐] [AddCommGroup N] [Module S N] (ιP : ΓP →* 𝔊) (ιM : ΓM →* 𝔐) (π : ΓP →* ΓM) (pr : 𝔊 →* 𝔐)
  (K : Subgroup 𝔊) (aP : (ArithmeticGroupCohomology.Level.triv S K).Act T) (aM : (ArithmeticGroupCohomology.Level.triv S (K.map pr)).Act T)
  (ρ : Representation S ΓM N)

theorem transl_pull (x : MonoidAlgebra S 𝔊) (f : 𝔐 → N) (g : 𝔊) :
    ArithmeticGroupCohomology.transl N (MonoidAlgebra.mapDomain pr x) f (pr g) = ArithmeticGroupCohomology.transl N x (fun y => f (pr y)) g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [MonoidAlgebra.mapDomain_add, hs, ht]
  | single h c => simp [MonoidAlgebra.mapDomain_single, ArithmeticGroupCohomology.transl_single]

def functionPullback (f : ArithmeticGroupCohomology.Fn aM N) : ArithmeticGroupCohomology.Fn aP N :=
  ⟨fun g => f.val (pr g), fun k g => by
    have := f.2 ⟨pr k, Subgroup.mem_map_of_mem pr k.2⟩ (pr g)
    simpa [ArithmeticGroupCohomology.Level.triv, ArithmeticGroupCohomology.Fn.val] using this⟩

variable {pr K aP aM} in
def functionPullbackLinear (hop : ∀ t, aM.op t - MonoidAlgebra.mapDomain pr (aP.op t) ∈ (ArithmeticGroupCohomology.Level.triv S (K.map pr)).ideal) :
    ArithmeticGroupCohomology.Fn aM N →ₗ[T] ArithmeticGroupCohomology.Fn aP N where
  toFun := functionPullback pr K aP aM
  map_add' f f' := ArithmeticGroupCohomology.Fn.ext fun g => rfl
  map_smul' t f := ArithmeticGroupCohomology.Fn.ext fun g => by
    show ArithmeticGroupCohomology.transl N (aM.op t) f.val (pr g) = ArithmeticGroupCohomology.transl N (aP.op t) (fun y => f.val (pr y)) g
    have := ArithmeticGroupCohomology.Level.Act.congr N (hop t) f.2
    exact (congrFun this (pr g)).trans (transl_pull pr _ _ g)

variable {ιP ιM π pr K aP aM} in
def pullR (hc : ∀ γ, pr (ιP γ) = ιM (π γ))
    (hop : ∀ t, aM.op t - MonoidAlgebra.mapDomain pr (aP.op t) ∈ (ArithmeticGroupCohomology.Level.triv S (K.map pr)).ideal) :
    EquivariantRepMap π (AutomorphicCohomology.coefficientModule aM ρ ιM) (AutomorphicCohomology.coefficientModule aP (ρ.comp π) ιP) where
  l := functionPullbackLinear hop
  h γ f := ArithmeticGroupCohomology.Fn.ext (a := aP) fun g => by
    show ρ (π γ) (ArithmeticGroupCohomology.Fn.val (a := aM) f ((ιM (π γ))⁻¹ * pr g)) =
      ρ (π γ) (ArithmeticGroupCohomology.Fn.val (a := aM) f (pr ((ιP γ)⁻¹ * g)))
    rw [map_mul, map_inv, hc]

variable {ιP ιM π pr K aP aM} in
def functionPullbackIntertwining (hc : ∀ γ, pr (ιP γ) = ιM (π γ))
    (hop : ∀ t, aM.op t - MonoidAlgebra.mapDomain pr (aP.op t) ∈ (ArithmeticGroupCohomology.Level.triv S (K.map pr)).ideal) :
    EquivariantRepMap (MonoidHom.id ΓP) (Rep.res π (AutomorphicCohomology.coefficientModule aM ρ ιM)) (AutomorphicCohomology.coefficientModule aP (ρ.comp π) ιP) :=
  ⟨functionPullbackLinear hop, fun γ f => ArithmeticGroupCohomology.Fn.ext (a := aP) fun g => by
    show ρ (π γ) (ArithmeticGroupCohomology.Fn.val (a := aM) f ((ιM (π γ))⁻¹ * pr g)) =
      ρ (π γ) (ArithmeticGroupCohomology.Fn.val (a := aM) f (pr ((ιP γ)⁻¹ * g)))
    rw [map_mul, map_inv, hc]⟩

variable {pr K aP aM} in
theorem pull_inj (hs : Function.Surjective pr)
    (hop : ∀ t, aM.op t - MonoidAlgebra.mapDomain pr (aP.op t) ∈ (ArithmeticGroupCohomology.Level.triv S (K.map pr)).ideal) :
    Function.Injective (functionPullbackLinear (N := N) hop) := fun f f' h => ArithmeticGroupCohomology.Fn.ext fun m => by
  obtain ⟨g, rfl⟩ := hs m
  exact congrArg (fun F : ArithmeticGroupCohomology.Fn aP N => F.val g) h

end pull


end WeightedShifting.CokernelPullbackInjective
end
end
section
open CategoryTheory
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting.LocalComparisonStatement
def Loc : Prop := ∀ (S T Λ ΓP ΓM 𝔊 𝔐 N : Type) [CommRing S] [CommRing T] [Algebra S T] [CommRing Λ] [Group ΓP] [Group ΓM]
  [Group 𝔊] [Group 𝔐] [AddCommGroup N] [Module S N] (ιP : ΓP →* 𝔊) (ιM : ΓM →* 𝔐) (π : ΓP →* ΓM) (pr : 𝔊 →* 𝔐)
  (K : Subgroup 𝔊) (p k R : ℕ) (y : ΓP → Fin R → Λ) (φ : Λ → S) (aP : (ArithmeticGroupCohomology.Level.triv S K).Act T)
  (aM : (ArithmeticGroupCohomology.Level.triv S (K.map pr)).Act T) (ρ : Representation S ΓM N), p.Prime → (p : Λ) ^ k = 0 → Via φ N →
  ∀ (hD : ParabolicLeviDatum ιP ιM π pr K p y)
    (hop : ∀ t, aM.op t - MonoidAlgebra.mapDomain pr (aP.op t) ∈ (ArithmeticGroupCohomology.Level.triv S (K.map pr)).ideal) (b : ℕ),
    Function.Bijective (((CokernelPullbackInjective.functionPullbackIntertwining ρ hD.cmp hop).res π.ker.subtype).coh b)
end WeightedShifting.LocalComparisonStatement
end
end
