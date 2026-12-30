import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.SplitPolynomialNorms
import Gln.Reciprocity.RegularWeight.Families.Classicality.CommutativeSquares
import Gln.Reciprocity.RegularWeight.Families.Classicality.IsogeniesOfTowers
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.QuotientOfProduct
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RestrictionAndNorms
section

open ChangeOfWeight CategoryTheory
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace KilledModuleQuasiIsoStatements
def HochschildSerreAcyclic : Prop := ∀ (T Γ Γ' Y Y' : Type) [CommRing T] [Group Γ] [Group Γ'] [MulAction Γ Y'] [MulAction Γ' Y] (π : Γ →* Γ')
  (s : Γ' →* Γ) (𝒜' ℬ' : InvariantDownwardFamily Γ Y') (𝒜 ℬ : InvariantDownwardFamily Γ' Y) (N : Rep.{0} T Γ), Classicality.Infl π s 𝒜' ℬ' 𝒜 ℬ →
  (∀ b, Subsingleton (Classicality.ComplexCohomology (Classicality.uC π N) b)) → ∀ j, Subsingleton (Classicality.ComplexCohomology (Classicality.cyC 𝒜' ℬ' N) j)
def QuasiIsoOfKernelBijective : Prop := ∀ (T Γ Γ' Y Y' : Type) [CommRing T] [Group Γ] [Group Γ'] [MulAction Γ Y'] [MulAction Γ' Y] (π : Γ →* Γ')
  (s : Γ' →* Γ) (𝒜' ℬ' : InvariantDownwardFamily Γ Y') (𝒜 ℬ : InvariantDownwardFamily Γ' Y) (N N' : Rep.{0} T Γ) (f : N ⟶ N'), Classicality.Infl π s 𝒜' ℬ' 𝒜 ℬ →
  Function.Injective f.hom →
  (∀ b, Function.Bijective ((groupCohomology.functor T π.ker b).map ((Rep.resFunctor π.ker.subtype).map f)).hom) →
  ∀ j, Function.Bijective (Classicality.hm (Classicality.coefficientChangeMap 𝒜' ℬ' f) j)
def KernelCochainComparison : Prop := ∀ (T Γ Γ' : Type) [CommRing T] [Group Γ] [Group Γ'] (π : Γ →* Γ') (N N' : Rep.{0} T Γ) (f : N ⟶ N') (b : ℕ),
  Function.Bijective ((groupCohomology.functor T π.ker b).map ((Rep.resFunctor π.ker.subtype).map f)).hom ↔
    Function.Bijective (Classicality.hm (Classicality.uM π f 1) b)
def BijectiveOnAnnihilatedModules : Prop := Classicality.T.ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (O' A Z₁ σ : Type) [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (Classicality.hU l S Jt) Z₁] [MulAction (siegel L) Z₁]
    (b : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt) → Z₁) (J : Ideal A) (h : ℕ) (η : Fin h → A) (c : ℕ → Classicality.PlaceRankIndex q (2 * Rank.r) → Fin h → Classicality.LaurentRingAtQ O' q (2 * Rank.r))
    (Pk₁ : Classicality.CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₀ : Classicality.CochainPackage 𝒬t J (siegel L) (Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)) η c) τC τ
    (P : Classicality.HeckeMonoidDatum (UUq L) (Lc.G (2 * Rank.r)) σ), Classicality.IsUnipotentQuotient _ 𝒢.prA Z₁ b → (∀ a, η a ∈ J) →
    (l : A) ∈ J → Classicality.IsKernelInducedMap Pk₁ Pk₀ (fun z => {b z}) τC τ → Classicality.UnitaryDataAtPrime l 𝒢.jU Jt P → (∀ n r, Classicality.IsIntertwined τ n r r) →
    ∀ n (a : FiniteCoefficientModule A (P.comapGlobalGroup (siegel L).subtype).bare.Δ)
      (f : Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a ⟶ Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a),
    (Pk₁.𝒟.I • ⊤ : Submodule A a.X) = ⊥ →
    (∀ (v : Classicality.IndS (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a) g,
      (show Classicality.IndS (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a from f.hom v).1 g = τ n _ (v.1 g)) →
    ∀ j, Function.Bijective ((groupCohomology.functor _ 𝒢.π.ker j).map ((Rep.resFunctor 𝒢.π.ker.subtype).map f)).hom
end KilledModuleQuasiIsoStatements
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace InflatedFamilies
section glob
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] {Lc : Classicality.LocalDataAtPrime l O E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* AdelicSymplecticBasics.Fv L (pv v)} (𝒢 : Classicality.Glob Lc pv κ)

theorem projection_section_apply (γ : GLq L Rank.r) : 𝒢.π (𝒢.s γ) = γ := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  apply FaithfulSMul.algebraMap_injective L (AutomorphicRepresentationsGL.FiniteAdeles₄ L)
  rw [𝒢.hπ]
  have h2 := 𝒢.isSiegelProjectionA (𝒢.sA (ArithmeticGroupCohomology.rationalToAdelicGL₅ L Rank.r γ)) i j
  rw [(𝒢.hsA _).1] at h2
  have h3 := congrArg (fun x : UUa L => UnitaryLift.mat x (.inl i) (.inl j)) (𝒢.hs γ)
  exact h3.trans h2.symm

theorem inflation_proper_subspaces : Classicality.Infl 𝒢.π 𝒢.s InvariantDownwardFamily.all (Classicality.bdP 𝒢.π) (InvariantDownwardFamily.all : InvariantDownwardFamily (GLq L Rank.r) (RepresentationLines (stdRep L (Fin Rank.r))))
    (InvariantSubspaceFamily.prop (stdRep L (Fin Rank.r))).spanDownwardFamily where
  sec := projection_section_apply 𝒢
  ex := ⟨Equiv.refl (Classicality.SiegelLinesAndSubspaces 𝒢.π), fun _ _ => rfl, fun _ => Iff.rfl, fun A =>
    Iff.of_eq (congrArg (InvariantSubspaceFamily.prop (stdRep L (Fin Rank.r))).spanDownwardFamily.mem (Set.image_id A).symm)⟩
theorem inflation_no_boundary : Classicality.Infl (Y' := Classicality.SiegelLinesAndSubspaces 𝒢.π) 𝒢.π 𝒢.s InvariantDownwardFamily.all InvariantDownwardFamily.emp
    (InvariantDownwardFamily.all : InvariantDownwardFamily (GLq L Rank.r) (RepresentationLines (stdRep L (Fin Rank.r)))) InvariantDownwardFamily.emp where
  sec := projection_section_apply 𝒢
  ex := ⟨Equiv.refl _, fun _ _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
end glob
end InflatedFamilies
end IntegralDuality
end
end
section

open CategoryTheory Filter

noncomputable section
namespace IntegralDuality
namespace HochschildSerreAcyclicity
section
variable {T Γ : Type} [CommRing T] [Group Γ]
def cTw (N : Rep.{0} T Γ) : Classicality.RepTower (fun _ : ℕ => T) Γ where
  N _ _ := N
  tr _ _ _ _ := 𝟙 N
  tr_id _ _ _ := rfl
  tr_tr _ _ _ _ _ _ _ := rfl
end

theorem hsA : KilledModuleQuasiIsoStatements.HochschildSerreAcyclic := by
  intro T Γ Γ' Y Y' _ _ _ _ _ π s 𝒜' ℬ' 𝒜 ℬ N hI hU j
  obtain ⟨Q, Q', Ac, h0, h1, h2, h3⟩ := Classicality.ladderExists_holds (fun _ : ℕ => T) (pure 0) Γ Γ' Y Y' π s 𝒜' ℬ' 𝒜 ℬ (cTw N) hI
  have hL := Classicality.LevelShortExact.sesLv (fun _ : ℕ => T) (pure 0)
  have hG : ∀ b j, Classicality.DegreewiseTowerProperties.CohomologyVanishesInDegree (pure 0) (((cTw N).uH π s b).cy 𝒜 ℬ) j := by
    intro b j i
    refine Filter.Eventually.of_forall fun n => ?_
    have : Subsingleton (Classicality.ComplexCohomology (Classicality.uC π N) b) := hU b
    have : Subsingleton ((Classicality.uH π s N b).V) := (inferInstance : Subsingleton (Classicality.ComplexCohomology (Classicality.uC π N) b))
    have hX : ∀ k, Subsingleton ((Classicality.cyC 𝒜 ℬ (Classicality.uH π s N b)).X k) := fun k =>
      ⟨fun x y => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩
    show Subsingleton (Classicality.ComplexCohomology (Classicality.cyC 𝒜 ℬ (Classicality.uH π s N b)) j)
    have := hX j
    exact ⟨fun x y => by
      induction x using Submodule.Quotient.induction_on
      induction y using Submodule.Quotient.induction_on
      congr 1; exact Subtype.ext (Subsingleton.elim _ _)⟩
  have hQ : ∀ j b, Classicality.DegreewiseTowerProperties.CohomologyVanishesInDegree (pure 0) (Q b) j := by
    intro j
    induction j with
    | zero => intro b; exact ((hL _ _ _ (h1 b)).2.2 (h3 b)).1
    | succ j ih =>
      intro b
      exact (((hL _ _ _ (h1 b)).2.2 (h3 b)).2 j).2 ((hL _ _ _ (h2 b)).2.1 j (hG (b + 1) j) (ih (b + 1)))
  have hT := (hL _ _ _ h0).2.1 j (hG 0 j) (hQ j 0) 0
  exact (Filter.eventually_pure.1 hT)
end HochschildSerreAcyclicity
end IntegralDuality
end
end
section

open CategoryTheory ChangeOfWeight
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace CokernelExactness
section gen
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] (𝒜 ℬ : InvariantDownwardFamily Γ Y) {M M' Q : Rep.{0} T Γ}

theorem lift (r : ∀ n, (Fin (n + 1) → Y) → Γ) (hr : ∀ n (δ : Γ) y, r n (δ • y) = δ * r n y) (u : M' ⟶ Q)
    (hu : Function.Surjective u.hom) (n : ℕ) (d : coch 𝒜 ℬ Q n) : ∃ c : coch 𝒜 ℬ M' n, ∀ y, u.hom (c.1 y) = d.1 y := by
  let s : Q.V → M'.V := fun x => if x = 0 then 0 else Function.surjInv hu x
  have hs0 : s 0 = 0 := if_pos rfl
  have hs : ∀ x, u.hom (s x) = x := fun x => by
    by_cases hx : x = 0
    · subst hx; rw [hs0, map_zero]
    · simp only [s, if_neg hx]; exact Function.surjInv_eq hu x
  have key : ∀ y : Fin (n + 1) → Y, (r n y)⁻¹ • y = (r n y)⁻¹ • y := fun _ => rfl
  refine ⟨⟨fun y => M'.ρ (r n y) (s (d.1 ((r n y)⁻¹ • y))), fun δ y => ?_, fun y hy => ?_⟩, fun y => ?_⟩
  · show M'.ρ (r n (δ • y)) (s (d.1 ((r n (δ • y))⁻¹ • δ • y))) = M'.ρ δ (M'.ρ (r n y) (s (d.1 ((r n y)⁻¹ • y))))
    rw [hr, mul_inv_rev, mul_smul, inv_smul_smul, map_mul, Module.End.mul_apply]
  · show M'.ρ (r n y) (s (d.1 ((r n y)⁻¹ • y))) = 0
    have : ¬ 𝒜.mem (Set.range ((r n y)⁻¹ • y)) ∨ ℬ.mem (Set.range ((r n y)⁻¹ • y)) := by
      rwa [𝒜.smul_iff, ℬ.smul_iff]
    rw [d.2.2 _ this, hs0, map_zero]
  · show u.hom (M'.ρ (r n y) (s (d.1 ((r n y)⁻¹ • y)))) = d.1 y
    rw [Rep.hom_comm_apply, hs, ← d.2.1, smul_inv_smul]

theorem exact (f : M ⟶ M') (hf : Function.Injective f.hom) (u : M' ⟶ Q) (hex : ∀ v, u.hom v = 0 → ∃ w, f.hom w = v)
    (n : ℕ) (c' : coch 𝒜 ℬ M' n) (h : ∀ y, u.hom (c'.1 y) = 0) : ∃ c : coch 𝒜 ℬ M n, ∀ y, f.hom (c.1 y) = c'.1 y := by
  choose w hw using fun y => hex _ (h y)
  refine ⟨⟨w, fun δ y => hf ?_, fun y hy => hf ?_⟩, hw⟩
  · rw [hw, Rep.hom_comm_apply, hw, c'.2.1]
  · rw [hw, c'.2.2 y hy, map_zero]
end gen

section cok
variable {T Γ : Type} [CommRing T] [Group Γ] {N N' : Rep.{0} T Γ} (f : N ⟶ N')
def rng : Submodule T N'.V := LinearMap.range f.hom.toLinearMap
theorem rng_inv (γ : Γ) : ∀ v ∈ rng f, N'.ρ γ v ∈ rng f := by
  rintro _ ⟨w, rfl⟩
  exact ⟨N.ρ γ w, Rep.hom_comm_apply f γ w⟩
def cokernelRep : Rep.{0} T Γ := Rep.of (X := N'.V ⧸ rng f)
  { toFun := fun γ => Submodule.mapQ _ _ (N'.ρ γ) (rng_inv f γ)
    map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp)
    map_mul' := fun x y => Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp) }
def qR : N' ⟶ cokernelRep f := Rep.ofHom ⟨(rng f).mkQ, fun γ => LinearMap.ext fun v => rfl⟩
theorem qR_surj : Function.Surjective (qR f).hom := Submodule.mkQ_surjective _
theorem qR_ex (v : N'.V) (h : (qR f).hom v = 0) : ∃ w, f.hom w = v := (Submodule.Quotient.mk_eq_zero _).1 h
theorem qR_f (w : N.V) : (qR f).hom (f.hom w) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
end cok
end CokernelExactness
end IntegralDuality
end
end
section

open CategoryTheory ChangeOfWeight
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace KernelQuasiIsoReduction
section
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : InvariantDownwardFamily Γ Y)

theorem coefficientChangeMap_val₂ {N N' : Rep.{0} T Γ} (u : N ⟶ N') (j : ℕ) (c : (Classicality.cyC 𝒜 ℬ N).X j) (y) :
    ((Classicality.coefficientChangeMap 𝒜 ℬ u).f j c).1 y = u.hom (c.1 y) := by
  show (if 𝒜.fr.mem (Set.range y) then u.hom (c.1 fun i => y i) else 0) = _
  split_ifs with h
  · rfl
  · rw [c.2.2 y (Or.inl h), map_zero]

theorem cochainMap_shortExact {N N' Q : Rep.{0} T Γ} (f : N ⟶ N') (g : N' ⟶ Q) (hf : Function.Injective f.hom)
    (hg : Function.Surjective g.hom) (hgf : ∀ w, g.hom (f.hom w) = 0) (hex : ∀ v, g.hom v = 0 → ∃ w, f.hom w = v) (j : ℕ) :
    Function.Injective ((Classicality.coefficientChangeMap 𝒜 ℬ f).f j) ∧ Function.Surjective ((Classicality.coefficientChangeMap 𝒜 ℬ g).f j) ∧
      LinearMap.range ((Classicality.coefficientChangeMap 𝒜 ℬ f).f j) = LinearMap.ker ((Classicality.coefficientChangeMap 𝒜 ℬ g).f j) := by
  refine ⟨fun c c' h => Subtype.ext (funext fun y => hf ?_), fun d => ?_, ?_⟩
  · rw [← coefficientChangeMap_val₂, ← coefficientChangeMap_val₂, h]
  · obtain ⟨c, hc⟩ := CokernelExactness.lift 𝒜.fr ℬ.fr (fun _ y => (y 0).1) (fun _ _ _ => rfl) g hg j d
    exact ⟨c, Subtype.ext (funext fun y => (coefficientChangeMap_val₂ 𝒜 ℬ g j c y).trans (hc y))⟩
  · ext c'
    constructor
    · rintro ⟨c, rfl⟩
      exact Subtype.ext (funext fun y =>
        (coefficientChangeMap_val₂ 𝒜 ℬ g j _ y).trans ((congrArg g.hom (coefficientChangeMap_val₂ 𝒜 ℬ f j c y)).trans (hgf _)))
    · intro h
      have h' : ∀ y, g.hom (c'.1 y) = 0 := fun y => by
        have e := congrArg (fun x : (Classicality.cyC 𝒜 ℬ Q).X j => x.1 y) (LinearMap.mem_ker.1 h)
        exact (coefficientChangeMap_val₂ 𝒜 ℬ g j c' y).symm.trans e
      obtain ⟨c, hc⟩ := CokernelExactness.exact 𝒜.fr ℬ.fr f hf g hex j c' h'
      exact ⟨c, Subtype.ext (funext fun y => (coefficientChangeMap_val₂ 𝒜 ℬ f j c y).trans (hc y))⟩
end

section
variable {T Γ Γ' : Type} [CommRing T] [Group Γ] [Group Γ'] (π : Γ →* Γ')

theorem uM_one_f_apply {N N' : Rep.{0} T Γ} (u : N ⟶ N') (j : ℕ) (v : (Classicality.uC π N).X j) (y) :
    ((Classicality.uM π u 1).f j v).1 y = u.hom (v.1 y) := by
  rw [Classicality.conjugationCochainMap_val]; simp [Classicality.cjK]

theorem kernelCochainMap_shortExact {N N' Q : Rep.{0} T Γ} (f : N ⟶ N') (g : N' ⟶ Q) (hf : Function.Injective f.hom)
    (hg : Function.Surjective g.hom) (hgf : ∀ w, g.hom (f.hom w) = 0) (hex : ∀ v, g.hom v = 0 → ∃ w, f.hom w = v) (j : ℕ) :
    Function.Injective ((Classicality.uM π f 1).f j) ∧ Function.Surjective ((Classicality.uM π g 1).f j) ∧
      LinearMap.range ((Classicality.uM π f 1).f j) = LinearMap.ker ((Classicality.uM π g 1).f j) := by
  refine ⟨fun c c' h => Subtype.ext (funext fun y => hf ?_), fun d => ?_, ?_⟩
  · rw [← uM_one_f_apply, ← uM_one_f_apply, h]
  · obtain ⟨c, hc⟩ := CokernelExactness.lift (Γ := π.ker) (Y := π.ker) InvariantDownwardFamily.all InvariantDownwardFamily.emp (fun _ y => y 0) (fun _ _ _ => rfl)
      ((Rep.resFunctor π.ker.subtype).map g) hg j d
    exact ⟨c, Subtype.ext (funext fun y => (uM_one_f_apply π g j c y).trans (hc y))⟩
  · ext c'
    constructor
    · rintro ⟨c, rfl⟩
      exact Subtype.ext (funext fun y =>
        (uM_one_f_apply π g j _ y).trans ((congrArg g.hom (uM_one_f_apply π f j c y)).trans (hgf _)))
    · intro h
      have h' : ∀ y, ((Rep.resFunctor π.ker.subtype).map g).hom (c'.1 y) = 0 := fun y => by
        have e := congrArg (fun x : (Classicality.uC π Q).X j => x.1 y) (LinearMap.mem_ker.1 h)
        exact (uM_one_f_apply π g j c' y).symm.trans e
      obtain ⟨c, hc⟩ := CokernelExactness.exact (Γ := π.ker) (Y := π.ker) InvariantDownwardFamily.all InvariantDownwardFamily.emp ((Rep.resFunctor π.ker.subtype).map f) hf
        ((Rep.resFunctor π.ker.subtype).map g) hex j c' h'
      exact ⟨c, Subtype.ext (funext fun y => (uM_one_f_apply π f j c y).trans (hc y))⟩
end

theorem quasiIsoOfKernelBijective_of_uCmp (hC : KilledModuleQuasiIsoStatements.KernelCochainComparison) : KilledModuleQuasiIsoStatements.QuasiIsoOfKernelBijective := by
  intro T Γ Γ' Y Y' _ _ _ _ _ π s 𝒜' ℬ' 𝒜 ℬ N N' f hI hf hb j
  have hsU := kernelCochainMap_shortExact π f (CokernelExactness.qR f) hf (CokernelExactness.qR_surj f) (CokernelExactness.qR_f f) (CokernelExactness.qR_ex f)
  have hu : ∀ b, Function.Bijective ((Classicality.uM π f 1).hmap b) := fun b => (hC T Γ Γ' π N N' f b).1 (hb b)
  have h3 : ∀ b, Subsingleton (Classicality.ComplexCohomology (Classicality.uC π (CokernelExactness.cokernelRep f)) b) := fun b => AcyclicIffBijective.acyc_of_bij _ _ hsU hu b
  have hQ := HochschildSerreAcyclicity.hsA T Γ Γ' Y Y' π s 𝒜' ℬ' 𝒜 ℬ (CokernelExactness.cokernelRep f) hI h3
  exact AcyclicIffBijective.bij_of_acyc _ _ (cochainMap_shortExact 𝒜' ℬ' f (CokernelExactness.qR f) hf (CokernelExactness.qR_surj f) (CokernelExactness.qR_f f) (CokernelExactness.qR_ex f)) hQ j
end KernelQuasiIsoReduction
end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace RestrictionEquivariance
def castPowQuotient {A : Type} [CommRing A] (J : Ideal A) (X : ModuleCat.{0} A) {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    (moduleReductionFunctor (J ^ k₁)).obj X →+ (moduleReductionFunctor (J ^ k₂)).obj X := by
  subst h; exact AddMonoidHom.id _
theorem castPowQuotient_heq {A : Type} [CommRing A] (J : Ideal A) (X : ModuleCat.{0} A) {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (v : (moduleReductionFunctor (J ^ k₁)).obj X) : HEq (castPowQuotient J X h v) v := by
  subst h; rfl
theorem map_castPowQuotient {A : Type} [CommRing A] (J : Ideal A) {X Y : ModuleCat.{0} A} {k₁ k₂ : ℕ} (h : k₁ = k₂) (φ : X ⟶ Y)
    (v : (moduleReductionFunctor (J ^ k₁)).obj X) : ((moduleReductionFunctor (J ^ k₂)).map φ).hom (castPowQuotient J X h v) = castPowQuotient J Y h (((moduleReductionFunctor (J ^ k₁)).map φ).hom v) := by
  subst h; rfl
theorem castPowQuotient_sum {A : Type} [CommRing A] (J : Ideal A) (X : ModuleCat.{0} A) {k₁ k₂ : ℕ} (h : k₁ = k₂) {ι : Type}
    (s : Multiset ι) (f : ι → (moduleReductionFunctor (J ^ k₁)).obj X) : castPowQuotient J X h (s.map f).sum = (s.map fun i => castPowQuotient J X h (f i)).sum := by
  rw [map_multiset_sum, Multiset.map_map]; rfl

section
variable {A Γ Γ' : Type} [CommRing A] [Group Γ] [Group Γ'] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
theorem inf_map (𝒳 : PrimeToPFunctor A Γ' U R) (π : Γ →* Γ') (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v : ((𝒳.F n).obj X).V) :
    (((𝒳.inf π).F n).map f).hom v = ((𝒳.F n).map f).hom v := rfl
theorem inf_rho (𝒳 : PrimeToPFunctor A Γ' U R) (π : Γ →* Γ') (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (v : ((𝒳.F n).obj X).V) :
    (((𝒳.inf π).F n).obj X).ρ γ v = ((𝒳.F n).obj X).ρ (π γ) v := rfl
end

section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {Λ₂ : AuxiliaryLocalData L l (q + q) U} {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {O' A Z₁ : Type} [CommRing O'] [CommRing A] [Algebra O' A]
  [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] {J : Ideal A} {h h₂ : ℕ} {η : Fin h → A} {η₂ : Fin h₂ → A}
  {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)} {c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r}
  (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂)
  (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (b : OpenSiegelOrbit (hU l S Jt) → Z₁) (hκ : Λ₂.κ = Λ.κ)

theorem sectionPoint_mul_fst_eq (g y : GLa L Rank.r) : (siegelSectionPoint sA (hU l S Jt) (g * y)).1 = (sA g).1 * (sA y).1 := by
  simp [siegelSectionPoint]
abbrev gv (g : AdelicGLBiSet L Rank.r) : GLa L Rank.r := BiActionSet.val (rationalToAdelicGL₅ L Rank.r) (MonoidHom.id _) g
theorem gv_smul_eq_ratGL_mul (γ : GLq L Rank.r) (g : AdelicGLBiSet L Rank.r) : gv (γ • g) = rationalToAdelicGL₅ L Rank.r γ * gv g := rfl
theorem gv_smul₂ (k : GLa L Rank.r) (g : AdelicGLBiSet L Rank.r) : gv (k • g) = gv g * k⁻¹ := rfl
def phi (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk₁.𝒞.F n).obj X).V) : AdelicGLBiSet L Rank.r → CoefficientReduction Λ₂ J n X :=
  fun g => castPowQuotient J X (congrFun hκ n).symm (Pk₁.e n X x (b (siegelSectionPoint sA (hU l S Jt) (gv g))))
theorem phi_add (n : ℕ) (X : ModuleCat.{0} A) (x y : ((Pk₁.𝒞.F n).obj X).V) :
    phi Pk₁ sA b hκ n X (x + y) = phi Pk₁ sA b hκ n X x + phi Pk₁ sA b hκ n X y := by
  funext g; simp only [phi, map_add, Pi.add_apply]
theorem phi_zero (n : ℕ) (X : ModuleCat.{0} A) : phi Pk₁ sA b hκ n X 0 = 0 := by
  funext g; simp only [phi, map_zero, Pi.zero_apply]
variable (hb : ∀ (k : hU l S Jt) z, b (k • z) = k • b z)
  (hL : ∀ n, ∀ k ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)),
    ∃ k' ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), k'.1 = (sA k).1)
include hb hL in
theorem phi_mem (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk₁.𝒞.F n).obj X).V) : ∃ y, Pk₂.e n X y = phi Pk₁ sA b hκ n X x := by
  refine (Pk₂.hC.rng n X _).2 fun k hk g => ?_
  obtain ⟨k', hk', hkk⟩ := hL n k hk
  have e1 : siegelSectionPoint sA (hU l S Jt) (gv (k • g)) = k' • siegelSectionPoint sA (hU l S Jt) (gv g) := by
    apply Subtype.ext
    rw [gv_smul₂, sectionPoint_mul_fst_eq]
    show (sA (gv g)).1 * (sA k⁻¹).1 = (sA (gv g)).1 * k'.1⁻¹
    rw [hkk, map_inv]; rfl
  simp only [phi]
  rw [e1, hb]
  exact congrArg _ ((Pk₁.hC.rng n X _).1 ⟨x, rfl⟩ k' hk' _)
def pre (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk₁.𝒞.F n).obj X).V) : ((Pk₂.𝒞.F n).obj X).V :=
  (phi_mem Pk₁ Pk₂ sA b hκ hb hL n X x).choose
theorem pre_spec (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk₁.𝒞.F n).obj X).V) :
    Pk₂.e n X (pre Pk₁ Pk₂ sA b hκ hb hL n X x) = phi Pk₁ sA b hκ n X x :=
  (phi_mem Pk₁ Pk₂ sA b hκ hb hL n X x).choose_spec
def rC (π : siegel L →* GLq L Rank.r) (n : ℕ) (X : ModuleCat.{0} A) : ((Pk₁.𝒞.F n).obj X).V →+ (((Pk₂.𝒞.inf π).F n).obj X).V where
  toFun x := pre Pk₁ Pk₂ sA b hκ hb hL n X x
  map_zero' := Pk₂.hC.inj n X (by
    show Pk₂.e n X (pre Pk₁ Pk₂ sA b hκ hb hL n X 0) = Pk₂.e n X (0 : ((Pk₂.𝒞.F n).obj X).V)
    rw [pre_spec, phi_zero, map_zero])
  map_add' x y := Pk₂.hC.inj n X (by
    show Pk₂.e n X (pre Pk₁ Pk₂ sA b hκ hb hL n X (x + y)) =
      Pk₂.e n X (pre Pk₁ Pk₂ sA b hκ hb hL n X x + pre Pk₁ Pk₂ sA b hκ hb hL n X y)
    rw [pre_spec, phi_add, map_add, pre_spec, pre_spec])
theorem rC_val (π : siegel L →* GLq L Rank.r) (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk₁.𝒞.F n).obj X).V) :
    Pk₂.e n X (rC Pk₁ Pk₂ sA b hκ hb hL π n X x) = phi Pk₁ sA b hκ n X x :=
  pre_spec Pk₁ Pk₂ sA b hκ hb hL n X x
theorem rC_heq (π : siegel L →* GLq L Rank.r) (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk₁.𝒞.F n).obj X).V) (g : GLa L Rank.r) :
    HEq (Pk₂.e n X (rC Pk₁ Pk₂ sA b hκ hb hL π n X x) g) (Pk₁.e n X x (b (siegelSectionPoint sA _ g))) := by
  rw [rC_val]; exact castPowQuotient_heq _ _ _ _
theorem phi_nat (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v : ((Pk₁.𝒞.F n).obj X).V) (g : AdelicGLBiSet L Rank.r) :
    castPowQuotient J Y (congrFun hκ n).symm (Pk₁.e n Y (((Pk₁.𝒞.F n).map f).hom v) (b (siegelSectionPoint sA (hU l S Jt) (gv g)))) =
      ((moduleReductionFunctor (J ^ Λ₂.κ n)).map f).hom (castPowQuotient J X (congrFun hκ n).symm (Pk₁.e n X v (b (siegelSectionPoint sA (hU l S Jt) (gv g))))) := by
  rw [map_castPowQuotient, Pk₁.hC.nat]
theorem e_rC_naturality (π : siegel L →* GLq L Rank.r) (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v : ((Pk₁.𝒞.F n).obj X).V) :
    Pk₂.e n Y (rC Pk₁ Pk₂ sA b hκ hb hL π n Y (((Pk₁.𝒞.F n).map f).hom v)) =
      Pk₂.e n Y (((Pk₂.𝒞.F n).map f).hom (rC Pk₁ Pk₂ sA b hκ hb hL π n X v)) := by
  funext g
  have h1 := Pk₂.hC.nat n f (rC Pk₁ Pk₂ sA b hκ hb hL π n X v) g
  have h2 := congrFun (rC_val Pk₁ Pk₂ sA b hκ hb hL π n X v) g
  have h3 := congrFun (rC_val Pk₁ Pk₂ sA b hκ hb hL π n Y (((Pk₁.𝒞.F n).map f).hom v)) g
  refine h3.trans (Eq.trans ?_ h1.symm)
  rw [h2]
  exact phi_nat Pk₁ sA b hκ n f v g
theorem rC_nat (π : siegel L →* GLq L Rank.r) (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v : ((Pk₁.𝒞.F n).obj X).V) :
    rC Pk₁ Pk₂ sA b hκ hb hL π n Y (((Pk₁.𝒞.F n).map f).hom v) =
      (((Pk₂.𝒞.inf π).F n).map f).hom (rC Pk₁ Pk₂ sA b hκ hb hL π n X v) :=
  Pk₂.hC.inj n Y (e_rC_naturality Pk₁ Pk₂ sA b hκ hb hL π n f v)
variable (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r)
theorem left_b (hZ : IsUnipotentQuotient _ prA Z₁ b) (hsA : ∀ g, prA (sA g) = g) (π : siegel L →* GLq L Rank.r)
    (hpr : ∀ γ, prA (siegelRationalToAdelic L γ) = rationalToAdelicGL₅ L Rank.r (π γ)) (γ : siegel L) (g : GLa L Rank.r) :
    γ • b (siegelSectionPoint sA (hU l S Jt) g) = b (siegelSectionPoint sA (hU l S Jt) (rationalToAdelicGL₅ L Rank.r (π γ) * g)) := by
  rw [← hZ.left]
  refine (hZ.rel _ _).2 ⟨sA (rationalToAdelicGL₅ L Rank.r (π γ)) * (siegelRationalToAdelic L γ)⁻¹, by rw [map_mul, map_inv, hsA, hpr, mul_inv_cancel], ?_⟩
  apply Subtype.ext
  rw [sectionPoint_mul_fst_eq]
  show _ = (sA (rationalToAdelicGL₅ L Rank.r (π γ)) * (siegelRationalToAdelic L γ)⁻¹).1 * ((siegelRationalToAdelic L γ).1 * (siegelSectionPoint sA (hU l S Jt) g).1)
  simp [siegelSectionPoint, mul_assoc]
theorem phi_rho (hZ : IsUnipotentQuotient _ prA Z₁ b) (hsA : ∀ g, prA (sA g) = g) (π : siegel L →* GLq L Rank.r)
    (hpr : ∀ γ, prA (siegelRationalToAdelic L γ) = rationalToAdelicGL₅ L Rank.r (π γ)) (n : ℕ) (X : ModuleCat.{0} A) (γ : siegel L) (v : ((Pk₁.𝒞.F n).obj X).V)
    (g : AdelicGLBiSet L Rank.r) :
    castPowQuotient J X (congrFun hκ n).symm (Pk₁.e n X (((Pk₁.𝒞.F n).obj X).ρ γ v) (b (siegelSectionPoint sA (hU l S Jt) (gv g)))) =
      castPowQuotient J X (congrFun hκ n).symm (Pk₁.e n X v (b (siegelSectionPoint sA (hU l S Jt) (gv ((π γ)⁻¹ • g))))) := by
  have e : rationalToAdelicGL₅ L Rank.r (π γ⁻¹) * gv g = gv ((π γ)⁻¹ • g) := by
    rw [gv_smul_eq_ratGL_mul, map_inv, map_inv]
  rw [Pk₁.hC.act, left_b sA b prA hZ hsA π hpr]
  exact congrArg (fun z => castPowQuotient J X (congrFun hκ n).symm (Pk₁.e n X v (b (siegelSectionPoint sA (hU l S Jt) z)))) e
theorem e_rC_equivariant (hZ : IsUnipotentQuotient _ prA Z₁ b) (hsA : ∀ g, prA (sA g) = g) (π : siegel L →* GLq L Rank.r)
    (hpr : ∀ γ, prA (siegelRationalToAdelic L γ) = rationalToAdelicGL₅ L Rank.r (π γ)) (n : ℕ) (X : ModuleCat.{0} A) (γ : siegel L) (v : ((Pk₁.𝒞.F n).obj X).V) :
    Pk₂.e n X (rC Pk₁ Pk₂ sA b hκ hb hL π n X (((Pk₁.𝒞.F n).obj X).ρ γ v)) =
      Pk₂.e n X (((Pk₂.𝒞.F n).obj X).ρ (π γ) (rC Pk₁ Pk₂ sA b hκ hb hL π n X v)) := by
  funext g
  have h1 := Pk₂.hC.act n X (π γ) (rC Pk₁ Pk₂ sA b hκ hb hL π n X v) g
  have h2 := congrFun (rC_val Pk₁ Pk₂ sA b hκ hb hL π n X v) ((π γ)⁻¹ • g)
  have h3 := congrFun (rC_val Pk₁ Pk₂ sA b hκ hb hL π n X (((Pk₁.𝒞.F n).obj X).ρ γ v)) g
  refine h3.trans (Eq.trans ?_ (h1.trans h2).symm)
  exact phi_rho Pk₁ sA b hκ prA hZ hsA π hpr n X γ v g
theorem rC_rho (hZ : IsUnipotentQuotient _ prA Z₁ b) (hsA : ∀ g, prA (sA g) = g) (π : siegel L →* GLq L Rank.r)
    (hpr : ∀ γ, prA (siegelRationalToAdelic L γ) = rationalToAdelicGL₅ L Rank.r (π γ)) (n : ℕ) (X : ModuleCat.{0} A) (γ : siegel L) (v : ((Pk₁.𝒞.F n).obj X).V) :
    rC Pk₁ Pk₂ sA b hκ hb hL π n X (((Pk₁.𝒞.F n).obj X).ρ γ v) =
      (((Pk₂.𝒞.inf π).F n).obj X).ρ γ (rC Pk₁ Pk₂ sA b hκ hb hL π n X v) :=
  Pk₂.hC.inj n X (e_rC_equivariant Pk₁ Pk₂ sA b hκ hb hL prA hZ hsA π hpr n X γ v)
end
end RestrictionEquivariance
end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace DiamondLinearity
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z]
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
theorem o_map (hC : IsC 𝒬 J Γ Z 𝒞 e) (n : ℕ) (X : ModuleCat.{0} A) (a : A) (x : ((𝒞.F n).obj X).V) :
    𝒬.o J n a • x = ((𝒞.F n).map (ModuleCat.ofHom (a • LinearMap.id : X →ₗ[A] X))).hom x := by
  rw [← hC.s]; exact (𝒞.smul n X a x).symm
end
theorem inv_of {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (u : Rˣ) {a b : M} (h : (u : R) • a = b) :
    a = (u⁻¹ : Rˣ).val • b := by
  rw [← h, ← mul_smul, Units.inv_mul, one_smul]
theorem inv_rel {G Uu : Type} [Group G] [Group Uu] {P H : Subgroup Uu} (s : G →* P) (y : G) (k : H)
    (h : (s y).1 = (k⁻¹ : H).1) : k.1 = (s y⁻¹).1 := by
  rw [map_inv, Subgroup.coe_inv, h, Subgroup.coe_inv, inv_inv]
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
theorem tr_z (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (g : GLa L Rank.r) (k : hU l S Jt) (gg : GLa L Rank.r)
    (hk : k.1 = (sA gg).1) : k⁻¹ • siegelSectionPoint sA (hU l S Jt) g = siegelSectionPoint sA (hU l S Jt) (g * gg) := Subtype.ext (by
  rw [RestrictionEquivariance.sectionPoint_mul_fst_eq]
  show (sA g).1 * (k⁻¹ : hU l S Jt).1⁻¹ = _
  rw [← hk]; simp)
end
end DiamondLinearity
namespace DiamondLinearity
open IntegralDuality.RestrictionEquivariance
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {Λ₂ : AuxiliaryLocalData L l (q + q) U} {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {O' A Z₁ : Type} [CommRing O'] [CommRing A] [Algebra O' A]
  [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] {J : Ideal A} {h h₂ : ℕ} {η : Fin h → A} {η₂ : Fin h₂ → A}
  {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)} {c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r}
  (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂)
  (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (b : OpenSiegelOrbit (hU l S Jt) → Z₁) (hκ : Λ₂.κ = Λ.κ)
  (hb : ∀ (k : hU l S Jt) z, b (k • z) = k • b z)
  (hL : ∀ n, ∀ k ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)),
    ∃ k' ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), k'.1 = (sA k).1)
  (π : siegel L →* GLq L Rank.r)
theorem lin_o (n : ℕ) (X : ModuleCat.{0} A) (a : A) (x : ((Pk₁.𝒞.F n).obj X).V) :
    rC Pk₁ Pk₂ sA b hκ hb hL π n X (𝒬t.o J n a • x) = 𝒬₂.o J n a • rC Pk₁ Pk₂ sA b hκ hb hL π n X x :=
  (congrArg _ (o_map Pk₁.hC n X a x)).trans ((rC_nat Pk₁ Pk₂ sA b hκ hb hL π n _ x).trans
    ((inf_map Pk₂.𝒞 π n _ _).trans (o_map Pk₂.hC n X a _).symm))
theorem lin_diamondElement (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk₁.𝒞.F n).obj X).V) (y₁ : PlaceRankIndex q (2 * Rank.r)) (y₂ : PlaceRankIndex (q + q) Rank.r)
    (hD : (sA ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) y₂))).1 = ((𝒬t.D n).j (diamondElementPi (Λ.u n) y₁)).1) :
    Pk₂.e n X (rC Pk₁ Pk₂ sA b hκ hb hL π n X ((𝒬t.δ J n y₁ : 𝒬t.R J n) • x)) =
      Pk₂.e n X ((𝒬₂.δ J n y₂ : 𝒬₂.R J n) • (rC Pk₁ Pk₂ sA b hκ hb hL π n X x : ((Pk₂.𝒞.F n).obj X).V)) := by
  funext g
  have h1 := Pk₂.hC.dia n X y₂ (rC Pk₁ Pk₂ sA b hκ hb hL π n X x) g
  have h2 := congrFun (rC_val Pk₁ Pk₂ sA b hκ hb hL π n X x) (((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) y₂))⁻¹ • g)
  have h3 := congrFun (rC_val Pk₁ Pk₂ sA b hκ hb hL π n X ((𝒬t.δ J n y₁ : 𝒬t.R J n) • x)) g
  refine h3.trans (Eq.trans ?_ (h1.trans h2).symm)
  have e : gv (((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) y₂))⁻¹ • g) = gv g * (𝒬₂.D n).j (diamondElementPi (Λ₂.u n) y₂) := by
    rw [gv_smul₂, inv_inv]
  have h4 := tr_z sA (gv g) ((𝒬t.D n).j (diamondElementPi (Λ.u n) y₁)) _ hD.symm
  have h5 := Pk₁.hC.dia n X y₁ x (b (siegelSectionPoint sA (hU l S Jt) (gv g)))
  exact congrArg (castPowQuotient J X (congrFun hκ n).symm) (h5.trans (congrArg (Pk₁.e n X x)
    ((hb _ _).symm.trans (congrArg b (h4.trans (congrArg (siegelSectionPoint sA (hU l S Jt)) e.symm))))))
theorem rC_delta_smul (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk₁.𝒞.F n).obj X).V) (y₁ : PlaceRankIndex q (2 * Rank.r)) (y₂ : PlaceRankIndex (q + q) Rank.r)
    (hD : (sA ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) y₂))).1 = ((𝒬t.D n).j (diamondElementPi (Λ.u n) y₁)).1) :
    rC Pk₁ Pk₂ sA b hκ hb hL π n X ((𝒬t.δ J n y₁ : 𝒬t.R J n) • x) =
      (𝒬₂.δ J n y₂ : 𝒬₂.R J n) • rC Pk₁ Pk₂ sA b hκ hb hL π n X x :=
  Pk₂.hC.inj n X (lin_diamondElement Pk₁ Pk₂ sA b hκ hb hL π n X x y₁ y₂ hD)
theorem e_rC_diamond_smul (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk₁.𝒞.F n).obj X).V) (y₁ : PlaceRankIndex q (2 * Rank.r)) (y₂ : PlaceRankIndex (q + q) Rank.r)
    (hD : (sA ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) y₂))).1 = ((𝒬t.D n).j (diamondElementPi (Λ.u n) y₁))⁻¹.1) :
    Pk₂.e n X ((𝒬₂.δ J n y₂ : 𝒬₂.R J n) •
        (rC Pk₁ Pk₂ sA b hκ hb hL π n X ((𝒬t.δ J n y₁ : 𝒬t.R J n) • x) : ((Pk₂.𝒞.F n).obj X).V)) =
      Pk₂.e n X (rC Pk₁ Pk₂ sA b hκ hb hL π n X x) := by
  funext g
  have h1 := Pk₂.hC.dia n X y₂ (rC Pk₁ Pk₂ sA b hκ hb hL π n X ((𝒬t.δ J n y₁ : 𝒬t.R J n) • x)) g
  have h2 := congrFun (rC_val Pk₁ Pk₂ sA b hκ hb hL π n X ((𝒬t.δ J n y₁ : 𝒬t.R J n) • x))
    (((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) y₂))⁻¹ • g)
  have h3 := congrFun (rC_val Pk₁ Pk₂ sA b hκ hb hL π n X x) g
  refine (h1.trans h2).trans (Eq.trans ?_ h3.symm)
  have e : gv (((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) y₂))⁻¹ • g) * ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) y₂))⁻¹ = gv g := by
    rw [gv_smul₂, inv_inv, mul_inv_cancel_right]
  have h4 := tr_z sA (gv (((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) y₂))⁻¹ • g)) ((𝒬t.D n).j (diamondElementPi (Λ.u n) y₁)) _ (inv_rel sA _ _ hD)
  have h5 := Pk₁.hC.dia n X y₁ x (b (siegelSectionPoint sA (hU l S Jt) (gv (((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) y₂))⁻¹ • g))))
  exact congrArg (castPowQuotient J X (congrFun hκ n).symm) (h5.trans (congrArg (Pk₁.e n X x)
    ((hb _ _).symm.trans (congrArg b (h4.trans (congrArg (siegelSectionPoint sA (hU l S Jt)) e))))))
theorem rC_delta_smul_eq_inv_smul (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk₁.𝒞.F n).obj X).V) (y₁ : PlaceRankIndex q (2 * Rank.r)) (y₂ : PlaceRankIndex (q + q) Rank.r)
    (hD : (sA ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) y₂))).1 = ((𝒬t.D n).j (diamondElementPi (Λ.u n) y₁))⁻¹.1) :
    rC Pk₁ Pk₂ sA b hκ hb hL π n X ((𝒬t.δ J n y₁ : 𝒬t.R J n) • x) =
      ((𝒬₂.δ J n y₂)⁻¹ : (𝒬₂.R J n)ˣ).val • rC Pk₁ Pk₂ sA b hκ hb hL π n X x :=
  inv_of _ (Pk₂.hC.inj n X (e_rC_diamond_smul Pk₁ Pk₂ sA b hκ hb hL π n X x y₁ y₂ hD))
end
end DiamondLinearity
end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace SatakeOperatorLinearity
def satakeSum {G V : Type} [AddCommGroup V] (k N r : ℕ) (X₁ X₂ : ℕ → Multiset G) (F : G → G → V) : V :=
  ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1), if a + b = k then
    N ^ (a * (r - b)) • ((X₁ a).map fun h₁ => ((X₂ b).map fun h₂ => F h₁ h₂).sum).sum else 0
theorem map_satakeSum {G V W : Type} [AddCommGroup V] [AddCommGroup W] (φ : V →+ W) (k N r : ℕ) (X₁ X₂ : ℕ → Multiset G)
    (F : G → G → V) : φ (satakeSum k N r X₁ X₂ F) = satakeSum k N r X₁ X₂ fun h₁ h₂ => φ (F h₁ h₂) := by
  simp only [satakeSum, map_sum, apply_ite φ, map_nsmul, map_multiset_sum, Multiset.map_map, map_zero, Function.comp_def]
theorem satakeSum_congr {G V : Type} [AddCommGroup V] (k N r : ℕ) (X₁ X₂ : ℕ → Multiset G) (F F' : G → G → V)
    (h : ∀ h₁ h₂, F h₁ h₂ = F' h₁ h₂) : satakeSum k N r X₁ X₂ F = satakeSum k N r X₁ X₂ F' := by
  rw [show F = F' from funext fun a => funext fun b => h a b]
section
variable {R M Z G V : Type} [CommRing R] [AddCommGroup M] [Module R M] [Group G] [MulAction G Z] [AddCommGroup V]
  (e : M →+ (Z → V))
def Acts (r : R) (Xs : Multiset G) : Prop := ∀ y z, e (r • y) z = (Xs.map fun h => e y (h⁻¹ • z)).sum
theorem acts_one : Acts e (1 : R) ({1} : Multiset G) := fun y z => by simp
theorem acts_mul {r₁ r₂ : R} {X₁ X₂ : Multiset G} (h₁ : Acts e r₁ X₁) (h₂ : Acts e r₂ X₂) (y : M) (z : Z) :
    e ((r₁ * r₂) • y) z = (X₁.map fun a => (X₂.map fun b => e y (b⁻¹ • a⁻¹ • z)).sum).sum := by
  rw [mul_smul, h₁]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => h₂ y _)
theorem sat_act (k N r : ℕ) (x y : ℕ → R) (X₁ X₂ : ℕ → Multiset G) (hx : ∀ a ≤ r, Acts e (x a) (X₁ a))
    (hy : ∀ b ≤ r, Acts e (y b) (X₂ b)) (v : M) (z : Z) :
    e ((∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1), if a + b = k then
      (N : R) ^ (a * (r - b)) * x a * y b else 0) • v) z = satakeSum k N r X₁ X₂ fun h₁ h₂ => e v (h₂⁻¹ • h₁⁻¹ • z) := by
  simp only [Finset.sum_smul, map_sum, Finset.sum_apply, satakeSum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have ha' : a ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have hb' : b ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
  split_ifs
  · rw [mul_assoc, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, Pi.smul_apply, acts_mul e (hx a ha') (hy b hb')]
  · rw [zero_smul, map_zero, Pi.zero_apply]
end
end SatakeOperatorLinearity
namespace SatakeOperatorLinearity
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U} {𝒬 : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)}
  {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction (GLa L Rank.r) Z] [MulAction Γ Z]
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ₂ J n X)}
theorem pick (hC : IsC 𝒬 J Γ Z 𝒞 e) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (n : ℕ) (w : Pl L) (bb : Bool) (x : ℕ → 𝒬.R J n)
    (hx : ∀ a ≤ Rank.r, IsHeckeOperatorElement 𝒬 ix J n w a bb (x a)) : ∃ Xs : ℕ → Multiset (GLa L Rank.r), ∀ a ≤ Rank.r,
      ((a = 0 ∧ Xs a = {1}) ∨ ∃ j, ix n j = (w, a, bb) ∧ Xs a = 𝒬.X n j) ∧ ∀ X, Acts (e n X) (x a) (Xs a) := by
  refine ⟨fun a => if h : ∃ j, ix n j = (w, a, bb) ∧ x a = 𝒬.op J n j then 𝒬.X n h.choose else {1}, fun a ha => ?_⟩
  by_cases h : ∃ j, ix n j = (w, a, bb) ∧ x a = 𝒬.op J n j
  · simp only [dif_pos h]
    refine ⟨Or.inr ⟨h.choose, h.choose_spec.1, rfl⟩, fun X y z => ?_⟩
    exact (congrArg (fun r => e n X (r • y) z) h.choose_spec.2).trans (hC.operatorDatum n X _ y z)
  · simp only [dif_neg h]
    rcases hx a ha with ⟨h0, h1⟩ | h'
    · refine ⟨Or.inl ⟨h0, by trivial⟩, fun X => ?_⟩
      intro y z
      exact (congrArg (fun r => e n X (r • y) z) h1).trans (acts_one (e n X) y z)
    · exact absurd h' h
end
end SatakeOperatorLinearity
namespace SatakeOperatorLinearity
open IntegralDuality.RestrictionEquivariance IntegralDuality.DiamondLinearity
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {Λ₂ : AuxiliaryLocalData L l (q + q) U} {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {O' A Z₁ : Type} [CommRing O'] [CommRing A] [Algebra O' A]
  [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] {J : Ideal A} {h h₂ : ℕ} {η : Fin h → A} {η₂ : Fin h₂ → A}
  {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)} {c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r}
  (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂)
  (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (b : OpenSiegelOrbit (hU l S Jt) → Z₁) (hκ : Λ₂.κ = Λ.κ)
  (hb : ∀ (k : hU l S Jt) z, b (k • z) = k • b z)
  (hL : ∀ n, ∀ k ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)),
    ∃ k' ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), k'.1 = (sA k).1)
  (π : siegel L →* GLq L Rank.r) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (hN : ∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, b (x • z) = b z)
  {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ} {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool}
include hb in
theorem f_lev (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk₁.𝒞.F n).obj X).V) :
    ∀ k ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), ∀ z, Pk₁.e n X x (b (k • z)) = Pk₁.e n X x (b z) := fun k hk z =>
  (congrArg (Pk₁.e n X x) (hb k z)).trans ((Pk₁.hC.rng n X _).1 ⟨x, rfl⟩ k hk _)
include hN in
theorem f_uni (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk₁.𝒞.F n).obj X).V) :
    ∀ y : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA y = 1 → ∀ z, Pk₁.e n X x (b (y • z)) = Pk₁.e n X x (b z) := fun y hy z =>
  congrArg (Pk₁.e n X x) (hN y hy z)
theorem gv_inv_smul_inv_smul (g : AdelicGLBiSet L Rank.r) (h₁ h₂ : GLa L Rank.r) : gv (h₂⁻¹ • h₁⁻¹ • g) = gv g * h₁ * h₂ := by
  rw [gv_smul₂, gv_smul₂, inv_inv, inv_inv]
theorem op_smul_apply_eq_castX_multiset_sum (n : ℕ) (X : ModuleCat.{0} A) (i : 𝒬t.I n) (x : ((Pk₁.𝒞.F n).obj X).V) (g : AdelicGLBiSet L Rank.r) :
    Pk₂.e n X (rC Pk₁ Pk₂ sA b hκ hb hL π n X (𝒬t.op J n i • x)) g =
      castPowQuotient J X (congrFun hκ n).symm (((𝒬t.X n i).map fun k => Pk₁.e n X x (b (k⁻¹ • siegelSectionPoint sA (hU l S Jt) (gv g)))).sum) := by
  have h1 := congrFun (rC_val Pk₁ Pk₂ sA b hκ hb hL π n X (𝒬t.op J n i • x)) g
  have h2 := Pk₁.hC.operatorDatum n X i x (b (siegelSectionPoint sA (hU l S Jt) (gv g)))
  have h3 : ((𝒬t.X n i).map fun k => Pk₁.e n X x (k⁻¹ • b (siegelSectionPoint sA (hU l S Jt) (gv g)))).sum =
      ((𝒬t.X n i).map fun k => Pk₁.e n X x (b (k⁻¹ • siegelSectionPoint sA (hU l S Jt) (gv g)))).sum :=
    congrArg _ (Multiset.map_congr rfl fun k _ => congrArg (Pk₁.e n X x) (hb _ _).symm)
  exact h1.trans (congrArg (castPowQuotient J X (congrFun hκ n).symm) (h2.trans h3))
set_option maxHeartbeats 1000000 in
theorem op_apply_eq_castX_double_expansion (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n) (n : ℕ) (X : ModuleCat.{0} A) (i : 𝒬t.I n) (x : ((Pk₁.𝒞.F n).obj X).V)
    (g : AdelicGLBiSet L Rank.r) (xs ys : ℕ → 𝒬₂.R J n) (X₁ X₂ : ℕ → Multiset (GLa L Rank.r))
    (hρ : ρ n (𝒬t.op J n i) = ∑ a ∈ Finset.range (Rank.r + 1), ∑ b ∈ Finset.range (Rank.r + 1), if a + b = (twistedPlaceIndex n i).2 then
      (Ideal.absNorm (twistedPlaceIndex n i).1.asIdeal : 𝒬₂.R J n) ^ (a * (Rank.r - b)) * xs a * ys b else 0)
    (hx : ∀ a ≤ Rank.r, Acts (Pk₂.e n X) (xs a) (X₁ a)) (hy : ∀ a ≤ Rank.r, Acts (Pk₂.e n X) (ys a) (X₂ a)) :
    Pk₂.e n X (ρ n (𝒬t.op J n i) • (rC Pk₁ Pk₂ sA b hκ hb hL π n X x : ((Pk₂.𝒞.F n).obj X).V)) g =
      satakeSum (twistedPlaceIndex n i).2 (Ideal.absNorm (twistedPlaceIndex n i).1.asIdeal) Rank.r X₁ X₂
        (fun h₁ h₂ => castPowQuotient J X (congrFun hκ n).symm (Pk₁.e n X x (b (siegelSectionPoint sA (hU l S Jt) (gv g * h₁ * h₂))))) := by
  have h4 := congrArg (fun r => Pk₂.e n X (r • (rC Pk₁ Pk₂ sA b hκ hb hL π n X x : ((Pk₂.𝒞.F n).obj X).V)) g) hρ
  have h5 := sat_act (Pk₂.e n X) (twistedPlaceIndex n i).2 (Ideal.absNorm (twistedPlaceIndex n i).1.asIdeal) Rank.r xs ys X₁ X₂ hx hy
    (rC Pk₁ Pk₂ sA b hκ hb hL π n X x) g
  refine (h4.trans h5).trans (satakeSum_congr _ _ _ _ _ _ _ fun h₁ h₂ => ?_)
  exact (congrFun (rC_val Pk₁ Pk₂ sA b hκ hb hL π n X x) _).trans
    (congrArg (fun z => castPowQuotient J X (congrFun hκ n).symm (Pk₁.e n X x (b (siegelSectionPoint sA (hU l S Jt) z)))) (gv_inv_smul_inv_smul g h₁ h₂))
set_option maxHeartbeats 1000000 in
include hN in
theorem lin_opE (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n) (hR : IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ)
    (hSat : ∀ (n : ℕ) (i : 𝒬t.I n) (X₁ X₂ : ℕ → Multiset (GLa L Rank.r)) (V : Type) [AddCommGroup V] (f : OpenSiegelOrbit (hU l S Jt) → V),
      (∀ a ≤ Rank.r, (a = 0 ∧ X₁ a = {1}) ∨ ∃ j, ix₂ n j = ((twistedPlaceIndex n i).1, a, true) ∧ X₁ a = 𝒬₂.X n j) →
      (∀ a ≤ Rank.r, (a = 0 ∧ X₂ a = {1}) ∨ ∃ j, ix₂ n j = (cP (twistedPlaceIndex n i).1, a, false) ∧ X₂ a = 𝒬₂.X n j) →
      (∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, f (x • z) = f z) →
      (∀ h ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), ∀ z, f (h • z) = f z) →
      ∀ g : GLa L Rank.r, ((𝒬t.X n i).map fun h => f (h⁻¹ • siegelSectionPoint sA (hU l S Jt) g)).sum =
        ∑ a ∈ Finset.range (Rank.r + 1), ∑ b ∈ Finset.range (Rank.r + 1), if a + b = (twistedPlaceIndex n i).2 then
          Ideal.absNorm (twistedPlaceIndex n i).1.asIdeal ^ (a * (Rank.r - b)) •
            ((X₁ a).map fun h₁ => ((X₂ b).map fun h₂ => f (siegelSectionPoint sA (hU l S Jt) (g * h₁ * h₂))).sum).sum else 0)
    (n : ℕ) (X : ModuleCat.{0} A) (i : 𝒬t.I n) (x : ((Pk₁.𝒞.F n).obj X).V) :
    Pk₂.e n X (rC Pk₁ Pk₂ sA b hκ hb hL π n X (𝒬t.op J n i • x)) =
      Pk₂.e n X (ρ n (𝒬t.op J n i) • (rC Pk₁ Pk₂ sA b hκ hb hL π n X x : ((Pk₂.𝒞.F n).obj X).V)) := by
  funext g
  obtain ⟨xs, ys, hT, hρ⟩ := hR.op n i
  obtain ⟨X₁, hX₁⟩ := pick Pk₂.hC ix₂ n (twistedPlaceIndex n i).1 true xs fun a ha => (hT a ha).1
  obtain ⟨X₂, hX₂⟩ := pick Pk₂.hC ix₂ n (cP (twistedPlaceIndex n i).1) false ys fun a ha => (hT a ha).2
  have hS := hSat n i X₁ X₂ (CoefficientReduction Λ J n X) (fun z => Pk₁.e n X x (b z)) (fun a ha => (hX₁ a ha).1) (fun a ha => (hX₂ a ha).1)
    (f_uni Pk₁ b prA hN n X x) (f_lev Pk₁ b hb n X x) (gv g)
  have h6 := map_satakeSum (castPowQuotient J X (congrFun hκ n).symm) (twistedPlaceIndex n i).2 (Ideal.absNorm (twistedPlaceIndex n i).1.asIdeal) Rank.r X₁ X₂
    (fun h₁ h₂ => Pk₁.e n X x (b (siegelSectionPoint sA (hU l S Jt) (gv g * h₁ * h₂))))
  refine (op_smul_apply_eq_castX_multiset_sum Pk₁ Pk₂ sA b hκ hb hL π n X i x g).trans (Eq.trans ?_
    (op_apply_eq_castX_double_expansion Pk₁ Pk₂ sA b hκ hb hL π ρ n X i x g xs ys X₁ X₂ hρ (fun a ha => (hX₁ a ha).2 X) (fun a ha => (hX₂ a ha).2 X)).symm)
  exact (congrArg (castPowQuotient J X (congrFun hκ n).symm) hS).trans h6
include hN in
theorem lin_op (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n) (hR : IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ)
    (hSat : ∀ (n : ℕ) (i : 𝒬t.I n) (X₁ X₂ : ℕ → Multiset (GLa L Rank.r)) (V : Type) [AddCommGroup V] (f : OpenSiegelOrbit (hU l S Jt) → V),
      (∀ a ≤ Rank.r, (a = 0 ∧ X₁ a = {1}) ∨ ∃ j, ix₂ n j = ((twistedPlaceIndex n i).1, a, true) ∧ X₁ a = 𝒬₂.X n j) →
      (∀ a ≤ Rank.r, (a = 0 ∧ X₂ a = {1}) ∨ ∃ j, ix₂ n j = (cP (twistedPlaceIndex n i).1, a, false) ∧ X₂ a = 𝒬₂.X n j) →
      (∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, f (x • z) = f z) →
      (∀ h ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), ∀ z, f (h • z) = f z) →
      ∀ g : GLa L Rank.r, ((𝒬t.X n i).map fun h => f (h⁻¹ • siegelSectionPoint sA (hU l S Jt) g)).sum =
        ∑ a ∈ Finset.range (Rank.r + 1), ∑ b ∈ Finset.range (Rank.r + 1), if a + b = (twistedPlaceIndex n i).2 then
          Ideal.absNorm (twistedPlaceIndex n i).1.asIdeal ^ (a * (Rank.r - b)) •
            ((X₁ a).map fun h₁ => ((X₂ b).map fun h₂ => f (siegelSectionPoint sA (hU l S Jt) (g * h₁ * h₂))).sum).sum else 0)
    (n : ℕ) (X : ModuleCat.{0} A) (i : 𝒬t.I n) (x : ((Pk₁.𝒞.F n).obj X).V) :
    rC Pk₁ Pk₂ sA b hκ hb hL π n X (𝒬t.op J n i • x) = ρ n (𝒬t.op J n i) • rC Pk₁ Pk₂ sA b hκ hb hL π n X x :=
  Pk₂.hC.inj n X (lin_opE Pk₁ Pk₂ sA b hκ hb hL π prA hN ρ hR hSat n X i x)
end
end SatakeOperatorLinearity
end IntegralDuality
end
end
