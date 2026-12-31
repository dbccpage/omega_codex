import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.TripleExactSequence
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.SemilinearBaseChange
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveEquivalences
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace SiegelStratumExactSequence

theorem cy_onto_of_eventually_surjective {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {Γ Y : Type} [Group Γ] [MulAction Γ Y] (𝒩 : RepTower R Γ)
    (hs : ∀ i i' (h : i ≤ i'), ∀ᶠ n in (U : Filter ℕ), Function.Surjective (𝒩.tr n h).hom) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) :
    (𝒩.cy 𝒜 ℬ).Onto U := fun i i' h =>
  (hs i i' h).mono fun n hn j c => FreeActionCochainLift.coefficientChangeMap_lift 𝒜 ℬ (𝒩.tr n h) j c fun y => hn _

theorem pSide : T.SiegelStratumAtPrime := by
  intro _ hLes hLaw R _ U R' _ ρ Γ Y _ _ 𝒩 ℬ TG TB θ b k q z _ hb hsurj hB1 hB2 hB3 hG hBr hnz hc z'
  obtain ⟨-, -, -, -, hcone, hses, -⟩ := hLaw R U
  obtain ⟨-, -, -, -, -, -, hres⟩ := hLaw R' U
  let ρh : (∀ n, R n) →+* ∀ n, R' n := RingHom.pi fun n => (ρ n).comp (Pi.evalRingHom R n)
  have hS : ComplexTower₂.Ses U (𝒩.rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := ℬ) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x)
      fun _ _ x => False.elim x) (𝒩.idH.cy (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := IntegralDuality.InvariantDownwardFamily.emp) (𝒜' := ℬ) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp)
      (fun _ _ => trivial) fun _ _ a => a) :=
    TripleExactSequence.ses_of_nested_triple 𝒩 IntegralDuality.InvariantDownwardFamily.all ℬ IntegralDuality.InvariantDownwardFamily.emp (fun _ _ => trivial) fun _ h => h.elim
  have hSc := hses _ _ _ _ _ θ hS
  have hO := cy_onto_of_eventually_surjective (Y := Y) 𝒩 hsurj
  obtain ⟨δ, -, hex⟩ := hLes R U _ _ _ _ _ hSc ((hcone _ θ).1 hB1) ((hcone _ θ).1 hB2) ((hcone _ θ).1 hB3)
    ((hcone _ θ).2.1 (hO _ _)) ((hcone _ θ).2.1 (hO _ _)) ((hcone _ θ).2.1 (hO _ _))
  obtain ⟨eG, heG⟩ := (hres R ρ TG).2.2.2.2 θ q
  obtain ⟨eB, heB⟩ := (hres R ρ TB).2.2.2.2 θ q
  obtain ⟨c, hcz, hcx⟩ := hc q
  exact ⟨QuotientSupportVanishing.not_zeroAt ρh z b (hG.1 q) eG heG hnz hb,
    QuotientSupportVanishing.zeroAt_quot ρh z _ _ (hex (q + k)).1 b (hBr.1 q) eB heB c hcz hcx hb⟩

end SiegelStratumExactSequence
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InducedRestrictionTransport
section
variable {O A Γ 𝒢 σ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group 𝒢]
  (P : HeckeMonoidDatum Γ 𝒢 σ) {S₀ : Type} [CommRing S₀] [Algebra O S₀]
  (F : ModuleCat.{0} A ⥤ Rep.{0} (TensorExtensionRing O A S₀) Γ) (F₀ : ModuleCat.{0} O ⥤ Rep.{0} S₀ Γ)

def finiteModuleRestrictBase (N : FiniteCoefficientModule A P.Δ) : FiniteCoefficientModule O P.Δ where
  X := (underlyingModuleFunctor O).obj (ModuleCat.of A N.X)
  fin := N.fin
  act := { toFun := fun δ => ((underlyingModuleFunctor O).map (ModuleCat.ofHom (N.act δ))).hom
           map_one' := LinearMap.ext fun v => by
             show N.act 1 v = v
             rw [map_one]; rfl
           map_mul' := fun d d' => LinearMap.ext fun v => by
             show N.act (d * d') v = N.act d (N.act d' v)
             rw [map_mul]; rfl }

variable (e : ∀ X, (F.obj X).V →+ ((underlyingModuleFunctor O ⋙ F₀).obj X).V)
  (nat : ∀ {M N : ModuleCat.{0} A} (f : M ⟶ N) v, e N ((F.map f).hom v) = ((underlyingModuleFunctor O ⋙ F₀).map f).hom (e M v))

def phi (N : FiniteCoefficientModule A P.Δ) : IndS P F N →+ IndS P F₀ (finiteModuleRestrictBase P N) where
  toFun f := ⟨fun g => e (ModuleCat.of A N.X) (f.1 g), fun k hk g => by
    show ((F₀.map ((underlyingModuleFunctor O).map (ModuleCat.ofHom (N.act ⟨k, P.le k hk⟩)))).hom) (e _ (f.1 (g * k))) = e _ (f.1 g)
    rw [← f.2 k hk g]
    exact (nat (ModuleCat.ofHom (N.act ⟨k, P.le k hk⟩)) _).symm⟩
  map_zero' := Subtype.ext (funext fun g => map_zero _)
  map_add' f f' := Subtype.ext (funext fun g => map_add _ _ _)

theorem phi_U (N : FiniteCoefficientModule A P.Δ) (a : σ) (f : IndS P F N) :
    phi P F F₀ e nat N (indU P F N a f) = indU P F₀ (finiteModuleRestrictBase P N) a (phi P F F₀ e nat N f) := by
  refine Subtype.ext (funext fun g => ?_)
  show e _ (∑ x ∈ P.rep a, fm F (N.act x) (f.1 (g * x))) =
    ∑ x ∈ P.rep a, ((F₀.map ((underlyingModuleFunctor O).map (ModuleCat.ofHom (N.act x)))).hom) (e _ (f.1 (g * x)))
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => nat (ModuleCat.ofHom (N.act x)) _

variable (lin : ∀ X (r : S₀) v, e X (TensorExtensionRing.inl O A S₀ r • v) = r • e X v)

include lin in
theorem phi_indA (N : FiniteCoefficientModule A P.Δ) (c : MvPolynomial σ S₀) (f : IndS P F N) :
    phi P F F₀ e nat N (indA P F N (MvPolynomial.map (TensorExtensionRing.inl O A S₀) c) f) =
      indA P F₀ (finiteModuleRestrictBase P N) c (phi P F F₀ e nat N f) := by
  induction c using MvPolynomial.induction_on generalizing f with
  | C r =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    exact Subtype.ext (funext fun g => lin _ r _)
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, MvPolynomial.map_X, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hp, indA_X, indA_X,
      phi_U]

include nat lin in
theorem key (hinj : ∀ X, Function.Injective (e X)) (N : FiniteCoefficientModule A P.Δ) (c : MvPolynomial σ S₀)
    (hc : ∀ x : Ind P F₀ (finiteModuleRestrictBase P N), c • x = x) (f : Ind P F N) : MvPolynomial.map (TensorExtensionRing.inl O A S₀) c • f = f := by
  have h1 := phi_indA P F F₀ e nat lin N c f
  have h2 : indA P F₀ (finiteModuleRestrictBase P N) c (phi P F F₀ e nat N f) = phi P F F₀ e nat N f := hc _
  rw [h2] at h1
  refine Subtype.ext (funext fun g => hinj _ ?_)
  exact congrArg (fun x : IndS P F₀ (finiteModuleRestrictBase P N) => x.1 g) h1
end
end InducedRestrictionTransport

theorem InducedRestrictionTransport.main : HeckeConeTransportStatements.IndTr := by
  intro O A Γ 𝒢 σ Y _ _ _ _ _ _ U R₀ _ _ 𝒳₀ 𝒳 e P 𝒜 ℬ b hE hbij hb M n i j x
  refine Subtype.ext (funext fun y => ?_)
  exact InducedRestrictionTransport.key P (𝒳.F n) (𝒳₀.F n) (e n) (fun f v => hE.nat n f v) (hE.lin n) (fun X => (hbij n X).1) (M.q i) (b n)
    (hb n _) (x.1 y)
end Classicality
end
end
section

open ChangeOfWeight

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ModuleRangeTransport

theorem map_range {A B Δ : Type} [CommRing A] [CommRing B] [Monoid Δ] (g : A →+* B) (M : ProfiniteCoefficientModule A Δ) (M' : ProfiniteCoefficientModule B Δ)
    (x : A) (e : M.X ≃+ M'.X) (he : ∀ a v, e (a • v) = g a • e v) :
    (LinearMap.range (LinearMap.lsmul A M.X x)).toAddSubgroup.map (e : M.X →+ M'.X) =
      (LinearMap.range (LinearMap.lsmul B M'.X (g x))).toAddSubgroup := by
  ext y
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨e v, by simp [he]⟩
  · rintro ⟨w, rfl⟩
    refine ⟨x • e.symm w, ⟨e.symm w, rfl⟩, ?_⟩
    simp [he]

end ModuleRangeTransport

theorem ModuleRangeTransport.main : HeckeConeTransportStatements.ModTr := by
  intro A B Δ _ _ _ g M M' x ⟨e, he, hact, hF⟩
  let q : (filteredQuotientSMul M x).X ≃+ (filteredQuotientSMul M' (g x)).X :=
    QuotientAddGroup.congr _ _ e (ModuleRangeTransport.map_range g M M' x e he)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro a v
    induction v using Submodule.Quotient.induction_on with
    | H v => exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (LinearMap.lsmul B M'.X (g x)))) (he a v)
  · intro δ v
    induction v using Submodule.Quotient.induction_on with
    | H v => exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (LinearMap.lsmul B M'.X (g x)))) (hact δ v)
  · intro i v
    induction v using Submodule.Quotient.induction_on with
    | H v =>
      show Submodule.Quotient.mk v ∈ (M.F i).map (Submodule.mkQ _) ↔
        Submodule.Quotient.mk (e v) ∈ (M'.F i).map (Submodule.mkQ _)
      constructor
      · rintro ⟨u, hu, huv⟩
        rw [Submodule.mkQ_apply, Submodule.Quotient.eq] at huv
        obtain ⟨w, hw⟩ := huv
        refine ⟨e u, (hF i u).1 hu, ?_⟩
        rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
        refine ⟨e w, ?_⟩
        simp only [LinearMap.lsmul_apply] at hw ⊢
        rw [← he, hw, map_sub]
      · rintro ⟨u, hu, huv⟩
        rw [Submodule.mkQ_apply, Submodule.Quotient.eq] at huv
        obtain ⟨w, hw⟩ := huv
        refine ⟨e.symm u, (hF i _).2 (by simpa using hu), ?_⟩
        rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
        refine ⟨e.symm w, ?_⟩
        simp only [LinearMap.lsmul_apply] at hw ⊢
        apply e.injective
        rw [he, map_sub, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hw]

end Classicality
end
end
