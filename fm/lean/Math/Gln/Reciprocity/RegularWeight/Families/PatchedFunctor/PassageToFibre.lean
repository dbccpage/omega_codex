import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.SemilinearBaseChange
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace FibreNonvanishingInduction

theorem nilpotent_action_quotient_element {A Δ : Type} [CommRing A] [Monoid Δ] (I : Ideal A) (M : ProfiniteCoefficientModule A Δ) (x : A) (h : IsTopologicallyNilpotentOn I M) :
    IsTopologicallyNilpotentOn I (filteredQuotientSMul M x) := by
  intro i
  obtain ⟨k, hk⟩ := h i
  refine ⟨k, ?_⟩
  have h1 := Submodule.map_mono (f := (LinearMap.range (LinearMap.lsmul A M.X x)).mkQ) hk
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at h1
  exact h1

theorem filtration_le_comap_mkQ {A Δ : Type} [CommRing A] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (x : A) (i : ℕ) :
    M.F (id i) ≤ ((filteredQuotientSMul M x).F i).comap (Submodule.mkQ _) :=
  Submodule.le_comap_map _ _

section
variable {S N Q N' : Type} [CommRing S] [AddCommGroup N] [Module S N] [AddCommGroup Q] [Module S Q]
  [AddCommGroup N'] [Module S N'] (z : Ideal S) (s : S) (π : N →ₗ[S] Q) (δ : Q →ₗ[S] N')

theorem quoZero (hker : ∀ v, π v = 0 ↔ ∃ w, v = s • w) (hQ : ZeroAt z Q) :
    ZeroAt z (N ⧸ (Ideal.span {s} • ⊤ : Submodule S N)) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H v =>
    obtain ⟨b, hb, hbv⟩ := hQ (π v)
    obtain ⟨w, hw⟩ := (hker (b • v)).1 (by rw [map_smul, hbv])
    refine ⟨b, hb, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hw]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self s) Submodule.mem_top

theorem midZero [z.IsPrime] (hex : LinearMap.range π = LinearMap.ker δ) (hN : ZeroAt z N) (hN' : ZeroAt z N') :
    ZeroAt z Q := by
  intro v
  obtain ⟨b, hb, hbv⟩ := hN' (δ v)
  obtain ⟨w, hw⟩ : b • v ∈ LinearMap.range π := by rw [hex, LinearMap.mem_ker, map_smul, hbv]
  obtain ⟨b', hb', hbw⟩ := hN w
  refine ⟨b' * b, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hb' hb, ?_⟩
  rw [mul_smul, ← hw, ← map_smul, hbw, map_zero]
end

theorem fibNz : Classicality.T.FibNz := by
  intro hOf _hLaw hNak A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D hB _ p l
  induction l with
  | nil => intro M θ z _ _ _ _ _; exact Iff.rfl
  | cons x l ih =>
    intro M θ z _ hpz hNil hl hsp
    have hM := hsp [] x l rfl
    have hNil' := nilpotent_action_quotient_element 𝒳.I M x hNil
    have ih' := ih (filteredQuotientSMul M x) θ z hpz hNil' (fun y hy => hl y (List.mem_cons_of_mem x hy))
      (fun l₁ y l₂ h => hsp (x :: l₁) y l₂ (by rw [h]; rfl))
    rw [List.foldl_cons, ih']
    obtain ⟨δ, hδ⟩ := (hOf A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ D hB).2.2 M x θ hNil hM.1 (filtration_le_comap_mkQ M x)
    have hxz := hl x List.mem_cons_self
    constructor
    · intro h j
      exact (hNak A _ (𝒳.al σ) p z hpz _ (hM.2 j)).2.1 _ hxz (quoZero z _ _ (hδ j).1 (h j))
    · intro h j
      exact midZero z _ (δ j) (hδ j).2.1 (h j) (h (j + 1))

end FibreNonvanishingInduction
end Classicality
end
end
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BaseChangeClauses
def BaseChangeFirstSecondClauses : Prop := T.TwLaw → T.ForallBaseHeckeData fun O Γ _ σ _ _ _ _ _ U R₀ _ _ 𝒳₀ P 𝒜 ℬ => ∀ (A : Type) [CommRing A] [Algebra O A]
  (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) e (M : ProfiniteCoefficientModule A P.Δ), IsExt 𝒳₀ 𝒳 e → (∀ n X, Function.Bijective (e n X)) → IsTopologicallyNilpotentOn 𝒳.I M →
  (∀ D, FinAll 𝒳₀ P 𝒜 ℬ D → FinAll 𝒳 P 𝒜 ℬ D) ∧ (∀ j b, KillsAllFiniteCohomology 𝒳₀ P 𝒜 ℬ j b → KillsAllFiniteCohomology 𝒳 P 𝒜 ℬ j fun n => TensorExtensionRing.inl O A (R₀ n) (b n))
def BaseChangeThirdClause : Prop := T.TwLaw → T.ForallBaseHeckeData fun O Γ _ σ _ _ _ _ _ U R₀ _ _ 𝒳₀ P 𝒜 ℬ => ∀ (A : Type) [CommRing A] [Algebra O A]
  (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) e (M : ProfiniteCoefficientModule A P.Δ), IsExt 𝒳₀ 𝒳 e → (∀ n X, Function.Bijective (e n X)) → IsTopologicallyNilpotentOn 𝒳.I M →
  (∀ (B : Type) [CommRing B] [Algebra O B] (g : A →ₐ[O] B) (𝒴 : PrimeToPFunctor B Γ U fun n => TensorExtensionRing O B (R₀ n)) e' (M' : ProfiniteCoefficientModule B P.Δ),
    IsExt 𝒳₀ 𝒴 e' → (∀ n X, Function.Bijective (e' n X)) → IsTopologicallyNilpotentOn 𝒴.I M' → IsSemilinearlyEquiv (g : A →+* B) M M' → ∀ θ j, ∃ E : ((𝒳.cy P 𝒜 ℬ M).cone θ).L U j ≃+
      ((𝒴.cy P 𝒜 ℬ M').cone (chB R₀ σ g θ)).L U j, ∀ b x, E (b • x) = chB R₀ σ g b • E x)
def BaseChangeFourthClause : Prop := T.TwLaw → T.ForallBaseHeckeData fun O Γ _ σ _ _ _ _ _ U R₀ _ _ 𝒳₀ P 𝒜 ℬ => ∀ (A : Type) [CommRing A] [Algebra O A]
  (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) e (M : ProfiniteCoefficientModule A P.Δ), IsExt 𝒳₀ 𝒳 e → (∀ n X, Function.Bijective (e n X)) → IsTopologicallyNilpotentOn 𝒳.I M →
  ∀ (ε : A →ₐ[O] O) (M' : ProfiniteCoefficientModule O P.Δ), IsTopologicallyNilpotentOn 𝒳₀.I M' → IsSemilinearlyEquiv (ε : A →+* O) M M' → ∀ θ j, ∃ E : ((𝒳.cy P 𝒜 ℬ M).cone θ).L U j ≃+
      ((𝒳₀.cy P 𝒜 ℬ M').cone (piPolynomialAugmentation R₀ σ ε θ)).L U j, ∀ b x, E (b • x) = piPolynomialAugmentation R₀ σ ε b • E x
theorem asm (h₁ : BaseChangeFirstSecondClauses) (h₂ : BaseChangeThirdClause) (h₃ : BaseChangeFourthClause) : T.TowerBaseRingChange := by
  intro hL O Γ 𝒢 σ Y _ _ _ _ U R₀ _ _ 𝒳₀ P 𝒜 ℬ A _ _ 𝒳 e M hE hb hN
  exact ⟨(h₁ hL O Γ 𝒢 σ Y U R₀ 𝒳₀ P 𝒜 ℬ A 𝒳 e M hE hb hN).1, (h₁ hL O Γ 𝒢 σ Y U R₀ 𝒳₀ P 𝒜 ℬ A 𝒳 e M hE hb hN).2,
    h₂ hL O Γ 𝒢 σ Y U R₀ 𝒳₀ P 𝒜 ℬ A 𝒳 e M hE hb hN, h₃ hL O Γ 𝒢 σ Y U R₀ 𝒳₀ P 𝒜 ℬ A 𝒳 e M hE hb hN⟩
end BaseChangeClauses
end Classicality
end
end
section

noncomputable section

namespace Classicality
namespace BaseChangeScalarAction
open ChangeOfWeight Filter CategoryTheory
open scoped Classical
section
variable {O A Γ 𝒢 σ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ}
  {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  (e : ∀ n M, ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V) (hE : IsExt 𝒳₀ 𝒳 e) (hb : ∀ n X, Function.Bijective (e n X))
  {P : HeckeMonoidDatum Γ 𝒢 σ} {M : ProfiniteCoefficientModule A P.Δ} {M' : ProfiniteCoefficientModule O P.Δ} {ε : A →ₐ[O] O} {e₀ : M.X ≃+ M'.X} (he : ∀ a v, e₀ (a • v) = ε a • e₀ v)
  (hact₀ : ∀ δ v, e₀ (M.act δ v) = M'.act δ (e₀ v))
  {τ : ℕ → ℕ} (hτ : Monotone τ) (hk : ∀ i, ∀ v ∈ M.F (τ i), e₀ v ∈ M'.F i) {τ' : ℕ → ℕ} (hτ' : Monotone τ')
  (hk' : ∀ i, ∀ w ∈ M'.F (τ' i), e₀.symm w ∈ M.F i)
def InducedFibreMapDown (n i : ℕ) : ((𝒳.tw P M).N n (τ i)).V →+ ((𝒳₀.tw P M').N n i).V :=
  SemilinearInducedMaps.inducedSemilinearMap (SemilinearInverseMaps.uD e he hk n i) (SemilinearInverseMaps.uD_comm_act e hE he hact₀ hk n i)
def InducedFibreMapUp (n i : ℕ) : ((𝒳₀.tw P M').N n (τ' i)).V →+ ((𝒳.tw P M).N n i).V :=
  SemilinearInducedMaps.inducedSemilinearMap (SemilinearInverseMaps.uU e hb he hk' n i) (SemilinearInverseMaps.uU_comm_act e hE hb he hact₀ hk' n i)
theorem UD_smul (n i : ℕ) (s : MvPolynomial σ (TensorExtensionRing O A (R₀ n))) (v) :
    InducedFibreMapDown e hE he hact₀ hk n i (RingHom.id _ s • v) = MvPolynomial.map (TensorExtensionRing.aug (R₀ n) ε) s • InducedFibreMapDown e hE he hact₀ hk n i v := by
  have h := SemilinearInducedMaps.inducedSemilinearMap_polynomial_action (SemilinearInverseMaps.uD e he hk n i) (SemilinearInverseMaps.uD_comm_act e hE he hact₀ hk n i) (RingHom.id _) (TensorExtensionRing.aug (R₀ n) ε)
    (fun x w => SemilinearInverseMaps.dn_aug hE ε n _ _ _ (fun a => SemilinearInverseMaps.filtrationQuotientHom_comm_smul (hk i) a) x w) s v
  rw [MvPolynomial.map_id] at h
  exact h
theorem UU_smul₂ (n i : ℕ) (s : MvPolynomial σ (TensorExtensionRing O A (R₀ n))) (w) :
    InducedFibreMapUp e hE hb he hact₀ hk' n i (MvPolynomial.map (TensorExtensionRing.aug (R₀ n) ε) s • w) = RingHom.id _ s • InducedFibreMapUp e hE hb he hact₀ hk' n i w := by
  have h := SemilinearInducedMaps.inducedSemilinearMap_polynomial_action (SemilinearInverseMaps.uU e hb he hk' n i) (SemilinearInverseMaps.uU_comm_act e hE hb he hact₀ hk' n i) (TensorExtensionRing.aug (R₀ n) ε) (RingHom.id _)
    (fun x w => SemilinearInverseMaps.fibreUp_aug_smul hE hb ε n _ _ _ (fun a => SemilinearInverseMaps.filtrationQuotientInvHom_comm_smul (hk' i) a) x w) s w
  rw [MvPolynomial.map_id] at h
  exact h
theorem UD_rho (n i : ℕ) (γ : Γ) (v) :
    InducedFibreMapDown e hE he hact₀ hk n i (((𝒳.tw P M).N n (τ i)).ρ γ v) = ((𝒳₀.tw P M').N n i).ρ γ (InducedFibreMapDown e hE he hact₀ hk n i v) :=
  SemilinearInducedMaps.inducedSemilinearMap_group_action _ _ (fun γ v => TowerFibreMaps.dn_rho hE n _ _ γ v) γ v
theorem UU_rho₂ (n i : ℕ) (γ : Γ) (w) :
    InducedFibreMapUp e hE hb he hact₀ hk' n i (((𝒳₀.tw P M').N n (τ' i)).ρ γ w) = ((𝒳.tw P M).N n i).ρ γ (InducedFibreMapUp e hE hb he hact₀ hk' n i w) :=
  SemilinearInducedMaps.inducedSemilinearMap_group_action _ _ (fun γ w => TowerFibreMaps.fibreUp_equivariant hb hE n _ _ γ w) γ w
theorem UD_comm_transition (n i i' : ℕ) (h : i ≤ i') (v) :
    InducedFibreMapDown e hE he hact₀ hk n i (((𝒳.tw P M).tr n (hτ h)).hom v) = ((𝒳₀.tw P M').tr n h).hom (InducedFibreMapDown e hE he hact₀ hk n i' v) :=
  Subtype.ext (funext fun g => SemilinearInverseMaps.uD_fm_transition e hE he hk n h (hτ h) (v.1 g))
theorem UU_comm_transition (n i i' : ℕ) (h : i ≤ i') (w) :
    InducedFibreMapUp e hE hb he hact₀ hk' n i (((𝒳₀.tw P M').tr n (hτ' h)).hom w) = ((𝒳.tw P M).tr n h).hom (InducedFibreMapUp e hE hb he hact₀ hk' n i' w) :=
  Subtype.ext (funext fun g => SemilinearInverseMaps.uU_fm_transition e hE hb he hk' n h (hτ' h) (w.1 g))
end
end BaseChangeScalarAction
end Classicality

namespace Classicality
namespace BaseChangeScalarAction
open ChangeOfWeight Filter CategoryTheory
open scoped Classical
theorem au : BaseChangeClauses.BaseChangeFourthClause := by
  intro hL O Γ 𝒢 σ Y _ _ _ _ U R₀ _ _ 𝒳₀ P 𝒜 ℬ A _ _ 𝒳 e M hE hb hN ε M' hN' hS θ j
  obtain ⟨e₀, he, hact₀, hF1, hF2⟩ := hS
  obtain ⟨τ, hτ, hτi, hk⟩ := TowerFibreMaps.depth (fun i k => ∀ v ∈ M.F k, e₀ v ∈ M'.F i)
    (fun i k k' h hkk v hv => h v (M.anti hkk hv)) hF1
  obtain ⟨τ', hτ', hτi', hk'⟩ := TowerFibreMaps.depth (fun i k => ∀ w ∈ M'.F k, e₀.symm w ∈ M.F i)
    (fun i k k' h hkk w hw => h w (M'.anti hkk hw)) (fun i => (hF2 i).imp fun k hk w hw => hk _ (by rwa [e₀.apply_symm_apply]))
  let ρA : ∀ n, MvPolynomial σ (TensorExtensionRing O A (R₀ n)) →+* MvPolynomial σ (TensorExtensionRing O A (R₀ n)) := fun n => RingHom.id _
  let ρO : ∀ n, MvPolynomial σ (TensorExtensionRing O A (R₀ n)) →+* MvPolynomial σ (R₀ n) := fun n => MvPolynomial.map (TensorExtensionRing.aug (R₀ n) ε)
  let f := SemilinearInducedMaps.twS 𝒜 ℬ (𝒩 := 𝒳.tw P M) (𝒩' := 𝒳₀.tw P M') ρA ρO τ hτ (BaseChangeScalarAction.InducedFibreMapDown e hE he hact₀ hk)
    (BaseChangeScalarAction.UD_smul e hE he hact₀ hk) (BaseChangeScalarAction.UD_rho e hE he hact₀ hk) (BaseChangeScalarAction.UD_comm_transition e hE he hact₀ hτ hk)
  let g := SemilinearInducedMaps.twS 𝒜 ℬ (𝒩 := 𝒳₀.tw P M') (𝒩' := 𝒳.tw P M) ρO ρA τ' hτ' (BaseChangeScalarAction.InducedFibreMapUp e hE hb he hact₀ hk')
    (BaseChangeScalarAction.UU_smul₂ e hE hb he hact₀ hk') (BaseChangeScalarAction.UU_rho₂ e hE hb he hact₀ hk') (BaseChangeScalarAction.UU_comm_transition e hE hb he hact₀ hτ' hk')
  have H : SemilinearInducedMaps.CompIsEventuallyTransition U f g := SemilinearInducedMaps.compIsEventuallyTransition_semilinearTowerMap U 𝒜 ℬ ρA ρO τ hτ _ (BaseChangeScalarAction.UD_smul e hE he hact₀ hk) (BaseChangeScalarAction.UD_rho e hE he hact₀ hk)
    (BaseChangeScalarAction.UD_comm_transition e hE he hact₀ hτ hk) τ' hτ' _ (BaseChangeScalarAction.UU_smul₂ e hE hb he hact₀ hk') (BaseChangeScalarAction.UU_rho₂ e hE hb he hact₀ hk')
    (BaseChangeScalarAction.UU_comm_transition e hE hb he hact₀ hτ' hk') fun i => ⟨(hτi' i).trans (hτi (τ' i)),
      fun n v => Subtype.ext (funext fun x => SemilinearInverseMaps.uU_uD_eq_transition e hE hb he hk hk' n i _ (v.1 x))⟩
  have H' : SemilinearInducedMaps.CompIsEventuallyTransition U g f := SemilinearInducedMaps.compIsEventuallyTransition_semilinearTowerMap U 𝒜 ℬ ρO ρA τ' hτ' _ (BaseChangeScalarAction.UU_smul₂ e hE hb he hact₀ hk')
    (BaseChangeScalarAction.UU_rho₂ e hE hb he hact₀ hk') (BaseChangeScalarAction.UU_comm_transition e hE hb he hact₀ hτ' hk') τ hτ _ (BaseChangeScalarAction.UD_smul e hE he hact₀ hk)
    (BaseChangeScalarAction.UD_rho e hE he hact₀ hk) (BaseChangeScalarAction.UD_comm_transition e hE he hact₀ hτ hk) fun i => ⟨(hτi i).trans (hτi' (τ i)),
      fun n w => Subtype.ext (funext fun x => SemilinearInverseMaps.uD_uU_eq_transition e hb he hk hk' n i _ (w.1 x))⟩
  obtain ⟨e₁, he₁⟩ := ((hL (fun n => MvPolynomial σ (TensorExtensionRing O A (R₀ n))) U).2.2.2.2.2.2 _ ρA ((𝒳.tw P M).cy 𝒜 ℬ)).2.2.2.2 θ j
  obtain ⟨e₂, he₂⟩ := ((hL (fun n => MvPolynomial σ (R₀ n)) U).2.2.2.2.2.2 _ ρO ((𝒳₀.tw P M').cy 𝒜 ℬ)).2.2.2.2 θ j
  let E₀ := SemilinearInducedMaps.towerLimitEquiv U hL (f.cone θ) (g.cone θ) (SemilinearInducedMaps.inv_cone U f g H θ) (SemilinearInducedMaps.inv_cone U g f H' θ) j
  refine ⟨(e₁.symm.trans E₀.toAddEquiv).trans e₂, fun b x => ?_⟩
  have h1 : e₁.symm (b • x) = b • e₁.symm x :=
    e₁.injective (by rw [e₁.apply_symm_apply, he₁, e₁.apply_symm_apply]; rfl)
  show e₂ (E₀ (e₁.symm (b • x))) = _
  rw [h1, map_smul, he₂]
  rfl
end BaseChangeScalarAction
end Classicality

namespace Classicality
namespace BaseChangeScalarAction
open ChangeOfWeight CategoryTheory
section
variable {O A C Γ : Type} [CommRing O] [CommRing A] [CommRing C] [Algebra O A] [Algebra O C] [Group Γ] {U : Ultrafilter ℕ}
  {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  {𝒴 : PrimeToPFunctor C Γ U fun n => TensorExtensionRing O C (R₀ n)} (e : ∀ n M, ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V)
  (e' : ∀ n M, ((𝒴.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V) (hb' : ∀ n X, Function.Bijective (e' n X))
def V (n : ℕ) (X : ModuleCat.{0} A) (Z : ModuleCat.{0} C) (s : (underlyingModuleFunctor O).obj X ⟶ (underlyingModuleFunctor O).obj Z) :
    ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj Z).V :=
  (TowerFibreMaps.mapUpFromBase 𝒴 e' hb' n Z (𝟙 _)).comp (TowerFibreMaps.dn 𝒳 e n X s)
theorem V_val (n : ℕ) (X : ModuleCat.{0} A) (Z : ModuleCat.{0} C) (s : (underlyingModuleFunctor O).obj X ⟶ (underlyingModuleFunctor O).obj Z) (v) :
    V e e' hb' n X Z s v = TowerFibreMaps.mapUpFromBase 𝒴 e' hb' n Z (𝟙 _) (TowerFibreMaps.dn 𝒳 e n X s v) := rfl
variable {e e' hb'}
theorem V_map (hE : IsExt 𝒳₀ 𝒳 e) (hE' : IsExt 𝒳₀ 𝒴 e') (n : ℕ) {X X' : ModuleCat.{0} A} {Z Z' : ModuleCat.{0} C} (q : X ⟶ X')
    (q' : Z ⟶ Z') (s : (underlyingModuleFunctor O).obj X' ⟶ (underlyingModuleFunctor O).obj Z') (s₀ : (underlyingModuleFunctor O).obj X ⟶ (underlyingModuleFunctor O).obj Z)
    (h : (underlyingModuleFunctor O).map q ≫ s = s₀ ≫ (underlyingModuleFunctor O).map q') (v) :
    V e e' hb' n X' Z' s (((𝒳.F n).map q).hom v) = ((𝒴.F n).map q').hom (V e e' hb' n X Z s₀ v) := by
  rw [V_val, V_val, TowerFibreMaps.dn_map hE, h, ← TowerFibreMaps.Fm_dn_eq_dn_comp, TowerFibreMaps.upm_Fm_eq_upm_comp, TowerFibreMaps.map_fibreUp hb' hE', Category.comp_id, Category.id_comp]
theorem V_inl (hE : IsExt 𝒳₀ 𝒳 e) (hE' : IsExt 𝒳₀ 𝒴 e') (n : ℕ) (X : ModuleCat.{0} A) (Z : ModuleCat.{0} C)
    (s : (underlyingModuleFunctor O).obj X ⟶ (underlyingModuleFunctor O).obj Z) (r : R₀ n) (v) :
    V e e' hb' n X Z s (TensorExtensionRing.inl O A (R₀ n) r • v) = TensorExtensionRing.inl O C (R₀ n) r • V e e' hb' n X Z s v := by
  rw [V_val, V_val, TowerFibreMaps.dn_inl hE, TowerFibreMaps.fibreUp_smul_eq_inl_smul hb' hE']
theorem V_rho (hE : IsExt 𝒳₀ 𝒳 e) (hE' : IsExt 𝒳₀ 𝒴 e') (n : ℕ) (X : ModuleCat.{0} A) (Z : ModuleCat.{0} C)
    (s : (underlyingModuleFunctor O).obj X ⟶ (underlyingModuleFunctor O).obj Z) (γ : Γ) (v) :
    V e e' hb' n X Z s (((𝒳.F n).obj X).ρ γ v) = ((𝒴.F n).obj Z).ρ γ (V e e' hb' n X Z s v) := by
  rw [V_val, V_val, TowerFibreMaps.dn_rho hE, TowerFibreMaps.fibreUp_equivariant hb' hE']
theorem V_V (hb : ∀ n X, Function.Bijective (e n X)) (hE : IsExt 𝒳₀ 𝒳 e) (n : ℕ) {X X' : ModuleCat.{0} A} {Z : ModuleCat.{0} C}
    (s : (underlyingModuleFunctor O).obj X ⟶ (underlyingModuleFunctor O).obj Z) (s' : (underlyingModuleFunctor O).obj Z ⟶ (underlyingModuleFunctor O).obj X') (q : X ⟶ X') (h : s ≫ s' = (underlyingModuleFunctor O).map q) (v) :
    V e' e hb n Z X' s' (V e e' hb' n X Z s v) = ((𝒳.F n).map q).hom v := by
  rw [V_val, V_val, TowerFibreMaps.fibreDown_fibreUp, TowerFibreMaps.Fm_dn_eq_dn_comp]
  exact TowerFibreMaps.fibreUp_fibreDown hb hE n _ _ q (by rw [Category.id_comp, Category.comp_id, h]) v
end
end BaseChangeScalarAction
end Classicality

namespace Classicality
namespace BaseChangeScalarAction
open ChangeOfWeight CategoryTheory
section
variable {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B] {R₀ : ℕ → Type}
  [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)]
theorem mapA_inl (g : A →ₐ[O] B) (n : ℕ) (r : R₀ n) : TensorExtensionRing.mapA (R₀ n) g (TensorExtensionRing.inl O A (R₀ n) r) = TensorExtensionRing.inl O B (R₀ n) r := by
  change Algebra.TensorProduct.map (AlgHom.id O (R₀ n)) g (r ⊗ₜ[O] (1 : A)) = r ⊗ₜ[O] (1 : B)
  rw [Algebra.TensorProduct.map_tmul, map_one]; rfl
theorem mapA_inr (g : A →ₐ[O] B) (n : ℕ) (a : A) : TensorExtensionRing.mapA (R₀ n) g (TensorExtensionRing.inr O A (R₀ n) a) = TensorExtensionRing.inr O B (R₀ n) (g a) := by
  change Algebra.TensorProduct.map (AlgHom.id O (R₀ n)) g ((1 : R₀ n) ⊗ₜ[O] a) = (1 : R₀ n) ⊗ₜ[O] g a
  rw [Algebra.TensorProduct.map_tmul]; rfl
variable {Δ : Type} [Monoid Δ] {M : ProfiniteCoefficientModule A Δ} {M' : ProfiniteCoefficientModule B Δ} {g : A →ₐ[O] B} {e₀ : M.X ≃+ M'.X}
  (he : ∀ a v, e₀ (a • v) = g a • e₀ v)
include he in
theorem hf (o : O) (v : M.X) : e₀ (algebraMap O A o • v) = algebraMap O B o • e₀ v := by rw [he, AlgHom.commutes]
include he in
theorem heS (a : A) (w : M'.X) : e₀.symm (g a • w) = a • e₀.symm w :=
  e₀.injective (by rw [he, e₀.apply_symm_apply, e₀.apply_symm_apply])
include he in
theorem hf' (o : O) (w : M'.X) : e₀.symm (algebraMap O B o • w) = algebraMap O A o • e₀.symm w := by
  rw [← AlgHom.commutes g, heS he]
theorem symm_act (hact₀ : ∀ δ v, e₀ (M.act δ v) = M'.act δ (e₀ v)) (δ : Δ) (w : M'.X) :
    e₀.symm (M'.act δ w) = M.act δ (e₀.symm w) :=
  e₀.injective (by rw [hact₀, e₀.apply_symm_apply, e₀.apply_symm_apply])
end
section
variable {O A B Γ : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B] [Group Γ] {U : Ultrafilter ℕ}
  {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  {𝒴 : PrimeToPFunctor B Γ U fun n => TensorExtensionRing O B (R₀ n)} {e : ∀ n M, ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V}
  {e' : ∀ n M, ((𝒴.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V} (hE : IsExt 𝒳₀ 𝒳 e) (hE' : IsExt 𝒳₀ 𝒴 e')
  (hb : ∀ n X, Function.Bijective (e n X)) (hb' : ∀ n X, Function.Bijective (e' n X)) (g : A →ₐ[O] B)
include hE hE' in
theorem baseChangeMap_smul_eq_map_smul (n : ℕ) (N : Type) [AddCommGroup N] [Module A N] (N' : Type) [AddCommGroup N'] [Module B N']
    (s : (underlyingModuleFunctor O).obj (ModuleCat.of A N) ⟶ (underlyingModuleFunctor O).obj (ModuleCat.of B N'))
    (h : ∀ a, (underlyingModuleFunctor O).map (ModuleCat.ofHom (a • LinearMap.id : N →ₗ[A] N)) ≫ s =
      s ≫ (underlyingModuleFunctor O).map (ModuleCat.ofHom (g a • LinearMap.id : N' →ₗ[B] N'))) (x : TensorExtensionRing O A (R₀ n)) (v) :
    BaseChangeScalarAction.V e e' hb' n _ _ s (x • v) = TensorExtensionRing.mapA (R₀ n) g x • BaseChangeScalarAction.V e e' hb' n _ _ s v := by
  induction x using TensorProduct.induction_on with
  | zero => erw [zero_smul, map_zero, map_zero, zero_smul]
  | tmul r a =>
    rw [SemilinearInverseMaps.tmul_eq, mul_smul, BaseChangeScalarAction.V_inl hE hE', TowerFibreMaps.inr_smul hE, BaseChangeScalarAction.V_map hE hE' n _ _ _ _ (h a),
      ← TowerFibreMaps.inr_smul hE', map_mul, mapA_inl, mapA_inr, mul_smul]
  | add x y hx hy => erw [add_smul, map_add, hx, hy, map_add, add_smul]
include hE hE' in
theorem baseChangeMap_map_smul_eq_smul (n : ℕ) (N' : Type) [AddCommGroup N'] [Module B N'] (N : Type) [AddCommGroup N] [Module A N]
    (s : (underlyingModuleFunctor O).obj (ModuleCat.of B N') ⟶ (underlyingModuleFunctor O).obj (ModuleCat.of A N))
    (h : ∀ a, (underlyingModuleFunctor O).map (ModuleCat.ofHom (g a • LinearMap.id : N' →ₗ[B] N')) ≫ s =
      s ≫ (underlyingModuleFunctor O).map (ModuleCat.ofHom (a • LinearMap.id : N →ₗ[A] N))) (x : TensorExtensionRing O A (R₀ n)) (w) :
    BaseChangeScalarAction.V e' e hb n _ _ s (TensorExtensionRing.mapA (R₀ n) g x • w) = x • BaseChangeScalarAction.V e' e hb n _ _ s w := by
  induction x using TensorProduct.induction_on with
  | zero => erw [map_zero, zero_smul, map_zero, zero_smul]
  | tmul r a =>
    rw [SemilinearInverseMaps.tmul_eq, map_mul, mapA_inl, mapA_inr, mul_smul, BaseChangeScalarAction.V_inl hE' hE, TowerFibreMaps.inr_smul hE',
      BaseChangeScalarAction.V_map hE' hE n _ _ _ _ (h a), ← TowerFibreMaps.inr_smul hE, mul_smul]
  | add x y hx hy => erw [map_add, add_smul, map_add, hx, hy, add_smul]
end
end BaseChangeScalarAction
end Classicality

end
end
section

noncomputable section

namespace Classicality
namespace BaseChangeRestrictedMaps
open ChangeOfWeight CategoryTheory
section
variable {O A B Γ 𝒢 σ : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B] [Group Γ] [Group 𝒢]
  {U : Ultrafilter ℕ} {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀}
  {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)} {𝒴 : PrimeToPFunctor B Γ U fun n => TensorExtensionRing O B (R₀ n)}
  (e : ∀ n M, ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V) (e' : ∀ n M, ((𝒴.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V)
  (hE : IsExt 𝒳₀ 𝒳 e) (hE' : IsExt 𝒳₀ 𝒴 e') (hb : ∀ n X, Function.Bijective (e n X)) (hb' : ∀ n X, Function.Bijective (e' n X))
  {P : HeckeMonoidDatum Γ 𝒢 σ} {M : ProfiniteCoefficientModule A P.Δ} {M' : ProfiniteCoefficientModule B P.Δ} {g : A →ₐ[O] B} {e₀ : M.X ≃+ M'.X} (he : ∀ a v, e₀ (a • v) = g a • e₀ v)
  (hact₀ : ∀ δ v, e₀ (M.act δ v) = M'.act δ (e₀ v))
  {τ : ℕ → ℕ} (hτ : Monotone τ) (hk : ∀ i, ∀ v ∈ M.F (τ i), e₀ v ∈ M'.F i) {τ' : ℕ → ℕ} (hτ' : Monotone τ')
  (hk' : ∀ i, ∀ w ∈ M'.F (τ' i), e₀.symm w ∈ M.F i)
def uF (n i : ℕ) : FX P (𝒳.F n) (M.q (τ i)) →+ FX P (𝒴.F n) (M'.q i) :=
  BaseChangeScalarAction.V e e' hb' n _ _ (TowerFibreMaps.mB M M' e₀.toAddMonoidHom (BaseChangeScalarAction.hf he) (τ i) i (hk i))
def uR (n i : ℕ) : FX P (𝒴.F n) (M'.q (τ' i)) →+ FX P (𝒳.F n) (M.q i) :=
  BaseChangeScalarAction.V e' e hb n _ _ (TowerFibreMaps.mB M' M e₀.symm.toAddMonoidHom (BaseChangeScalarAction.hf' he) (τ' i) i (hk' i))
include hE hE' hact₀ in
theorem uF_comm_act (n i : ℕ) (δ : P.Δ) (v) :
    uF e e' hb' he hk n i (fm (𝒳.F n) ((M.q (τ i)).act δ) v) = fm (𝒴.F n) ((M'.q i).act δ) (uF e e' hb' he hk n i v) :=
  BaseChangeScalarAction.V_map hE hE' n _ _ _ _ (TowerFibreMaps.act_comp_mB (hk i) hact₀ δ) v
include hE hE' hact₀ in
theorem uR_comm_act (n i : ℕ) (δ : P.Δ) (w) :
    uR e e' hb he hk' n i (fm (𝒴.F n) ((M'.q (τ' i)).act δ) w) = fm (𝒳.F n) ((M.q i).act δ) (uR e e' hb he hk' n i w) :=
  BaseChangeScalarAction.V_map hE' hE n _ _ _ _ (TowerFibreMaps.act_comp_mB (hk' i) (BaseChangeScalarAction.symm_act hact₀) δ) w
def InducedFibreMapForward (n i : ℕ) : ((𝒳.tw P M).N n (τ i)).V →+ ((𝒴.tw P M').N n i).V :=
  SemilinearInducedMaps.inducedSemilinearMap (uF e e' hb' he hk n i) (uF_comm_act e e' hE hE' hb' he hact₀ hk n i)
def InducedFibreMapReverse (n i : ℕ) : ((𝒴.tw P M').N n (τ' i)).V →+ ((𝒳.tw P M).N n i).V :=
  SemilinearInducedMaps.inducedSemilinearMap (uR e e' hb he hk' n i) (uR_comm_act e e' hE hE' hb he hact₀ hk' n i)
theorem UF_smul₂ (n i : ℕ) (s : MvPolynomial σ (TensorExtensionRing O A (R₀ n))) (v) :
    InducedFibreMapForward e e' hE hE' hb' he hact₀ hk n i (RingHom.id _ s • v) =
      MvPolynomial.map (TensorExtensionRing.mapA (R₀ n) g) s • InducedFibreMapForward e e' hE hE' hb' he hact₀ hk n i v := by
  have h := SemilinearInducedMaps.inducedSemilinearMap_polynomial_action (uF e e' hb' he hk n i) (uF_comm_act e e' hE hE' hb' he hact₀ hk n i) (RingHom.id _) (TensorExtensionRing.mapA (R₀ n) g)
    (fun x w => BaseChangeScalarAction.baseChangeMap_smul_eq_map_smul hE hE' hb' g n _ _ _ (fun a => TowerFibreMaps.smul_comp_mB (hk i) a (g a) (he a)) x w) s v
  rw [MvPolynomial.map_id] at h
  exact h
theorem UR_smul (n i : ℕ) (s : MvPolynomial σ (TensorExtensionRing O A (R₀ n))) (w) :
    InducedFibreMapReverse e e' hE hE' hb he hact₀ hk' n i (MvPolynomial.map (TensorExtensionRing.mapA (R₀ n) g) s • w) =
      RingHom.id _ s • InducedFibreMapReverse e e' hE hE' hb he hact₀ hk' n i w := by
  have h := SemilinearInducedMaps.inducedSemilinearMap_polynomial_action (uR e e' hb he hk' n i) (uR_comm_act e e' hE hE' hb he hact₀ hk' n i) (TensorExtensionRing.mapA (R₀ n) g) (RingHom.id _)
    (fun x w => BaseChangeScalarAction.baseChangeMap_map_smul_eq_smul hE hE' hb g n _ _ _ (fun a => TowerFibreMaps.smul_comp_mB (hk' i) (g a) a (BaseChangeScalarAction.heS he a)) x w) s w
  rw [MvPolynomial.map_id] at h
  exact h
theorem UF_rho₂ (n i : ℕ) (γ : Γ) (v) :
    InducedFibreMapForward e e' hE hE' hb' he hact₀ hk n i (((𝒳.tw P M).N n (τ i)).ρ γ v) =
      ((𝒴.tw P M').N n i).ρ γ (InducedFibreMapForward e e' hE hE' hb' he hact₀ hk n i v) :=
  SemilinearInducedMaps.inducedSemilinearMap_group_action _ _ (fun γ v => BaseChangeScalarAction.V_rho hE hE' n _ _ _ γ v) γ v
theorem UR_rho (n i : ℕ) (γ : Γ) (w) :
    InducedFibreMapReverse e e' hE hE' hb he hact₀ hk' n i (((𝒴.tw P M').N n (τ' i)).ρ γ w) =
      ((𝒳.tw P M).N n i).ρ γ (InducedFibreMapReverse e e' hE hE' hb he hact₀ hk' n i w) :=
  SemilinearInducedMaps.inducedSemilinearMap_group_action _ _ (fun γ w => BaseChangeScalarAction.V_rho hE' hE n _ _ _ γ w) γ w
theorem UF_comm_transition (n i i' : ℕ) (h : i ≤ i') (v) :
    InducedFibreMapForward e e' hE hE' hb' he hact₀ hk n i (((𝒳.tw P M).tr n (hτ h)).hom v) =
      ((𝒴.tw P M').tr n h).hom (InducedFibreMapForward e e' hE hE' hb' he hact₀ hk n i' v) :=
  Subtype.ext (funext fun x => BaseChangeScalarAction.V_map hE hE' n _ _ _ _ (TowerFibreMaps.transition_comp_mB (hk i) (hk i') (hτ h) h) (v.1 x))
theorem UR_comm_transition (n i i' : ℕ) (h : i ≤ i') (w) :
    InducedFibreMapReverse e e' hE hE' hb he hact₀ hk' n i (((𝒴.tw P M').tr n (hτ' h)).hom w) =
      ((𝒳.tw P M).tr n h).hom (InducedFibreMapReverse e e' hE hE' hb he hact₀ hk' n i' w) :=
  Subtype.ext (funext fun x => BaseChangeScalarAction.V_map hE' hE n _ _ _ _ (TowerFibreMaps.transition_comp_mB (hk' i) (hk' i') (hτ' h) h) (w.1 x))
theorem UR_UF_eq_transition (n i : ℕ) (h : i ≤ τ (τ' i)) (v) :
    InducedFibreMapReverse e e' hE hE' hb he hact₀ hk' n i (InducedFibreMapForward e e' hE hE' hb' he hact₀ hk n (τ' i) v) = ((𝒳.tw P M).tr n h).hom v :=
  Subtype.ext (funext fun x => BaseChangeScalarAction.V_V hb hE n _ _ _
    (TowerFibreMaps.mB_comp_mB_eq_transition (hk (τ' i)) _ (BaseChangeScalarAction.hf' he) (fun v => e₀.symm_apply_apply v) (hk' i) h) (v.1 x))
theorem UF_UR_eq_transition (n i : ℕ) (h : i ≤ τ' (τ i)) (w) :
    InducedFibreMapForward e e' hE hE' hb' he hact₀ hk n i (InducedFibreMapReverse e e' hE hE' hb he hact₀ hk' n (τ i) w) = ((𝒴.tw P M').tr n h).hom w :=
  Subtype.ext (funext fun x => BaseChangeScalarAction.V_V hb' hE' n _ _ _
    (TowerFibreMaps.mB_comp_mB_eq_transition (hk' (τ i)) _ (BaseChangeScalarAction.hf he) (fun w => e₀.apply_symm_apply w) (hk i) h) (w.1 x))
end
end BaseChangeRestrictedMaps
end Classicality

namespace Classicality
namespace BaseChangeRestrictedMaps
open ChangeOfWeight Filter CategoryTheory
open scoped Classical
theorem cb : BaseChangeClauses.BaseChangeThirdClause := by
  intro hL O Γ 𝒢 σ Y _ _ _ _ U R₀ _ _ 𝒳₀ P 𝒜 ℬ A _ _ 𝒳 e M hE hb hN B _ _ g 𝒴 e' M' hE' hb' hN' hS θ j
  obtain ⟨e₀, he, hact₀, hF1, hF2⟩ := hS
  obtain ⟨τ, hτ, hτi, hk⟩ := TowerFibreMaps.depth (fun i k => ∀ v ∈ M.F k, e₀ v ∈ M'.F i)
    (fun i k k' h hkk v hv => h v (M.anti hkk hv)) hF1
  obtain ⟨τ', hτ', hτi', hk'⟩ := TowerFibreMaps.depth (fun i k => ∀ w ∈ M'.F k, e₀.symm w ∈ M.F i)
    (fun i k k' h hkk w hw => h w (M'.anti hkk hw)) (fun i => (hF2 i).imp fun k hk w hw => hk _ (by rwa [e₀.apply_symm_apply]))
  let ρA : ∀ n, MvPolynomial σ (TensorExtensionRing O A (R₀ n)) →+* MvPolynomial σ (TensorExtensionRing O A (R₀ n)) := fun n => RingHom.id _
  let ρB : ∀ n, MvPolynomial σ (TensorExtensionRing O A (R₀ n)) →+* MvPolynomial σ (TensorExtensionRing O B (R₀ n)) := fun n => MvPolynomial.map (TensorExtensionRing.mapA (R₀ n) g)
  let f := SemilinearInducedMaps.twS 𝒜 ℬ (𝒩 := 𝒳.tw P M) (𝒩' := 𝒴.tw P M') ρA ρB τ hτ (BaseChangeRestrictedMaps.InducedFibreMapForward e e' hE hE' hb' he hact₀ hk)
    (BaseChangeRestrictedMaps.UF_smul₂ e e' hE hE' hb' he hact₀ hk) (BaseChangeRestrictedMaps.UF_rho₂ e e' hE hE' hb' he hact₀ hk)
    (BaseChangeRestrictedMaps.UF_comm_transition e e' hE hE' hb' he hact₀ hτ hk)
  let g' := SemilinearInducedMaps.twS 𝒜 ℬ (𝒩 := 𝒴.tw P M') (𝒩' := 𝒳.tw P M) ρB ρA τ' hτ' (BaseChangeRestrictedMaps.InducedFibreMapReverse e e' hE hE' hb he hact₀ hk')
    (BaseChangeRestrictedMaps.UR_smul e e' hE hE' hb he hact₀ hk') (BaseChangeRestrictedMaps.UR_rho e e' hE hE' hb he hact₀ hk')
    (BaseChangeRestrictedMaps.UR_comm_transition e e' hE hE' hb he hact₀ hτ' hk')
  have H : SemilinearInducedMaps.CompIsEventuallyTransition U f g' := SemilinearInducedMaps.compIsEventuallyTransition_semilinearTowerMap U 𝒜 ℬ ρA ρB τ hτ _ (BaseChangeRestrictedMaps.UF_smul₂ e e' hE hE' hb' he hact₀ hk)
    (BaseChangeRestrictedMaps.UF_rho₂ e e' hE hE' hb' he hact₀ hk) (BaseChangeRestrictedMaps.UF_comm_transition e e' hE hE' hb' he hact₀ hτ hk) τ' hτ' _
    (BaseChangeRestrictedMaps.UR_smul e e' hE hE' hb he hact₀ hk') (BaseChangeRestrictedMaps.UR_rho e e' hE hE' hb he hact₀ hk')
    (BaseChangeRestrictedMaps.UR_comm_transition e e' hE hE' hb he hact₀ hτ' hk') fun i => ⟨(hτi' i).trans (hτi (τ' i)),
      fun n v => BaseChangeRestrictedMaps.UR_UF_eq_transition e e' hE hE' hb hb' he hact₀ hk hk' n i _ v⟩
  have H' : SemilinearInducedMaps.CompIsEventuallyTransition U g' f := SemilinearInducedMaps.compIsEventuallyTransition_semilinearTowerMap U 𝒜 ℬ ρB ρA τ' hτ' _ (BaseChangeRestrictedMaps.UR_smul e e' hE hE' hb he hact₀ hk')
    (BaseChangeRestrictedMaps.UR_rho e e' hE hE' hb he hact₀ hk') (BaseChangeRestrictedMaps.UR_comm_transition e e' hE hE' hb he hact₀ hτ' hk') τ hτ _
    (BaseChangeRestrictedMaps.UF_smul₂ e e' hE hE' hb' he hact₀ hk) (BaseChangeRestrictedMaps.UF_rho₂ e e' hE hE' hb' he hact₀ hk)
    (BaseChangeRestrictedMaps.UF_comm_transition e e' hE hE' hb' he hact₀ hτ hk) fun i => ⟨(hτi i).trans (hτi' (τ i)),
      fun n w => BaseChangeRestrictedMaps.UF_UR_eq_transition e e' hE hE' hb hb' he hact₀ hk hk' n i _ w⟩
  obtain ⟨e₁, he₁⟩ := ((hL (fun n => MvPolynomial σ (TensorExtensionRing O A (R₀ n))) U).2.2.2.2.2.2 _ ρA ((𝒳.tw P M).cy 𝒜 ℬ)).2.2.2.2 θ j
  obtain ⟨e₂, he₂⟩ := ((hL (fun n => MvPolynomial σ (TensorExtensionRing O B (R₀ n))) U).2.2.2.2.2.2 _ ρB ((𝒴.tw P M').cy 𝒜 ℬ)).2.2.2.2 θ j
  let E₀ := SemilinearInducedMaps.towerLimitEquiv U hL (f.cone θ) (g'.cone θ) (SemilinearInducedMaps.inv_cone U f g' H θ) (SemilinearInducedMaps.inv_cone U g' f H' θ) j
  refine ⟨(e₁.symm.trans E₀.toAddEquiv).trans e₂, fun b x => ?_⟩
  have h1 : e₁.symm (b • x) = b • e₁.symm x :=
    e₁.injective (by rw [e₁.apply_symm_apply, he₁, e₁.apply_symm_apply]; rfl)
  show e₂ (E₀ (e₁.symm (b • x))) = _
  rw [h1, map_smul, he₂]
  rfl
end BaseChangeRestrictedMaps
end Classicality

namespace Classicality
namespace BaseChangeRestrictedMaps
open ChangeOfWeight CategoryTheory
section
variable {O A Δ : Type} [CommRing O] [CommRing A] [Algebra O A] [Monoid Δ]
def algebraMapCompModule (X : Type) [AddCommGroup X] [Module A X] : Module O X := Module.compHom X (algebraMap O A)
def submoduleRestrictBase {X : Type} [AddCommGroup X] [Module A X] (p : Submodule A X) : @Submodule O X _ _ (algebraMapCompModule (O := O) (A := A) X) :=
  letI := algebraMapCompModule (O := O) (A := A) X
  { carrier := p
    add_mem' := p.add_mem
    zero_mem' := p.zero_mem
    smul_mem' := fun o v h => p.smul_mem (algebraMap O A o) h }
def profiniteRestrictBase (M : ProfiniteCoefficientModule A Δ) : ProfiniteCoefficientModule O Δ :=
  letI := algebraMapCompModule (O := O) (A := A) M.X
  { X := M.X
    md := algebraMapCompModule (O := O) (A := A) M.X
    act := { toFun := fun δ => { toFun := M.act δ, map_add' := map_add _, map_smul' := fun o v => (M.act δ).map_smul (algebraMap O A o) v }
             map_one' := LinearMap.ext fun v => by
               show M.act 1 v = v
               rw [map_one]; rfl
             map_mul' := fun δ δ' => LinearMap.ext fun v => by
               show M.act (δ * δ') v = M.act δ (M.act δ' v)
               rw [map_mul]; rfl }
    F := fun i => submoduleRestrictBase (M.F i)
    anti := fun i j h v hv => M.anti h hv
    stab := fun i δ v h => M.stab i δ v h
    fin := fun i => by
      have := M.fin i
      let q₁ := (Submodule.Quotient.restrictScalarsEquiv ℤ (M.F i)).symm.toLinearMap
      let q₂ := ((M.F i).restrictScalars ℤ).liftQ (((submoduleRestrictBase (O := O) (M.F i)).restrictScalars ℤ).mkQ ∘ₗ
        (AddMonoidHom.id M.X).toIntLinearMap) fun v hv => (Submodule.Quotient.mk_eq_zero _).2 hv
      let q₃ := (Submodule.Quotient.restrictScalarsEquiv ℤ (submoduleRestrictBase (O := O) (M.F i))).toLinearMap
      refine Finite.of_surjective (fun x => q₃ (q₂ (q₁ x))) fun x => ?_
      induction x using Submodule.Quotient.induction_on with
      | H v => exact ⟨Submodule.Quotient.mk v, rfl⟩ }
variable (M : ProfiniteCoefficientModule A Δ)
def mR (i : ℕ) : (underlyingModuleFunctor O).obj (ModuleCat.of A (M.q i).X) ⟶ ModuleCat.of O ((profiniteRestrictBase (O := O) M).q i).X :=
  ModuleCat.ofHom (X := (underlyingModuleFunctor O).obj (ModuleCat.of A (M.q i).X))
    { toFun := TowerFibreMaps.qZ M (profiniteRestrictBase M) (AddMonoidHom.id M.X) i i fun v h => h
      map_add' := map_add _
      map_smul' := fun o x => by
        induction x using Submodule.Quotient.induction_on with
        | H v => rfl }
def tR (i : ℕ) : ModuleCat.of O ((profiniteRestrictBase (O := O) M).q i).X ⟶ (underlyingModuleFunctor O).obj (ModuleCat.of A (M.q i).X) :=
  ModuleCat.ofHom (Y := (underlyingModuleFunctor O).obj (ModuleCat.of A (M.q i).X))
    { toFun := TowerFibreMaps.qZ (profiniteRestrictBase M) M (AddMonoidHom.id M.X) i i fun v h => h
      map_add' := map_add _
      map_smul' := fun o x => by
        induction x using Submodule.Quotient.induction_on with
        | H v => rfl }
end
end BaseChangeRestrictedMaps
end Classicality

end
end
section

noncomputable section

namespace Classicality
namespace BaseChangeTransfer₂
open ChangeOfWeight CategoryTheory
section
variable {O A Δ : Type} [CommRing O] [CommRing A] [Algebra O A] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ)
theorem act_comp_mR (i : ℕ) (δ : Δ) : (underlyingModuleFunctor O).map (ModuleCat.ofHom ((M.q i).act δ)) ≫ BaseChangeRestrictedMaps.mR M i =
    BaseChangeRestrictedMaps.mR M i ≫ ModuleCat.ofHom (((BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M).q i).act δ) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v => rfl)
theorem tR_act (i : ℕ) (δ : Δ) : ModuleCat.ofHom (((BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M).q i).act δ) ≫ BaseChangeRestrictedMaps.tR M i =
    BaseChangeRestrictedMaps.tR M i ≫ (underlyingModuleFunctor O).map (ModuleCat.ofHom ((M.q i).act δ)) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v => rfl)
theorem transition_comp_mR {i i' : ℕ} (h : i ≤ i') : (underlyingModuleFunctor O).map (ModuleCat.ofHom (quotientTransition M h).1) ≫ BaseChangeRestrictedMaps.mR M i =
    BaseChangeRestrictedMaps.mR M i' ≫ ModuleCat.ofHom (quotientTransition (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M) h).1 :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v => rfl)
theorem tR_tr {i i' : ℕ} (h : i ≤ i') : ModuleCat.ofHom (quotientTransition (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M) h).1 ≫ BaseChangeRestrictedMaps.tR M i =
    BaseChangeRestrictedMaps.tR M i' ≫ (underlyingModuleFunctor O).map (ModuleCat.ofHom (quotientTransition M h).1) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v => rfl)
theorem mR_comp_tR (i : ℕ) : BaseChangeRestrictedMaps.mR (O := O) M i ≫ BaseChangeRestrictedMaps.tR M i = (underlyingModuleFunctor O).map (𝟙 _) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v => rfl)
theorem baseChange_restricted_maps_compat (i : ℕ) : BaseChangeRestrictedMaps.tR (O := O) M i ≫ BaseChangeRestrictedMaps.mR M i = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v => rfl)
end
end BaseChangeTransfer₂
end Classicality

namespace Classicality
namespace BaseChangeTransfer₂
open ChangeOfWeight CategoryTheory
section
variable {O A Γ 𝒢 σ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ}
  {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  (e : ∀ n M, ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V) (hE : IsExt 𝒳₀ 𝒳 e) (hb : ∀ n X, Function.Bijective (e n X))
  {P : HeckeMonoidDatum Γ 𝒢 σ} (M : ProfiniteCoefficientModule A P.Δ)
def uA (n i : ℕ) : FX P (𝒳.F n) (M.q i) →+ FX P (𝒳₀.F n) ((BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M).q i) :=
  TowerFibreMaps.dn 𝒳 e n _ (BaseChangeRestrictedMaps.mR M i)
def uB (n i : ℕ) : FX P (𝒳₀.F n) ((BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M).q i) →+ FX P (𝒳.F n) (M.q i) :=
  TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ (BaseChangeRestrictedMaps.tR M i)
include hE in
theorem uA_comm_act (n i : ℕ) (δ : P.Δ) (v) :
    uA e M n i (fm (𝒳.F n) ((M.q i).act δ) v) = fm (𝒳₀.F n) (((BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M).q i).act δ) (uA e M n i v) := by
  show TowerFibreMaps.dn 𝒳 e n _ _ (((𝒳.F n).map (ModuleCat.ofHom _)).hom v) = TowerFibreMaps.BaseFunctorMap 𝒳₀ n (ModuleCat.ofHom _) (TowerFibreMaps.dn 𝒳 e n _ _ v)
  rw [TowerFibreMaps.dn_map hE, TowerFibreMaps.Fm_dn_eq_dn_comp, BaseChangeTransfer₂.act_comp_mR]
include hE in
theorem uB_comm_act (n i : ℕ) (δ : P.Δ) (w) :
    uB e hb M n i (fm (𝒳₀.F n) (((BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M).q i).act δ) w) = fm (𝒳.F n) ((M.q i).act δ) (uB e hb M n i w) := by
  show TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ _ (TowerFibreMaps.BaseFunctorMap 𝒳₀ n (ModuleCat.ofHom _) w) = ((𝒳.F n).map (ModuleCat.ofHom _)).hom (TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ _ w)
  rw [TowerFibreMaps.upm_Fm_eq_upm_comp, TowerFibreMaps.map_fibreUp hb hE, BaseChangeTransfer₂.tR_act]
def IndToRestrictedScalars (n i : ℕ) : ((𝒳.tw P M).N n i).V →+ ((𝒳₀.tw P (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M)).N n i).V :=
  SemilinearInducedMaps.inducedSemilinearMap (uA e M n i) (uA_comm_act e hE M n i)
def IndFromRestrictedScalars (n i : ℕ) : ((𝒳₀.tw P (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M)).N n i).V →+ ((𝒳.tw P M).N n i).V :=
  SemilinearInducedMaps.inducedSemilinearMap (uB e hb M n i) (uB_comm_act e hE hb M n i)
theorem UA_smul₂ (n i : ℕ) (s : MvPolynomial σ (R₀ n)) (v) :
    IndToRestrictedScalars e hE M n i (MvPolynomial.map (TensorExtensionRing.inl O A (R₀ n)) s • v) = RingHom.id _ s • IndToRestrictedScalars e hE M n i v := by
  have h := SemilinearInducedMaps.inducedSemilinearMap_polynomial_action (uA e M n i) (uA_comm_act e hE M n i) (TensorExtensionRing.inl O A (R₀ n)) (RingHom.id (R₀ n))
    (fun r w => TowerFibreMaps.dn_inl hE n _ _ r w) s v
  rw [MvPolynomial.map_id] at h
  exact h
theorem UB_smul (n i : ℕ) (s : MvPolynomial σ (R₀ n)) (w) :
    IndFromRestrictedScalars e hE hb M n i (RingHom.id _ s • w) = MvPolynomial.map (TensorExtensionRing.inl O A (R₀ n)) s • IndFromRestrictedScalars e hE hb M n i w := by
  have h := SemilinearInducedMaps.inducedSemilinearMap_polynomial_action (uB e hb M n i) (uB_comm_act e hE hb M n i) (RingHom.id (R₀ n)) (TensorExtensionRing.inl O A (R₀ n))
    (fun r w => TowerFibreMaps.fibreUp_smul_eq_inl_smul hb hE n _ _ r w) s w
  rw [MvPolynomial.map_id] at h
  exact h
theorem UA_rho₂ (n i : ℕ) (γ : Γ) (v) :
    IndToRestrictedScalars e hE M n i (((𝒳.tw P M).N n i).ρ γ v) = ((𝒳₀.tw P (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M)).N n i).ρ γ (IndToRestrictedScalars e hE M n i v) :=
  SemilinearInducedMaps.inducedSemilinearMap_group_action _ _ (fun γ v => TowerFibreMaps.dn_rho hE n _ _ γ v) γ v
theorem UB_rho (n i : ℕ) (γ : Γ) (w) :
    IndFromRestrictedScalars e hE hb M n i (((𝒳₀.tw P (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M)).N n i).ρ γ w) = ((𝒳.tw P M).N n i).ρ γ (IndFromRestrictedScalars e hE hb M n i w) :=
  SemilinearInducedMaps.inducedSemilinearMap_group_action _ _ (fun γ w => TowerFibreMaps.fibreUp_equivariant hb hE n _ _ γ w) γ w
theorem UA_comm_transition (n i i' : ℕ) (h : i ≤ i') (v) :
    IndToRestrictedScalars e hE M n i (((𝒳.tw P M).tr n h).hom v) = ((𝒳₀.tw P (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M)).tr n h).hom (IndToRestrictedScalars e hE M n i' v) :=
  Subtype.ext (funext fun x => by
    show TowerFibreMaps.dn 𝒳 e n _ _ (((𝒳.F n).map (ModuleCat.ofHom _)).hom (v.1 x)) =
      TowerFibreMaps.BaseFunctorMap 𝒳₀ n (ModuleCat.ofHom _) (TowerFibreMaps.dn 𝒳 e n _ _ (v.1 x))
    rw [TowerFibreMaps.dn_map hE, TowerFibreMaps.Fm_dn_eq_dn_comp, BaseChangeTransfer₂.transition_comp_mR])
theorem UB_comm_transition (n i i' : ℕ) (h : i ≤ i') (w) :
    IndFromRestrictedScalars e hE hb M n i (((𝒳₀.tw P (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M)).tr n h).hom w) = ((𝒳.tw P M).tr n h).hom (IndFromRestrictedScalars e hE hb M n i' w) :=
  Subtype.ext (funext fun x => by
    show TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ _ (TowerFibreMaps.BaseFunctorMap 𝒳₀ n (ModuleCat.ofHom _) (w.1 x)) =
      ((𝒳.F n).map (ModuleCat.ofHom _)).hom (TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ _ (w.1 x))
    rw [TowerFibreMaps.upm_Fm_eq_upm_comp, TowerFibreMaps.map_fibreUp hb hE, BaseChangeTransfer₂.tR_tr])
theorem UB_UA_apply (n i : ℕ) (v) : IndFromRestrictedScalars e hE hb M n i (IndToRestrictedScalars e hE M n i v) = v :=
  Subtype.ext (funext fun x => by
    show TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ _ (TowerFibreMaps.dn 𝒳 e n _ _ (v.1 x)) = v.1 x
    rw [TowerFibreMaps.fibreUp_fibreDown hb hE n _ _ (𝟙 _) (BaseChangeTransfer₂.mR_comp_tR M i), CategoryTheory.Functor.map_id]; rfl)
theorem UA_UB_apply (n i : ℕ) (w) : IndToRestrictedScalars e hE M n i (IndFromRestrictedScalars e hE hb M n i w) = w :=
  Subtype.ext (funext fun x => by
    show TowerFibreMaps.dn 𝒳 e n _ _ (TowerFibreMaps.mapUpFromBase 𝒳 e hb n _ _ (w.1 x)) = w.1 x
    rw [TowerFibreMaps.fibreDown_fibreUp, BaseChangeTransfer₂.baseChange_restricted_maps_compat, TowerFibreMaps.Fm_id_apply])
end
end BaseChangeTransfer₂
end Classicality

namespace Classicality
namespace BaseChangeTransfer₂
open ChangeOfWeight Filter CategoryTheory
open scoped Classical
section
variable {O A Γ 𝒢 σ Y : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  {e : ∀ n M, ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V}
theorem sees (hE : IsExt 𝒳₀ 𝒳 e) {Δ : Type} [Monoid Δ] {N : ProfiniteCoefficientModule A Δ} (h : 𝒳.Sees N) : 𝒳₀.Sees (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) N) :=
  fun i => by
    obtain ⟨k, hk⟩ := h i
    refine ⟨k, fun x hx v => hk _ ?_ v⟩
    have := Ideal.mem_map_of_mem (algebraMap O A) hx
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hE.le k this
theorem transfer (hL : T.TwLaw) (hE : IsExt 𝒳₀ 𝒳 e) (hb : ∀ n X, Function.Bijective (e n X)) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
    (M : ProfiniteCoefficientModule A P.Δ) : (((𝒳.tw P M).cy 𝒜 ℬ).Bdd U ↔ ((𝒳₀.tw P (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M)).cy 𝒜 ℬ).Bdd U) ∧
      (∀ D, ((𝒳.tw P M).cy 𝒜 ℬ).Top U D ↔ ((𝒳₀.tw P (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M)).cy 𝒜 ℬ).Top U D) ∧
      ∀ j b, ((𝒳₀.tw P (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M)).cy 𝒜 ℬ).KillsCohomology₂ U j (cR σ b) →
        ((𝒳.tw P M).cy 𝒜 ℬ).KillsCohomology₂ U j (cR σ fun n => TensorExtensionRing.inl O A (R₀ n) (b n)) := by
  let ρ₁ : ∀ n, MvPolynomial σ (R₀ n) →+* MvPolynomial σ (TensorExtensionRing O A (R₀ n)) := fun n => MvPolynomial.map (TensorExtensionRing.inl O A (R₀ n))
  let ρ₂ : ∀ n, MvPolynomial σ (R₀ n) →+* MvPolynomial σ (R₀ n) := fun n => RingHom.id _
  let f := SemilinearInducedMaps.twS 𝒜 ℬ (𝒩 := 𝒳.tw P M) (𝒩' := 𝒳₀.tw P (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M)) ρ₁ ρ₂ id monotone_id
    (BaseChangeTransfer₂.IndToRestrictedScalars e hE M) (BaseChangeTransfer₂.UA_smul₂ e hE M) (BaseChangeTransfer₂.UA_rho₂ e hE M) (BaseChangeTransfer₂.UA_comm_transition e hE M)
  let g := SemilinearInducedMaps.twS 𝒜 ℬ (𝒩 := 𝒳₀.tw P (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M)) (𝒩' := 𝒳.tw P M) ρ₂ ρ₁ id monotone_id
    (BaseChangeTransfer₂.IndFromRestrictedScalars e hE hb M) (BaseChangeTransfer₂.UB_smul e hE hb M) (BaseChangeTransfer₂.UB_rho e hE hb M) (BaseChangeTransfer₂.UB_comm_transition e hE hb M)
  have hq : f.IsEventualQuasiIso U := SemilinearInducedMaps.quasiIso_of_levelwise_inverse U _ _ f rfl fun n i => ⟨g.f n i,
    fun j w => Subtype.ext (funext fun y => BaseChangeTransfer₂.UB_UA_apply e hE hb M n i (w.1 y)),
    fun j w => Subtype.ext (funext fun y => BaseChangeTransfer₂.UA_UB_apply e hE hb M n i (w.1 y))⟩
  obtain ⟨-, hB, hT, hK, -⟩ := (hL (fun n => MvPolynomial σ (R₀ n)) U).2.2.1 _ _ f hq
  have rA := (hL (fun n => MvPolynomial σ (TensorExtensionRing O A (R₀ n))) U).2.2.2.2.2.2 _ ρ₁ ((𝒳.tw P M).cy 𝒜 ℬ)
  have rO := (hL (fun n => MvPolynomial σ (R₀ n)) U).2.2.2.2.2.2 _ ρ₂ ((𝒳₀.tw P (BaseChangeRestrictedMaps.profiniteRestrictBase (O := O) M)).cy 𝒜 ℬ)
  refine ⟨rA.1.trans (hB.trans rO.1.symm), fun D => (rA.2.1 D).trans ((hT D).trans (rO.2.1 D).symm), fun j b h => ?_⟩
  have h₁ := (rA.2.2.1 j (cR σ b)).1 ((hK j (cR σ b)).2 ((rO.2.2.1 j (cR σ b)).2 h))
  have h₂ : (fun n => ρ₁ n (cR σ b n)) = cR σ fun n => TensorExtensionRing.inl O A (R₀ n) (b n) := funext fun n => MvPolynomial.map_C _ _
  rwa [h₂] at h₁
end
theorem fk : BaseChangeClauses.BaseChangeFirstSecondClauses := by
  intro hL O Γ 𝒢 σ Y _ _ _ _ U R₀ _ _ 𝒳₀ P 𝒜 ℬ A _ _ 𝒳 e M hE hb hN
  refine ⟨fun D hF N hS => ?_, fun j b hK N hS => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hF (BaseChangeRestrictedMaps.profiniteRestrictBase N) (sees hE hS)
    have := transfer hL hE hb P.bare 𝒜 ℬ N
    exact ⟨this.1.2 h₁, (this.2.1 D).2 h₂⟩
  · exact (transfer hL hE hb P 𝒜 ℬ N).2.2 j b (hK (BaseChangeRestrictedMaps.profiniteRestrictBase N) (sees hE hS))
end BaseChangeTransfer₂
end Classicality

end
end
section

namespace Classicality
theorem towerBaseRingChange_holds : T.TowerBaseRingChange := BaseChangeClauses.asm BaseChangeTransfer₂.fk BaseChangeRestrictedMaps.cb BaseChangeScalarAction.au
end Classicality

end
section

open ChangeOfWeight Filter IsLocalRing

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ModuleSplittingStatements
def ScalarSubring {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] {U : Ultrafilter ℕ} {R₀ : ℕ → Type}
    [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] (σ : Type) (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) (Λ : Set A) (n : ℕ) :
    Subring (MvPolynomial σ (TensorExtensionRing O A (R₀ n))) :=
  Subring.closure ({x | ∃ b, piPolynomialInclusion R₀ σ A b n = x} ∪ {x | ∃ a ∈ Λ, 𝒳.al σ a n = x})
structure MData {A Δ : Type} [CommRing A] [Monoid Δ] (O : Type) [CommRing O] [Algebra O A] (N N₀ : ProfiniteCoefficientModule A Δ) (Yv : A)
    (Λ : Set A) : Type where
  el : ℕ → N.X →+ N₀.X
  ι : N₀.X →+ N.X
  lamO : ∀ o, algebraMap O A o ∈ Λ
  elL : ∀ l, ∀ c ∈ Λ, ∀ v, el l (c • v) = c • el l v
  ιL : ∀ c ∈ Λ, ∀ v, ι (c • v) = c • ι v
  el0 : ∀ (a : A) v, el 0 (a • v) = a • el 0 v
  elA : ∀ l δ v, el l (N.act δ v) = N₀.act δ (el l v)
  ιA : ∀ δ v, ι (N₀.act δ v) = N.act δ (ι v)
  elF : ∀ l i, ∃ k, ∀ v ∈ N.F k, el l v ∈ N₀.F i
  ιF : ∀ i, ∃ k, ∀ v ∈ N₀.F k, ι v ∈ N.F i
  zero : ∀ v : N₀.X, Yv • v = 0
  sh : ∀ l v, el (l + 1) (Yv • v) = el l v
  con : ∀ l v, el l (ι v) = if l = 0 then v else 0
  sum : ∀ i, ∃ k, ∀ v, Yv ^ k • v ∈ N.F i ∧ v - ∑ l ∈ Finset.range k, Yv ^ l • ι (el l v) ∈ N.F i
def TowerOfModuleDatum : Prop := T.ForallBaseHeckeData fun O Γ _ σ _ _ _ _ _ U R₀ _ _ 𝒳₀ P 𝒜 ℬ => ∀ (A : Type) [CommRing A] [Algebra O A]
  (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) e (N N₀ : ProfiniteCoefficientModule A P.Δ) (Yv : A) (Λ : Set A), IsExt 𝒳₀ 𝒳 e →
  (∀ n X, Function.Bijective (e n X)) → MData O N N₀ Yv Λ →
  Nonempty (ComplexTower₂.Pow U (ScalarSubring σ 𝒳 Λ) (𝒳.cy P 𝒜 ℬ N) (𝒳.cy P 𝒜 ℬ N₀) (𝒳.al σ Yv))
def ModP : Prop := ∀ (O B₀ A₀ A Mo Δ : Type) [CommRing O] [CommRing B₀] [CommRing A₀] [CommRing A] [IsLocalRing A]
  [Algebra O A₀] [Algebra O A] [Monoid Δ] (φ : PowerSeries A₀ ≃ₐ[O] A) (ϖ : B₀) (deg : Mo → ℕ) (C : ℕ)
  (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f₀ : B₀ →+* A₀) (M : ProfiniteCoefficientModule A Δ) (xs : List A₀), CompleteLocalCoefficient A (φ (PowerSeries.C (f₀ ϖ))) →
  IsMono 𝔞 ((φ : PowerSeries A₀ →+* A).comp (PowerSeries.C.comp f₀)) Set.univ M →
  Nonempty (MData O ((xs.map fun x => φ (PowerSeries.C x)).foldl filteredQuotientSMul M)
    (filteredQuotientSMul ((xs.map fun x => φ (PowerSeries.C x)).foldl filteredQuotientSMul M) (φ PowerSeries.X)) (φ PowerSeries.X)
    (Set.range fun a => φ (PowerSeries.C a)))
def PowerSeriesRingSplitting : Prop := ∀ (O A₀ A Γ σ : Type) [CommRing O] [CommRing A₀] [CommRing A] [Algebra O A₀] [Algebra O A] [Group Γ]
  (U : Ultrafilter ℕ) (R₀ : ℕ → Type) [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] (φ : PowerSeries A₀ ≃ₐ[O] A)
  (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)), (∀ n, 𝒳.s n = TensorExtensionRing.inr O A (R₀ n)) →
  Spl (ScalarSubring σ 𝒳 (Set.range fun a => φ (PowerSeries.C a))) (𝒳.al σ (φ PowerSeries.X))
theorem asm (h₁ : TowerOfModuleDatum) (h₂ : ModP) (h₃ : PowerSeriesRingSplitting) : T.PowOfE := by
  intro O Γ 𝒢 σ Y _ _ _ _ U R₀ _ _ 𝒳₀ P 𝒜 ℬ B₀ A₀ A Mo _ _ _ _ _ _ φ 𝒳 e ϖ deg C 𝔞 f₀ M xs hE hb hI hG hM
  refine ⟨ScalarSubring σ 𝒳 (Set.range fun a => φ (PowerSeries.C a)), fun b n => Subring.subset_closure (Or.inl ⟨b, rfl⟩),
    fun a n => Subring.subset_closure (Or.inr ⟨_, ⟨a, rfl⟩, rfl⟩), h₃ O A₀ A Γ σ U R₀ φ 𝒳 hE.s₁, ?_⟩
  obtain ⟨D⟩ := h₂ O B₀ A₀ A Mo P.Δ φ ϖ deg C 𝔞 f₀ M xs hG hM
  exact h₁ O Γ 𝒢 σ Y U R₀ 𝒳₀ P 𝒜 ℬ A 𝒳 e _ _ _ _ hE hb D
end ModuleSplittingStatements
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InducedTransportedMaps
open ChangeOfWeight CategoryTheory
section
variable {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] {U : Ultrafilter ℕ} {R₀ : ℕ → Type}
  [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  {e : ∀ n (M : ModuleCat.{0} A), ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V}
  (hb : ∀ n X, Function.Bijective (e n X)) (n : ℕ)

def oHom {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (g : M →+ N)
    (hg : ∀ o x, g (algebraMap O A o • x) = algebraMap O A o • g x) :
    (underlyingModuleFunctor O).obj (ModuleCat.of A M) ⟶ (underlyingModuleFunctor O).obj (ModuleCat.of A N) :=
  ModuleCat.ofHom (X := (underlyingModuleFunctor O).obj (ModuleCat.of A M)) (Y := (underlyingModuleFunctor O).obj (ModuleCat.of A N))
    { toFun := g, map_add' := g.map_add, map_smul' := fun o x => hg o x }

def tq {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (g : M →+ N)
    (hg : ∀ o x, g (algebraMap O A o • x) = algebraMap O A o • g x) :
    ((𝒳.F n).obj (ModuleCat.of A M)).V →+ ((𝒳.F n).obj (ModuleCat.of A N)).V :=
  (AddEquiv.ofBijective _ (hb n (ModuleCat.of A N))).symm.toAddMonoidHom.comp
    ((((𝒳₀.F n).map (oHom g hg)).hom.toLinearMap.toAddMonoidHom).comp (e n (ModuleCat.of A M)))

theorem comparison_transportedMap {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (g : M →+ N)
    (hg : ∀ o x, g (algebraMap O A o • x) = algebraMap O A o • g x) (v) :
    e n (ModuleCat.of A N) (tq hb n g hg v) = ((𝒳₀.F n).map (oHom g hg)).hom (e n (ModuleCat.of A M) v) :=
  (AddEquiv.ofBijective _ (hb n (ModuleCat.of A N))).apply_symm_apply _

theorem tq_eq_iff_map_oHom {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (g : M →+ N)
    (hg : ∀ o x, g (algebraMap O A o • x) = algebraMap O A o • g x) (v w) :
    tq hb n g hg v = w ↔ ((𝒳₀.F n).map (oHom g hg)).hom (e n (ModuleCat.of A M) v) = e n (ModuleCat.of A N) w := by
  rw [← comparison_transportedMap hb n g hg v]; exact (hb n _).1.eq_iff.symm

variable {M N L : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup L] [Module A L]

theorem tq_tq_eq_tq_comp (g : M →+ N) (hg : ∀ o x, g (algebraMap O A o • x) = algebraMap O A o • g x) (g' : N →+ L)
    (hg' : ∀ o x, g' (algebraMap O A o • x) = algebraMap O A o • g' x) (v) :
    tq hb n g' hg' (tq hb n g hg v) = tq hb n (g'.comp g) (fun o x => by
      show g' (g _) = algebraMap O A o • g' (g x); rw [hg, hg']) v := by
  refine (tq_eq_iff_map_oHom hb n _ _ _ _).2 ?_
  rw [comparison_transportedMap, comparison_transportedMap]
  have : oHom (O := O) (g'.comp g) (fun o x => by show g' (g _) = algebraMap O A o • g' (g x); rw [hg, hg']) = oHom g hg ≫ oHom g' hg' := rfl
  rw [this, Functor.map_comp]; rfl

theorem transportedMap_add (g g' : M →+ N) (hg : ∀ o x, g (algebraMap O A o • x) = algebraMap O A o • g x)
    (hg' : ∀ o x, g' (algebraMap O A o • x) = algebraMap O A o • g' x) (v) :
    tq hb n (g + g') (fun o x => by simp only [AddMonoidHom.add_apply, hg, hg', smul_add]) v = tq hb n g hg v + tq hb n g' hg' v := by
  have := 𝒳₀.add n
  refine (tq_eq_iff_map_oHom hb n _ _ _ _).2 ?_
  rw [map_add, comparison_transportedMap, comparison_transportedMap]
  have : oHom (O := O) (g + g') (fun o x => by simp only [AddMonoidHom.add_apply, hg, hg', smul_add]) = oHom g hg + oHom g' hg' := rfl
  rw [this, Functor.map_add]; rfl

theorem transportedMap_zero (v) : tq hb n (0 : M →+ N) (fun (o : O) (x : M) => (smul_zero (algebraMap O A o)).symm) v = 0 := by
  have := 𝒳₀.add n
  refine (tq_eq_iff_map_oHom hb n _ _ _ _).2 ?_
  rw [map_zero]
  have : oHom (O := O) (0 : M →+ N) (fun (o : O) (x : M) => (smul_zero (algebraMap O A o)).symm) = 0 := rfl
  rw [this, Functor.map_zero]; rfl

def aH (g : M →ₗ[A] N) : M →+ N := g.toAddMonoidHom

theorem aH_algebraMap_smul (g : M →ₗ[A] N) : ∀ (o : O) (x : M), aH g (algebraMap O A o • x) = algebraMap O A o • aH g x :=
  fun o x => g.map_smul _ x

theorem tq_aH_eq_fm (hE : IsExt 𝒳₀ 𝒳 e) (g : M →ₗ[A] N) (v) :
    tq hb n (aH g) (aH_algebraMap_smul g) v = fm (𝒳.F n) g v := by
  refine (tq_eq_iff_map_oHom hb n _ _ _ _).2 ?_
  show _ = e n (ModuleCat.of A N) (((𝒳.F n).map (ModuleCat.ofHom g)).hom v)
  rw [hE.nat]; rfl

theorem tq_comm_rho (hE : IsExt 𝒳₀ 𝒳 e) (g : M →+ N) (hg : ∀ o x, g (algebraMap O A o • x) = algebraMap O A o • g x) (γ : Γ) (v) :
    tq hb n g hg (((𝒳.F n).obj (ModuleCat.of A M)).ρ γ v) = ((𝒳.F n).obj (ModuleCat.of A N)).ρ γ (tq hb n g hg v) := by
  refine (tq_eq_iff_map_oHom hb n _ _ _ _).2 ?_
  rw [hE.act, hE.act, comparison_transportedMap]
  exact Rep.hom_comm_apply _ γ _

theorem tq_inl_smul (hE : IsExt 𝒳₀ 𝒳 e) (g : M →+ N) (hg : ∀ o x, g (algebraMap O A o • x) = algebraMap O A o • g x) (r : R₀ n) (v) :
    tq hb n g hg (TensorExtensionRing.inl O A (R₀ n) r • v) = TensorExtensionRing.inl O A (R₀ n) r • tq hb n g hg v := by
  refine (tq_eq_iff_map_oHom hb n _ _ _ _).2 ?_
  rw [hE.lin, hE.lin, comparison_transportedMap, map_smul]
end
end InducedTransportedMaps
namespace InducedTransportedMaps
open ChangeOfWeight CategoryTheory
open InducedTransportedMaps
section
variable {O A Γ 𝒢 σ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R₀ : ℕ → Type}
  [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  {e : ∀ n (M : ModuleCat.{0} A), ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V}
  (hb : ∀ n X, Function.Bijective (e n X)) (n : ℕ)

theorem tq_congr_of_forall_eq {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (g g' : M →+ N)
    (hg : ∀ o x, g (algebraMap O A o • x) = algebraMap O A o • g x)
    (hg' : ∀ o x, g' (algebraMap O A o • x) = algebraMap O A o • g' x) (h : ∀ x, g x = g' x) (v) :
    tq hb n g hg v = tq hb n g' hg' v := by
  obtain rfl : g = g' := AddMonoidHom.ext h
  rfl

theorem tq_comm_fm (hE : IsExt 𝒳₀ 𝒳 e) {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (g : M →+ N)
    (hg : ∀ o x, g (algebraMap O A o • x) = algebraMap O A o • g x) (u : M →ₗ[A] M) (w : N →ₗ[A] N)
    (h : ∀ x, g (u x) = w (g x)) (v) : tq hb n g hg (fm (𝒳.F n) u v) = fm (𝒳.F n) w (tq hb n g hg v) := by
  rw [← tq_aH_eq_fm hb n hE u, ← tq_aH_eq_fm hb n hE w, tq_tq_eq_tq_comp, tq_tq_eq_tq_comp]
  exact tq_congr_of_forall_eq hb n _ _ _ _ (fun x => h x) v

theorem tq_s_smul (hE : IsExt 𝒳₀ 𝒳 e) {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (g : M →+ N)
    (hg : ∀ o x, g (algebraMap O A o • x) = algebraMap O A o • g x) (c : A) (hc : ∀ x, g (c • x) = c • g x) (v) :
    tq hb n g hg (𝒳.s n c • v) = 𝒳.s n c • tq hb n g hg v := by
  rw [← 𝒳.smul n M c v, ← 𝒳.smul n N c]
  exact tq_comm_fm hb n hE g hg _ _ hc v
end

section
variable {O A Γ 𝒢 σ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R₀ : ℕ → Type}
  [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] {𝒳₀ : PrimeToPFunctor O Γ U R₀} {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)}
  {e : ∀ n (M : ModuleCat.{0} A), ((𝒳.F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V}
  (hb : ∀ n X, Function.Bijective (e n X)) (hE : IsExt 𝒳₀ 𝒳 e) (n : ℕ) (P : HeckeMonoidDatum Γ 𝒢 σ) {M N : FiniteCoefficientModule A P.Δ}
  (g : M.X →+ N.X) (hg : ∀ o x, g (algebraMap O A o • x) = algebraMap O A o • g x)
  (hd : ∀ δ v, g (M.act δ v) = N.act δ (g v))

def inducedTransportedMap : IndS P (𝒳.F n) M →+ IndS P (𝒳.F n) N where
  toFun f := ⟨fun x => tq hb n g hg (f.1 x), fun k hk x => by
    show fm (𝒳.F n) (N.act _) (tq hb n g hg (f.1 (x * k))) = tq hb n g hg (f.1 x)
    rw [← tq_comm_fm hb n hE g hg (M.act _) (N.act _) (hd _), f.2 k hk x]⟩
  map_zero' := Subtype.ext (funext fun x => map_zero (tq hb n g hg))
  map_add' f f' := Subtype.ext (funext fun x => map_add (tq hb n g hg) _ _)

theorem inducedTransportedMap_apply_val (f : IndS P (𝒳.F n) M) (x : 𝒢) : (inducedTransportedMap hb hE n P g hg hd f).1 x = tq hb n g hg (f.1 x) := rfl

theorem inducedTransportedMap_inducedHecke (a : σ) (f : IndS P (𝒳.F n) M) :
    inducedTransportedMap hb hE n P g hg hd (indU P (𝒳.F n) M a f) = indU P (𝒳.F n) N a (inducedTransportedMap hb hE n P g hg hd f) :=
  Subtype.ext (funext fun x => by
    show tq hb n g hg (∑ y ∈ P.rep a, fm (𝒳.F n) (M.act y) (f.1 (x * y))) =
      ∑ y ∈ P.rep a, fm (𝒳.F n) (N.act y) (tq hb n g hg (f.1 (x * y)))
    rw [map_sum]; exact Finset.sum_congr rfl fun y _ => tq_comm_fm hb n hE g hg _ _ (hd _) _)

theorem inducedTransportedMap_group_action (γ : Γ) (f : IndS P (𝒳.F n) M) :
    inducedTransportedMap hb hE n P g hg hd (inducedLeftTranslation P (𝒳.F n) M γ f) = inducedLeftTranslation P (𝒳.F n) N γ (inducedTransportedMap hb hE n P g hg hd f) :=
  Subtype.ext (funext fun x => tq_comm_rho hb n hE g hg γ _)

theorem inducedTransportedMap_map_inl (q : MvPolynomial σ (R₀ n)) : ∀ f,
    inducedTransportedMap hb hE n P g hg hd (indA P (𝒳.F n) M (MvPolynomial.map (TensorExtensionRing.inl O A (R₀ n)) q) f) =
      indA P (𝒳.F n) N (MvPolynomial.map (TensorExtensionRing.inl O A (R₀ n)) q) (inducedTransportedMap hb hE n P g hg hd f) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    intro f
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply]
    exact Subtype.ext (funext fun x => tq_inl_smul hb n hE g hg r _)
  | add p q hp hq => intro f; rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | mul_X p a hp =>
    intro f
    rw [(MvPolynomial.map _).map_mul, MvPolynomial.map_X, map_mul (indA P (𝒳.F n) M), map_mul (indA P (𝒳.F n) N),
      Module.End.mul_apply, Module.End.mul_apply, hp, indA_X, indA_X, inducedTransportedMap_inducedHecke]

theorem inducedTransportedMap_C (c : A) (hc : ∀ x, g (c • x) = c • g x) (f) :
    inducedTransportedMap hb hE n P g hg hd (indA P (𝒳.F n) M (MvPolynomial.C (𝒳.s n c)) f) =
      indA P (𝒳.F n) N (MvPolynomial.C (𝒳.s n c)) (inducedTransportedMap hb hE n P g hg hd f) := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
    Module.algebraMap_end_apply]
  exact Subtype.ext (funext fun x => tq_s_smul hb n hE g hg c hc _)

theorem inducedTransportedMap_comm_of_mem_generatedSubring (Λ : Set A) (hΛ : ∀ c ∈ Λ, ∀ x, g (c • x) = c • g x) (p : MvPolynomial σ (TensorExtensionRing O A (R₀ n)))
    (hp : p ∈ ModuleSplittingStatements.ScalarSubring σ 𝒳 Λ n) : ∀ f, inducedTransportedMap hb hE n P g hg hd (indA P (𝒳.F n) M p f) = indA P (𝒳.F n) N p (inducedTransportedMap hb hE n P g hg hd f) := by
  induction hp using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨b, rfl⟩ | ⟨c, hc, rfl⟩
    · exact inducedTransportedMap_map_inl hb hE n P g hg hd (b n)
    · exact inducedTransportedMap_C hb hE n P g hg hd c (hΛ c hc)
  | zero => intro f; rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  | one => intro f; rw [map_one, map_one, Module.End.one_apply, Module.End.one_apply]
  | add x y _ _ hx hy => intro f; rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]
  | neg x _ hx => intro f; rw [map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, hx]
  | mul x y _ _ hx hy => intro f; rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hx, hy]

theorem inducedTransportedMap_linear_apply (φ : FiniteCoefficientModule.Hom M N) (f : IndS P (𝒳.F n) M) (x : 𝒢) :
    (inducedTransportedMap hb hE n P (aH φ.1) (aH_algebraMap_smul φ.1) φ.2 f).1 x = fm (𝒳.F n) φ.1 (f.1 x) :=
  tq_aH_eq_fm hb n hE φ.1 _

theorem inducedTransportedMap_add (g' : M.X →+ N.X) (hg' : ∀ o x, g' (algebraMap O A o • x) = algebraMap O A o • g' x)
    (hd' : ∀ δ v, g' (M.act δ v) = N.act δ (g' v)) (f : IndS P (𝒳.F n) M) :
    inducedTransportedMap hb hE n P (g + g') (fun o x => by simp only [AddMonoidHom.add_apply, hg, hg', smul_add])
      (fun δ v => by simp only [AddMonoidHom.add_apply, hd, hd', map_add]) f =
    inducedTransportedMap hb hE n P g hg hd f + inducedTransportedMap hb hE n P g' hg' hd' f :=
  Subtype.ext (funext fun x => transportedMap_add hb n g g' hg hg' _)

theorem inducedTransportedMap_comp {L : FiniteCoefficientModule A P.Δ} (g' : N.X →+ L.X) (hg' : ∀ o x, g' (algebraMap O A o • x) = algebraMap O A o • g' x)
    (hd' : ∀ δ v, g' (N.act δ v) = L.act δ (g' v)) (f : IndS P (𝒳.F n) M) :
    inducedTransportedMap hb hE n P g' hg' hd' (inducedTransportedMap hb hE n P g hg hd f) = inducedTransportedMap hb hE n P (g'.comp g)
      (fun o x => by show g' (g _) = algebraMap O A o • g' (g x); rw [hg, hg'])
      (fun δ v => by show g' (g _) = L.act δ (g' (g v)); rw [hd, hd']) f :=
  Subtype.ext (funext fun x => tq_tq_eq_tq_comp hb n g hg g' hg' _)

theorem inducedTransportedMap_congr (g' : M.X →+ N.X) (hg' : ∀ o x, g' (algebraMap O A o • x) = algebraMap O A o • g' x)
    (hd' : ∀ δ v, g' (M.act δ v) = N.act δ (g' v)) (h : ∀ v, g v = g' v) (f : IndS P (𝒳.F n) M) :
    inducedTransportedMap hb hE n P g hg hd f = inducedTransportedMap hb hE n P g' hg' hd' f :=
  Subtype.ext (funext fun x => tq_congr_of_forall_eq hb n g g' hg hg' h _)
end
end InducedTransportedMaps
end Classicality
end
end
