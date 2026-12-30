import Gln.Results.AllFields.AbelianVarieties.MultiplicationCochains

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry MonObj EtaleCohomologyTheory

noncomputable section
namespace MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.AbelianCuspForms (AbelianVariety)

namespace Level

theorem unique (a : CechCohomologyIsKernel) (b : CechClassAdditiveNatural) {Λ : Type} [CommRing Λ] {M : ModuleCat.{0} Λ} {X Y : Scheme.{0}} (π : Y ⟶ X) [Etale π] [Surjective π]
    {z : LocallyConstant (pullback π π : Scheme.{0}) M} {c c' : ConstantSheafCohomology X M 1} (h : IsClass π M z c) (h' : IsClass π M z c') : c = c' := by
  have k := (b Λ M X Y π z c h).1 _ _ ((b Λ M X Y π z c' h').2.1 M ((-1 : Λ) • 𝟙 M))
  have e : z + z.map ((-1 : Λ) • 𝟙 M : M ⟶ M) = 0 := by
    ext x
    change z x + (-1 : Λ) • z x = 0
    rw [neg_one_smul, add_neg_cancel]
  rw [e] at k
  have k' := (a Λ M X Y π).2.1 _ k
  rw [ConstantSheafCohomology.map_smul', ConstantSheafCohomology.map_id, LinearMap.smul_apply, LinearMap.id_apply, neg_one_smul, add_neg_eq_zero] at k'
  exact k'

theorem exists_class (a : CechCohomologyIsKernel) (b : CechClassAdditiveNatural) {Ω : Type} [Field Ω] [IsAlgClosed Ω] {Λ : Type} [CommRing Λ] (A : AbelianVariety Ω) (N : ℕ) (M : ModuleCat.{0} Λ)
    (χ : Torsion A N → M) : ∃ c : ConstantSheafCohomology A.X.left M 1, ∀ [Etale (multiplicationByN A N)] [Surjective (multiplicationByN A N)], IsCharacter χ → ∀ z, ev z = χ → ∀ c', IsClass (multiplicationByN A N) M z c' ↔ c = c' := by
  by_cases h : Etale (multiplicationByN A N) ∧ Surjective (multiplicationByN A N) ∧ IsCharacter χ
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨z, rfl⟩ := ev_surjective χ
    obtain ⟨c, hc⟩ := (a Λ M _ _ (multiplicationByN A N)).1 z (cocycle h3)
    refine ⟨c, fun _ z' e c' => ?_⟩
    obtain rfl := ev_injective _ _ e
    exact ⟨unique a b _ hc, fun e' => e' ▸ hc⟩
  · exact ⟨0, fun h3 => (h ⟨‹_›, ‹_›, h3⟩).elim⟩

end Level
open Level

theorem st_level (a : CechCohomologyIsKernel) (b : CechClassAdditiveNatural) : St_level := by
  intro Ω _ _ _ Λ _
  choose cl hcl using exists_class a b (Ω := Ω) (Λ := Λ)
  refine ⟨cl, fun A N M χ χ' hN h h' => ?_, fun A N M M' φ χ hN h => ?_, fun A N M χ hN h e => ?_, fun A N M c hN h => ?_,
    fun A B N N' M g g' s u χ hN hN' w hu h1 h h' => ?_⟩
  all_goals obtain ⟨_, _⟩ := etale_surjective A hN
  · obtain ⟨z, rfl⟩ := ev_surjective χ
    obtain ⟨z', rfl⟩ := ev_surjective χ'
    refine (hcl A N M _ (fun x y w e => ?_) (z + z') rfl _).1 ((b Λ M _ _ _ z _ ((hcl A N M _ h z rfl _).2 rfl)).1 _ _ ((hcl A N M _ h' z' rfl _).2 rfl))
    change ev z w + ev z' w = (ev z x + ev z' x) + (ev z y + ev z' y)
    rw [h x y w e, h' x y w e, add_add_add_comm]
  · obtain ⟨z, rfl⟩ := ev_surjective χ
    refine (hcl A N M' _ (fun x y w e => ?_) (z.map φ) rfl _).1 ((b Λ M _ _ _ z _ ((hcl A N M _ h z rfl _).2 rfl)).2.1 M' φ)
    change φ.hom (ev z w) = φ.hom (ev z x) + φ.hom (ev z y)
    rw [h x y w e, map_add]
  · obtain ⟨z, rfl⟩ := ev_surjective χ
    obtain ⟨t, ht⟩ := (a Λ M _ _ (multiplicationByN A N)).2.2.1 z ((hcl A N M _ h z rfl _).2 e)
    have := irreducible A
    funext y
    refine (congrArg (fun u : LocallyConstant (Spec (.of Ω) : Scheme.{0}) M => u (o Ω)) (ht _ (pointMorphism y.1) (pointMorphism 1) (cond_one y))).trans ?_
    rw [LocallyConstant.sub_apply]
    exact sub_eq_zero.2 (t.apply_eq_of_preconnectedSpace _ _)
  · obtain ⟨z, hz, hc⟩ := (a Λ M _ _ (multiplicationByN A N)).2.2.2 c h
    exact ⟨ev z, character hz, (hcl A N M _ (character hz) z rfl _).1 hc⟩
  · obtain ⟨_, _⟩ := etale_surjective B hN'
    obtain ⟨z, rfl⟩ := ev_surjective χ
    have e : (pullback.fst (multiplicationByN A N) (multiplicationByN A N) ≫ g') ≫ multiplicationByN B N' = (pullback.snd (multiplicationByN A N) (multiplicationByN A N) ≫ g') ≫ multiplicationByN B N' := by
      rw [Category.assoc, Category.assoc, w, pullback.condition_assoc]
    refine (hcl A N M _ h' _ (funext fun y => ?_) _).1 ((b Λ M _ _ _ z _ ((hcl B N' M _ h z rfl _).2 rfl)).2.2 _ _ (multiplicationByN A N) g g' w e)
    have e' : (s ≫ pointMorphism (u y).1) ≫ multiplicationByN B N' = (s ≫ pointMorphism 1) ≫ multiplicationByN B N' := by rw [Category.assoc, Category.assoc, cond_one]
    have k1 := val_comp _ z _ _ e (pullback.lift (pointMorphism y.1) (pointMorphism 1) (cond_one y)) _ _ e'
      ((pullback.lift_fst_assoc (pointMorphism y.1) (pointMorphism 1) (cond_one y) g').trans (hu y)).symm ((pullback.lift_snd_assoc (pointMorphism y.1) (pointMorphism 1) (cond_one y) g').trans h1).symm (o Ω)
    have k2 := val_comp _ z _ _ (cond_one (u y)) s _ _ e' rfl rfl (o Ω)
    rw [Subsingleton.elim (s (o Ω)) (o Ω)] at k2
    exact k1.symm.trans k2

end MainClauses.ArithmeticGeometry.AbelGeometry
