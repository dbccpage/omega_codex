import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DirectSummandSteps
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.FinitenessContinuity

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Proper

namespace Retract

variable {K : Type} (Ω : Type) [Field K] [Field Ω] [Algebra K Ω] {X Y : Scheme.{0}} (f : X ⟶ Spec (.of K)) (π : Y ⟶ X) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

def tower : Tower Gal(Ω/K) ℓ where
  M n := .of ℤ_[ℓ] (TorsionEtaleCohomology ℓ (UnitarySimilitudeShimura.bc f (algebraMap K Ω)) n i)
  red h := red _ h i
  act g _ := ConstantSheafCohomology.pull (UnitarySimilitudeShimura.galMap f (algebraMap K Ω) (g : Ω →+* Ω)) _ i

abbrev bcπ : UnitarySimilitudeShimura.bc (π ≫ f) (algebraMap K Ω) ⟶ UnitarySimilitudeShimura.bc f (algebraMap K Ω) := UnitarySimilitudeShimura.bcMap _ π rfl

variable {Ω} in
theorem fixes (g : Gal(Ω/K)) : (g : Ω →+* Ω).comp (algebraMap K Ω) = algebraMap K Ω := RingHom.ext g.commutes

theorem gal_iso (g : Gal(Ω/K)) : IsIso (UnitarySimilitudeShimura.galMap f (algebraMap K Ω) (g : Ω →+* Ω)) := by
  have : IsIso (CommRingCat.ofHom (g : Ω →+* Ω)) := g.toRingEquiv.toCommRingCatIso.isIso_hom
  rw [galMap_eq_along (fixes g)]
  exact (isPullback_along (fixes g)).isIso_fst_of_isIso

theorem galMap_comp_baseChange (g : Gal(Ω/K)) :
    UnitarySimilitudeShimura.galMap (π ≫ f) (algebraMap K Ω) (g : Ω →+* Ω) ≫ bcπ Ω f π = bcπ Ω f π ≫ UnitarySimilitudeShimura.galMap f (algebraMap K Ω) (g : Ω →+* Ω) := by
  have h₁ : bcπ Ω f π ≫ pullback.fst f _ = pullback.fst (π ≫ f) _ ≫ π := pullback.lift_fst _ _ _
  have h₂ : bcπ Ω f π ≫ pullback.snd f _ = pullback.snd (π ≫ f) _ := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  rw [galMap_eq_along (fixes g), galMap_eq_along (fixes g)]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, ReciprocityAllWeights.EtaleCohomologyOfVarieties.Functor.along_fst, h₁, ReciprocityAllWeights.EtaleCohomologyOfVarieties.Functor.along_fst_assoc]
  · rw [Category.assoc, Category.assoc, ReciprocityAllWeights.EtaleCohomologyOfVarieties.Functor.along_snd, h₂, ← Category.assoc, h₂, ReciprocityAllWeights.EtaleCohomologyOfVarieties.Functor.along_snd]

theorem lawful : (tower Ω f ℓ i).Lawful :=
  ⟨fun n x => torsionCohomology_red_refl n i x, fun h h' x => torsionCohomology_red_red h h' i x, fun g _ _ h x =>
    (ConstantSheafCohomology.pull_map (UnitarySimilitudeShimura.galMap f (algebraMap K Ω) (g : Ω →+* Ω)) (Zn.r h) i x).symm⟩

theorem pull_comm {A B : Scheme.{0}} {p : B ⟶ A} {γ : A ⟶ A} {δ : B ⟶ B} (h : δ ≫ p = p ≫ γ) (M : ModuleCat.{0} ℤ_[ℓ]) (x : ConstantSheafCohomology A M i) :
    ConstantSheafCohomology.pull p M i (ConstantSheafCohomology.pull γ M i x) = ConstantSheafCohomology.pull δ M i (ConstantSheafCohomology.pull p M i x) := by
  rw [← LinearMap.comp_apply, ← ConstantSheafCohomology.pull_comp, ← h, ConstantSheafCohomology.pull_comp, LinearMap.comp_apply]

theorem isHom : (tower Ω f ℓ i).IsHom (tower Ω (π ≫ f) ℓ i) fun n => ConstantSheafCohomology.pull (bcπ Ω f π) (Zn ℓ n) i where
  left := lawful Ω f ℓ i
  right := lawful Ω (π ≫ f) ℓ i
  red h x := (ConstantSheafCohomology.pull_map (bcπ Ω f π) (Zn.r h) i x).symm
  act g n x := pull_comm ℓ i (galMap_comp_baseChange Ω f π g) (Zn ℓ n) x

theorem mem_lim {G : Type} (A : Tower G ℓ) (x) : x ∈ A.lim ↔ ∀ n m (h : m ≤ n), A.red h (x n) = x m := by
  simp [Tower.lim, Submodule.mem_iInf]

def limEquiv : (tower Ω f ℓ i).lim ≃ₗ[ℤ_[ℓ]] IntegralAdicCohomology ℓ (UnitarySimilitudeShimura.bc f (algebraMap K Ω)) i :=
  LinearEquiv.ofEq _ _ (Submodule.ext fun x => mem_lim ℓ (tower Ω f ℓ i) x)

theorem base_comm {M M' : Type} [AddCommMonoid M] [Module ℤ_[ℓ] M] [AddCommMonoid M'] [Module ℤ_[ℓ] M']
    (e : M ≃ₗ[ℤ_[ℓ]] M') (u : M →ₗ[ℤ_[ℓ]] M) (u' : M' →ₗ[ℤ_[ℓ]] M') (h : ∀ x, e (u x) = u' (e x)) (x) :
    LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ e (u.baseChange ℚ_[ℓ] x) = u'.baseChange ℚ_[ℓ] (LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ e x) := by
  induction x with
  | zero => simp
  | tmul a y => simp [h]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem iso (T : St_Tow Gal(Ω/K) ℓ) : (tower Ω f ℓ i).space.Iso (space Ω f ℓ i) :=
  ⟨LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ (limEquiv Ω f ℓ i), fun g =>
    base_comm ℓ (limEquiv Ω f ℓ i) ((tower Ω f ℓ i).limMap _ ((tower Ω f ℓ i).act g)) (integralCohomologyPullback ℓ (UnitarySimilitudeShimura.galMap f (algebraMap K Ω) (g : Ω →+* Ω)) i)
      fun y => Subtype.ext (funext fun n => (T.act (lawful Ω f ℓ i) g y n).trans (ReciprocityAllWeights.EtaleCohomologyOfVarieties.Functor.integralCohomologyPullback_apply _ i n (limEquiv Ω f ℓ i y)).symm)⟩

theorem transport {G E : Type} [Field E] {A A' B B' : OperatorSpace G E} (a : A.Iso A') (b : B.Iso B') {s t} (hs : A.IsMap B s) (ht : B.IsMap A t)
    (h : t ∘ₗ s = .id) : ∃ s t, A'.IsMap B' s ∧ B'.IsMap A' t ∧ t ∘ₗ s = .id := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  refine ⟨b.toLinearMap ∘ₗ s ∘ₗ a.symm.toLinearMap, a.toLinearMap ∘ₗ t ∘ₗ b.symm.toLinearMap, fun g x => ?_, fun g x => ?_, LinearMap.ext fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := a.surjective x
    change b (s (a.symm (A'.act g (a x)))) = B'.act g (b (s (a.symm (a x))))
    rw [← show a _ = A'.act g (a x) from ha g x, a.symm_apply_apply, a.symm_apply_apply, hs]
    exact hb g _
  · obtain ⟨x, rfl⟩ := b.surjective x
    change a (t (b.symm (B'.act g (b x)))) = A'.act g (a (t (b.symm (b x))))
    rw [← show b _ = B'.act g (b x) from hb g x, b.symm_apply_apply, b.symm_apply_apply, ht]
    exact ha g _
  · change a (t (b.symm (b (s (a.symm x))))) = x
    rw [b.symm_apply_apply, show t (s _) = _ from LinearMap.congr_fun h _]
    exact a.apply_symm_apply x

end Retract

open Retract in
theorem retract : TowerLimitLaws → St_Cover → St_Extend → St_Level → St_Limit → St_Retract := fun T C E L M K _ _ X f d sm pr => by
  obtain ⟨Y, π, U, hY, hπ⟩ := C K f d sm pr
  refine ⟨Y, π ≫ f, hY, fun Ω _ _ hΩ ℓ hℓ i => ?_⟩
  have := hΩ.isAlgClosed
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨U', hπ'⟩ := E K Ω f d π U hπ
  have sq := IsPullback.of_hasPullback f (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap K Ω))
  have : IsProper (pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap K Ω))) := MorphismProperty.of_isPullback sq pr
  have : SmoothOfRelativeDimension d (pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap K Ω))) := MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) sq sm
  have : IsQuasiCompactSeparated (UnitarySimilitudeShimura.Sp Ω) := ⟨inferInstance, inferInstance⟩
  have : IsQuasiCompactSeparated (UnitarySimilitudeShimura.bc f (algebraMap K Ω)) := IsQuasiCompactSeparated.of_hom (pullback.snd f _)
  have fin : AllFin ℓ (UnitarySimilitudeShimura.bc (π ≫ f) (algebraMap K Ω)) := allFin hY.sp _
  have := fin.fg i
  obtain ⟨t, ht, h⟩ := M _ ℓ _ _ _ (isHom Ω f π ℓ i) (fun n => fin n i) (.equiv (limEquiv Ω (π ≫ f) ℓ i).symm) fun n => by
    obtain ⟨r, h₁, h₂⟩ := L ℓ Ω (Nat.cast_ne_zero.2 hℓ.out.ne_zero) _ d _ U' hπ' i n
    exact ⟨r, h₁, fun g => h₂ _ _ (gal_iso Ω f g) (gal_iso Ω _ g) (galMap_comp_baseChange Ω f π g)⟩
  exact transport (iso Ω f ℓ i (T _ ℓ)) (iso Ω _ ℓ i (T _ ℓ)) ((T _ ℓ).map (isHom Ω f π ℓ i)) ht h

end MainClauses.ArithmeticGeometry.Proper
