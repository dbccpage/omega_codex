import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.ContinuousMatrices

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory TensorProduct

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Cont

variable {Λ : Type} [CommRing Λ] {X Y Z : Scheme.{0}}

abbrev ar (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (M : ModuleCat.{0} Λ) :
    (pb Λ γ).obj ((sub Λ U).obj ((cst Λ X).obj M)) ⟶ (sub Λ V).obj ((cst Λ Y).obj M) :=
  subPull γ U V _ ≫ (sub Λ V).map ((constantSheafPullbackIso Λ γ).hom.app M)

theorem pullbackMap_comp_subInclusion (S : St_Sub Λ) (γ : Y ⟶ X) (U V) (M : ModuleCat.{0} Λ) (h : γ ⁻¹ᵁ U ≤ V) :
    ar γ U V M ≫ (subι Λ V).app _ = (pb Λ γ).map ((subι Λ U).app _) ≫ (constantSheafPullbackIso Λ γ).hom.app M :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((subι Λ V).naturality _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (S.spec γ U V _ h))))

theorem arrowOfSheafHom_comp (S : St_Sub Λ) (δ : Z ⟶ Y) (γ : Y ⟶ X) {e : Z ⟶ X} (w : δ ≫ γ = e) (U V W) (M : ModuleCat.{0} Λ) (h : γ ⁻¹ᵁ U ≤ V) (h' : δ ⁻¹ᵁ V ≤ W)
    (h'' : e ⁻¹ᵁ U ≤ W) : (DerivedArrowOver.ofSh (ar δ V W M)).comp (DerivedArrowOver.ofSh (ar γ U V M)) e 0 = DerivedArrowOver.ofSh (ar e U W M) := by
  have c := DerivedArrowOver.ofSh_bij.1 ((DerivedArrowOver.ofSh_comp _ _ w).symm.trans (DerivedArrowOver.cst_comp M w))
  have n : (pb Λ e).map ((subι Λ U).app ((cst Λ X).obj M)) ≫ (pbComp Λ δ γ e w).inv.app _ =
      (pbComp Λ δ γ e w).inv.app _ ≫ (pb Λ δ).map ((pb Λ γ).map ((subι Λ U).app _)) := (pbComp Λ δ γ e w).inv.naturality _
  have m := ((pb Λ δ).map_comp _ _).symm.trans ((congrArg (pb Λ δ).map (pullbackMap_comp_subInclusion S γ U V M h)).trans ((pb Λ δ).map_comp _ _))
  have := S.mono W ((cst Λ Z).obj M)
  refine (DerivedArrowOver.ofSh_comp _ _ w).trans (congrArg DerivedArrowOver.ofSh ((cancel_mono ((subι Λ W).app ((cst Λ Z).obj M))).1 ?_))
  refine Eq.trans ?_ (pullbackMap_comp_subInclusion S e U W M h'').symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) c)
  refine Eq.trans ?_ (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) n)).trans (Category.assoc _ _ _)).symm
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullbackMap_comp_subInclusion S δ V W M h')).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) m).trans (Category.assoc _ _ _))

theorem ar_cartesian (S : St_Sub Λ) (γ : Y ⟶ X) (U) (M : ModuleCat.{0} Λ) : (DerivedArrowOver.ofSh (ar γ U (γ ⁻¹ᵁ U) M)).IsCartesianOfDegree := by
  obtain ⟨e, he⟩ := S.iso γ U
  have : IsIso (subPull γ U (γ ⁻¹ᵁ U) ((cst Λ X).obj M)) := he _ ▸ (e.app _).isIso_hom
  exact (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 (IsIso.comp_isIso' this ((sub Λ _).mapIso ((constantSheafPullbackIso Λ γ).app M)).isIso_hom)

theorem descend {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [IsQuasiCompactSeparated X] (f : X ⟶ Sp k) (L : D Λ X) (hL : Bdd L) (n : ℤ)
    (x : PullbackHypercohomologyAlong L (pullback.fst f (specMapOfRingHom₂ (algebraMap k K))) n) : ∃ E : FinExt k K, ∀ (g : pullback f (specMapOfRingHom₂ (algebraMap k K)) ⟶ _)
      (h : g ≫ pullback.fst _ _ = pullback.fst _ _), g ≫ pullback.snd _ _ ≫ specMapOfRingHom₂ (algebraMap E.1 K) = pullback.snd _ _ ≫ specMapOfRingHom₂ (algebraMap E.1 K) →
      x.res g _ h = x := by
  have a : ∀ i, IsAffineHom ((finExtO k K ⋙ Over.pullback f).obj i).hom := fun i =>
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback (specMapOfRingHom₂ (algebraMap k i.unop.1)) f) inferInstance
  have : ∀ i, IsQuasiCompactSeparated ((finExtO k K ⋙ Over.pullback f).obj i).left := fun i => over_isQuasiCompactSeparated_left _ (a i)
  have : ∀ {i j} (b : i ⟶ j), IsAffineHom ((finExtO k K ⋙ Over.pullback f).map b).left := fun {i j} b =>
    have := a j
    have : IsAffineHom (((finExtO k K ⋙ Over.pullback f).map b).left ≫ ((finExtO k K ⋙ Over.pullback f).obj j).hom) := by
      rw [Over.w]; exact a i
    IsAffineHom.of_comp _ ((finExtO k K ⋙ Over.pullback f).obj j).hom
  obtain ⟨E, y, hy⟩ := lim_surj (finExtO k K ⋙ Over.pullback f) _ (isLimitOfPreserves (Over.pullback f) (finExtLim k K)) L hL n
    (x.res (pullbackSymmetry _ _).inv (pullback.snd (specMapOfRingHom₂ (algebraMap k K)) f) (pullbackSymmetry_inv_comp_fst _ _))
  obtain ⟨y, π, h1, h2, hπ⟩ : ∃ (y : PullbackHypercohomologyAlong L (pullback.snd (specMapOfRingHom₂ (algebraMap k E.unop.1)) f) n) (π : pullback (specMapOfRingHom₂ (algebraMap k K)) f ⟶ pullback (specMapOfRingHom₂ (algebraMap k E.unop.1)) f)
      (_ : π ≫ pullback.fst _ _ = pullback.fst _ _ ≫ specMapOfRingHom₂ (algebraMap E.unop.1 K)) (h : π ≫ pullback.snd _ _ = pullback.snd _ _),
      y.res π _ h =
        x.res (pullbackSymmetry _ _).inv (pullback.snd (specMapOfRingHom₂ (algebraMap k K)) f) (pullbackSymmetry_inv_comp_fst _ _) :=
    ⟨y, _, pullback.lift_fst _ _ _, _, hy⟩
  have e := congrArg (fun z => PullbackHypercohomologyAlong.res z (pullbackSymmetry _ _).hom _ (pullbackSymmetry_hom_comp_snd f _)) hπ
  simp only [PullbackHypercohomologyAlong.res_res, Iso.hom_inv_id, PullbackHypercohomologyAlong.res_id] at e
  refine ⟨E.unop, fun g h h' => ?_⟩
  have w : g ≫ (pullbackSymmetry f _).hom ≫ π = (pullbackSymmetry f _).hom ≫ π := by
    apply pullback.hom_ext
    · simp only [Category.assoc, h1, pullbackSymmetry_hom_comp_fst_assoc, h']
    · simp only [Category.assoc, h2, pullbackSymmetry_hom_comp_snd, h]
  rw [← e]
  simp only [PullbackHypercohomologyAlong.res_res, w]

theorem exists_class (S : St_Sub Λ) (H : RelativeCohomologyLaws Λ) (p : Y ⟶ X) (U : X.Opens) (M : ModuleCat.{0} Λ) (i : ℕ) (x : RelativeEtaleCohomology₂ (p ⁻¹ᵁ U) M i) :
    ∃ z : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj ((sub Λ U).obj ((cst Λ X).obj M))) p i, ∀ (g : Y ⟶ Y) (h : g ≫ p = p), z.res g p h = z → RelativeEtaleCohomology₂.pull g _ _ M i x = x := by
  obtain ⟨e, he⟩ := H.arrow
  obtain ⟨ε, hε⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree p _).bij (𝟙 Y) p (Category.id_comp _) 0 0 rfl _).2 (DerivedArrowOver.ofSh (ar p U (p ⁻¹ᵁ U) M))
  have hε' : ε.comp (DerivedArrowOver.cartesianArrow p _) p 0 = DerivedArrowOver.ofSh (ar p U (p ⁻¹ᵁ U) M) := hε
  have c : ε.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) rfl (hε' ▸ ar_cartesian S p U M) (DerivedArrowOver.cart_isCartesianOfDegree p _)
  obtain ⟨z, hz⟩ := (((DerivedArrowOver.isPush_iff_isCartesianOfDegree ε).2 c).acyc i i (zero_add _)).2 (e _ M i x)
  have hz' : ε.act z i = e _ M i x := hz
  refine ⟨z, fun g h hg => (e _ M i).injective ?_⟩
  have hU : g ⁻¹ᵁ p ⁻¹ᵁ U ≤ p ⁻¹ᵁ U := by rw [← Scheme.Hom.comp_preimage, h]
  have w : (DerivedArrowOver.ofSh (ar g _ (p ⁻¹ᵁ U) M)).comp ε g 0 = ε.comp (DerivedArrowOver.tr _ g p p h) g 0 := by
    refine ((DerivedArrowOver.cart_isCartesianOfDegree p _).bij g p h 0 0 rfl _).1 ?_
    refine (DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) h rfl rfl rfl).trans
      (Eq.trans ?_ (DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) h h rfl rfl rfl).symm)
    refine Eq.trans ?_ (congrArg (fun t => ε.comp t p 0) (DerivedArrowOver.tr_comp_cart_eq_cart _ g p p h)).symm
    refine (congrArg (fun t => (DerivedArrowOver.ofSh (ar g _ (p ⁻¹ᵁ U) M)).comp t p 0) hε').trans ?_
    exact (arrowOfSheafHom_comp S g p h _ _ _ M le_rfl hU le_rfl).trans hε'.symm
  rw [he, ← hz']
  refine (DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add _) (zero_add _) (zero_add 0)).trans ?_
  rw [w]
  exact (DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add _) (zero_add _) (zero_add 0)).symm.trans (congrArg (fun t => ε.act t i) hg)

variable {k : CharactersWithLocalConditions.Fld} (f : X ⟶ Spec (.of k)) (U : X.Opens)

theorem gal_le (g) : gal f g ⁻¹ᵁ fibreOpen f U ≤ fibreOpen f U := by rw [← Scheme.Hom.comp_preimage, gal_fst]

theorem gal_snd (g) : gal f g ≫ pullback.snd _ _ = pullback.snd _ _ ≫ specMapOfRingHom₂ (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) := galMap_snd f _ _ (RingHom.ext g.commutes)

theorem gal_one : gal f 1 = 𝟙 _ := pullback.hom_ext ((gal_fst f 1).trans (Category.id_comp _).symm)
  ((gal_snd f 1).trans (((congrArg (_ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)).trans (Category.id_comp _).symm))

theorem gal_mul (g h) : gal f (g * h) = gal f g ≫ gal f h := by
  apply pullback.hom_ext
  · rw [Category.assoc, gal_fst, gal_fst, gal_fst]
  · rw [Category.assoc, gal_snd, gal_snd, ← Category.assoc, gal_snd, Category.assoc, spm_comp_spm_eq_spm_comp]; rfl

theorem pull_one (H : RelativeCohomologyLaws Λ) (M : ModuleCat.{0} Λ) (i) (x : RelativeEtaleCohomology₂ (fibreOpen f U) M i) : RelativeEtaleCohomology₂.pull (gal f 1) _ _ M i x = x :=
  (congrArg (fun c => RelativeEtaleCohomology₂.pull c _ _ M i x) (gal_one f)).trans (H.pull_id _ M i x)

theorem pull_mul (H : RelativeCohomologyLaws Λ) (M : ModuleCat.{0} Λ) (i) (g h) (x : RelativeEtaleCohomology₂ (fibreOpen f U) M i) :
    RelativeEtaleCohomology₂.pull (gal f (g * h)) _ (fibreOpen f U) M i x = RelativeEtaleCohomology₂.pull (gal f g) _ _ M i (RelativeEtaleCohomology₂.pull (gal f h) _ (fibreOpen f U) M i x) :=
  (congrArg (fun c => RelativeEtaleCohomology₂.pull c _ _ M i x) (gal_mul f g h)).trans
    (H.pull_comp _ _ _ _ _ M i x (gal_le f U h) (gal_le f U g))

theorem locConst (S : St_Sub Λ) (H : RelativeCohomologyLaws Λ) [IsQuasiCompactSeparated X] (M : ModuleCat.{0} Λ) (i) (x : RelativeEtaleCohomology₂ (fibreOpen f U) M i) (g : Gal(CharactersWithLocalConditions.Qb/k)) :
    ∀ᶠ g' in nhds g, RelativeEtaleCohomology₂.pull (gal f g') _ (fibreOpen f U) M i x = RelativeEtaleCohomology₂.pull (gal f g) _ _ M i x := by
  obtain ⟨z, hz⟩ := exists_class S H _ U M i x
  obtain ⟨E, hE⟩ := descend (K := CharactersWithLocalConditions.Qb) f _ (bounded_single₂ _) i z
  have := E.2
  have o : IsOpen ((fun g' => g⁻¹ * g') ⁻¹' (E.1.fixingSubgroup : Set Gal(CharactersWithLocalConditions.Qb/k))) := E.1.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
  filter_upwards [o.mem_nhds (show g⁻¹ * g ∈ E.1.fixingSubgroup from inv_mul_cancel g ▸ one_mem _)] with g' hg
  have key : ((g⁻¹ * g' : Gal(CharactersWithLocalConditions.Qb/k)) : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb).comp (algebraMap E.1 CharactersWithLocalConditions.Qb) = algebraMap E.1 CharactersWithLocalConditions.Qb :=
    RingHom.ext fun a => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg a.1 a.2
  have fix := hz (gal f (g⁻¹ * g')) (gal_fst f _) (hE _ _ (by
    rw [← Category.assoc, galMap_snd _ _ _ (RingHom.ext (g⁻¹ * g').commutes), Category.assoc, spm_comp_spm_eq_spm_comp, key]))
  rw [← mul_inv_cancel_left g g', pull_mul f U H]
  exact congrArg _ fix

def Adic {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] (A : Tower G ℓ) : Prop :=
  A.Lifts ∧ Module.Finite ℤ_[ℓ] A.lim ∧ ∀ n (x : A.lim), x.1 n = 0 → ∃ y : A.lim, x = (ℓ : ℤ_[ℓ]) ^ n • y

theorem lift_comp (L : St_Lift) {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] {C : Type 1} [Category.{1} C] [Abelian C] [Linear ℤ_[ℓ] C] [HasExt.{0} C]
    (Φ : ModuleCat.{0} ℤ_[ℓ] ⥤ C) [Φ.Additive] [Φ.Linear ℤ_[ℓ]] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (Ψ : C ⥤ C) [Ψ.Additive] [Ψ.Linear ℤ_[ℓ]] [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ] (A : C)
    (fin : ∀ n i, Finite (Abelian.Ext.{0} A (Ψ.obj (Φ.obj (Zn ℓ n))) i)) (i : ℕ) (act) :
    Adic (G := G) ⟨fun n => .of ℤ_[ℓ] (Abelian.Ext.{0} A (Ψ.obj (Φ.obj (Zn ℓ n))) i),
      fun h => (Abelian.Ext.mk₀ (Ψ.map (Φ.map (Zn.r h)))).postcompOfLinear ℤ_[ℓ] _ (add_zero i), act⟩ :=
  have h : Adic (G := G) ⟨fun n => .of ℤ_[ℓ] (Abelian.Ext.{0} A ((Φ ⋙ Ψ).obj (Zn ℓ n)) i),
    fun h => (Abelian.Ext.mk₀ ((Φ ⋙ Ψ).map (Zn.r h))).postcompOfLinear ℤ_[ℓ] _ (add_zero i), act⟩ := L G ℓ C (Φ ⋙ Ψ) A fin i act
  h

theorem lift (S : OpenClosedFunctorLaws) (L : St_Lift) (ℓ : ℕ) [Fact ℓ.Prime] (fin : ∀ i, (relTower f U ℓ i).IsFinite) (i : ℕ) : Adic (relTower f U ℓ i) :=
  have := (S ℤ_[ℓ]).lin (fibreOpen f U)
  lift_comp L (cst ℤ_[ℓ] (fibre f)) (sub ℤ_[ℓ] (fibreOpen f U)) (one ℤ_[ℓ] (fibre f)) (fun n i => fin i n) i (relTower f U ℓ i).act

theorem rep₀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ℓ : ℕ} [Fact ℓ.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M]
    [Module.Finite ℤ_[ℓ] M] (u : G → M →ₗ[ℤ_[ℓ]] M) (one : u 1 = LinearMap.id) (mul : ∀ g h, u (g * h) = u g ∘ₗ u h)
    (loc : ∀ x (n : ℕ) g, ∀ᶠ g' in nhds g, ∃ y, u g' x - u g x = (ℓ : ℤ_[ℓ]) ^ n • y) :
    ∃ (r : ℕ) (ρ : G →* GL (Fin r) (PadicAlgCl ℓ)), OperatorSpace.HasMatrix ⟨.of ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] M), fun g => (u g).baseChange ℚ_[ℓ]⟩ ρ ∧ Continuous ρ := by
  have := Module.Free.of_divisionRing ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] M)
  let b := Module.finBasis ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] M)
  obtain ⟨ρ, hρ⟩ := ReciprocityAllWeights.EtaleCohomologyOfVarieties.Finite.exists_matrices b (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) (fun g => (u g).baseChange ℚ_[ℓ])
    (by rw [one]; exact LinearMap.baseChange_id) fun g h => by rw [mul]; exact LinearMap.baseChange_comp _ _
  refine ⟨_, ρ, ⟨b, hρ⟩, ReciprocityAllWeights.EtaleCohomologyOfVarieties.Finite.continuous_of_entries ρ fun p q => ?_⟩
  have c := continuousOn_univ.1 (continuousOn_dual_baseChange_apply Set.univ u (fun x n g _ => by rw [nhdsWithin_univ]; exact loc x n g) (b q) (b.coord p))
  refine ((continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp c).congr fun g => ?_
  rw [hρ, Matrix.map_apply, LinearMap.toMatrix_apply]
  rfl

theorem rep {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ℓ : ℕ} [Fact ℓ.Prime] (A : Tower G ℓ) (hA : Adic A)
    (act : ∀ g x n, (A.limMap A (A.act g) x).1 n = A.act g n (x.1 n)) (one : ∀ n x, A.act 1 n x = x)
    (mul : ∀ g h n x, A.act (g * h) n x = A.act g n (A.act h n x)) (loc : ∀ g n x, ∀ᶠ g' in nhds g, A.act g' n x = A.act g n x) :
    ∃ (r : ℕ) (ρ : G →* GL (Fin r) (PadicAlgCl ℓ)), A.space.HasMatrix ρ ∧ Continuous ρ := by
  have := hA.2.1
  refine rep₀ (M := A.lim) (fun g => A.limMap A (A.act g)) (LinearMap.ext fun x => Subtype.ext (funext fun n => (act _ x n).trans (one _ _)))
    (fun g h => LinearMap.ext fun x => Subtype.ext (funext fun n => ?_)) fun x n g => ?_
  · exact (act _ x n).trans ((mul g h n _).trans ((congrArg (A.act g n) (act h x n).symm).trans (act g _ n).symm))
  · filter_upwards [loc g n (x.1 n)] with g' hg
    exact hA.2.2 n _ (sub_eq_zero.2 ((act _ x n).trans (hg.trans (act _ x n).symm)))

end Cont

open Cont in
theorem cont (S : OpenClosedFunctorLaws) (H : RelativeCohomologyLawsAllRings) (T : TowerLimitLaws) (L : St_Lift) (R : St_Rels) : St_Cont := by
  intro k _ ℓ _ X f U hf fin i
  have := hf.1
  have := hf.2.2
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have h := Cont.lift f U S L ℓ fin i
  exact ⟨h.1, rep (relTower f U ℓ i) h ((T _ ℓ).act ((R k ℓ).forget f U i).left) (fun n x => pull_one f U (H _) (Zn ℓ n) i x)
    (fun g h n x => pull_mul f U (H _) (Zn ℓ n) i g h x) fun g n x => locConst f U (S _) (H _) (Zn ℓ n) i x g⟩

end MainClauses.ArithmeticGeometry.Mixed
