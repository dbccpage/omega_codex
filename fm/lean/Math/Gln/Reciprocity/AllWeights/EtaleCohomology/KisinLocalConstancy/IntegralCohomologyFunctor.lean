import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Continuity
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ModuleBaseChange

noncomputable section

open AlgebraicGeometry CategoryTheory Limits UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime] {A B B' B'' : Type} [CommRing A] [CommRing B] [CommRing B'] [CommRing B''] {X Y Z : Scheme.{0}}
  {f : X ⟶ Spec (.of A)} {d : ℕ}


attribute [local instance] MvPolynomial.gradedAlgebra in
theorem Functor.π_eq (R : Type) [CommRing R] (n : ℕ) : ProjSpace.π R n =
    Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) := by
  refine (Proj.affineOpenCoverOfIrrelevantLESpan (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) MvPolynomial.X
    (m := fun _ => 1) (ProjSpace.X_mem_one R n) (fun _ => one_pos) (ProjSpace.irrelevant_le_span_X R n)).openCover.hom_ext _ _
    fun (j : Fin (n + 1)) => ?_
  change Proj.awayι _ (MvPolynomial.X j) (ProjSpace.X_mem_one R n j) one_pos ≫ _ =
    Proj.awayι _ (MvPolynomial.X j) (ProjSpace.X_mem_one R n j) one_pos ≫ _
  rw [ProjSpace.awayι_comp_π, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

theorem IsVariety.sp (h : IsVariety d f) : SP d f := by
  obtain ⟨smooth, n, e, closed, base⟩ := h
  exact ⟨smooth, n, e, inferInstance, by rw [Functor.π_eq]; exact base⟩

variable (ℓ) in
def integralCohomologyPullback (g : X ⟶ Y) (i : ℕ) : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Y i →ₗ[ℤ_[ℓ]] EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i := EtaleCohomologyTheory.IntegralAdicCohomology.map fun n => EtaleCohomologyTheory.ConstantSheafCohomology.pull g (EtaleCohomologyTheory.Zn ℓ n) i

theorem pull_eq (g : X ⟶ Y) (i : ℕ) : (EtaleCohomologyTheory.W ℓ).pull g i = (integralCohomologyPullback ℓ g i).baseChange ℚ_[ℓ] := rfl

theorem Functor.integralCohomologyPullback_apply (g : X ⟶ Y) (i n : ℕ) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Y i) :
    (integralCohomologyPullback ℓ g i x).1 n = EtaleCohomologyTheory.ConstantSheafCohomology.pull g (EtaleCohomologyTheory.Zn ℓ n) i (x.1 n) := EtaleCohomologyTheory.IntegralAdicCohomology.pull_apply g i n x

theorem integralCohomologyPullback_id (i : ℕ) : integralCohomologyPullback ℓ (𝟙 X) i = LinearMap.id := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun n => ?_)
  rw [Functor.integralCohomologyPullback_apply, EtaleCohomologyTheory.ConstantSheafCohomology.pull_id]
  rfl

theorem integralCohomologyPullback_comp (g : X ⟶ Y) (g' : Y ⟶ Z) (i : ℕ) : integralCohomologyPullback ℓ (g ≫ g') i = integralCohomologyPullback ℓ g i ∘ₗ integralCohomologyPullback ℓ g' i := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun n => ?_)
  rw [LinearMap.comp_apply, Functor.integralCohomologyPullback_apply, Functor.integralCohomologyPullback_apply, Functor.integralCohomologyPullback_apply, EtaleCohomologyTheory.ConstantSheafCohomology.pull_comp]
  rfl

theorem Functor.pull_bijective {g : X ⟶ Y}
    (acyc : ∀ n, (EtaleCohomologyTheory.DerivedArrowOver.u g : EtaleCohomologyTheory.DerivedArrowOver g 0 (EtaleCohomologyTheory.done (ZMod (ℓ ^ (n + 1))) X) (EtaleCohomologyTheory.done (ZMod (ℓ ^ (n + 1))) Y)).Acyc) (i n : ℕ) :
    Function.Bijective (EtaleCohomologyTheory.ConstantSheafCohomology.pull g (EtaleCohomologyTheory.Zn ℓ n) i) := by
  cases n with
  | zero =>
    have hX := EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero (l := ℓ) (X := X) i
    have hY := EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero (l := ℓ) (X := Y) i
    exact ⟨fun x y _ => hY.elim x y, fun x => ⟨0, hX.elim _ _⟩⟩
  | succ n =>
    have level : Function.Bijective (EtaleCohomologyTheory.puL (ZMod (ℓ ^ (n + 1))) g i) := acyc n i i (zero_add _)
    have square : EtaleCohomologyTheory.levelCohomologyEquiv (l := ℓ) X (n + 1) i ∘ EtaleCohomologyTheory.ConstantSheafCohomology.pull g (EtaleCohomologyTheory.Zn ℓ (n + 1)) i =
        EtaleCohomologyTheory.puL (ZMod (ℓ ^ (n + 1))) g i ∘ EtaleCohomologyTheory.levelCohomologyEquiv (l := ℓ) Y (n + 1) i := funext fun x => EtaleCohomologyTheory.levelCohomologyEquiv_pull g (n + 1) i x
    have both := level.comp (EtaleCohomologyTheory.levelCohomologyEquiv (l := ℓ) Y (n + 1) i).bijective
    rw [← square] at both
    exact (Function.Bijective.of_comp_iff' (EtaleCohomologyTheory.levelCohomologyEquiv (l := ℓ) X (n + 1) i).bijective _).1 both

theorem integralCohomologyPullback_bijective {g : X ⟶ Y}
    (acyc : ∀ n, (EtaleCohomologyTheory.DerivedArrowOver.u g : EtaleCohomologyTheory.DerivedArrowOver g 0 (EtaleCohomologyTheory.done (ZMod (ℓ ^ (n + 1))) X) (EtaleCohomologyTheory.done (ZMod (ℓ ^ (n + 1))) Y)).Acyc) (i : ℕ) :
    Function.Bijective (integralCohomologyPullback ℓ g i) := by
  have level := Functor.pull_bijective acyc i
  refine ⟨fun x y same => Subtype.ext (funext fun n => (level n).1 ?_), fun x => ?_⟩
  · rw [← Functor.integralCohomologyPullback_apply, ← Functor.integralCohomologyPullback_apply, same]
  · choose y hy using fun n => (level n).2 (x.1 n)
    refine ⟨⟨y, fun n m h => (level m).1 ?_⟩, Subtype.ext (funext fun n => (Functor.integralCohomologyPullback_apply g i n _).trans (hy n))⟩
    refine (EtaleCohomologyTheory.ConstantSheafCohomology.pull_map g (EtaleCohomologyTheory.Zn.r h) i (y n)).trans ?_
    rw [hy n, hy m]
    exact x.2 n m h

variable {a : A →+* B} {a' : A →+* B'} {a'' : A →+* B''}

variable (f) in
def along (j : B →+* B') (h : j.comp a = a') : bc f a' ⟶ bc f a :=
  pullback.map _ _ _ _ (𝟙 _) (spectrumMap₂ j) (𝟙 _) (by simp) (by rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

@[reassoc]
theorem Functor.along_fst (j : B →+* B') (h : j.comp a = a') : along f j h ≫ pullback.fst f (spectrumMap₂ a) = pullback.fst f (spectrumMap₂ a') :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

@[reassoc]
theorem Functor.along_snd (j : B →+* B') (h : j.comp a = a') :
    along f j h ≫ pullback.snd f (spectrumMap₂ a) = pullback.snd f (spectrumMap₂ a') ≫ spectrumMap₂ j := pullback.lift_snd _ _ _

theorem Functor.specMap_comp_of_comp_eq {j : B →+* B'} (h : j.comp a = a') : spectrumMap₂ j ≫ spectrumMap₂ a = spectrumMap₂ a' := by
  rw [← h]
  exact (Spec.map_comp _ _).symm

theorem along_id (h : (RingHom.id B).comp a = a) : along f (RingHom.id B) h = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Functor.along_fst, Category.id_comp]
  · rw [Functor.along_snd, Category.id_comp]
    exact (congrArg (_ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)

theorem along_comp {j : B →+* B'} {j' : B' →+* B''} (h : j.comp a = a') (h' : j'.comp a' = a'') (h'' : (j'.comp j).comp a = a'') :
    along f (j'.comp j) h'' = along f j' h' ≫ along f j h := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Functor.along_fst, Functor.along_fst, Functor.along_fst]
  · rw [Category.assoc, Functor.along_snd, Functor.along_snd, Functor.along_snd_assoc, Functor.specMap_comp_of_comp_eq rfl]

theorem galMap_eq_along {σ : B →+* B} (h : σ.comp a = a) : galMap f a σ = along f σ h := by
  rw [galMap, dif_pos h]
  rfl

theorem isPullback_along {j : B →+* B'} (h : j.comp a = a') :
    IsPullback (along f j h) (pullback.snd f (spectrumMap₂ a')) (pullback.snd f (spectrumMap₂ a)) (spectrumMap₂ j) := by
  refine IsPullback.of_right ?_ (Functor.along_snd j h) (IsPullback.of_hasPullback f (spectrumMap₂ a))
  rw [Functor.along_fst, Functor.specMap_comp_of_comp_eq h]
  exact IsPullback.of_hasPullback f (spectrumMap₂ a')

theorem exists_iso {g : Y ⟶ X} {f' : Y ⟶ Spec (.of B)} (square : IsPullback g f' f (spectrumMap₂ a)) {φ : B →+* B'} (comp : φ.comp a = a') :
    ∃ e : bc f' φ ≅ bc f a', ∀ (σ : B' →+* B') (h : σ.comp φ = φ) (h' : σ.comp a' = a'),
      along f' σ h ≫ e.hom = e.hom ≫ along f σ h' := by
  have big : IsPullback (pullback.fst f' (spectrumMap₂ φ) ≫ g) (pullback.snd f' (spectrumMap₂ φ)) f (spectrumMap₂ a') := by
    rw [← Functor.specMap_comp_of_comp_eq comp]
    exact (IsPullback.of_hasPullback f' (spectrumMap₂ φ)).paste_horiz square
  refine ⟨big.isoPullback, fun σ h h' => pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, Category.assoc, Functor.along_fst, IsPullback.isoPullback_hom_fst, Functor.along_fst_assoc]
  · rw [Category.assoc, Category.assoc, Functor.along_snd, IsPullback.isoPullback_hom_snd, Functor.along_snd,
      IsPullback.isoPullback_hom_snd_assoc]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
