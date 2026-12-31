import Gln.GaussianModel.FormsAsCovers.GenericFibre.Band.NullModules
import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Main
import Mathlib.CategoryTheory.Abelian.Transfer

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Language
open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Filter
open scoped ModuleCat.Algebra

variable (R : Type) [Ring R] [BigLength R]

theorem exists_countable (M : ModuleCat.{0} R) : ∃ v : ℕ → M, elen M ≤ moduleLength R (Submodule.span R (.range v)) := by
  obtain ⟨u, -, lim, mem⟩ := exists_seq_tendsto_sSup (Set.range_nonempty fun s : Finset M => moduleLength R (Submodule.span R (s : Set M))) (OrderTop.bddAbove _)
  choose s e using mem
  obtain ⟨v, h⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_iUnion fun n => (s n).countable_toSet)
  exact ⟨v, (BigLength.elength_le_iSup_fg M).trans <| iSup₂_le fun _ ⟨t, k⟩ => (moduleLength_mono k.ge).trans <|
    (le_of_tendsto' lim fun n => e n ▸ moduleLength_mono (Submodule.span_mono (Set.iUnion_subset_iff.1 h n))).trans' (le_sSup ⟨t, rfl⟩)⟩

instance : EssentiallySmall.{0} (Spaces R) := by
  have : LocallySmall.{0} (Serre.Quot (BigLength.null R)) := ⟨toQuot_surjective.forall.2 fun _ _ => inferInstance⟩
  have : ObjectProperty.EssentiallySmall.{0} (isFinite R) := ⟨.ofObj fun N : Submodule R (ℕ →₀ R) => (toQuot R).obj (.of R (_ ⧸ N)), inferInstance, fun X fin => by
    obtain ⟨M, rfl⟩ := toQuot_surjective X
    obtain ⟨v, le⟩ := exists_countable R M
    rw [← Finsupp.range_linearCombination] at le
    generalize Finsupp.linearCombination R v = f at le
    let i : (⟨(toQuot R).obj (.of R f.range), ne_top_of_le_ne_top fin (moduleLength_submodule_le _)⟩ : Spaces R) ⟶ ⟨_, fin⟩ :=
      ObjectProperty.homMk ((toQuot R).map (ModuleCat.ofHom f.range.subtype))
    have := (ModuleCat.mono_iff_injective (ModuleCat.ofHom f.range.subtype)).2 f.range.injective_subtype
    have : Mono i := (isFinite R).ι.mono_of_mono_map ((toQuot R).map_mono (ModuleCat.ofHom f.range.subtype))
    have := isIso_of_mono_of_len_le i (ENNReal.toReal_mono (ne_top_of_le_ne_top fin (moduleLength_submodule_le _)) le)
    exact ⟨_, ⟨f.ker⟩, ⟨((toQuot R).mapIso f.quotKerEquivRange.toModuleIso ≪≫ (isFinite R).ι.mapIso (asIso i)).symm⟩⟩⟩
  infer_instance

variable [Algebra ℚ R]

theorem exists_lenCat : ∃ (C : LenCat ℚ) (J : Spaces R ⥤ C), J.IsEquivalence ∧ J.Additive ∧ Scales J 1 := by
  obtain ⟨C, _, ⟨e⟩⟩ := EssentiallySmall.equiv_smallCategory.{0} (C := Spaces R)
  let := Localization.linear ℚ (toQuot R) (BigLength.null R).isoModSerre
  let := Preadditive.ofFullyFaithful e.fullyFaithfulInverse
  have := e.fullyFaithfulInverse.additive_ofFullyFaithful
  have : HasFiniteProducts C := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  let := abelianOfEquivalence e.inverse
  let : Length C := { SemiLength.comap e.inverse with isZero_of_len h := .of_full_of_faithful_of_isZero e.inverse _ (isZero_of_len h) }
  let smul (X Y : C) : SMul ℚ (X ⟶ Y) := ⟨fun q f => e.inverse.preimage (q • e.inverse.map f)⟩
  have map {X Y : C} (q : ℚ) (f : X ⟶ Y) : e.inverse.map (q • f) = q • e.inverse.map f := e.inverse.map_preimage _
  let : Linear ℚ C :=
    { homModule _ _ := Function.Injective.module ℚ e.inverse.mapAddHom e.inverse.map_injective map
      smul_comp _ _ _ _ _ _ := e.inverse.map_injective (by simp [map])
      comp_smul _ _ _ _ _ _ := e.inverse.map_injective (by simp [map]) }
  exact ⟨.of C, e.functor, e.isEquivalence_functor, Functor.additive_of_preserves_binary_products _,
    ⟨fun X => (len_congr (e.unitIso.app X)).symm.trans (one_mul _).symm⟩⟩

theorem exists_embedding {K : Type*} [Category K] [Abelian K] [SemiLength K] {R : Type} [Ring R] [BigLength R] [Algebra ℚ R] (U : K ⥤ Spaces R) [U.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U] [Scales U 1] : ∃ (R' : Type) (_ : Ring R') (_ : BigLength R') (E : K ⥤ ModuleCat.{0} R') (_ : E.Additive)
      (_ : PreservesFiniteLimits E) (_ : PreservesFiniteColimits E), ∀ X, elen (E.obj X) = .ofReal (len X) := by
  obtain ⟨C, J, _, _, _⟩ := exists_lenCat R
  have := comp_preservesFiniteLimits J C.enlarge.F; have := comp_preservesFiniteColimits J C.enlarge.F
  exact ⟨_, _, _, U ⋙ J ⋙ C.enlarge.F, inferInstance, comp_preservesFiniteLimits .., comp_preservesFiniteColimits .., fun X =>
    (C.enlarge.elen_obj _).trans (by simp [len_obj J, len_obj U])⟩

end FormsAsCovers.Language
