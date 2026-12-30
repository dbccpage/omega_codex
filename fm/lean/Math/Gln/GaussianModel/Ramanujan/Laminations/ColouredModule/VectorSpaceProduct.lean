import Mathlib
import Gln.GaussianModel.Ramanujan.LengthCategory.Homology

noncomputable section

namespace RamanujanBound.Start

open CategoryTheory Limits Module

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k K : Type} [Field k] [Field K] (ι : k →+* K) {D : Type*} [Category D] [Abelian D] [Linear K D] {H H' H'' : Type}
  [AddCommGroup H] [Module k H] [Module.Finite k H] [AddCommGroup H'] [Module k H'] [Module.Finite k H']
  [AddCommGroup H''] [Module k H''] [Module.Finite k H''] {W W' W'' : D}

variable (k H) in
def times (W : D) : D := ⨁ fun _ : Fin (finrank k H) => W

def timesMap : (H →ₗ[k] H') →ₛₗ[ι] (W ⟶ W') →ₗ[K] (times k H W ⟶ times k H' W') :=
  LinearMap.mk₂'ₛₗ (P := (⨁ fun _ : Fin (finrank k H) => W) ⟶ ⨁ fun _ : Fin (finrank k H') => W') ι (.id K)
    (fun l f => biproduct.matrix fun i j => ι (LinearMap.toMatrix (finBasis k H) (finBasis k H') l j i) • f)
    (fun _ _ _ => by ext; simp [add_smul]) (fun _ _ _ => by ext; simp [mul_smul]) (fun _ _ _ => by ext; simp)
    fun c _ _ => by ext; simp [smul_comm c]

@[simp] theorem timesMap_id : timesMap ι (.id : H →ₗ[k] H) (𝟙 W) = 𝟙 _ := by
  change biproduct.matrix _ = 𝟙 (⨁ _)
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

@[reassoc (attr := simp)] theorem timesMap_comp (l : H →ₗ[k] H') (l' : H' →ₗ[k] H'') (f : W ⟶ W') (f' : W' ⟶ W'') :
    timesMap ι l f ≫ timesMap ι l' f' = timesMap ι (l' ∘ₗ l) (f ≫ f') := by
  change biproduct.matrix _ ≫ biproduct.matrix _ = biproduct.matrix _
  ext i j
  simp [LinearMap.toMatrix_comp _ (finBasis k H'), Matrix.mul_apply, Finset.sum_smul, mul_smul, biproduct.lift_desc]

variable (H) in
@[reducible] def timesRight : D ⥤ D where
  obj := times k H
  map f := timesMap ι .id f

instance : (timesRight ι H : D ⥤ D).Additive where

instance : (timesRight ι H : D ⥤ D).Linear K where

theorem timesMap_id_eq (f : W ⟶ W') : timesMap ι (.id : H →ₗ[k] H) f = biproduct.map fun _ => f := by
  change biproduct.matrix _ = _
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

@[reducible] def timesLeft (W : D) : FGModuleCat.{0} k ⥤ D where
  obj H := times k H W
  map l := timesMap ι l.hom.hom (𝟙 W)
  map_id _ := timesMap_id ι
  map_comp _ _ := by rw [timesMap_comp, Category.comp_id]; rfl

instance : (timesLeft ι W).Additive := ⟨by intros; exact LinearMap.map_add₂ ..⟩

instance instProjectiveFGModuleCat (H : FGModuleCat.{0} k) : Projective H := (forget₂ _ (ModuleCat k)).projective_of_map_projective inferInstance

instance : PreservesFiniteColimits (timesLeft ι W) := by
  have := (timesLeft ι W).exact_tfae.out 1 4
  exact (this.1 fun _ h => (h.splittingOfProjective.map _).shortExact).2

variable [SemiLength D]

@[simp] theorem len_times : len (times k H W) = finrank k H * len W := (len_biproduct _).trans (by simp)

theorem rank_timesMap (f : W ⟶ W') : rank (timesMap ι (.id : H →ₗ[k] H) f) = finrank k H * rank f := by
  rw [timesMap_id_eq]; exact (rank_biproduct_map _).trans (by simp)

theorem mono_timesMap {l : H →ₗ[k] H'} (h : Function.Injective l) : Mono (timesMap ι l (𝟙 W)) := by
  obtain ⟨r, e⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  exact mono_of_mono_fac (by simp [e] : timesMap ι l (𝟙 W) ≫ timesMap ι r (𝟙 W) = 𝟙 _)

attribute [irreducible] times timesMap

end RamanujanBound.Start
