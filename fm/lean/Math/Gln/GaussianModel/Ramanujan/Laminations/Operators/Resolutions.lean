import Gln.GaussianModel.Ramanujan.Laminations.Operators.Defs
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FlatMaps
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.InverseImage
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactnessForms
import Gln.GaussianModel.Ramanujan.Variety.Points.Pullback

namespace RamanujanBound.Variety.Mod

open CategoryTheory

variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {f : Map Y X} {M : X.Mod}

private theorem exists_step {K F P M N : X.Mod} (e : F ≅ P) (j : K ⟶ P) (v : P ⟶ M) (u : M ⟶ N) (hj : X.InjOn .univ j.hom) (z : ∀ m, v (j m) = 0)
    (ex : X.ExactOn .univ j.hom v.hom) (hv : X.SurjOn .univ v.hom) (i : X.InjOn .univ u.hom) (s : X.SurjOn .univ u.hom) :
    ∃ (w : F ⟶ N) (u' : K ⟶ ker w), X.SurjOn .univ w.hom ∧ X.InjOn .univ u'.hom ∧ X.SurjOn .univ u'.hom := by
  have e₁ m : e.hom (e.inv m) = m := congr($e.inv_hom_id m)
  have e₂ m : e.inv (e.hom m) = m := congr($e.hom_inv_id m)
  refine ⟨e.hom ≫ v ≫ u, lift (j ≫ e.inv) _ fun m => by simp [e₁, z], (s.comp hv).comp (.of_surjective fun m => ⟨_, e₁ m⟩),
    Variety.injOn_iff.2 fun x h m k => Variety.injOn_iff.1 hj x h m ?_, Variety.surjOn_iff.2 fun x h m => ?_⟩
  · rw [← e₁ (j m), show e.inv (j m) = 0 from congrArg Subtype.val k, map_zero]
  · obtain ⟨a, ha, k⟩ := Variety.injOn_iff.1 i x h (v (e.hom m.1)) m.2
    obtain ⟨c, hc, w, k⟩ := (Variety.exactOn_iff z).1 ex x h _ ((map_smul v.hom a _).trans k)
    exact ⟨c * a, x.isPrime.mul_notMem hc ha, w, Subtype.ext (show e.inv (j w) = (c * a) • m.1 by rw [k, map_smul, map_smul, e₂, mul_smul])⟩

private theorem pullLin_zero {K P M : X.Mod} (j : K ⟶ P) (v : P ⟶ M) (z : v.hom ∘ₗ j.hom = 0) (m) : f.pullLin v.hom (f.pullLin j.hom m) = 0 := by
  let _ := f.ring.toAlgebra
  have : v.hom.baseChange Y.A ∘ₗ j.hom.baseChange Y.A = 0 := by rw [← LinearMap.baseChange_comp, z, LinearMap.baseChange_zero]
  exact LinearMap.congr_fun this m

theorem Resolved.pull {l : List X.G} (h : M.Resolved l) (flat : f.FlatOn .univ) {N : Y.Mod} (u : f.pull M ⟶ N) (i : Y.InjOn .univ u.hom)
    (s : Y.SurjOn .univ u.hom) : N.Resolved (l.map f.deg) := by
  induction l generalizing M N with
  | nil => trivial
  | cons b l ih =>
    obtain ⟨ι, v, n, h⟩ := h
    have e : (Y.free fun _ : ι => -f.deg b) ≅ f.pull (X.free fun _ : ι => -b) := map_neg f.deg b ▸ (f.pullFree _).symm
    let j : ker v ⟶ _ := incl _ _
    obtain ⟨w, u', hw, i', s'⟩ := exists_step e (f.pullMap j) (f.pullMap v) u (flat.injOn (u := j) (Set.mapsTo_univ _ _) (.of_injective Subtype.val_injective))
      (pullLin_zero j v (LinearMap.ext fun m => m.2))
      (flat.exactOn (u := j) (v := v) (Set.mapsTo_univ _ _) (.of_exact (LinearMap.exact_subtype_ker_map _))) ((SurjOn.of_null (S := .univ) n).pull f) i s
    exact ⟨ι, w, (surjOn_univ w).1 hw, ih h u' i' s'⟩

theorem Resolvable.pull (h : M.Resolvable) (flat : f.FlatOn .univ) : (f.pull M).Resolvable := fun n =>
  let ⟨_, e, r⟩ := h n
  ⟨_, (List.length_map _).trans e, r.pull flat (𝟙 _) (.of_injective Function.injective_id) (.of_surjective Function.surjective_id)⟩

end RamanujanBound.Variety.Mod
