import Gln.GaussianModel.Varieties.Heart.StabilityCondition.GradedRightModule
import Gln.GaussianModel.Cohomology.Rank.Tensor

noncomputable section
namespace GaussianVarieties.Heart
open GaussianCohomology Submodule Function
variable {R M M' N N' ι : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
  {φ : R →+* R} {j : M →ₛₗ[φ] M'} {l : N →ₛₗ[φ] N'} {A A' : Submodule R M} {f : M →ₗ[R] N} {f' : M' →ₗ[R] N'}

def rise (j : M →ₛₗ[φ] M') (A : Submodule R M) : Submodule R M' := span R (j '' A)

def each (j : M →ₛₗ[φ] M') (ι : Type) : (ι → M) →ₛₗ[φ] ι → M' := ⟨⟨(j ∘ ·), fun _ _ => funext fun _ => j.map_add ..⟩, fun _ _ => funext fun _ => j.map_smulₛₗ ..⟩

@[simp] theorem each_apply (v) (i : ι) : each j ι v i = j (v i) := rfl

theorem gc_rise : GaloisConnection (rise j) (comap j) := fun _ _ => span_le.trans Set.image_subset_iff

theorem rise_le {B} : rise j A ≤ B ↔ ∀ v ∈ A, j v ∈ B := gc_rise ..

theorem mem_rise {v} (h : v ∈ A) : j v ∈ rise j A := subset_span ⟨v, h, rfl⟩

@[gcongr] theorem rise_mono (h : A ≤ A') : rise j A ≤ rise j A' := gc_rise.monotone_l h

@[simp] theorem rise_bot : rise j ⊥ = ⊥ := gc_rise.l_bot

theorem map_rise (w : ∀ v, f' (j v) = l (f v)) : (rise j A).map f' = rise l (A.map f) := by simp [rise, map_span, Set.image_image, w]

theorem rise_mem (w : ∀ v, f' (j v) = l (f v)) {B} (h : ∀ v ∈ A, f v ∈ B) {v} (m : v ∈ rise j A) : f' v ∈ rise l B :=
  rise_mono (map_le_iff_le_comap.2 h) ((map_rise w).le (mem_map_of_mem m))

theorem rise_pi [Fintype ι] (A : ι → Submodule R M) : rise (each j ι) (pi .univ A) = pi .univ fun i => rise j (A i) := by
  classical
  rw [← iSup_map_single, ← iSup_map_single, gc_rise.l_iSup]
  exact iSup_congr fun i => (map_rise fun v => funext (by simp [Pi.single_apply, apply_ite j])).symm

instance [h : Module.Finite R A] : Module.Finite R (rise j A) := by
  obtain ⟨s, rfl⟩ := Module.Finite.iff_fg.1 h
  rw [show rise j (span R s) = span R (j '' s) from le_antisymm (gc_rise.l_le (span_le.2 fun v m => subset_span ⟨v, m, rfl⟩)) (span_mono (Set.image_mono subset_span))]
  exact .span_of_finite _ (Set.toFinite _)

theorem _root_.GaussianCohomology.IsInduced.each (h : IsInduced j) (ι : Type) [Finite ι] : IsInduced (each j ι) := .pi (fun _ => h) fun _ _ => rfl

theorem range_lift : (Induced.lift (j.comp A.subtype)).range = rise j A := by
  rw [LinearMap.range_eq_map, ← (isInduced_of φ A).span_eq, map_span, ← Set.range_comp, rise, Set.image_eq_range]
  simp [comp_def]

variable [Norm R] [Neumann R] (h : IsInduced j)
include h

theorem rdim_rise_eq : rdim R (rise j A) = rdim R A := by
  rw [← range_lift]
  exact (linearMapRealRank_of_injective ((isInduced_of φ A).injective h (Induced.lift_of _) A.subtype_injective)).trans Induced.realModuleDim_induced

theorem rise_ker (k : IsInduced l) (w : ∀ v, f' (j v) = l (f v)) : rise j f.ker = f'.ker := by
  rw [← range_lift]
  exact ((isInduced_of φ f.ker).exact h k (Induced.lift_of _) w f.exact_subtype_ker_map).linearMap_ker_eq.symm

theorem rise_comap (k : IsInduced l) (w : ∀ v, f' (j v) = l (f v)) (B) : rise j (comap f B) = (rise l B).comap f' := by
  rw [← B.ker_mkQ, rise_ker k (isInduced_of φ _) (k.map_apply _), ← LinearMap.ker_comp, ← LinearMap.ker_comp]
  exact rise_ker h (isInduced_of φ _) (by simp [w])

theorem rise_inf : rise j (A ⊓ A') = rise j A ⊓ rise j A' := by
  rw [← map_comap_subtype, ← map_rise (Induced.lift_of (j.comp A.subtype)), rise_comap (isInduced_of φ _) h (Induced.lift_of (j.comp A.subtype)), map_comap_eq, range_lift]

theorem rise_exact (k : IsInduced l) (w : ∀ v, f' (j v) = l (f v)) (e : A ⊓ f.ker ≤ A') : rise j A ⊓ f'.ker ≤ rise j A' := by
  rw [← rise_ker h k w, ← rise_inf h]; gcongr

end GaussianVarieties.Heart
