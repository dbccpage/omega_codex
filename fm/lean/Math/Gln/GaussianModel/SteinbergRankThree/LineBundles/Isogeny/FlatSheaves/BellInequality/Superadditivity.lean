import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.BellInequality.SubmoduleQuotient
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.BellInequality.AxisInterpolation
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Sheaf.IsHom
open Function
open scoped UpperHalfPlane
variable {S M N P ι : Type} [Ring S] [Algebra ℂ S] [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M]
  [AddCommGroup N] [Module S N] [Module ℂ N] [IsScalarTower ℂ S N] [AddCommGroup P] [Module S P] [Module ℂ P] [IsScalarTower ℂ S P]
  [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ} {F : Sheaf S M ι τ} {G : Sheaf S N ι τ} {H : Sheaf S P ι τ} {g : M →ₗ[S] N} {q : N →ₗ[S] P}
  (h : F.IsHom G g) (T : Bell τ) (e : Bool ↪ ι)
include h

theorem map_fill (f i : Bool) (w : T.Point → M) : g.compLeft _ (T.fill F e f i w) = T.fill G e f i (g.compLeft _ w) := by
  ext p; simp [Bell.fill, Line.lag, h.map_T]

theorem comap_axis (j : Injective g) (f i : Bool) : (T.axis G e f i).comap (g.compLeft _) = T.axis F e f i := by
  refine le_antisymm (fun w m => ?_) fun w m => ?_
  · rw [← j.comp_left ((h.map_fill T e f i w).trans (Bell.fill_eq m))]; apply T.fill_mem
  · rw [← Bell.fill_eq m, Submodule.mem_comap, h.map_fill]; apply T.fill_mem

theorem map_axis (j : Surjective g) (f i : Bool) : (T.axis F e f i).map (g.compLeft _) = T.axis G e f i := by
  refine le_antisymm ?_ fun w m => ?_
  · rintro _ ⟨w, m, rfl⟩; rw [← Bell.fill_eq m, h.map_fill]; apply T.fill_mem
  · obtain ⟨w, rfl⟩ := j.comp_left w
    exact ⟨_, T.fill_mem F e f i w, (h.map_fill ..).trans (Bell.fill_eq m)⟩

theorem map_axes (j : Surjective g) :
    (T.axis F e true true ⊓ T.axis F e false false).map (g.compLeft _) = T.axis G e true true ⊓ T.axis G e false false := by
  refine le_antisymm ((Submodule.map_inf_le _).trans (by simp only [h.map_axis T e j, le_rfl])) fun w m => ?_
  obtain ⟨w, n, rfl⟩ := (h.map_axis T e j _ _).ge m.2
  exact ⟨T.fill F e true true w, ⟨T.fill_mem F e _ _ w, Bell.fill_mem_of_mem (by simp) (by simp) n⟩, (h.map_fill ..).trans (Bell.fill_eq m.1)⟩

variable [HasDim S] [FinMod S N]

theorem value_le [FinMod S M] (j : Injective g) : T.value F e ≤ T.value G e := by
  simp only [Bell.value, ← excess_eq_sup, ← h.comap_axis T e j, ← Submodule.comap_inf, excess_comap, Submodule.map_sup]
  exact excess_mono (sup_le_sup (Submodule.map_comap_le ..) (Submodule.map_comap_le ..)) le_rfl

theorem value_add_le (k : G.IsHom H q) (j : Injective g) (s : Surjective q) (x : Exact g q) : T.value F e + T.value H e ≤ T.value G e := by
  have z (A : Submodule S (T.Point → N)) : realDim A = realDim (A.map (q.compLeft _)) + realDim (A.comap (g.compLeft _)) := by
    rw [← realDim_map_add_realDim_inf_ker (q.compLeft _) A, realDim_comap_of_injective (f := g.compLeft _) j.comp_left, inf_comm, LinearMap.ker_compLeft,
      LinearMap.range_compLeft, x.linearMap_ker_eq]
  have : FinMod S M := ⟨.of_map g fun w _ => (injective_iff_map_eq_zero g).1 j w⟩
  simp only [Bell.value, z, Submodule.map_sup, k.map_axis T e s, k.map_axes T e s, ← h.comap_axis T e j, ← Submodule.comap_inf]
  have m : Monotone (Submodule.comap (g.compLeft T.Point)) := fun _ _ => Submodule.comap_mono
  grw [m.le_map_sup, m.le_map_sup]
  linarith
