import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.GenericInjectivity
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.CubeCohomology

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree.Lam Function Filter MulOpposite
open SteinbergRankThree (Bop)
open scoped ENNReal Finset

variable {K : Lin} [Tensor K] [ValuedField K] {I : Type} {X Y : K.Sub Unit} {f : K.Map Unit Unit}

scoped instance instModuleMulOppositeBopMapUnit : Module (Bop K)ᵐᵒᵖ (K.Map Unit Unit) := .compHom _ (RingHom.op (Bop.val : Bop K →+* K.Map Unit Unit))

theorem smul_map (a : (Bop K)ᵐᵒᵖ) (f : K.Map Unit Unit) : a • f = f * Bop.val a.unop := rfl

@[simps] def toMap : Bop K →ₗ[(Bop K)ᵐᵒᵖ] K.Map Unit Unit := ⟨⟨Bop.val, map_add _⟩, fun _ _ => map_mul ..⟩

@[simps] def after (f : K.Map Unit Unit) : Endo K (K.Map Unit Unit) := ⟨⟨(f * ·), mul_add f⟩, fun _ _ => (mul_assoc ..).symm⟩

def into (X : K.Sub Unit) : ComplexSubmodule K (K.Map Unit Unit) where
  carrier := {f | ∀ v, f v ∈ X}
  zero_mem' := by simp
  add_mem' a b v := by simpa using add_mem (a v) (b v)
  smul_mem' _ _ h _ := by simpa [smul_map] using h _

theorem mem_into : f ∈ into X ↔ f.range ≤ X := ⟨fun h => Lin.Map.image_le_iff.2 fun v _ => by simpa using h v, fun h v => h (by simp)⟩

@[gcongr] theorem into_mono (l : X ≤ Y) : into X ≤ into Y := fun _ h v => l (h v)

theorem into_sup (X Y : K.Sub Unit) : into (X ⊔ Y) ≤ into X ⊔ into Y := fun f h => by
  obtain ⟨⟨a, rfl, -⟩, b, rfl, -⟩ := And.intro (exists_projection X) (exists_projection Y)
  obtain ⟨c, rfl⟩ := exists_comp_of_range_le (f := f) (g := (Bop.val a).copair (Bop.val b)) <| (mem_into.1 h).trans <| sup_le
    (mem_into.1 fun v => Lin.Map.mem_image.2 ⟨Sum.elim v 0, trivial, by simp⟩) (mem_into.1 fun v => Lin.Map.mem_image.2 ⟨Sum.elim 0 v, trivial, by simp⟩)
  exact Submodule.mem_sup.2 ⟨(Bop.val a).comp ((Lin.Map.ofMat .fst).comp c), fun _ => by simp, (Bop.val b).comp ((Lin.Map.ofMat .snd).comp c),
    fun _ => by simp, by ext1; simp⟩

theorem full_into (X : K.Sub Unit) : Full (into X) := fun _ h _ m => mem_into.2 (denominators.range_le ((h.eventually _ m).mono fun _ => mem_into.1))

theorem into_opSpan (J : ComplexSubmodule K (Bop K)) : into (opSpan J) = fullHull (J.map toMap) := by
  refine le_antisymm (fun f m => denominators.join ((denominators.bounded f).mono fun a ⟨b, e⟩ => ?_))
    (hull_le (full_into _) (Submodule.map_le_iff_le_comap.2 fun _ m => mem_into.2 (le_opSpan m)))
  exact ((le_opSpan_iff (a := b)).1 (by rw [e]; exact mem_into.1 (Submodule.smul_mem _ (op a) m))).mono fun c k => ⟨_, k, by simp [smul_map, e, mul_assoc]⟩

theorem quot_columns {ι : Type} [Finite ι] (X Y : K.Sub ι) : quot (columnsOf X) (columnsOf Y) = .ofReal (exc X Y) := by simp [quot, dim_map_free]

theorem quot_into (X Y : K.Sub Unit) : quot (into X) (into Y) ≤ .ofReal (exc X Y) := by
  let g : (Unit → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] _ := toMap ∘ₗ .proj ()
  have e {X v} : g v ∈ into X ↔ v ∈ columnsOf X := mem_into.trans (by rw [columnsOf]; simp [g])
  have z : quot (into X) ((columnsOf X).map g) = 0 := Almost.of_eventually fun f m => (denominators.bounded f).mono fun a ⟨b, k⟩ =>
    ⟨fun _ => b, e.1 (by simpa [g, k] using! Submodule.smul_mem _ (op a) m), k⟩
  grw [quot_le_add _ _ ((columnsOf X).map g), z, zero_add, inf_le_right, quot_map, ← quot_columns]
  exact quot_mono le_rfl fun _ => e.2

variable [LinearOrder I] [Fintype I] {A B : Finset I → K.Sub Unit}

theorem coh_le_cubeCohomDim_into (A B : Finset I → K.Sub Unit) (k : ℕ) : .ofReal (Cube.coh A B k) ≤ cubeCohomologyDim 1 (into <| A ·) (into <| B ·) k := by
  have e (f : Finset I → K.Map Unit Unit) (v s) : (Cube.d I).app (f · v ()) s = kos (R := (Bop K)ᵐᵒᵖ) 1 f s v () := by
    simp [-zsmul_eq_mul, Cube.d, kos]
  rw [Cube.coh, ← quot_columns]
  refine quot_le_of_injective (toMap.compLeft _) (fun f m => ?_) fun f m b => Lin.Map.image_le_iff.2 fun v _ => ?_
  all_goals replace m (v) := m (x := column f v) (by simp [-column_apply]); simp only [column_apply] at m
  · exact ⟨fun s _ v => Cube.mem_sum.1 (Cube.mem_pick (j := 0) |>.1 (m v).1).1 s, fun s _ v => by simpa only [e] using! Cube.mem_sum.1 (m v).2 s⟩
  obtain ⟨g, a, b⟩ := mem_sup_map.1 b
  let z (s : Finset I) := if #s + 1 = k then g s v () else 0
  rw [Lin.Map.mem_preimage, column_apply]
  refine Lin.Sub.mem_sup.2 ⟨_, Cube.mem_sum.2 fun s => ?_, _,
    ⟨z, Cube.mem_sum.2 fun s => by simp only [z]; split; exacts [a s trivial v, by simp], rfl⟩, sub_add_cancel ..⟩
  by_cases h : #s = k
  · rw [Pi.sub_apply, Cube.d_congr (w := (g · v ())) fun t e => by simp [z, e, h], e]; simpa using! b s (by simp [h]) v
  · rw [Pi.sub_apply, Cube.d_congr (w := 0) fun t e => by simp [z, e, h], (Cube.mem_pick (j := 0) |>.1 (m v).1).2 s h]; simp

end SteinbergForms.Scalar
