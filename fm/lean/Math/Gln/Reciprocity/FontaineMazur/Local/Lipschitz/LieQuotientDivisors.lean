import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.Mollification
import Gln.Reciprocity.FontaineMazur.Local.Tower
import Gln.Reciprocity.FontaineMazur.Local.Fibres.Gauge

noncomputable section

open MeasureTheory Set Filter Topology Function

namespace FontaineMazurTheory.Local.Lipschitz

open Cover

variable {K K' : Type} [Group K] [TowerGroup K] [Group K'] [SheetGroup K'] {g : Gauge K} {π : K →* K'} {D : Pt K → ℝ} {A d : ℝ}

structure Descends (g : Gauge K) (π : K →* K') : Prop where
  continuous : Continuous π
  surjective : Surjective π
  len_eq_zero : ∀ x, g.len x = 0 ↔ project π x = 1

def down (π : K →* K') (D : Pt K → ℝ) (x : Pt K') : ℝ := D ⟨x.u, invFun π x.sheet⟩

theorem admissible_down (h : Admissible d D) : Admissible d (down π D) := h.imp fun _ h => ⟨h.1, fun _ => h.2.1 _, h.2.2⟩

theorem abs_u_le_down (x : Pt K') : |x.u| ≤ down π g.len x := g.abs_u_le ⟨x.u, invFun π x.sheet⟩

theorem lipschitz_len (g : Gauge K) : g.Lipschitz 1 g.len := fun x y => by
  simpa [Gauge.dist] using g.lipschitz_dist 1 x y

namespace Descends

variable (f : Descends g π)
include f

theorem project_lift (x : Pt K') : project π ⟨x.u, invFun π x.sheet⟩ = x := Pt.ext rfl (invFun_eq (f.surjective _))

theorem onto : Surjective (project π) := fun x => ⟨_, f.project_lift x⟩

theorem continuous_project : Continuous (project π) :=
  Pt.continuous_mk TowerGroup.continuous_u (f.continuous.comp TowerGroup.continuous_sheet)

theorem isOpenMap : IsOpenMap (project π) := (project π).isOpenMap_of_sigmaCompact f.onto f.continuous_project

theorem measurePreserving : MeasurePreserving (project π) :=
  (Pt.measurePreserving.comp ((MeasurePreserving.id volume).prod
    (π.measurePreserving (μ := volume) (ν := volume) f.continuous f.surjective (by simp)))).comp
    (TowerGroup.measurePreserving.symm TowerGroup.measurableProd)

theorem dist_eq_zero {x y : Pt K} : g.dist x y = 0 ↔ project π x = project π y := by
  rw [Gauge.dist, f.len_eq_zero, map_mul, map_inv, inv_mul_eq_one]

theorem down_project (lip : g.Lipschitz A D) (x : Pt K) : down π D (project π x) = D x :=
  sub_eq_zero.1 (abs_nonpos_iff.1 ((lip _ x).trans (by rw [f.dist_eq_zero.2 (f.project_lift _), mul_zero])))

theorem down_comp (lip : g.Lipschitz A D) : down π D ∘ project π = D := funext (f.down_project lip)

theorem len_project (x y : Pt K) : down π g.len ((project π x)⁻¹ * project π y) = g.dist x y := by
  rw [← map_inv, ← map_mul, f.down_project (lipschitz_len g)]; rfl

theorem lip_iff {F : Pt K' → ℝ} : Lip (down π g.len) A F ↔ g.Lipschitz A (F ∘ project π) :=
  f.onto.forall₂.trans (by simp only [f.len_project]; rfl)

theorem lip (h : g.Lipschitz A D) : Lip (down π g.len) A (down π D) := f.lip_iff.2 ((f.down_comp h).symm ▸ h)

theorem continuous_down (lip : g.Lipschitz A D) : Continuous (down π D) :=
  (f.isOpenMap.isQuotientMap f.continuous_project f.onto).continuous_iff.2 ((f.down_comp lip).symm ▸ lip.continuous)

theorem preimage_tsupport (lip : g.Lipschitz A D) : project π ⁻¹' tsupport (down π D) = tsupport D := by
  rw [tsupport, f.isOpenMap.preimage_closure_eq_closure_preimage f.continuous_project, ← support_comp_eq_preimage,
    f.down_comp lip]; rfl

theorem mem_tsupport (lip : g.Lipschitz A D) {x : Pt K} : project π x ∈ tsupport (down π D) ↔ x ∈ tsupport D :=
  Set.ext_iff.1 (f.preimage_tsupport lip) x

theorem isBump (h : g.IsDivisor D) : IsBump (down π D) := by
  obtain ⟨A, lip⟩ := h.lipschitz
  refine ⟨fun _ => h.nonneg _, f.continuous_down lip, ?_⟩
  rw [HasCompactSupport, ← image_preimage_eq (tsupport _) f.onto, f.preimage_tsupport lip]
  exact h.hasCompactSupport.isCompact.image f.continuous_project

theorem deg_down (h : g.IsDivisor D) : deg (down π D) = ∫ x, D x := by
  obtain ⟨A, lip⟩ := h.lipschitz
  rw [deg, ← f.measurePreserving.map_eq,
    integral_map f.continuous_project.aemeasurable (f.continuous_down lip).aestronglyMeasurable]
  simp only [f.down_project lip]

theorem exists_approx (h : g.IsDivisor D) : ∃ A F, Approx (down π g.len) A (down π D) F :=
  h.lipschitz.imp fun _ lip => Lipschitz.exists_approx (f.isBump h) (f.lip lip)

theorem exists_dist_le {r : ℝ} (pos : 0 < r) : ∃ θ > 0, θ ≤ r ∧ ∀ x y, g.dist x y < θ → dist (project π y) (project π x) ≤ r := by
  obtain ⟨θ, hθ, le⟩ := ((isCompact_u_mem (K := K) (-r) r).inter_right (isClosed_le (continuous_const (y := r))
    (f.continuous_project.dist (continuous_const (y := 1))))).exists_forall_le' g.continuous.continuousOn (a := 0)
    fun x ⟨_, hx⟩ => ((abs_nonneg _).trans (g.abs_u_le x)).lt_of_ne' fun z => pos.not_ge (by
      simpa only [mem_setOf_eq, (f.len_eq_zero x).1 z, dist_self] using hx)
  refine ⟨min θ r, by positivity, min_le_right .., fun x y lt => le_of_not_ge fun ge => (lt_min_iff.1 lt).1.not_ge
    (le _ ⟨abs_le.1 ((g.abs_u_le _).trans (lt_min_iff.1 lt).2.le), ?_⟩)⟩
  simpa only [mem_setOf_eq, map_mul, map_inv, Pt.dist_inv_mul_one] using ge

end Descends

end FontaineMazurTheory.Local.Lipschitz
