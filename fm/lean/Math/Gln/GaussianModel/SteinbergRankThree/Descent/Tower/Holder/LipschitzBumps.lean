import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Holder.LipschitzProfiles
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.CongruenceLevels

noncomputable section
namespace SteinbergRankThree
open Maass Divisor Filter Topology

theorem HasBumps.of_rep {G : HaarGroup} {R : Type} [NormedRing R] [NormedSpace ℝ R] [FiniteDimensional ℝ R] (ρ : G →* R) (c : Continuous ρ)
    (h : ∀ V ∈ 𝓝 (1 : G), ∃ O : Subgroup G, (O : Set G) ∈ 𝓝 1 ∧ ∃ W ∈ 𝓝 (1 : R), ∀ g ∈ O, ρ g ∈ W → g ∈ V) : HasBumps G := by
  refine ⟨fun V v => ?_⟩
  obtain ⟨K, n, sub, k⟩ := local_compact_nhds v
  obtain ⟨O, o, W, w, h⟩ := h K n
  obtain ⟨r, p, ball⟩ := Metric.mem_nhds_iff.1 w
  let f := (O : Set G).indicator fun g => max (1 - dist (ρ g) 1 / r) 0
  have mem {g} (z : f g ≠ 0) : g ∈ O ∧ dist (ρ g) 1 < r := by simpa [f, div_lt_one p] using z
  have val {g} (m : g ∈ O) : f g = max (1 - dist (ρ g) 1 / r) 0 := Set.indicator_of_mem m _
  have supp : Function.support f ⊆ K := fun g z => h g (mem z).1 (ball (mem z).2)
  have pos (g) : 0 ≤ f g := Set.indicator_nonneg (by simp) g
  have one : f 1 = 1 := by simp [val O.one_mem]
  let ψ := ofFun f pos (IsClopen.continuous_indicator ⟨O.isClosed_of_isOpen (O.isOpen_of_mem_nhds o), O.isOpen_of_mem_nhds o⟩ (by fun_prop))
    (.of_support_subset_isCompact k supp)
  refine ⟨ψ, ?_, one, (peak_le.2 fun g => ?_).antisymm (one.ge.trans (ψ.le_peak 1)), (closure_minimal supp k.isClosed).trans sub⟩; swap
  · change f g ≤ _
    refine Set.indicator_apply_le' (fun _ => ?_) fun _ => zero_le_one
    exact max_le (sub_le_self _ (by positivity)) zero_le_one
  refine .of_normed (C := (‖(1 : R)‖ + r) ^ 2 / r) (inter_mem o (((c.comp continuous_inv).tendsto' 1 1 (by simp)).eventually (Metric.ball_mem_nhds _ p)))
    c.continuousOn (by positivity) fun x a y b u => show f _ ≤ f _ + _ from ?_
  by_cases z : f (u * x) = 0
  · have := pos (u * y); rw [z]; positivity
  have d : dist (ρ (u * x)) (ρ (u * y)) ≤ (‖(1 : R)‖ + r) ^ 2 * dist (ρ x) (ρ y) := by
    rw [dist_eq_norm, dist_eq_norm, map_mul, map_mul, ← mul_sub, ← mul_inv_cancel_right u x, map_mul, sq]
    grw [norm_mul_le, norm_mul_le, (norm_lt_of_mem_ball (mem z).2).le, show ‖ρ x⁻¹‖ ≤ _ from (norm_lt_of_mem_ball a.2).le]
  rw [val (mem z).1, val (mul_mem ((O.mul_mem_cancel_right a.1).1 (mem z).1) b.1)]
  refine max_le ?_ (by positivity)
  grw [← le_max_left, dist_triangle_left (ρ (u * y)) 1 (ρ (u * x)), d]
  exact le_of_eq (by ring)

variable [Datum]

open scoped Matrix.Norms.Operator in
instance : HasBumps 𝔾 := by
  refine .of_rep (R := NumberField.InfinitePlace E → M3 ℝ) ⟨⟨fun g => realMat g.1.1, map_one _⟩, fun _ _ => map_mul realMat ..⟩
    (continuous_realMat.comp (Units.continuous_val.comp continuous_subtype_val)) fun V v => ?_
  obtain ⟨U, u, mul⟩ := exists_nhds_one_split (G.isOpenEmbedding_toGt.continuous.tendsto' 1 1 (map_one _) v)
  obtain ⟨N, n, sub⟩ := G.exists_level_subset u
  let fin : G →* G := .mk' (fun g => (G.real (G.realPart g))⁻¹ * g) fun g h => by
    have e := G.conj_real ((G.real (G.realPart g))⁻¹ * g) (G.realPart h)⁻¹
    rw [show G.realPart ((G.real (G.realPart g))⁻¹ * g) = 1 by simp, one_mul, inv_one, mul_one, mul_inv_eq_iff_eq_mul, map_inv] at e
    rw [← mul_assoc (_ * g), e]; simp [mul_assoc]
  have i : IsInducing fun (g : ArchimedeanGroup₂) w => (g w).1 := .piMap fun _ => .subtypeVal
  obtain ⟨W, w, le⟩ := mem_comap.1 (i.nhds_eq_comap 1 ▸ G.continuous_real.tendsto' 1 1 (map_one _) u : G.real ⁻¹' U ∈ comap _ _)
  refine ⟨((G.level N).comap fin).map G.toGt, G.isOpenEmbedding_toGt.isOpenMap.image_mem_nhds (G.eventually_level n), W, w, ?_⟩
  rintro _ ⟨g, m, rfl⟩ k
  simpa [fin] using mul _ (le (a := G.realPart g) k) _ (sub m)

end SteinbergRankThree
