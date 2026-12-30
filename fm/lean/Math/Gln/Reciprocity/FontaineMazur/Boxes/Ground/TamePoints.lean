import Gln.Reciprocity.FontaineMazur.Boxes.Ground.Descent
import Gln.Reciprocity.FontaineMazur.Registers.Main

noncomputable section

open Filter Topology Discrete CatZeroCone EuclideanCone FontaineMazurTheory.Registers
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Boxes

theorem exists_isBounded_near_point : ∃ T > (0 : ℝ), ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G]
    (z : PartitionProfile) {η : ℝ}, 0 < η → ∃ w : RealFiltration G.Sub,
      w.IsBounded (T * ‖point (G := G) z‖ ^ 2 / η) ∧ dist (point z) w ≤ η := by
  obtain ⟨T₀, h⟩ := Registers.exists_dist_truncate_le
  obtain ⟨T, hT, le⟩ : ∃ T > 0, T₀ ≤ T := ⟨max 1 T₀, by positivity, le_max_right _ _⟩
  refine ⟨T, hT, fun {Λ G} _ z η hη => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ≥0, ‖point (G := G) z‖ = n := ⟨⟨_, EuclideanCone.norm_nonneg _⟩, rfl⟩
  refine ⟨n • (point (n⁻¹ • z)).truncate (T * n / η).toNNReal, ?_, ?_⟩
  · convert (RealFiltration.isBounded_truncate _ _).smul n using 1
    rw [hn, Real.coe_toNNReal _ (by positivity)]; ring
  obtain rfl | pos := eq_zero_or_pos n
  · rw [EuclideanCone.zero_smul, ← EuclideanCone.norm_def, hn]; exact hη.le
  have near := h (G := G) (n⁻¹ • z) (by simp [point_smul, EuclideanCone.norm_smul, hn, pos.ne'])
    (R := T * n / η) (by positivity)
  rw [show point (G := G) z = n • point (n⁻¹ • z) by rw [point_smul, smul_inv_smul₀ pos.ne'],
    dist_smul_smul, dist_comm]
  grw [near, le]
  exact le_of_eq (by field_simp)

variable {Λ : DepthSpace} {G : Ground Λ} {A D : Type} [Finite A] [Nonempty A] [Finite D] [Nonempty D] {L : ℝ}

theorem isBounded_coneAdd {x y : RealFiltration G.Sub} {a b : ℝ} (hx : x.IsBounded a) (hy : y.IsBounded b) :
    (x ∔ y).IsBounded (a + b) := by
  have eq (a b : ℝ) : (0 : RealFiltration G.Sub).translate (a + b) = .translate 0 a ∔ .translate 0 b := by
    rw [← RealFiltration.translate_translate]; exact (RealFiltration.coneAdd_const _ _).symm
  exact ⟨by rw [neg_add, eq]; exact RealFiltration.coneAdd_mono hx.1 hy.1,
    by rw [eq]; exact RealFiltration.coneAdd_mono hx.2 hy.2⟩

theorem dist_truncate_le_add (x y : RealFiltration G.Sub) (R : ℝ≥0) :
    dist x (x.truncate R) ≤ dist y (y.truncate R) + 2 * dist x y := by
  have : dist (y.truncate R) (x.truncate R) ≤ dist y x := by
    grw [RealFiltration.truncate, RealFiltration.truncate, IsSortingLattice.dist_sup_le, IsSortingLattice.dist_inf_le]
    simp
  linarith [dist_triangle4 x y (y.truncate R) (x.truncate R), dist_comm x y]

variable [Registers G]

theorem dist_truncate_proj_le {x : Point G (A × D)} {w : RealFiltration G.Sub} {R : ℝ≥0} {η : ℝ}
    (bounded : w.IsBounded R) (near : dist x.filt w ≤ η) :
    dist (Point.filt (G.points.proj x)) ((Point.filt (G.points.proj x)).truncate R) ≤ 2 * η := by
  have mem : Point.filt (G.points.proj x) ∈
      closure {u | ∃ w : RealFiltration G.Sub, w.IsBounded R ∧ dist u w ≤ η} := by
    refine filt_proj_mem' x isClosed_closure (fun u hu v hv a b sum => ?_) fun g =>
      subset_closure ⟨(G.perm g).filt w, bounded.map _, (dist_smul g x.filt w).le.trans near⟩
    refine map_mem_closure₂ (f := fun u v : RealFiltration G.Sub => a • u ∔ b • v) (by fun_prop) hu hv ?_
    rintro u ⟨u', bu, du⟩ v ⟨v', bv, dv⟩
    have one : (a + b : ℝ) = 1 := mod_cast sum
    refine ⟨a • u' ∔ b • v', ?_, ?_⟩
    · simpa [← add_mul, one] using isBounded_coneAdd (bu.smul a) (bv.smul b)
    · grw [dist_coneAdd_coneAdd_le, dist_smul_smul, dist_smul_smul, du, dv, ← add_mul, one, one_mul]
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨u, ⟨w, bw, dw⟩, du⟩ := Metric.mem_closure_iff.1 mem _ (half_pos pos)
  grw [dist_truncate_le_add _ w, Pairing.truncate_eq_self bw, dist_self, dist_triangle _ u]
  linarith

theorem norm_le_of_isTame {P : Traces.Points} {x : P.Point A} (h : P.IsTame L x) : ‖x‖ ≤ L + 1 := by
  obtain ⟨D, _, _, y, a, -, le, near⟩ := h 1 one_pos le_rfl
  grw [EuclideanCone.norm_def, dist_triangle x (a • P.proj y), near, ← EuclideanCone.norm_def,
    EuclideanCone.norm_smul, Traces.Points.proj, IsConeEmbedding.norm_nearest_le]
  linarith

theorem heightLE_zero_of_isTame {x : Point G A} (h : G.points.IsTame L x) : HtLE x.filt 0 := by
  refine (isClosed_heightLE_filtration 0).closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨D, _, _, y, a, mark, -, near⟩ := h (min (ε / 2) 1) (by positivity) (min_le_right _ _)
  obtain ⟨z, eq⟩ := exists_eq_point_of_isMark mark
  exact ⟨a • G.points.proj y, ((heightLE_filtration_proj (eq ▸ htLE_point z)).smul a).mono (by simp),
    near.trans_lt ((min_le_left _ _).trans_lt (half_lt_self pos))⟩

theorem exists_dist_truncate_le_of_isTame : ∃ T : ℕ, ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G]
    {A : Type} [Finite A] [Nonempty A] {x : Point G A} {L ε : ℝ} {R : ℝ≥0}, G.points.IsTame L x → 0 < ε →
    ε ≤ 1 → T * L ^ 2 / ε ^ 3 ≤ R → dist x.filt (x.filt.truncate R) ≤ ε := by
  obtain ⟨T, hT, h⟩ := exists_isBounded_near_point
  refine ⟨⌈64 * T⌉₊, fun {Λ G} _ A _ _ x L ε R tame pos le large => ?_⟩
  obtain ⟨D, _, _, (y : Point G _), a, mark, norm, near⟩ := tame (ε / 4) (by positivity) (by linarith)
  obtain ⟨z, eq⟩ := exists_eq_point_of_isMark mark
  obtain ⟨w, bounded, dw⟩ := h (G := G) (a • z) (η := ε / 4) (by positivity)
  rw [point_smul, ← eq] at bounded dw
  have bounded' : w.IsBounded R := bounded.mono <| by
    have := EuclideanCone.norm_nonneg y
    grw [← large, ← Nat.le_ceil, EuclideanCone.norm_smul, Point.norm_filt, norm]
    exact le_of_eq (by field_simp; ring)
  have smul : G.points.proj (a • y) = a • G.points.proj y := IsConeEmbedding.nearest_smul ..
  grw [dist_truncate_le_add, dist_truncate_proj_le (x := a • y) bounded' dw, Point.dist_filt, smul, near]
  linarith

end FontaineMazurTheory.Boxes
