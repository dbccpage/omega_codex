import Gln.GaussianModel.Foundations.CompactLieGroups.NearestOrbitPoint

noncomputable section
namespace GaussianFoundations.Lie
open Filter Topology Set Function MeasureTheory InnerProductSpace Metric
variable {G : Type} [Group G]

theorem exists_fixed_near {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {π : G →* V →L[ℝ] V}
    (u : ∀ g x, ‖π g x‖ = ‖x‖) {K : Subgroup G} {v : V} {ε : ℝ} (h : ∀ k ∈ K, ‖v - π k v‖ ≤ ε) : ∃ w, ‖v - w‖ ≤ ε ∧ ∀ k ∈ K, π k w = w := by
  let C := ⋂ k ∈ K, closedBall (π k v) ε
  have m {w} : w ∈ C ↔ ∀ k ∈ K, ‖w - π k v‖ ≤ ε := by simp [C, dist_eq_norm]
  obtain ⟨w, c : w ∈ C, min⟩ := ((isCompact_closedBall (π 1 v) ε).of_isClosed_subset (t := C) (isClosed_biInter fun _ _ => isClosed_closedBall)
    (iInter₂_subset 1 K.one_mem)).exists_isMinOn ⟨v, m.2 h⟩ continuous_norm.continuousOn
  refine ⟨w, by simpa [norm_sub_rev] using m.1 c 1 K.one_mem, fun k a => by_contra fun n => ?_⟩
  have c' : π k w ∈ C := m.2 fun l b => by
    rw [← mul_inv_cancel_left k l, map_mul]
    exact (congrArg norm (map_sub (π k) ..)).ge.trans ((u ..).trans_le (m.1 c _ (K.mul_mem (K.inv_mem a) b)))
  refine ((norm_midpoint_lt_iff (u k w)).2 n).not_ge ((u k w).trans_le (min ?_))
  rw [smul_add]
  exact (convex_iInter₂ fun _ _ => convex_closedBall _ _ : Convex ℝ C) c' c one_half_pos.le one_half_pos.le (add_halves 1)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {H : Subgroup G} (k : IsClosed (H : Set G))
include k

theorem exists_hilbert_stabilizer : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
    (L : G →* V →ₗ[ℂ] V) (v : V), (∀ g x y, ⟪L g⁻¹ x, y⟫_ℂ = ⟪x, L g y⟫_ℂ) ∧ (∀ v, Continuous (L · v)) ∧ ∀ g, L g v = v ↔ g ∈ H := by
  obtain ⟨F, h⟩ : ∃ F : C(G, ℂ), ∀ g, F.comp (.mulLeft g) = F ↔ g ∈ H := by
    let := invariantMetric G
    refine ⟨⟨fun g => infDist g H, Complex.continuous_ofReal.comp (continuous_infDist_pt _)⟩, fun g => ⟨fun e => ?_, fun m => ?_⟩⟩
    · exact (k.mem_iff_infDist_zero ⟨1, H.one_mem⟩).2 (by simpa [infDist_zero_of_mem (s := (H : Set G)) H.one_mem] using congr($e 1))
    · ext x
      have := infDist_image (x := x) (t := H) (isometry_smul G g)
      rw [image_smul, smul_coe_set m] at this
      exact congrArg Complex.ofReal this
  borelize G
  obtain ⟨μ, _, _⟩ := Galois.exists_haar G
  let l (g : G) := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (measurePreserving_mul_left μ g⁻¹)
  have act (g f) : l g f = DomMulAct.mk g⁻¹ • f := rfl
  let L : G →* Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ := ⟨⟨fun g => (l g).toLinearMap, LinearMap.ext fun f => by simp [act]⟩,
    fun g h => LinearMap.ext fun f => .trans (by change Lp.compMeasurePreserving _ _ f = _; congr 2; ext; simp [mul_assoc])
      (Lp.compMeasurePreserving_comp_apply f (measurePreserving_mul_left μ h⁻¹) (measurePreserving_mul_left μ g⁻¹))⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  exact ⟨Lp ℂ 2 μ, inferInstance, inferInstance, inferInstance, L, F.toLp 2 _ ℂ, fun g x y => by rw [← (l g).inner_map_map]; simp [L, act],
    fun v => (DomMulAct.continuous_mk.comp (continuous_inv (G := G))).smul (continuous_const (y := v)),
    fun g => ((ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ).eq_iff.trans ((h g⁻¹).trans H.inv_mem_iff) :)⟩

theorem exists_stabilizer : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (π : G →* V →L[ℝ] V) (v : V), Continuous π ∧ (∀ g x, ‖π g x‖ = ‖x‖) ∧ ∀ g, π g v = v ↔ g ∈ H := by
  obtain ⟨V, _, _, _, L, v, u, c, h⟩ := exists_hilbert_stabilizer k
  have cancel (g x) : L g⁻¹ (L g x) = x := Representation.inv_self_apply L g x
  let I := {W : Submodule ℂ V // FiniteDimensional ℂ W ∧ ∀ g, W ≤ W.comap (L g)}
  have : Nonempty I := ⟨⊥, inferInstance, fun _ => bot_le⟩
  have o (W : I) (g) {x} (m : x ∈ W.1ᗮ) : L g x ∈ W.1ᗮ := fun w k => (u ..).symm.trans (m _ (W.2.2 _ k))
  let S (W : I) : Subgroup G := ⟨⟨⟨{g | L g v - v ∈ W.1ᗮ}, fun {g _} a b => by simpa using add_mem (o W g b) a⟩, by simp⟩,
    fun {g} a => by simpa [cancel] using neg_mem (o W g⁻¹ a)⟩
  obtain ⟨W, min⟩ := exists_least S (fun W => W.1.isClosed_orthogonal.preimage ((c v).sub continuous_const))
    fun ⟨A, _, a⟩ ⟨B, _, b⟩ => ⟨⟨A ⊔ B, inferInstance, fun g => (sup_le_sup (a g) (b g)).trans
      (sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right))⟩,
      fun _ m => Submodule.orthogonal_le le_sup_left m, fun _ m => Submodule.orthogonal_le le_sup_right m⟩
  have := W.2.1
  obtain ⟨x, a, y, b, e⟩ := W.1.exists_add_mem_mem_orthogonal v
  have s (g) : L g v - v = (L g x - x) + (L g y - y) := by rw [e, map_add]; abel
  have st (g) : L g x = x ↔ g ∈ H := by
    rw [← h, ← sub_eq_zero, ← sub_eq_zero (b := v)]
    refine ⟨fun e => Galois.eq_zero_of_orthogonal L u c fun U f i => @min ⟨U, f, i⟩ g (show _ ∈ W.1ᗮ from ?_), fun e => ?_⟩
    · rw [s, e, zero_add]; exact sub_mem (o W g b) b
    · refine Submodule.disjoint_def.1 W.1.orthogonal_disjoint _ (sub_mem (W.2.2 g a) a) ?_
      rw [eq_neg_of_add_eq_zero_left ((s g).symm.trans e)]; exact neg_mem (sub_mem (o W g b) b)
  let R := Representation.subrepresentation L W.1 W.2.2
  let π : G →* W.1 →L[ℝ] W.1 := ⟨⟨fun g => (R g).toContinuousLinearMap.restrictScalars ℝ, by rw [map_one]; rfl⟩, fun _ _ => by simp only [map_mul]; rfl⟩
  exact ⟨W.1, inferInstance, .complexToReal, FiniteDimensional.complexToReal W.1, π, ⟨x, a⟩,
    (continuous_clm_apply (f := π)).2 fun w => (c w.1).subtype_mk _, fun g w => show ‖L g w‖ = ‖w.1‖ by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← u, cancel, ← norm_eq_sqrt_re_inner], fun g => Subtype.ext_iff.trans (st g)⟩

theorem montgomery_zippin {U : Set G} (n : U ∈ 𝓝 1) :
    ∃ W : Set G, IsOpen W ∧ ↑H ⊆ W ∧ ∀ K : Subgroup G, ↑K ⊆ W → ∃ a ∈ U, ∀ g ∈ K, a⁻¹ * g * a ∈ H := by
  obtain ⟨V, _, _, _, π, v, c, u, s⟩ := exists_stabilizer k
  obtain ⟨ε, p, h⟩ := Metric.eventually_nhds_iff.1 ((orbit_open c v n).and (orbit_unique c v))
  have mul (a b x) : π (a * b) x = π a (π b x) := by simp
  have cancel (a x) : π a (π a⁻¹ x) = x := by simp [← mul]
  have d (a x y) : ‖π a x - π a y‖ = ‖x - y‖ := by rw [← map_sub, u]
  refine ⟨{g | ‖v - π g v‖ < ε / 3}, isOpen_lt (by fun_prop) continuous_const, fun g m => by simpa [(s g).2 m], fun K m => ?_⟩
  obtain ⟨w, near, f⟩ := exists_fixed_near u (K := K) (v := v) fun k a => le_of_lt (m a)
  obtain ⟨b, -, min⟩ := isCompact_univ.exists_isMinOn univ_nonempty (f := fun g => ‖π g v - w‖) (Continuous.continuousOn (by fun_prop))
  rw [isMinOn_univ_iff] at min
  have l : ‖π b v - w‖ ≤ ‖v - w‖ := by simpa using min 1
  obtain ⟨a, m, e⟩ := (@h (π b v) (by grw [dist_triangle_right _ _ w, dist_eq_norm, dist_eq_norm]; linarith)).1 b rfl
  obtain ⟨w, rfl⟩ : ∃ x, π a x = w := ⟨_, cancel a w⟩
  rw [← e, d] at l min
  refine ⟨a, m, fun g m => (s _).1 <| (@h w (by rw [dist_eq_norm']; linarith)).2 (fun g => by simpa only [mul, d] using min (a * g)) _ ?_⟩
  rw [← d a, mul, mul, cancel, ← f g m, d, d]

omit k in
theorem montgomery_zippin_metric {G : Type} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsLie G] {H : Subgroup G}
    (k : IsClosed (H : Set G)) {ε : ℝ} (p : 0 < ε) :
    ∃ δ > 0, ∀ K : Subgroup G, ↑K ⊆ cthickening δ (H : Set G) → ∃ a, dist a 1 < ε ∧ ∀ g ∈ K, a⁻¹ * g * a ∈ H :=
  have ⟨_, o, s, h⟩ := montgomery_zippin k (ball_mem_nhds 1 p)
  have ⟨δ, p, s⟩ := k.isCompact.exists_cthickening_subset_open o s
  ⟨δ, p, fun K m => h K (m.trans s)⟩

end GaussianFoundations.Lie
