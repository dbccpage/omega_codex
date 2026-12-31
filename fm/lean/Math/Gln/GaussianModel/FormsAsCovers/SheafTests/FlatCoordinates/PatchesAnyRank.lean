import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.NearlyStandardLattices
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.LabelsConstant

noncomputable section
namespace FormsAsCovers.Tests.Flat
open Grand Grand.Limit Tube Set Metric Filter Topology
variable {n : ℕ} {P : Type} [Divisors P] {c : P → Chain n} {u v : P → ℝ}

theorem eventually_small (C : ℝ) {r : ℝ} (h : 0 < r := by norm_num) : ∀ᶠ ε in 𝓝[>] 0, C * ε ≤ r :=
  nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const h)

theorem dominated_max : (∃ H, Dominates H u) → (∃ H, Dominates H v) → ∃ H, Dominates H (u ⊔ v)
  | ⟨_, a⟩, ⟨_, b⟩ => ⟨_, (a.add_convex b.convex).max (a.convex.add_dominates b)⟩

theorem Clear.tiny {c : Chain n} {R b : ℝ} {s} (h : Clear c (closedBall 0 R \ thickening 4⁻¹ (int '' s)) b) (hR : 1 ≤ R) : Clear c (ball 0 2⁻¹) b :=
  fun t l => (h t l).imp_right fun e v m q => by_contra fun z => by
    have p := norm_pos_iff.2 z
    obtain ⟨k, ⟨k₁, k₂⟩, -⟩ := existsUnique_add_zsmul_mem_Ico p 0 4⁻¹
    rw [zero_add, zsmul_eq_mul] at k₁ k₂
    have nk : ‖k • v‖ = k * ‖v‖ := by rw [norm_zsmul ℝ, Real.norm_of_nonneg (by nlinarith)]
    rw [← nk] at k₁ k₂
    rw [mem_ball_zero_iff] at q
    refine absurd (e _ (zsmul_mem m k) ⟨mem_closedBall_zero_iff.2 (by linarith), fun d => ?_⟩) (norm_pos_iff.1 (by linarith))
    obtain ⟨-, ⟨j, -, rfl⟩, d⟩ := mem_thickening_iff.1 d
    obtain rfl | j₀ := eq_or_ne j 0
    · rw [map_zero, dist_zero_right] at d; linarith
    · linarith [one_le_int j₀, norm_le_insert (k • v) (int j), dist_eq_norm (k • v) (int j)]

theorem IsUnits.exists_first (U : IsUnits c) {x : Fin n → ℝ} (hx : 1 ≤ ‖x‖) {ε : ℝ} (p : 0 < ε) (l : 2 * ε ≤ 16⁻¹) :
    ∃ Y : P → ℝ, IsConvex (fun p => -Y p) ∧ ∀ p, (c p).z = 0 → (∀ t, ∀ v ∈ pts (c p) t, dist v x ≤ ε → Y p ≤ t) ∧
      ∀ b > Y p, Clear (c p) (ball 0 2⁻¹) b → ∃ v ∈ pts (c p) (Y p), dist v x ≤ 2 * ε := by
  obtain ⟨Y, a, h⟩ := U.exists_stop (isCompact_closedBall x ε) (O := ball x (2 * ε) ∪ ball 0 2⁻¹) (isOpen_ball.union isOpen_ball)
    ((closedBall_subset_ball (by linarith)).trans subset_union_left) (by simp)
  refine ⟨Y, a, fun p s => ⟨fun t v m d => not_lt.1 fun k => ?_, fun b k C => ?_⟩⟩
  · have := far_of_near hx (d.trans (by linarith))
    norm_num [((h p s).1 t k).2 v m d] at this
  have ex {a} (k : Y p < a) (k' : a ≤ b) : ∃ t < a, ∃ v ∈ pts (c p) t, dist v x < 2 * ε ∧ v ≠ 0 := by
    contrapose! k
    exact (h p s).2 a fun t q => (C t (q.trans_le k')).imp_right fun e v m => Or.rec (k t q v m) (e v m)
  obtain ⟨t, q, v, m, d, z⟩ := ex k le_rfl
  refine ⟨v, (mem_pts_iff z m).2 (not_lt.1 fun k => ?_), d.le⟩
  have r := ((mem_pts_iff z m).1 m).trans q.le
  obtain ⟨t', q', v', m', d', -⟩ := ex k r
  obtain rfl := C.eq m m' q (q'.trans_le r) (by linarith [dist_triangle_right v v' x])
  exact q'.not_ge ((mem_pts_iff z m).1 m')

theorem IsUnits.exists_depth (U : IsUnits c) {J : Finset (Fin n)} (hJ : J.Nonempty) {R : ℝ} (hR : 1 ≤ R) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ X Y g, IsDepth c J R ε X Y g := by
  filter_upwards [self_mem_nhdsWithin, eventually_small 2 (r := 16⁻¹), eventually_small (n * 2 * (R + 1)) (r := 8⁻¹), eventually_small n (r := 8⁻¹)]
    with ε (ε₀ : 0 < ε) ε₁ ε₂ ε₃
  set L := int '' {k : Fin n → ℤ | ∀ i ∉ J, k i = 0}
  obtain ⟨X, cX, hX⟩ := U.exists_stop (S := closedBall 0 R \ thickening 4⁻¹ L) (O := ball 0 (R + 1) \ cthickening 8⁻¹ L ∪ ball 0 2⁻¹)
    ((isCompact_closedBall ..).diff isOpen_thickening) ((isOpen_ball.sdiff isClosed_cthickening).union isOpen_ball)
    (fun v m => .inl ⟨closedBall_subset_ball (lt_add_one R) m.1, fun q => m.2 (cthickening_subset_thickening' (by norm_num) (by norm_num) L q)⟩) (by simp)
  choose Y cY hY using fun i => U.exists_first (x := std i) norm_std.ge ε₀ ε₁
  have tiny p s := (hX p s).1.tiny hR
  have ex p i : ∃ v, dist v (std i) ≤ 2 * ε ∧ (i ∉ J → v = std i) ∧ (i ∈ J ∧ (c p).z = 0 ∧ Y i p < X p → v ∈ pts (c p) (Y i p)) := by
    by_cases h : i ∈ J ∧ (c p).z = 0 ∧ Y i p < X p
    · obtain ⟨v, m, d⟩ := (hY i p h.2.1).2 _ h.2.2 (tiny p h.2.1)
      exact ⟨v, d, absurd h.1, fun _ => m⟩
    · exact ⟨_, by simp [ε₀.le], fun _ => rfl, h.elim⟩
  choose g near other mem using ex
  have near' p : dist (g p) std ≤ 2 * ε := (dist_pi_le_iff (by positivity)).2 (near p)
  refine ⟨X, J.sup' hJ Y, g, cX, Finset.sup'_induction (p := fun u => ∃ H, Dominates H u) _ _ (fun _ a _ => dominated_max a)
    fun i _ => ⟨_, by simpa using (cY i).dominates.neg⟩, near', fun {p} s l => ?_, fun {p h a b} s d S => ?_⟩
  · have m {i} (q : i ∈ J) := pts_mono (J.le_sup' Y q p) (mem p i ⟨q, s, (J.le_sup' Y q p).trans_lt l⟩)
    refine ⟨l, m, other p _, fun k => (tiny p s _ k).1, fun {t v} k q r => ?_⟩
    by_cases th : v ∈ thickening 4⁻¹ L
    swap
    · exact ⟨0, fun _ _ => rfl, by simp [((hX p s).1 t k).2 v q ⟨by simpa, th⟩]⟩
    obtain ⟨-, ⟨j, o, rfl⟩, d⟩ := mem_thickening_iff.1 th
    have S : Spans (c p) J (-1) (g p) _ _ := ⟨l, m, other p _, fun k => (tiny p s _ k).1, fun {_ v} _ _ _ => by linarith [norm_nonneg v]⟩
    have e := dist_comb (g p) std (int j)
    grw [comb_std, near', show ‖int j‖ ≤ R + 1 by linarith [norm_le_insert v (int j), dist_eq_norm v (int j)]] at e
    exact ⟨j, o, (tiny p s).eq (S.comb_mem o) q l k (by linarith [dist_triangle_right (comb (g p) (int j)) v (int j)])⟩
  have d' : n * dist h std ≤ 8⁻¹ := by grw [d, ε₃]
  have ya {i} (q : i ∈ J) := (hY i p s).1 a _ (S.mem q) ((dist_le_pi_dist ..).trans d)
  have bX : b ≤ X p := (hX p s).2 b fun t l => (S.clear (by linarith) d' t l).imp_right fun e v m => Or.rec (fun ⟨r, th⟩ => by
    rw [mem_ball_zero_iff] at r
    obtain ⟨j, o, rfl⟩ := S.span l m r.le
    have e := dist_comb h std (int j)
    grw [comb_std, d, show ‖int j‖ ≤ 2 * (R + 1) by linarith [norm_comb d' (int j)]] at e
    exact (th (mem_cthickening_of_dist_le _ (int j) _ _ ⟨j, o, rfl⟩ (by linarith))).elim) (e v m)
  refine ⟨(Finset.sup'_apply ..).trans_le (Finset.sup'_le _ _ @ya), bX, funext fun i => ?_⟩
  by_cases q : i ∈ J
  · have l := S.lt.trans_le bX
    exact (tiny p s).eq (mem p i ⟨q, s, (ya q).trans_lt l⟩) (S.mem q) ((ya q).trans_lt l) l
      (by linarith [dist_triangle_right (g p i) (h i) (std i), near p i, dist_le_pi_dist h std i])
  · rw [other p i q, S.other q]

theorem IsDepth.eq {R ε X Y g p h} (D : IsDepth c .univ R ε X Y g) (hR : 1 ≤ R) (l : n * ε ≤ 8⁻¹) (d : dist h std ≤ ε) (s : Stays (seen (c p) h)) :
    g p = h ∧ X p - Y p = duration (seen (c p) h) ∧ ∀ t ≠ 0, arrive (c p) (comb h (int t)) = Y p - age (seen (c p) h) t := by
  have d' : n * dist h std ≤ 8⁻¹ := by grw [d, l]
  have z : (c p).z = 0 := by simpa [seen] using s.sharp
  obtain ⟨a, S, e⟩ := exists_spans s d'
  obtain ⟨y, x, rfl⟩ := D.le z d (S _)
  have := ((D.spans z (by linarith [s.duration_pos])).stays z hR d').2
  exact ⟨rfl, by linarith, fun t k => by linarith [e t k]⟩

theorem univ_ne (c : P → Chain n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, Nat.pos_of_ne_zero (c (Divisors.nonempty P).some).dim_ne_zero⟩, by simp⟩

theorem IsUnits.exists_patch (U : IsUnits c) : ∀ᶠ ε in 𝓝[>] 0, ∃ (A : P → ℝ) (g : P → Label n), (∃ H, Dominates H A) ∧
    Near c (2 * ε) {p | (c p).z = 0 ∧ 0 < A p} g ∧ (∀ p, (c p).z = 0 → 0 < A p → A p ≤ duration (seen (c p) (g p))) ∧
    (∀ p h, dist h std ≤ ε → Stays (seen (c p) h) → g p = h ∧ A p = duration (seen (c p) h)) := by
  filter_upwards [U.exists_depth (univ_ne c) le_rfl, eventually_small n (r := 16⁻¹)] with ε ⟨X, Y, g, D⟩ l
  have st p z (k : 0 < X p - Y p) := (D.spans z (sub_pos.1 k)).stays z le_rfl (by grw [D.near]; linarith)
  obtain ⟨H, d⟩ := D.dominated
  exact ⟨fun p => X p - Y p, g, ⟨_, by simpa using D.concave.dominates.neg.sub d⟩, ⟨fun _ => D.near _, fun m => (st _ m.1 m.2).1⟩,
    fun p z k => (st p z k).2, fun p h d s => (D.eq le_rfl (by linarith) d s).imp_right And.left⟩

end FormsAsCovers.Tests.Flat
