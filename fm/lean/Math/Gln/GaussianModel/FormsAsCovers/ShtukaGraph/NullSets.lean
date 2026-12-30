import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Basic

namespace FormsAsCovers.Graph
open Grand.Limit Filter Topology Set
noncomputable section
variable {d : ℕ} {P : Type} [Meets d P]

theorem IsFull.sInter {S : Set (Set P)} (c : S.Countable) (h : ∀ s ∈ S, IsFull s) : IsFull (⋂₀ S) := by
  intro H q
  obtain rfl | n := S.eq_empty_or_nonempty
  · exact ⟨0, fun _ => .zero, le_rfl, monotone_const, by simp, by simp⟩
  obtain ⟨s, rfl⟩ := c.exists_eq_range n
  choose F div pos mono le top using fun j => h (s j) ⟨j, rfl⟩ H q
  have z (j k p) : 0 ≤ 1 / 2 / 2 ^ j * F j k p := mul_nonneg (by positivity) (pos j k p)
  refine ⟨fun k p => ∑ j ∈ .range k, 1 / 2 / 2 ^ j * F j k p, fun k => .sum fun j => (div j k).const_mul _, fun k p => Finset.sum_nonneg fun _ _ => z ..,
    fun k l h p => ?_, fun k => ?_, fun p m => ?_⟩
  · exact (Finset.sum_le_sum fun j _ => by gcongr; exact mono j h p).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun j _ _ => z j l p)
  · beta_reduce
    rw [← Finset.sum_fn, map_sum, Finset.sum_mul, map_sum]
    refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_le_hasSum (.range k) (fun _ _ => by positivity) (hasSum_geometric_two' 1))
    rw [cl_mul, smul_mul_assoc, map_smul]
    exact mul_le_of_le_one_right (by positivity) (le j k)
  · obtain ⟨j, m⟩ : ∃ j, p ∉ s j := by simpa using m
    exact tendsto_atTop_mono' _ ((eventually_gt_atTop j).mono fun k l => Finset.single_le_sum (fun j _ => z j k p) (Finset.mem_range.2 l))
      ((top j p m).const_mul_atTop (by positivity))

variable (P) in
def almost : Filter P := .ofCountableInter {S | IsFull S} (fun _ => IsFull.sInter) fun _ _ h l H k =>
  (h H k).imp fun _ f => ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, fun p m => f.2.2.2.2 p (mt (l ·) m)⟩

instance : CountableInterFilter (almost P) := countableInter_ofCountableInter ..

variable {D : ℕ → P → ℝ} {u v : P → ℝ} {x : Cycle P}

theorem tendsto_deg (div : ∀ k, IsDivisor (D k)) (pos : ∀ k p, 0 ≤ D k p) (anti : Antitone D) (h : ∀ᶠ p in almost P, Tendsto (D · p) atTop (𝓝 0))
    (m : Made IsPoly x) : Tendsto (fun k => deg (cl (D k) * x)) atTop (𝓝 0) := by
  obtain e | ⟨H, q, rfl⟩ := m.cases
  · simp [e]
  obtain ⟨F, f, z, mono, le, top⟩ := h H q
  refine tendsto_order.2 ⟨fun a l => .of_forall fun k => l.trans_le (m.nef.nonneg (div k) (pos k)), fun ε e => ?_⟩
  have div' (k) : IsDivisor fun p => max (D k p - ε / 2 * F k p) 0 := by fun_prop
  have := Meets.small div' (fun k l h p => by beta_reduce; gcongr; exacts [anti h p, mono h p]) (fun p => ?_) q
  · filter_upwards [this.eventually_lt_const (half_pos e)] with k l
    have := m.nef.mono (div k) ((div' k).add ((f k).const_mul (ε / 2))) fun p => by grind
    simp only [cl_add, cl_mul, add_mul, map_add, smul_mul_assoc, map_smul, smul_eq_mul] at this
    nlinarith [le k]
  by_cases t : Tendsto (D · p) atTop (𝓝 0)
  · exact squeeze_zero (by simp) (fun k => max_le (sub_le_self _ (mul_nonneg (by positivity) (z k p))) (pos k p)) t
  · exact tendsto_nhds_of_eventually_eq ((((top p t).const_mul_atTop (half_pos e)).eventually_ge_atTop (D 0 p)).mono fun k l =>
      max_eq_right (sub_nonpos.2 ((anti k.zero_le p).trans l)))

theorem almost_nonpos (h : ∀ H : Fin d → P → ℝ, (∀ i, IsPoly (H i)) → ∀ ε > 0, ∃ D, IsDivisor D ∧ (∀ p, 0 ≤ D p) ∧ (∀ p, u p ≤ D p) ∧
    deg (cl D * ∏ i, cl (H i)) ≤ ε) : ∀ᶠ p in almost P, u p ≤ 0 := by
  intro H q
  choose D div pos le small using fun j : ℕ => h H q (1 / 2 / 2 ^ j) (by positivity)
  refine ⟨fun k p => ∑ j ∈ .range k, D j p, fun k => .sum div, fun k p => Finset.sum_nonneg fun _ _ => pos ..,
    fun k l h p => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun j _ _ => pos j p, fun k => ?_, fun p m => ?_⟩
  · beta_reduce
    rw [← Finset.sum_fn, map_sum, Finset.sum_mul, map_sum]
    exact (Finset.sum_le_sum fun j _ => small j).trans (sum_le_hasSum (.range k) (fun _ _ => by positivity) (hasSum_geometric_two' 1))
  · exact tendsto_atTop_mono (fun k => by simpa using Finset.sum_le_sum (s := .range k) fun j _ => le j p)
      (tendsto_natCast_atTop_atTop.atTop_mul_const (not_le.1 m))

theorem deg_eq_zero (a : IsDivisor u) (pos : ∀ p, 0 ≤ u p) (h : ∀ᶠ p in almost P, u p = 0) (x) : deg (cl u * x) = 0 := by
  refine eq_zero_of_poly (deg ∘ₗ .mulLeft ℝ (cl u)) (fun x m => tendsto_const_nhds_iff.1 <|
    tendsto_deg (fun _ => a) (fun _ => pos) antitone_const (h.mono fun p e => by simp [e]) m) (fun x H n c => ?_) x
  obtain ⟨U, a⟩ := a
  obtain ⟨C, z, b⟩ := exists_bound_two n
  obtain ⟨M, zM, l⟩ := a.convex_add.isDivisor.le_weak
  obtain ⟨N, zN, l'⟩ := a.convex.isDivisor.le_weak
  refine ⟨C * M + C * N, fun ε e one K k near => ?_⟩
  replace near (p) : |H p - K p| ≤ ε * weak p := (near p).trans (by have := weak_pos p; gcongr; nlinarith)
  have div := c.isDivisor.sub k.isDivisor
  refine le_trans ?_ (((abs_sub _ _).trans (add_le_add (b e zM div a.convex_add near l) (b e zN div a.convex near l'))).trans_eq (by ring))
  simp [cl_add, add_mul, mul_add, mul_left_comm]

theorem Made.almost_nonneg (n : Nef x) (a : IsDivisor u) (h : ∀ᶠ p in almost P, 0 ≤ u p) : 0 ≤ deg (cl u * x) := by
  rw [cl_parts, sub_mul, map_sub, deg_eq_zero (a.neg.max .zero) (by simp) (by simpa), sub_zero]
  exact n.nonneg (a.max .zero) (by simp)

theorem Made.almost_mono (n : Nef x) (a : IsDivisor u) (b : IsDivisor v) (h : ∀ᶠ p in almost P, u p ≤ v p) : deg (cl u * x) ≤ deg (cl v * x) := by
  simpa [cl_sub, sub_mul] using n.almost_nonneg (b.sub a) (by simpa)

end
end FormsAsCovers.Graph
