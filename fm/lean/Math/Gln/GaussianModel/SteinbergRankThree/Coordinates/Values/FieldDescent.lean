import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Approximation

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half Set

variable [Datum] {σ : Scale} {K L : Lin} [Tensor K] [Complete K] [IsRich K] [Tensor L] [Complete L] [IsRich L] {J : Type*} {F : J → Type}
  [∀ x, NontriviallyNormedField (F x)] [∀ x, NormedAlgebra ℚ_[ℓ] (F x)] [∀ x, IsUltrametricDist (F x)]

theorem countsLike_of_portions {F J : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] [Fintype J] (𝒜 : Adic σ F K)
    {z : Fin 3 → F} (hz : LinearIndependent ℚ_[ℓ] z) {w ε : ℝ} (hw : 0 < w) (E : (Addr → ℝ) → K.Sub Unit) (f : (Addr → ℝ) → Addr → ℝ) {A : J → Addr → ℝ}
    (a : ∀ k, IsThickness (A k)) {β} (b : IsThickness β) (le : E β ≤ E 0) {Y : J → K.Sub Unit} {T : Set Site} (y : ∀ k, On T (Y k))
    (h : ∀ M : Set (Mark F K), IsProblem M → (∀ μ ∈ M, μ.shift = 0 ∧ On T μ.sub) →
      |w ^ 3 * rk (E 0 ⊓ ⨅ μ ∈ M, E μ.thick ⊔ μ.sub) / rk (E 0) - count 𝒜 z w ((fun μ => ⟨0, f μ.thick, μ.sub⟩) '' M)| ≤ ε / 2) :
    CountsLike 𝒜 z w (fun k => ⟨0, f (A k), Y k⟩) (f β) T (E β) (E 0) (fun k => E (A k)) ε := by
  have top := h ∅ .empty (by simp)
  rw [iInf_emptyset, inf_top_eq, image_empty, count_empty 𝒜 hz hw] at top
  have diff {r c : ℝ} (l : |w ^ 3 * r / rk (E 0) - c| ≤ ε / 2) : |w ^ 3 / rk (E 0) * (rk (E 0) - r) - (w ^ 3 - c)| ≤ ε := by
    convert (abs_sub _ _).trans (add_le_add top l) using 1; congr 1; all_goals ring
  refine ⟨_, diff ?_, fun Z o => diff ?_⟩
  · simpa [le] using h {⟨0, β, ⊥⟩} ⟨by simp, by simpa⟩ (by simp)
  have := h (insert ⟨0, β, Z⟩ (range fun k => ⟨0, A k, Y k⟩)) (.insert (.range a) b) (by simp [o, y])
  rwa [iInf_insert, iInf_range, image_insert_eq, ← range_comp, inf_comm (_ ⊔ _), ← inf_assoc] at this

theorem Pattern.exists_descent (p : Pattern L) (j : J → SitedFieldEmbedding L K) (𝒜 : ∀ x, Adic σ (F x) K) {z : ∀ x, Fin 3 → F x}
    (hz : ∀ x, LinearIndependent ℚ_[ℓ] (z x)) (g : J → Addrˣ) (s : J → ℝ)
    (h : ∀ w > 0, ∀ ε > 0, ∀ T : Set Site, T.Countable → ∃ (S : Set Site) (E : (Addr → ℝ) → L.Sub Unit), S.Countable ∧ Disjoint S T ∧
      (∀ A, IsThickness A → On S (E A) ∧ E A ≤ E 0) ∧ ∀ x (M : Set (Mark (F x) K)), IsProblem M → (∀ μ ∈ M, μ.shift = 0 ∧ On Sᶜ μ.sub) →
        |w ^ 3 * rk (j x (E 0) ⊓ ⨅ μ ∈ M, j x (E μ.thick) ⊔ μ.sub) / rk (E 0) -
          count (𝒜 x) (z x) w ((fun μ => ⟨0, fun u => Real.exp (s x) * μ.thick (u * g x), μ.sub⟩) '' M)| ≤ ε) :
    ∃ X : L.Sub Unit, ∀ x, j x X = (((p.map (j x)).pull (g x) 0).scale 0 (s x)).valueOver (𝒜 x) (z x) 0 := by
  obtain e | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty J; exact ⟨⊥, isEmptyElim⟩
  let q x := ((p.map (j x)).pull (g x) 0).scale 0 (s x)
  let tw x (A : Addr → ℝ) u := Real.exp (s x) * A (u * g x)
  choose B hB using fun x => exists_hasBoundedDistortion (hz x)
  obtain ⟨T, cT, t⟩ := p.exists_on
  have t' x : (q x).In (On T) := ((t.map (j x) fun _ => (j x).on).pull ..).scale ..
  have near (n : ℕ) (β) (ε : ℝ) : ∃ X : L.Sub Unit, n ≠ 0 → IsThickness β → 0 < ε → ∀ x, (q x).IsThin (B x) (1 / n) (tw x β) → ε < mass (tw x β) →
      dist (j x X) ((q x).valueOver (𝒜 x) (z x) 0) ≤ 4 / n + 9 * ε / mass (tw x β) := by
    by_cases good : n ≠ 0 ∧ IsThickness β ∧ 0 < ε ∧ ∃ x, (q x).IsThin (B x) (1 / n) (tw x β) ∧ ε < mass (tw x β)
    swap; exact ⟨⊥, fun a b c x d e => (good ⟨a, b, c, x, d, e⟩).elim⟩
    obtain ⟨n0, b, e, y, thin, small⟩ := good
    have : NeZero n := ⟨n0⟩
    let τ (k : Fin n) : ℝ := (k + 1) / n
    choose S E cS d on like using fun k => h _ (p.degreeAt_pos (τ k)) _ (half_pos e) T cT
    have like x k : CountsLike (𝒜 x) (z x) ((q x).degreeAt (τ k)) (fun a : Fin p.n => ⟨0, (q x).thickAt (τ k) a, j x (p.sub a)⟩) (tw x β) T
        (j x (E k β)) (j x (E k 0)) (fun a => j x (E k (p.thickAt (τ k) a))) ε := by
      have a : (q x).degreeAt (τ k) = p.degreeAt (τ k) := by simp [q]
      have c (a : Fin p.n) : (q x).thickAt (τ k) a = tw x (p.thickAt (τ k) a) :=
        funext fun u => (mul_assoc ..).trans (congrArg (_ * p.thickAt _ a ·) (add_zero _))
      simp only [a, c]
      exact countsLike_of_portions (𝒜 x) (hz x) (p.degreeAt_pos _) (fun A => j x (E k A)) (tw x) (p.isThickness_thickAt _) b (by simpa using (on k β b).2)
        (t' x).sub fun M m o => by simpa using like k x M m fun μ i => ⟨(o μ i).1, On.mono (o μ i).2 (d k).subset_compl_left⟩
    choose c new using fun k => exists_cancel ((on k β b).2.lt_of_ne fun e => (like y k).ne thin.probe (hB y) (thin.le_degreeAt _) small (by rw [e]))
      (cS k) (on k β b).1 (on k 0 .zero).1 cT
    refine ⟨(p.slots n).mix fun k => solJets (c k) (fun a => E k (p.thickAt (τ k) a)) p.sub, fun _ _ _ x thin _ => ?_⟩
    simp only [Pattern.map_mix, map_solJets]
    exact thin.dist_mix_of_counts (𝒜 x) (hB x) (t' x) (fun k => (c k).map (j x)) (fun k => by simp [d k, new k])
      (fun k a => (j x).on (on k _ (p.isThickness_thickAt _ a)).1) (like x)
  choose X near using near
  let l := (atTop : Filter ℕ).curry (thinThicknessFilter.curry (𝓝[>] (0 : ℝ)))
  have : l.NeBot := ⟨fun e => by simpa only [l, eventually_curry_iff, eventually_const] using eventually_false_iff_eq_bot.2 e⟩
  have lim x : Tendsto (fun i => j x (X i.1 i.2.1 i.2.2)) l (𝓝 ((q x).valueOver (𝒜 x) (z x) 0)) := by
    refine Metric.tendsto_nhds.2 fun δ e => eventually_curry_iff.2 ?_
    filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually_lt_const e] with n n0 l
    refine eventually_curry_iff.2 ?_
    filter_upwards [eventually_isBoundedThickness, (tendsto_thinThicknessFilter (g x) (Real.exp_pos (s x))).eventually
      ((q x).eventually_isThin (B x) (ε := 1 / n) (by positivity))] with β b thin
    have c : Continuous fun ε : ℝ => 4 / n + 9 * ε / mass (tw x β) := by fun_prop
    filter_upwards [Ioo_mem_nhdsGT thin.mass_pos, nhdsWithin_le_nhds ((c.tendsto 0).eventually_lt_const (u := δ) (by simpa))] with ε e l
    exact (near n β ε n0.ne' b.1 e.1 x thin e.2).trans_lt l
  have iso x : Isometry fun X : L.Sub Unit => j x X := .of_dist_eq (by simp)
  obtain ⟨Y, e⟩ := (iso x₀).isClosedEmbedding.isClosed_range.mem_of_tendsto (lim x₀) (.of_forall fun _ => mem_range_self _)
  have := (iso x₀).isEmbedding.tendsto_nhds_iff.2 (e ▸ lim x₀)
  exact ⟨Y, fun x => tendsto_nhds_unique (((iso x).continuous.tendsto Y).comp this) (lim x)⟩

end SteinbergRankThree.Coordinates
