import Gln.GaussianModel.Foundations.CompactLieGroups.LieAlgebra

namespace GaussianFoundations.Lie
open Set Module Submodule
open scoped RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G]

private theorem skew (X Y Z : Alg G) : ⟪Y, ⁅X, Z⁆⟫ = -⟪⁅X, Y⁆, Z⟫ := by rw [← inner_lie, ← inner_neg_left, lie_skew]

theorem exists_slowest (X : Alg G) {W : Submodule ℝ (Alg G)} (n : W ≠ ⊥) (h : ∀ w ∈ W, ⁅X, w⁆ ∈ W) (i : ∀ w ∈ W, ⁅X, w⁆ = 0 → w = 0) :
    ∃ r > (0 : ℝ), ∃ Y ∈ W, ∃ Z ∈ W, Y ≠ 0 ∧ Z ≠ 0 ∧ ⁅X, Y⁆ = r • Z ∧ ⁅X, Z⁆ = -r • Y ∧
      ∀ s : ℝ, s ^ 2 < r ^ 2 → ∀ u ∈ W, ⁅X, ⁅X, u⁆⁆ = -s ^ 2 • u → u = 0 := by
  have := nontrivial_iff_ne_bot.2 n
  let A : End ℝ W := (LieAlgebra.ad ℝ _ X).restrict h
  have sym : (A * A).IsSymmetric := fun a b => show ⟪⁅X, ⁅X, a.1⁆⁆, b.1⟫ = ⟪a.1, ⁅X, ⁅X, b.1⁆⁆⟫ by rw [skew, skew, neg_neg]
  obtain ⟨c, e, max⟩ := exists_max_image _ id (A * A).finite_hasEigenvalue ⟨_, sym.hasEigenvalue_iInf_of_finiteDimensional⟩
  obtain ⟨⟨Y, m⟩, e, n⟩ := End.HasEigenvalue.exists_hasEigenvector e
  replace e : ⁅X, ⁅X, Y⁆⁆ = c • Y := congr($(End.mem_eigenspace_iff.1 e).1)
  replace n : Y ≠ 0 := by simpa using n
  have z := mt (i Y m) n
  have neg : c < 0 := by
    have := skew X Y ⁅X, Y⁆
    rw [e, real_inner_smul_right] at this
    nlinarith [real_inner_self_pos.2 n, real_inner_self_pos.2 z]
  obtain ⟨r, p, rfl⟩ : ∃ r > 0, c = -r ^ 2 := ⟨√(-c), by simpa, by simp [neg.le]⟩
  refine ⟨r, p, Y, m, r⁻¹ • ⁅X, Y⁆, W.smul_mem _ (h Y m), n, smul_ne_zero (by positivity) z, by simp [p.ne'], ?_,
    fun s l u m e => by_contra fun n => l.not_ge (neg_le_neg_iff.1 (max _ ?_))⟩
  · rw [lie_smul, e, smul_smul]; congr 1; field_simp
  · exact End.hasEigenvalue_of_hasEigenvector (x := ⟨u, m⟩) ⟨End.mem_eigenspace_iff.2 (Subtype.ext e), by simpa⟩

theorem finrank_eq_three (h : ∀ X Y : Alg G, ⁅X, Y⁆ = 0 → X ≠ 0 → ∃ c : ℝ, Y = c • X) {X U : Alg G} (n : ⁅X, U⁆ ≠ 0) : finrank ℝ (Alg G) = 3 := by
  have nX : X ≠ 0 := fun e => n (by simp [e])
  have perp (w) : ⁅X, w⁆ ∈ (ℝ ∙ X)ᗮ := by simp [mem_orthogonal_singleton_iff_inner_right, skew]
  have inj (w) (m : w ∈ (ℝ ∙ X)ᗮ) (e : ⁅X, w⁆ = 0) : w = 0 :=
    inner_self_eq_zero.1 (m w (mem_span_singleton.2 ((h X w e nX).imp fun _ => .symm)))
  obtain ⟨r, pr, Y, mY, Z, mZ, nY, nZ, xy, xz, least⟩ := exists_slowest X ((Submodule.ne_bot_iff _).2 ⟨_, perp U, n⟩) (fun w _ => perp w) inj
  obtain ⟨k, yz⟩ := h X ⁅Y, Z⁆ (by rw [leibniz_lie, xy, xz]; simp) nX
  have pk : 0 < k := by
    have := inner_lie X Y Z
    rw [xy, yz, real_inner_smul_right, real_inner_smul_left] at this
    exact pos_of_mul_pos_left (this ▸ mul_pos pr (real_inner_self_pos.2 nZ)) real_inner_self_nonneg
  let W := (span ℝ (range ![X, Y, Z]))ᗮ
  suffices W = ⊥ by
    rw [mem_orthogonal_singleton_iff_inner_right] at mY mZ
    have o : ⟪Z, Y⟫ = 0 := by simpa [xy, real_inner_smul_left, pr.ne'] using inner_lie X Y Y
    refine finrank_eq_card_basis (.mk (linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) fun i j n => ?_) (orthogonal_eq_bot_iff.1 this).ge)
    · fin_cases i <;> assumption
    · fin_cases i <;> fin_cases j <;> first | exact (n rfl).elim | simp [mY, mZ, o, real_inner_comm X, real_inner_comm Z Y]
  have mem (w) : w ∈ W ↔ ⟪X, w⟫ = 0 ∧ ⟪Y, w⟫ = 0 ∧ ⟪Z, w⟫ = 0 := by
    simp only [W, span_range_eq_iSup, ← iInf_orthogonal]; simp [Fin.forall_fin_succ, mem_orthogonal_singleton_iff_inner_right]
  have inv {w} (m : w ∈ W) : ⁅X, w⁆ ∈ W ∧ ⁅Y, w⁆ ∈ W ∧ ⁅Z, w⁆ ∈ W := by
    simp only [mem, skew, ← lie_skew Y X, ← lie_skew Z X, ← lie_skew Z Y, xy, xz, yz] at m ⊢
    simp [real_inner_smul_left, m]
  have le : W ≤ (ℝ ∙ X)ᗮ := fun w m => mem_orthogonal_singleton_iff_inner_right.2 ((mem w).1 m).1
  by_contra n
  obtain ⟨s, ps, v, mv, w, mw, nv, nw, xv, xw, low⟩ := exists_slowest X n (fun _ m => (inv m).1) fun w m => inj w (le m)
  have : r ≤ s := not_lt.1 fun l => nv (least s (by gcongr) v (le mv) (by rw [xv, lie_smul, xw]; module))
  replace low := low (s - r) (by nlinarith)
  have a := low _ (add_mem (inv mv).2.1 (inv mw).2.2) <| by
    simp only [lie_add, lie_smul, smul_lie, leibniz_lie X Y, leibniz_lie X Z, xy, xz, xv, xw]; module
  have b := low _ (sub_mem (inv mw).2.1 (inv mv).2.2) <| by
    simp only [lie_add, lie_sub, lie_smul, smul_lie, leibniz_lie X Y, leibniz_lie X Z, xy, xz, xv, xw]; module
  have := congr(⟪w, $(lie_lie Y Z v)⟫)
  rw [yz, smul_lie, xv, inner_sub_right, skew Y, skew Z w, sub_eq_zero.1 b, eq_neg_of_add_eq_zero_left a, inner_neg_right,
    real_inner_smul_right, real_inner_smul_right] at this
  linarith [mul_pos pk (mul_pos ps (real_inner_self_pos.2 nw)), real_inner_self_nonneg (x := ⁅Z, v⁆), real_inner_self_nonneg (x := ⁅Z, w⁆)]

end GaussianFoundations.Lie
