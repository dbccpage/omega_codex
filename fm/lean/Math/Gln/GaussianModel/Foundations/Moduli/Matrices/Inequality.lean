import Gln.GaussianModel.Foundations.Moduli.Matrices.KempfNessBalancing
import Gln.GaussianModel.Foundations.Moduli.Matrices.Plane

noncomputable section
namespace GaussianFoundations.Moduli.Matrices
open Module RealInnerProductSpace Finset Filter Topology
variable {α : Type} {N : ℕ}

def dot (r : α → α → ℝ) (w : Fin N → ℝ) (y z : Fin N → α) : ℝ := ∑ k, ∑ l, w k * (w l * r (y k) (z l))

def sqDist (r : α → α → ℝ) (w : Fin N → ℝ) (y z : Fin N → α) : ℝ := dot r w y y - 2 * dot r w y z + dot r w z z

def slack {F : Type} [Field F] [Fintype F] [DecidableEq F] (r : α → α → ℝ) (w : Fin N → ℝ) (y : F × F → Fin N → α)
    (z : Fˣ × F → Fin N → α) (d : F) : ℝ :=
  ∑ j, sqDist r w (y (point 0 j)) (z j.1) - (1 - lam F) / 2 * ∑ j, sqDist r w (y (point d j)) (z j.1)

def dims {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ := finrank K ↥(A ⊓ B)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_graded {c : ℕ → Submodule ℝ E} {n} (anti : Antitone c) (top : c 0 = ⊤) (bot : c n = ⊥) :
    ∃ gr : Submodule ℝ E → (E ≃ₗ[ℝ] E) → HilbertSchmidtOperators E, (∀ Z, projectionForForm Z - gr Z ∈ gradients E) ∧ (∀ j Z g, ⟪projectionForForm (c j) g, gr Z g⟫ = dims (c j) Z) ∧
      ∀ Z Z' g, Z ≤ Z' → ⟪gr Z' g, gr Z g⟫ = finrank ℝ Z := by
  let L (Z k) := Z ⊓ c k ⊔ c (k + 1)
  let gr (Z) := ∑ k ∈ range n, (projectionForForm (L Z k) - projectionForForm (c (k + 1)))
  have le (Z k) : L Z k ≤ c k := sup_le inf_le_right (anti k.le_succ)
  have inf (Z k) : Z ⊓ c k ⊓ c (k + 1) = Z ⊓ c (k + 1) := by rw [inf_assoc, inf_eq_right.2 (anti k.le_succ)]
  have key {X Z} (h : ∀ k, L Z k ≤ X ∨ X ≤ c (k + 1)) (g) : ⟪projectionForForm X g, gr Z g⟫ = dims X Z := by
    have (k : ℕ) : ⟪projectionForForm X g, projectionForForm (L Z k) g⟫ - ⟪projectionForForm X g, projectionForForm (c (k + 1)) g⟫ = dims X (Z ⊓ c k) - dims X (Z ⊓ c (k + 1)) := by
      obtain h | h := h k
      · have ⟨h₁, h₂⟩ := sup_le_iff.1 h
        rw [inner_projectionAt (.inr h), inner_projectionAt (.inr h₂), dims, dims, inf_eq_right.2 h, inf_eq_right.2 h₁, inf_eq_right.2 h₂,
          inf_eq_right.2 (inf_le_of_right_le h₂), sub_eq_sub_iff_add_eq_add, ← inf]
        exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq ..
      · have (Y) (l : X ≤ Y) : X ⊓ (Z ⊓ Y) = X ⊓ Z := by rw [← inf_assoc]; exact inf_eq_left.2 (inf_le_of_left_le l)
        rw [inner_projectionAt (.inl h), inner_projectionAt (.inl (le_sup_of_le_right h)), inf_eq_left.2 h, inf_eq_left.2 (le_sup_of_le_right h), dims, dims,
          this _ h, this _ (h.trans (anti k.le_succ)), sub_self, sub_self]
    simp only [gr, Finset.sum_apply, Pi.sub_apply, inner_sum, inner_sub_right, this]
    rw [sum_range_sub' fun k => dims X (Z ⊓ c k), top, bot, inf_top_eq, inf_bot_eq]; simp [dims]
  have step (j Z) := key (X := c j) (Z := Z) fun k => (le_or_gt j k).imp (fun h => (le ..).trans (anti h)) fun h => anti h
  refine ⟨gr, fun Z => ?_, step, fun Z Z' g l => ?_⟩
  · convert Submodule.sum_mem _ fun k (_ : k ∈ range n) => defect_mem (Z ⊓ c k) (c (k + 1)) using 1
    have := sum_range_sub' (fun k => projectionForForm (Z ⊓ c k)) n
    simp only [top, bot, inf_top_eq, inf_bot_eq, projectionAt_bot, sub_zero] at this
    rw [← this, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by rw [inf]; simp only [L]; abel
  · have (j : ℕ) : ⟪projectionForForm (L Z' j) g, gr Z g⟫ = dims (c j) Z := by
      rw [key, dims, dims, le_antisymm (inf_le_inf_right Z (le Z' j)) fun x h => ⟨Submodule.mem_sup_left ⟨l h.2, h.1⟩, h.2⟩]
      intro k; obtain h | rfl | h := lt_trichotomy j k
      exacts [.inl (le_sup_of_le_right ((le ..).trans (anti h))), .inl (by simp only [L]; gcongr), .inr ((le ..).trans (anti h))]
    conv_lhs => arg 2; simp only [gr, Finset.sum_apply, Pi.sub_apply]
    simp only [sum_inner, inner_sub_left, this, step]
    rw [sum_range_sub' fun k => dims (c k) Z, top, bot, dims, top_inf_eq]; simp [dims]

theorem inner_sums {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (w : Fin N → ℝ) (y z : Fin N → H) :
    ⟪∑ k, w k • y k, ∑ k, w k • z k⟫ = ∑ k, ∑ l, w k * (w l * ⟪y k, z l⟫) := by
  simp only [sum_inner, real_inner_smul_left]; simp only [inner_sum, real_inner_smul_right, mul_sum]

def matrixOf (w : Fin N → ℝ) (y : Fin N → Submodule ℝ E) (g : E ≃ₗ[ℝ] E) : HilbertSchmidtOperators E := ∑ k, w k • projectionForForm (y k) g

variable {w : Fin N → ℝ} {y z : Fin N → Submodule ℝ E}

theorem norm_matrixOf (h : Antitone y) (g) : ‖matrixOf w y g‖ ^ 2 = dot dims w y y := by
  rw [← real_inner_self_eq_norm_sq, matrixOf, inner_sums, dot]
  congr! 4 with k _ l; exact inner_projectionAt ((le_total l k).imp (h ·) (h ·)) g

theorem dot_le_inner (h : ∀ k, 0 ≤ w k) (g) : dot dims w y z ≤ ⟪matrixOf w y g, matrixOf w z g⟫ := by
  rw [matrixOf, matrixOf, inner_sums, dot]
  gcongr; exacts [h _, h _, finrank_inf_le_inner_projectionAt ..]

theorem exists_sum (h : ∀ k, 0 ≤ w k) (hy : Antitone y) (hz : Antitone z) : ∃ W, matrixOf w y + matrixOf w z - W ∈ gradients E ∧
    ∀ g, ‖W g‖ ^ 2 = dot dims w y y + 2 * dot dims w y z + dot dims w z z := by
  let c : ℕ → Submodule ℝ E | 0 => ⊤ | k + 1 => if h : k < N then y ⟨k, h⟩ else ⊥
  have anti : Antitone c := antitone_nat_of_succ_le fun
    | 0 => le_top
    | k + 1 => by simp only [c]; split_ifs <;> first | omega | exact bot_le | exact hy (by simp)
  obtain ⟨gr, m, e, e'⟩ := exists_graded (n := N + 1) anti rfl (by simp [c])
  refine ⟨fun g => matrixOf w y g + ∑ k, w k • gr (z k) g, ?_, fun g => ?_⟩
  · convert Submodule.sum_mem _ fun k (_ : k ∈ univ) => (gradients E).smul_mem (h k) (m (z k)) using 1
    ext1; simp [matrixOf, smul_sub]
  · rw [norm_add_sq_real, norm_matrixOf hy, ← real_inner_self_eq_norm_sq, matrixOf, inner_sums, inner_sums]
    have h₁ (k l) : ⟪projectionForForm (y k) g, gr (z l) g⟫ = dims (y k) (z l) := by simpa [c] using e (k + 1) (z l) g
    have h₂ (k l) : ⟪gr (z k) g, gr (z l) g⟫ = dims (z k) (z l) := by
      obtain o | o := le_total k l
      · rw [e' _ _ g (hz o), dims, inf_eq_right.2 (hz o)]
      · rw [real_inner_comm, e' _ _ g (hz o), dims, inf_eq_left.2 (hz o)]
    simp only [h₁, h₂, dot]

theorem slack_nonneg {F : Type} [Field F] [Fintype F] [DecidableEq F] {y : F × F → Fin N → Submodule ℝ E} {z : Fˣ × F → Fin N → Submodule ℝ E}
    (h : ∀ k, 0 ≤ w k) (hy : ∀ x, Antitone (y x)) (hz : ∀ l, Antitone (z l)) (d : F) : 0 ≤ slack dims w y z d := by
  choose W m n using fun j => exists_sum h (hy (point d j)) (hz j.1)
  obtain ⟨c, hc, p⟩ : ∃ c : ℝ, Fintype.card ((Fˣ × F) × F) = c ∧ 0 < c := ⟨_, rfl, by positivity⟩
  have same {M : Type} [AddCommMonoid M] (f : F × F → M) : ∑ j, f (point d j) = ∑ j, f (point 0 j) := by simp only [sum_point]
  have l := sub_nonneg.2 (lam_le_one (F := F))
  let f (ε : ℝ) := lam F * (∑ j, dot dims w (y (point 0 j)) (y (point 0 j)) + ∑ j : _ × F, dot dims w (z j.1) (z j.1)) +
    (1 - lam F) / 2 * ((√(c * ∑ j, ‖W j 1‖ ^ 2) + ε) ^ 2 / c)
  have key (ε) (e : 0 < ε) : 2 * ∑ j, dot dims w (y (point 0 j)) (z j.1) ≤ f ε := by
    obtain ⟨g, s⟩ := exists_small (Submodule.sum_mem _ fun j (_ : j ∈ univ) => m j) e
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.add_apply] at s
    rw [sum_sub_distrib, sum_add_distrib, same fun x => matrixOf w (y x) g] at s
    have b : ‖∑ j, W j g‖ ≤ √(c * ∑ j, ‖W j 1‖ ^ 2) :=
      (norm_sum_le ..).trans (Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans (by simp only [card_univ, hc, n, le_rfl])))
    grw [dot_le_inner h g, poincare (fun x => matrixOf w (y x) g) fun l => matrixOf w (z l) g]
    simp only [norm_matrixOf (hy _), norm_matrixOf (hz _), hc, f]
    gcongr; exact (norm_le_insert' ..).trans (add_le_add b s.le)
  have : _ ≤ f 0 := ge_of_tendsto (x := 𝓝[>] 0) (by fun_prop : Continuous f).continuousWithinAt (eventually_nhdsWithin_of_forall key)
  simp only [f] at this
  rw [add_zero, Real.sq_sqrt (by positivity), mul_div_cancel_left₀ _ p.ne'] at this
  simp only [n, slack, sqDist, sum_add_distrib, sum_sub_distrib, ← mul_sum, same fun x => dot dims w (y x) (y x)] at this ⊢
  linarith

end GaussianFoundations.Moduli.Matrices
