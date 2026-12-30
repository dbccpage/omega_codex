import Gln.GaussianModel.TensorProducts.LocalCalculus.LabelTransfer

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit Finset Theory Values

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι : Type} {R ε : ι → ℝ} {W B : ι → P → ℝ} {X : ι → Loc P} {G : ι → Set P} {y y' : ι → Cls P}

theorem Values.le_of_supp (h : Supp R B y) (z : ∀ i, 0 ≤ ε i) (u : Under R B fun i p => ε i * majorant p) :
    ∃ Q δ : ι → ℝ, Bounded R Q ∧ Negligible R δ ∧ ∀ i, Pos.ConvexProductsLe (y i) (Q i * ε i + δ i) := by
  induction h with
  | negl h => obtain ⟨δ, d, l⟩ := h.exists_le; exact ⟨0, δ, .const 0, d, by simpa⟩
  | cl a v =>
    obtain ⟨Q, δ, q, d, l⟩ := v.trans u
    refine ⟨_, _, (Bounded.const (Pos.top P)).mul q, (Bounded.const (Pos.top P)).mul_negligible d,
      fun i => (Pos.le_cl (ε := Q i * ε i + δ i) (a.divisor i) fun p => (l i p).trans_eq ?_).mono (by linarith)⟩
    rw [abs_of_nonneg (mul_nonneg (z i) (majorant_pos p).le)]; ring
  | add _ _ a b =>
    obtain ⟨⟨Q, δ, q, d, l⟩, Q', δ', q', d', l'⟩ := And.intro (a z u) (b z u)
    exact ⟨_, _, q.add q', d.add d', fun i => ((l i).add (l' i)).mono (by linarith)⟩
  | mul _ b a =>
    obtain ⟨⟨Q, δ, q, d, l⟩, M, m, k⟩ := And.intro (a z u) b.exists_le
    exact ⟨_, _, q.mul m, d.mul_bounded m, fun i => (k i (l i)).mono (by linarith)⟩
  | sum_finset b _ a =>
    obtain ⟨Q, δ, q, d, l⟩ := a (fun x => z x.1) (u.comp Sigma.fst)
    obtain ⟨⟨M, m, -, q⟩, η, e, -, d⟩ := And.intro (q.exists_uniform Sigma.fst) (d.exists_uniform Sigma.fst)
    exact ⟨_, _, b.mul m, b.mul_negligible e, fun i => (Pos.ConvexProductsLe.sum (b := M i * ε i + η i) fun a k => (l ⟨i, a, k⟩).mono
      (add_le_add (mul_le_mul_of_nonneg_right (le_of_abs_le (q _)) (z i)) (le_of_abs_le (d _)))).mono (by linarith)⟩

theorem Evals.deg_le (h : Evals R G B X W y) (o : Over R G B) (k : Bdd R y') (z : ∀ i, 0 ≤ ε i) (l : ∀ i, ∀ p ∈ G i, |W i p| ≤ ε i * majorant p) :
    ∃ Q δ : ι → ℝ, Bounded R Q ∧ Negligible R δ ∧ ∀ i, ‖deg (y i * y' i)‖ ≤ Q i * ε i + δ i := by
  obtain ⟨V, v, m⟩ := h.exists_part
  obtain ⟨Y, t, e⟩ := h.exists_agreesAtSmallHeights_and_err v m
  obtain ⟨⟨Q, δ, q, d, l⟩, η, small, pos, off⟩ := And.intro (m.trans (Below.refl.of_le l)) (NegligibleOn.exists_pos (v.under.isOver o))
  obtain ⟨Q, δ, q, d, l⟩ := le_of_supp (((Supp.negl (e.negligible_of_error_of_over o)).add (supp_ev t.solid v.normed .refl)).mul k) z ⟨_, _, q.abs, d.abs.add small, fun i p => by
    have := majorant_pos p
    by_cases g : p ∈ G i
    · refine (l i p g).trans ?_; gcongr; exacts [le_abs_self _, by linarith [le_abs_self (δ i), pos i]]
    exact (off i p g).trans (le_add_of_nonneg_of_le (by positivity) (by gcongr; simp))⟩
  exact ⟨Q, δ, q, d, fun i => by simpa using (l i).deg⟩

end GaussianTensorProducts
