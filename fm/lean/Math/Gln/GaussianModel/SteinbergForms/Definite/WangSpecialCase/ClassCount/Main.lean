import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.ClassCount.TwistedMatchingRelation

namespace SteinbergForms.Definite.Wang
open Minors Finset MeasureTheory
variable [Datum] {U : Wide} {e : LeafGroup → ℝ}

theorem Turns.exists_relation (Q : Turns U) (t : IsTest U e) (zero : ∫ u, e u = 0) : ∃ s : Q.ι → Slide, (∀ i, ∃ mem, (s i).h = Gd.mk ⟨Full.toAddr (Q.h i), mem⟩) ∧
    ∃ r > 0, ∃ c : Equiv.Perm (Fin r) → ℝ, Count.Acts (n ^ 2 * Module.finrank ℝ (Q.steinberg e) + 1) c ∧ Slide.Relates s e c := by
  classical
  obtain ⟨int, f, K, rank, bump, near, lim⟩ := t.isFinite
  have h : Count.Approx e f K := ⟨⟨rank, bump, squeeze_zero_norm (fun i => by
    simpa [integral_sub ((bump i).1.integrable_of_hasCompactSupport (bump i).2) int, zero] using
      norm_integral_le_integral_norm (μ := volume) fun u => f i u - e u) near, lim⟩, int, near⟩
  choose u eq using fun i => (Q.isTurn i).lift.some.exists_move
  obtain ⟨r, pos, rel⟩ := Twisted.exists_negligible Q h t.symm (fun i => (u i).fixes h t.continuous fun g => by rw [eq, ← map_inv, t.keeps _ (inv_mem (Q.mem i))]) eq
  obtain ⟨M, fits⟩ := (Filter.eventually_all.2 (eventually_fits m (J := (Fin r ⊕ Fin r) × Fin 2))).exists
  obtain ⟨c, acts, small⟩ := rel M fits
  have mem (i) : Full.toAddr (Q.h i) ∈ ExtendedGroup := eq i ▸ ⟨_, (u i).eq⟩
  refine ⟨fun i => ⟨Gd.mk ⟨_, mem i⟩, (u i).d, (u i).move, G.toGc_surjective.forall.2 fun g => ?_, _, (u i).mem, (u i).near⟩, fun i => ⟨_, rfl⟩, r, pos, c, acts,
    fun χ k link => Twisted.sum_eq_zero h pos fits link (Set.mem_of_eq_of_mem (funext₃ fun g v p => ?_) small)⟩
  · simp only [Twisted.Move.move_toGc, ← Gd.mk_toGt, ← Gd.mk_toGt', ← map_mul]
    exact congrArg _ (Subtype.ext (by simp [Twisted.val_shift, mul_assoc, eq]))
  refine sum_comm.trans (sum_congr rfl fun π _ => ?_)
  simp only [← mul_sum, theta_apply, Function.curry, Twisted.twisted, sum_mul, sum_comm (s := cosets), Fintype.prod_sum, Sum.elim_inl, Sum.elim_inr]

end SteinbergForms.Definite.Wang
