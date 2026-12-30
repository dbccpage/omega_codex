import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Bertini
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx.OneParameter
open Polynomial Filter Finset

theorem large_evalEval (F : Qbar[X][X]) : ∀ᶠ v in large, ∀ x z x' z' : Qbar, v.abs x ≤ 1 → v.abs z ≤ 1 → v.abs (x - x') < 1 →
    v.abs (z - z') < 1 → v.abs (F.evalEval x z) ≤ 1 ∧ v.abs (F.evalEval x z - F.evalEval x' z') < 1 := by
  have e (x z : Qbar) : MvPolynomial.aeval ![x, z] (Bivariate.equivMvPolynomial Qbar F) = F.evalEval x z := by
    have : (MvPolynomial.aeval (R := Qbar) ![x, z]).toRingHom.comp (Bivariate.equivMvPolynomial Qbar).toRingEquiv.toRingHom =
        evalEvalRingHom x z := by
      ext <;> simp
    exact RingHom.congr_fun this F
  filter_upwards [large_aeval (Bivariate.equivMvPolynomial Qbar F)] with v h x z x' z' a b c d
  simpa only [e] using h ![x, z] ![x', z'] (Fin.forall_fin_two.2 ⟨⟨a, c⟩, b, d⟩)

theorem exists_root_near (v : AbsoluteValue Qbar ℝ) {p : Qbar[X]} (mo : p.Monic) {a : Qbar} (h : v (p.eval a) < 1) :
    ∃ r ∈ p.roots, v (a - r) < 1 := by
  by_contra! n
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic mo, eval_multiset_prod] at h
  refine h.not_ge (Multiset.prod_induction (fun x => 1 ≤ v x) _ (fun x y a b => ?_) (by simp) ?_)
  · rw [map_mul]; exact one_le_mul_of_one_le_of_one_le a b
  · simpa only [Multiset.map_map, Multiset.forall_mem_map_iff, Function.comp, eval_sub, eval_X, eval_C] using n

def Branches (g : Qbar[X][X]) (t : Qbar) (m : ℕ) (B : Finset Qbar[X]) : Prop :=
  ∀ᶠ v in large, ∀ s a : Qbar, v.abs s ≤ 1 → v.abs a ≤ 1 → v.abs (s - t) < 1 → g.evalEval s a = 0 →
    ∃ P ∈ B, v.abs (a - P.eval s) ≤ v.abs (s - t) ^ m

theorem exists_branch {g : Qbar[X][X]} {t r : Qbar} (z : g.evalEval t r = 0) (sep : g.derivative.evalEval t r ≠ 0) (m : ℕ) :
    ∃ P : Qbar[X], ∀ᶠ v in large, ∀ s a : Qbar, v.abs s ≤ 1 → v.abs a ≤ 1 → v.abs (s - t) < 1 → v.abs (a - r) < 1 →
      g.evalEval s a = 0 → v.abs (a - P.eval s) ≤ v.abs (s - t) ^ (m + 1) := by
  obtain ⟨P, P0, E, hE⟩ := Bertini.exists_newton g (s := X - C t) (r := C r) (d := C (g.derivative.evalEval t r)⁻¹)
    (dvd_iff_isRoot.2 z) (dvd_iff_isRoot.2 (by
      rw [IsRoot.def, eval_sub, eval_mul, eval_one, eval_C]
      exact sub_eq_zero.2 (mul_inv_cancel₀ sep).symm)) m
  have P0 : P.eval t = r := by simpa [sub_eq_zero] using dvd_iff_isRoot.1 P0
  obtain ⟨W, hW⟩ := X_sub_C_dvd_sub_C_eval (p := g) (a := P)
  have W0 : g.derivative.evalEval t r = W.evalEval t r := by
    simpa [evalEval_C, P0] using congrArg (fun q => q.derivative.evalEval t r) hW
  refine ⟨P, ?_⟩
  filter_upwards [large_prime, large_evalEval W, large_evalEval (C E), large_abs_eq (W0 ▸ sep)] with v p x y u s a hs ha st ar z
  have one : 1 ≤ v.abs (W.evalEval s a) := not_lt.1 fun l => ((AlgebraicPrime.abs_lt_one_congr p (x s a t r hs ha st ar).2).1 l).ne u
  have le : v.abs (E.eval s) ≤ 1 := by simpa [evalEval_C] using (y s a t r hs ha st ar).1
  have e : v.abs (s - t) ^ (m + 1) * v.abs (E.eval s) = v.abs (a - P.eval s) * v.abs (W.evalEval s a) := by
    simpa [evalEval_C, hE, z] using congrArg (fun q => v.abs (q.evalEval s a)) hW
  exact (le_mul_of_one_le_right (v.abs.nonneg _) one).trans (e.symm.trans_le (mul_le_of_le_one_right (by positivity) le))

theorem exists_branches {g : Qbar[X][X]} (mo : g.Monic) {t : Qbar}
    (sep : ∀ r, g.evalEval t r = 0 → g.derivative.evalEval t r ≠ 0) (m : ℕ) : ∃ B, Branches g t (m + 1) B := by
  classical
  choose! P hP using fun r z => exists_branch z (sep r z) m
  have ev (r) : (g.map (evalRingHom t)).eval r = g.evalEval t r := by rw [eval_map, eval₂_evalRingHom]
  refine ⟨(g.map (evalRingHom t)).roots.toFinset.image P, ?_⟩
  filter_upwards [large_evalEval g, (g.map (evalRingHom t)).roots.toFinset.eventually_all.2 fun r h =>
    hP r ((ev r).symm.trans (isRoot_of_mem_roots (Multiset.mem_toFinset.1 h)))] with v x y s a hs ha st z
  obtain ⟨r, h, n⟩ := exists_root_near v.abs (mo.map (evalRingHom t)) (a := a)
    (by simpa [z, ev] using (x s a t a hs ha st (by simp)).2)
  exact ⟨P r, mem_image_of_mem _ (Multiset.mem_toFinset.2 h), y r (Multiset.mem_toFinset.2 h) s a hs ha st n z⟩

theorem exists_branches_prod {G : Finset Qbar[X][X]} (h : ∀ g ∈ G, g.Monic ∧ Irreducible g) :
    ∃ t : ℤ, ∀ m, ∃ B, Branches (∏ g ∈ G, g) t (m + 1) B := by
  classical
  choose! c c0 hc using fun g m => Bertini.exists_simple (k := Qbar) (h g m).1 (h g m).2
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (∏ g ∈ G, c g).eval (t : Qbar) ≠ 0 := by
    by_contra! n
    exact prod_ne_zero_iff.2 c0 (eq_zero_of_infinite_isRoot _
      ((Set.infinite_range_of_injective Int.cast_injective).mono (Set.range_subset_iff.2 n)))
  rw [eval_prod, prod_ne_zero_iff] at ht
  refine ⟨t, fun m => ?_⟩
  choose! B hB using fun g k => exists_branches (h g k).1 (t := t)
    (by simpa only [eval₂_evalRingHom] using hc g k (evalRingHom t) (ht g k)) m
  refine ⟨G.biUnion B, ?_⟩
  filter_upwards [G.eventually_all.2 hB] with v x s a hs ha st z
  rw [evalEval_prod, prod_eq_zero_iff] at z
  obtain ⟨g, k, z⟩ := z
  obtain ⟨P, l, n⟩ := x g k s a hs ha st z
  exact ⟨P, mem_biUnion.2 ⟨g, k, l⟩, n⟩

end ShtukaTheory.Abelian.Reference.Approx.OneParameter
