import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.ConverseHypotheses
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.RiemannZerosAndPoles
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Statement

namespace SteinbergRankThree.Full.Motivic

open Complex Filter AutomorphicGLn.Statement AutomorphicGLn.Converse.Automorphy AutomorphicGLn.Converse.Rational SteinbergRankThree.Full.Input SteinbergRankThree.Full.Statement
open Automorphic (IsChar)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] (W : Motivic G)
  {Q : RationalCuspForms} {F : AllForms} {d : ℕ} {f : G → ℂ}

theorem exists_sum (K : AllSatisfyClassicalTheorems Q F) (h : IsChar d f) : ∃ l : Multiset Q.Form, (l.map Q.rank).sum = d ∧
    ∀ᶠ p : ℕ in atTop, p.Prime → (∀ z ∈ Q.params l p, ‖z‖ = 1) ∧ ∀ j : ℕ, f (W.frob p ^ j) = ((Q.params l p).map (· ^ j)).sum := by
  obtain rfl | _ := eq_zero_or_neZero d
  · exact ⟨0, rfl, .of_forall fun p _ => by simpa using fun j : ℕ => h.norm_le (W.frob p ^ j)⟩
  choose t card unit e using fun p => exists_roots h (W.frob p)
  obtain ⟨N, a⟩ := eventually_atTop.1 (agree W h)
  obtain ⟨l, rank, eq⟩ := AutomorphicGLn.converseTheorems.2 Q F K d (.range N) t (fun p _ _ => ⟨card p, unit p⟩) fun k _ _ _ =>
    isNice W (K.2 k).1.1.some h (fun p hp n j pos => (a p (by simpa using n) hp j pos).trans (e p j)) fun p j =>
      (norm_powerSum_le (fun z m => (unit p z m).le) j).trans (by simp [card])
  exact ⟨l, rank, (eventually_ge_atTop N).mono fun p le hp => (eq p hp (by simpa)).1 ▸ ⟨unit p, e p⟩⟩

theorem exists_forms (K : AllSatisfyClassicalTheorems Q F) (h : IsChar d f) : ∃ l : Multiset Q.Form, (l.map Q.rank).sum = d ∧
    (∀ᶠ p : ℕ in atTop, p.Prime → (∀ z ∈ Q.params l p, ‖z‖ = 1) ∧ ∀ j : ℕ, f (W.frob p ^ j) = ((Q.params l p).map (· ^ j)).sum) ∧
    ∀ π ∈ l, Riemann Q π ∧ Ramanujan Q π ∧ (Q.rank π ≠ 1 → ∀ s, 0 ≤ meromorphicOrderAt (Q.Λ π) s) := by
  obtain ⟨l, rank, e⟩ := W.exists_sum K h
  have P := K.1
  obtain ⟨zeros, bound⟩ := (divides (isStandard P l) ((e.and (agree W h)).mono fun p ⟨e, a⟩ hp => ⟨(e hp).1, fun j pos => (a hp j pos).trans ((e hp).2 j)⟩)
    (norm_terms_le W h) (W.completed h).choose_spec).riemann (isStandard P l)
  refine ⟨l, rank, e, fun π m => ?_⟩
  obtain ⟨l, rfl⟩ := Multiset.exists_cons_of_mem m
  have edge {s : ℂ} (re : s.re = 0 ∨ s.re = 1) : meromorphicOrderAt (Q.Λ π) s ≤ 0 ∧ (Q.rank π ≠ 1 → 0 ≤ meromorphicOrderAt (Q.Λ π) s) := by
    wlog one : s.re = 1 generalizing s
    · have z := re.resolve_right one
      exact order_reflect (P.meromorphic π) (P.equation π).choose_spec s ▸ this (by simp [z]) (by simpa)
    obtain ⟨l', rank, w⟩ := W.exists_sum K (isChar_exp_pos_mul_I W s.im)
    obtain ⟨π', rfl⟩ := Multiset.card_eq_one.1 <| le_antisymm
      (by simpa [rank] using Multiset.sum_map_le_sum_map (s := l') (fun _ => 1) Q.rank fun π _ => P.rank_pos π) (l'.card_pos.2 (by rintro rfl; simp at rank))
    rw [← re_add_im s, one, ofReal_one, order_edge P (π' := π') (e.mono fun p e hp z m => (e hp).1 z (by simp [m])) <| w.mono fun p w hp j => by
      simpa [RationalCuspForms.params, powerSum, W.pos_frob hp] using ((w hp).2 j).symm.trans ((isChar_exp_pos_mul_I W s.im).map_pow _ j)]
    split_ifs with eq
    exacts [⟨by decide, fun n => (n (by simpa [eq] using rank)).elim⟩, by simp]
  refine ⟨fun s pos => zeros s ?_, fun p hp z m => bound p hp z (by simp [m]) ((P.bound π).1 p hp z m),
    fun n s => not_lt.1 fun lt => ((edge (P.poles π s lt)).2 n).not_gt lt⟩
  simp only [Multiset.map_cons, Multiset.prod_cons]
  rw [fun_meromorphicOrderAt_mul (P.meromorphic π s) ((isStandard P l).meromorphic s)]
  exact pos.trans_le (le_add_of_nonneg_right (not_lt.1 fun lt => (edge ((isStandard P l).poles s lt)).1.not_gt pos))

end SteinbergRankThree.Full.Motivic
