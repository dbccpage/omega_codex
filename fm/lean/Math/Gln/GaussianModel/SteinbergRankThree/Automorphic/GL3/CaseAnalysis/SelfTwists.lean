import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.OrthogonalEigenvalues

namespace SteinbergRankThree.Full.Cases

open Automorphic ComplexConjugate Filter
open AutomorphicGLn.Statement (RationalCuspForms)

variable {G : Type} [Group G] [TopologicalSpace G] {frob : ℕ → G} {η χ ω Φ : G → ℂ} {n : ℕ} {α β : ℕ → Multiset ℂ} {x : ℕ → ℂ}
  {Q : RationalCuspForms} {π σ : Q.Form}

def IsTwist (x : ℕ → ℂ) (α β : ℕ → Multiset ℂ) : Prop := ∀ᶠ p in large, β p = (α p).map (x p * ·)

theorem IsTwist.sum (h : IsTwist x α β) : ∀ᶠ p in large, (β p).sum = x p * (α p).sum :=
  Eventually.mono h fun p e => by rw [e, Multiset.sum_map_mul_left, Multiset.map_id']

theorem IsTwist.tame (h : IsTwist x α β) (u : ∀ p, ‖x p‖ = 1) (t : Tame α) : Tame β := by
  filter_upwards [h, h.sum, t] with p e s t
  rw [s, e, Multiset.forall_mem_map_iff]
  simpa only [norm_mul, u, one_mul] using t

variable (H : Q.RationalCuspFormHypotheses) (tame : Tame (Q.α π))
include H tame

theorem density_square : Density (fun p => ‖(Q.α π p).sum‖ ^ 2) 1 :=
  (orthogonal H tame tame).of_eq (by simp [Complex.mul_conj, Complex.sq_norm]) (by simp)

theorem orthogonal_sum {l : Multiset Q.Form} (out : π ∉ l) (le : ∀ᶠ p in large, ∀ z ∈ Q.params l p, ‖z‖ ≤ 1) :
    Density (fun p => ((Q.α π p).sum * conj (Q.params l p).sum).re) 0 := by
  induction l using Multiset.induction with
  | empty => simpa using Density.const 0
  | cons σ l k =>
    rw [Multiset.mem_cons, not_or] at out
    simp only [AutomorphicGLn.Converse.Rational.params_cons, Multiset.mem_add, or_imp, forall_and, eventually_and] at le
    exact ((orthogonal H tame (tame_of_le le.1)).add (k out.2 le.2)).of_eq
      (by simp only [AutomorphicGLn.Converse.Rational.params_cons, Multiset.sum_add, map_add, mul_add, Complex.add_re, implies_true]) (by simp [out.1])

variable (twist : ∀ χ : G → ℂ, IsChar 1 χ → ∃ σ, IsTwist (fun p => χ (frob p)) (Q.α π) (Q.α σ))
include twist

theorem exists_twist (h : IsChar 1 η) (cube : ∀ g, η g ^ 3 = 1) (c : IsChar 1 χ) (t : Tame (Q.α σ))
    (small : Small frob (fun p => (Q.α π p).sum) η fun p => χ (frob p) * (Q.α π p).sum - (Q.α σ p).sum) :
    ∃ j : ℕ, IsTwist (fun p => χ (frob p) * η (frob p) ^ j) (Q.α π) (Q.α σ) := by
  classical
  choose τ e using fun j => twist _ (c.mul (isChar_pow h j))
  suffices ∃ j, τ j = σ by obtain ⟨j, rfl⟩ := this; exact ⟨j, e j⟩
  by_contra! ne
  have k (j) := (e j).tame (fun p => (c.mul (isChar_pow h j)).norm_eq _) tame
  have sum {σ} (t : Tame (Q.α σ)) := ((orthogonal H (k 0) t).add (orthogonal H (k 1) t)).add (orthogonal H (k 2) t)
  refine absurd ((sum (k 0)).unique ((sum t).near (((Density.const 1).add (density_square H tame)).smul 6) fun ε o => ?_))
    (by simp only [ne, ite_true, ite_false, add_zero]; positivity)
  filter_upwards [small ε o, (e 0).sum, (e 1).sum, (e 2).sum] with p small e₀ e₁ e₂
  simp only [← Complex.add_re, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (le_of_eq_of_le (b := ‖(1 + η (frob p) + η (frob p) ^ 2) * (χ (frob p) * (Q.α π p).sum) *
    conj (χ (frob p) * (Q.α π p).sum - (Q.α σ p).sum)‖) (congrArg _ (by simp [e₀, e₁, e₂]; ring)) ?_)
  obtain ⟨m, e⟩ | e := cubic_cases (cube (frob p))
  · simp only [e, norm_mul, c.norm_eq, Complex.norm_conj, Complex.norm_real, Real.norm_ofNat]
    grw [small m]
    linarith [show 0 ≤ ε * (‖(Q.α π p).sum‖ - 1 / 2) ^ 2 by positivity]
  · simp only [e, zero_mul, norm_zero]; positivity

theorem dichotomy [IsTopologicalGroup G] (dense : IsDense frob) (h : Solves frob (fun p => (Q.α π p).sum) η ω Φ n)
    (orth : ∀ {d} {f : G → ℂ}, IsChar d f → Density (fun p => ((Q.α π p).sum * conj (f (frob p))).re) 0) :
    ∃ χ σ, IsChar 1 χ ∧ IsTwist (fun p => χ (frob p)) (Q.α π) (Q.α σ) ∧
      (σ = π ∧ (∃ᶠ p in large, χ (frob p) ≠ 1) ∨ ∀ᶠ p in large, (Q.α σ p).map conj = Q.α σ p) := by
  have cubes := h.cubes dense (density_square H tame) fun f v => by
    induction v with
    | char c => exact orth c
    | add _ _ a b => exact (a.add b).of_eq (by simp only [map_add, mul_add, Complex.add_re, implies_true]) (by simp)
    | smul r _ a => exact (a.smul r).of_eq (fun p => by simp; ring) (by simp)
  obtain ⟨χ, c, ⟨⟨g, m, ne⟩, small⟩ | small⟩ := h.cases cubes
  · obtain ⟨j, t⟩ := exists_twist H tame twist h.char h.cube c tame small
    have k : IsChar 1 fun g => χ g * η g ^ j := c.mul (isChar_pow h.char j)
    refine ⟨_, π, k, t, .inl ⟨rfl, not_eventually.1 fun e => ne (eq_of_re (c.norm_eq g).le ?_)⟩⟩
    have := dense _ ((Virtual.const 1).sub (.char k)) (fun g => sub_nonneg.2 ((Complex.re_le_norm _).trans (k.norm_eq g).le))
      ((Density.const 0).congr (e.mono fun p e => by simp [e])) g
    symm; simpa [m, sub_eq_zero] using this
  obtain ⟨π', -, -, dual⟩ := H.dual π
  replace dual := large_prime.mono dual
  obtain ⟨j, t⟩ := exists_twist (σ := π') H tame twist h.char h.cube (isChar_pow c 2)
    (by filter_upwards [dual, tame] with p e t; simpa only [e, ← map_multiset_sum, Multiset.forall_mem_map_iff, Complex.norm_conj] using t)
    fun ε o => by filter_upwards [dual, small ε o] with p e s; rwa [e, ← map_multiset_sum]
  have k : IsChar 1 fun g => χ g * (η g ^ j) ^ 2 := c.mul (isChar_pow (isChar_pow h.char j) 2)
  obtain ⟨σ, s⟩ := twist _ k
  refine ⟨_, σ, k, s, .inr ?_⟩
  filter_upwards [s, t, dual] with p s t dual
  have e := congr(($(dual.symm.trans t)).map (conj (χ (frob p) * (η (frob p) ^ j) ^ 2) * ·))
  simp only [s, Multiset.map_map, Function.comp_def, ← map_mul] at e ⊢
  refine e.trans (Multiset.map_congr rfl fun z _ => ?_)
  have a := mul_conj_eq (k.norm_eq (frob p))
  have b : (η (frob p) ^ j) ^ 3 = 1 := by rw [pow_right_comm, h.cube, one_pow]
  generalize η (frob p) ^ j = y at a b
  clear * - a b; grind

end SteinbergRankThree.Full.Cases
