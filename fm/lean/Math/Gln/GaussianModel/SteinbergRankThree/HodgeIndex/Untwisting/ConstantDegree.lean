import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Untwisting.Defs
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Untwisting.Degree
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.SubsheafSections.Kernel

namespace SteinbergRankThree.Hodge.Untwist
open GaussianFoundations GaussianFoundations.Galois Maass Hulls Filter Topology Family Riemann Variety
open RankTwoForms.Slopes (small exists_small)
open Pads (meet meets meet_sys size_meets rank_meets rank_meet)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} (𝓕 : Family V) (u : ℕ → ℕ) (ξ : V.Cl) {W X Y O : ℕ → Sys Ω} {P Q Z : Sys Ω} {ζ ζ' : V.Cl} {w ε : ℝ}

structure Exact (X : ℕ → Sys Ω) (ζ : V.Cl) : Prop where
  unit (n) : 𝓕.unit n = u n
  rational : 𝓕.Rational X
  finite : ∀ᶠ n in 𝓕.𝒰, V.Finite (X n)
  lower (Z : Sys Ω) : V.Finite Z → V.cls Z ⬝ ζ ≤ 𝓕.inter (Z ^ u ·) X
  upper {ε : ℝ} : 0 < ε → ∀ᶠ n in 𝓕.𝒰, ξ ⬝ V.cls (X n) ≤ (ξ ⬝ ζ + ε) * 𝓕.unit n

def IsNearlyMinimalKernel (P : Sys Ω) (w ε : ℝ) : Prop := ∀ N A, sys N A = P → Tilted ξ w w (ξ ⬝ V.chern P - ε) (N ⊓ A)

variable {𝓕 u ξ}

theorem IsNearlyMinimalKernel.chern_le (h : IsNearlyMinimalKernel ξ P w ε) (n : Nef ξ) (p : V.Finite P) (s : Q.IsSub V.const P) : ξ ⬝ V.chern Q ≤ ε + w * Q.rank := by
  obtain ⟨C, N, A, c, l, rfl, rfl⟩ := s
  have t := h N A rfl _ ((Sheaf.const c).sup (.of_finite p))
  have := poles_inf_le n c (.of_finite p)
  rw [excess_sup_left_of_le le_rfl, excess_inf_right_of_le₂ l, excess_eq_zero₂.2 le_sup_right, chern_eq_poles_of_finite p] at t
  rw [← inf_assoc, inf_of_le_left l] at this
  rw [chern_subsystem p c l, Sys.rank_sys]
  linarith

theorem chern_meet (n : Nef ξ) (p : V.Finite P) (q : V.Finite Q) :
    V.Finite (meet P Q) ∧ ξ ⬝ V.chern (meet P Q) ≤ (Q.size - Q.rank) * (ξ ⬝ V.chern P) + (P.size - P.rank) * (ξ ⬝ V.chern Q) := by
  have pos : 0 < (meet P Q).rank := by
    rw [rank_meet]; nlinarith [mul_pos p.over.pos (size_pos q.over), P.rank_le_size, q.over.pos]
  obtain ⟨N, A, M, B, U, -, o, a, m, b, rfl, rfl⟩ := P.exists_pair Q
  have x := Sheaf.of_finite p; have y := Sheaf.of_finite q
  have c := V.const.inf (Sys.over_sys.1 p.over).1 (Sys.over_sys.1 q.over).1
  rw [meet_sys o a m b] at pos ⊢
  refine ⟨(x.inf y).finite_sys c (by rwa [Sys.rank_sys] at pos), ?_⟩
  have := poles_submod n x y
  rw [poles_sup x y (On.indep_compl (Class.inf _ o a) (Class.inf _ m b)), dot_add, dot_smul, dot_smul] at this
  rw [chern_eq_poles (x.inf y) c, inf_of_le_right (a := N ⊓ M) (by order), chern_eq_poles_of_finite p, chern_eq_poles_of_finite q]
  simp only [Sys.rank_sys, Sys.size_sys, excess_eq_rank_sub_rank_inf₂]
  linarith

theorem chern_meets (n : Nef ξ) (p : V.Finite P) (two : P.size = 2 * P.rank) (j : ℕ) :
    V.Finite (meets P j) ∧ ξ ⬝ V.chern (meets P j) ≤ (j + 1) * P.rank ^ (j + 1) * (ξ ⬝ V.cls P) := by
  induction j with
  | zero => simpa [meets, chern]
  | succ j ih =>
    refine (chern_meet n p ih.1).imp_right (le_trans · ?_)
    have := P.rank_nonneg
    rw [rank_meets, size_meets, show P.size - P.rank = P.rank by linarith, chern, dot_smul, Nat.cast_succ]
    linear_combination P.rank * ih.2

namespace Exact

theorem pow (e : ∀ n, 𝓕.unit n = u n) (z : V.Finite Z) : Exact 𝓕 u ξ (Z ^ u ·) (V.cls Z) :=
  ⟨e, rational_unit e z, .of_forall fun _ => z.pow _, fun _ t => (inter_unit e t z).ge, fun p => .of_forall fun n => by
    rw [cls_pow z, dot_smul, e]; linear_combination (u n : ℝ) * p.le⟩

theorem thin (e : ∀ n, 𝓕.unit n = u n) (o : Thin 𝓕 O) : Exact 𝓕 u ξ O 0 := by
  refine ⟨e, o.null.rational, o.hasClass.finite, fun _ t => by simpa using inter_nonneg (rational_unit e t) o.null.rational, fun {ε} p => ?_⟩
  filter_upwards [o.hasClass.tendsto.eventually (ContinuousAt.eventually_lt (f := (ξ ⬝ ·)) (g := fun _ => ε) (by fun_prop) (by fun_prop) (by simpa))] with n h
  simpa [inv_mul_le_iff₀' (𝓕.unit_pos n)] using h.le

theorem mul (x : Exact 𝓕 u ξ X ζ) (y : Exact 𝓕 u ξ Y ζ') : Exact 𝓕 u ξ (X * Y) (ζ + ζ') := by
  refine ⟨x.unit, x.rational.mul y.rational, (x.finite.and y.finite).mono fun _ h => h.1.mul h.2, fun Z z => ?_, fun p => ?_⟩
  · grw [inter_mul (rational_unit x.unit z) x.rational y.rational, dot_add, x.lower Z z, y.lower Z z]
  filter_upwards [x.finite, y.finite, x.upper (half_pos p), y.upper (half_pos p)] with n a b c d
  rw [Pi.mul_apply, cls_mul a b, dot_add, dot_add]
  linarith

theorem le_dot (x : Exact 𝓕 u ξ X ζ) (s : Steady ξ) (e : 0 < ε) : ∀ᶠ n in 𝓕.𝒰, (ξ ⬝ ζ - ε) * 𝓕.unit n ≤ ξ ⬝ V.cls (X n) :=
  s x.unit x.rational x.finite (.refl _) x.lower e

theorem exists_eventually_isNearlyMinimalKernel (x : Exact 𝓕 u ξ X ζ) (s : Steady ξ) (nef : Nef ξ) (e : 0 < ε) :
    ∃ w : ℕ, ∀ᶠ n in 𝓕.𝒰, IsNearlyMinimalKernel ξ (X n) (w * 𝓕.unit n) (ε * 𝓕.unit n * (X n).rank) := by
  refine (eventually_of_slow (slow_tendsto.mono fun k t => ?_)).exists
  by_contra bad
  simp only [← Ultrafilter.eventually_not, IsNearlyMinimalKernel, Tilted, not_forall, not_le, exists_prop, add_assoc, ← mul_add, ← dist_eq_excess_add_excess] at bad
  obtain ⟨N, bad⟩ := bad.choice; obtain ⟨A, bad⟩ := bad.choice
  obtain ⟨eq, bad⟩ := eventually_and.1 bad; obtain ⟨Y, bad⟩ := bad.choice
  have near {δ} (d : 0 < δ) (half : δ ≤ 1 / 2) : ∀ᶠ n in 𝓕.𝒰, V.Finite (sys (N n) (Y n)) ∧ (1 - δ) * (X n).rank ≤ exc (N n) (Y n) ∧
      Sys.Covers V.const (2 * (2 * δ)) (sys (N n) (Y n)) (X n) := by
    filter_upwards [eq, bad, x.upper e, x.rational.over, t.eventually_gt_atTop 0,
      ((tendsto_natCast_atTop_atTop.comp t).atTop_mul_const d).eventually_ge_atTop (ξ ⬝ ζ)] with n eq ⟨y, lt⟩ up o k0 big
    have := 𝓕.unit_pos n; have r := o.pos
    rw [chern, dot_smul] at lt
    have l : dist (Y n) (N n ⊓ A n) ≤ δ * (X n).rank := le_of_mul_le_mul_left (a := k n * 𝓕.unit n)
      (by dsimp at big; linear_combination lt.le + poles_nonneg nef (Y n) + (X n).rank * (up + 𝓕.unit n * big)) (by positivity)
    have m : dist (N n ⊓ A n) (N n ⊓ Y n) ≤ δ * (X n).rank := le_trans (by simpa [dist_comm] using dist_inf_inf (N n) (N n ⊓ A n) (N n) (Y n)) l
    rw [← eq] at o r m ⊢
    rw [Sys.rank_sys] at r m ⊢
    have q : (1 - δ) * exc (N n) (A n) ≤ exc (N n) (Y n) := by
      linarith [excess_le_add_inf₂ (N n) (A n) (Y n), dist_inf_eq (N n) (A n) (Y n), exc_nonneg (N n ⊓ A n) (Y n)]
    have h : exc (N n) (A n) ≤ 2 * exc (N n) (Y n) := by nlinarith
    have f := y.finite_sys (Sys.over_sys.1 o).1 (by linarith)
    exact ⟨f, q, (Sys.incl_sys le_rfl (by linear_combination m + δ * h) (by nlinarith)).covers V.polarised_const_rich o f.over⟩
  obtain ⟨δ, d, half, l⟩ := exists_small ((small (·) one_half_pos).and (small (· * (2 + ξ ⬝ ζ)) (ε := ε)))
  obtain ⟨n, low, ⟨f, q, -⟩, ⟨y, lt⟩, up⟩ := ((s x.unit x.rational ((near d half).mono fun _ h => h.1) (fun γ p => by
    obtain ⟨δ, d, half, l⟩ := exists_small ((small (·) one_half_pos).and (small (fun δ => 2 * (2 * δ)) (ε := γ)))
    exact (near d half).mono fun _ h => h.2.2.mono l) x.lower d).and ((near d half).and (bad.and (x.upper d)))).exists
  have le := poles_inf_le nef (Sys.over_sys.1 f.over).1 y
  rw [← chern_eq_poles_of_finite f] at le
  simp only [chern, dot_smul, Sys.rank_sys] at le lt
  have := 𝓕.unit_pos n; have := (X n).rank_nonneg; have := nef.dot_nonneg (nef_cls (sys (N n) (Y n))); have : 0 ≤ 1 - δ := by linarith
  refine lt.not_ge ?_
  linear_combination le + poles_nonneg nef (N n ⊔ Y n) + ξ ⬝ V.cls (sys (N n) (Y n)) * q + (X n).rank * (up + (1 - δ) * low + 𝓕.unit n * (l + sq_nonneg δ)) +
    k n * 𝓕.unit n * dist_nonneg (x := Y n) (y := N n ⊓ A n)

theorem meets {G} (e : ∀ n, 𝓕.unit n = u n) (nef : Nef ξ) (w : 𝓕.IsPencil W (Z ^ u ·)) (k : Knife 𝓕 W G) (z : V.Finite Z) (big : 0 < V.cls Z ⬝ V.cls Z) (j : ℕ) :
    Exact 𝓕 u ξ (fun n => meets (W n) j) (((j + 1) / (2 ^ (j + 1) - 1) : ℝ) • V.cls Z) := by
  have terms : ∀ᶠ n in 𝓕.𝒰, V.Finite (W n) ∧ V.cls (W n) ≤ V.cls (Z ^ u n) := by
    filter_upwards [w.sub, w.rank, w.over] with n ⟨C, N, A, _, l, p, q⟩ r o
    have c : Sys.Covers V.const (2 * 0) (Z ^ u n) (W n) :=
      Sys.Incl.covers (p ▸ q ▸ Sys.incl_sys l (by simp) (by simpa [← p, ← q] using r.ge)) V.polarised_const_rich o (z.pow _).over
    rw [mul_zero] at c
    exact ⟨(z.pow _).of_covers o c, cls_le_of_covers (z.pow _) c⟩
  have f (j) := (terms.and k.size).mono fun n h => (chern_meets nef h.1.1 h.2 j).1
  have r := rational_meets k fun j => (f j).mono fun _ h => h.over
  have pos : (0 : ℝ) < 2 ^ (j + 1) - 1 := sub_pos.2 (one_lt_pow₀ one_lt_two j.succ_ne_zero)
  refine ⟨e, r j, f j, fun _ => le_inter_of_big e (r j) z big fun T t p => ?_, fun {ε} p => ?_⟩
  · have m := rational_unit e t
    rw [dot_smul, div_mul_eq_mul_div, div_le_iff₀' pos, dot_comm, ← inter_unit e z t, ← inter_pencil w m, inter_comm k.left m]
    exact le_inter_meets e w k z big t p r j
  filter_upwards [terms, k.size] with n ⟨f, le⟩ two
  obtain ⟨g, l⟩ := chern_meets nef f two j
  have := f.over.pos; have := 𝓕.unit_pos n
  grw [nef.dot_le le, cls_pow z, chern, dot_smul, dot_smul, ← e] at l
  grw [← p, ← mul_le_mul_iff_right₀ g.over.pos, l]
  rw [rank_meets, show (W n).size - (W n).rank = (W n).rank by linarith, two, mul_pow, dot_smul]
  exact le_of_eq (by field)

end Exact
end SteinbergRankThree.Hodge.Untwist
