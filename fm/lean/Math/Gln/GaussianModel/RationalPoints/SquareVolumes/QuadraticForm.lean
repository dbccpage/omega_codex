import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.DeterminantalPolynomials

noncomputable section
namespace GaussianFoundations.Points.Square
open Filter Herm ComplexConjugate Sum
variable {σ τ ρ : Type}

def block (e : τ → σ) : Herm σ →+ Herm τ := .mk' (fun N => ⟨fun j l => N (e j) (e l), fun _ _ => N.star_eq ..⟩) fun _ _ => rfl

@[simp] theorem block_apply (e : τ → σ) (N j l) : block e N j l = N (e j) (e l) := rfl
theorem block_square (e : τ → σ) (a) : block e (square a) = square (a ∘ e) := rfl

variable [Fintype σ] [Fintype τ] [Fintype ρ]

@[simp] theorem push_inl_apply (N : Herm σ) (a b : σ ⊕ τ) : push inl N a b = a.elim (fun j => b.elim (N j) 0) 0 := by
  cases a <;> cases b <;> first | exact push_apply inl_injective .. | exact push_apply_eq_zero (by simp) _

@[simp] theorem push_inr_apply (N : Herm τ) (a b : σ ⊕ τ) : push inr N a b = a.elim (fun _ => 0) fun j => b.elim (fun _ => 0) (N j) := by
  cases a <;> cases b <;> first | exact push_apply inr_injective .. | exact push_apply_eq_zero (by simp) _

@[simp] theorem block_inl_inl (N : Herm σ) : block inl (push (inl (β := τ)) N) = N := ext' (by simp)
@[simp] theorem block_inr_inr (N : Herm τ) : block inr (push (inr (α := σ)) N) = N := ext' (by simp)
@[simp] theorem block_inr_inl (N : Herm σ) : block inr (push (inl (β := τ)) N) = 0 := ext' (by simp)
@[simp] theorem block_inl_inr (N : Herm τ) : block inl (push (inr (α := σ)) N) = 0 := ext' (by simp)

theorem smul_one_eq (n : ℕ) : (n • 1 : Herm (σ ⊕ τ)) = push inl (n • 1) + push inr (n • 1) := by classical exact ext' (by simp)

theorem push_swap (N : Herm (σ ⊕ τ)) : push swap N = block swap N :=
  ext' fun j l => by simpa using push_apply swap_leftInverse.injective N j.swap l.swap

theorem deriv_add_right {G : Type} [AddCommGroup G] [Module ℂ G] (j l) (χ : Herm σ → G) (A N) :
    Herm.deriv j l (fun N => χ (N + A)) N = Herm.deriv j l χ (N + A) := by classical simp only [Herm.deriv_apply, add_right_comm _ A]

theorem deriv_affine (a : ℂ) (H : σ → σ → ℂ) (j l) : Herm.deriv j l (fun N => a + ∑ j, ∑ l, (N j l : ℂ) * H j l) = fun _ => H j l := by
  classical
  have key (u : GaussianInt) : ∑ a, ∑ b, (square (Pi.single j 1 + Pi.single l u) a b : ℂ) * H a b =
      H j j + u * H j l + conj (u : ℂ) * H l j + conj (u : ℂ) * u * H l l := by
    simp [Pi.single_apply, apply_ite GaussianInt.toComplex, apply_ite conj, add_mul, mul_add, Finset.sum_add_distrib]; ring
  ext N
  simp only [Herm.deriv_apply, Herm.add_apply, map_add, add_mul, Finset.sum_add_distrib, key, map_pow, Fin.sum_univ_four, smul_eq_mul,
    show ((⟨0, 1⟩ : GaussianInt) : ℂ) = .I by simp [GaussianInt.toComplex_def], Complex.conj_I]
  have := Complex.I_sq
  norm_num; grind

section
variable {R : Type} [CommRing R] [Module ℂ R] [IsScalarTower ℂ R R]

def Splits (χ : Herm ρ → R) (e : σ → ρ) (e' : τ → ρ) (f : Herm σ → R) (g : Herm τ → R) : Prop := ∀ N N', χ (push e N + push e' N') = f N * g N'

variable {χ : Herm ρ → R} {e : σ → ρ} {e' : τ → ρ} {f : Herm σ → R} {g : Herm τ → R}

omit [Fintype ρ] [Module ℂ R] [IsScalarTower ℂ R R] in
theorem Splits.symm (h : Splits χ e e' f g) : Splits χ e' e g f := fun N N' => by rw [add_comm, h, mul_comm]

omit [Fintype ρ] [Module ℂ R] [IsScalarTower ℂ R R] in
theorem Splits.zero (h : Splits χ e e' f g) : χ 0 = f 0 * g 0 := by simpa using h 0 0

theorem Splits.left (h : Splits χ e e' f g) (j l) : Splits (Herm.deriv (e j) (e l) χ) e e' (Herm.deriv j l f) g := fun N N' => by
  rw [← deriv_add_right, ← congrFun (deriv_push e j l fun N => χ (N + push e' N')) N]
  simpa only [h _ _, LinearMap.mulRight_apply] using congrFun (deriv_map (LinearMap.mulRight ℂ (g N')) j l f) N

theorem Splits.right (h : Splits χ e e' f g) (j l) : Splits (Herm.deriv (e' j) (e' l) χ) e e' f (Herm.deriv j l g) := (h.symm.left j l).symm

end

structure Quadric (d : Herm σ →+ ℝ) (d' : Herm τ →+ ℝ) (χ : Herm (σ ⊕ τ) → ℝ) : Prop where
  det : Determinantal χ
  diag (N N') : χ (push inl N + push inr N') = d N * d' N'
  le {N} : Effective N → χ N ≤ d (block inl N) * d' (block inr N)

def first {G : Type} [AddCommGroup G] [Module ℂ G] (χ : Herm (σ ⊕ τ) → G) (j : σ) (l : τ) : G := Herm.deriv (inl j) (inr l) χ 0

def second {G : Type} [AddCommGroup G] [Module ℂ G] (χ : Herm (σ ⊕ τ) → G) (j k : σ) (l m : τ) : G := first (Herm.deriv (inl k) (inr m) χ) j l

theorem second_swap {χ : Herm (σ ⊕ τ) → ℂ} (h : Determinantal χ) (j k l m) : second χ j k l m = -second χ j k m l := congrFun (h.deriv_swap ..) 0

omit [Fintype σ] [Fintype τ] in
theorem second_comm (χ : Herm (σ ⊕ τ) → ℂ) (j k l m) : second χ j k l m = second χ k j m l := congrFun (deriv_comm ..) 0

omit [Fintype σ] in
theorem conj_deriv (χ : Herm σ → ℝ) (j l) : Herm.deriv l j (fun N => (χ N : ℂ)) = fun N => conj (Herm.deriv j l (fun N => (χ N : ℂ)) N) := by
  simpa using deriv_conj l j fun N => (χ N : ℂ)

omit [Fintype σ] in
theorem conj_deriv₂ (χ : Herm σ → ℝ) (j l k m) :
    Herm.deriv l j (Herm.deriv m k fun N => (χ N : ℂ)) 0 = conj (Herm.deriv j l (Herm.deriv k m fun N => (χ N : ℂ)) 0) := by rw [conj_deriv χ k m, deriv_conj]

namespace Quadric
variable {d : Herm σ →+ ℝ} {d' : Herm τ →+ ℝ} {χ : Herm (σ ⊕ τ) → ℝ} (h : Quadric d d' χ)
include h

theorem add (N A A') : χ (N + (push inl A + push inr A')) =
    χ N + d (block inl N + A) * d' (block inr N + A') - d (block inl N) * d' (block inr N) := by
  let J N := d (block inl N) * d' (block inr N) - χ N
  have key {a A A'} (e : square a = push inl A + push inr A') (z : d A * d' A' = 0) (N) : J (N + square a) = J N := by
    have u : block inl (square a) = A := by simp [e]
    have v : block inr (square a) = A' := by simp [e]
    refine sub_eq_zero.1 (Determinantal.eq_zero (χ := fun N => J (N + square a) - J N) (fun N b => ?_) (fun N n => ?_) (fun n => ?_) N)
    · have p := h.det N b
      have q := h.det.comp_add (square a) N b
      simp only [J, map_add, map_sub, two_smul] at p q ⊢; linarith
    · by_contra! l
      obtain ⟨m, q⟩ := exists_lt_nsmul (neg_pos.2 l) (J N)
      have p := h.le (n.add ((Effective.square a).nsmul m))
      rw [← natCast_zsmul, h.det.add_zsmul] at p
      simp only [J, map_add, map_zsmul, u, v, zsmul_eq_mul, nsmul_eq_mul, Int.cast_natCast] at p q
      nlinarith [congrArg (fun x : ℝ => (m ^ 2 - m) * x) z]
    · rw [e, smul_one_eq, add_add_add_comm, ← map_add, ← map_add]; simp only [J, h.diag]; simp
  have p (A) : ∀ N, J (N + push inl A) = J N := by
    have k (a N) : J (N + push inl (square a)) = J N := by
      have e : square (Sum.elim a (0 : τ → _)) = push inl (square a) := ext' (by simp)
      exact e ▸ key (A := square a) (A' := 0) (by simpa) (by simp) N
    induction A using Herm.induction with
    | zero => simp
    | add A a i => simp [← add_assoc, k, i]
    | sub A a i => intro N; rw [← k a, ← i N, map_sub]; congr 1; abel
  have q (A) : ∀ N, J (N + push inr A) = J N := by
    have k (a N) : J (N + push inr (square a)) = J N := by
      have e : square (Sum.elim (0 : σ → _) a) = push inr (square a) := ext' (by simp)
      exact e ▸ key (A := 0) (A' := square a) (by simpa) (by simp) N
    induction A using Herm.induction with
    | zero => simp
    | add A a i => simp [← add_assoc, k, i]
    | sub A a i => intro N; rw [← k a, ← i N, map_sub]; congr 1; abel
  have := (q A' _).trans (p A N)
  simp [J, add_assoc] at this ⊢; linarith

theorem degreeLe : DegreeLe χ 2 := by
  have : DegreeLe (fun N => -χ N) 2 := h.det.neg.degreeLe
    (fun N n => ⟨-(d (block inl N) * d' (block inr N)), .of_forall fun m => by have := h.le (n.nsmul m); simp only [map_nsmul, nsmul_eq_mul] at this; linarith⟩)
    ⟨-(d 1 * d' 1), .of_forall fun m => by rw [smul_one_eq, h.diag]; simp only [map_nsmul, nsmul_eq_mul]; linarith⟩
  exact fun N => (this N).of_neg_left

theorem eq {H : σ → σ → ℂ} {H' : τ → τ → ℂ} (e : ∀ N, (d N : ℂ) = ∑ j, ∑ l, (N j l : ℂ) * H j l) (e' : ∀ N, (d' N : ℂ) = ∑ j, ∑ l, (N j l : ℂ) * H' j l) (N) :
    let B j l : ℂ := (N : Herm (σ ⊕ τ)) (inl j) (inr l)
    χ N = d (block inl N) * d' (block inr N) + 2 * (∑ j, ∑ l, B j l * first (fun N => (χ N : ℂ)) j l).re -
      (∑ j, ∑ l, ∑ k, ∑ m, (B j l * conj (B k m) * (H j k * H' m l) - B j l * B k m * second (fun N => (χ N : ℂ)) j k l m)).re := by
  intro B
  let A := N - (push inl (block inl N) + push inr (block inr N))
  have a := h.add A (block inl N) (block inr N)
  have s (g : σ ⊕ τ → σ ⊕ τ → ℂ) : ∑ a, ∑ b, (A a b : ℂ) * g a b = ∑ j, ∑ l, (B j l * g (inl j) (inr l) + conj (B j l) * g (inr l) (inl j)) := by
    simp [A, B, Finset.sum_add_distrib, ← GaussianInt.toComplex_star]; rw [Finset.sum_comm, add_comm]
  have c (j l k m) : Herm.deriv (inl j) (inr l) (Herm.deriv (inr m) (inl k) fun N => (χ N : ℂ)) 0 = -(H j k * H' m l) := by
    have p : Splits (fun N => (χ N : ℂ)) inl inr (fun N => 0 + ∑ j, ∑ l, (N j l : ℂ) * H j l) fun N => 0 + ∑ j, ∑ l, (N j l : ℂ) * H' j l :=
      fun N N' => by simp [h.diag, e, e']
    rw [h.det.ofReal.deriv_swap, Pi.neg_apply, ((p.right m l).left j k).zero, deriv_affine, deriv_affine]
  have q := h.det.quadratic h.degreeLe A
  simp only [mul_assoc, ← Finset.mul_sum, s] at q
  have z : χ 0 = 0 := by simpa using h.diag 0 0
  rw [show χ N = d (block inl N) * d' (block inr N) + (χ A : ℂ).re by simpa [A, add_comm] using a, q, z, add_sub_assoc]
  simp only [Finset.mul_sum, Complex.ofReal_zero, zero_add, ← Finset.sum_add_distrib, Finset.sum_div, Complex.re_sum, ← Finset.sum_sub_distrib]
  congr! 3 with j _ l _
  rw [Complex.add_re, sub_eq_add_neg]
  congr 1
  · rw [conj_deriv χ (inl j), first]; simp; ring
  simp only [Complex.re_sum, ← Finset.sum_neg_distrib]
  congr! 2 with k _ m _
  rw [conj_deriv₂ χ (inl j) (inr l), conj_deriv₂ χ (inl j) (inr l), c, second, first]; simp; ring

end Quadric
end GaussianFoundations.Points.Square
