import Gln.ZilberPink.SiegelEffective.RegularZeroStatements
import Gln.ZilberPink.SiegelEffective.ThetaConstantsClass.SeparableRelations

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelEffective.PfaffianBoxChart
open Finset Matrix KhovanskiiBound KhovanskiiBound.A
open scoped ContDiff Real
variable {ι : Type} {L L' : List (Fn ι)} {D D' : ℕ} {f f' : RealDomainComplexFunction ι}

theorem hasComplexDegreeLe_const (D : ℕ) (z : ℂ) : HasComplexDegreeLe L D fun _ => z := ⟨c_mem _, c_mem _⟩
theorem hasComplexDegreeLe_ofReal {u : Fn ι} (h : u ∈ W L ^ D) : HasComplexDegreeLe L D fun x => (u x : ℂ) := ⟨h, c_mem 0⟩
theorem hasComplexDegreeLe_mono (h : HasComplexDegreeLe L D f) (hD : D ≤ D') : HasComplexDegreeLe L D' f := ⟨up hD h.1, up hD h.2⟩
theorem hasComplexDegreeLe_of_subset (hL : ∀ u ∈ L, u ∈ L') (h : HasComplexDegreeLe L D f) : HasComplexDegreeLe L' D f := ⟨sub hL h.1, sub hL h.2⟩
theorem hasComplexDegreeLe_add (h : HasComplexDegreeLe L D f) (h' : HasComplexDegreeLe L D f') : HasComplexDegreeLe L D fun x => f x + f' x := ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
theorem hasComplexDegreeLe_neg (h : HasComplexDegreeLe L D f) : HasComplexDegreeLe L D fun x => -f x := ⟨neg_mem h.1, neg_mem h.2⟩
theorem hasComplexDegreeLe_mul (h : HasComplexDegreeLe L D f) (h' : HasComplexDegreeLe L D' f') : HasComplexDegreeLe L (D + D') fun x => f x * f' x :=
  ⟨Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_re _ _) (sub_mem (A.mul_mem h.1 h'.1) (A.mul_mem h.2 h'.2)),
    Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_im _ _) (add_mem (A.mul_mem h.1 h'.2) (A.mul_mem h.2 h'.1))⟩
theorem hasComplexDegreeLe_const_mul (z : ℂ) (h : HasComplexDegreeLe L D f) : HasComplexDegreeLe L D fun x => z * f x := hasComplexDegreeLe_mono (hasComplexDegreeLe_mul (hasComplexDegreeLe_const 0 z) h) (zero_add D).le

theorem hasComplexDegreeLe_sum {κ : Type} (s : Finset κ) {F : κ → RealDomainComplexFunction ι} (h : ∀ i, HasComplexDegreeLe L D (F i)) : HasComplexDegreeLe L D fun x => ∑ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact hasComplexDegreeLe_const D 0
  | cons a s _ ih => simp only [sum_cons]; exact hasComplexDegreeLe_add (h a) ih

theorem hasComplexDegreeLe_prod {κ : Type} (s : Finset κ) {F : κ → RealDomainComplexFunction ι} (h : ∀ i, HasComplexDegreeLe L D (F i)) :
    HasComplexDegreeLe L (s.card * D) fun x => ∏ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact hasComplexDegreeLe_const _ 1
  | cons a s _ ih => simp only [prod_cons, card_cons]; exact hasComplexDegreeLe_mono (hasComplexDegreeLe_mul (h a) ih) (by rw [add_one_mul, add_comm])

theorem wc_matrix_mul {l m n : Type} [Fintype m] {P : (ι → ℝ) → Matrix l m ℂ} {Q : (ι → ℝ) → Matrix m n ℂ}
    (h : ∀ i j, HasComplexDegreeLe L D fun x => P x i j) (h' : ∀ i j, HasComplexDegreeLe L D' fun x => Q x i j) (i : l) (j : n) :
    HasComplexDegreeLe L (D + D') fun x => (P x * Q x) i j := by
  simp only [Matrix.mul_apply]
  exact hasComplexDegreeLe_sum _ fun k => hasComplexDegreeLe_mul (h i k) (h' k j)

section
variable {n : Type} [Fintype n] [DecidableEq n] {P : (ι → ℝ) → Matrix n n ℂ}

theorem hasComplexDegreeLe_det (h : ∀ i j, HasComplexDegreeLe L D fun x => P x i j) : HasComplexDegreeLe L (Fintype.card n * D) fun x => (P x).det := by
  simp only [det_apply']
  exact hasComplexDegreeLe_sum _ fun σ => hasComplexDegreeLe_const_mul _ (hasComplexDegreeLe_prod _ fun i => h _ i)

theorem hasComplexDegreeLe_adjugate (h : ∀ i j, HasComplexDegreeLe L D fun x => P x i j) (i j : n) : HasComplexDegreeLe L (Fintype.card n * D) fun x => (P x).adjugate i j := by
  simp only [adjugate_apply]
  refine hasComplexDegreeLe_det fun a b => ?_
  rcases eq_or_ne a j with rfl | e
  · simp only [updateRow_self]; exact hasComplexDegreeLe_const _ _
  · simp only [updateRow_ne e]; exact h a b
end

theorem wc_three_sg {g : ℕ} (p : Tri g) : HasComplexDegreeLe (L4 g) 3 fun t => sg t p :=
  hasComplexDegreeLe_add (hasComplexDegreeLe_ofReal (up (by norm_num) (pow_layerTwo_le_pow_layerFour (th_mem (.inl p)))))
    (hasComplexDegreeLe_mul (hasComplexDegreeLe_ofReal (sub (List.subset_append_right _ (L3 g)) (yc_mem_W_pow_three p.1.1 p.1.2))) (hasComplexDegreeLe_const 0 _))

theorem hasComplexDegreeLe_exp_sg {g : ℕ} (p : Tri g) : HasComplexDegreeLe (L4 g) 7 fun t => Complex.exp (2 * π * Complex.I * sg t p) := by
  simp only [sg, xx, exp_th]
  have a : HasComplexDegreeLe (L4 g) 1 fun t => 1 + Complex.I * (t (.inl p) : ℝ) :=
    hasComplexDegreeLe_add (hasComplexDegreeLe_const 1 1) (hasComplexDegreeLe_const_mul _ (hasComplexDegreeLe_ofReal ((pow_one (W _)).ge (co_mem _))))
  have w : HasComplexDegreeLe (L4 g) 1 fun t => (((1 + t (.inl p) * t (.inl p))⁻¹ : ℝ) : ℂ) :=
    hasComplexDegreeLe_ofReal (pow_layerTwo_le_pow_layerFour (w1 (List.mem_append_right _ (mem_layer (fun l (t : Cx g → ℝ) => (1 + t l * t l)⁻¹) (.inl p)))))
  have e : HasComplexDegreeLe (L4 g) 1 fun t => ((Real.exp (-(2 * π) * yc p.1.1 p.1.2 t) : ℝ) : ℂ) :=
    hasComplexDegreeLe_ofReal (w1 (mem_layer (fun (p : Tri g) t => Real.exp (-(2 * π) * yc p.1.1 p.1.2 t)) p))
  have q := hasComplexDegreeLe_mul (hasComplexDegreeLe_mul a a) w
  exact hasComplexDegreeLe_mul (hasComplexDegreeLe_mul q q) e

variable [Fintype ι]

theorem contDiff_analytic_of_wc (hL : ∀ f ∈ L, ContDiff ℝ ω f) (h : HasComplexDegreeLe L D f) : ContDiff ℝ ω f := contDiff_analytic_of_re_im (contDiff_of_mem_W_pow hL h.1) (contDiff_of_mem_W_pow hL h.2)

variable [DecidableEq ι]

theorem noe_mono_degree (h : Noe D L) (hD : D ≤ D') : Noe D' L := fun f hf => ⟨(h f hf).1, fun j => up hD ((h f hf).2 j)⟩

theorem smC_and_wc_pdC (wca : ComplexFunctionCalculus) (h : HasComplexDegreeLe L D f) (hL : Noe D' L) : SmC f ∧ ∀ j, HasComplexDegreeLe L (D + D') (pdC j f) :=
  ((wca ι L D 0 f 0).2.2.1 h).2.2.2.2.2 D' hL

theorem adj_inv (adj : RegularZeroBoundAdjoinAlgebraic) (wca : ComplexFunctionCalculus) {c B : ℕ} (hB : 16 ≤ B) (hD : D ≤ B) (h : HasComplexDegreeLe L D f) (h0 : ∀ x, f x ≠ 0)
    (hL : Noe D L) (hK : RegularZeroBoundWithCopies L c B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (HasComplexDegreeLe L' 1 fun x => (f x)⁻¹) ∧ Noe (2 + (D + D)) L' ∧ RegularZeroBoundWithCopies L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, a4⟩ := (wca ι L (2 + (D + D)) 0 0 0).2.2.2.2 Unit fun _ x => (f x)⁻¹
  have d := smC_and_wc_pdC wca h hL
  have sm : SmC fun x => (f x)⁻¹ := fun k => (d.1 k).inv h0
  obtain ⟨B, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
  refine ⟨L', a2, a3 (), a4 (noe_mono_degree hL (by omega)) fun _ => ⟨sm, fun j => ?_⟩,
    adj ι L L' c _ Unit _ (fun _ k => k.casesOn (fun _ => -1) fun k => k.casesOn f fun _ _ => 0) hB hK
      (fun u hu => (hL u hu).1) (by simp) (fun _ => sm) (fun _ k => ?_) (fun _ x => ?_) (fun _ => ?_) a1⟩
  · rw [show pdC j (fun x => (f x)⁻¹) = _ from funext fun x => fd_inv ((d.1 1).differentiable one_ne_zero x) (h0 x)]
    exact hasComplexDegreeLe_const_mul _ (hasComplexDegreeLe_mul (hasComplexDegreeLe_mul (a3 ()) (a3 ())) (hasComplexDegreeLe_of_subset a2 (d.2 j)))
  · rcases k with _ | _ | k
    exacts [hasComplexDegreeLe_const _ _, hasComplexDegreeLe_mono h hD, hasComplexDegreeLe_const _ _]
  · simp [sum_range_succ', h0 x]
  · exact dense_univ.mono fun x _ => by simp [sum_range_succ', h0 x]

end SiegelEffective.PfaffianBoxChart
