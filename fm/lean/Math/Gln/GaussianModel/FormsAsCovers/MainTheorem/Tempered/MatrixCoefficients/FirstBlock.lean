import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.BlockCentre
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Descent

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Coef

open Infinity Filter Real
open Newton (invertibles wirtingerDeriv tw)
open Capelli (Mat Weights leftDer leftFunDerivation leftField traceless less_apply envelope)
open Matrix (of)
open Mean (second first point)

variable {k K : ℕ} {σ M x : ℝ} {μ : Bool → Fin (k + 2) → ℂ} {h : Mat 2} {s : ℂ} {D E : Module.End ℂ (Weights (k + 2))}

def split : Fin (k + 2) ≃ Fin 2 ⊕ Fin k := ⟨Fin.cons (.inl 0) (Fin.cons (.inl 1) .inr), Sum.elim top (·.succ.succ), Fin.cases rfl (Fin.cases rfl fun _ => rfl),
  Sum.rec (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) fun _ => rfl⟩

@[simp] theorem split_top (a) : split (top (k := k) a) = .inl a := split.apply_symm_apply (.inl a)

@[simp] theorem split_low (i : Fin k) : split i.succ.succ = .inr i := rfl

@[simp] theorem top_inj {a b} : top (k := k) a = top b ↔ a = b := by rw [← split.injective.eq_iff]; simp

@[simp] theorem top_ne (a) (i : Fin k) : top a ≠ i.succ.succ ∧ i.succ.succ ≠ top a := by fin_cases a <;> simp [top, Fin.ext_iff]

theorem ext_top {g g' : Mat (k + 2)} (h : ∀ i j : Fin 2 ⊕ Fin k, g (i.elim top (·.succ.succ)) (j.elim top (·.succ.succ)) = g' (i.elim top (·.succ.succ)) (j.elim top (·.succ.succ))) :
    g = g' := funext₂ (split.symm.surjective.forall₂.2 h)

def pt (h : Mat 2) (s : ℂ) : Mat (k + 2) := fun i j => (2 * s / (k + 2)).exp * Matrix.fromBlocks ((-s).exp • of h) 0 0 1 (split i) (split j)

theorem det_pt (h s) : (of (pt (k := k) h s)).det = (of h).det := by
  change ((2 * s / (k + 2)).exp • (Matrix.fromBlocks ((-s).exp • of h) 0 0 1).submatrix split split).det = _
  have : (k + 2 : ℂ) ≠ 0 := by norm_cast
  rw [Matrix.det_smul, Matrix.det_submatrix_equiv_self]; simp [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add, mul_div_cancel₀ _ this, -Matrix.smul_of]

theorem pt_mem (m : h ∈ invertibles 2) (s) : pt (k := k) h s ∈ invertibles _ := (det_pt h s).trans_ne m

theorem second_split (j : Fin (k + 2)) : second j = Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) (split j) - 2 / (k + 2) := by
  obtain ⟨a | i, rfl⟩ := split.symm.surjective j <;> rw [split.apply_symm_apply]
  · fin_cases a <;> simp [split, second, first, top] <;> ring
  · simp [split, second, first, Fin.succ_succ_ne_one]; ring

theorem pt_add (h s l i j) : pt (k := k) h (s + l) i j = pt h s i j * (l * -second j).exp := by
  simp only [pt, second_split]; cases split i <;> cases split j <;> simp [mul_right_comm _ _ (Complex.exp _), ← mul_assoc, ← Complex.exp_add] <;> ring_nf <;> simp

theorem has_pt (m : h ∈ invertibles 2) (u : Weights (k + 2)) : Has (fun s => u (pt h s)) (fun s => -tr false u (pt h s)) fun s => -tr true u (pt h s) := by
  have key e s : wirtingerDeriv e u (pt h s) (fun i j => pt h s i j * -second j) = -tr e u (pt h s) := by
    rw [wirtinger_right_eq_sum (pt_mem m s) e u (.diagonal (-second ·)) (by ext; simp)]
    simp [Matrix.diagonal_apply, apply_ite (tw e), second, first, apply_ite Complex.ofReal, add_mul, sub_mul, Finset.sum_add_distrib, ← Finset.mul_sum, tr, rightF, traceless,
      less_apply, map_ofNat]
  refine (has_comp u (γ' := fun s i j => pt h s i j * -second j) (pt_mem m) fun s i j => ?_).congr (by simp only [key, and_self, implies_true])
  have e (s : ℂ) : pt h s i j = pt h 0 i j * (s * -second j).exp := by rw [← pt_add, zero_add]
  rw [funext e, e s]; exact (((hasDerivAt_id s).mul_const _).cexp.const_mul _).congr_deriv (by simp [mul_assoc])

def res (s : ℂ) : Weights (k + 2) →ₗ[ℂ] Weights 2 where
  toFun u := ⟨fun h => u (pt h s), fun h m => (u.smooth (pt_mem m s)).comp (f := (pt · s)) h (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => by
    unfold pt; cases split i <;> cases split j <;> dsimp <;> fun_prop), fun h z => u.eq_zero ((det_pt h s).trans z)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem res_apply (s) (u : Weights (k + 2)) (h) : res s u h = u (pt h s) := rfl

def lifts (S : Subalgebra ℂ (Module.End ℂ (Weights (k + 2)))) : Subalgebra ℂ (Module.End ℂ (Weights 2)) where
  carrier := {B | ∃ E ∈ S, ∀ s u, B (res s u) = res s (E u)}
  algebraMap_mem' c := ⟨_, S.algebraMap_mem c, fun _ _ => rfl⟩
  add_mem' := fun ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, add_mem a b, by simp [x, y]⟩
  mul_mem' := fun ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, mul_mem a b, by simp [x, y]⟩

theorem lifts_envelope : envelope 2 ≤ lifts (envelope (k + 2)) := Algebra.adjoin_le <| by
  rintro _ ⟨e, a, b, rfl⟩
  refine ⟨_, leftDer_mem e (top a) (top b), fun s u => Weights.ext fun h m => ?_⟩
  rw [Capelli.leftDer_apply m, res_apply, Capelli.leftDer_apply (pt_mem m s)]
  refine Newton.wirtinger_eq_of_eq_on_line ((res s u).diff m) (u.diff (pt_mem m s)) (fun c => congrArg u ?_) _
  apply ext_top; rintro (_ | _) (_ | _) <;> simp [pt, leftField]; split_ifs <;> ring

theorem rightF_res (e a b s) (u : Weights (k + 2)) : rightF e a b (res s u) = res s ((rightF e (top a) (top b) - (if a = b then 2⁻¹ else 0 : ℂ) • tr e : Module.End ℂ (Weights (k + 2))) u) := by
  have this (a b) : rightEnd e a b (res s u) = res s (rightEnd e (top a) (top b) u) := Weights.ext fun h m => by
    rw [rightEnd_apply m, res_apply, rightEnd_apply (pt_mem m s)]
    refine Newton.wirtinger_eq_of_eq_on_line ((res s u).diff m) (u.diff (pt_mem m s)) (fun c => congrArg u ?_) _
    apply ext_top; rintro (_ | _) (_ | _) <;> simp [pt]; split_ifs <;> ring
  by_cases h : a = b <;> simp [rightF, tr, traceless, less_apply, this, h]
  simp only [top, Matrix.cons_val_zero, Matrix.cons_val_one]; module

structure Fits (M : ℝ) (h : Mat 2) (x : ℝ) (s : ℂ) : Prop where
  det : h ∈ boundedDeterminantSet 2 M
  le : ‖h‖ ≤ M * exp x
  ge : exp x ≤ M * ‖h‖
  small : x ≤ s.re

theorem exists_harish_pt (k) (o : 0 ≤ σ) (one : 1 ≤ M) : ∃ C ≥ 0, ∀ {h x s}, Fits M h x s → harish σ (pt (k := k) h s) ≤ C * exp ((4 * σ - 2 * k) * s.re - 2 * x) := by
  obtain ⟨B, pB, eB⟩ : ∃ B > 0, B = (k + 2).factorial * M ^ (k + 2) := ⟨_, by positivity, rfl⟩
  refine ⟨(B * B) ^ (2 * σ) * M ^ 2, by positivity, fun {h x s} f => ?_⟩
  obtain ⟨y, ey⟩ : ∃ y, s.re = (k + 2) * y / 2 := ⟨2 * s.re / (k + 2), by field_simp⟩
  have norm : ‖(2 * s / (k + 2)).exp‖ = exp y := by rw [Complex.norm_exp, show (k + 2 : ℂ) = (k + 2 : ℝ) by simp, Complex.div_ofReal_re]; simp [ey]; field_simp
  have up i (l : i ≤ k + 2) : minors i (pt (k := k) h s) ≤ B * exp y ^ i := (minors_le (by positivity)).2 fun a b =>
    (Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := exp y * M) fun c d => norm_mul_le_of_le norm.le (by
      cases split (a c) <;> cases split (b d) <;> simp [zero_le_one.trans one, Matrix.one_apply, Complex.norm_exp]
      · grw [entry_le, f.le, f.small, mul_left_comm, ← exp_add]; simp
      · split_ifs <;> simp [one, zero_le_one.trans one])).trans (by rw [Fintype.card_fin, nsmul_eq_mul, mul_comm _ M, mul_pow, ← mul_assoc, eB]; gcongr)
  have low i (l : i ∈ Finset.range (k + 1)) : exp y ^ (i * 2) ≤ minors i (pt (k := k) h s) ^ 2 := by
    let a (j : Fin i) := (j.castLE (Finset.mem_range_succ_iff.1 l)).succ.succ
    grw [← le_minors _ a a, show (of (pt h s)).submatrix a a = (2 * s / (k + 2)).exp • 1 by ext; simp only [a, Matrix.submatrix_apply, Matrix.of_apply, pt, split_low]; simp [Matrix.one_apply]]
    simp [norm, pow_mul]
  have last : exp y ^ (k + 1) * exp (-s.re) * (exp x / M) ≤ minors (k + 1) (pt (k := k) h s) := by
    grw [f.ge, mul_div_cancel_left₀ _ (by positivity), ← le_div_iff₀' (by positivity)]
    simp only [pi_norm_le_iff_of_nonneg (div_nonneg minors_nonneg (show 0 ≤ exp y ^ (k + 1) * exp (-s.re) by positivity))]; intro a b
    grw [le_div_iff₀' (by positivity), ← le_minors _ (Fin.cons (top a) (·.succ.succ)) (Fin.cons (top b) (·.succ.succ)),
      show (of (pt h s)).submatrix _ _ = (2 * s / (k + 2)).exp • .diagonal (Fin.cons ((-s).exp * h a b) 1) by
        ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [pt, Matrix.diagonal_apply, Matrix.one_apply, (Fin.succ_ne_zero _).symm]]
    simp [norm, Complex.norm_exp (-s), mul_assoc]
  rw [harish, Finset.prod_range_succ]
  refine (div_le_div₀ (by positivity) (rpow_le_rpow (mul_nonneg minors_nonneg minors_nonneg) (mul_le_mul (up _ (Nat.div_le_self ..)) (up _ (Nat.sub_le ..)) minors_nonneg
    (by positivity)) (by positivity)) (by positivity) (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => by positivity) low) (pow_le_pow_left₀ (by positivity) last 2) (by positivity)
      (by positivity))).trans_eq ?_
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (Nat.div_le_self ..), mul_rpow (by positivity) (by positivity), Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul,
    Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  field_simp; simp only [← exp_nat_mul, ← exp_mul, ← exp_add, ey]; congr 1; push_cast; ring

variable (σ μ) in
def Tiny (K : ℕ) (D : Module.End ℂ (Weights (k + 2))) : Prop := ∃ N, ∀ ⦃κ : Type⦄ ⦃u : κ → _⦄, IsCoef σ μ N u → ∀ E ∈ envelope (k + 2), ∀ M ≥ 1,
  ∃ C ≥ 0, ∀ i h x s, Fits M h x s → ‖E (D (u i)) (pt h s)‖ ≤ C * exp ((4 * σ - 2 * k - K) * s.re + (K - 2) * x)

theorem Tiny.add : Tiny σ μ K D → Tiny σ μ K E → Tiny σ μ K (D + E)
  | ⟨i, a⟩, ⟨j, b⟩ => ⟨i + j, fun _ _ c B m M one => let ⟨_, p, a⟩ := a (c.mono (by simp)) B m M one; let ⟨_, q, b⟩ := b (c.mono (by simp)) B m M one
    ⟨_, add_nonneg p q, fun i h x s f => by simpa [add_mul] using norm_add_le_of_le (a i h x s f) (b i h x s f)⟩⟩

theorem Tiny.mul (h : Tiny σ μ K D) (m : E ∈ finiteOrder σ μ) : Tiny σ μ K (D * E) := let ⟨N, h⟩ := h; (m N).imp fun _ m _ _ c => h (m c)

theorem Null.tiny (h : Null σ μ K D) (o : 0 ≤ σ) : Tiny σ μ K D := by
  induction h with
  | kills N h => exact ⟨N, fun _ _ c _ _ _ _ => ⟨0, le_rfl, by simp [h c]⟩⟩
  | add _ _ a b => exact a.add b
  | base m =>
    refine (m 0).imp fun N m _ u c E mem M one => ?_
    obtain ⟨⟨A, p, a⟩, B, q, b⟩ := And.intro (((m c).left mem).below o M) (exists_harish_pt k o one)
    exact ⟨A * B, by positivity, fun i h x s f => by
      grw [a i _ ⟨pt_mem f.det.1 s, det_pt h s ▸ f.det.2⟩, b f]; apply le_of_eq; push_cast; ring_nf⟩
  | @step J D e j a _ ih =>
    refine ih.imp fun N ih _ u c E mem M one => ?_
    choose C p le using fun b => ih c _ (mul_mem (leftDer_mem e (top b) j.succ.succ) mem) M one
    refine ⟨∑ b, M * C b, Finset.sum_nonneg fun b _ => mul_nonneg (by linarith) (p b), fun i h x s f => ?_⟩
    have m := pt_mem (k := k) f.det.1 s
    have side v : rightF e j.succ.succ (top a) v (pt h s) = ∑ b, tw e ((-s).exp * h b a) * leftDer e (top b) j.succ.succ v (pt h s) := by
      simp only [rightF, traceless, less_apply, (top_ne a j).2, ite_false, sub_zero, Matrix.of_apply, rightEnd_apply m, Capelli.leftDer_apply m, ← smul_eq_mul (tw e _),
        ← Newton.wirtinger_smul_right, ← Newton.wirtinger_sum_right]
      congr 1; apply ext_top; rintro (_ | _) (_ | _) <;> simp [pt, leftField, -Fin.sum_univ_two, Matrix.one_apply, mul_comm]
    rw [← Module.End.mul_apply, (commute_rightF mem ..).left_comm, Module.End.mul_apply, side, Finset.sum_mul]
    simp only [Module.End.mul_apply] at le ⊢
    refine norm_sum_le_of_le _ fun b _ => (norm_mul_le_of_le (r₁ := exp (-s.re) * (M * exp x)) ?_ (le b i h x s f)).trans_eq ?_
    · grw [← f.le, ← entry_le h b a]; cases e <;> simp [Complex.norm_exp]
    · rw [mul_left_comm _ M, mul_mul_mul_comm, ← exp_add, ← exp_add]; congr 2; push_cast; ring

theorem Tiny.vanishes (h : Tiny σ μ (K + 1) D) (lt : σ < 4⁻¹) (m : D ∈ centre k) : Vanishes σ μ K D :=
  ⟨m, h.imp fun N h _ u c => (h c 1 (one_mem _) 1 le_rfl).imp fun C ⟨p, le⟩ => ⟨p, fun i t pos l pos' => by
    have size : ‖torus (-t)‖ = exp (t / 2) := le_antisymm (by simp [pi_norm_le_iff_of_nonneg, exp_nonneg, torus, Complex.norm_exp, neg_div]; linarith)
      (le_trans (by simp [torus, Complex.norm_exp, neg_div]) (entry_le _ 1 1))
    rw [show point t l = pt (torus (-t)) (l + t / 2) by
      apply ext_top
      rintro (a | i) (b | j) <;> simp [pt, point, Mean.diag, Matrix.diagonal_apply, second_split, first]
      · fin_cases a <;> fin_cases b <;> simp [top, torus, ← Complex.exp_add] <;> ring_nf
      · simp [Matrix.one_apply]; ring_nf]
    refine (le i _ (t / 2) _ ⟨by simp [boundedDeterminantSet, invertibles, det_torus], by simp [size], by simp [size], by simpa⟩).trans ?_
    gcongr _ * exp ?_; simp; nlinarith [k.cast_nonneg (α := ℝ)]⟩⟩

end FormsAsCovers.Summit.Tempered.Coef
