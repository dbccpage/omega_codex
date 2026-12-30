import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.PolynomialGrowth
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.DivisorPolynomial

noncomputable section
namespace FormsAsCovers.Near.Copy
open Filter Finset Infinity Matrix
open Polar (pol)
open Thom (Slot slotFunction)
open Newton (βC)
open scoped ComplexConjugate

variable {G P T : Type} [Grand.Limit.Divisors P] {k : ℕ}

def slot : Slot k → Point k → ℝ
  | .inl false, x => (len (βC · x)).log
  | .inl true, x => (len x.2.1).log
  | .inr a, x => 2⁻¹ * (slotFunction (.inr a) x).re

theorem len_eq_norm (v : Vec k) : len v = ‖WithLp.toLp 2 v‖ := (EuclideanSpace.norm_eq (WithLp.toLp 2 v)).symm

theorem len_square (v : Vec k) : len v ^ 2 = ∑ i, ‖v i‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem len_pos_iff {v : Vec k} : 0 < len v ↔ v ≠ 0 := by simp [len_eq_norm]

theorem entry_le_len (v : Vec k) (i) : ‖v i‖ ≤ len v := len_eq_norm v ▸ PiLp.norm_apply_le (WithLp.toLp 2 v) i

theorem len_real_smul {c : ℝ} (p : 0 < c) (v : Vec k) : len (c • v) = c * len v := by simp [len_eq_norm, norm_smul, abs_of_pos p]

def direction (v : Vec k) : Vec k := (len v)⁻¹ • v

theorem direction_smul {c : ℝ} (p : 0 < c) (v : Vec k) : direction (c • v) = direction v := by simp [direction, len_real_smul p, smul_smul, p.ne']

namespace Sample
variable (S : Sample G P T) {v : T → Vec k} {A B : T → Matrix (Fin k) (Fin k) ℂ}

def Entries (A : T → Matrix (Fin k) (Fin k) ℂ) : Prop := ∀ i j, (A · i j) ∈ S.complex

def Herm (v : T → Vec k) : Prop := S.Entries fun t i j => v t i * conj (v t j)

structure Ray (v : T → Vec k) : Prop where
  herm : S.Herm v
  pos (t) : 0 < len (v t)
  slow : S.Slow fun t => (len (v t) ^ 2)⁻¹

variable {S}

theorem ring_congr {f g : T → ℝ} (h : f ∈ S.ring) (e : ∀ t, g t = f t) : g ∈ S.ring := funext e ▸ h

theorem complex_congr {f g : T → ℂ} (h : f ∈ S.complex) (e : ∀ t, g t = f t) : g ∈ S.complex := funext e ▸ h

theorem complex_of {f : T → ℂ} {C} (x : S.Has (f · |>.re)) (y : S.Has (f · |>.im)) (l : ∀ t, ‖f t‖ ≤ C) : f ∈ S.complex :=
  ⟨⟨x, slow_of (pol fun _ => C) fun t => (Complex.abs_re_le_norm _).trans (l t)⟩, y, slow_of (pol fun _ => C) fun t => (Complex.abs_im_le_norm _).trans (l t)⟩

theorem Entries.mul (a : S.Entries A) (b : S.Entries B) : S.Entries fun t => A t * B t := fun i j =>
  complex_congr (sum_mem (t := univ) fun l _ => mul_mem (a i l) (b l j)) (by simp [mul_apply])

theorem Entries.inv (a : S.Entries A) (det : ∀ t, 2⁻¹ ≤ ‖(A t).det‖) : S.Entries fun t => (A t)⁻¹ := fun i j => by
  let M : Matrix _ _ S.complex := .of fun i j => ⟨_, a i j⟩
  let ev (t : T) : S.complex →+* ℂ := (Pi.evalRingHom _ t).comp S.complex.subtype.toRingHom
  have d : (A · |>.det) ∈ S.complex := complex_congr M.det.2 fun t => ((ev t).map_det M).symm
  have inv := inv_mem (f := fun t => ‖(A t).det‖ ^ 2) (ring_congr (mul_mem d (star_mem d)).1 (by simp [Complex.sq_norm, Complex.normSq_apply]))
    (slow_of (pol fun _ => 4) fun t => by grw [Pi.inv_apply, abs_of_nonneg (by positivity), ← det]; norm_num) fun t => by nlinarith [det t]
  refine complex_congr (mul_mem (mul_mem (star_mem d) (real_mem inv)) (M.adjugate i j).2) fun t => ?_
  beta_reduce
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Complex.inv_def, ← Complex.sq_norm]
  exact congrArg (_ * ·) (congrFun₂ ((ev t).map_adjugate M) i j).symm

theorem Herm.mulVec (h : S.Herm v) (a : S.Entries A) : S.Herm fun t => A t *ᵥ v t := fun i j =>
  complex_congr (sum_mem (t := univ) fun l _ => sum_mem (t := univ) fun m _ => mul_mem (mul_mem (a i l) (star_mem (a j m))) (h l m)) fun t => by
    simp [Matrix.mulVec, dotProduct, sum_mul_sum, mul_mul_mul_comm]

theorem Herm.square (h : S.Herm v) : (fun t => len (v t) ^ 2) ∈ S.ring :=
  ring_congr (sum_mem (t := univ) fun i _ => (h i i).1) (by simp [len_square, Complex.sq_norm, Complex.normSq_apply])

namespace Ray
variable (h : S.Ray v)
include h

theorem mulVec (a : S.Entries A) (b : S.Entries B) (e : ∀ t, B t * A t = 1) : S.Ray fun t => A t *ᵥ v t := by
  have pos t : 0 < len (A t *ᵥ v t) := len_pos_iff.2 fun z => len_pos_iff.1 (h.pos t) (by simpa [e] using congrArg (B t *ᵥ ·) z)
  refine ⟨h.herm.mulVec a, pos, ((sum_mem (t := univ) fun i _ => Herm.square (S := S) (v := (B · i)) fun l m => mul_mem (b i l) (star_mem (b i m))).2.mul h.slow).mono fun t =>
    abs_le_abs_of_nonneg (by positivity) ?_⟩
  have le (w) : len (B t *ᵥ w) ^ 2 ≤ (∑ i, len (B t i) ^ 2) * len w ^ 2 := by
    rw [len_square, sum_mul]
    exact sum_le_sum fun i _ => by
      grw [len_square, len_square, ← sum_mul_sq_le_sq_mul_sq]; gcongr; exact norm_sum_le_of_le univ fun j _ => norm_mul_le (B t i j) (w j)
  rw [Pi.mul_apply, le_mul_inv_iff₀ (pow_pos (h.pos t) 2), inv_mul_le_iff₀' (pow_pos (pos t) 2)]
  simpa [e] using le (A t *ᵥ v t)

theorem log : (fun t => (len (v t)).log) ∈ S.ring :=
  have p t := pow_pos (h.pos t) 2
  ring_congr (S.ring.smul_mem ⟨h.herm.square.1.log h.herm.square.2 h.slow p, h.herm.square.2.log h.slow p⟩ 2⁻¹) (by simp)

theorem direction : S.Herm fun t => direction (v t) := fun i j =>
  complex_congr (mul_mem (real_mem (inv_mem h.herm.square h.slow fun t => pow_pos (h.pos t) 2)) (h.herm i j)) fun t => by simp [Copy.direction]; ring

end Ray

variable [NeZero k] {x : T → Point k} {ρ L : ℝ} {N₀ N : ℕ} (polar : Polarises k 2 ρ L N₀) (big : N₀ ≤ N) (mem : ∀ t, x t ∈ leafPatch k 2 ρ)
  (has : ∀ {H f}, LeafDominates N (leafPatch k 2 ρ) H f → S.Has (f <| x ·))
include polar big mem has

theorem exists_ray : ∃ (m : T → ℝ) (v : T → Vec k), S.Has m ∧ S.Ray v ∧ ∀ t, (x t).2.2 = (m t).exp • v t := by
  obtain ⟨a, ha, e⟩ : ∃ a : _ → T → ℝ, (∀ j, S.Has (a j)) ∧ ∀ j t, ‖alphaAt (x t) (probe k j)‖ = (a j t).exp :=
    ⟨_, fun j => (has ((polar.atom j 1 contDiff_const).choose_spec.2 N big)).add ((has (polar.sigma N big)).smul (-1)), fun j t => by
      have p := norm_pos_iff.2 ((mem t).1.alpha_ne _ (Unit.probe_ne_zero j))
      simp [logAtom, Real.log_mul p.ne' (len_pos_iff.2 (mem t).1.p_ne).ne', Real.exp_log p]⟩
  obtain ⟨m, hm, le, top⟩ : ∃ m, S.Has m ∧ (∀ j, a j ≤ m) ∧ ∀ t, ∃ j, m t = a j t :=
    ⟨univ.sup' univ_nonempty a, sup'_induction _ _ (fun _ x _ => Has.sup x) fun j _ => ha j, fun j => le_sup' a (mem_univ j),
      fun t => by simpa using exists_mem_eq_sup' univ_nonempty (a · t)⟩
  obtain ⟨v, ev⟩ : ∃ v : T → Vec k, ∀ t, (x t).2.2 = (m t).exp • v t := ⟨_, fun t => (smul_inv_smul₀ (Real.exp_ne_zero _) _).symm⟩
  replace e i j (s : Bool) t : ‖v t i + v t j * if s then 1 else .I‖ = (a (i, j, s) t - m t).exp := by
    rw [Real.exp_sub, ← e, alphaAt, ev, smul_dotProduct, norm_smul]
    cases s <;> simp [probe, atomVec, dotProduct, mul_add, sum_add_distrib, Pi.single_apply, apply_ite GaussianInt.toComplex, GaussianInt.toComplex_def']
  have sq i j (s : Bool) : S.Has fun t => Complex.normSq (v t i + v t j * if s then 1 else .I) :=
    ((((ha (i, j, s)).add (hm.smul (-1))).smul (2 : ℕ)).exp fun t => by dsimp; push_cast; linarith [le (i, j, s) t]).congr fun t => by
      rw [← Complex.sq_norm, e, Real.exp_nat_mul]; simp [sub_eq_add_neg]
  have part i j s := ((sq i j s).smul 2⁻¹).add (((sq i i true).add (sq j j true)).smul (-8⁻¹))
  have up t i : ‖v t i‖ ≤ 1 := by
    have := (e i i true t).trans_le (Real.exp_le_one_iff.2 (sub_nonpos.2 (le _ t)))
    simp [← two_mul] at this; linarith
  have low t : 2⁻¹ ≤ len (v t) := by
    obtain ⟨⟨i, j, s⟩, top⟩ := top t
    have := (e i j s t).ge.trans (norm_add_le ..)
    cases s <;> simp [top] at this <;> linarith [entry_le_len (v t) i, entry_le_len (v t) j]
  refine ⟨m, v, hm, ⟨fun i j => complex_of ((part i j true).congr fun t => ?_) ((part i j false).congr fun t => ?_)
    fun t => norm_mul_le_of_le (up t i) ((Complex.norm_conj _).trans_le (up t j)), fun t => by linarith [low t],
    slow_of (pol fun _ => 4) fun t => by grw [abs_of_nonneg (by positivity), ← low]; norm_num⟩, ev⟩ <;> simp [Complex.normSq_apply] <;> ring

theorem has_slots (det : ∀ t, 2⁻¹ ≤ ‖detAt (x t)‖) (a : S.Entries A) (b : S.Entries B) (e : ∀ t, B t * A t = 1) (s : Slot k) :
    S.Has (fun t => slot s (Polar.move (A t) 1 (x t))) ∧
      S.Slow fun t => slot s (Polar.move (A t) 1 (x t)) - s.elim (fun s => (len (cond s (x t).2.1 (x t).2.2)).log) 0 := by
  have smooth (f : _ → ℂ) (s : ContDiff ℝ 2 f) {C} := complex_of (f := fun t => f (coords (x t))) (C := C)
    (has ((polar.smooth _ (Complex.reCLM.contDiff.comp s)).choose_spec.2 N big)) (has ((polar.smooth _ (Complex.imCLM.contDiff.comp s)).choose_spec.2 N big))
  have g : S.Entries fun t => of (x t).1 := fun i j =>
    smooth (·.1 i j) (by fun_prop) fun t => ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (x t).1 i)).trans (mem t).2.1.1
  have pos t := len_pos_iff.2 (mem t).1.p_ne
  have one t : len (direction (x t).2.1) = 1 := (len_real_smul (inv_pos.2 (pos t)) _).trans (inv_mul_cancel₀ (pos t).ne')
  have right : S.Ray fun t => direction (x t).2.1 := ⟨fun i j => by
    have e t : direction (x t).2.1 i * conj (direction (x t).2.1 j) = (coords (x t)).2.1 i j := by simp [direction, coords]; ring
    exact complex_congr (smooth (·.2.1 i j) (by fun_prop) (C := 1 * 1) fun t => by
      rw [← e, ← one t]; exact norm_mul_le_of_le (entry_le_len ..) ((Complex.norm_conj _).trans_le (entry_le_len ..))) e,
    by simp [one], slow_of (pol fun _ => 1) (by simp [one])⟩
  replace right := right.mulVec a b e
  obtain ⟨m, v, hm, ray, ev⟩ := exists_ray polar big mem has
  have left := ray.mulVec (A := fun t => ((of (x t).1)⁻¹ * B t)ᵀ) (B := fun t => (A t * of (x t).1)ᵀ) (fun i j => (g.inv det).mul b j i) (fun i j => a.mul g j i) fun t => by
    rw [← transpose_mul, mul_assoc, ← mul_assoc (B t), e, one_mul, nonsing_inv_mul _ (norm_pos_iff.1 ((det t).trans_lt' (by simp))).isUnit, transpose_one]
  have ep t : (Polar.move (A t) 1 (x t)).2.1 = len (x t).2.1 • A t *ᵥ direction (x t).2.1 := by rw [← mulVec_smul, direction, smul_inv_smul₀ (pos t).ne']; rfl
  have eβ t : (βC · (Polar.move (A t) 1 (x t))) = (m t).exp • ((of (x t).1)⁻¹ * B t)ᵀ *ᵥ v t := by
    rw [← mulVec_smul, ← ev, mulVec_transpose]; simp [Newton.βC_apply, Polar.move, Matrix.mul_inv_rev, inv_eq_left_inv (e t)]
  obtain ⟨y, ey⟩ : ∃ y : T → Point k, ∀ t, Polar.move (A t) 1 (x t) = y t := ⟨_, fun _ => rfl⟩
  simp only [ey] at ep eβ ⊢
  have dp : S.Herm fun t => direction (y t).2.1 := by simpa only [ep, direction_smul (pos _)] using right.direction
  have dβ : S.Herm fun t => direction (βC · (y t)) := by simpa only [eβ, direction_smul (Real.exp_pos _)] using left.direction
  obtain (_ | _) | s := s
  · simp only [slot, eβ, Sum.elim_inl, cond, ev, len_real_smul (Real.exp_pos _), Real.log_mul (Real.exp_ne_zero _) (left.pos _).ne',
      Real.log_mul (Real.exp_ne_zero _) (ray.pos _).ne', Real.log_exp, add_sub_add_left_eq_sub]
    exact ⟨hm.add left.log.1, (sub_mem left.log ray.log).2⟩
  · simp only [slot, ep, Sum.elim_inl, cond, len_real_smul (pos _), Real.log_mul (pos _).ne' (right.pos _).ne', add_sub_cancel_left]
    exact ⟨(has (polar.sigma N big)).add right.log.1, right.log.2⟩
  simp only [Sum.elim_inr, Pi.zero_apply, sub_zero]
  refine S.ring.smul_mem (x := fun t => (slotFunction (.inr s) (y t)).re) ?_ 2⁻¹
  have entry {u : T → Vec k} {c : T → ℝ} (h : S.Herm fun t => (c t)⁻¹ • u t) (i j) :
      (fun t => ((u t i * conj (u t j)).re + (u t i * conj (u t j)).im) / c t ^ 2) ∈ S.ring :=
    ring_congr (add_mem (h i j).1 (h i j).2) fun t => by simp [-Complex.ofReal_inv]; ring
  have same : Newton.len (n := k) = len := rfl
  obtain ⟨_ | _, i, j⟩ := s
  · simp only [slotFunction, Thom.entry_apply, Thom.sqC_apply, ← Complex.ofReal_div, Complex.ofReal_re]
    refine entry (u := fun t i => Thom.sC i (y t)) ?_ i j
    convert dβ.mulVec (A := fun t => 1 - of fun i j => direction (y t).2.1 j * conj (direction (y t).2.1 i))
      fun i j => sub_mem (S.complex.algebraMap_mem ((1 : Matrix _ _ ℂ) i j)) (dp j i) using 2 with t
    ext i
    rw [sub_mulVec, one_mulVec]
    simp [Thom.sC, Newton.yC, Newton.dualP, same, direction, Matrix.mulVec, dotProduct, mul_sub, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  refine ring_congr (entry dp j i) fun t => .trans (congrArg Complex.re ?_) (Complex.ofReal_re _)
  simp [slotFunction, Thom.entryP, Thom.entry_apply, div_eq_mul_inv, same]

end Sample
end FormsAsCovers.Near.Copy
