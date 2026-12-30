import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.NoDiscreteSeries

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Coef

open Infinity Filter Topology Set Real
open Newton (invertibles wirtingerDeriv tw)
open Capelli (Mat Weights leftFunDerivation traceless less_apply capAt)
open Complex (I)
open Matrix (of)

variable {n N : ℕ} {κ : Type} {r r' : ℝ} {F : κ → Weights 2} {f : Weights 2} {c : Bool → ℂ} {ε : ℂ}

def scalar (z : ℂˣ) : Module.End ℂ (Weights n) := Capelli.translate (.scalar _ z) 1

theorem scalar_apply (z) (f : Weights n) (g) : scalar z f g = f (z.1 • g) := (translate_apply ..).trans (congrArg f (by ext; simp))

theorem scalar_translate (z) (h k : GL (Fin n) ℂ) : Commute (scalar z) (Capelli.translate h k) := LinearMap.ext fun f => Weights.ext fun g _ => by
  simp only [Module.End.mul_apply, scalar_apply, translate_apply, ← Matrix.smul_of, Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem scalar_envelope (z) {D} (m : D ∈ Capelli.envelope n) : Commute (scalar z) D := by
  suffices scalar z = Capelli.translate (n := n) 1 (.scalar _ z) by rw [this]; exact Capelli.envelope_translate m _
  exact LinearMap.ext fun f => Weights.ext fun g _ => by rw [scalar_apply, translate_apply]; congr 1; ext; simp [mul_comm]

theorem block_two {A : Type*} [Ring A] [Algebra ℂ A] (L : Matrix (Fin 2) (Fin 2) A) : block (k := 0) L 0 = capAt L 0 := by
  rw [capAt, Capelli.cap, Capelli.minor, show Finset.univ = {1, Equiv.swap (0 : Fin 2) 1} by decide, Finset.sum_pair (by decide)]
  simp [block, Capelli.word, less_apply, sub_eq_add_neg]

def IsType (c : Bool → ℂ) (ε : ℂ) (f : Weights 2) : Prop := IsEigen c f ∧ scalar (-1) f = ε • f

namespace IsType
variable (h : IsType c ε f)
include h

theorem map {D} (a : ∀ e, Commute (capAt (leftFunDerivation e) 0) D) (b : Commute (scalar (-1)) D) : IsType c ε (D f) :=
  have key {B} {z : ℂ} (c : Commute B D) (e : B f = z • f) : B (D f) = z • D f := (LinearMap.congr_fun c.eq f).trans ((congrArg D e).trans (map_smul ..))
  ⟨fun e => key (by rw [block_two, capAt_rightF]; exact a e) (h.1 e), key b h.2⟩

theorem left {D} (m : D ∈ Capelli.envelope 2) : IsType c ε (D f) :=
  h.map (fun e => capAt_rightF (n := 2) e 0 ▸ (commute_rightAlg (commute_rightF m) (Capelli.capAt_mem _ (rightF_mem e) 0)).symm) (scalar_envelope _ m)

theorem right (e a b) : IsType c ε (rightF e a b f) := h.map (fun _ => commute_rightF (Capelli.capAt_envelope _ _) ..) (translate_rightF ..)

end IsType

def torus (s : ℂ) : Mat 2 := ![![(s / 2).exp, 0], ![0, (-(s / 2)).exp]]

theorem det_torus (s) : (of (torus s)).det = 1 := by simp [torus, Complex.exp_neg]

variable (c ε) in
def exponents : Set ℝ := {x | ∃ α : Bool → ℂ, (∀ e, α e ^ 2 + α e + c e = 0) ∧ (I * (α false - α true) * (2 * π)).exp = ε ∧ (α false + α true).re = x}

theorem exists_root (c : ℂ) : ∃ α, α ^ 2 + α + c = 0 :=
  let ⟨z, e⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 4 - c) two_pos; ⟨z - 1 / 2, by linear_combination e⟩

theorem Decays.grows (h : Decays r N F) (neg : r ≤ 0) : Grows r fun i s => F i (torus s) :=
  Exists.imp (fun C ⟨p, h⟩ => ⟨p, fun i s _ => (h i _ (det_torus s)).trans (by
    grw [rpow_le_rpow_of_nonpos (exp_pos (s.re / 2)) (le_add_of_nonneg_of_le zero_le_one (le_trans (by simp [torus, Complex.norm_exp]) (entry_le (torus s) 0 0))) (by linarith),
      ← exp_mul]; apply le_of_eq; congr 2; ring)⟩) (h.mono (M := 0))

theorem torus_mem (s) : torus s ∈ invertibles 2 := (det_torus s).trans_ne one_ne_zero

theorem has_torus (f : Weights 2) : Has (fun s => f (torus s)) (fun s => leftFunDerivation false 0 0 f (torus s)) fun s => leftFunDerivation true 0 0 f (torus s) := by
  refine (has_comp f (γ' := fun s => of.symm (!![2⁻¹, 0; 0, -2⁻¹] * of (torus s))) torus_mem fun s => ?_).congr fun s => ?_
  · have e := (hasDerivAt_id s).div_const 2
    simp only [Fin.forall_fin_two]
    refine ⟨⟨e.cexp.congr_deriv ?_, (hasDerivAt_const s 0).congr_deriv ?_⟩, (hasDerivAt_const s 0).congr_deriv ?_, e.neg.cexp.congr_deriv ?_⟩ <;> simp [torus, mul_comm]
  simp only [wirtinger_left_traceless_fin_two (torus_mem s) 2⁻¹ 0 0 (of.apply_symm_apply _)]; simp [map_ofNat]

def lower (e : Bool) (α : ℂ) (F : κ → Weights 2) (i : κ) : Weights 2 := leftFunDerivation e 0 0 (F i) - α • F i

theorem lower_swap (α β) (F : κ → _) : lower false α (lower true β F) = lower true β (lower false α F) := funext fun i => by
  have := LinearMap.congr_fun (commute_leftF_of_ne (n := 2) Bool.false_ne_true 0 0 0 0).eq (F i)
  simp only [Module.End.mul_apply] at this
  simp only [lower, map_sub, map_smul, this]; module

variable (r c ε N F) in
structure Good : Prop where
  decays : Decays r N F
  type (i) : IsType c ε (F i)

namespace Good

theorem lower (g : Good (N + 1) r F c ε) (e α) : Good N r (lower e α F) c ε := by
  refine ⟨?_, fun i => ?_⟩
  · convert Decays.sum (F := fun b => cond b (fun i => leftFunDerivation e 0 0 (F i)) F) (c := fun b _ => cond b 1 (-α)) (Bool.forall_bool.2 ⟨g.1.1, (g.1.2 e 0 0).1⟩)
      (B := 1 + ‖α‖) (by positivity) (by simp) using 2
    simp [Coef.lower, sub_eq_add_neg]
  · simpa only [Coef.lower, LinearMap.sub_apply, Module.algebraMap_end_apply] using (g.2 i).left (sub_mem (leftF_mem_envelope e 0 0) (algebraMap_mem _ α))

theorem quadratic (g : Good (N + 2) r F c ε) (neg : r ≤ 0) (le : r - 1 ≤ r') {e α} (root : α ^ 2 + α + c e = 0) :
    Grows r' fun i s => Coef.lower e (-1 - α) (Coef.lower e α F) i (torus s) := by
  obtain ⟨C, p, h⟩ := Decays.grows ((g.1.2 e 1 0).1.2 e 1 0).2 neg
  refine ⟨C, p, fun i s pos => ?_⟩
  have side := (wirtinger_left_traceless_fin_two (torus_mem s) 0 1 0 (of.apply_symm_apply _) e (leftFunDerivation e 1 0 (F i))).symm.trans
    (wirtinger_right_traceless_fin_two (torus_mem s) 0 (-s).exp 0 (by simp [torus, ← Complex.exp_add]; ring_nf; simp [eq_comm]) e _)
  have eig := congrArg (· (torus s)) ((g.2 i).1 e)
  rw [block_two, capAt_rightF, ← block_two, block, show leftFunDerivation (n := 2) e 1 1 = -leftFunDerivation e 0 0 from traceless_two _] at eig
  have : Coef.lower e (-1 - α) (Coef.lower e α F) i (torus s) = -(tw e (-s).exp * rightF e 1 0 (leftFunDerivation e 1 0 (F i)) (torus s)) := by
    simp [Coef.lower] at side eig ⊢; linear_combination -eig - side - F i (torus s) * root
  dsimp only at h ⊢
  grw [this, norm_neg, norm_mul, h i s pos, show ‖tw e (-s).exp‖ = exp (-s.re) by cases e <;> simp [Complex.norm_exp], mul_left_comm, ← exp_add, ← le]; apply le_of_eq; ring_nf

theorem joint (g : Good N r F c ε) (neg : r ≤ 0) (no : ∀ x ∈ exponents c ε, x ∉ Icc r' r) {α β} (x : α ^ 2 + α + c false = 0) (y : β ^ 2 + β + c true = 0)
    (a : Grows r' fun i s => Coef.lower false α F i (torus s)) (b : Grows r' fun i s => Coef.lower true β F i (torus s)) : Grows r' fun i s => F i (torus s) := by
  refine (g.1.grows neg).of_eigen (α := α) (β := β) (ε := ε) a b (fun i => (has_torus (F i)).congr (by simp [Coef.lower])) (fun i s => ?_)
    fun e => no _ ⟨(cond · β α), Bool.forall_bool.2 ⟨x, y⟩, e, rfl⟩
  rw [← Weights.smul_apply, ← (g.2 i).2]
  simp [scalar_apply, torus, show (s + 2 * π * I) / 2 = s / 2 + π * I by ring, Complex.exp_add, Complex.exp_neg]

end Good

theorem Decays.improve_torus (h : Decays r 4 F) (t : ∀ i, IsType c ε (F i)) (neg : r ≤ 0) (le : r - 1 ≤ r') (no : ∀ x ∈ exponents c ε, x ∉ Icc r' r) :
    Grows r' fun i s => F i (torus s) := by
  choose α root using fun e => exists_root (c e)
  have other e : (-1 - α e) ^ 2 + (-1 - α e) + c e = 0 := by linear_combination root e
  have half {N} {F : κ → _} (g : Good (N + 2) r F c ε) {β} (x : β ^ 2 + β + c false = 0) a b :=
    g.joint neg no x (root true) a ((g.lower true (α true)).joint neg no x (other true) b (g.quadratic neg le (root true)))
  have first {N} {F : κ → _} (g : Good (N + 3) r F c ε) := half (g.lower false (α false)) (other false) (g.quadratic neg le (root false))
    (by rw [← lower_swap]; exact (g.lower true (α true)).quadratic neg le (root false))
  have g : Good 4 r F c ε := ⟨h, t⟩
  exact half (N := 2) g (root false) (first (N := 1) g) (first (N := 0) (g.lower true (α true)))

theorem Decays.improve (h : Decays r (N + 4) fun _ : Unit => f) (t : IsType c ε f) (neg : r ≤ 0) (neg' : r' ≤ 0) (le : r - 1 ≤ r') (no : ∀ x ∈ exponents c ε, x ∉ Icc r' r) :
    Decays r' N fun _ : Unit => f := by
  induction N generalizing f with
  | succ N i => exact ⟨i h.1 t, fun e a b => ⟨i (h.2 ..).1 (t.left (leftF_mem_envelope e a b)), i (h.2 ..).2 (t.right ..)⟩⟩
  | zero =>
    let K := Matrix.unitaryGroup (Fin 2) ℂ
    have b (U : K) := entry_norm_bound_of_unitary U.2
    obtain ⟨C, p, bound⟩ := (h.translate (κ := {x : K × K // x.1.1.det * x.2.1.det = 1}) (s := (Unitary.toUnits ·.1.1)) (t := (Unitary.toUnits ·.1.2)) neg (·.2)
      fun i _ _ => ⟨⟨b i.1.1 .., b i.1.1⁻¹ ..⟩, b i.1.2 .., b i.1.2⁻¹ ..⟩).improve_torus (fun _ => t.map (Capelli.capAt_translate _ _ · _) (scalar_translate ..)) neg le no
    refine ⟨C / 5 ^ (2 * r'), by positivity, fun _ g m => ?_⟩
    obtain ⟨a, pos, anti, prod, U, u, V, v, e⟩ := exists_cartan (k := 1) ⟨of g, m⟩
    rw [Finset.prod_range_succ, Finset.prod_range_one] at prod
    have one : 1 ≤ a 0 := by nlinarith [anti zero_le_one, pos 1]
    have eq : torus (2 * log (a 0) : ℝ) = ![![(a 0 : ℂ), 0], ![0, a 1]] := by
      simp [torus, Complex.exp_neg, ← Complex.ofReal_exp, exp_log (pos 0), eq_inv_of_mul_eq_one_right prod]
    replace e : of g = U * of (torus (2 * log (a 0) : ℝ)) * V := e.trans (by rw [eq, Matrix.diagonal_fin_two]; rfl)
    have top : 1 + ‖g‖ ≤ 5 * a 0 := by
      grw [Decays.norm_le_mul (b ⟨U, u⟩) (b ⟨V, v⟩) e, eq, show ‖![![(a 0 : ℂ), 0], ![0, a 1]]‖ ≤ a 0 by
        simp [pi_norm_le_iff_of_nonneg, (pos 0).le, abs_of_pos (pos _), anti zero_le_one]]; linarith
    refine le_of_eq_of_le (congrArg (‖f ·‖) e) ((bound ⟨(⟨U, u⟩, ⟨V, v⟩), by simpa [det_torus, m] using congrArg Matrix.det e.symm⟩ _ (mul_nonneg two_pos.le (log_nonneg one))).trans ?_)
    grw [div_mul_eq_mul_div, mul_div_assoc, ← div_rpow (by positivity) (by simp), ← rpow_le_rpow_of_nonpos (by positivity) ((div_le_iff₀' (by simp)).2 top) (by linarith),
      rpow_def_of_pos (pos 0), Complex.ofReal_re]; apply le_of_eq; congr 2; ring

theorem Decays.eq_zero_of_exponents (h : Decays r 7 fun _ : Unit => f) (t : IsType c ε f) (neg : r < 0) (no : ∀ x ∈ exponents c ε, x ∉ Icc (-1) r) (s z) : f (cell s z) = 0 := by
  choose β root using fun e => exists_root (c e)
  have fin : (exponents c ε).Finite := ((Set.Finite.pi' (t := fun e => {β e, -1 - β e}) (by simp)).image _).subset fun _ ⟨α, h, _, e⟩ =>
    ⟨α, fun e => by have := h e; have := root e; grind, e⟩
  obtain ⟨r', m, miss⟩ := (Eventually.and (Ioo_mem_nhdsLT (show r - 1 < -1 by linarith)) ((fin.eventually_all (p := fun x r' => x ∉ Icc r' r)).2 fun x m =>
    (not_and_or.1 (no x m)).elim (fun l => ((lt_mem_nhds (not_le.1 l)).filter_mono nhdsWithin_le_nhds).mono fun _ l m => l.not_ge m.1) fun l => .of_forall fun _ m => l m.2)).exists
  exact Decays.eq_zero (d := -1 - r') (by rw [sub_sub_cancel]; exact h.improve t neg.le (by linarith [m.2]) m.1.le miss) (sub_pos.2 m.2) t.1 s z

end FormsAsCovers.Summit.Tempered.Coef
