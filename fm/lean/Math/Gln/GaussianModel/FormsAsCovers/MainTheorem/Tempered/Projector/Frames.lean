import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.CasimirHomotopy

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset Matrix Asymptotics
open Capelli hiding Mat word Q
open Datum (Bd)

variable {n k : ℕ} {H : ℝ}

section

variable {A : Type*} [Ring A] [Algebra ℂ A] {L : Matrix (Fin n) (Fin n) A} {u v : Mat n}

def form (L : Fin n → Fin n → A) (u w : Fin n → ℂ) : A := ∑ a, ∑ b, (u a * w b) • L a b

theorem isGL_between (g : HasGLCommutators L) (h : u * v = 1) : HasGLCommutators (between u v L) := fun a b c d => by
  have g (a b c d) : br (L a b) (L c d) = _ := g a b c d
  have s (c : ℂ) (x y : A) : br x (c • y) = c • br x y := by simp [br, smul_sub]
  have this (u w u' w') : br (form L u w) (form L u' w') = (u ⬝ᵥ w') • form L u' w - (u' ⬝ᵥ w) • form L u w' := by
    have this (a b) : br (L a b) (form L u' w') = w' a • ∑ c, u' c • L c b - u' b • ∑ d, w' d • L a d := by
      simp [form, commutator_sum_right, s, g, smul_sub, smul_sum, smul_smul, mul_comm]
    change br (∑ a, ∑ b, (u a * w b) • L a b) _ = _
    simp only [sum_bracket, smul_bracket₂, this, smul_sub, sum_sub_distrib]
    rw [sum_comm (f := fun a b => _ • u' b • _)]; simp only [dotProduct, sum_smul]
    congr 1 <;> refine sum_congr rfl fun _ _ => ?_ <;> simp only [form, smul_sum]
    on_goal 1 => rw [sum_comm]
    all_goals exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by module
  refine (this ..).trans ?_
  change (u * v) a d • between u v L c b - (u * v) c b • between u v L a d = _
  simp [h, one_apply]

theorem between_eq : between u v L = u.map (algebraMap ℂ A) * L * v.map (algebraMap ℂ A) := by
  ext; simp only [between, of_apply, Matrix.mul_apply, map_apply, ← Algebra.commutes, ← Algebra.smul_def, smul_sum, smul_smul]; rw [sum_comm]; simp only [mul_comm]

theorem trace_between (h : u * v = 1) : ∑ i, between u v L i i = ∑ i, L i i := by
  have this (a b) : ∑ i, u i a * v b i = (1 : Mat n) b a := by simp [← mul_eq_one_comm.1 h, Matrix.mul_apply, mul_comm]
  simp only [between, of_apply]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm.trans (by simp [← sum_smul, this, one_apply])

theorem casimir_between_of_mul_eq_one (h : u * v = 1) : cas (between u v L) = cas L := by
  have : between u v L * between u v L = between u v (L * L) := by
    simp only [between_eq, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (v.map _), ← Matrix.map_mul, mul_eq_one_comm.1 h]; simp
  exact congr(∑ i, $this i i).trans (trace_between h)

theorem between_less (h : u * v = 1) (z : A) : between u v (less L z) = less (between u v L) z := by
  ext i j
  have : ∑ a, u i a * v a j = (1 : Mat n) i j := congr($h i j)
  simp [between, less, smul_sub, ← sum_smul, this, one_apply]

theorem trace_traceless (L : Fin (k + 2) → Fin (k + 2) → A) : ∑ i, traceless L i i = 0 := by
  simp only [traceless, less_apply, ite_true, sum_sub_distrib, sum_const, card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (NeZero.ne ((k + 2 : ℕ) : ℂ))]; exact sub_self _

theorem casimir_traceless_eq (L : Fin (k + 2) → Fin (k + 2) → A) : cas (traceless L) = cas (.of fun i j => L j i) - ((k + 2 : ℕ) : ℂ)⁻¹ • ((∑ i, L i i) * ∑ i, L i i) := by
  have this (z : A) : cas (less (.of L) z) = cas (.of fun i j => L j i) - z * ∑ i, L i i - (∑ i, less (.of L) z i i) * z := by
    conv_rhs => rw [cas, sum_comm]
    simp [cas, less, mul_sub, sub_mul, mul_sum, sum_mul, mul_assoc]
  rw [traceless, this, ← traceless, trace_traceless]; simp

end

theorem left_right (e) (a b c d : Fin n) : Commute (rightD e a b) (leftFormDerivation false c d) :=
  .symm <| commute_traceless (fun a b => .symm <| commute_traceless (fun c d => by
    cases e; exacts [commutator_eq_zero_iff_commute.1 ((weyl false).mem_invariants.1 ((weyl false).within.L c d) ..), (central_R (by simp) ..).L ..]) ..) ..

theorem rightD_comm {B : FormOperator n} (h : B ∈ special n) (e a b) : Commute (rightD e a b) B := by
  convert ((weyl e).commute_right (fun k l ne => (mem_special.1 h e k l ne).symm) b a).symm using 1
  simp [rightD, traceless, less, eq_comm]

theorem isGL_rightD (e) : HasGLCommutators (rightD (n := n) e) := HasGLCommutators.less (fun a b c d => ((weyl e).R_R b a d c).trans rfl) fun a b =>
  .smul_left (by simp [← commutator_eq_zero_iff_commute, sum_bracket, Weyl.R_R]) _

variable (a : Datum k H)

def cols : Mat (k + 2) := of (Fin.cons a.x.2.1 (a.b ·.succ))

def rows : Mat (k + 2) := of (Fin.cons (tau a.x) fun j => star (a.b j.succ))

def scale : Fin (k + 2) → ℂ := Fin.cons a.l (Fin.cons (a.l : ℂ)⁻¹ 1)

def lat : Mat (k + 2) := of fun j => (scale a j)⁻¹ • rows a j ᵥ* gm a.x

def lat' : Mat (k + 2) := (of fun j => scale a j • (gm a.x)⁻¹ *ᵥ cols a j)ᵀ

theorem scale_ne (j) : scale a j ≠ 0 := j.cases (lam_ne a) (·.cases (inv_ne_zero (lam_ne a)) fun _ => one_ne_zero)

theorem rows_cols (i j) : rows a i ⬝ᵥ cols a j = if i = j then 1 else 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases
  exacts [tau_p a.nat.mem, a.adapted.tau (Fin.succ_ne_zero _), a.adapted.p (Fin.succ_ne_zero _), a.adapted.orth ..]

theorem cols_rows : cols a * (rows a)ᵀ = 1 := Matrix.ext fun i j => (dotProduct_comm ..).trans ((rows_cols a j i).trans (by simp [one_apply, eq_comm]))

theorem lat_mul : lat a * lat' a = 1 := Matrix.ext fun i j => by
  change (scale a i)⁻¹ • rows a i ᵥ* gm a.x ⬝ᵥ scale a j • (gm a.x)⁻¹ *ᵥ cols a j = _
  rw [smul_dotProduct, dotProduct_smul, dotProduct_mulVec, vecMul_vecMul, gm_inv a.nat.mem, vecMul_one, rows_cols]
  obtain rfl | h := eq_or_ne i j <;> simp [*, scale_ne]

theorem gm_eq : (cols a)ᵀ * pair a.l (a.l : ℂ)⁻¹ * lat a = gm a.x := by
  have : pair a.l (a.l : ℂ)⁻¹ * lat a = rows a * gm a.x := Matrix.ext fun i j => (diagonal_mul ..).trans (mul_inv_cancel_left₀ (scale_ne a i) _)
  rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, mul_eq_one_comm.1 (Matrix.ext (rows_cols a) : rows a * (cols a)ᵀ = 1), Matrix.one_mul]

theorem beta_cols (i : Fin k) : beta a.x ⬝ᵥ cols a i.succ.succ = 0 := by
  obtain ⟨c, e⟩ := a.adapted.beta
  change _ ⬝ᵥ a.b i.succ.succ = 0
  simp [e, a.adapted.tau, a.adapted.orth, i.succ_succ_ne_one.symm]

theorem bd_cols (j) : Bd fun a : Datum k H => cols a j := j.cases (Datum.bd sym_p) fun _ => Datum.bd (Datum.sym_b _)

theorem bd_rows (j) : Bd fun a : Datum k H => rows a j := j.cases (Datum.bd sym_t) fun _ => Datum.bd (Datum.sym_b _).star

theorem bd_lat (j) : Bd fun a : Datum k H => lat a j := by
  refine j.cases ?_ (·.cases ?_ fun j => ?_)
  · convert Datum.bd (k := k) (H := H) (sym_t.vecMul sym_g) using 2 with a; exact (vecMul_smul (tau a.x) (a.l : ℂ)⁻¹ (gm a.x)).symm
  · convert Datum.bd_tiny (k := k) (H := H) using 2 with a; exact congrArg (· • star (a.b 1) ᵥ* gm a.x) (inv_inv (a.l : ℂ))
  · convert Datum.bd_flat (H := H) (Datum.sym_b j.succ.succ).star fun a => a.adapted.p (Fin.succ_ne_zero _) using 2; exact (congrArg (· • _) inv_one).trans (one_smul ℂ _)

theorem bd_det {M : Datum k H → Mat (k + 2)} (h : ∀ j, Bd (M · j)) : (fun a => (M a).det) =O[⊤] fun _ => (1 : ℝ) := by
  simp only [det_apply']
  exact .fun_sum fun s _ => .const_mul_left ((IsBigO.finsetProd fun i _ => h (s i) i).congr_right (by simp)) _

theorem det_lat' : (fun a : Datum k H => (lat' a).det) =O[⊤] fun _ => (1 : ℝ) := by
  have : (fun a : Datum k H => (gm a.x).det⁻¹) =O[⊤] fun _ => (1 : ℝ) := isBigO_top.2 ⟨H, fun a => by
    rw [norm_one, mul_one, norm_inv]; exact a.nat.size.trans' (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (norm_nonneg _))⟩
  refine (this.mul (bd_det bd_cols)).congr (fun a => ?_) (by simp)
  rw [inv_mul_eq_iff_eq_mul₀ (show (gm a.x).det ≠ 0 from a.nat.mem.2), ← det_mul, ← gm_eq, Matrix.mul_assoc, lat_mul]
  simp [pair, show (a.l : ℂ) ≠ 0 from lam_ne a]

theorem bd_lat' (j) : Bd fun a : Datum k H => lat' a j := fun i => by
  refine (det_lat'.mul (bd_det (M := fun a => (lat a).updateRow i (Pi.single j 1)) fun b c => ?_)).congr (fun a => ?_) (by simp)
  · by_cases h : b = i
    · simpa only [h, updateRow_self] using isBigO_const_const _ one_ne_zero _
    · simpa only [updateRow_ne h] using bd_lat b c
  rw [← adjugate_apply, ← smul_eq_mul, ← Matrix.smul_apply]; simp only [← inv_eq_right_inv (lat_mul a), det_nonsing_inv]; rfl

def lft : Matrix (Fin (k + 2)) (Fin (k + 2)) (FormOperator (k + 2)) := between (cols a) (rows a)ᵀ (leftFormDerivation false)

def rgt : Matrix (Fin (k + 2)) (Fin (k + 2)) (FormOperator (k + 2)) := between (lat a) (lat' a) (rightD false)

end FormsAsCovers.Summit.Tempered.Leaf
