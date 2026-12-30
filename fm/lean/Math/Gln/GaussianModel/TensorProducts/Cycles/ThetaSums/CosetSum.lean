import Gln.GaussianModel.TensorProducts.Cycles.ThetaSums.Kernel
import Gln.GaussianModel.TensorProducts.Lattice
import Gln.GaussianModel.AllRanks.Zeros.SparseCounting

noncomputable section
namespace GaussianTensorProducts.Cycle.Sample
open Grand Grand.Limit Finset Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n M : ℕ} {y μ e : ℝ} {c g u t A : Mat n} {j k : Fin n} {x : Fin n → ℝ}

theorem negligible_ker : Negligible (fun x : Fin n → ℝ => ‖x‖) fun x => ∏ k, ker (x k) := fun K => ⟨2 ^ K * ∏ _ : Fin n, Schwartz.size K ker, fun x => by
  have o (s : Finset (Fin n)) : 1 ≤ ∏ k ∈ s, (1 + ‖x k‖) := prod_induction _ _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl (by simp)
  have l : ‖x‖ ≤ ∏ k, (1 + ‖x k‖) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
    grw [← mul_prod_erase _ _ (mem_univ k), ← o]; simp
  have : big ‖x‖ ≤ 2 * ∏ k, (1 + ‖x k‖) := max_le (by linarith [o univ]) (by linarith [o univ, abs_norm x])
  grw [pow_le_pow_left₀ (big_pos _).le this, mul_pow, mul_assoc, norm_prod, ← prod_pow, ← prod_mul_distrib]
  gcongr; exact Schwartz.apply_le_size ..⟩

theorem summable_ker (inj : Function.Injective A.mulVec) (b : Fin n → ℝ) : Summable fun v : Fin n → ℤ => ∏ k, ker ((A *ᵥ (v ·) + b) k) := by
  obtain ⟨K, -, h⟩ := A.mulVecLin.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 inj)
  refine ((negligible_ker.comp fun v : Fin n → ℤ => A *ᵥ (v ·) + b).trans ?_).summable (Zero.counted_int _)
  refine .of_le (b := fun v => K * (‖A *ᵥ (v ·) + b‖ + ‖b‖)) (.mul (.const _) (.add .self (.const _))) fun v => ?_
  grw [← norm_le_add_norm_add, norm_norm]
  exact ZeroHomClass.bound_of_antilipschitz _ h (v ·)

theorem hasSum_pi {X : Fin n → Type} {f : ∀ j, X j → ℂ} {a : Fin n → ℂ} (h : ∀ j, HasSum (f j) (a j)) :
    HasSum (fun v : ∀ j, X j => ∏ j, f j (v j)) (∏ j, a j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have k := ih fun j => h j.succ
    have s := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    rw [← (Fin.consEquiv X).hasSum_iff]
    simpa [Function.comp_def, Fin.prod_univ_succ] using (h 0).mul k s

def high (j : ℕ) (x : Fin n → ℝ) (l : Fin n) : ℝ := if l < j then 0 else x l

def pad {j : ℕ} (v : Fin j → ℤ) (l : Fin n) : ℤ := if h : l < j then v ⟨l, h⟩ else 0

theorem hasSum_pad {F : (Fin n → ℝ) → ℂ} {C : Fin n → ℂ} (un : IsUnipotent u) (s : ∀ x, Summable fun v : Fin n → ℤ => F (x + (M : ℝ) • u *ᵥ (v ·)))
    {i : ℕ} (le : i ≤ n) (step : ∀ l : Fin n, l < i → ∀ x, HasSum (fun z : ℤ => F (high (l + 1) x + Pi.single l (x l + M * z))) (C l * F (high (l + 1) x))) (x) :
    HasSum (fun v : Fin i → ℤ => F (x + (M : ℝ) • u *ᵥ (pad v ·))) ((∏ l : Fin n, if l < i then C l else 1) * F (high i x)) := by
  induction i generalizing x with
  | zero => simp [pad, ← Pi.zero_def, show high 0 x = x from funext fun _ => by simp [high]]
  | succ i ih =>
    let l : Fin n := ⟨i, le⟩
    obtain ⟨a, h⟩ := (s x).comp_injective (i := pad (j := i + 1)) fun v w e => funext fun k => by
      simpa only [pad, Fin.val_castLE, k.2, dite_true] using congrFun e (k.castLE le)
    refine h.summable.hasSum_iff.2 (h.tsum_eq.trans ?_)
    refine (((Fin.snocEquiv fun _ => ℤ).hasSum_iff.2 h).prod_fiberwise fun z => ?_).unique ((step l i.lt_succ_self x).mul_left
      (∏ l : Fin n, if l < i then C l else 1)) |>.trans ?_
    · convert ih (by omega) (fun l h => step l (by omega)) (x + (M : ℝ) • u *ᵥ Pi.single l (z : ℝ)) using 2 with v
      · rw [add_assoc, ← smul_add, ← mulVec_add]
        refine congrArg (fun v => F (x + (M : ℝ) • u *ᵥ v)) (funext fun k => ?_)
        obtain a | a | a := lt_trichotomy k.1 i
        · simp [pad, Fin.snoc, Fin.ext_iff, l, a, a.le, a.ne]
        · simp [pad, Fin.snoc, Pi.single_apply, Fin.ext_iff, l, a]
        simp [pad, Fin.ext_iff, l, a.not_ge, a.not_gt, a.ne']
      congr 1; ext k
      have := un.2 l; have := @un.1 k l
      simp only [high, Pi.add_apply, Pi.smul_apply, mulVec, dotProduct_single, smul_eq_mul, Pi.single_apply, id] at *
      grind
    rw [← mul_assoc, ← Fintype.prod_ite_eq' l C, ← prod_mul_distrib]
    congr! 2 with k; grind

theorem hasSum_line {ν b : Fin n → ℝ} (zero : (A *ᵥ x) j = b j) (m : 0 < M) (pos : 0 < A j j) (le : A j j * M ≤ 1)
    (small : |ν j| + ∑ k ∈ univ.erase j, |A k j| ≤ A j j / 4) (a : ℝ) : letI F x := ee (ν ⬝ᵥ x) * ∏ k, ker ((A *ᵥ x - b) k)
    HasSum (fun z : ℤ => F (x + Pi.single j (a + M * z))) ((A j j * M * ker 0)⁻¹ * F x) := by
  have p := pos.ne'
  have e (s k) : (A *ᵥ (x + Pi.single j s) - b) k = (A *ᵥ x - b) k + A k j * s := by simp [mulVec_add]; ring
  have o : (A *ᵥ x - b) j = 0 := sub_eq_zero.2 zero
  convert ((Narrow.prod (univ.erase j) (A *ᵥ x - b) fun k => A k j / A j j).hasSum (ν := ν j / A j j) (A j j * a) (by positivity) le (by
    simp only [abs_div, abs_of_pos pos, ← sum_div, ← add_div, div_le_iff₀ pos]; linarith)).mul_left (ee (ν ⬝ᵥ x)) using 1
  · ext z
    have k (r) : r / A j j * (A j j * a + A j j * M * z) = r * (a + M * z) := by field_simp
    simp only [e, k, dotProduct_add, dotProduct_single, additiveChar_add, ← mul_prod_erase _ _ (mem_univ j), o]
    ring_nf
  have := ker_ne
  simp only [← mul_prod_erase _ _ (mem_univ j), o, mul_zero, add_zero]; push_cast; field_simp

variable (n y) in
structure Tiny : Prop where
  pos : 0 < y
  le : 100 * (n + 1) * y ≤ 1

variable (n y) in
def eps (j : ℕ) : ℝ := y ^ 10 * (y ^ 10) ^ (n - j)

variable (y) in
def rate (j : Fin n) : ℝ := (y ^ 3 * eps n y (j + 1))⁻¹

namespace Tiny
variable (h : Tiny n y)
include h

theorem small : y ≤ 1 / 100 := by nlinarith [h.le, h.pos, n.cast_nonneg (α := ℝ)]
theorem mul_le : n * y ≤ 1 / 100 := by linarith [h.le, h.pos]
theorem pow_le {a b : ℕ} (l : a ≤ b := by simp) : y ^ b ≤ y ^ a := pow_le_pow_of_le_one h.pos.le (by linarith [h.small]) l
theorem eps_pos (j) : 0 < eps n y j := by have := h.pos; unfold eps; positivity
theorem eps_le (j) : eps n y j ≤ y ^ 10 := by rw [eps, ← pow_mul, ← pow_add]; exact h.pow_le
theorem eps_small (j) : eps n y j ≤ y := (h.eps_le j).trans ((h.pow_le (a := 1)).trans_eq (pow_one y))
theorem eps_lt {i j} (l : i < j) (k : j ≤ n) : eps n y i ≤ y ^ 10 * eps n y j := by simp only [eps, ← pow_mul, ← pow_add]; exact h.pow_le (by omega)
theorem eps_mono {i j} (l : i ≤ j) : eps n y i ≤ eps n y j := by simp only [eps, ← pow_mul, ← pow_add]; exact h.pow_le (by omega)
theorem rate_pos (j : Fin n) : 0 < rate y j := inv_pos.2 (mul_pos (pow_pos h.pos _) (h.eps_pos _))

end Tiny

def Lower (c : Mat n) : Prop := ∀ k l, k < l → c k l = 0

structure Tight (c : Mat n) : Prop where
  lower : Lower c
  le (x : Fin n → ℝ) : ‖c *ᵥ x - x‖ ≤ ‖x‖ / 2

theorem Tight.norm_le (h : Tight c) (x) : ‖c *ᵥ x‖ ≤ 2 * ‖x‖ := by linarith [h.le x, norm_sub_norm_le (c *ᵥ x) x, norm_nonneg x]
theorem Tight.le_norm (h : Tight c) (x) : ‖x‖ ≤ 2 * ‖c *ᵥ x‖ := by linarith [h.le x, norm_sub_norm_le x (c *ᵥ x), norm_sub_rev x (c *ᵥ x)]

def shape (y : ℝ) (c : Mat n) (j : Fin n) : Mat n := .of fun k l => if k < j then if k = l then y ^ 3 else 0 else if l < j then 0 else rate y j * c k l

theorem shape_mulVec : (shape y c j *ᵥ x) k = if k < j then y ^ 3 * x k else rate y j * (c *ᵥ high j x) k := by
  split_ifs with h <;> simp [shape, mulVec, dotProduct, h, high, Finset.mul_sum, mul_assoc]

theorem Tight.shape_le (h : Tight c) (s : Tiny n y) (le : ∀ l ≥ j, |x l| ≤ e) (l : j ≤ k) : |(shape y c j *ᵥ x) k| ≤ rate y j * (2 * e) := by
  have p := s.rate_pos j
  have z := (abs_nonneg _).trans (le k l)
  grw [shape_mulVec, ite_eq_right l.not_gt, abs_mul, abs_of_pos p, ← Real.norm_eq_abs, norm_le_pi_norm (c *ᵥ high j x), h.norm_le]
  gcongr
  exact (pi_norm_le_iff_of_nonneg z).2 fun l => by unfold high; split_ifs with a; exacts [by simpa, le l (not_lt.1 a)]

theorem Tight.shape_eps (h : Tight c) (s : Tiny n y) (le : ∀ l ≥ j, |x l| ≤ eps n y j) (l : j ≤ k) : |(shape y c j *ᵥ x) k| ≤ 2 * y ^ 7 :=
  (h.shape_le s (fun l a => (le l a).trans (s.eps_lt (Nat.lt_add_one _) j.2)) l).trans_eq (by have := s.pos; have := s.eps_pos (j + 1); unfold rate; field_simp)

theorem Tight.of_shape (h : Tight c) (s : Tiny n y) (le : ‖shape y c j *ᵥ x‖ ≤ e) (k) : |x k| ≤ if k < j then e / y ^ 3 else 2 * (e / rate y j) := by
  have p := s.rate_pos j
  have := s.pos
  have z := (norm_nonneg _).trans le
  simp only [pi_norm_le_iff_of_nonneg z, shape_mulVec] at le
  split_ifs with l
  · exact (le_div_iff₀' (by positivity)).2 (by simpa [l, abs_of_pos this] using le k)
  refine le_trans (by simp [high, l]) ((norm_le_pi_norm (high j x) k).trans ((h.le_norm _).trans ?_))
  gcongr
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (le_div_iff₀' p).2 ?_
  by_cases l : k < j
  · rw [show (c *ᵥ high j x) k = 0 from Fintype.sum_eq_zero (fun i => c k i * high j x i) fun i => by have := h.lower k i; unfold high; grind]; simpa
  simpa [l, abs_of_pos p] using le k

theorem Tight.injective (h : Tight c) (s : Tiny n y) : Function.Injective (shape y c j).mulVec :=
  (injective_iff_map_eq_zero (shape y c j).mulVecLin).2 fun x e => funext fun k => by simpa using h.of_shape s (norm_le_zero_iff.2 e) k

def cosetFrequency (μ : ℝ) (j l : Fin n) : ℝ := if l.1 + 1 = j then μ else 0

theorem abs_freq_dotProduct_le (z : 0 ≤ e) (le : ∀ l : Fin n, l.1 + 1 = j → |x l| ≤ e) : |cosetFrequency μ j ⬝ᵥ x| ≤ |μ| * e := by
  rw [dotProduct, Fintype.sum_eq_single ⟨j - 1, by omega⟩ fun l ne => mul_eq_zero_of_left (ite_eq_right (by grind)) _, cosetFrequency, abs_mul]
  split_ifs with h; exacts [by grw [le _ h], by simp; positivity]

def packet (y : ℝ) (c : Mat n) (μ : ℝ) (j : Fin n) (x : Fin n → ℝ) : ℂ := ee (cosetFrequency μ j ⬝ᵥ x) * ∏ k, ker ((shape y c j *ᵥ x) k)

def waves (y : ℝ) (c : Mat n) (μ : Fin n → ℝ) (t : Mat n) : ℂ := ∏ j, packet y c (μ j) j ((t - 1) · j)

structure Near (y : ℝ) (g : Mat n) : Prop where
  lower : Lower g
  le (k j : Fin n) : |(g - 1) k j| ≤ eps n y (j + 1)

theorem hasSum_column (h : Tight c) (s : Tiny n y) (near : Near y g) (un : IsUnipotent u) (pos : 0 < M) (le : M * y ≤ 1) {m : ℤ} (int : M * μ = m)
    (small : |μ| * y ≤ 1) (j : Fin n) : HasSum (fun v : Fin j → ℤ => packet y c μ j (g *ᵥ ((u · j) + (M : ℝ) • u *ᵥ (pad v ·)) - Pi.single j 1))
    (ee (cosetFrequency μ j ⬝ᵥ (u · j)) * ∏ k, if k < j then ((y ^ 3 * g k k : ℝ) * M : ℂ)⁻¹ else ker (rate y j * ((c * g) k j - c k j))) := by
  have p := s.pos
  set A := shape y c j * g
  let F x := ee ((cosetFrequency μ j ᵥ* (g - 1)) ⬝ᵥ x) * ∏ k, ker ((A *ᵥ x - shape y c j *ᵥ Pi.single j 1) k)
  have row {k} (l) (a : k < j) : A k l = y ^ 3 * g k l := (shape_mulVec (x := (g · l))).trans (ite_eq_left a)
  have dia (k) : 1 / 2 ≤ g k k ∧ g k k ≤ 2 := by
    have : |g k k - 1| ≤ y := by simpa using (near.le k k).trans (s.eps_small _)
    constructor <;> linarith [abs_le.1 this, s.small]
  have inj : Function.Injective (g * u).mulVec := mulVec_injective_of_det_ne_zero <| by
    rw [det_mul, det_of_isUpperTriangular un.1, det_of_isLowerTriangular g fun _ _ => near.lower _ _]
    simpa [un.2] using (prod_pos (s := univ) fun k _ => one_half_pos.trans_le (dia k).1).ne'
  have key := hasSum_pad (M := M) (F := F) (C := fun l => (A l l * M * ker 0)⁻¹) un (fun x => ?_) j.2.le (fun l a x => hasSum_line ?_ pos ?_ ?_ ?_ _) (u · j)
  · convert key.mul_left (ee (cosetFrequency μ j ⬝ᵥ (u · j))) using 2 with v
    · have : cosetFrequency μ j ⬝ᵥ ((M : ℝ) • u *ᵥ (pad v ·)) = (∑ l : Fin n, if l.1 + 1 = j then m * pad v l else 0 : ℤ) := by
        push_cast
        refine sum_congr rfl fun l _ => ?_
        unfold cosetFrequency; split_ifs with a; swap; · simp
        rw [Pi.smul_apply, mulVec, dotProduct, Fintype.sum_eq_single l fun k ne => ne.lt_or_gt.elim (fun b => mul_eq_zero_of_left (un.1 b) _) fun b => by
          rw [pad, dite_eq_right (by omega)]; simp, un.2, ← int, smul_eq_mul]
        ring
      rw [← mul_one (ee (_ ⬝ᵥ (u · j))), ← additiveChar_int, ← this, ← additiveChar_add, ← dotProduct_add]
      generalize (u · j) + _ = x
      simp only [packet, F, ← mul_assoc, ← additiveChar_add, mulVec_sub, mulVec_mulVec, ← dotProduct_mulVec, sub_mulVec, one_mulVec, dotProduct_sub]
      simp [cosetFrequency, A]
    have e : high j (u · j) = Pi.single j 1 := funext fun k => by
      have := un.2 j; have := @un.1 k j; simp only [high, Pi.single_apply, id] at *; grind
    have z {k} (a : k < j) : (g - 1) k j = 0 := by simp [near.lower _ _ a, a.ne]
    have o : (cosetFrequency μ j ᵥ* (g - 1)) j = 0 := abs_nonpos_iff.1 ((abs_freq_dotProduct_le le_rfl fun l a => abs_nonpos_iff.2 (z (by omega))).trans (by simp))
    have k : A *ᵥ Pi.single j 1 - shape y c j *ᵥ Pi.single j 1 = shape y c j *ᵥ ((g - 1) · j) := by
      rw [← sub_mulVec, ← mul_sub_one, mulVec_single_one]; rfl
    have i : high j ((g - 1) · j) = ((g - 1) · j) := funext fun k => ite_eq_right_iff.2 fun a => (z a).symm
    simp only [e, F, dotProduct_single, o, zero_mul, additiveChar_zero₂, one_mul, k, shape_mulVec, i, ← prod_mul_distrib, Fin.val_fin_lt]
    refine prod_congr rfl fun k _ => ?_
    split_ifs with a
    · rw [z a, row _ a, mul_zero, mul_inv _ (ker 0), inv_mul_cancel_right₀ ker_ne]
    rw [one_mul, ← Matrix.sub_apply, ← mul_sub_one]; rfl
  · refine .of_norm_bounded (summable_ker (A := (M : ℝ) • (A * u)) (fun a b e => inj <| h.injective (j := j) s <| by
      simpa [smul_mulVec, pos.ne', A, mul_assoc] using e) (A *ᵥ x - shape y c j *ᵥ Pi.single j 1)).norm fun v => ?_
    simp only [F, norm_mul, norm_additiveChar₂, one_mul, mulVec_add, mulVec_smul, smul_mulVec, mulVec_mulVec, add_comm (A *ᵥ x), add_sub_assoc, le_rfl]
  · replace a : l < j := a
    rw [shape_mulVec, ite_eq_left a, Pi.single_eq_of_ne a.ne, mul_zero, mulVec, dotProduct]
    exact sum_eq_zero fun k _ => by have := near.lower l k; simp only [row _ a, high]; grind
  · exact row _ a ▸ mul_pos (pow_pos p _) (one_half_pos.trans_le (dia l).1)
  · grw [row _ a, (dia l).2, s.pow_le (a := 2) (b := 3)]; nlinarith [s.small]
  have ν : |(cosetFrequency μ j ᵥ* (g - 1)) l| ≤ |μ| * y ^ 10 := abs_freq_dotProduct_le (by positivity) fun k _ => (near.le k l).trans (s.eps_le _)
  have off {k} (ne : k ≠ l) : |g k l| ≤ eps n y (l + 1) := by simpa [ne] using near.le k l
  have each (k) (m : k ∈ univ.erase l) : |A k l| ≤ 2 * y ^ 7 := by
    obtain b | b := lt_or_ge k j
    · grw [row _ b, abs_mul, off (ne_of_mem_erase m), s.eps_le, s.pow_le (a := 4) (b := 10), abs_of_pos (pow_pos p _)]; linarith [pow_pos p 7]
    exact h.shape_eps s (x := (g · l)) (fun k b => (off (by omega)).trans (s.eps_mono a)) b
  grw [ν, sum_le_sum each, sum_const, nsmul_eq_mul, card_le_univ, row _ a, ← (dia l).1, s.pow_le (a := 4) (b := 7), s.pow_le (a := 5) (b := 10), Fintype.card_fin]
  linear_combination y ^ 4 * small + y ^ 3 * s.small + 2 * y ^ 3 * s.mul_le + 95 / 1000 * (pow_pos p 3).le

abbrev Upper (n : ℕ) := ∀ j : Fin n, Fin j → ℤ

def upper (M : ℕ) (V : Upper n) : Matrix (Fin n) (Fin n) ℤ := 1 + .of fun l j => M * pad (V j) l

def phase (μ : Fin n → ℝ) (u : Mat n) : ℂ := ∏ j, ee (cosetFrequency (μ j) j ⬝ᵥ (u · j))

theorem hasSum_waves {μ : Fin n → ℝ} (h : Tight c) (s : Tiny n y) (near : Near y g) (un : IsUnipotent u) (pos : 0 < M) (le : M * y ≤ 1)
    (int : ∀ j, ∃ m : ℤ, M * μ j = m) (small : ∀ j, |μ j| * y ≤ 1) : HasSum (fun V => waves y c μ (g * u * (upper M V).map Int.cast))
    (phase μ u * ∏ j, ∏ k, if k < j then ((y ^ 3 * g k k : ℝ) * M : ℂ)⁻¹ else ker (rate y j * ((c * g) k j - c k j))) := by
  rw [phase, ← prod_mul_distrib]
  refine (hasSum_pi fun j => hasSum_column h s near un pos le (int j).choose_spec (small j) j).congr_fun fun V => prod_congr rfl fun j _ => congrArg _ ?_
  have e (A : Mat n) : (A · j) = A *ᵥ Pi.single j 1 := (mulVec_single_one ..).symm
  rw [e, e u, sub_mulVec, one_mulVec, ← mulVec_smul, ← mulVec_add, mulVec_mulVec, ← mulVec_mulVec _ (g * u)]
  congr 2; ext l; simp [upper, one_apply, Pi.single_apply]

theorem unipotent_mul {K : Type*} [CommRing K] {u v : Matrix (Fin n) (Fin n) K} (a : IsUnipotent u) (b : IsUnipotent v) : IsUnipotent (u * v) :=
  ⟨a.1.mul b.1, fun i => (diag_mul_of_triangular a.1 b.1 i).trans (by rw [a.2, b.2, one_mul])⟩

def InPatch (y : ℝ) (t : Mat n) : Prop := ∃ g u, Near y g ∧ IsUnipotent u ∧ g * u = t

theorem inPatch (h : Tight c) (s : Tiny n y) (le : ∀ j, ‖shape y c j *ᵥ ((t - 1) · j)‖ ≤ y⁻¹) : InPatch y t := by
  have p := s.pos
  have q := s.eps_pos
  have few {l : ℕ} (a : l ≤ n) (j) : (l + 1) * y * eps n y j ≤ eps n y j := mul_le_of_le_one_left (q j).le (by grw [a]; linarith [s.le])
  suffices ∀ l ≤ n, ∃ g u : Mat n, IsUnipotent u ∧ g * u = t ∧ (∀ k j : Fin n, k < l → k < j → g k j = 0) ∧
      ∀ k j, |(g - 1) k j| ≤ (if k < j then (y ^ 4)⁻¹ else 0) + (l + 1) * y * eps n y (j + 1) by
    obtain ⟨g, u, un, e, z, b⟩ := this n le_rfl
    refine ⟨g, u, ⟨fun k j => z k j k.2, fun k j => ?_⟩, un, e⟩
    by_cases a : k < j
    · simpa [z k j k.2 a, a.ne] using (q _).le
    grw [b, ite_eq_right a, few le_rfl, zero_add]
  intro i lt
  induction i with
  | zero =>
    refine ⟨t, 1, ⟨blockTriangular_one, by simp⟩, mul_one t, by simp, fun k j => (h.of_shape s (le j) k).trans ?_⟩
    have := q (j + 1)
    split_ifs
    · exact le_add_of_le_of_nonneg (le_of_eq (by field_simp)) (by positivity)
    unfold rate; push_cast; rw [zero_add]; field_simp; linarith [s.small]
  | succ i ih =>
    obtain ⟨g, u, un, rfl, z, b⟩ := ih (by omega)
    let l : Fin n := ⟨i, lt⟩
    have col {k} (a : l ≤ k) : |(g - 1) k l| ≤ eps n y (l + 1) := by grw [b, ite_eq_right a.not_gt, few (by omega), zero_add]
    have dia : 1 / 2 ≤ g l l := by
      have : |g l l - 1| ≤ y := by simpa using (col le_rfl).trans (s.eps_small _)
      linarith [abs_le.1 this, s.small]
    let r j := if l < j then g l j / g l l else 0
    have gone (k j : Fin n) (a : k < i + 1) (o : k < j) : g k j - g k l * r j = 0 := by
      obtain rfl | a := (show k ≤ l from Nat.le_of_lt_succ a).eq_or_lt
      · simp only [r, ite_eq_left o]; field_simp; ring
      simp [z k j a o, z k l a a]
    refine ⟨.of fun k j => g k j - g k l * r j, (1 + .of fun k j => if k = l then r j else 0) * u, unipotent_mul ⟨fun k j a => ?_, ?_⟩ un, ?_, gone, fun k j => ?_⟩
    · simp only [Matrix.add_apply, one_apply, of_apply, id, r] at *; grind
    · simp +contextual [r]
    · rw [← mul_assoc, mul_add, mul_one]; congr 1; ext k j; simp [mul_apply, show r l = 0 from ite_eq_right (lt_irrefl l)]
    have := q (j + 1)
    rw [Matrix.sub_apply, of_apply]
    by_cases a : l < j; swap
    · rw [show r j = 0 from ite_eq_right a, mul_zero, sub_zero]; exact (b k j).trans (by gcongr; simp)
    obtain o | o := le_or_gt k l
    · rw [gone k j (Nat.lt_succ_of_le o) (o.trans_lt a), one_apply_ne (o.trans_lt a).ne, sub_zero, abs_zero]; positivity
    have x : |g k l| ≤ y ^ 10 * eps n y (j + 1) := by simpa [o.ne'] using (col o.le).trans (s.eps_lt (Nat.succ_lt_succ a) j.2)
    have w : |g l j| ≤ (y ^ 4)⁻¹ + y := by simpa [a, a.ne] using (b l j).trans (add_le_add le_rfl ((few (by omega) _).trans (s.eps_small _)))
    have : |g k l * r j| ≤ y * eps n y (j + 1) := by
      grw [show r j = _ from ite_eq_left a, abs_mul, abs_div, x, w, ← dia.trans (le_abs_self _)]
      field_simp; linarith [s.pow_le (a := 1) (b := 5), s.pow_le (a := 1) (b := 10), s.small]
    grw [sub_right_comm, abs_sub, this, ← Matrix.sub_apply, b]; push_cast; linarith

end GaussianTensorProducts.Cycle.Sample
