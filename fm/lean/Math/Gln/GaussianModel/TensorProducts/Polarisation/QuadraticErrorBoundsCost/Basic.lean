import Gln.GaussianModel.TensorProducts.Polarisation.QuadraticErrorBoundsCost.Rules

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Real Finset

variable {I P A : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {H K V Y Z g u : P → ℝ} {x y : Cls P} {γ γ' q k : ℝ} {S : Set P}

namespace IsPolarisationBoundedCost

theorem half_succ (n : I → ℕ) : half n - 1 + 1 = half n := by simp [half, add_comm]

variable (P) in
def power : ℕ := (Setting.signed P).choose

variable (P) in
def nefClasses : Submonoid (Cls P) := .closure (cl '' {H | IsConvex H})

theorem nef (h : IsConvex H) : cl H ∈ nefClasses P := Submonoid.subset_closure ⟨H, h, rfl⟩

theorem exists_prod {s : Set (P → ℝ)} (h : x ∈ Submonoid.closure (cl '' s)) : ∃ (k : ℕ) (u : Fin k → _), (∀ i, u i ∈ s) ∧ x = ∏ i, cl (u i) := by
  induction h using Submonoid.closure_induction_left with
  | one => exact ⟨0, 0, by simp⟩
  | mul_left _ m _ _ h => obtain ⟨⟨v, a, rfl⟩, k, u, b, rfl⟩ := And.intro m h; exact ⟨k + 1, Fin.cons v u, Fin.cases a b, by simp [Fin.prod_univ_succ]⟩

theorem deg_nonneg (d : IsDivisor V) (z : ∀ p, 0 ≤ V p) (m : x ∈ nefClasses P) : 0 ≤ (deg (cl V * x)).re := by
  obtain ⟨_, _, c, rfl⟩ := exists_prod m; exact Setting.nonneg d z c

theorem deg_mono (d : IsDivisor V) (e : IsDivisor u) (l : ∀ p, V p ≤ u p) (m : x ∈ nefClasses P) : (deg (cl V * x)).re ≤ (deg (cl u * x)).re := by
  simpa [cl_sub, sub_mul] using deg_nonneg (e.sub d) (fun p => sub_nonneg.2 (l p)) m

theorem deg_pow_mono (d : IsConvex H) (e : IsConvex K) (l : ∀ p, H p ≤ K p) (m : x ∈ nefClasses P) (j : ℕ) : (deg (cl H ^ j * x)).re ≤ (deg (cl K ^ j * x)).re := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have a := ih (mul_mem (nef d) m)
    have b := deg_mono d.isDivisor e.isDivisor l (mul_mem (pow_mem (nef e) j) m)
    ring_nf at a b ⊢; exact a.trans b

theorem deg_smul (q : ℝ) (x : Cls P) : (deg ((q : ℂ) • x)).re = q * (deg x).re := by rw [map_smul]; exact Complex.re_ofReal_mul ..

def vol (g : P → ℝ) : ℝ := (deg (cl g ^ (2 * half n))).re

theorem vol_nonneg (c : IsConvex g) : 0 ≤ vol g := by simpa [vol] using Setting.nonneg_convex (k := 2 * half n) fun _ => c

theorem deg_le {a b d e : ℝ} (c : IsConvex g) (v : IsDivisor V) (y : IsConvex Y) (k : IsConvex K) (h : IsConvex H) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d) (e0 : 0 ≤ e)
    (lv : ∀ p, V p ≤ a * g p) (ly : ∀ p, Y p ≤ b * g p) (lk : ∀ p, K p ≤ d * g p) (lh : ∀ p, H p ≤ e * g p) :
    (deg (cl V * cl Y * cl K ^ (half n - 1) * cl H ^ (half n - 1))).re ≤ a * b * d ^ (half n - 1) * e ^ (half n - 1) * vol g := by
  rw [vol, ← deg_smul]
  obtain ⟨m, eq⟩ : ∃ m, half n = m + 1 := ⟨_, (half_succ n).symm⟩
  rw [eq, Nat.add_sub_cancel]
  have x := nef (c.const_mul a0)
  have x' := mul_mem x (nef (c.const_mul b0))
  have p := mul_mem (pow_mem (nef k) m) (pow_mem (nef h) m)
  have s₁ := deg_mono v (c.const_mul a0).isDivisor lv (mul_mem (nef y) p)
  have s₂ := deg_mono y.isDivisor (c.const_mul b0).isDivisor ly (mul_mem x p)
  have s₃ := deg_pow_mono k (c.const_mul d0) lk (mul_mem x' (pow_mem (nef h) m)) m
  have s₄ := deg_pow_mono h (c.const_mul e0) lh (mul_mem x' (pow_mem (nef (c.const_mul d0)) m)) m
  simp only [cl_mul, Algebra.smul_def (R := ℂ), Complex.ofReal_mul, Complex.ofReal_pow, map_mul, map_pow] at *
  ring_nf at s₁ s₂ s₃ s₄ ⊢
  linarith

end IsPolarisationBoundedCost

def IsPolarisationBoundedCost (H : P → ℝ) (γ : ℝ) (y : Cls P) : Prop := ∃ (A : Type) (_ : Fintype A) (α : A → ℂ) (D : A → P → ℝ) (Q : A → Fin (half n) → P → ℝ) (w : A → ℝ),
  (∀ a, 2 ≤ w a) ∧ ∑ a, (w a)⁻¹ ≤ 1 ∧ (∀ a, Admissible H (D a) (Q a)) ∧ Cls.part (1 + half n) y = ∑ a, α a • (cl (D a) * ∏ i, cl (Q a i)) ∧
  ∑ a, w a ^ IsPolarisationBoundedCost.power P * ‖α a‖ ^ 2 * (deg (cl (D a) * (∏ i, cl (Q a i)) * cl H ^ (half n - 1))).re ≤ γ

namespace IsPolarisationBoundedCost

theorem sign (c : IsConvex H) (g : x ∈ grade P (half n)) (m : x ∈ dominated H (half n)) : IsPolarisationBoundedCost H γ (cl H * x) → -γ ≤ (-1) ^ half n * (deg (x * star x)).re
  | ⟨_, _, _, _, _, _, a, b, d, e, l⟩ => (neg_le_neg l).trans <| (Setting.signed P).choose_spec a b c m d <| by
    rwa [Cls.part_of_mem (mul_mem_grade (cl_mem_grade c.isDivisor) g), ite_eq_left rfl] at e

theorem congr (h : IsPolarisationBoundedCost H γ x) (e : x = y) : IsPolarisationBoundedCost H γ y := e ▸ h
theorem of_eq (h : IsPolarisationBoundedCost H γ x) (e : ∀ p, H p = K p) : IsPolarisationBoundedCost K γ x := funext e ▸ h
theorem le (h : IsPolarisationBoundedCost H γ x) (k : γ ≤ γ') : IsPolarisationBoundedCost H γ' x := let ⟨A, f, α, D, Q, w, a, b, d, e, l⟩ := h; ⟨A, f, α, D, Q, w, a, b, d, e, l.trans k⟩
theorem of_part (e : Cls.part (1 + half n) x = 0) (z : 0 ≤ γ) : IsPolarisationBoundedCost H γ x := ⟨Empty, inferInstance, 0, 0, 0, 0, by simpa [e]⟩

theorem smul (c : ℂ) : IsPolarisationBoundedCost H γ x → IsPolarisationBoundedCost H (‖c‖ ^ 2 * γ) (c • x)
  | ⟨A, f, α, D, Q, w, a, b, d, e, l⟩ => ⟨A, f, (c * α ·), D, Q, w, a, b, d, by simp [e, smul_sum, mul_smul], by
    grw [← l, mul_sum]; exact sum_le_sum fun a _ => by rw [norm_mul]; linarith⟩

theorem sum [Fintype A] {γ : A → ℝ} {y : A → Cls P} (h : ∀ a, IsPolarisationBoundedCost H (γ a) (y a)) (one : 1 ≤ k) (card : Fintype.card A ≤ k) :
    IsPolarisationBoundedCost H (k ^ power P * ∑ a, γ a) (∑ a, y a) := by
  choose B f α D Q w two total ad e l using h
  refine ⟨Σ a, B a, inferInstance, fun x => α _ x.2, fun x => D _ x.2, fun x => Q _ x.2, fun x => k * w _ x.2, fun x => by nlinarith [two _ x.2], ?_,
    fun _ => ad .., by simp [e, Fintype.sum_sigma], ?_⟩
  · simp only [Fintype.sum_sigma, mul_inv, ← mul_sum]
    exact inv_mul_le_one_of_le₀ ((sum_le_sum fun a _ => total a).trans (by simpa)) (by positivity)
  · grw [← sum_le_sum fun a _ => l a]; simp only [Fintype.sum_sigma, mul_sum, mul_pow, mul_assoc, le_rfl]

theorem add (a : IsPolarisationBoundedCost H γ x) (b : IsPolarisationBoundedCost H γ' y) : IsPolarisationBoundedCost H (2 ^ power P * (γ + γ')) (x + y) := by
  simpa using sum (γ := ![γ, γ']) (y := ![x, y]) (Fin.forall_fin_two.2 ⟨a, b⟩) one_le_two (by simp)

theorem sub (a : IsPolarisationBoundedCost H γ x) (b : IsPolarisationBoundedCost H γ y) : IsPolarisationBoundedCost H (2 ^ (power P + 1) * γ) (x - y) := ((a.add (b.smul (-1))).le (le_of_eq (by simp; ring))).congr (by module)

theorem sums {S : Set (Cls P)} (s : Sums S k y) (z : 0 ≤ γ) (h : 1 ≤ k → ∀ x ∈ S, IsPolarisationBoundedCost H γ x) : IsPolarisationBoundedCost H (big k ^ (power P + 3) * γ) y := by
  obtain ⟨A, _, c, y, card, l, m, rfl⟩ := ((s.mono' (T := {x | IsPolarisationBoundedCost H γ x}) h).le (le_big k)).exists_sum
  refine (sum (fun a => (IsPolarisationBoundedCost.smul (c a) (m a)).le (γ' := big k ^ 2 * γ) (by grw [l])) (one_le_big k) card).le ?_
  have := big_pos k
  grw [sum_const, nsmul_eq_mul, card_univ, card]; exact le_of_eq (by ring)

theorem scale (pos : 0 < q) : IsPolarisationBoundedCost (fun p => q * H p) γ y → IsPolarisationBoundedCost H (q ^ 2 * γ) y := by
  rintro ⟨A, f, α, D, Q, w, two, total, ad, e, l⟩
  have z := (inv_pos.2 pos).le
  have back (p) := inv_mul_cancel_left₀ pos.ne' (H p)
  have s (a) : cl (fun p => q⁻¹ * D a p) * ∏ i, cl (fun p => q⁻¹ * Q a i p) = ((q⁻¹ ^ (half n + 1) : ℝ) : ℂ) • (cl (D a) * ∏ i, cl (Q a i)) := by
    simp only [cl_mul, prod_smul, prod_const, card_fin, smul_mul_smul, ← pow_succ', Complex.ofReal_pow]
  refine ⟨A, f, fun a => α a * (q ^ (half n + 1) : ℝ), fun a p => q⁻¹ * D a p, fun a i p => q⁻¹ * Q a i p, w, two, total,
    fun a => ⟨fun p => mul_nonneg z ((ad a).1 p), ((ad a).2.const_mul z).congr back fun _ => rfl, fun i => ?_⟩, e.trans (sum_congr rfl fun a _ => ?_), ?_⟩
  · obtain ⟨c, _, r, x, y⟩ := (ad a).3 i
    exact ⟨c.const_mul z, _, r.const_mul z, fun p => by grw [← mul_add, x, back], fun p n => by rw [← mul_add, y p (right_ne_zero_of_mul n), back]⟩
  · rw [s, smul_smul, mul_assoc, ← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ pos.ne']; simp
  grw [← l, mul_sum]
  refine sum_le_sum fun a _ => le_of_eq ?_
  rw [s, cl_mul q, smul_pow, ← Complex.ofReal_pow, smul_mul_assoc, mul_smul_comm, deg_smul, deg_smul, norm_mul, Complex.norm_real, norm_of_nonneg (by positivity),
    show half n + 1 = half n - 1 + 2 by have := half_succ n; omega, inv_pow]
  field_simp; ring

theorem split {C : ℝ} (b : Beside K V.support u) (k : IsConvex K) (l : IsConvex fun p => H p - K p) (d : IsDivisor V) (z : ∀ p, 0 ≤ V p) (m : x ∈ nefClasses P) (c : 0 ≤ C)
    (h : ∀ Y, IsConvex Y → Beside H V.support Y → IsPolarisationBoundedCost H (C * (deg (cl V * cl Y * x)).re) (cl V * cl Y * y)) :
    IsPolarisationBoundedCost H (2 ^ (power P + 1) * (C * (deg (cl V * cl K * x)).re)) (cl V * cl u * y) := by
  obtain ⟨L, dom, le, eq⟩ := b
  have key {u} (o : Dominates L u) : IsPolarisationBoundedCost H (C * (deg (cl V * cl K * x)).re) (cl V * cl (fun p => (L p + u p) / 2) * y) := by
    have a := o.1.div_const zero_le_two
    have b : IsConvex fun p => L p - (L p + u p) / 2 := (o.2.div_const zero_le_two).congr fun _ => by ring
    refine (h _ a (Beside.mono ⟨L, a.dominates.mono b, le, eq⟩ l)).le (mul_le_mul_of_nonneg_left ?_ c)
    have := deg_nonneg d z (mul_mem (nef b) m)
    rwa [cl_sub, ← mul_assoc, mul_sub, cl_mul_congr d dom.convex.isDivisor k.isDivisor eq, sub_mul, map_sub, Complex.sub_re, sub_nonneg] at this
  exact ((key dom).sub (key dom.neg)).congr (by rw [← sub_mul, ← mul_sub, ← cl_sub]; congr 3; ext; ring)

variable (P) in
def const : ℝ := (2 ^ (power P + 1)) ^ half n * 2 ^ power P

variable (P) in
theorem const_pos : 0 < const P := by unfold const; positivity

theorem product {r : ℕ} {Y : Fin r → P → ℝ} (h : IsDominatedProduct K V x) (l : IsConvex fun p => H p - K p) (y : ∀ i, IsConvex (Y i) ∧ Beside H V.support (Y i)) :
    IsPolarisationBoundedCost H (const P * (deg (cl V * (∏ i, cl (Y i)) * cl K ^ (half n - r) * cl H ^ (half n - 1))).re) (cl V * (∏ i, cl (Y i)) * x) := by
  obtain ⟨z, dom, m⟩ := h
  obtain ⟨j, u, b, rfl⟩ := exists_prod m
  have k := dom.convex
  have d : IsDivisor V := ⟨_, dom⟩
  have mem {r} {Y : Fin r → P → ℝ} (y : ∀ i, IsConvex (Y i)) (j) : (∏ i, cl (Y i)) * (cl K ^ j * cl H ^ (half n - 1)) ∈ nefClasses P :=
    mul_mem (prod_mem fun i _ => nef (y i)) (mul_mem (pow_mem (nef k) j) (pow_mem (nef ((l.add k).congr (by simp))) _))
  have pos := deg_nonneg d z (mem (y · |>.1) (half n - r))
  simp only [← mul_assoc] at pos
  by_cases! e : half n ≠ r + j
  · refine of_part ?_ (mul_nonneg (const_pos P).le pos)
    rw [Cls.part_of_mem (mul_mem_grade (mul_mem_grade (cl_mem_grade d) (prod_mem_grade fun i _ => (y i).1.isDivisor))
      (prod_mem_grade fun i _ => Beside.divisor (b i))), ite_eq_right (by simpa [add_assoc])]
  refine le (γ := (2 ^ (power P + 1)) ^ j * 2 ^ power P * _) ?_ (mul_le_mul_of_nonneg_right (by unfold const; gcongr; exacts [one_le_pow₀ one_le_two, by omega]) pos)
  rw [show half n - r = j by omega]
  clear pos m
  induction j generalizing r with
  | zero =>
    obtain rfl : half n = r := e
    exact ⟨Unit, inferInstance, 1, fun _ => V, fun _ => Y, fun _ => 2, by simp, by norm_num, fun _ => ⟨z, dom.mono l, fun i =>
      let ⟨c, L, o, a⟩ := y i; ⟨c, _, o.2, by simpa using a⟩⟩,
      by simpa using Cls.part_of_mem (mul_mem_grade (cl_mem_grade d) (prod_mem_grade (s := univ) fun i _ => (y i).1.isDivisor)) (1 + half n), by simp⟩
  | succ j ih =>
    refine ((split (C := (2 ^ (power P + 1)) ^ j * 2 ^ power P) (y := (∏ i, cl (Y i)) * ∏ i : Fin j, cl (u i.succ)) (b 0) k l d z (mem (y · |>.1) j)
      (by positivity) fun Z c s => ?_).le (le_of_eq (by ring_nf))).congr (by rw [Fin.prod_univ_succ]; ring)
    simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc] using ih (Y := Fin.cons Z Y) (Fin.cases ⟨c, s⟩ y) (u ·.succ) (b ·.succ) (by omega)

theorem term (h : IsDominatedProduct K V x) (l : IsConvex fun p => H p - K p) (c : IsConvex Y) (b : Beside H V.support Y) :
    IsPolarisationBoundedCost H (const P * (deg (cl V * cl Y * cl K ^ (half n - 1) * cl H ^ (half n - 1))).re) (cl V * cl Y * x) := by
  simpa using product (r := 1) h l fun _ => ⟨c, b⟩

theorem plain (h : IsDominatedProduct H V x) : IsPolarisationBoundedCost H (const P * (deg (cl V * cl H * cl H ^ (half n - 1) * cl H ^ (half n - 1))).re) (cl V * x) := by
  rw [mul_assoc (cl V), ← pow_succ', half_succ]
  simpa using product (H := H) (r := 0) (Y := 0) h (by simpa using IsConvex.zero) nofun

end IsPolarisationBoundedCost
end GaussianTensorProducts.Polar
