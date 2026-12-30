import Gln.ZilberPink.SiegelEffective.ThetaStatements

set_option autoImplicit false
noncomputable section
namespace SiegelEffective
open SiegelZilberPink Matrix Complex
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords HS)
variable {g : ℕ}

namespace IsPolynomialOnReducedSet
variable {ν : Type} {φ : ν → SymmetricCoordinateSpace g → ℂ} {b b' : ℕ} {f f' : SymmetricCoordinateSpace g → ℂ}
theorem const (z : ℂ) : IsPolynomialOnReducedSet φ b fun _ => z := ⟨.C z, by simp, fun _ _ => by simp⟩
theorem var (a : ν) : IsPolynomialOnReducedSet φ 1 (φ a) := ⟨.X a, by simp, fun _ _ => by simp⟩
theorem mono (h : IsPolynomialOnReducedSet φ b f) (hb : b ≤ b' := by norm_num) : IsPolynomialOnReducedSet φ b' f := let ⟨P, h1, h2⟩ := h; ⟨P, h1.trans hb, h2⟩
theorem congr (h : IsPolynomialOnReducedSet φ b f) (e : ∀ v ∈ SiegelReducedSet g, f' v = f v) : IsPolynomialOnReducedSet φ b f' :=
  let ⟨P, h1, h2⟩ := h; ⟨P, h1, fun v hv => (e v hv).trans (h2 v hv)⟩
theorem add (h : IsPolynomialOnReducedSet φ b f) (h' : IsPolynomialOnReducedSet φ b f') : IsPolynomialOnReducedSet φ b fun v => f v + f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h3), fun v hv => by rw [map_add, ← h2 v hv, ← h4 v hv]⟩
theorem mul (h : IsPolynomialOnReducedSet φ b f) (h' : IsPolynomialOnReducedSet φ b' f') : IsPolynomialOnReducedSet φ (b + b') fun v => f v * f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P * Q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h3), fun v hv => by rw [map_mul, ← h2 v hv, ← h4 v hv]⟩
theorem const_mul₃ (z : ℂ) (h : IsPolynomialOnReducedSet φ b f) : IsPolynomialOnReducedSet φ b fun v => z * f v := ((const z : IsPolynomialOnReducedSet φ 0 _).mul h).mono (by omega)
theorem neg (h : IsPolynomialOnReducedSet φ b f) : IsPolynomialOnReducedSet φ b fun v => -f v := (h.const_mul₃ (-1)).congr fun _ _ => by ring
theorem sub (h : IsPolynomialOnReducedSet φ b f) (h' : IsPolynomialOnReducedSet φ b f') : IsPolynomialOnReducedSet φ b fun v => f v - f' v := (h.add h'.neg).congr fun _ _ => by ring
theorem sum {ι : Type} (s : Finset ι) {F : ι → SymmetricCoordinateSpace g → ℂ} (h : ∀ i, IsPolynomialOnReducedSet φ b (F i)) : IsPolynomialOnReducedSet φ b fun v => ∑ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).congr fun _ _ => by simp
  | insert a s ha ih => exact ((h a).add ih).congr fun _ _ => Finset.sum_insert ha
theorem prod {ι : Type} (s : Finset ι) {F : ι → SymmetricCoordinateSpace g → ℂ} (h : ∀ i, IsPolynomialOnReducedSet φ b (F i)) :
    IsPolynomialOnReducedSet φ (s.card * b) fun v => ∏ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 1).congr fun _ _ => by simp
  | insert a s ha ih =>
    exact (((h a).mul ih).mono (by rw [Finset.card_insert_of_notMem ha]; nlinarith)).congr fun _ _ => Finset.prod_insert ha
theorem det {n : Type} [Fintype n] [DecidableEq n] {A : SymmetricCoordinateSpace g → Matrix n n ℂ} (h : ∀ i j, IsPolynomialOnReducedSet φ b fun v => A v i j) :
    IsPolynomialOnReducedSet φ (Fintype.card n * b) fun v => (A v).det :=
  (sum Finset.univ fun σ : Equiv.Perm n => (prod Finset.univ fun i => h (σ i) i).const_mul₃ ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr
    fun _ _ => Matrix.det_apply' _
theorem rename {ν' : Type} {φ' : ν' → SymmetricCoordinateSpace g → ℂ} (e : ν → ν') (he : ∀ a, φ' (e a) = φ a) (h : IsPolynomialOnReducedSet φ b f) : IsPolynomialOnReducedSet φ' b f :=
  let ⟨P, h1, h2⟩ := h
  ⟨MvPolynomial.rename e P, (MvPolynomial.totalDegree_rename_le _ _).trans h1, fun v hv => by
    rw [h2 v hv, MvPolynomial.eval_rename]; congr 2; funext a; simp [he]⟩
end IsPolynomialOnReducedSet

namespace P
def TA (mom : GaussianMomentCalculus) (g : ℕ) : Subalgebra ℂ (ComplexVec g → ℂ) where
  carrier := {F | IsExpGrowthTestFunction F}
  mul_mem' a b := ((mom g).2.2.1 _ _ a b).2
  add_mem' a b := ((mom g).2.2.1 _ _ a b).1
  algebraMap_mem' z := (mom g).1 z
section
variable (mom : GaussianMomentCalculus)
include mom
theorem t_const (z : ℂ) : IsExpGrowthTestFunction fun _ : ComplexVec g => z := (mom g).1 z
theorem t_one : IsExpGrowthTestFunction (1 : ComplexVec g → ℂ) := (mom g).1 1
theorem t_dot (w : ComplexVec g) : IsExpGrowthTestFunction fun u => u ⬝ᵥ w := ((mom g).2.1 w).1
theorem isExpGrowthTestFunction_ez (w : ComplexVec g) : IsExpGrowthTestFunction (ez w) := ((mom g).2.1 w).2
theorem t_co (i : Fin g) : IsExpGrowthTestFunction fun u : ComplexVec g => u i := by simpa using t_dot mom (Pi.single i 1)
theorem t_mul {F F' : ComplexVec g → ℂ} (h : IsExpGrowthTestFunction F) (h' : IsExpGrowthTestFunction F') : IsExpGrowthTestFunction fun u => F u * F' u := (TA mom g).mul_mem h h'
theorem t_add {F F' : ComplexVec g → ℂ} (h : IsExpGrowthTestFunction F) (h' : IsExpGrowthTestFunction F') : IsExpGrowthTestFunction fun u => F u + F' u := (TA mom g).add_mem h h'
theorem t_sub {F F' : ComplexVec g → ℂ} (h : IsExpGrowthTestFunction F) (h' : IsExpGrowthTestFunction F') : IsExpGrowthTestFunction fun u => F u - F' u := (TA mom g).sub_mem h h'
theorem t_pow {F : ComplexVec g → ℂ} (h : IsExpGrowthTestFunction F) (k : ℕ) : IsExpGrowthTestFunction fun u => F u ^ k := (TA mom g).pow_mem h k
theorem t_sum {ι : Type} (s : Finset ι) {F : ι → ComplexVec g → ℂ} (h : ∀ i, IsExpGrowthTestFunction (F i)) : IsExpGrowthTestFunction fun u => ∑ i ∈ s, F i u := by
  have : IsExpGrowthTestFunction (∑ i ∈ s, F i) := (TA mom g).sum_mem fun i _ => h i
  convert this using 2; simp
theorem isExpGrowthTestFunction_ut (M : ℕ) (v : SymmetricCoordinateSpace g) (i : Fin g) : IsExpGrowthTestFunction (ut M v i) := t_dot mom fun j => (BB M v)⁻¹ j i
theorem mem_HS_of_mem_Rd {v : SymmetricCoordinateSpace g} (h : v ∈ SiegelReducedSet g) : v ∈ HS g := (mom g).2.2.2.1 h
theorem isHeatFunctional_weightedThetaChar (M : ℕ) (c : LevelCharacteristic g M) : IsHeatFunctional (WeightedThetaChar M c) := ((mom g).2.2.2.2.2.2.2 M c 0).1
theorem f_Th {M : ℕ} (hM : IsLargeLevel g M) (k : Fin g → ℤ) (c : SymplecticIndex g → ℕ) : IsHeatFunctional (WeightedThetaHalfLevel M k c) :=
  (mom g).2.2.2.2.2.2.1 _ _ _ (by
    have : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) hM.1
    have := Nat.le_of_dvd this hM.2
    omega)
variable {μ : (ComplexVec g → ℂ) → SymmetricCoordinateSpace g → ℂ} (hμ : IsHeatFunctional μ) {v : SymmetricCoordinateSpace g} (hv : v ∈ HS g)
include hμ
omit mom in
theorem IsHeatFunctional.const_mul₄ (z : ℂ) (F : ComplexVec g → ℂ) : μ (fun u => z * F u) v = z * μ F v := hμ.smul z F v
include hv
omit mom in
theorem IsHeatFunctional.add' {F F' : ComplexVec g → ℂ} (h : IsExpGrowthTestFunction F) (h' : IsExpGrowthTestFunction F') : μ (fun u => F u + F' u) v = μ F v + μ F' v :=
  hμ.add F F' h h' v hv
theorem IsHeatFunctional.sub' {F F' : ComplexVec g → ℂ} (h : IsExpGrowthTestFunction F) (h' : IsExpGrowthTestFunction F') : μ (fun u => F u - F' u) v = μ F v - μ F' v := by
  have := hμ.add' hv (t_sub mom h h') h'
  simp only [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm
theorem IsHeatFunctional.sum {ι : Type} (s : Finset ι) (z : ι → ℂ) {F : ι → ComplexVec g → ℂ} (h : ∀ i, IsExpGrowthTestFunction (F i)) :
    μ (fun u => ∑ i ∈ s, z i * F i u) v = ∑ i ∈ s, z i * μ (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hμ.const_mul₄ (v := v) 0 fun _ => 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hμ.add' hv (t_mul mom (t_const mom _) (h a)) (t_sum mom s fun i => t_mul mom (t_const mom _) (h i)), ih, hμ.const_mul₄]
end

theorem hh_swap_indices (M : ℕ) (v : SymmetricCoordinateSpace g) (i j : Fin g) : hh M v j i = hh M v i j := by
  have h : (mm M v)ᵀ = mm M v := by ext i j; simp [mm, mul_comm]
  have : (hh M v)ᵀ = hh M v := by simp [hh, transpose_mul, h, Matrix.mul_assoc]
  exact congrFun (congrFun this i) j

def IsDerivativeChain (F : ℕ → ℂ → ℂ) (n : ℕ) : Prop := ∀ k < n, ∀ x, HasDerivAt (F k) (F (k + 1) x) x

theorem hp {G G' : ℕ → ℂ → ℂ} (h : IsDerivativeChain G 3) (h' : IsDerivativeChain G' 3) (i j : ℕ) (s ε t : ℂ) (hi : i < 3 := by norm_num)
    (hj : j < 3 := by norm_num) : HasDerivAt (fun t => G i ((s + t) / 2) * G' j ((s + ε * t) / 2))
      ((G (i + 1) ((s + t) / 2) * G' j ((s + ε * t) / 2) + ε * (G i ((s + t) / 2) * G' (j + 1) ((s + ε * t) / 2))) / 2) t := by
  have a := (h i hi ((s + t) / 2)).comp t (((hasDerivAt_id t).const_add s).div_const 2)
  have b := (h' j hj ((s + ε * t) / 2)).comp t ((((hasDerivAt_id t).const_mul ε).const_add s).div_const 2)
  refine HasDerivAt.congr_deriv (a.mul b) ?_
  simp only [Function.comp, id]; ring

theorem deriv_eq_sum_of_eq_sum {D : Type} [Fintype D] {z : D → ℂ} {F F' : ℂ → ℂ} {P P' : D → ℂ → ℂ} (e : ∀ x, F x = ∑ d, z d * P d x)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hP : ∀ d x, HasDerivAt (P d) (P' d x) x) (x : ℂ) : F' x = ∑ d, z d * P' d x :=
  (hF x).unique (by rw [funext e]; exact HasDerivAt.fun_sum fun d _ => (hP d x).const_mul (z d))

theorem key {D : Type} [Fintype D] (z : D → ℂ) {a b : ℕ → ℂ → ℂ} {G G' : D → ℕ → ℂ → ℂ} (K : ℂ) (ha : IsDerivativeChain a 4)
    (hb : IsDerivativeChain b 4) (hG : ∀ d, IsDerivativeChain (G d) 3) (hG' : ∀ d, IsDerivativeChain (G' d) 3) (b0 : b 0 0 = 1) (b2 : b 2 0 = 0)
    (e : ∀ s t, a 0 s * b 0 t * K = ∑ d, z d * (G d 0 ((s + t) / 2) * G' d 0 ((s + -1 * t) / 2))) :
    a 2 0 * K = ∑ d, z d * (G d 1 0 * G' d 1 0) ∧ a 3 0 * K = ∑ d, z d * ((G d 2 0 * G' d 1 0 + G d 1 0 * G' d 2 0) / 2) ∧
      a 4 0 * K = ∑ d, z d * ((G d 3 0 * G' d 1 0 + 2 * (G d 2 0 * G' d 2 0) + G d 1 0 * G' d 3 0) / 4) := by
  have I2 := fun s => deriv_eq_sum_of_eq_sum (deriv_eq_sum_of_eq_sum (e s) (fun t => ((hb 0 (by norm_num) t).const_mul _).mul_const K)
    fun d t => hp (hG d) (hG' d) 0 0 s (-1) t) (fun t => ((hb 1 (by norm_num) t).const_mul _).mul_const K)
    (fun d t => ((hp (hG d) (hG' d) 1 0 s (-1) t).fun_add ((hp (hG d) (hG' d) 0 1 s (-1) t).const_mul _)).div_const 2) 0
  have J0 : ∀ s, a 0 s * K = ∑ d, z d * (G d 0 ((0 + s) / 2) * G' d 0 ((0 + 1 * s) / 2)) := fun s => by
    simpa [b0] using e s 0
  have A := fun k hk s => (ha k hk s).mul_const K
  have J2 := deriv_eq_sum_of_eq_sum (deriv_eq_sum_of_eq_sum J0 (A 0 (by norm_num)) fun d t => hp (hG d) (hG' d) 0 0 0 1 t) (A 1 (by norm_num))
    fun d t => ((hp (hG d) (hG' d) 1 0 0 1 t).fun_add ((hp (hG d) (hG' d) 0 1 0 1 t).const_mul _)).div_const 2
  have O : ∀ s, a 2 s * K = ∑ d, z d * (G d 1 ((0 + s) / 2) * G' d 1 ((0 + 1 * s) / 2)) := fun s => by
    have h1 := I2 s
    have h2 := J2 s
    simp only [zero_add, one_add_one_eq_two, b2, mul_zero, zero_mul, add_zero, one_mul] at h1 h2 ⊢
    rw [h2, ← sub_zero (∑ d, _), h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have O1 := deriv_eq_sum_of_eq_sum O (A 2 (by norm_num)) fun d t => hp (hG d) (hG' d) 1 1 0 1 t
  have O2 := deriv_eq_sum_of_eq_sum O1 (A 3 (by norm_num))
    (fun d t => ((hp (hG d) (hG' d) 2 1 0 1 t).fun_add ((hp (hG d) (hG' d) 1 2 0 1 t).const_mul _)).div_const 2) 0
  refine ⟨by simpa using O 0, by simpa using O1 0, O2.trans (Finset.sum_congr rfl fun d _ => ?_)⟩
  simp only [zero_add, mul_zero, zero_div, one_mul]; ring

def pr (a b : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => a 0 x * b 0 x
  | 1, x => a 1 x * b 0 x + a 0 x * b 1 x
  | 2, x => a 2 x * b 0 x + 2 * (a 1 x * b 1 x) + a 0 x * b 2 x
  | _ + 3, x => a 3 x * b 0 x + 3 * (a 2 x * b 1 x) + 3 * (a 1 x * b 2 x) + a 0 x * b 3 x
theorem IsDerivativeChain.pr {a b : ℕ → ℂ → ℂ} (ha : IsDerivativeChain a 4) (hb : IsDerivativeChain b 4) : IsDerivativeChain (pr a b) 3 := by
  intro k hk x
  have m := fun i j (hi : i < 4) (hj : j < 4) => (ha i hi x).fun_mul (hb j hj x)
  interval_cases k
  · exact m 0 0 (by norm_num) (by norm_num)
  · refine HasDerivAt.congr_deriv ((m 1 0 (by norm_num) (by norm_num)).fun_add (m 0 1 (by norm_num) (by norm_num))) ?_
    simp only [P.pr]; ring
  · refine HasDerivAt.congr_deriv (((m 2 0 (by norm_num) (by norm_num)).fun_add ((m 1 1 (by norm_num) (by norm_num)).const_mul 2)).fun_add
      (m 0 2 (by norm_num) (by norm_num))) ?_
    simp only [P.pr]; ring

def ga (h T : ℂ) (f : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => exp (-h * x ^ 2 / 2) * f 0 x / T
  | 1, x => exp (-h * x ^ 2 / 2) * (f 1 x - h * x * f 0 x) / T
  | 2, x => exp (-h * x ^ 2 / 2) * (f 2 x - 2 * h * x * f 1 x + (h ^ 2 * x ^ 2 - h) * f 0 x) / T
  | 3, x => exp (-h * x ^ 2 / 2) * (f 3 x - 3 * h * x * f 2 x + 3 * (h ^ 2 * x ^ 2 - h) * f 1 x +
      (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 0 x) / T
  | _ + 4, x => exp (-h * x ^ 2 / 2) * (f 4 x - 4 * h * x * f 3 x + 6 * (h ^ 2 * x ^ 2 - h) * f 2 x +
      4 * (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 1 x + (h ^ 4 * x ^ 4 - 6 * h ^ 3 * x ^ 2 + 3 * h ^ 2) * f 0 x) / T
theorem IsDerivativeChain.ga (h T : ℂ) {f : ℕ → ℂ → ℂ} (hf : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x) : IsDerivativeChain (ga h T f) 4 := by
  intro k hk x
  have e := (((hasDerivAt_pow 2 x).const_mul (-h)).div_const 2).cexp
  have x1 := fun c : ℂ => (hasDerivAt_id' x).const_mul c
  have x2 := ((hasDerivAt_pow 2 x).const_mul (h ^ 2)).sub_const h
  have x3 := (x1 (3 * h ^ 2)).fun_sub ((hasDerivAt_pow 3 x).const_mul (h ^ 3))
  interval_cases k
  · refine HasDerivAt.congr_deriv ((e.fun_mul (hf 0 x)).div_const T) ?_
    simp only [P.ga]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((hf 1 x).fun_sub ((x1 h).fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.ga]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul (((hf 2 x).fun_sub ((x1 (2 * h)).fun_mul (hf 1 x))).fun_add (x2.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.ga]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((((hf 3 x).fun_sub ((x1 (3 * h)).fun_mul (hf 2 x))).fun_add
      ((x2.const_mul 3).fun_mul (hf 1 x))).fun_add (x3.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.ga]; push_cast; ring

end P
end SiegelEffective
