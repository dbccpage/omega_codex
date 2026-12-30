import Gln.GaussianModel.RankTwo.Planes.Polynomials.AdmissibleRing
import Mathlib.Algebra.Polynomial.Expand

noncomputable section
namespace RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations Maass Planes Filter Polynomial Finset
open GaussianFoundations.Motives (Qbar)

variable (q : ℕ) (c : ℤ) (f m : Qbar[X])

def coord : Qbar[X] := C (c : Qbar)⁻¹ * (X - X ^ q)

def onBasis (g : ℕ → Qbar[X]) : Qbar[X] →ₗ[Qbar] Qbar[X] := lsum fun n => LinearMap.toSpanSingleton _ _ (g n)

@[simp] theorem onBasis_X_pow (g n) : onBasis g (X ^ n) = g n := by simp [onBasis, X_pow_eq_monomial]

theorem degree_onBasis {g : ℕ → Qbar[X]} (h : ∀ n, (g n).natDegree ≤ n) : (onBasis g f).degree ≤ f.degree :=
  (degree_sum_le ..).trans <| Finset.sup_le fun n m => (degree_smul_le ..).trans ((degree_le_of_natDegree_le (h n)).trans (le_degree_of_mem_supp _ m))

theorem eq_of_X_pow (S T : Qbar[X] →ₗ[Qbar] Qbar[X]) (h : ∀ n, S (X ^ n) = T (X ^ n)) : S f = T f := by
  induction f using Polynomial.induction_on' with
  | add _ _ a b => simp [a, b]
  | monomial n a => rw [← smul_X_eq_monomial, map_smul, map_smul, h]

def ofDigitBasis : Qbar[X] →ₗ[Qbar] Qbar[X] := onBasis fun n => X ^ (n % q) * coord q c ^ (n / q)

def digit (n : ℕ) : ℤ[X] := if _ : 2 ≤ q ∧ q ≤ n then digit (n - q + 1) - C c * (X ^ q * digit (n - q)) else X ^ n

def digits : Qbar[X] →ₗ[Qbar] Qbar[X] := onBasis fun n => (digit q c n).map (Int.castRingHom _)

theorem natDegree_digit (n) : (digit q c n).natDegree ≤ n := by
  fun_induction digit q c n with
  | case1 n h a b => exact (natDegree_sub_le ..).trans (max_le (by omega) ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (by simp; omega))))
  | case2 => simp

theorem abs_coeff_digit (n) : ∀ k, |(digit q c n).coeff k| ≤ (|c| + 1) ^ n := by
  have o : 1 ≤ |c| + 1 := by simp
  fun_induction digit q c n with
  | case1 n h a b =>
    intro k
    have x : |(X ^ q * digit q c (n - q)).coeff k| ≤ (|c| + 1) ^ (n - 1) := by
      rw [coeff_X_pow_mul']; split
      · exact (b _).trans (pow_le_pow_right₀ o (by omega))
      · rw [abs_zero]; positivity
    grw [coeff_sub, coeff_C_mul, abs_sub, abs_mul, x, (a k).trans (pow_le_pow_right₀ o (show _ ≤ n - 1 by omega))]
    rw [← pow_sub_one_mul (n := n) (by omega)]; linarith
  | case2 n => intro k; rw [coeff_X_pow]; exact le_trans (by split <;> simp) (one_le_pow₀ o)

theorem degree_digits : (digits q c f).degree ≤ f.degree := degree_onBasis f fun n => natDegree_map_le.trans (natDegree_digit q c n)

variable {q c} (h : 2 ≤ q)

theorem map_comp_mul {T : Qbar[X] →ₗ[Qbar] Qbar[X]} {a b} (e : ∀ f, T (a * f) = b * T f) : T (m.comp a * f) = m.comp b * T f := by
  induction m using Polynomial.induction_on with
  | C x => simp [← smul_eq_C_mul]
  | add _ _ a b => simp [add_mul, a, b]
  | monomial n x k => rw [pow_succ', mul_left_comm, mul_comp, X_comp, mul_assoc, e, k]; simp [mul_assoc]

include h

theorem natDegree_coord_le : (coord q c).natDegree ≤ q := (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans (by simp; omega))

theorem degree_ofDigitBasis : (ofDigitBasis q c f).degree ≤ f.degree := degree_onBasis f fun n =>
  (natDegree_mul_le_of_le (natDegree_X_pow_le _) (natDegree_pow_le_of_le _ (natDegree_coord_le h))).trans (Nat.mod_add_div' ..).le

theorem ofDigitBasis_expand_mul : ofDigitBasis q c (expand _ q m * f) = m.comp (coord q c) * ofDigitBasis q c f :=
  map_comp_mul f m fun f => eq_of_X_pow f (ofDigitBasis q c ∘ₗ .mulLeft _ (X ^ q)) (.mulLeft _ (coord q c) ∘ₗ ofDigitBasis q c) fun n => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_add, ofDigitBasis, onBasis_X_pow, Nat.add_mod_left, Nat.add_div_left _ (show 0 < q by omega)]
    ring

theorem digits_X_pow_add (n) : digits q c (X ^ (q + n)) = digits q c (X ^ (n + 1)) - C (c : Qbar) * (X ^ q * digits q c (X ^ n)) := by
  simp only [digits, onBasis_X_pow]; rw [digit]; simp [h]

omit h in
theorem digits_X_pow {r} (l : r < q) : digits q c (X ^ r) = X ^ r := by rw [digits, onBasis_X_pow, digit]; simp [l.not_ge]

variable (z : c ≠ 0)
include z

theorem digits_comp_mul : digits q c (m.comp (coord q c) * f) = expand _ q m * digits q c f :=
  map_comp_mul f m fun f => eq_of_X_pow f (digits q c ∘ₗ .mulLeft _ (coord q c)) (.mulLeft _ (X ^ q) ∘ₗ digits q c) fun n => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, coord]
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, sub_mul, ← pow_add, ← pow_succ', map_sub, digits_X_pow_add h, sub_sub_cancel, ← smul_eq_C_mul,
      inv_smul_smul₀ (mod_cast z)]

theorem digits_ofDigitBasis : digits q c (ofDigitBasis q c f) = f := eq_of_X_pow f (digits q c ∘ₗ ofDigitBasis q c) .id fun n => by
  have := digits_comp_mul (X ^ (n % q)) (X ^ (n / q)) h z
  rw [digits_X_pow (Nat.mod_lt _ (by omega)), X_pow_comp, mul_comm, map_pow, expand_X, ← pow_mul, ← pow_add, Nat.div_add_mod] at this
  simpa [ofDigitBasis]

theorem ofDigitBasis_digits : ofDigitBasis q c (digits q c f) = f := eq_of_X_pow f (ofDigitBasis q c ∘ₗ digits q c) .id fun n => by
  induction n using Nat.strong_induction_on with | _ n k =>
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at *
  obtain l | l := lt_or_ge n q
  · simp [digits_X_pow l, ofDigitBasis, Nat.mod_eq_of_lt l, Nat.div_eq_of_lt l]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [digits_X_pow_add h, map_sub, ← smul_eq_C_mul, map_smul, ← expand_X q, ofDigitBasis_expand_mul _ _ h, k _ (by omega), k _ (by omega), X_comp, coord,
    mul_assoc, ← smul_eq_C_mul, smul_inv_smul₀ (mod_cast z)]
  ring

omit h z
variable {τ : Scale} {R : (τ → Qbar) → Prop} [PolyClosed R]

theorem coord_mem (p : Powers R (c : Qbar)⁻¹) : coord q c ∈ powerRing R := mul_mem p.mem (sub_mem X_mem_powerRing (pow_mem X_mem_powerRing q))

theorem isOper_ofDigitBasis (p : Powers R (c : Qbar)⁻¹) : IsOper R fun _ => ofDigitBasis q c := .of_monomials (fun _ => LinearMap.isLinear _) fun n s => by
  simpa only [ofDigitBasis, onBasis_X_pow] using (IsPoly.X_pow (s.mono (.of_forall fun _ => Nat.mod_le _ q))).mul
    (coord_mem p (s.mono (.of_forall fun _ => Nat.div_le_self _ q)))

theorem isOper_digits (int : ∀ (x : τ → ℤ) (B : ℤ) (n), Short n → (∀ i, |x i| ≤ B ^ n i) → R fun i => x i) : IsOper R fun _ => digits q c :=
  .of_monomials (fun _ => LinearMap.isLinear _) fun n s => by
    simp only [digits, onBasis_X_pow]
    exact ⟨s.mono (.of_forall fun _ => natDegree_map_le.trans (natDegree_digit ..)), fun k => by
      simpa using int _ _ n s fun i => abs_coeff_digit q c (n i) (k i)⟩

end RankTwoForms.Integers.Orbits.Cover
