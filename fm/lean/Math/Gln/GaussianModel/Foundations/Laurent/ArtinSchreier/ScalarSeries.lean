import Gln.GaussianModel.Foundations.Laurent.ClassicalSeries.Substitution

noncomputable section
namespace GaussianFoundations.Laurent.Schreier
open Polynomial Filter
open scoped LaurentSeries PowerSeries
open Subst (var)
variable {A B k : Type*} [CommRing A] [CommRing B] [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP A p] [CharP B p] [CharP k p] {n : ℕ}

instance instCharPLaurentSeries : CharP k⸨X⸩ p := (HahnSeries.C.charP_iff_charP p).1 ‹CharP k p›

variable (p) in
def wp : AddSubgroup A := ((frobenius A p).toAddMonoidHom - .id A).range

theorem mem_wp {f : A} : f ∈ wp p ↔ ∃ y, y ^ p - y = f := .rfl

theorem map_mem_wp (φ : A →+* B) {f : A} (h : f ∈ wp p) : φ f ∈ wp p := by
  obtain ⟨y, rfl⟩ := mem_wp.1 h; exact mem_wp.2 ⟨φ y, by simp⟩

theorem pow_sub_mem_wp (y : A) (n : ℕ) : y ^ p ^ n - y ∈ wp p := by
  induction n with
  | zero => simp
  | succ n q => simpa [pow_succ, pow_mul] using add_mem (mem_wp.2 ⟨y ^ p ^ n, rfl⟩) q

def polar : k[X] →ₐ[k] k⸨X⸩ := aeval (var k)⁻¹

theorem coeff_polar (P : k[X]) (n : ℕ) : (polar P).coeff (-n) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add => simp [*]
  | monomial i c => simp [polar, var, Subst.algebraMap_eq, HahnSeries.coeff_single, coeff_monomial, eq_comm]

theorem root_polar (z : n ≠ 0) (P : k[X]) : Subst.root k n (polar P) = polar (expand k n P) := by
  simp [polar, ← aeval_algHom_apply, z]

theorem exists_polar (f : k⸨X⸩) : ∃ (P : k[X]) (g : k⟦X⟧), f = polar P + g := by
  obtain ⟨⟨g, _, n, rfl⟩, e⟩ := IsLocalization.surj (.powers (PowerSeries.X : k⟦X⟧)) f
  obtain rfl : f = g / var k ^ n := eq_div_of_mul_eq (by simp) (by simpa using e)
  clear e
  induction n with
  | zero => exact ⟨0, g, by simp⟩
  | succ n q =>
    obtain ⟨P, h, e⟩ := q
    obtain ⟨h, c, rfl⟩ : ∃ h' c, h = PowerSeries.X * h' + PowerSeries.C c := ⟨_, _, h.eq_X_mul_shift_add_const⟩
    refine ⟨(P + C c) * X, h, ?_⟩
    have := Subst.var_ne_zero (k := k)
    rw [pow_succ, ← div_div, e]; simp [polar]; field_simp; ring

variable [IsSepClosed k] {P : k[X]}

theorem const_mem_wp (c : k) : c ∈ wp p :=
  mem_wp.2 <| (IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' p p 1 (-1) (-c) dvd_rfl hp.out.two_le (by simp)).imp
    fun _ e => by linear_combination e

theorem coe_mem_wp (g : k⟦X⟧) : (g : k⸨X⸩) ∈ wp p := by
  obtain ⟨c, e⟩ := mem_wp.1 (const_mem_wp g.constantCoeff)
  obtain ⟨y, r, -⟩ := HenselianRing.is_henselian (I := .span {(PowerSeries.X : k⟦X⟧)}) (X ^ p - (X + C g))
    (monic_X_pow_sub (by simpa using hp.out.one_lt)) (PowerSeries.C c) (by simp [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, ← e])
    (.map _ (by simp [PowerSeries.isUnit_iff_constantCoeff, derivative_X_pow]))
  obtain rfl : y ^ p - y = g := by simp at r; linear_combination r
  exact mem_wp.2 ⟨y, by simp⟩

theorem polar_mem_wp : polar P ∈ wp p ↔ P ∈ wp p := by
  refine ⟨fun h => ?_, map_mem_wp polar.toRingHom⟩
  obtain ⟨y, e⟩ := mem_wp.1 h
  obtain ⟨Q, g, rfl⟩ := exists_polar y
  have : polar (P - (Q ^ p - Q)) = (g ^ p - g : k⟦X⟧) := by simp [← e, add_pow_char]; ring
  have := eq_C_of_natDegree_le_zero (p := P - (Q ^ p - Q)) <| natDegree_le_iff_coeff_eq_zero.2 fun n l => by
    rw [← coeff_polar, this, PowerSeries.coeff_coe, ite_eq_left (by omega)]
  rw [eq_add_of_sub_eq this]
  exact add_mem (map_mem_wp C (const_mem_wp _)) ⟨Q, rfl⟩

theorem exists_reduced (P : k[X]) : ∀ᶠ n in atTop, ∃ Q : k[X], (∀ i, p ∣ i → Q.coeff i = 0) ∧ P.map (iterateFrobenius k p n) - Q ∈ wp p := by
  induction P using Polynomial.induction_on' with
  | add P P' h h' =>
    filter_upwards [h, h'] with n ⟨Q, a, b⟩ ⟨Q', c, d⟩
    exact ⟨Q + Q', by simp +contextual [a, c], by simpa [add_sub_add_comm] using add_mem b d⟩
  | monomial i c =>
    obtain rfl | z := eq_or_ne i 0
    · exact .of_forall fun n => ⟨0, by simp, by simpa using map_mem_wp C (const_mem_wp (iterateFrobenius k p n c))⟩
    obtain ⟨j, i, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z p hp.out.ne_one
    filter_upwards [eventually_ge_atTop j] with n l
    refine ⟨monomial i (c ^ p ^ (n - j)), by simp only [coeff_monomial]; grind, ?_⟩
    convert pow_sub_mem_wp (monomial i (c ^ p ^ (n - j))) j using 2
    rw [monomial_pow, ← pow_mul, ← pow_add]; simp [l, mul_comm, iterateFrobenius_def]

omit [IsSepClosed k] in
theorem eq_zero_of_reduced (r : ∀ i, p ∣ i → P.coeff i = 0) (h : P ∈ wp p) : P = 0 := by
  obtain ⟨Q, rfl⟩ := mem_wp.1 h
  refine leadingCoeff_eq_zero.1 (r _ ⟨Q.natDegree, ?_⟩)
  obtain z | z := Q.natDegree.eq_zero_or_pos
  · simpa [z] using natDegree_sub_le (Q ^ p) Q
  · rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [z, hp.out.one_lt]

theorem exists_fixed (z : n ≠ 0) (h : expand k (p ^ n) P - P ∈ wp p) : ∃ Q : k[X], Q.map (iterateFrobenius k p n) = Q ∧ P - Q ∈ wp p := by
  let σ := mapRingHom (iterateFrobenius k p n)
  have one : σ P - P ∈ wp p := by simpa [σ, map_iterateFrobenius_expand] using sub_mem (pow_sub_mem_wp P n) (map_mem_wp σ h)
  have all m : P.map (iterateFrobenius k p (n * m)) - P ∈ wp p := by
    induction m with
    | zero => simp
    | succ m q => rw [Nat.mul_succ, add_comm, iterateFrobenius_add, ← Polynomial.map_map]; simpa [σ] using add_mem (map_mem_wp σ q) one
  obtain ⟨m, q⟩ := eventually_atTop.1 (exists_reduced P)
  obtain ⟨Q, r, e⟩ := q (n * m) (Nat.le_mul_of_pos_left _ (by omega))
  replace e : P - Q ∈ wp p := by simpa using sub_mem e (all m)
  refine ⟨Q, sub_eq_zero.1 (eq_zero_of_reduced (by simp +contextual [r]) ?_), e⟩
  simpa [σ] using add_mem (sub_mem one (map_mem_wp σ e)) e

theorem exists_special {K : Type*} [Field K] [IsAlgClosed K] (ω : K →+* k) (z : n ≠ 0) (h : expand k (p ^ n) P - P ∈ wp p) :
    ∃ Q : K[X], P - Q.map ω ∈ wp p := by
  obtain ⟨Q, f, e⟩ := exists_fixed z h
  obtain ⟨Q, rfl⟩ := (Q.mem_lifts (f := ω)).1 <| Q.lifts_iff_coeff_lifts.2 fun i =>
    (IsAlgClosed.splits (X ^ p ^ n - X : K[X])).mem_range_of_isRoot (FiniteField.X_pow_card_pow_sub_X_ne_zero _ z hp.out.one_lt)
      (by simpa [sub_eq_zero, iterateFrobenius_def] using congrArg (·.coeff i) f)
  exact ⟨Q, e⟩

end GaussianFoundations.Laurent.Schreier
