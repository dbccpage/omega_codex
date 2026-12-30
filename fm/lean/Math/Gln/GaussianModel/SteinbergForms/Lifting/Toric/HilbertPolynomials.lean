import Gln.GaussianModel.SteinbergForms.Lifting.Toric.MonomialIdeals
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.Rat

noncomputable section
namespace SteinbergForms.Lifting.Toric
open Finset Polynomial Filter Topology Scheme
open scoped NNRat TensorProduct

def lag (n a : ℕ) : ℝ[X] := Lagrange.basis (range n) Nat.cast a

variable {n : ℕ}

theorem natDegree_lagrangeBasis_lt₂ (a : Fin n) : (lag n a).natDegree < n := by
  rw [lag, Lagrange.natDegree_basis Nat.cast_injective.injOn (by simp), card_range]; have := a.2; omega

theorem eval_lagrangeBasis_node (a b : Fin n) : (lag n a).eval (b.1 : ℝ) = if a = b then 1 else 0 := by
  split_ifs with h
  exacts [h ▸ Lagrange.eval_basis_self Nat.cast_injective.injOn (by simp), Lagrange.eval_basis_of_ne (Fin.val_ne_of_ne h) (by simp)]

theorem eval_hilbertBasisPolynomial (a : Fin n) (t) : (lag n a).eval t = ∑ k : Fin n, t ^ k.1 / k.1.factorial * slope n k a := by
  rw [eval_eq_sum_range' (natDegree_lagrangeBasis_lt₂ a), sum_range]; congr! 1; rw [slope, lag]; field_simp

theorem interpolate {p : ℝ[X]} (h : p.natDegree < n) (t) : p.eval t = ∑ a : Fin n, (lag n a).eval t * p.eval (a.1 : ℝ) := by
  conv_lhs => rw [Lagrange.eq_interpolate (s := range n) (f := p) Nat.cast_injective.injOn (degree_le_natDegree.trans_lt (by simpa))]
  simp [eval_finset_sum, sum_range, lag, mul_comm]

def diff (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑ I : Finset (Fin n), (-1) ^ #I * f #I

theorem diff_eq (f) : diff n f = ∑ k ∈ range (n + 1), n.choose k * ((-1) ^ k * f k) := by
  simpa [diff] using sum_powerset_apply_card (fun k => (-1 : ℝ) ^ k * f k) (x := (univ : Finset (Fin n)))

theorem diff_poly {p : ℝ[X]} (h : p.natDegree < n) (t) : diff n (fun k => p.eval (t + k)) = 0 := by
  have := congr((-1) ^ n * $(p.fwdDiff_iter_eq_zero_of_degree_lt h) t)
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply, mul_zero, mul_sum] at this
  rw [diff_eq, ← this]; congr! 1 with k m
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 m)
  obtain e | e := neg_one_pow_eq_or ℝ j <;> simp [pow_add, e] <;> ring

theorem eq_interpolate [NeZero n] {f : ℚ≥0 → ℝ} {W} (l : (n : ℚ≥0) ≤ W) (h : ∀ a s, a + n * s ≤ W → diff n (fun k => f (a + k * s)) = 0) {t}
    (le : t ≤ W) : f t = ∑ a : Fin n, (lag n a).eval (t : ℝ) * f a.1 := by
  let p := ∑ a : Fin n, f (a.1 / t.den) • lag n a
  have deg : p.natDegree < n := Nat.lt_of_le_pred (NeZero.pos n)
    (natDegree_sum_le_of_forall_le _ _ fun a _ => (natDegree_smul_le ..).trans (Nat.le_pred_of_lt (natDegree_lagrangeBasis_lt₂ a)))
  have key (j : ℕ) (l : j / t.den ≤ W) : f (j / t.den) = p.eval (j : ℝ) := by
    induction j using Nat.strong_induction_on with | _ j ih
    obtain lt | ge := lt_or_ge j n
    · lift j to Fin n using lt; simp [p, eval_finset_sum, eval_lagrangeBasis_node]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ge
    have e (k : ℕ) : (j / t.den + k * (1 / t.den) : ℚ≥0) = (j + k : ℕ) / t.den := by push_cast; ring
    have a := (h (j / t.den) (1 / t.den) (e n ▸ l)).trans (diff_poly deg j).symm
    simp only [e, diff_eq, sum_range_succ] at a
    rw [sum_congr rfl fun k m => by rw [ih (j + k) (by simpa using m) (le_trans (by gcongr; exact (mem_range.1 m).le) l)]] at a
    simpa using a
  have := interpolate (n := n) (p := p.comp (X * C (t.den : ℝ))) (by rwa [natDegree_comp, natDegree_mul_C (by simp), natDegree_X, mul_one]) t
  simp only [eval_comp, eval_mul, eval_X, eval_C] at this
  convert this using 3 with a
  · have := key t.num (by rwa [t.num_div_den]); rw [t.num_div_den] at this; rw [this]; congr 1; exact_mod_cast t.mul_den_eq_num.symm
  · simpa using key (a * t.den) (le_trans (by simp) l)

variable (n) in
structure Model where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra ℝ A]
  ξ : Fin 2 → A
  pow (k) : ξ k ^ n = 0
  basis : Module.Basis (Fin n × Fin n) ℝ A
  basis_eq (a) : basis a = ξ 0 ^ a.1.1 * ξ 1 ^ a.2.1

instance : Nonempty (Model n) := by
  let b := AdjoinRoot.powerBasis' (monic_X_pow (R := ℝ) n)
  have z : b.gen ^ n = 0 := by simpa only [map_pow] using! AdjoinRoot.mk_self (f := (X ^ n : ℝ[X]))
  let c := b.basis.reindex (finCongr (natDegree_X_pow n))
  have e k : c k = b.gen ^ k.1 := (b.basis.reindex_apply ..).trans (b.basis_eq_pow _)
  exact ⟨AdjoinRoot (X ^ n : ℝ[X]) ⊗[ℝ] AdjoinRoot (X ^ n : ℝ[X]), ![b.gen ⊗ₜ 1, 1 ⊗ₜ b.gen], by simp [Fin.forall_fin_two, z], c.tensorProduct c,
    by simp [e]⟩

variable (n)

def model : Model n := Classical.ofNonempty

def Chow : Type := (model n).A

instance : CommRing (Chow n) := (model n).ring
instance : Algebra ℝ (Chow n) := (model n).algebra

def ξ : Fin 2 → Chow n := (model n).ξ
def powers : Module.Basis (Fin n × Fin n) ℝ (Chow n) := (model n).basis
theorem ξ_pow (k) : ξ n k ^ n = 0 := (model n).pow k
theorem powers_eq (a b : Fin n) : ξ n 0 ^ a.1 * ξ n 1 ^ b.1 = powers n (a, b) := ((model n).basis_eq (a, b)).symm

def β (q : ℕ) : Chow n := geom n (-(q : ℝ) • ξ n 0) (ξ n 1)

def expo : ℝ[X] := ∑ k ∈ range n, (k.factorial : ℝ)⁻¹ • X ^ k

def line (k : Fin 2) : AddChar ℝ (Chow n) :=
  let _ : Module ℚ (Chow n) := .compHom _ (Rat.castHom ℝ)
  have z (t : ℝ) : (t • ξ n k) ^ n = 0 := by simp [_root_.smul_pow, ξ_pow]
  have e (t : ℝ) : (expo n).aeval (t • ξ n k) = IsNilpotent.exp (t • ξ n k) := by
    simp [IsNilpotent.exp_eq_sum (z t), expo, show ∀ (c : ℚ) (x : Chow n), c • x = (c : ℝ) • x from fun _ _ => rfl]
  ⟨fun t => (expo n).aeval (t • ξ n k), by rw [e]; simp, fun s t => by
    rw [e, e, e, add_smul, IsNilpotent.exp_add_of_commute (.all ..) ⟨_, z s⟩ ⟨_, z t⟩]⟩

def ch : AddChar (Fin 2 → ℚ) (Chow n) :=
  ⟨fun w => line n 0 (w 0) * line n 1 (w 1), by simp, fun _ _ => by simp [AddChar.map_add_eq_mul]; ring⟩

variable {n}

theorem chernCharacter_apply (w) : ch n w = line n 0 (w 0) * line n 1 (w 1) := rfl

theorem line_apply (k t) : line n k t = (expo n).aeval (t • ξ n k) := rfl

theorem ch_eq (w) : ch n w = ∑ a, ((w 0 : ℝ) ^ a.1.1 / a.1.1.factorial * (w 1 ^ a.2.1 / a.2.1.factorial)) • powers n a := by
  simp only [chernCharacter_apply, line_apply, expo, map_sum, map_smul, map_pow, aeval_X, _root_.smul_pow, smul_smul, sum_range, sum_mul_sum, smul_mul_smul_comm,
    powers_eq, Fintype.sum_prod_type, inv_mul_eq_div]

@[fun_prop] theorem continuous_character₃ (χ : Chow n →ₗ[ℝ] ℝ) (r) : Continuous fun w => χ (r * ch n w) := by
  have := Rat.continuous_coe_real
  simp only [ch_eq, mul_sum, mul_smul_comm, map_sum, map_smul]; fun_prop

def node (a : Fin n × Fin n) : Weight := weight ![a.1, a.2]

theorem node_le (a : Fin n × Fin n) (k) : node a k ≤ n := by fin_cases k <;> simp [node]

def dual (a : Fin n × Fin n) : Chow n →ₗ[ℝ] ℝ := (powers n).constr ℝ fun k => slope n k.1 a.1 * slope n k.2 a.2

theorem dual_chernCharacter (a : Fin n × Fin n) (w) : dual a (ch n w) = (lag n a.1).eval (w 0 : ℝ) * (lag n a.2).eval (w 1 : ℝ) := by
  simp only [ch_eq, map_sum, map_smul, dual, Module.Basis.constr_basis, eval_hilbertBasisPolynomial, sum_mul_sum, Fintype.sum_prod_type, smul_eq_mul]
  congr! 2; ring

theorem expand (r : Chow n) : ∑ a, dual a r • ch n (signed (node a)) = r := by
  have e (a b : Fin n × Fin n) : dual a (ch n (signed (node b))) = if a = b then 1 else 0 := by
    simp [dual_chernCharacter, node, eval_lagrangeBasis_node, Prod.ext_iff]; grind
  have l : LinearIndependent ℝ fun a : Fin n × Fin n => ch n (signed (node a)) :=
    Fintype.linearIndependent_iff.2 fun g h a => by simpa [e] using congr(dual a $h)
  have := Module.Finite.of_basis (powers n)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    ((l.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis (powers n)).symm).ge (Submodule.mem_top (x := r)))
  simp [e]

theorem apply_eq (χ : Chow n →ₗ[ℝ] ℝ) (r) : χ r = ∑ a, dual a r * χ (ch n (signed (node a))) := by simpa using congr(χ $(expand r)).symm

theorem functional_ext {χ χ' : Chow n →ₗ[ℝ] ℝ} (h : ∀ a : Weight, (∀ k, a k ≤ n) → χ (ch n (signed a)) = χ' (ch n (signed a))) : χ = χ' :=
  LinearMap.ext fun r => by rw [apply_eq χ, apply_eq χ']; simp only [h _ (node_le _)]

theorem beta_eq (q f) : beta n q f = ∑ a, dual a (β n q) * f ![a.1, a.2] := by
  have e (k : Fin n) : ξ n 0 ^ k.1 * ξ n 1 ^ (n - 1 - k) = powers n (k, ⟨n - 1 - k, by omega⟩) := powers_eq n k ⟨_, _⟩
  simp only [beta, β, geom, sum_range, _root_.smul_pow, smul_mul_assoc, e, map_sum, map_smul, dual, Module.Basis.constr_basis, sum_mul]
  conv_rhs => rw [sum_comm]
  simp [Fintype.sum_prod_type, mul_assoc]

theorem exists_euler [NeZero n] {f : Weight → ℝ} {W} (l : (n : ℚ≥0) ≤ W)
    (h : ∀ (a : Weight) k s, (∀ l, (a + n • Pi.single k s : Weight) l ≤ W) → diff n (fun j => f (a + j • Pi.single k s)) = 0) :
    ∃ χ : Chow n →ₗ[ℝ] ℝ, ∀ a : Weight, (∀ k, a k ≤ W) → f a = χ (ch n (signed a)) := by
  refine ⟨∑ a, f (node a) • dual a, fun a le => ?_⟩
  have u := eq_interpolate (f := fun t => f ![t, a 1]) l (fun t s p => by
    convert h ![t, a 1] 0 s (by simpa [Fin.forall_fin_two, le]) using 3; congr 1; ext1 k; fin_cases k <;> simp) (le 0)
  have v (i : Fin n) := eq_interpolate (f := fun t => f ![i.1, t]) l (fun t s p => by
    convert h ![i.1, t] 1 s (by simpa [Fin.forall_fin_two, le_trans (Nat.cast_le.2 i.2.le) l]) using 3; congr 1; ext1 k; fin_cases k <;> simp) (le 1)
  have e (i j : Fin n) : node (i, j) = ![(i.1 : ℚ≥0), j.1] := by ext1 k; fin_cases k <;> rfl
  rw [show ![a 0, a 1] = a by ext1 k; fin_cases k <;> rfl] at u
  simp only [u, v, mul_sum, LinearMap.sum_apply, LinearMap.smul_apply, dual_chernCharacter, Fintype.sum_prod_type, e]
  congr! 2; simp; ring

theorem exists_aeval_expo_eq_one_add [NeZero n] : ∃ G : ℝ[X], ∀ x : Chow n, x ^ n = 0 → (expo n).aeval x = 1 + x * G.aeval x ∧ IsUnit (G.aeval x) := by
  refine ⟨1 + X * ∑ k ∈ range n, ((k + 2).factorial : ℝ)⁻¹ • X ^ k, fun x z => ⟨?_, ?_⟩⟩
  · trans (expo (n + 2)).aeval x; · simp [expo, sum_range_succ, pow_succ, z]
    simp [expo, sum_range_succ', mul_add, mul_sum, pow_succ']; abel
  · rw [map_add, map_one, map_mul, aeval_X]; exact ((Commute.all ..).isNilpotent_mul_right ⟨n, z⟩).isUnit_one_add

theorem isUnit_sum [NeZero n] {s : Finset ℕ} {c : ℕ → ℝ} (h : ∑ j ∈ s, c j = 1) (w : ℕ → Fin 2 → ℚ) : IsUnit (∑ j ∈ s, c j • ch n (w j)) := by
  obtain ⟨G, e⟩ := exists_aeval_expo_eq_one_add (n := n)
  have z k t : Ideal.Quotient.mkₐ ℝ (nilradical _) (line n k t) = 1 := by
    rw [line_apply, (e _ (by simp [_root_.smul_pow, ξ_pow])).1, map_add, map_mul, map_smul,
      show Ideal.Quotient.mkₐ ℝ (nilradical _) (ξ n k) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 ⟨n, ξ_pow n k⟩]; simp
  have : Ideal.Quotient.mkₐ ℝ (nilradical _) (∑ j ∈ s, c j • ch n (w j)) = 1 := by
    simp only [map_sum, map_smul, chernCharacter_apply, map_mul, z, ← sum_smul, h]; simp
  simpa using (mem_nilradical.1 (Ideal.Quotient.eq.1 this)).isUnit_add_one

theorem geom_dvd [NeZero n] (q : ℕ) {ε : ℚ} (h : ε ≠ 0) :
    geom n (ch n (ε • -(q • Pi.single 0 1)) - 1) (ch n (ε • Pi.single 1 1) - 1) ∣ β n q := by
  obtain ⟨G, e⟩ := exists_aeval_expo_eq_one_add (n := n)
  have key (x y : Chow n) (a : x ^ n = 0) (b : y ^ n = 0) : geom n ((expo n).aeval x - 1) ((expo n).aeval y - 1) ∣ geom n x y := by
    let u : MvPolynomial Bool ℝ := .X true; let v : MvPolynomial Bool ℝ := .X false
    have d (p : ℝ[X]) : u - v ∣ p.aeval u - p.aeval v := by simpa only [eval_map_algebraMap] using sub_dvd_eval_sub u v (p.map (algebraMap ..))
    obtain ⟨D, p⟩ := d (X * G); obtain ⟨E, q⟩ := d (G ^ n)
    simp only [map_mul, map_pow, aeval_X] at p q
    have m (u v : MvPolynomial Bool ℝ) : geom n u v * (u - v) = u ^ n - v ^ n := geom_sum₂_mul ..
    have : geom n u v * G.aeval u ^ n + v ^ n * E = geom n (u * G.aeval u) (v * G.aeval v) * D :=
      mul_left_cancel₀ (sub_ne_zero.2 (MvPolynomial.X_injective.ne Bool.noConfusion) : u - v ≠ 0) (by
        linear_combination G.aeval u ^ n * m u v - v ^ n * q + geom n (u * G.aeval u) (v * G.aeval v) * p - m (u * G.aeval u) (v * G.aeval v))
    have := congr(MvPolynomial.aeval (cond · x y) $this)
    simp only [map_add, map_mul, map_pow, map_geom, ← aeval_algHom_apply, u, v, MvPolynomial.aeval_X, cond_true, cond_false, b, zero_mul,
      add_zero] at this
    simpa [(e x a).1, (e y b).1] using ((e x a).2.pow n).dvd_mul_right.1 ⟨_, this⟩
  have s (x y : Chow n) : geom n ((ε : ℝ) • x) ((ε : ℝ) • y) = (ε : ℝ) ^ (n - 1) • geom n x y := by
    simp only [geom, smul_sum, _root_.smul_pow, smul_mul_smul_comm, ← pow_add]; congr! 3; grind
  refine dvd_trans ?_ (⟨((ε : ℝ) ^ (n - 1))⁻¹ • 1, by simp [h]⟩ : (ε : ℝ) ^ (n - 1) • β n q ∣ β n q)
  rw [β, ← s]
  convert key _ _ ?_ ?_ using 3
  · rw [smul_smul, ← line_apply]; simp [chernCharacter_apply]
  · rw [← line_apply]; simp [chernCharacter_apply]
  all_goals simp only [_root_.smul_pow, ξ_pow, smul_zero]

variable (n) in
def total : Chow n := ∑ a : Fin n × Fin n, ch n (signed (node a))

def bound (r : Chow n) : ℝ := ∑ a, |dual a r|

theorem bound_nonneg (r : Chow n) : 0 ≤ bound r := sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_bound {χ : Chow n →ₗ[ℝ] ℝ} {c} (h : ∀ a : Fin n × Fin n, |χ (ch n (signed (node a)))| ≤ c) (r) : |χ r| ≤ bound r * c := by
  grw [apply_eq, abs_sum_le_sum_abs, bound, sum_mul]; gcongr with a; grw [abs_mul, h]

theorem eventually_bound {ι : Type*} {l : Filter ι} {r : ι → Chow n} {s} (h : ∀ χ : Chow n →ₗ[ℝ] ℝ, Tendsto (fun i => χ (r i)) l (𝓝 (χ s))) {η}
    (p : 0 < η) : ∀ᶠ i in l, bound (r i - s) ≤ η :=
  (tendsto_finsetSum univ fun a _ => ((h (dual a)).sub_const (dual a s)).abs).eventually_le_const (u := η) (by simpa) |>.mono (by simp [bound])

end SteinbergForms.Lifting.Toric
