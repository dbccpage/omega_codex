import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace SteinbergForms.Sheets.Zeros
open Polynomial Finset Matrix SteinbergRankThree
open SteinbergRankThree.Half (Cl Coef)
open scoped Kronecker

variable {R : Type} [CommRing R] {n o : ℕ}

def idx (v : Fin n × Fin o) : ℕ := v.2 + o * v.1
theorem idx_lt {v : Fin n × Fin o} {s : ℕ} : idx v < s * o ↔ v.1 < s := by
  have := v.2.2; unfold idx; constructor <;> intro h
  · by_contra! l; nlinarith
  · nlinarith

def jordan (R : Type) [CommRing R] (o : ℕ) : Matrix (Fin o) (Fin o) R := .of fun u v => if u.1 = v + 1 then 1 else 0
def shift (R : Type) [CommRing R] (n o : ℕ) : Matrix (Fin n × Fin o) (Fin n × Fin o) R := .of fun u v => if idx u = idx v + 1 then 1 else 0

theorem sum_jordan (p : R[X]) (d : Fin o) : ∑ e, jordan R o d e * p.coeff e = (X * p).coeff d := by
  obtain ⟨_ | d, l⟩ := d
  · simp [jordan]
  · rw [Fintype.sum_eq_single ⟨d, by omega⟩] <;> simp +contextual [jordan, Fin.ext_iff, eq_comm]

section
variable (w : Fin n → R) (o)

def divisor : R[X] := ∏ v : Fin n × Fin o, (X - C (w v.1))
def coords (p : Fin n × Fin o → R[X]) : Matrix (Fin n × Fin o) (Fin n × Fin o) R := .of fun u v => (p v %ₘ divisor o w).coeff (idx u)
def jets (p : Fin n × Fin o → R[X]) : Matrix (Fin n × Fin o) (Fin n × Fin o) R := .of fun u v => (taylor (w u.1) (p v)).coeff u.2

theorem monic_divisor : (divisor o w).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
variable [Nontrivial R]
theorem natDegree_divisor : (divisor o w).natDegree = n * o := by
  rw [divisor, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp

omit [Nontrivial R] in
variable {o} in
theorem coeff_taylor_congr {x : R} {p q : R[X]} (h : (X - C x) ^ o ∣ p - q) (d : Fin o) : (taylor x p).coeff d = (taylor x q).coeff d := by
  obtain ⟨r, e⟩ := h
  rw [eq_add_of_sub_eq e]; simp [coeff_X_pow_mul']

theorem jets_mul (p) : jets o w (X ^ idx ·) * coords o w p = jets o w p := by
  ext u v
  have m := monic_divisor o w
  have l : (p v %ₘ divisor o w).natDegree < n * o := natDegree_divisor o w ▸ natDegree_modByMonic_lt _ m fun e => by
    have := natDegree_divisor o w
    rw [e, natDegree_one] at this; exact (mul_pos u.1.pos u.2.pos).ne this
  refine .trans ?_ (coeff_taylor_congr (p := p v %ₘ divisor o w) (.trans ?_ (dvd_modByMonic_sub ..)) u.2)
  · conv_rhs => rw [as_sum_range' _ _ l, sum_range, ← finProdFinEquiv.sum_comp]
    simp [Matrix.mul_apply, jets, coords, idx, mul_comm]
  · rw [divisor, Fintype.prod_prod_type]; simpa using dvd_prod_of_mem (fun s => (X - C (w s)) ^ o) (mem_univ u.1)

omit [Nontrivial R] in
theorem jets_X_mul (p : _ → R[X]) : jets o w (X * p ·) = (diagonal (w ·.1) + 1 ⊗ₖ jordan R o) * jets o w p := by
  ext u v
  rw [add_mul, Matrix.add_apply, diagonal_mul]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, one_apply, jets, sum_jordan, add_mul, add_comm]

theorem exists_inverse : ∃ V, jets o w (X ^ idx ·) * V = diagonal fun u => (∏ t ∈ {u.1}ᶜ, (w u.1 - w t)) ^ (2 * o) := by
  let G (s : Fin n) := ∏ t ∈ {s}ᶜ, (X - C (w t))
  have H (s) : ∃ a, (X - C (w s)) ^ o ∣ a * G s ^ o - C ((G s).eval (w s) ^ (2 * o)) := by
    obtain ⟨q, e⟩ := X_sub_C_dvd_sub_C_eval (a := w s) (p := G s)
    obtain ⟨a, b, k⟩ := Ideal.mem_span_pair.1 (Ideal.add_pow_mem_of_pow_mem_of_le (.span {G s ^ o, (X - C (w s)) ^ o}) (a := G s)
      (b := -q * (X - C (w s))) (m := o) (n := o) (k := 2 * o) (Ideal.subset_span (by simp))
      (by rw [mul_pow]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))) (by omega))
    refine ⟨a, -b, ?_⟩
    rw [show G s + -q * (X - C (w s)) = C ((G s).eval (w s)) by linear_combination e] at k
    rw [map_pow, ← k]; ring
  choose a H using H
  refine ⟨_, (jets_mul o w fun v => a v.1 * G v.1 ^ o * (X - C (w v.1)) ^ v.2.1).trans ?_⟩
  ext ⟨s, d⟩ ⟨t, e⟩
  obtain rfl | ne := eq_or_ne s t
  · refine (coeff_taylor_congr (((H s).mul_right ((X - C (w s)) ^ e.1)).trans (sub_mul ..).dvd) d).trans ?_
    simp [-map_pow, diagonal_apply, Fin.ext_iff, G, eval_prod]
  · refine (coeff_taylor_congr (q := 0) ?_ d).trans (by simp [ne])
    rw [sub_zero]; exact ((pow_dvd_pow_of_dvd (dvd_prod_of_mem (fun t => X - C (w t)) (by simpa)) _).mul_left _).mul_right _

theorem coords_X_mul (u v) : coords o w (X * X ^ idx ·) u v - shift R n o u v ∈ ({0, -(divisor o w).coeff (idx u)} : Set R) := by
  have m := monic_divisor o w
  have D : (divisor o w).degree = ↑(n * o) := by rw [degree_eq_natDegree m.ne_zero, natDegree_divisor]
  simp only [coords, shift, of_apply, ← pow_succ']
  obtain e | l := (Nat.add_one_le_of_lt (idx_lt.2 v.1.2)).eq_or_lt
  · rw [e, (div_modByMonic_unique 1 (X ^ (n * o) - divisor o w) m ⟨by ring, ?_⟩).2]
    · simp
    · rw [← degree_neg, neg_sub]; exact degree_sub_lt_left (by rw [D, degree_X_pow]) m.ne_zero (by simp [m])
  · rw [(modByMonic_eq_self_iff m).2 (by rw [D, degree_X_pow]; exact_mod_cast l)]; simp
end

def blocks (R : Type) [CommRing R] (n o : ℕ) (p : ℕ → Prop) [DecidablePred p] : Matrix (Fin n × Fin o) (Fin n × Fin o) R :=
  diagonal fun u => if p u.1 then 1 else 0

theorem blocks_shift (s : ℕ) : blocks R n o (· < s) * shift R n o * blocks R n o (· < s) = blocks R n o (· < s) * shift R n o := by
  ext u v
  simp only [blocks, mul_diagonal, diagonal_mul, shift, of_apply, ← idx_lt]; split_ifs <;> simp; omega

theorem blocks_shift_last (s : ℕ) : blocks R n o (· < s + 1) * shift R n o * blocks R n o (· = s) = blocks R n o (· = s) * 1 ⊗ₖ jordan R o := by
  ext u v
  have a := idx_lt (v := u) (s := s)
  have b := idx_lt (v := v) (s := s)
  have c : u.1.1 = v.1 → (idx u = idx v + 1 ↔ u.2.1 = v.2 + 1) := fun e => by rw [idx, idx, e]; omega
  simp only [blocks, mul_diagonal, diagonal_mul, shift, of_apply, kroneckerMap_apply, one_apply, jordan, Fin.ext_iff]
  split_ifs <;> first | omega | simp

variable [SteinbergRankThree.Datum]

theorem norm_coeff_prod_le {α : Type} (s : Finset α) {x : α → Cl} {r : ℝ} (p : 0 ≤ r) (l : r ≤ 1) (h : ∀ v, ‖x v‖ ≤ r) (a) :
    ‖(∏ v ∈ s, (X - C (x v))).coeff a‖ ≤ r ^ (#s - a) := by
  induction s using Finset.cons_induction generalizing a with
  | empty => simp only [prod_empty, coeff_one]; split <;> simp
  | cons v s _ ih =>
    rw [prod_cons, card_cons, sub_mul, coeff_sub, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · obtain _ | a := a
      · simp [p]
      · simpa using ih a
    · grw [norm_neg, coeff_C_mul, norm_mul, h, ih, ← pow_succ']; exact pow_le_pow_of_le_one p l (by omega)

variable (o) in
theorem exists_companion {𝕜 : Coef} {w : Fin n → Cl} {r : ℝ} (p : 0 ≤ r) (l : r ≤ 1) (h : ∀ s, ‖w s‖ ≤ r) (m : ∀ s, w s ∈ 𝕜) :
    ∃ Z ∈ 𝕜.int.matrix, ∃ U ∈ 𝕜.int.matrix, ∃ V ∈ 𝕜.int.matrix, U * Z = (diagonal (w ·.1) + 1 ⊗ₖ jordan Cl o) * U ∧
      (U * V = diagonal fun u => (∏ t ∈ {u.1}ᶜ, (w u.1 - w t)) ^ (2 * o)) ∧ ∀ u v, ‖Z u v - shift Cl n o u v‖ ≤ r ^ (n * o - idx u) := by
  lift w to Fin n → 𝕜.int using fun s => ⟨m s, (h s).trans l⟩
  obtain ⟨V, e⟩ := exists_inverse o w
  let φ := 𝕜.int.subtype.mapMatrix (m := Fin n × Fin o)
  have M (a) : φ a ∈ 𝕜.int.matrix := fun u v => (a u v).2
  refine ⟨_, M (coords o w (X * X ^ idx ·)), _, M (jets o w (X ^ idx ·)), _, M V, ?_, ?_, fun u v => ?_⟩
  · rw [← map_mul, jets_mul, jets_X_mul, map_mul]
    congr 1; ext u v; simp [φ, diagonal_apply, one_apply, jordan, apply_ite Subtype.val]
  · rw [← map_mul, e]; simp [φ]
  · rw [show φ _ u v - _ = (coords o w (X * X ^ idx ·) u v - shift 𝕜.int n o u v).1 by simp [φ, shift, apply_ite Subtype.val]]
    obtain e | e := coords_X_mul o w u v <;> rw [e]
    · simp [p]
    · rw [Subring.coe_neg, norm_neg, ← Subring.subtype_apply, ← coeff_map, divisor, Polynomial.map_prod]
      simpa using norm_coeff_prod_le univ p l (fun v : Fin n × Fin o => h v.1) (idx u)

end SteinbergForms.Sheets.Zeros
