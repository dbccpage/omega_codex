import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Gln.GaussianModel.Ramanujan.Primitive.Hecke

noncomputable section
namespace RamanujanBound.Gram
open Finset ComplexConjugate
open scoped ComplexOrder
variable {n : ℕ} (α : Fin n → ℂ)

def form (y x : ℕ) : ℂ := ∑ l ∈ range (min x y + 1), (n - x - y + 2 * l) * esym α (x - l) * esym α⁻¹ (y - l)

def rest (k : Fin n) (x : ℕ) : ℂ := ∑ s ∈ (univ.erase k).powersetCard x, ∏ i ∈ s, α i

@[simp] theorem rest_zero (k) : rest α k 0 = 1 := by simp [rest]
theorem rest_of_le (k) {x} (h : n ≤ x) : rest α k x = 0 := by
  rw [rest, powersetCard_eq_empty.2, sum_empty]
  have := k.2
  simp; omega

theorem esym_succ (k x) : esym α (x + 1) = rest α k (x + 1) + α k * rest α k x := by
  have e (s : Finset (Fin n)) x : ∑ t ∈ s.powersetCard x, ∏ i ∈ t, α i = (s.val.map α).esymm x := (esymm_map_val ..).symm
  rw [esym, rest, rest, e, e, e]
  conv_lhs => rw [← insert_erase (mem_univ k), insert_val_of_notMem (notMem_erase _ _)]
  rw [Multiset.map_cons]
  simp [Multiset.esymm, Multiset.sum_map_mul_left]

theorem sum_rest (x) : ∑ k, rest α k x = (n - x) * esym α x := by
  unfold rest esym
  rw [sum_comm' (s' := fun s => sᶜ) (t' := univ.powersetCard x) (by simp [subset_erase]), mul_sum]
  refine sum_congr rfl fun s h => ?_
  have := s.card_le_univ
  simp_all [card_compl]

variable {α}
theorem form_eq (ne : ∀ k, α k ≠ 0) (y x) : form α y x = ∑ k, rest α k x * rest α⁻¹ k y := by
  induction x generalizing y with
  | zero => simp [form, sum_rest]
  | succ x ih =>
    obtain _ | y := y
    · simp [form, sum_rest]
    have e k : rest α k (x + 1) * rest α⁻¹ k (y + 1) = rest α k x * rest α⁻¹ k y +
        (esym α (x + 1) * rest α⁻¹ k (y + 1) + rest α k (x + 1) * esym α⁻¹ (y + 1) - esym α (x + 1) * esym α⁻¹ (y + 1)) := by
      have := ne k
      rw [esym_succ α k, esym_succ α⁻¹ k, Pi.inv_apply]; field_simp; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_rest, ← ih]
    rw [form, Nat.add_min_add_right, sum_range_succ', form]
    congr 1
    · refine sum_congr rfl fun l _ => ?_
      simp only [Nat.add_sub_add_right]; push_cast; ring
    · simp; ring

theorem conj_form (herm : ∀ d, conj (esym α d) = esym α⁻¹ d) (y x) : conj (form α y x) = form α x y := by
  simp only [form, map_sum, min_comm x y, ← herm]
  exact sum_congr rfl fun l _ => by simp [map_ofNat]; ring

theorem tempered_of_nonneg (ne : ∀ k, α k ≠ 0) (herm : ∀ d, conj (esym α d) = esym α⁻¹ d) {S : Set ℕ} (some : S.Nonempty)
    (period : ∀ x d, esym α d ≠ 0 → (x + d ∈ S ↔ x ∈ S)) {T : Finset ℕ} (hT : ∀ x ∈ S, x < n → x ∈ T)
    (pos : ∀ c : T → ℂ, 0 ≤ ∑ y, conj (c y) * ∑ x : T, form α y x * c x) (k₀) : ‖α k₀‖ = 1 := by
  classical
  let z : Fin n → ℂ × ℂ := fun k => (α k, conj (α k)⁻¹)
  let ρ (x : ℕ) : Fin n → ℂ × ℂ := fun k => (rest α k x, conj (rest α⁻¹ k x))
  let V := Submodule.span ℂ (Set.range fun x : T => ρ x)
  have expand x : ρ x = ∑ a ∈ range (x + 1), esym α (x - a) • (-z) ^ a := by
    induction x with
    | zero => ext <;> simp [ρ]
    | succ x ih =>
      simp only [sum_range_succ' _ (x + 1), Nat.add_sub_add_right, pow_succ, ← smul_mul_assoc, ← sum_mul, ← ih]
      ext k
      · simp [ρ, z, esym_succ α k]; ring
      · have := congr(conj $(herm (x + 1)))
        rw [Complex.conj_conj] at this
        simp [ρ, z, this, esym_succ α⁻¹ k]; ring
  have mem x : x ∈ S → (-z) ^ x ∈ V := by
    induction x using Nat.strong_induction_on with | _ x ih
    intro hx
    have : ρ x ∈ V := by
      by_cases l : x < n
      · exact Submodule.subset_span ⟨⟨x, hT x hx l⟩, rfl⟩
      · convert V.zero_mem; ext <;> simp [ρ, rest_of_le _ _ (not_lt.1 l)]
    rw [expand, sum_range_succ, V.add_mem_iff_right] at this
    · simpa using this
    refine sum_mem fun a ha => ?_
    rw [mem_range] at ha
    by_cases e : esym α (x - a) = 0
    · simp [e]
    · exact V.smul_mem _ (ih a ha ((period _ _ e).1 (by rwa [Nat.add_sub_cancel' ha.le])))
  obtain ⟨x₀, h₀⟩ := some
  have far m : x₀ + n * m ∈ S := by
    induction m with
    | zero => exact h₀
    | succ m ih => rwa [mul_add_one, ← add_assoc, period]; simpa [esym_top, prod_ne_zero_iff] using ne
  by_contra bad
  have apart : conj (α k₀)⁻¹ ^ n ≠ α k₀ ^ n := fun e => bad <| by
    have e := congr(‖$e‖)
    rw [norm_pow, norm_pow, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) k₀.pos.ne'] at e
    have := norm_pos_iff.2 (ne k₀)
    simp at e; field_simp at e; nlinarith
  let g (t : ℂ) : ℝ := if t = α k₀ ^ n then 1 else if t = conj (α k₀)⁻¹ ^ n then -1 else 0
  let nodes := univ.image (fun k => (z k).1 ^ n) ∪ univ.image fun k => (z k).2 ^ n
  obtain ⟨P, hP⟩ : ∃ P : Polynomial ℂ, ∀ t ∈ nodes, P.eval t = g t :=
    ⟨Lagrange.interpolate nodes id fun t => g t, fun t h => Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) h⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 <| show (-z) ^ x₀ * P.aeval (z ^ n) ∈ V by
    rw [Polynomial.aeval_eq_sum_range, mul_sum]
    refine sum_mem fun m _ => ?_
    convert V.smul_mem (P.coeff m * (-1) ^ (n * m)) (mem _ (far m)) using 1
    rw [mul_smul, pow_add, ← mul_smul_comm ((-1 : ℂ) ^ _), ← smul_pow]; simp [pow_mul]
  have one k : ∑ x, c x * rest α k x = (-α k) ^ x₀ * g (α k ^ n) := by
    rw [← hP _ (by simp [nodes, z])]
    simpa [ρ, z, Prod.fst_sum, Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range] using congr(($hc k).1)
  have two k : ∑ x, conj (c x) * rest α⁻¹ k x = (-(α k)⁻¹) ^ x₀ * g (conj (α k)⁻¹ ^ n) := by
    rw [← Complex.conj_ofReal, ← hP _ (by simp [nodes, z])]
    simpa [ρ, z, Prod.snd_sum, Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range] using congr(conj ($hc k).2)
  have flip (t : ℂ) : g (conj t⁻¹ ^ n) = -g (t ^ n) := by
    have e (s t : ℂ) : conj s⁻¹ = t ↔ s = conj t⁻¹ := by constructor <;> rintro rfl <;> simp
    simp only [g, ← map_pow, inv_pow] at apart ⊢
    simp only [e (t ^ n), show conj (conj (α k₀ ^ n)⁻¹)⁻¹ = α k₀ ^ n by simp]
    split_ifs <;> first | grind | simp
  have : ∑ y, conj (c y) * ∑ x : T, form α y x * c x = (-∑ k, g (α k ^ n) ^ 2 : ℝ) := calc
    _ = ∑ k, (∑ x, conj (c x) * rest α⁻¹ k x) * ∑ x, c x * rest α k x := by
      simp only [form_eq ne, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      simp only [mul_sum]
      congr! 2; ring
    _ = _ := by
      push_cast
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [one, two, flip, mul_mul_mul_comm, ← mul_pow]; simp [ne, sq]
  have := Complex.zero_le_real.1 (this ▸ pos c)
  have l := single_le_sum (f := fun k => g (α k ^ n) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k₀)
  have : g (α k₀ ^ n) = 1 := by simp [g]
  simp only [this] at l
  linarith

theorem tempered_of_eigenvalues (ne : ∀ k, α k ≠ 0) (herm : ∀ d, conj (esym α d) = esym α⁻¹ d) {S : Set ℕ} (some : S.Nonempty)
    (period : ∀ x d, esym α d ≠ 0 → (x + d ∈ S ↔ x ∈ S)) {T : Finset ℕ} (hT : ∀ x ∈ S, x < n → x ∈ T) {w : ℕ → ℝ} (hw : ∀ x, w x ≠ 0)
    (sign : ∀ (μ : ℝ) (c : T → ℂ), c ≠ 0 → (∀ y : T, ∑ x : T, w y * w x * form α y x * c x = μ * c y) → 0 ≤ μ) : ∀ k, ‖α k‖ = 1 := by
  let M : Matrix T T ℂ := .of fun y x => w y * w x * form α y x
  have h : M.IsHermitian := by ext; simp [M, conj_form herm, mul_comm]
  have p : M.PosSemidef := h.posSemidef_iff_eigenvalues_nonneg.2 fun i =>
    sign _ (h.eigenvectorBasis i) (by simpa using h.eigenvectorBasis.orthonormal.ne_zero i) fun y => congr($(h.mulVec_eigenvectorBasis i) y)
  refine tempered_of_nonneg ne herm some period hT fun c => ?_
  convert p.dotProduct_mulVec_nonneg fun x => c x / w x
  simp only [dotProduct, Matrix.mulVec, mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have := Complex.ofReal_ne_zero.2 (hw x)
  have := Complex.ofReal_ne_zero.2 (hw y)
  simp [M]; field_simp
end RamanujanBound.Gram
