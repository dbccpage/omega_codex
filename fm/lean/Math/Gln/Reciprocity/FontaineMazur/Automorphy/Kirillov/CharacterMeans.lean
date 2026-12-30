import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas

open MeasureTheory Set
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Kirillov

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] {ψ : AddChar R ℂ}
  {S S' S'' : Set (ι → R)} {f g : (ι → R) → ℂ}

inductive IsCharacterMean (ψ : AddChar R ℂ) (S : Set (ι → R)) : ((ι → R) → ℂ) → Prop
  | char {u} : u ∈ S → IsCharacterMean ψ S fun x => ψ (x ⬝ᵥ u)
  | mid {f g : (ι → R) → ℂ} : IsCharacterMean ψ S f → IsCharacterMean ψ S g → IsCharacterMean ψ S fun x => (f x + g x) / 2

namespace IsCharacterMean

theorem congr (hf : IsCharacterMean ψ S f) (h : ∀ x, f x = g x) : IsCharacterMean ψ S g := funext h ▸ hf

theorem mono (hf : IsCharacterMean ψ S f) (h : S ⊆ S') : IsCharacterMean ψ S' f := by
  induction hf with
  | char hu => exact .char (h hu)
  | mid _ _ a b => exact a.mid b

theorem mul (hf : IsCharacterMean ψ S f) (hg : IsCharacterMean ψ S' g) (h : ∀ u ∈ S, ∀ u' ∈ S', u + u' ∈ S'') :
    IsCharacterMean ψ S'' fun x => f x * g x := by
  induction hf with
  | mid _ _ a b => exact (a.mid b).congr fun x => by ring
  | char hu =>
    induction hg with
    | char hv => exact (char (h _ hu _ hv)).congr fun x => by rw [dotProduct_add, ψ.map_add_eq_mul]
    | mid _ _ a b => exact (a.mid b).congr fun x => by ring

protected theorem continuous [TopologicalSpace R] [IsTopologicalRing R] (hf : IsCharacterMean ψ S f) (hψ : Continuous ψ) :
    Continuous f := by
  induction hf with
  | char hu => exact hψ.comp (continuous_id.dotProduct continuous_const)
  | mid _ _ a b => exact (a.add b).div_const 2

private theorem norm_mid_le {a b : ℂ} {δ : ℝ} (ha : ‖a‖ ≤ δ) (hb : ‖b‖ ≤ δ) : ‖(a + b) / 2‖ ≤ δ := by
  rw [norm_div, Complex.norm_ofNat]; linarith [norm_add_le a b]

theorem norm_sub_le (hf : IsCharacterMean ψ S f) {x : ι → R} {c : ℂ} {δ : ℝ} (h : ∀ u ∈ S, ‖ψ (x ⬝ᵥ u) - c‖ ≤ δ) :
    ‖f x - c‖ ≤ δ := by
  induction hf with
  | char hu => exact h _ hu
  | mid _ _ a b => exact le_of_eq_of_le (congrArg _ (by ring)) (norm_mid_le a b)

theorem norm_integral_le (hf : IsCharacterMean ψ S f) {X : Type*} [MeasurableSpace X] {μ : Measure X} {x : X → ι → R}
    {F : X → ℂ} {δ : ℝ}
    (h : ∀ u ∈ S, Integrable (fun y => ψ (x y ⬝ᵥ u) * F y) μ ∧ ‖∫ y, ψ (x y ⬝ᵥ u) * F y ∂μ‖ ≤ δ) :
    Integrable (fun y => f (x y) * F y) μ ∧ ‖∫ y, f (x y) * F y ∂μ‖ ≤ δ := by
  induction hf with
  | char hu => exact h _ hu
  | mid _ _ a b =>
    simp only [div_mul_eq_mul_div, add_mul]
    rw [integral_div, integral_add a.1 b.1]
    exact ⟨(a.1.add b.1).div_const 2, norm_mid_le a.2 b.2⟩

end IsCharacterMean

theorem exists_characterMean_le_exp (hψ : ∀ x, ‖ψ x‖ = 1) (S : ℕ → Set (ι → R)) (zero : ∀ r, 0 ∈ S r)
    (add : ∀ r, ∀ u ∈ S 1, ∀ u' ∈ S r, u + u' ∈ S (r + 1)) (u : κ → ι → R) (mem : ∀ k, u k ∈ S 1 ∧ -u k ∈ S 1) (P : ℕ) :
    ∃ φ : (ι → R) → ℝ, IsCharacterMean ψ (S (Fintype.card κ * P)) (fun x => φ x) ∧ (∀ x, φ x ∈ Icc 0 1) ∧
      ∀ x k, φ x ≤ Real.exp (-(P * (‖ψ (x ⬝ᵥ u k) - 1‖ ^ 2 / 4))) := by
  classical
  let c (k : κ) (x : ι → R) := (1 + (ψ (x ⬝ᵥ u k)).re) / 2
  have bound (k x) : c k x ∈ Icc 0 1 := by
    have := abs_le.1 ((Complex.abs_re_le_norm _).trans (hψ (x ⬝ᵥ u k)).le)
    constructor <;> simp only [c] <;> linarith [this.1, this.2]
  have wave (k) : IsCharacterMean ψ (S 1) fun x => c k x :=
    ((IsCharacterMean.char (zero 1)).mid (.mid (.char (mem k).1) (.char (mem k).2))).congr fun x => by
      simp [c, ψ.map_neg_eq_inv, Complex.inv_eq_conj (hψ _), Complex.add_conj]
  have prod (s : Finset (κ × Fin P)) : IsCharacterMean ψ (S s.card) fun x => (∏ k ∈ s, c k.1 x : ℝ) := by
    induction s using Finset.cons_induction with
    | empty => exact (IsCharacterMean.char (zero _)).congr (by simp)
    | cons k s hk ih =>
      simpa only [Finset.card_cons, Finset.prod_cons, Complex.ofReal_mul] using (wave k.1).mul ih (add _)
  have pow (k x) : c k x ^ P ∈ Icc 0 1 := ⟨pow_nonneg (bound k x).1 P, pow_le_one₀ (bound k x).1 (bound k x).2⟩
  have le (s : Finset κ) (x) : ∏ k ∈ s, c k x ^ P ≤ 1 := Finset.prod_le_one₀ (fun k _ => (pow k x).1) fun k _ => (pow k x).2
  refine ⟨fun x => ∏ k, c k x ^ P, by simpa [Fintype.prod_prod_type] using prod .univ,
    fun x => ⟨Finset.prod_nonneg fun k _ => (pow k x).1, le _ x⟩, fun x k => ?_⟩
  dsimp only
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← mul_neg, Real.exp_nat_mul]
  refine (mul_le_of_le_one_right (pow k x).1 (le _ x)).trans (pow_le_pow_left₀ (bound k x).1 ?_ P)
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one (hψ _)]
  simp only [c]; linarith

theorem norm_pow_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) : ‖z ^ m - 1‖ ≤ m * ‖z - 1‖ := by
  grw [← geom_sum_mul, norm_mul, norm_sum_le]
  simp [hz]

theorem one_le_mul_norm_sub_one {z : ℂ} {m : ℕ} (hm : 0 < m) (h : z ^ m = 1) (hz : z ≠ 1) : 1 ≤ m * ‖z - 1‖ := by
  have le : ‖∑ l ∈ Finset.range m, (z ^ l - 1)‖ ≤ ∑ _l ∈ Finset.range m, m * ‖z - 1‖ :=
    norm_sum_le_of_le _ fun l hl => (norm_pow_sub_one_le (Complex.norm_eq_one_of_pow_eq_one h hm.ne') l).trans
      (by gcongr; exact (Finset.mem_range.1 hl).le)
  simpa [geom_sum_eq hz, h, hm] using le

end FontaineMazurTheory.Automorphy.Kirillov
