import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Gln.GaussianModel.Ramanujan.Tube.Components.Frame

noncomputable section
namespace RamanujanBound.Gram
open Matrix Finset
variable {ι S T F : Type} [Fintype ι] [DecidableEq ι] [CommRing S] [CommRing T] [Field F] (b : ι → ℕ)

def Lower (L : Matrix ι ι S) : Prop := ∀ i j, b i ≤ b j → L i j = (1 : Matrix ι ι S) i j

def lead (N : Matrix ι ι S) (t : ℕ) : Matrix ι ι S := .of fun i j => if b i ≤ t then N i j else (1 : Matrix ι ι S) i j

def big (N : Matrix ι ι S) : S := ∏ j, (lead b N (b j)).det

variable {b} {L P : Matrix ι ι S}

omit [Fintype ι] in
theorem Lower.map (h : Lower b L) (f : S →+* T) : Lower b (L.map f) := fun i j l => by simp [h i j l, one_apply]
omit [Fintype ι] in
theorem Lower.of_map {f : S →+* T} (h : Lower b (L.map f)) (inj : Function.Injective f) : Lower b L :=
  fun i j l => inj (by simpa [one_apply] using h i j l)

theorem Lower.unique (h : Lower b L) (h' : Lower b (L * P)) (p : P.BlockTriangular b) : P = 1 := by
  ext i j
  induction e : b i using Nat.strong_induction_on generalizing i with | _ n ih
  obtain l | l := lt_or_ge (b j) (b i)
  · rw [p l, one_apply_ne (by grind)]
  have : (L * (P - 1)) i j = 0 := by simp [mul_sub, h i j l, h' i j l]
  rw [mul_apply, Fintype.sum_eq_single i] at this
  · simpa [h i i le_rfl, sub_eq_zero] using this
  intro t ne
  obtain l | l := lt_or_ge (b t) (b i)
  · simp [ih _ (e ▸ l) t rfl]
  · simp [h i t l, ne.symm]

theorem Lower.det (h : Lower b L) : L.det = 1 := by
  have : Lᵀ.BlockTriangular b := fun i j l => (h j i l.le).trans (one_apply_ne (by grind))
  rw [← det_transpose, this.det]
  refine prod_eq_one fun t _ => ?_
  refine (congrArg Matrix.det ?_).trans det_one
  ext i j
  simp [toSquareBlock_def, h j i (j.2.trans i.2.symm).le, one_apply, Subtype.ext_iff, eq_comm]

theorem lead_mulVec (N : Matrix ι ι S) (t x i) : (lead b N t *ᵥ x) i = if b i ≤ t then (N *ᵥ x) i else x i := by
  by_cases h : b i ≤ t <;> simp [lead, mulVec, dotProduct, h, one_apply]

theorem map_big (f : S →+* T) (N : Matrix ι ι S) : f (big b N) = big b (N.map f) := by
  simp only [big, map_prod, RingHom.map_det]
  congr! 2
  ext; simp [lead, one_apply, apply_ite f]

theorem exists_lower (N : GL ι S) (u : IsUnit (big b N.1)) : ∃ P : GL ι S, P.1.BlockTriangular b ∧ Lower b (N * P).1 := by
  have (j : ι) : ∃ x, lead b N.1 (b j) *ᵥ x = Pi.single j 1 :=
    mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (IsUnit.prod_univ_iff.1 u j)) _
  choose x e using this
  replace e i j := congr($(e j) i)
  simp only [lead_mulVec, Pi.single_apply] at e
  have low : Lower b (N.1 * (of x)ᵀ) := fun i j l => by rw [one_apply, ← e]; simp only [l, ite_true]; rfl
  have := low.det
  rw [det_mul] at this
  exact ⟨.mk'' _ (.of_mul_eq_one_right _ this), fun i j l => show x j i = 0 by grind, low⟩

theorem big_ne_zero {N : GL ι F} (h : N.1.BlockTriangular b) : big b N.1 ≠ 0 := prod_ne_zero_iff.2 fun j _ z => by
  obtain ⟨x, ne, e⟩ := exists_mulVec_eq_zero_iff.2 z
  replace e i := congr($e i)
  simp only [lead_mulVec, Pi.zero_apply] at e
  refine ne (eq_zero_of_mulVec_eq_zero N.det_ne_zero (funext fun i => ?_))
  by_cases l : b i ≤ b j
  · simpa [l] using e i
  refine sum_eq_zero fun t _ => ?_
  by_cases m : b t ≤ b j
  · simp [h (show b t < b i by omega)]
  · simp [show x t = 0 by simpa [m] using e t]

variable (b) in
theorem iwasawa (V : ValuationSubring F) (M : GL ι F) : ∃ U : GL ι V, (GeneralLinearGroup.map V.subtype U * M).1.BlockTriangular b := by
  suffices ∀ T : Finset ι, ∃ U : GL ι V, ∀ j ∈ T, ∀ i, i ∉ T ∨ b j < b i → (GeneralLinearGroup.map V.subtype U * M).1 i j = 0 from
    (this univ).imp fun U h i j l => h j (mem_univ j) i (.inr l)
  intro T
  induction T using Finset.induction_on_max_value b with
  | empty => simp
  | insert a T new top ih =>
    obtain ⟨U, h⟩ := ih
    set N := GeneralLinearGroup.map V.subtype U * M
    obtain ⟨t, out, best⟩ := Tᶜ.exists_max_image (fun i => V.valuation (N.1 i a)) ⟨a, mem_compl.2 new⟩
    simp only [mem_compl] at out best
    have ne : N.1 t a ≠ 0 := fun z => by
      have k : Tube.Keeps T N⁻¹.1 := .inv fun i x j y => h j y i (.inl x)
      have := congr($N.inv_mul a a)
      rw [mul_apply, sum_eq_zero] at this
      · simp at this
      intro i _
      by_cases m : i ∈ T
      · rw [k a new i m, zero_mul]
      · simp [show N.1 i a = 0 by simpa [z] using best i m]
    let s := Equiv.swap t a
    have out' i (n : i ∉ T) : s i ∉ T := by grind
    let c (i) : V := if n : i ∈ insert a T then 0 else ⟨N.1 (s i) a / N.1 t a, V.mem_of_valuation_le_one _ <| by
      rw [map_div₀]; exact div_le_one_of_le₀ (best _ (out' i (by grind))) zero_le⟩
    let U' : Matrix ι ι V := .of fun i j => U.1 (s i) j + -c i * U.1 (s a) j
    have u : IsUnit U'.det := by
      rw [det_eq_of_forall_row_eq_smul_add_const (A := U') (B := U.1.submatrix s id) (-c) a (by simp [c]) fun _ _ => rfl, det_permute]
      exact ((Units.isUnit _).map (Int.castRingHom V)).mul U.det.isUnit
    refine ⟨.mk'' U' u, fun j m i l => ?_⟩
    have : (GeneralLinearGroup.map V.subtype (.mk'' U' u) * M).1 i j = N.1 (s i) j - c i * N.1 t j := by
      simp [N, mul_apply, U', s, add_mul, sum_add_distrib, mul_sum, mul_assoc, sub_eq_add_neg]
    rw [this]
    obtain rfl | m := mem_insert.1 m
    · have : i ∉ insert j T := by grind
      simp [c, this, ne, -mem_insert]
    · rw [h j m t (.inl out), h j m (s i) (by grind)]; simp
end RamanujanBound.Gram
