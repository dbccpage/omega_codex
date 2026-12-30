import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.RiemannRoch
noncomputable section
namespace SteinbergRankThree.Isogeny
open Matrix Module Function
open scoped UpperHalfPlane Real ComplexConjugate

def homs (τ τ' : ℍ) : AddSubgroup ℂ where
  carrier := {r | r / τ.im = r / τ'.im ∧ ∀ a ∈ periods τ', r * a ∈ periods τ}
  zero_mem' := by simp
  add_mem' h k := ⟨by simp only [add_div, h.1, k.1], fun a m => by rw [add_mul]; exact add_mem (h.2 a m) (k.2 a m)⟩
  neg_mem' := by simp [neg_div]

section
variable {τ τ' τ'' : ℍ} {r s : ℂ}

theorem int_mem_homs (n : ℤ) : (n : ℂ) ∈ homs τ τ := ⟨rfl, fun _ => int_mul_mem_periods n⟩

theorem I_mem_homs (h : (τ : ℂ) = .I) : .I ∈ homs τ τ :=
  ⟨rfl, fun _ ⟨p, e⟩ => ⟨(-p.2, p.1), by simp [← e, period_apply, h, Complex.ext_iff]⟩⟩

theorem mul_mem_homs (h : r ∈ homs τ τ') (k : s ∈ homs τ' τ'') : r * s ∈ homs τ τ'' :=
  ⟨by linear_combination s * h.1 + r * k.1, fun a m => mul_assoc r s a ▸ h.2 _ (k.2 a m)⟩

theorem exists_int_of_homs (h : r ∈ homs τ τ') (k : conj r = r) : ∃ d : ℤ, r = d := by
  obtain ⟨m, n, e⟩ := mem_periods.1 (h.2 1 (mem_periods.2 ⟨1, 0, by simp⟩))
  have z : n = 0 := by simpa [Complex.conj_eq_iff_im.1 k, τ.im_ne_zero] using congrArg Complex.im e
  exact ⟨m, by simpa [z] using e.symm⟩

theorem expUnit_homs (h : r ∈ homs τ τ') (p q) :
    expUnit τ (period τ p) (r * period τ' q) = expUnit τ' (period τ' q) (conj r * period τ p) := by
  obtain ⟨u, e⟩ := h.2 _ (period_mem q)
  have k := period_pairing (τ := τ) p u
  have l := congrArg conj h.1
  simp only [e, map_mul, map_div₀, Complex.conj_ofReal] at k l
  exact Complex.exp_eq_exp_iff_exists_int.2 ⟨p.1 * u.2 - p.2 * u.1, by push_cast; linear_combination k + π * conj (period τ' q) * period τ p * l⟩

def axisFactor (τ : ℍ) (d c : ℂ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp (d * (p.1 + p.2 + p.1 * p.2) * (π * Complex.I)) * expUnit τ (period τ p) (d * period τ p / 2 + c)

theorem multiplier_eq_axisFactor (d : ℤ) (c p y) : multiplier τ d c p y = axisFactor τ d (c + d * y) p := by
  rw [multiplier_eq_exp, axisFactor, expUnit, ← Complex.exp_add]; congr 1; ring

theorem axisFactor_shift (d c a p) : axisFactor τ d (c + a) p = axisFactor τ d c p * expUnit τ (period τ p) a := by
  simp [axisFactor, expUnit_at_add, mul_assoc]

theorem axisFactor_add (d c d' c' p) : axisFactor τ (d + d') (c + c') p = axisFactor τ d c p * axisFactor τ d' c' p := by
  simp only [axisFactor, expUnit, ← Complex.exp_add]; congr 1; ring

@[simp] theorem axisFactor_ne_zero (d c p) : axisFactor τ d c p ≠ 0 := by simp [axisFactor]

end

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → ℍ} {M N : Matrix ι ι ℂ} {c c' : ι → ℂ} {f g : (ι → ℂ) → ℂ}

def Axial (τ : ι → ℍ) (M : Matrix ι ι ℂ) (c : ι → ℂ) : Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ ∀ i x p, f (x + Pi.single i (period (τ i) p)) = axisFactor (τ i) (M i i) ((M *ᵥ x) i + c i) p * f x}
  zero_mem' := ⟨differentiable_const _, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, by simp [a.2, b.2, mul_add]⟩
  smul_mem' r _ a := ⟨a.1.const_smul r, by simp [a.2, mul_left_comm]⟩

theorem mulVec_add_single (x : ι → ℂ) (i j y) : (M *ᵥ (x + Pi.single i y)) j = (M *ᵥ x) j + M j i * y := by simp [mulVec_add, mul_comm]

omit [Fintype ι] in
theorem update_eq_add (x : ι → ℂ) (i y) : update x i y = x + Pi.single i (y - x i) := by
  ext j; by_cases e : j = i <;> simp [e]

theorem mulVec_update (x : ι → ℂ) (i j y) : (M *ᵥ update x i y) j = (M *ᵥ x) j + M j i * (y - x i) := by rw [update_eq_add, mulVec_add_single]

theorem axis_iff {i} {d : ℤ} (e : M i i = d) :
    (∀ x p, f (x + Pi.single i (period (τ i) p)) = axisFactor (τ i) (M i i) ((M *ᵥ x) i + c i) p * f x) ↔
      ∀ x, Automorphic (τ i) d ((M *ᵥ update x i 0) i + c i) fun y => f (update x i y) := by
  refine ⟨fun h x p y => ?_, fun h x p => ?_⟩
  · convert h (update x i y) p using 1
    · refine congrArg f (funext fun j => ?_); by_cases e : j = i <;> simp [e]
    · simp only [multiplier_eq_axisFactor, mulVec_update, e, smul_eq_mul]; congr 2; ring
  · convert h x p (x i) using 1
    · simp [update_eq_add]
    · simp only [multiplier_eq_axisFactor, mulVec_update, e, smul_eq_mul, update_eq_self]; congr 2; ring

@[fun_prop] theorem differentiable_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E → ι → ℂ} {y : E → ℂ} (i : ι)
    (hx : Differentiable ℂ x) (hy : Differentiable ℂ y) : Differentiable ℂ fun t => update (x t) i (y t) :=
  differentiable_pi.2 fun j => by by_cases e : j = i <;> simp [e, hy, differentiable_pi.1 hx j]

namespace Axial

theorem line (h : f ∈ Axial τ M c) {i} {d : ℤ} (e : M i i = d) (x) : (fun y => f (update x i y)) ∈ Sec (τ i) d ((M *ᵥ update x i 0) i + c i) :=
  ⟨h.1.comp (differentiable_update i (differentiable_const x) differentiable_id), (axis_iff e).1 (h.2 i) x⟩

theorem const (r : ℂ) : (fun _ => r) ∈ Axial τ 0 0 := ⟨differentiable_const r, by simp [axisFactor]⟩

theorem mul (h : f ∈ Axial τ M c) (k : g ∈ Axial τ N c') : (fun x => f x * g x) ∈ Axial τ (M + N) (c + c') := ⟨h.1.mul k.1, fun i x p => by
  simp only [h.2, k.2, add_mulVec, Pi.add_apply, Matrix.add_apply]
  rw [add_add_add_comm, axisFactor_add]; ring⟩

theorem shift (h : f ∈ Axial τ M c) (a : ι → ℂ) : (fun x => f (x + a)) ∈ Axial τ M (M *ᵥ a + c) := ⟨h.1.comp (by fun_prop), fun i x p => by
  simp only [add_right_comm x _ a, h.2]; simp [mulVec_add, add_assoc]⟩

theorem finrank_shift (a : ι → ℂ) : finrank ℂ (Axial τ M (M *ᵥ a)) = finrank ℂ (Axial τ M 0) := LinearEquiv.finrank_eq
  { toFun f := ⟨fun x => f.1 (x + -a), by simpa [mulVec_neg] using shift f.2 (-a)⟩
    invFun f := ⟨fun x => f.1 (x + a), by simpa using shift f.2 a⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv _ := by simp
    right_inv _ := by simp }

theorem eq_zero_of_grid {α : ι → Type} (y : ∀ i, α i → ℂ) (h : ∀ i x, (∀ a, f (update x i (y i a)) = 0) → (fun z => f (update x i z)) = 0)
    (z : ∀ a : ∀ i, α i, f (fun i => y i (a i)) = 0) : f = 0 := by
  suffices ∀ (s : Finset ι) (x : ι → ℂ), (∀ i ∉ s, ∃ a, y i a = x i) → f x = 0 from funext fun x => this .univ x (by simp)
  intro s
  induction s using Finset.induction with
  | empty => intro x k; choose a k using fun i => k i (by simp); simpa [k] using z a
  | insert i s _ ih =>
    intro x k
    have e := h i x fun a => ih _ fun j n => ?_
    · simpa using congrFun e (x i)
    rcases eq_or_ne j i with rfl | e
    · simp
    · simpa [e, n] using k j

theorem finiteDimensional (h : ∀ i, ∃ d : ℤ, M i i = d) : FiniteDimensional ℂ (Axial τ M c) := by
  choose d e using h
  choose y ap _ using fun i => exists_apart (τ i) (Fin ((d i).toNat + 1)) Set.countable_empty
  exact .of_injective ((LinearMap.funLeft ℂ ℂ (Pi.map y)).domRestrict _) ((injective_iff_map_eq_zero _).2 fun f z => Subtype.ext <|
    eq_zero_of_grid y (fun i x => Sec.eq_zero_of_lt_card (line f.2 (e i) x) (ap i) (by rw [Fintype.card_fin]; omega)) (congrFun z))

theorem finrank_diagonal (d : ι → ℕ) [∀ i, NeZero (d i)] : finrank ℂ (Axial τ (diagonal fun i => d i) c) = ∏ i, d i := by
  choose y ap n _ using fun i => exists_apart_sum (τ i) (Fin (d i)) (c i) Set.countable_empty
  let E := (LinearMap.funLeft ℂ ℂ (Pi.map y)).domRestrict (Axial τ (diagonal fun i => d i) c)
  refine (LinearEquiv.ofBijective E ⟨(injective_iff_map_eq_zero _).2 fun f z => Subtype.ext ?_, ?_⟩).finrank_eq.trans (by simp)
  · exact eq_zero_of_grid y (fun i x => Sec.eq_zero_of_le_card (line f.2 (d := d i) (by simp) x) (ap i) (by simp)
      (by simpa [mulVec_diagonal] using n i)) (congrFun z)
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℂ _).span_eq, Submodule.span_le, Set.range_subset_iff]
  intro a
  have m i := lagrange_mem (τ i) (c i) (y i) (a i)
  refine ⟨⟨fun x => ∏ i, lagrange (τ i) (c i) (y i) (a i) (x i), ?_, fun i x p => ?_⟩, funext fun b => ?_⟩
  · rw [← Finset.prod_fn]; exact (entire _).prod_mem fun i _ => (m i).1.comp (differentiable_apply i)
  · simp only [Fintype.prod_eq_mul_prod_compl i, ← mul_assoc]; congr 1
    · simp [(m i).2 _ _, multiplier_eq_axisFactor, mulVec_diagonal, add_comm (c i)]
    · exact Finset.prod_congr rfl (by simp +contextual)
  · change ∏ i, lagrange (τ i) (c i) (y i) (a i) (y i (b i)) = _
    rcases eq_or_ne a b with rfl | e
    · simp [lagrange_self (ap _) (n _)]
    · obtain ⟨i, k⟩ := ne_iff.1 e
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (lagrange_of_ne k)]; simp [e]

end Axial
