import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Steps
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option autoImplicit false

noncomputable section

open GeneralLinearForms.MainStatements₂ MvPolynomial Filter Topology

namespace MainClauses.ArithmeticGeometry.Hodge

section

variable {k ι : Type} [Field k] [Algebra k ℂ] [Fintype ι]

theorem hasDerivAt_aeval {γ : ℝ → ι → ℂ} {v : ι → ℂ} {t : ℝ} (h : HasDerivAt γ v t) (F : MvPolynomial ι k) :
    HasDerivAt (fun s => aeval (γ s) F) (polynomialGradientAt (γ t) F ⬝ᵥ v) t := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    have h0 : polynomialGradientAt (γ t) (C a : MvPolynomial ι k) = 0 := by
      funext j
      simp [polynomialGradientAt]
    rw [h0, zero_dotProduct]
    simp only [aeval_C]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    have h0 : polynomialGradientAt (γ t) (p + q) = polynomialGradientAt (γ t) p + polynomialGradientAt (γ t) q := by
      funext j
      simp [polynomialGradientAt]
    rw [h0, add_dotProduct]
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    have h0 : polynomialGradientAt (γ t) (p * X n) = γ t n • polynomialGradientAt (γ t) p + aeval (γ t) p • Pi.single n (1 : ℂ) := by
      funext j
      by_cases hj : j = n
      · subst hj
        simp only [polynomialGradientAt, pderiv_mul, pderiv_X_self, map_add, map_mul, aeval_X, map_one, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul]
        ring
      · simp only [polynomialGradientAt, pderiv_mul, pderiv_X_of_ne (Ne.symm hj), map_add, map_mul, aeval_X, map_zero, Pi.add_apply, Pi.smul_apply,
          Pi.single_eq_of_ne hj, smul_eq_mul]
        ring
    rw [h0, add_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul, smul_eq_mul, mul_comm (γ t n)]
    simp only [map_mul, aeval_X]
    exact hp.mul (hasDerivAt_pi.1 h n)

theorem grad_dot_self {F : MvPolynomial ι k} {m : ℕ} (hF : F.IsHomogeneous m) {x : ι → ℂ} (hx : aeval x F = 0) : polynomialGradientAt x F ⬝ᵥ x = 0 := by
  have h := congrArg (aeval x) hF.sum_X_mul_pderiv
  rw [map_nsmul, hx, smul_zero, map_sum] at h
  rw [← h, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_X, mul_comm]
  rfl

theorem not_linearIndependent {d c j : ℕ} (hι : Fintype.card ι = d + c + 1) (G : Fin c → ι → ℂ) (hG : LinearIndependent ℂ G) (x : ι → ℂ)
    (hx : ∀ i, G i ⬝ᵥ x = 0) (l : ι) (hl : x l ≠ 0) (w : Fin j → ι → ℂ) (hw : ∀ a i, G i ⬝ᵥ w a = 0) (hwl : ∀ a, w a l = 0) (hj : 2 * d < j) :
    ¬ LinearIndependent ℝ w := by
  intro hli
  let A : Matrix (Fin c) ι ℂ := Matrix.of G
  let W : Submodule ℂ (ι → ℂ) := LinearMap.ker A.mulVecLin
  let W' : Submodule ℂ (ι → ℂ) := W ⊓ LinearMap.ker (LinearMap.proj l)
  have hmem : ∀ y, (∀ i, G i ⬝ᵥ y = 0) → y ∈ W := fun y hy => LinearMap.mem_ker.2 (funext hy)
  have hr : Module.finrank ℂ (LinearMap.range A.mulVecLin) = c := by
    have h1 : A.rank = Module.finrank ℂ (Submodule.span ℂ (Set.range G)) := A.rank_eq_finrank_span_row
    have h2 := finrank_span_eq_card hG
    rw [Fintype.card_fin] at h2
    exact h1.trans h2
  have hW : Module.finrank ℂ W = d + 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [hr, Module.finrank_fintype_fun_eq_card, hι] at h
    change c + Module.finrank ℂ W = _ at h
    omega
  have hlt : W' < W := by
    refine lt_of_le_of_ne inf_le_left fun h => hl ?_
    have hxW : x ∈ W' := h ▸ hmem x hx
    exact hxW.2
  have hW' := Submodule.finrank_lt_finrank_of_lt hlt
  have hR : Module.finrank ℝ W' = 2 * Module.finrank ℂ W' := by
    rw [← Module.finrank_mul_finrank ℝ ℂ W', Complex.finrank_real_complex]
  let w' : Fin j → W' := fun a => ⟨w a, hmem _ (hw a), hwl a⟩
  have hli' : LinearIndependent ℝ w' := LinearIndependent.of_comp (W'.subtype.restrictScalars ℝ) hli
  haveI : Module.Finite ℝ W' := Module.Finite.trans ℂ W'
  have hc := hli'.fintype_card_le_finrank
  rw [Fintype.card_fin] at hc
  omega

theorem null_of_lt {d c j : ℕ} (hι : Fintype.card ι = d + c + 1) {S : Set (MvPolynomial ι k)} {Z : Set (ι → ℂ)}
    (hS : ∀ F ∈ S, ∃ m, F.IsHomogeneous m) (hZ : ∀ x ∈ Z, x ≠ 0 ∧ (∀ F ∈ S, aeval x F = 0) ∧ Jacobian S c x) (hj : 2 * d < j)
    {α : DeRham.DifferentialForm ι j} (hα : DeRham.IsForm α) : DeRham.VanishesOnTangents Z α := by
  rintro x v ⟨hxZ, hv⟩
  obtain ⟨hx0, hxS, f, hf, hli, -⟩ := hZ x hxZ
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hx0
  have hl' : x l ≠ 0 := hl
  have hx : ∀ i, polynomialGradientAt x (f i) ⬝ᵥ x = 0 := fun i => by
    obtain ⟨m, hm⟩ := hS _ (hf i)
    exact grad_dot_self hm (hxS _ (hf i))
  have hvi : ∀ a i, polynomialGradientAt x (f i) ⬝ᵥ v a = 0 := fun a i => by
    obtain ⟨γ, h0, hγ, hev⟩ := hv a
    have h1 := hasDerivAt_aeval hγ (f i)
    rw [h0] at h1
    have h2 : HasDerivAt (fun s => aeval (γ s) (f i)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (hev.mono fun s hs => (hZ _ hs).2.1 _ (hf i))
    exact h1.unique h2
  rw [← hα.2 x hx0 1 one_ne_zero (fun a => -(v a l / x l)) v]
  refine (α ((1 : ℂ) • x)).toAlternatingMap.map_linearDependent _
    (not_linearIndependent hι _ hli x hx l hl' _ (fun a i => ?_) (fun a => ?_) hj)
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hvi, hx, smul_zero, smul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

theorem exact_of_null {Z : Set (ι → ℂ)} : ∀ {j : ℕ} {α : DeRham.DifferentialForm ι j}, DeRham.VanishesOnTangents Z α → DeRham.Exact Z α
  | 0, _, h => h
  | m + 1, α, h => by
    refine ⟨0, ⟨contDiffOn_const, fun _ _ _ _ _ _ => rfl⟩, ?_⟩
    have h0 : extDeriv (0 : DeRham.DifferentialForm ι m) = 0 := by
      funext x
      have h1 := extDeriv_smul (x := x) (0 : ℝ) (0 : DeRham.DifferentialForm ι m)
      rwa [zero_smul, zero_smul] at h1
    rw [h0, sub_zero]
    exact h

theorem classes_eq_bot {Z : Set (ι → ℂ)} {j : ℕ} {s : Set (DeRham.DifferentialForm ι j)} (h : ∀ α ∈ s, DeRham.Exact Z α) : DeRham.classes Z s = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨α, hα, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (h α hα))

end

theorem s_vanish : St_vanish := fun _ _ _ _ _ _ _ hS hZ _ hj =>
  ⟨classes_eq_bot fun _ hα => exact_of_null (null_of_lt (Fintype.card_fin _) hS hZ hj hα.1),
    fun _ => classes_eq_bot fun _ hα => exact_of_null (null_of_lt (Fintype.card_fin _) hS hZ hj hα.2.1.1)⟩

end MainClauses.ArithmeticGeometry.Hodge
