import Gln.Results.Clauses.AutomorphicForms.Functoriality.LinearAlgebraSteps
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HaarMean
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.BurnsideBlocks
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.CentralProduct
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.SelfAdjointGroups

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MainClauses.ArithmeticGeometry.FunctorialOperations

namespace Blocks

variable {K p : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [Fintype p] [DecidableEq p]

theorem exists_unitary (T : K →* Matrix p p ℂ) (hT : Continuous T) :
    ∃ (u : K →* unitaryGroup p ℂ) (g : GL p ℂ), Continuous u ∧ ∀ a, (u a).val = g.val * T a * g⁻¹.val := by
  obtain ⟨q, pos, fix⟩ := SatoTateMaximalCompact.Compact.exists_form T hT
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 (isStrictlyPositive_iff_posDef.2 pos)
  have mem (k : K) : g.val * T k * g⁻¹.val ∈ unitaryGroup p ℂ := by
    have e : star (T k) * (star g.val * g.val) * T k = star g.val * g.val := fix k
    rw [mem_unitaryGroup_iff', star_mul, star_mul]
    calc _ = star g⁻¹.val * (star (T k) * (star g.val * g.val) * T k) * g⁻¹.val := by simp only [mul_assoc]
      _ = star (g.val * g⁻¹.val) * (g.val * g⁻¹.val) := by rw [e, star_mul]; simp only [mul_assoc]
      _ = 1 := by rw [Units.mul_inv, star_one, one_mul]
  refine ⟨⟨⟨fun k => ⟨_, mem k⟩, Subtype.ext ?_⟩, fun a b => Subtype.ext ?_⟩, g, ?_, fun _ => rfl⟩
  · show g.val * T 1 * g⁻¹.val = 1
    rw [map_one, mul_one, Units.mul_inv]
  · show g.val * T (a * b) * g⁻¹.val = g.val * T a * g⁻¹.val * (g.val * T b * g⁻¹.val)
    simp only [map_mul, mul_assoc, Units.inv_mul_cancel_left]
  · exact Continuous.subtype_mk ((continuous_const.mul hT).mul continuous_const) mem

theorem character {c : ℂ → ℂ} (hc : Differentiable ℂ c) (add : ∀ z z', c (z + z') = c z * c z') (one : ∀ t : ℝ, ‖c (t * I)‖ = 1) :
    ∃ y : ℝ, ∀ z, c z = exp (z * y) := by
  have h0 : c 0 = 1 := by
    have h1 : c 0 ≠ 0 := fun h => by simpa [h] using one 0
    have h2 := add 0 0
    rw [add_zero] at h2
    exact (mul_left_cancel₀ h1 (h2.symm.trans (mul_one _).symm))
  set w := deriv c 0
  have hd (z : ℂ) : HasDerivAt c (c z * w) z := by
    have h1 : HasDerivAt c w (z - z) := by rw [sub_self]; exact (hc 0).hasDerivAt
    have h2 := (h1.comp_sub_const z z).const_mul (c z)
    have h3 : (fun u => c z * c (u - z)) = c := funext fun u => by rw [← add, add_sub_cancel]
    rwa [h3] at h2
  have hf (z : ℂ) : HasDerivAt (fun u => c u * exp (u * -w)) 0 z := by
    have h1 := (hd z).mul ((hasDerivAt_mul_const (x := z) (-w)).cexp)
    exact h1.congr_deriv (by ring)
  have he (z : ℂ) : c z = exp (z * w) := by
    have h1 := is_const_of_deriv_eq_zero (fun u => (hf u).differentiableAt) (fun u => (hf u).deriv) z 0
    simp only [h0, zero_mul, exp_zero, mul_neg, exp_neg] at h1
    exact (mul_inv_eq_one₀ (exp_ne_zero _)).1 (by simpa using h1)
  have hw : w.im = 0 := by
    have h1 := one 1
    rw [he, norm_exp, Real.exp_eq_one_iff] at h1
    simpa using h1
  refine ⟨w.re, fun z => ?_⟩
  rw [he]
  congr 2
  exact Complex.ext rfl hw

theorem scalar (T : K →* Matrix p p ℂ) (hT : Continuous T) (γ : ℝ → K) {h : ℂ → Matrix p p ℂ} (add : ∀ z z', h (z + z') = h z * h z')
    (hd : ∀ i j, Differentiable ℂ fun z => h z i j) (hγ : ∀ t : ℝ, h (t * I) = T (γ t)) (hs : ∀ z, ∃ c : ℂ, h z = c • 1) :
    ∃ y : ℝ, ∀ z, h z = exp (z * y) • 1 := by
  cases isEmpty_or_nonempty p with
  | inl _ => exact ⟨0, fun z => Subsingleton.elim _ _⟩
  | inr hp =>
    obtain ⟨i⟩ := hp
    choose c hc using hs
    obtain ⟨u, g, -, hu⟩ := exists_unitary T hT
    have e (a b : ℂ) (H : a • (1 : Matrix p p ℂ) = b • 1) : a = b := by simpa using congrFun (congrFun H i) i
    obtain ⟨y, hy⟩ := character (c := c) (by simpa [hc] using hd i i)
      (fun z z' => e _ _ (by rw [← hc, add, hc, hc, smul_mul_smul_comm, mul_one])) fun t => by
        have h1 : (u (γ t)).val = c (t * I) • 1 := by
          rw [hu, ← hγ, hc, Matrix.mul_smul, Matrix.smul_mul, mul_one, Units.mul_inv]
        have h2 := mem_unitaryGroup_iff'.1 (u (γ t)).2
        rw [h1, star_smul, star_one, smul_mul_smul_comm, mul_one] at h2
        have h3 := congrArg norm (e _ 1 (h2.trans (one_smul _ _).symm))
        rw [norm_mul, norm_star, norm_one] at h3
        nlinarith [norm_nonneg (c (t * I))]
    exact ⟨y, fun z => by rw [hc, hy]⟩

omit [DecidableEq p] in
theorem diff {q : Type} (A : Matrix q p ℂ) (B : Matrix p q ℂ) {h : ℂ → Matrix p p ℂ} (hd : ∀ i j, Differentiable ℂ fun z => h z i j) (i j : q) :
    Differentiable ℂ fun z => (A * h z * B) i j := by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun a _ => (Differentiable.fun_sum fun b _ => (hd b a).const_mul _).mul_const _

theorem comm {h : ℂ → Matrix p p ℂ} (hd : ∀ i j, Differentiable ℂ fun z => h z i j) {x : Matrix p p ℂ}
    (hx : ∀ t : ℝ, x * h (t * I) = h (t * I) * x) (z : ℂ) : x * h z = h z * x := by
  ext i j
  have := SatoTateMaximalCompact.SelfAdj.entire ((diff x 1 hd i j).fun_sub (diff 1 x hd i j)) (fun t => by rw [mul_one, one_mul, hx, sub_self]) z
  rwa [mul_one, one_mul, sub_eq_zero] at this

omit [DecidableEq p] in
theorem block_mul {q : Type} [Fintype q] [DecidableEq q] {Q : Matrix q p ℂ} {J : Matrix p q ℂ} (same : Q * J = 1) (x : Matrix p p ℂ) {y : Matrix p p ℂ}
    (hy : J * Q * y = y * (J * Q)) : Q * (x * y) * J = Q * x * J * (Q * y * J) := by
  have e : Q * x * J * (Q * y * J) = Q * x * (J * Q * y) * J := by simp only [Matrix.mul_assoc]
  rw [e, hy]
  simp only [Matrix.mul_assoc, same, Matrix.mul_one]

theorem weights (S : K →* Matrix p p ℂ) (hS : Continuous S) (γ : ℝ → K) {h : ℂ → Matrix p p ℂ} (cen : ∀ t a, γ t * a = a * γ t)
    (add : ∀ z z', h (z + z') = h z * h z') (hd : ∀ i j, Differentiable ℂ fun z => h z i j) (hγ : ∀ t : ℝ, h (t * I) = S (γ t)) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (y : ι → ℝ) (T : ∀ j, K →* unitaryGroup (Fin (d j)) ℂ), (∀ j, Continuous (T j)) ∧ ∑ j, d j = Fintype.card p ∧
      ∀ a z, (S a * h z).trace = ∑ j, exp (z * y j) * (T j a).val.trace := by
  obtain ⟨ι, _, d, Q, J, B⟩ := SatoTateMaximalCompact.st_blocks K p S (SatoTateMaximalCompact.Compact.isSemisimple S hS)
  have hS' (i a) := B.comm i _ ⟨a, rfl⟩
  have hh (i z) : J i * Q i * h z = h z * (J i * Q i) := comm hd (fun t => by rw [hγ, hS']) z
  have hc (a z) : S a * h z = h z * S a := comm hd (fun t => by rw [hγ, ← map_mul, ← map_mul, cen]) z
  have tr (x : Matrix p p ℂ) : x.trace = ∑ i, (Q i * x * J i).trace := by
    conv_lhs => rw [← one_mul x, ← B.total, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_assoc, trace_mul_comm]
  have key (i : ι) : ∃ (y : ℝ) (T : K →* unitaryGroup (Fin (d i + 1)) ℂ), Continuous T ∧
      ∀ a z, (Q i * (S a * h z) * J i).trace = exp (z * y) * (T a).val.trace := by
    let R : K →* Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ :=
      ⟨⟨fun a => Q i * S a * J i, by rw [map_one, Matrix.mul_one, B.same]⟩, fun a b => by
        show Q i * S (a * b) * J i = _
        rw [map_mul]
        exact block_mul (B.same i) _ (hS' i b)⟩
    have hR : Continuous R := (continuous_const.matrix_mul hS).matrix_mul continuous_const
    obtain ⟨y, hy⟩ := scalar R hR γ (h := fun z => Q i * h z * J i) (fun z z' => by rw [add]; exact block_mul (B.same i) _ (hh i z'))
      (diff _ _ hd) (fun t => by rw [hγ]; rfl) fun z => SatoTateMaximalCompact.CentralProduct.scalar_of_commute (B.full i) (by
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        exact (block_mul (B.same i) _ (hh i z)).symm.trans (hc a z ▸ block_mul (B.same i) _ (hS' i a)))
    obtain ⟨u, g, hu, e⟩ := exists_unitary R hR
    refine ⟨y, u, hu, fun a z => ?_⟩
    rw [block_mul (B.same i) _ (hh i z), hy, e, trace_mul_cycle g.val, Units.inv_mul, one_mul, Matrix.mul_smul, mul_one, trace_smul, smul_eq_mul]
    rfl
  choose y T hT e using key
  refine ⟨ι, inferInstance, fun i => d i + 1, y, T, hT, ?_, fun a z => by rw [tr]; exact Finset.sum_congr rfl fun i _ => e i a z⟩
  have := tr 1
  simp only [Matrix.mul_one, B.same, trace_one, Fintype.card_fin] at this
  exact_mod_cast this.symm

end Blocks

theorem st_blocks : St_blocks := by
  intro K _ _ _ _ m r hr
  have hS : Continuous ((Units.coeHom _).comp r) := Units.continuous_val.comp hr
  refine ⟨?_, fun γ h cen add hd hγ => ⟨?_, Blocks.scalar _ hS γ add hd hγ⟩⟩
  · obtain ⟨u, g, hu, e⟩ := Blocks.exists_unitary _ hS
    refine ⟨u, g⁻¹, hu, fun a => ?_⟩
    have : Unitary.toUnits (u a) = g * r a * g⁻¹ := Units.ext (e a)
    rw [this]
    group
  · obtain ⟨ι, _, d, y, T, hT, hm, e⟩ := Blocks.weights _ hS γ cen add hd hγ
    let f := (Fintype.equivFin ι).symm
    refine ⟨_, fun j => d (f j), fun j => y (f j), fun j => T (f j), fun j => hT _, ?_, fun a z => (e a z).trans ?_⟩
    · rw [f.sum_comp d, hm, Fintype.card_fin]
    · exact (f.sum_comp fun j => exp (z * y j) * (T j a).val.trace).symm

end MainClauses.ArithmeticGeometry.FunctorialOperations
