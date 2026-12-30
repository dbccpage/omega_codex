import Gln.GaussianModel.RationalPoints.Duality.MultiplicityBounds

noncomputable section
namespace GaussianFoundations.Points.UnitaryFlowRepresentation
open Zeros ComplexConjugate Submodule Set
open Complex (I)
open scoped InnerProductSpace Matrix ComplexOrder
variable {Z : Flow} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : UnitaryFlowRepresentation Z H) {S : Spectrum Z} (σ : URep Z) (t : ℝ)

def twistSum : (Z →₀ ℝ) →ₗ[ℝ] Matrix σ.ι σ.ι ℂ := Finsupp.linearCombination ℝ (twist σ t)

def orbitSum (v : H) : (Z →₀ ℝ) →ₗ[ℝ] H := Finsupp.linearCombination ℝ (R.U · v)

@[simp] theorem twistSum_single (z a) : twistSum σ t (.single z a) = a • twist σ t z := Finsupp.linearCombination_single ..

@[simp] theorem orbitSum_single (v z a) : R.orbitSum v (.single z a) = a • R.U z v := Finsupp.linearCombination_single ..

@[simp] theorem U_real_smul (z) (a : ℝ) (v) : R.U z (a • v) = a • R.U z v := (R.U z).toLinearMap.map_smul_of_tower a v

theorem exists_mul (c z) : ∃ d, twistSum σ t d = twistSum σ t c * twist σ t z ∧ ∀ v, R.orbitSum v d = R.U z (R.orbitSum v c) := by
  refine ⟨c.mapDomain (· * z), ?_⟩
  induction c using Finsupp.induction_linear <;> simp [Finsupp.mapDomain_add, add_mul, twist_mul, R.U_mul, *]

variable {R σ t}

theorem mem_sup_of_equivariant (Φ : Matrix σ.ι σ.ι ℂ →ₗ[ℝ] H) (e : ∀ M z, R.U z (Φ M) = Φ (M * twist σ t z)) (M) :
    Φ M ∈ R.part σ t ⊔ R.part σ.bar (-t) := by
  rw [M.matrix_eq_sum_single]
  simp only [map_sum]
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  have split (b) : ∃ x y : H, ∀ w, Φ (.single a b w) = w • x + conj w • y := by
    refine ⟨(2⁻¹ : ℂ) • (Φ (.single a b 1) - I • Φ (.single a b I)), (2⁻¹ : ℂ) • (Φ (.single a b 1) + I • Φ (.single a b I)), fun w => ?_⟩
    rw [show Matrix.single a b w = w.re • .single a b 1 + w.im • .single a b I by simp [← Matrix.single_add], map_add, map_smul, map_smul]
    match_scalars <;> simp [Complex.ext_iff] <;> ring
  choose x y eq using split
  have key (z b) (w : ℂ) : w • (R.U z (x b) - mix (twist σ t z) x b) + conj w • (R.U z (y b) - mix (twist σ.bar (-t) z) y b) = 0 := by
    have := e (.single a b w) z
    rw [show Matrix.single a b w * twist σ t z = ∑ c, .single a c (w * twist σ t z b c) by
      ext; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]] at this
    simp only [map_sum, eq, map_add, map_smul, map_mul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum] at this
    simp only [mix_apply, twist_bar σ]
    linear_combination (norm := module) this
  rw [eq]
  refine add_mem_sup (smul_mem _ _ (mem_part (fun z b => ?_) b)) (smul_mem _ _ (mem_part (σ := σ.bar) (fun z b => ?_) b))
  · linear_combination (norm := match_scalars <;> norm_num [Complex.ext_iff]) (2⁻¹ : ℂ) • key z b 1 - (2⁻¹ * I : ℂ) • key z b I
  · linear_combination (norm := match_scalars <;> norm_num [Complex.ext_iff]) (2⁻¹ : ℂ) • key z b 1 + (2⁻¹ * I : ℂ) • key z b I

theorem mem_sup_of_ker {v} (ker : ∀ ⦃c d⦄, twistSum σ t c = twistSum σ t d → R.orbitSum v c = R.orbitSum v d) : v ∈ R.part σ t ⊔ R.part σ.bar (-t) := by
  let B : LinearMap.BilinForm ℝ (Matrix σ.ι σ.ι ℂ) := .mk₂ ℝ (fun M N => (M * Nᴴ).trace.re) (by simp [add_mul]) (by simp) (by simp [mul_add]) (by simp)
  let A := LinearMap.range (twistSum σ t)
  have compl : IsCompl A (B.orthogonal A) := by
    refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := B) fun M N (e : (M * Nᴴ).trace.re = 0) => ?_).2 (disjoint_def.2 fun M m o => ?_)
    · simpa [e, B] using congr($(Matrix.trace_conjTranspose (M * Nᴴ)).re)
    · exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1
        (Complex.ext (o M m) (Matrix.posSemidef_self_mul_conjTranspose M).trace_nonneg.2.symm)
  obtain ⟨g, inv⟩ := (twistSum σ t).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  let Φ := R.orbitSum v ∘ₗ g ∘ₗ A.projectionOnto _ compl
  have on (c) : Φ (twistSum σ t c) = R.orbitSum v c :=
    ker (congr(($inv _).1).trans congr($(projectionOnto_apply_left compl ⟨_, c, rfl⟩).1))
  have off (N) (m : N ∈ B.orthogonal A) : Φ N = 0 := by simp [Φ, (projectionOnto_apply_eq_zero_iff compl).2 m]
  refine (show Φ (twistSum σ t (.single 1 1)) = v by rw [on]; simp) ▸ mem_sup_of_equivariant Φ (fun M z => ?_) _
  obtain ⟨_, ⟨c, rfl⟩, N, m, rfl⟩ := mem_sup.1 (compl.sup_eq_top.ge (mem_top (x := M)))
  obtain ⟨d, e, e'⟩ := R.exists_mul σ t c z
  rw [add_mul, Φ.map_add, Φ.map_add, ← e, on, on, off N m, off, add_zero, add_zero, e']
  rintro _ ⟨c, rfl⟩
  obtain ⟨d, e, -⟩ := R.exists_mul σ t c z⁻¹
  simpa [B, twist_inv, mul_assoc, Matrix.star_eq_conjTranspose] using m _ ⟨d, e⟩

theorem fixed_of_pairing {v c} (p : IsStarProjection (twistSum σ t c)) (f : Matrix σ.ι σ.ι ℂ →ₗ[ℝ] ℂ)
    (eq : ∀ z, ⟪R.U z v, v⟫_ℂ = f (twistSum σ t c * twist σ t z * twistSum σ t c)) :
    v ∈ R.part σ t ⊔ R.part σ.bar (-t) ∧ ∀ u, ⟪v, R.orbitSum u c⟫_ℂ = ⟪v, u⟫_ℂ := by
  have adj : twistSum σ t (c.mapDomain (·⁻¹)) = star (twistSum σ t c) ∧ ∀ u, ⟪v, R.orbitSum u c⟫_ℂ = ⟪R.orbitSum v (c.mapDomain (·⁻¹)), u⟫_ℂ := by
    clear p eq
    induction c using Finsupp.induction_linear <;>
      simp [Finsupp.mapDomain_add, twist_inv, inner_add_left, inner_add_right, inner_smul_left_eq_smul, inner_smul_right_eq_smul, R.inner_U, *]
  generalize twistSum σ t c = e at *
  have pair (a b) : ⟪R.orbitSum v a, R.orbitSum v b⟫_ℂ = f (e * twistSum σ t a * star (twistSum σ t b) * e) := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add _ _ x y => simp only [map_add, inner_add_left, mul_add, add_mul, x, y]
    | single z a =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add _ _ x y => simp only [map_add, inner_add_right, star_add, mul_add, add_mul, x, y]
    | single w b => simp [inner_smul_left_eq_smul, inner_smul_right_eq_smul, R.inner_U, ← R.U_mul, eq, twist_mul, twist_inv, mul_assoc]
  have ker {a b} (x : e * twistSum σ t a = e * twistSum σ t b) : R.orbitSum v a = R.orbitSum v b := by
    simpa [mul_sub, x, sub_eq_zero] using pair (a - b) (a - b)
  refine ⟨mem_sup_of_ker fun a b x => ker (by rw [x]), fun u => ?_⟩
  rw [adj.2, ker (b := .single 1 1) (by simp [adj.1, p.2.star_eq, p.1.eq])]
  simp

theorem Family.le_trace {ι : Type} [Fintype ι] {u : ι → H} {k n : ℕ} (f : R.Family σ t k u) {c} {v : Fin n → H} (i : LinearIndependent ℂ v)
    (fixed : ∀ j, v j ∈ span ℂ (range u) ∧ ∀ x, ⟪v j, R.orbitSum x c⟫_ℂ = ⟪v j, x⟫_ℂ) : n ≤ k * (twistSum σ t c * star (twistSum σ t c)).trace.re := by
  have pair (a b) : ∑ j, (⟪R.orbitSum (u j) b, R.orbitSum (u j) a⟫_ℂ).re = k * (twistSum σ t a * star (twistSum σ t b)).trace.re := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add _ _ x y => simp only [map_add, inner_add_right, mul_add, add_mul, Complex.add_re, Finset.sum_add_distrib, Matrix.trace_add, x, y]
    | single z a =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add _ _ x y => simp only [map_add, inner_add_left, star_add, mul_add, Complex.add_re, Finset.sum_add_distrib, Matrix.trace_add, x, y]
    | single w b =>
      have := f.trace (z * w⁻¹)
      simp only [R.U_mul, R.inner_U w⁻¹, inv_inv, twist_mul, twist_inv] at this
      simp [inner_smul_left_eq_smul, inner_smul_right_eq_smul, ← Finset.mul_sum, this]; ring
  let w := InnerProductSpace.gramSchmidtNormed ℂ v
  have o : Orthonormal ℂ w := InnerProductSpace.gramSchmidtNormed_orthonormal i
  have mem (l) : w l ∈ span ℂ (range u) ∧ ∀ x, ⟪w l, R.orbitSum x c⟫_ℂ = ⟪w l, x⟫_ℂ := by
    have m : w l ∈ span ℂ (range v) := by
      rw [← InnerProductSpace.span_gramSchmidt ℂ, ← InnerProductSpace.span_gramSchmidtNormed_range]; exact subset_span ⟨l, rfl⟩
    generalize w l = y at m
    induction m using span_induction with
    | mem _ m => obtain ⟨j, rfl⟩ := m; exact fixed j
    | zero => simp
    | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, by simp [inner_add_left, a, b]⟩
    | smul _ _ _ a => exact ⟨smul_mem _ _ a.1, by simp [inner_smul_left, a]⟩
  have one (l) : ∑ j, ‖⟪w l, R.orbitSum (u j) c⟫_ℂ‖ ^ 2 = 1 := by
    obtain ⟨x, e⟩ := (mem_span_range_iff_exists_fun ℂ).1 (mem l).1
    have := f.1.inner_sum x x .univ
    simp only [e, inner_self_eq_norm_sq_to_K, o.1 l, Complex.conj_mul'] at this
    simp only [(mem l).2]
    simp only [← e, f.1.inner_left_fintype, Complex.norm_conj]
    exact Complex.ofReal_injective (by simpa using this.symm)
  calc (n : ℝ) = ∑ j, ∑ l, ‖⟪w l, R.orbitSum (u j) c⟫_ℂ‖ ^ 2 := by rw [Finset.sum_comm]; simp [one]
    _ ≤ _ := pair c c ▸ Finset.sum_le_sum fun j _ => (o.sum_inner_products_le _).trans_eq (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

theorem Cup.mult_eq [CompleteSpace H] {ω ε} (h : R.Cup S ω ε) (i : σ.Irreducible) (a : R.Attains S σ t) :
    ∃ k : ℕ, S.m σ.char t = k ∧ R.mult σ t = k ∧ R.mult σ.bar (-t) = k := by
  obtain ⟨M, n, v, p, ne, m, count, ind, fixed⟩ := a
  obtain ⟨c, rfl⟩ : M ∈ LinearMap.range (twistSum σ t) := by rwa [twistSum, Finsupp.range_linearCombination]
  obtain ⟨k, e, le⟩ := h.mult_le i t
  obtain ⟨k', e', le'⟩ := h.mult_le i.bar (-t)
  rw [URep.bar_char, S.conj] at le'
  obtain ⟨ι, _, l, u, two, f, sp⟩ := exists_family_pair i e e'
  have upper := f.le_trace (c := c) ind fun j => let ⟨g, eq⟩ := fixed j; (fixed_of_pairing p g eq).imp_left (sp ·)
  have pos : 0 < (twistSum σ t c * star (twistSum σ t c)).trace.re :=
    (Complex.pos_iff.1 ((Matrix.posSemidef_self_mul_conjTranspose (twistSum σ t c)).trace_nonneg.lt_of_ne'
      fun e => ne (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 e))).1
  rw [p.2.star_eq, p.1.eq] at upper pos
  have count : weight σ t * S.m σ.char t * (twistSum σ t c).trace.re ≤ n := by simpa [weight] using count
  rify at two
  have : 2 * S.m σ.char t ≤ k + k' := le_of_mul_le_mul_left (a := weight σ t * (twistSum σ t c).trace.re)
    (by linear_combination 2 * count + 2 * upper + (twistSum σ t c).trace.re * two) (by unfold weight; positivity)
  obtain rfl : k = k' := Nat.cast_injective (R := ℝ) (by linarith)
  exact ⟨k, by linarith, e, e'⟩

end GaussianFoundations.Points.UnitaryFlowRepresentation
