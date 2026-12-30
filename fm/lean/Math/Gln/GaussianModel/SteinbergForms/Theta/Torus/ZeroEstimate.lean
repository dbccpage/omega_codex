import Gln.GaussianModel.SteinbergForms.Theta.Torus.Defs
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.Main
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.FormalMaps
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Complex

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology Abelian MvPowerSeries Matrix MeasureTheory
open Fintype (card)
open scoped ComplexOrder Real InnerProductSpace MatrixOrder

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {H L : Matrix ι ι ℂ} {x x' z : ι → ℂ} {l s R R' C n ν : ℝ}

def quad (H : Matrix ι ι ℂ) (z : ι → ℂ) : ℝ := (herm H z z).re

theorem exists_euclid (h : H.PosSemidef) : ∃ E : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ ι, (∀ z w, herm H z w = ⟪E w, E z⟫_ℂ) ∧ ∀ z, quad H z = ‖E z‖ ^ 2 := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.nonneg
  let E := (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ B.mulVecLin
  have e z w : herm (star B * B) z w = ⟪E w, E z⟫_ℂ := by
    rw [herm, ← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose, ← star_mulVec, dotProduct_comm]; rfl
  exact ⟨E, e, fun z => by rw [quad, e]; exact inner_self_eq_norm_sq (𝕜 := ℂ) _⟩

theorem quad_nonneg (h : H.PosSemidef) (z) : 0 ≤ quad H z := let ⟨_, _, e⟩ := exists_euclid h; e z ▸ sq_nonneg _

theorem order_le_of_max (p : L.PosSemidef) {f : (ι → ℂ) → ℂ} (d : Differentiable ℂ f) {M : ℝ} (pos : 0 < M) (hi : ∀ z, ‖f z‖ ≤ M * Real.exp (π / 2 * quad L z))
    (o : herm L x' x = 0) (lo : M * Real.exp (π / 2 * quad L (x + x')) ≤ ‖f (x + x')‖) {m k : ℕ} (m0 : 0 < m)
    (zero : (fun t : ℂ => f (t • x + t ^ m • x')) =O[𝓝 0] (· ^ k)) : k ≤ 16 * (quad L x + m * quad L x') := by
  have a := quad_nonneg p x
  have b := quad_nonneg p x'
  obtain _ | k := k
  · rw [Nat.cast_zero]; positivity
  have e (t u : ℂ) : quad L (t • x + u • x') = ‖t‖ ^ 2 * quad L x + ‖u‖ ^ 2 * quad L x' := by
    obtain ⟨E, h, e⟩ := exists_euclid p
    simp [e, norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, ← h, o, norm_smul, mul_pow]
  have z : f ((0 : ℂ) • x + (0 : ℂ) ^ m • x') = 0 := zero.eq_zero_imp.self_of_nhds (by simp)
  have m1 : (1 : ℝ) ≤ m := mod_cast m0
  have := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := fun t : ℂ => f (t • x + t ^ m • x')) (c := 0) (z := 1) (n := k) (R₁ := Real.exp (1 / m))
    (R₂ := M * Real.exp (π / 2 * (Real.exp (1 / m) ^ 2 * quad L x + (Real.exp (1 / m) ^ m) ^ 2 * quad L x'))) (Differentiable.differentiableOn (by fun_prop))
    (fun t l => by simp only [z, mem_closedBall_zero_iff]; grw [hi, e, norm_pow, mem_ball_zero_iff.1 l])
    (by simpa only [z, sub_zero, norm_pow] using (zero.trans_isLittleO (Asymptotics.isLittleO_pow_pow k.lt_succ_self)).norm_right) (by simpa)
  simp only [z, dist_zero_right, one_pow, one_smul, norm_one] at this
  have h := le_of_mul_le_mul_left ((lo.trans this).trans_eq (mul_assoc ..)) pos
  have e := e 1 1
  simp only [one_smul, norm_one, one_pow, one_mul] at e
  rw [one_div (Real.exp _), ← Real.exp_neg, ← Real.exp_nat_mul (-_), ← Real.exp_add, Real.exp_le_exp, e] at h
  have key {t : ℝ} (u : 0 ≤ t) (v : t ≤ 1) : Real.exp t ^ 2 ≤ 1 + 8 * t := by
    have := le_of_abs_le (Real.abs_exp_sub_one_le (x := t) (by rwa [abs_of_nonneg u]))
    rw [abs_of_nonneg u] at this; nlinarith [Real.exp_pos t]
  grw [← Real.exp_nat_mul _ m, mul_one_div_cancel (by positivity), key zero_le_one le_rfl, key (by positivity) (div_le_one_of_le₀ m1 (by positivity))] at h
  have h : ((k + 1 : ℕ) : ℝ) ≤ 4 * π * (quad L x + m * quad L x') := by field_simp at h; linarith
  grw [h, Real.pi_le_four]; norm_num

variable (L l s) in
def Short (Z : Submodule ℂ (ι → ℂ)) (R : ℝ) (z : ι → ℂ) : Prop := ∃ x ∈ Z, l * quad L z + s * quad L (z - x) ≤ R

namespace Short
variable {Z : Submodule ℂ (ι → ℂ)} (p : L.PosSemidef) (l0 : 0 ≤ l) (s0 : 0 ≤ s)
include p l0 s0

theorem exists_orthogonal (h : Short L l s Z R z) : ∃ x ∈ Z, herm L (z - x) x = 0 ∧ l * quad L x + s * quad L (z - x) ≤ R := by
  obtain ⟨x, m, h⟩ := h
  obtain ⟨E, i, e⟩ := exists_euclid p
  obtain ⟨_, a, w, b, k⟩ := (ℂ ∙ E x).exists_add_mem_mem_orthogonal (E z)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at b
  refine ⟨c • x, Z.smul_mem c m, by simp [i, k, inner_smul_left, b], le_trans ?_ h⟩
  have n (c : ℂ) : ‖c • E x + w‖ ^ 2 = ‖c • E x‖ ^ 2 + ‖w‖ ^ 2 := by simp [norm_add_sq (𝕜 := ℂ), inner_smul_left, b]
  gcongr
  · simp [e, k, n]
  · simp [e, k, show c • E x + w - E x = (c - 1) • E x + w by module, n]

theorem sum {α : Type} (S : Finset α) {z : α → ι → ℂ} {t : α → ℝ} (r : 0 ≤ R) (h : ∀ a, Short L l s Z R (z a)) (b : ∀ a, |t a| ≤ 1) :
    Short L l s Z (4 ^ S.card * R) (∑ a ∈ S, t a • z a) := by
  classical
  obtain ⟨E, -, e⟩ := exists_euclid p
  induction S using Finset.induction with
  | empty => exact ⟨0, zero_mem _, by simpa [e]⟩
  | insert a S n ih =>
    obtain ⟨⟨x, m, h⟩, x', m', h'⟩ := And.intro (h a) ih
    have k u v : quad L (t a • u + v) ≤ 2 * (quad L u + quad L v) := by
      grw [e, e, e, map_add, norm_add_le, E.map_smul_of_tower, norm_smul, Real.norm_eq_abs, b, one_mul, add_sq_le]
    refine ⟨t a • x + x', add_mem (Z.smul_of_tower_mem _ m) m', ?_⟩
    grw [Finset.sum_insert n, add_sub_add_comm, ← smul_sub, k, k, Finset.card_insert_of_notMem n, pow_succ]
    nlinarith [one_le_pow₀ (n := S.card) (by norm_num : (1 : ℝ) ≤ 4)]

theorem exists_near {Λ : Submodule ℤ V} (r : 0 ≤ R) (h : Submodule.span ℚ {b ∈ Λ | Short L l s Z R (A.emb b)} = ⊤) (z) :
    ∃ b ∈ Λ, Short L l s Z (4 ^ (2 * card ι) * R) (z - A.emb b) := by
  have top : ⊤ ≤ Submodule.span ℝ (A.emb '' {b ∈ Λ | Short L l s Z R (A.emb b)}) := A.span_eq.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun v =>
    Submodule.span_subset_span ℚ ℝ _ (Submodule.apply_mem_span_image_of_mem_span A.emb (h.ge trivial))))
  let B := Module.Basis.ofSpan top
  have := FiniteDimensional.fintypeBasisIndex B
  choose b m e using fun k => Module.Basis.ofSpan_subset top ⟨k, rfl⟩
  refine ⟨∑ k, ⌊B.repr z k⌋ • b k, sum_mem fun k _ => Λ.smul_mem _ (m k).1, ?_⟩
  convert sum p l0 s0 .univ (t := fun k => Int.fract (B.repr z k)) r (fun k => (m k).2) fun _ => Int.abs_fract.trans_le (Int.fract_lt_one _).le
  · rw [Finset.card_univ, ← Module.finrank_eq_card_basis B]; simp [finrank_real_of_complex]
  simp only [map_sum, map_zsmul, e, Int.fract, sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul]; rw [B.sum_repr]

end Short

namespace Polarised
variable (y : Polarised A) {Λ : Submodule ℤ V} {F : V → MvPowerSeries ι Qbar}

def Covers (Λ : Submodule ℤ V) (R : ℝ) : Prop := ∃ (long : Set ι) (l s : ℝ), 0 < l ∧ l ≤ s ∧ (∀ i ∈ long, y.weight i ≤ l) ∧ (∀ i, y.weight i ≤ s) ∧
  ∀ z, ∃ b ∈ Λ, Short y.pol l s (y.axes long) R (z - A.emb b)

theorem isBigO_of_mem_ideal {f : (ι → ℂ) → ℂ} (d : Differentiable ℂ f) {F} (e : MvPowerSeries.map toC F = taylor f) (h : F ∈ y.ideal ν) {long : Set ι} {m : ℕ}
    (l0 : 0 < l) (m0 : 0 < m) (a : ∀ i ∈ long, y.weight i ≤ l) (b : ∀ i, y.weight i ≤ l * m) (mem : x ∈ y.axes long) (x') :
    (fun t : ℂ => f (t • x + t ^ m • x')) =O[𝓝 0] (· ^ ⌈ν / l⌉₊) := by
  classical
  obtain ⟨u, z, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 mem
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((mulVec_injective_iff_isUnit.1 y.injective).map toC.mapMatrix) x'
  have T := hasTaylor_taylor (f := fun z => f (y.frame.map toC *ᵥ z)) (d.comp (y.frame.map toC).mulVecLin.toContinuousLinearMap.differentiable)
  rw [taylor_linear d, ← e, ← Abelian.Germ.map_ofMatrix, ← Abelian.Germ.map_pull] at T
  have S := (T fun i => (‖u i‖ + ‖v i‖ : ℝ)).summable.norm.hasSum
  refine .of_bound _ (eventually_of_mem (Metric.closedBall_mem_nhds _ one_pos) fun t small => le_of_eq_of_le ?_
    ((T (t • ⇑u + t ^ m • v)).norm_le_of_bounded (S.mul_right ‖t ^ ⌈ν / l⌉₊‖) fun d => ?_))
  · congr 2; ext; simp [mulVec_add, mulVec_smul]; simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, mulVec, dotProduct, mul_comm]
  obtain k | k := lt_or_ge (Finsupp.weight y.weight d) ν
  · simp [y.mem_ideal.1 h d k]
  rw [mem_closedBall_zero_iff] at small
  let w i := if i ∈ long then 1 else m
  have c i : ‖t * u i + t ^ m * v i‖ ≤ (‖u i‖ + ‖v i‖) * ‖t‖ ^ w i := by
    dsimp only [w]; split
    · grw [norm_add_le, norm_mul, norm_mul, norm_pow, pow_le_of_le_one (norm_nonneg t) small m0.ne']; linarith
    · simp [(Finsupp.mem_supported' ..).1 z i ‹_›, mul_comm]
  have o : ⌈ν / l⌉₊ ≤ ∑ i, w i * d i := by
    rw [Nat.ceil_le, div_le_iff₀' l0, Nat.cast_sum, Finset.mul_sum]
    refine (k.trans_eq (Finsupp.weight_eq_sum ..)).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [nsmul_eq_mul', Nat.cast_mul, ← mul_assoc]; gcongr; dsimp only [w]; split <;> simp [*]
  simp only [norm_mul, norm_prod, norm_pow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.norm_real, mul_assoc]
  grw [← pow_le_pow_of_le_one (norm_nonneg t) small o, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  gcongr with i; grw [c, pow_mul, ← mul_pow, ← Real.le_norm_self]

variable {y} in
theorem Covers.eq_zero (c : y.Covers Λ R) (n0 : 0 ≤ n) (p : (n • y.pol - H).PosSemidef) (m : F ∈ A.Θ y.Λ H) (big : 32 * n * R < ν) (a : V)
    (zero : ∀ b ∈ Λ, F (a + b) ∈ y.ideal ν) : F = 0 := by
  have P := y.posDef.posSemidef
  have h : H.IsHermitian := by simpa using (P.smul n0).1.sub p.1
  obtain ⟨f, ⟨d, per⟩, j⟩ := A.mem_Θ.1 m
  obtain ⟨_, ⟨z, rfl⟩, max⟩ := (IsZLattice.isCompact_range_of_periodic (A.lattice y.Λ) (fun z => ‖f z‖ * Abelian.weight H z)
    (by have := d.continuous; unfold Abelian.weight herm; fun_prop) (by rintro z _ ⟨b, m, rfl⟩; exact (norm_shift h _ z).symm.trans (congrArg (‖· z‖ * _) (per b m)))).exists_isGreatest
    (Set.range_nonempty _)
  have w0 z : 0 < Abelian.weight H z := Real.exp_pos _
  by_cases nz : f z = 0
  · obtain rfl : f = 0 := funext fun u => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left ((max ⟨u, rfl⟩).trans (by simp [nz])) (w0 u))
    have := taylor_smul 0 d
    simp only [zero_smul] at this
    ext a e; simpa [Torus.jet, this] using congr(coeff e $(j a))
  obtain ⟨long, l, s, l0, ls, wl, ws, c⟩ := c
  obtain ⟨b, mem, c⟩ := c (z - A.emb a)
  obtain ⟨x, ax, o, c⟩ := c.exists_orthogonal P l0.le (l0.le.trans ls)
  obtain ⟨x', rfl⟩ : ∃ x', z = x + x' + A.emb (a + b) := ⟨z - A.emb (a + b) - x, by abel⟩
  rw [show x + x' + A.emb (a + b) - A.emb a - A.emb b - x = x' by rw [map_add]; abel] at o c
  have m0 := Nat.ceil_pos.2 (div_pos (l0.trans_le ls) l0)
  have dg : Differentiable ℂ (shift H (A.emb (a + b)) f) := by simp only [shift, LinearMap.coe_mk, AddHom.coe_mk, herm, mulVec, dotProduct]; fun_prop
  have O := y.isBigO_of_mem_ideal dg (j _) (zero b mem) l0 m0 wl (fun i => (ws i).trans ((div_le_iff₀' l0).1 (Nat.le_ceil _))) ax x'
  let u z := Complex.exp (π * (herm (n • y.pol - H) z (x + x') - (quad (n • y.pol - H) (x + x') / 2 : ℝ)))
  have du : Differentiable ℂ u := by simp only [u, herm, mulVec, dotProduct]; fun_prop
  have e z : ‖u z * shift H (A.emb (a + b)) f z‖ = ‖f (z + A.emb (a + b))‖ * Abelian.weight H (z + A.emb (a + b)) *
      Real.exp (π / 2 * (quad (n • y.pol) z - quad (n • y.pol - H) (x + x' - z))) := by
    have : quad (n • y.pol) z = quad (n • y.pol - H) z + (herm H z z).re := by simp [quad, herm, sub_mulVec]
    obtain ⟨E, i, e⟩ := exists_euclid p
    rw [← norm_shift h, norm_mul, mul_comm, mul_assoc, Abelian.weight, ← Real.exp_add, Complex.norm_exp, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re,
      this, e (_ - z), map_sub, norm_sub_sq (𝕜 := ℂ), i, e, e, RCLike.re_to_complex]
    congr 2; ring
  have k := order_le_of_max (x := x) (x' := x') (P.smul n0) (du.fun_mul dg) (mul_pos (norm_pos_iff.2 nz) (w0 (x + x' + A.emb (a + b))))
    (fun z => by have := w0 (x + x' + A.emb (a + b)); have := @max _ ⟨z + A.emb (a + b), rfl⟩; dsimp only at this; grw [e, this, ← quad_nonneg p, sub_zero])
    (by simpa [herm, smul_mulVec] using Or.inr o) (by rw [e]; simp [quad, herm]) m0
    (by simpa only [one_mul] using ((Continuous.tendsto (f := fun t : ℂ => u (t • x + t ^ ⌈s / l⌉₊ • x')) (du.continuous.comp (by fun_prop)) 0).isBigO_one ℂ).mul O)
  have q z : quad (n • y.pol) z = n * quad y.pol z := by simp [quad, herm, smul_mulVec]
  have := quad_nonneg P x; have := quad_nonneg P x'
  grw [q, q, ← Nat.le_ceil (ν / l), Nat.ceil_le_two_mul (le_trans (by norm_num) ((one_le_div l0).2 ls))] at k
  field_simp at k; nlinarith [mul_nonneg n0 (mul_nonneg l0.le ‹0 ≤ quad y.pol x›)]

theorem exists_covers : ∃ R, y.Covers y.Λ R := by
  obtain ⟨s, s0, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (y.weight i))).exists
  obtain ⟨S, e⟩ := y.lattice.fg
  obtain ⟨R, r, b⟩ := ((eventually_ge_atTop 0).and (S.eventually_all.2 fun b _ => eventually_ge_atTop (s * quad y.pol (A.emb b) + s * quad y.pol (A.emb b - 0)))).exists
  refine ⟨_, ∅, s, s, s0, le_rfl, by simp, l, Short.exists_near y.posDef.posSemidef s0.le s0.le r (top_unique ?_)⟩
  rw [← y.lattice.span_eq_top, ← e, Submodule.span_span_of_tower]
  exact Submodule.span_mono fun v m => ⟨Submodule.subset_span m, 0, zero_mem _, b v m⟩

theorem exists_orthonormal [DecidableEq ι] (long : Set ι) : ∃ U : Matrix ι ι ℂ, Uᴴ * y.pol * U = 1 ∧ ∀ i ∈ long, U.col i ∈ y.axes long := by
  classical
  obtain ⟨E, i, -⟩ := exists_euclid y.posDef.posSemidef
  have inj : Function.Injective E := (injective_iff_map_eq_zero E).2 fun z h => by_contra fun n => (y.posDef.dotProduct_mulVec_pos n).ne' ((i z z).trans (by simp [h]))
  let Z := (y.axes long).map E
  have d : Module.finrank ℂ Z = card long := by
    rw [← (Submodule.equivMapOfInjective E inj _).finrank_eq, axes, Set.image_eq_range]
    exact finrank_span_eq_card ((linearIndependent_cols_iff_isUnit.2 ((mulVec_injective_iff_isUnit.1 y.injective).map toC.mapMatrix)).comp _ Subtype.val_injective)
  let b := (stdOrthonormalBasis ℂ Z).reindex (Fintype.equivFinOfCardEq d.symm).symm
  obtain ⟨B, h⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ) (s := long) (v := fun i => if m : i ∈ long then (b ⟨i, m⟩).1 else 0) (by simp)
    (by convert b.orthonormal.comp_linearIsometry Z.subtypeₗᵢ; ext1; simp)
  choose u e using fun k => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 inj (B k)
  refine ⟨(Matrix.of u)ᵀ, Matrix.ext fun j k => ?_, fun k m => ?_⟩
  · rw [one_apply, ← orthonormal_iff_ite.1 B.orthonormal, ← e, ← e, ← i, Matrix.mul_assoc]; rfl
  obtain ⟨z, a, t⟩ := (b ⟨k, m⟩).2
  exact (inj (a₁ := z) (a₂ := u k) (by simp [t, e, h k m, m]) ▸ a :)

theorem exists_short [Nonempty ι] {long : Set ι} (ls : l ≤ s) (a : ∀ i ∈ long, y.weight i = l) (b : ∀ i ∉ long, y.weight i = s) (c : y.size ≤ C) :
    ∃ v ∈ y.Λ, v ≠ 0 ∧ Short y.pol l s (y.axes long) (card ι * (8 * max C 2)) (A.emb v) := by
  classical
  obtain ⟨U, o, m⟩ := y.exists_orthonormal long
  have w := y.weight_pos
  let T := U.mulVecLin.restrictScalars ℝ
  let S : Set (ι → ℂ) := Set.univ.pi fun i => Metric.closedBall 0 √(4 * max C 2 / y.weight i)
  have fd := ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ (A.lattice y.Λ)) volume
  have : Countable (A.lattice y.Λ).toAddSubgroup := inferInstanceAs (Countable (A.lattice y.Λ))
  obtain ⟨⟨_, v, mem, rfl⟩, nz, z, k, e⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure (L := (A.lattice y.Λ).toAddSubgroup) (s := T '' S) fd
    (by rintro _ ⟨z, m, rfl⟩; exact ⟨-z, by simpa [S] using m, map_neg ..⟩) ((convex_pi fun _ _ => convex_closedBall ..).linear_image T) <| by
    have d : LinearMap.det T = Complex.normSq U.det := by rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, ← toLin'_apply', LinearMap.det_toLin']
    have e : Complex.normSq U.det * y.pol.det.re = 1 := by
      have := congr(det $o)
      rw [det_mul, det_mul, det_conjTranspose, mul_right_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at this; simpa using congr(($this).re)
    have pos := ZLattice.covolume_pos (A.lattice y.Λ)
    have v := ZLattice.covolume_eq_measure_fundamentalDomain _ _ fd
    rw [← ofReal_measureReal (ENNReal.toReal_pos_iff.1 (pos.trans_eq v)).2.ne, ← v, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul pos.le]
    refine ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_).trans_le ENNReal.ofReal_toReal_le
    have r i : (volume (Metric.closedBall (0 : ℂ) √(4 * max C 2 / y.weight i))).toReal = 4 * (max C 2 * π) / y.weight i := by
      have := w i
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), Real.sq_sqrt (by positivity)]; simp; ring
    have two := le_max_right C 2
    have lt : y.size < (max C 2 * π) ^ card ι := (le_self_pow₀ (by nlinarith [Real.two_le_pi]) Fintype.card_ne_zero).trans_lt' (by nlinarith [Real.two_le_pi, le_max_left C 2])
    simp only [Measure.addHaar_image_linearMap, S, volume_pi_pi, ENNReal.toReal_mul, ENNReal.toReal_prod, r, d, abs_of_nonneg (Complex.normSq_nonneg _),
      ENNReal.toReal_ofReal (Complex.normSq_nonneg _), Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, finrank_real_of_complex, Module.finrank_pi, pow_mul]
    rw [mul_div_assoc', lt_div_iff₀ (Finset.prod_pos fun i _ => w i), mul_pow]
    have := (Complex.normSq_nonneg _).lt_of_ne' (left_ne_zero_of_mul_eq_one e)
    convert mul_lt_mul_of_pos_left lt (show 0 < Complex.normSq U.det * 4 ^ card ι by positivity) using 1
    · simp only [size, Torus.vol, Torus.covol, show (2 : ℝ) ^ 2 = 4 by norm_num]; linear_combination -(ZLattice.covolume (A.lattice y.Λ) * 4 ^ card ι * ∏ i, y.weight i) * e
    · ring
  have q z : quad y.pol (U *ᵥ z) = ∑ i, ‖z i‖ ^ 2 := by
    rw [quad, herm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, o, one_mulVec]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']; norm_cast
  refine ⟨v, mem, by rintro rfl; simp at nz, U *ᵥ long.indicator z, ?_, ?_⟩
  · rw [mulVec_eq_sum]; refine sum_mem fun i _ => ?_
    by_cases h : i ∈ long; exacts [by rw [op_smul_eq_smul]; exact Submodule.smul_mem _ _ (m i h), by simp [h]]
  rw [← show U *ᵥ z = A.emb v from e, ← mulVec_sub, q, q, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
  have := w i
  have k := (le_div_iff₀ (w i)).1 ((Real.le_sqrt (norm_nonneg _) (by positivity)).1 (mem_closedBall_zero_iff.1 (k i trivial)))
  by_cases h : i ∈ long
  · rw [a i h] at k; simp only [Pi.sub_apply, Set.indicator_of_mem h, sub_self, norm_zero]; linarith [le_max_right C 2]
  · rw [b i h] at k; simp only [Pi.sub_apply, Set.indicator_of_notMem h, sub_zero]; nlinarith [sq_nonneg ‖z i‖]

theorem size_pos : 0 < y.size := mul_pos (A.vol_pos y.posDef) (Finset.prod_pos fun i _ => y.weight_pos i)

variable (ι) in
def radius (C : ℝ) : ℝ := 4 ^ (2 * card ι) * (C * (card ι * (8 * max C 2)))

variable {y}

theorem Round.pos (h : y.Round C) : 0 < C := y.size_pos.trans_le h.size_le

theorem Round.covers [Nonempty ι] (h : y.Round C) : y.Covers y.Λ (radius ι C) := by
  obtain ⟨long, l, s, ls, a, b, k⟩ := h.exists_long
  have ws i : y.weight i ≤ s := by by_cases m : i ∈ long; exacts [(a i m).trans_le ls, (b i m).le]
  have s0 := (y.weight_pos (Classical.arbitrary ι)).trans_le (ws _)
  obtain ⟨l, l0, ls, a⟩ : ∃ l, 0 < l ∧ l ≤ s ∧ ∀ i ∈ long, y.weight i = l := by
    obtain rfl | ⟨i, m⟩ := long.eq_empty_or_nonempty; exacts [⟨s, by simpa⟩, ⟨l, a i m ▸ y.weight_pos i, ls, a⟩]
  obtain ⟨v, m, nz, x, ax, le⟩ := y.exists_short ls a b h.size_le
  have := h.pos
  refine ⟨long, l, s, l0, ls, fun i m => (a i m).le, ws, Short.exists_near y.posDef.posSemidef l0.le s0.le (by positivity)
    (top_unique ((k v m nz).ge.trans (Submodule.span_mono fun b ⟨m, u, e, p, q⟩ => ⟨m, u *ᵥ x, p x ax, ?_⟩)))⟩
  have q z : quad y.pol (u *ᵥ z) ≤ C * quad y.pol z := q z
  grw [← e, ← mulVec_sub, q, q, ← le]; linarith

end SteinbergForms.Theta.Polarised
