import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Exponential
import Gln.GaussianModel.RationalPoints.Duality.BesselInequality

noncomputable section
namespace GaussianFoundations.Points.UnitaryFlowRepresentation
open Zeros MeasureTheory Filter Topology ComplexConjugate Submodule Set
open Complex (I)
open scoped InnerProductSpace Matrix Pointwise
variable {Z : Flow} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : UnitaryFlowRepresentation Z H) {S : Spectrum Z}

def Stable (W : Submodule ℂ H) : Prop := ∀ z, ∀ v ∈ W, R.U z v ∈ W

variable {R} {W K : Submodule ℂ H}

theorem exists_frequency {ι : Type} [Fintype ι] [DecidableEq ι] (π : Z →* Matrix ι ι ℂ) (c : Continuous π) (u : ∀ z, π z⁻¹ = star (π z)) (i : ι)
    (irr : ∀ M, (∀ z, Commute M (π z)) → ∃ c : ℂ, M = c • 1) : ∃ t : ℝ, ∀ z, π z = Complex.exp (t * Z.pos z * I) • π (Z.phase z) := by
  have mul (t z) : π (Z.real t * z) = π (Z.real t) i i • π z := by
    obtain ⟨c, e⟩ := irr _ fun z => Commute.map (Z.real_comm t z) π
    simp [e]
  obtain ⟨α, e⟩ := SlidingFunctions.Rankin.exists_eq_exp (f := fun t => π (Z.real t) i i) ((c.comp Z.continuous_real).matrix_elem i i) (by simp)
    fun s t => by simp only [Z.real_add, mul]; rfl
  have re : -α.re = α.re := by simpa [← Z.real_neg, e, Complex.norm_exp] using congr(‖$(u (Z.real 1)) i i‖)
  refine ⟨α.im, fun z => ?_⟩
  conv_lhs => rw [← Z.real_mul_phase z, mul, e, ← α.re_add_im, CharZero.neg_eq_self_iff.1 re]
  simp [mul_right_comm]

theorem le_part_of_minimal [FiniteDimensional ℂ W] (st : R.Stable W) (ne : W ≠ ⊥) (min : ∀ V < W, R.Stable V → V = ⊥) :
    ∃ (σ : URep Z) (t : ℝ), σ.Irreducible ∧ W ≤ R.part σ t := by
  obtain ⟨n, v, o, rfl⟩ : ∃ (n : ℕ) (v : Fin n → H), Orthonormal ℂ v ∧ span ℂ (range v) = W :=
    ⟨_, W.subtype ∘ (stdOrthonormalBasis ℂ W).toBasis, (stdOrthonormalBasis ℂ W).orthonormal.comp_linearIsometry W.subtypeₗᵢ, by
      rw [range_comp, span_image, Module.Basis.span_eq, map_subtype_top]⟩
  obtain ⟨i⟩ : Nonempty (Fin n) := not_isEmpty_iff.1 fun _ => ne (by simp)
  let φ := Fintype.linearCombination ℂ v
  have coord (x a) : ⟪v a, φ x⟫_ℂ = x a := o.inner_right_fintype x a
  have inj : Function.Injective φ := fun x y e => funext fun a => by rw [← coord x, e, coord]
  have range : LinearMap.range φ = _ := Fintype.range_linearCombination ℂ v
  obtain ⟨p, hp⟩ : ∃ p : Z → Matrix (Fin n) (Fin n) ℂ, ∀ z a, φ (p z a) = R.U z (v a) := by
    choose p e using fun z a => range.ge (st z (v a) (subset_span ⟨a, rfl⟩))
    exact ⟨p, e⟩
  have entry (z a b) : p z a b = ⟪v b, R.U z (v a)⟫_ℂ := by rw [← hp, coord]
  have act (z x) : R.U z (φ x) = φ (x ᵥ* p z) := by
    rw [Fintype.linearCombination_apply, Matrix.vecMul_eq_sum]; simp [hp]
  let π : Z →* Matrix (Fin n) (Fin n) ℂ := ⟨⟨p, by ext; simp [entry, orthonormal_iff_ite.1 o, Matrix.one_apply, eq_comm]⟩,
    fun z w => funext fun a => inj (by dsimp only; rw [hp, R.U_mul, ← hp, act]; rfl)⟩
  have c : Continuous π := continuous_matrix fun a b => (continuous_const.inner (R.continuous _)).congr fun z => (entry z a b).symm
  have u (z) : π z⁻¹ = star (π z) := show p z⁻¹ = star (p z) by ext a b; simp [entry, R.inner_U z⁻¹]
  have irr (M) (comm : ∀ z, Commute M (p z)) : ∃ c : ℂ, M = c • 1 := by
    have : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨c, ev⟩ := Module.End.exists_eigenvalue M.vecMulLinear
    have top : Module.End.eigenspace M.vecMulLinear c = ⊤ := not_lt_top_iff.1 fun lt => ev <| map_injective_of_injective inj <| by
      refine (min _ (by simpa [range] using map_strictMono_of_injective inj lt) ?_).trans (Submodule.map_bot _).symm
      rintro z _ ⟨x, m, rfl⟩
      refine ⟨x ᵥ* p z, Module.End.mem_eigenspace_iff.2 ?_, (act z x).symm⟩
      have : x ᵥ* M = c • x := Module.End.mem_eigenspace_iff.1 m
      change x ᵥ* p z ᵥ* M = _
      rw [Matrix.vecMul_vecMul, ← comm z, ← Matrix.vecMul_vecMul, this, Matrix.smul_vecMul]
    exact ⟨c, Matrix.ext_iff_vecMul.2 fun x => by simpa [Matrix.vecMul_smul] using top.ge (mem_top (x := x))⟩
  obtain ⟨t, e⟩ := exists_frequency π c u i irr
  let σ : URep Z := ⟨Fin n, π.comp Z.phase, c.comp (by fun_prop), by simp [u], by simp [Z.phase_apply, -map_mul, ← Z.real_add]⟩
  refine ⟨σ, t, ⟨⟨i⟩, fun M k => irr M fun z => ?_⟩, span_le.2 (range_subset_iff.2 (mem_part (σ := σ) fun z a => ?_))⟩
  · rw [show p z = _ from e z]; exact (k z).smul_right _
  · rw [show twist σ t z = p z from (e z).symm]
    exact (hp z a).symm.trans (mix_apply (p z) v a).symm

theorem Stable.le_of_part_le [FiniteDimensional ℂ W] (st : R.Stable W) (le : ∀ σ : URep Z, σ.Irreducible → ∀ t, R.part σ t ≤ K) : W ≤ K := by
  induction hn : Module.finrank ℂ W using Nat.strong_induction_on generalizing W with | _ n ih
  subst hn
  rcases eq_or_ne W ⊥ with rfl | ne
  · simp
  by_cases! min : ∀ V < W, R.Stable V → V = ⊥
  · obtain ⟨σ, t, i, l⟩ := le_part_of_minimal st ne min
    exact l.trans (le σ i t)
  obtain ⟨V, lt, s, ne⟩ := min
  have := finiteDimensional_of_le lt.le
  have lt' : Vᗮ ⊓ W < W := inf_lt_right.2 fun l => ne (V.orthogonal_disjoint.eq_bot_of_le (lt.le.trans l))
  rw [← sup_orthogonal_inf_of_hasOrthogonalProjection lt.le]
  exact sup_le (ih _ (finrank_lt_finrank_of_lt lt) s rfl)
    (ih _ (finrank_lt_finrank_of_lt lt') (fun z v m => ⟨fun u k => (R.inner_U ..).trans (m.1 _ (s _ u k)), st z v m.2⟩) rfl)

namespace Bessel
variable [CompleteSpace H] (B : R.Bessel S)
include B

theorem exists_central {δ : ℝ} (pos : 0 < δ) : ∃ T : H →L[ℂ] H, IsCompactOperator T ∧ (∀ u v, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ) ∧
    (∀ z v, T (R.U z v) = R.U z (T v)) ∧ ∀ v, (∀ z, dist z 1 < δ → 0 < (⟪v, R.U z v⟫_ℂ).re) → T v ≠ 0 := by
  let β (z : Z) := max (δ - dist z 1) 0
  have sq (z) : √(Z.exp z) ≠ 0 := (Real.sqrt_pos.2 (Z.exp_pos z)).ne'
  have k : HasCompactSupport β := .intro (isCompact_closedBall 1 δ) fun z n => by simpa [β] using (not_le.1 n).le
  have c : Continuous fun z => β z / √(Z.exp z) := .div (by fun_prop) (by fun_prop) sq
  have b := IsBdd.of_continuous c k.mul_right
  have eq (u v) : ⟪u, R.opL b v⟫_ℂ = ∫ z, β z • ⟪u, R.U z v⟫_ℂ := by simp only [opL_apply, R.inner_op b, mul_div_cancel₀ _ (sq _)]
  refine ⟨R.opL b, B.isCompact c b fun z => by positivity, fun u v => ?_, fun z v => ext_inner_left ℂ fun u => ?_, fun v p zero => ?_⟩
  · rw [← inner_conj_symm, eq, eq, ← integral_conj, ← integral_inv_eq_self]
    congr with z
    simp [β, R.inner_U z⁻¹, ← dist_inv_inv z⁻¹]
  · rw [R.inner_U, eq, eq, ← integral_mul_left_eq_self _ z⁻¹, ← integral_mul_right_eq_self _ z]
    congr with w
    rw [show β (z⁻¹ * (w * z)) = β w by simp only [β]; rw [← dist_mul_left z, ← dist_mul_right w 1 z]; simp]
    simp [R.U_mul, ← R.inner_U]
  have e := R.re_inner_op b v v
  simp only [show R.op _ v = 0 from zero, mul_div_cancel₀ _ (sq _), inner_zero_right, Complex.zero_re] at e
  have := R.continuous v
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (f := fun z => β z * (⟪v, R.U z v⟫_ℂ).re) (x := 1)
    (by fun_prop) k.mul_right (fun z => ?_) (mul_pos (by simpa [β]) (p 1 (by simpa))).ne').ne e
  rcases lt_or_ge (dist z 1) δ with l | l
  · exact mul_nonneg (le_max_right ..) (p z l).le
  · simp [β, l]

theorem exists_compact : ∃ T : ℕ → H →L[ℂ] H, (∀ n, IsCompactOperator (T n)) ∧ (∀ n u v, ⟪T n u, v⟫_ℂ = ⟪u, T n v⟫_ℂ) ∧
    (∀ n z v, T n (R.U z v) = R.U z (T n v)) ∧ ∀ v, (∀ n, T n v = 0) → v = 0 := by
  choose T k s c p using fun n : ℕ => B.exists_central (Nat.one_div_pos_of_nat (n := n))
  refine ⟨T, k, s, c, fun v zero => by_contra fun ne => ?_⟩
  have := R.continuous v
  obtain ⟨δ, pos, h⟩ := Metric.eventually_nhds_iff.1 <| ((by fun_prop : Continuous fun z => (⟪v, R.U z v⟫_ℂ).re).tendsto 1).eventually_const_lt
    (u := 0) (by rw [U_one]; exact (re_inner_self_pos (𝕜 := ℂ)).2 ne)
  obtain ⟨n, lt⟩ := exists_nat_one_div_lt pos
  exact p n v (fun z l => h (l.trans lt)) (zero n)

theorem dense_of_stable (le : ∀ W : Submodule ℂ H, FiniteDimensional ℂ W → R.Stable W → W ≤ K) : Dense (K : Set H) := by
  obtain ⟨T, k, s, c, sep⟩ := B.exists_compact
  rw [dense_iff_topologicalClosure_eq_top, topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  refine fun v m => sep v fun n => (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (k n) (s n)).le ?_
  rw [← iInf_orthogonal, Submodule.mem_iInf]
  intro μ y e
  rw [← s, show T n y = μ • y by simpa using e, inner_smul_left]
  rcases eq_or_ne μ 0 with rfl | ne
  · simp
  rw [m y (le _ (ContinuousLinearMap.finite_dimensional_eigenspace (k n) μ ne) (by simp +contextual [Stable, c]) e), mul_zero]

theorem dense (le : ∀ σ : URep Z, σ.Irreducible → ∀ t, R.part σ t ≤ K) : Dense (K : Set H) :=
  B.dense_of_stable fun _ _ st => st.le_of_part_le le

open TopologicalSpace in
theorem separable : SeparableSpace H := by
  obtain ⟨T, k, s, -, sep⟩ := B.exists_compact
  have d : Dense (span ℂ (⋃ (n) (r : ℕ), T n '' Metric.ball 0 r) : Set H) := by
    rw [dense_iff_topologicalClosure_eq_top, topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    refine fun v m => sep v fun n => (inner_self_eq_zero (𝕜 := ℂ)).1 ((s ..).symm.trans (m _ (subset_span ?_)))
    obtain ⟨r, lt⟩ := exists_nat_gt ‖T n v‖
    exact mem_iUnion₂.2 ⟨n, r, _, mem_ball_zero_iff.2 lt, rfl⟩
  exact d.isSeparable_iff.1 <| .span <| .iUnion fun n => .iUnion fun r =>
    ((k n).isCompact_closure_image_ball (f := (T n).1) r).isSeparable.mono subset_closure

theorem recurrent (z : Z) {s : Set H} {ε : ℝ} (fin : s.Finite) (pos : 0 < ε) : ∃ᶠ n : ℕ in atTop, ∀ v ∈ s, ‖R.U (z ^ n) v - v‖ < ε := by
  let K : Submodule ℂ H :=
    { carrier := {v | ∃ C, IsCompact C ∧ ∀ z, R.U z v ∈ C}
      zero_mem' := ⟨{0}, by simp⟩
      add_mem' := fun ⟨C, c, m⟩ ⟨D, d, n⟩ => ⟨C + D, c.add d, fun z => by simpa using add_mem_add (m z) (n z)⟩
      smul_mem' := fun a _ ⟨C, c, m⟩ => ⟨a • C, c.smul a, fun z => by simpa using smul_mem_smul_set (m z)⟩ }
  have d := B.dense_of_stable (K := K) fun W _ st v m =>
    ⟨_, (isCompact_closedBall (0 : W) ‖v‖).image continuous_subtype_val, fun z => ⟨⟨_, st z v m⟩, by simp, rfl⟩⟩
  choose w m near using fun v => d.exists_dist_lt v (by positivity : 0 < ε / 3)
  choose C c m using m
  have := fin.fintype
  obtain ⟨_, -, φ, mono, lim⟩ := (isCompact_univ_pi fun v : s => c v).tendsto_subseq (x := fun n (v : s) => R.U (z ^ n) (w v)) fun n v _ => m ..
  obtain ⟨N, close⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε / 3) (by positivity)
  refine frequently_atTop.2 fun a => ⟨φ (a + N) - φ N, Nat.le_sub_of_add_le (mono.add_le_nat ..), fun v m => ?_⟩
  have := (dist_le_pi_dist _ _ ⟨v, m⟩).trans_lt (close (a + N) (by omega))
  dsimp only [Function.comp] at this
  rw [← pow_sub_mul_pow z (mono.monotone (by omega : N ≤ a + N)), R.U_mul, LinearIsometryEquiv.dist_map] at this
  rw [← dist_eq_norm]
  refine (dist_triangle4 _ (R.U (z ^ (φ (a + N) - φ N)) (w v)) (w v) _).trans_lt ?_
  rw [LinearIsometryEquiv.dist_map, dist_comm (w v)]
  linarith [near v]

theorem surjective (f : H →ₗᵢ[ℂ] H) (comm : ∀ z v, f (R.U z v) = R.U z (f v)) : Function.Surjective f := by
  refine fun v => f.isometry.isClosedEmbedding.isClosed_range.closure_subset
    (B.dense (K := LinearMap.range f.1) (fun σ i t => part_le.2 fun v m a => ?_) v)
  obtain ⟨k, e⟩ := B.finite i t
  have : Module.Finite ℂ (R.copies σ t) := Module.finite_of_rank_eq_nat e
  let g : Module.End ℂ (R.copies σ t) := (f.1.compLeft σ.ι).restrict fun v m z a => by simp [← comm, m z, mix_apply]
  obtain ⟨w, e⟩ := LinearMap.surjective_of_injective (f := g) (fun v w e => by ext a; exact f.injective congr($e.1 a)) ⟨v, m⟩
  exact ⟨w.1 a, congr($e.1 a)⟩

theorem discrete : R.Discrete := by
  refine ⟨B.recurrent, B.separable, B.surjective, fun {ι u v} same d => ?_⟩
  simp only [← Finsupp.range_linearCombination] at d ⊢
  have key (z x y) : ⟪R.U z (Finsupp.linearCombination ℂ v x), Finsupp.linearCombination ℂ v y⟫_ℂ =
      ⟪R.U z (Finsupp.linearCombination ℂ u x), Finsupp.linearCombination ℂ u y⟫_ℂ := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, sum_inner, inner_smul_left, inner_smul_right, same]
  obtain ⟨f, e⟩ : ∃ f : H →ₗᵢ[ℂ] H, ∀ x, f (Finsupp.linearCombination ℂ u x) = Finsupp.linearCombination ℂ v x :=
    ⟨_, LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ v) (e := Finsupp.linearCombination ℂ u) d fun x => by
      simpa only [U_one, ← norm_eq_sqrt_re_inner] using congr(√(RCLike.re $(key 1 x x)))⟩
  have all (z) : ∀ x y, ⟪R.U z (f x), f y⟫_ℂ = ⟪R.U z x, y⟫_ℂ :=
    DenseRange.induction_on₂ (e := Finsupp.linearCombination ℂ u) d (isClosed_eq (by fun_prop) (by fun_prop)) fun x y => by simp only [e, key]
  have onto := B.surjective f fun z x => .symm <| sub_eq_zero.1 <| (inner_self_eq_zero (𝕜 := ℂ)).1 <| by
    rw [inner_sub_sub_self, ← inner_conj_symm (f _) (R.U z _), all]; simp
  exact (onto.denseRange.comp d f.continuous).mono (range_subset_iff.2 fun x => ⟨x, (e x).symm⟩)

end Bessel
end GaussianFoundations.Points.UnitaryFlowRepresentation
