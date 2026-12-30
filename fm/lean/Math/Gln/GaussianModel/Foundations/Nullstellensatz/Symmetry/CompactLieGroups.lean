import Gln.GaussianModel.Foundations.Galois.CompactGroups.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois MeasureTheory Set Metric
open scoped RealInnerProductSpace

structure MatrixGroup (G : Type) [Group G] [TopologicalSpace G] where
  E : Type
  [ring : NormedRing E]
  [space : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [tower : IsScalarTower ℝ E E]
  [comm : SMulCommClass ℝ E E]
  toHom : G →* E
  continuous' : Continuous toHom
  injective' : Function.Injective toHom
  left' (g x) : ‖toHom g * x‖ = ‖x‖
  right' (g x) : ‖x * toHom g‖ = ‖x‖

namespace MatrixGroup
attribute [instance] ring space finite tower comm
variable {G : Type} [Group G] [TopologicalSpace G] (M : MatrixGroup G) {g h : G} {n y z : M.E}

instance : MeasurableSpace M.E := borel _
instance : BorelSpace M.E := ⟨rfl⟩

@[coe] def toFun (g : G) : M.E := M.toHom g
instance : CoeFun (MatrixGroup G) fun M => G → M.E := ⟨toFun⟩

@[simp] protected theorem map_one : M 1 = 1 := M.toHom.map_one
protected theorem map_mul (g h) : M (g * h) = M g * M h := M.toHom.map_mul g h
@[simp] theorem mul_inv (g) : M g * M g⁻¹ = 1 := by simp [← M.map_mul]
@[simp] theorem inv_mul (g) : M g⁻¹ * M g = 1 := by simp [← M.map_mul]
@[fun_prop] protected theorem continuous : Continuous M := M.continuous'
@[fun_prop] protected theorem measurable [MeasurableSpace G] [OpensMeasurableSpace G] : Measurable M := M.continuous.measurable
protected theorem injective : Function.Injective M := M.injective'
@[simp] theorem norm_mul_left (g x) : ‖M g * x‖ = ‖x‖ := M.left' g x
@[simp] theorem norm_mul_right (g x) : ‖x * M g‖ = ‖x‖ := M.right' g x
theorem norm_apply (g) : ‖M g‖ = ‖(1 : M.E)‖ := by simpa using M.norm_mul_left g 1

@[simp] theorem inner_mul_left (g x y) : ⟪M g * x, M g * y⟫ = ⟪x, y⟫ := by
  simp [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← mul_add]
@[simp] theorem inner_mul_right (g x y) : ⟪x * M g, y * M g⟫ = ⟪x, y⟫ := by
  simp [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← add_mul]

@[simp] theorem norm_sub_left (k g h) : ‖M (k * g) - M (k * h)‖ = ‖M g - M h‖ := by simp [M.map_mul, ← mul_sub]
@[simp] theorem norm_sub_right (k g h) : ‖M (g * k) - M (h * k)‖ = ‖M g - M h‖ := by simp [M.map_mul, ← sub_mul]
@[simp] theorem norm_sub_inv (g h) : ‖M g⁻¹ - M h⁻¹‖ = ‖M g - M h‖ := by
  rw [← M.norm_sub_left g, ← M.norm_sub_right h, norm_sub_rev]; simp

include M in
theorem noSmallSubgroups : NoSmallSubgroups G :=
  letI : NormedAlgebra ℝ M.E := { Algebra.ofModule (R := ℝ) (A := M.E) smul_mul_assoc mul_smul_comm with norm_smul_le := norm_smul_le }
  noSmallSubgroups_of_injective M.toHom M.continuous M.injective

section
open scoped Matrix Matrix.Norms.Frobenius
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem frobenius_sq (x : Matrix ι ι ℂ) : ‖x‖ ^ 2 = (xᴴ * x).trace.re := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

def ofUnitary (π : G →* Matrix.unitaryGroup ι ℂ) (c : Continuous π) (i : Function.Injective π) : MatrixGroup G :=
  letI : InnerProductSpace ℝ (Matrix ι ι ℂ) :=
    { inner x y := (xᴴ * y).trace.re
      norm_sq_eq_re_inner := frobenius_sq
      conj_inner_symm x y := by simp [Matrix.trace, Matrix.mul_apply, mul_comm]
      add_left x y z := by simp [add_mul]
      smul_left x y r := by simp }
  { E := Matrix ι ι ℂ
    toHom := (Submonoid.subtype _).comp π
    continuous' := continuous_subtype_val.comp c
    injective' := Subtype.val_injective.comp i
    left' g x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      have : (π g).1ᴴ * (π g).1 = 1 := (π g).2.1
      rw [frobenius_sq, frobenius_sq]; simp [mul_assoc, ← mul_assoc (π g).1ᴴ, this]
    right' g x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      have : (π g).1 * (π g).1ᴴ = 1 := (π g).2.2
      rw [frobenius_sq, frobenius_sq, Matrix.trace_mul_comm, Matrix.trace_mul_comm xᴴ]; simp [mul_assoc, ← mul_assoc (π g).1, this] }

theorem inner_ofUnitary (π : G →* Matrix.unitaryGroup ι ℂ) (c i g h) :
    ⟪ofUnitary π c i g, ofUnitary π c i h⟫ = ((π g).1ᴴ * (π h).1).trace.re := rfl

theorem nonempty [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (h : NoSmallSubgroups G) : Nonempty (MatrixGroup G) := by
  obtain ⟨V, v, h⟩ := h
  obtain ⟨n, ρ, c, s, k⟩ := exists_rep v
  have i := ρ.ker_eq_bot_iff.1 (h _ k)
  exact ⟨ofUnitary (ρ.codRestrict _ fun g => by simp [Matrix.mem_unitaryGroup_iff, s, ← map_mul]) (c.subtype_mk _)
    fun _ _ e => i (congrArg Subtype.val e)⟩

end

def normal : Submodule ℝ M.E where
  carrier := {n | ∃ C, ∀ x, |⟪n, M x - 1⟫| ≤ C * ‖M x - 1‖ ^ 2}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨C, h⟩ ⟨D, k⟩ => ⟨C + D, fun x => by rw [inner_add_left, add_mul]; exact (abs_add_le ..).trans (add_le_add (h x) (k x))⟩
  smul_mem' := fun c _ ⟨C, h⟩ => ⟨|c| * C, fun x => by rw [real_inner_smul_left, abs_mul, mul_assoc]; gcongr; exact h x⟩

theorem exists_kappa : ∃ κ > 0, ∀ n ∈ M.normal, ∀ x, |⟪n, M x - 1⟫| ≤ κ * ‖n‖ * ‖M x - 1‖ ^ 2 := by
  let f (x : G) : M.normal →L[ℝ] ℝ := (‖M x - 1‖ ^ 2)⁻¹ • (innerSL ℝ (M x - 1)).comp M.normal.subtypeL
  have e x n : ‖f x n‖ = |⟪n.1, M x - 1⟫| / ‖M x - 1‖ ^ 2 := by
    rw [real_inner_comm]; simp [f, div_eq_inv_mul, -map_sub]
  obtain ⟨C, h⟩ := banach_steinhaus (g := f) fun n => let ⟨C, h⟩ := n.2
    ⟨|C|, fun x => e x n ▸ div_le_of_le_mul₀ (by positivity) (abs_nonneg _) ((h x).trans (by gcongr; exact le_abs_self C))⟩
  refine ⟨max C 1, by simp, fun n m x => ?_⟩
  obtain z | z := eq_or_ne (M x - 1) 0; · simp [z]
  exact (div_le_iff₀ (by positivity)).1 ((e x ⟨n, m⟩).ge.trans ((f x).le_of_opNorm_le (le_max_of_le_left (h x)) ⟨n, m⟩))

def κ : ℝ := M.exists_kappa.choose

theorem κ_pos : 0 < M.κ := M.exists_kappa.choose_spec.1

theorem normal_le (m : n ∈ M.normal) (x) : |⟪n, M x - 1⟫| ≤ M.κ * ‖n‖ * ‖M x - 1‖ ^ 2 := M.exists_kappa.choose_spec.2 n m x

def Nearest (y : M.E) (g : G) : Prop := ∀ h, ‖y - M g‖ ≤ ‖y - M h‖

variable {M}

theorem Nearest.mul (k : M.Nearest y g) (h) : M.Nearest (y * M h) (g * h) := fun x => by
  rw [← inv_mul_cancel_right x h, M.map_mul, M.map_mul _ h]; simpa [← sub_mul] using k _

theorem Nearest.mem_normal (k : M.Nearest y 1) : y - 1 ∈ M.normal := by
  have up x : 2 * ⟪y - 1, M x - 1⟫ ≤ ‖M x - 1‖ ^ 2 := by
    have a := norm_sub_sq_real (y - 1) (M x - 1); have b := pow_le_pow_left₀ (norm_nonneg _) (k x) 2
    rw [sub_sub_sub_cancel_right] at a; rw [M.map_one] at b; linarith
  refine ⟨1 + ‖y - 1‖, fun x => ?_⟩
  have e : (M x⁻¹ - 1) + (M x - 1) = M x⁻¹ * ((M x - 1) * (M x - 1)) := by simp [mul_sub, sub_mul, ← mul_assoc]; abel
  have a : ‖(M x⁻¹ - 1) + (M x - 1)‖ ≤ ‖M x - 1‖ ^ 2 := by rw [e, M.norm_mul_left, sq]; exact norm_mul_le ..
  have b := (abs_le.1 ((abs_real_inner_le_norm (y - 1) _).trans (mul_le_mul_of_nonneg_left a (norm_nonneg _)))).1
  have c := up x⁻¹
  rw [inner_add_right] at b; rw [show ‖M x⁻¹ - 1‖ = ‖M x - 1‖ by simpa using M.norm_sub_inv x 1] at c
  have p : 0 ≤ ‖y - 1‖ * ‖M x - 1‖ ^ 2 := by positivity
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [up x, sq_nonneg ‖M x - 1‖]

theorem Nearest.inner_le (k : M.Nearest y g) (x) : |⟪y - M g, M x - M g⟫| ≤ M.κ * ‖y - M g‖ * ‖M x - M g‖ ^ 2 := by
  have := M.normal_le (mul_inv_cancel g ▸ k.mul g⁻¹).mem_normal (x * g⁻¹)
  rwa [← M.mul_inv g, M.map_mul, ← sub_mul, ← sub_mul, M.inner_mul_right, M.norm_mul_right, M.norm_mul_right] at this

theorem Nearest.norm_sub_le (a : M.Nearest y g) (b : M.Nearest z h) (p : 4 * M.κ * ‖y - M g‖ ≤ 1) (q : 4 * M.κ * ‖z - M h‖ ≤ 1) :
    ‖M g - M h‖ ≤ 2 * ‖y - z‖ := by
  have u := (le_abs_self _).trans (a.inner_le h); have v := (le_abs_self _).trans (b.inner_le g)
  have e : ‖M g - M h‖ ^ 2 = ⟪y - z, M g - M h⟫ + ⟪y - M g, M h - M g⟫ + ⟪z - M h, M g - M h⟫ := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]; ring
  rw [norm_sub_rev (M h)] at u
  have : ‖M g - M h‖ ^ 2 ≤ 2 * ‖y - z‖ * ‖M g - M h‖ := by
    linear_combination 2 * (e + u + v + real_inner_le_norm (y - z) (M g - M h)) + ‖M g - M h‖ ^ 2 / 2 * (p + q)
  nlinarith [norm_nonneg (M g - M h), norm_nonneg (y - z)]

theorem Nearest.infDist_eq (k : M.Nearest y g) : infDist y (range M) = ‖y - M g‖ :=
  ((infDist_le_dist_of_mem (mem_range_self g)).trans_eq (dist_eq_norm ..)).antisymm
    ((le_infDist (range_nonempty _)).2 (by rintro _ ⟨h, rfl⟩; simpa only [dist_eq_norm] using k h))

theorem Nearest.mean_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {x : Ω → G}
    (k : M.Nearest y g) (m : AEStronglyMeasurable (fun ω => M (x ω)) μ) (e : ∫ ω, M (x ω) ∂μ = y) :
    ‖y - M g‖ ≤ 2 * M.κ * ∫ ω, ‖M (x ω) - y‖ ^ 2 ∂μ := by
  have l z : MemLp (fun ω => M (x ω) - z) 2 μ := (MemLp.of_bound m _ (.of_forall fun _ => (M.norm_apply _).le)).sub (memLp_const z)
  have i z := (l z).integrable one_le_two
  have s : Integrable (fun ω => ‖M (x ω) - y‖ ^ 2) μ := (l y).integrable_norm_pow two_ne_zero
  have p := M.κ_pos
  obtain z | z := eq_or_ne (y - M g) 0; · rw [z, norm_zero]; positivity
  have b ω : ‖y - M g‖ ^ 2 + (1 - 2 * M.κ * ‖y - M g‖) * ⟪y - M g, M (x ω) - y⟫ ≤ 2 * M.κ * ‖y - M g‖ * ‖M (x ω) - y‖ ^ 2 := by
    have a := (le_abs_self _).trans (k.inner_le (x ω)); have b := pow_le_pow_left₀ (norm_nonneg _) (k (x ω)) 2
    rw [show M (x ω) - M g = (y - M g) + (M (x ω) - y) by abel, inner_add_right, norm_add_sq_real, real_inner_self_eq_norm_sq] at a; rw [norm_sub_rev y (M (x ω))] at b
    linear_combination a + M.κ * ‖y - M g‖ * b
  have j := ((i y).const_inner (𝕜 := ℝ) (y - M g)).const_mul (1 - 2 * M.κ * ‖y - M g‖)
  replace b := integral_mono ((integrable_const _).add j) (s.const_mul _) b
  rw [integral_add' (integrable_const _) j, integral_const_mul, integral_const_mul, integral_inner (i y),
    integral_sub (by simpa using i 0) (integrable_const _), e] at b
  simp only [integral_const, probReal_univ, one_smul, sub_self, inner_zero_right] at b
  exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.2 z)

theorem Nearest.average_le {α : Type*} [Fintype α] [Nonempty α] {x : α → G} (k : M.Nearest y g)
    (e : (Fintype.card α : ℝ)⁻¹ • ∑ a, M (x a) = y) : ‖y - M g‖ ≤ 2 * M.κ * ((Fintype.card α : ℝ)⁻¹ * ∑ a, ‖M (x a) - y‖ ^ 2) := by
  let _ : MeasurableSpace α := ⊤
  simpa [PMF.integral_eq_sum, Finset.mul_sum] using
    k.mean_le (μ := (PMF.uniformOfFintype α).toMeasure) (x := x) .of_discrete (by simpa [PMF.integral_eq_sum, Finset.smul_sum] using e)

variable (M) [CompactSpace G]

theorem isClosedEmbedding : Topology.IsClosedEmbedding M := M.continuous.isClosedEmbedding M.injective

theorem exists_nearest (y : M.E) : ∃ g, M.Nearest y g :=
  let ⟨g, _, h⟩ := isCompact_univ.exists_isMinOn (f := fun g => ‖y - M g‖) univ_nonempty (by fun_prop)
  ⟨g, fun x => h (mem_univ x)⟩

theorem exists_projection [MeasurableSpace G] [BorelSpace G] :
    ∃ p : M.E → G, Measurable p ∧ ∀ y g, 4 * M.κ * ‖y - M g‖ ≤ 1 → M.Nearest y (p y) := by
  classical
  choose p h using M.exists_nearest
  let U := {y | 4 * M.κ * infDist y (range M) ≤ 1}
  have c : ContinuousOn p U := M.isClosedEmbedding.continuousOn_iff.2 <| LipschitzOnWith.continuousOn (K := 2) <| .of_dist_le_mul fun y a z b => by
    simpa [dist_eq_norm] using (h y).norm_sub_le (h z) ((h y).infDist_eq ▸ a) ((h z).infDist_eq ▸ b)
  refine ⟨U.piecewise p 1, c.measurable_piecewise continuousOn_const (measurableSet_le (by fun_prop) (by fun_prop)), fun y g l => ?_⟩
  rw [piecewise_eq_of_mem]; · exact h y
  have := M.κ_pos
  exact le_trans (by rw [(h y).infDist_eq]; gcongr; exact h y g) l

end MatrixGroup
end GaussianFoundations.Nullstellensatz
