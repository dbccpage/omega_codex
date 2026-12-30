import Gln.GaussianModel.Foundations.Galois.CompactGroups.PeterWeyl

noncomputable section
namespace GaussianFoundations.Galois
open MeasureTheory Set Filter Topology
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {A : Type} [CStarAlgebra A] [FiniteDimensional ℂ A]

structure IsTrace (τ : A →L[ℝ] ℝ) : Prop where
  comm (x y) : τ (x * y) = τ (y * x)
  map_star (x) : τ (star x) = τ x
  eq_zero (x) : τ (x * star x) ≤ 0 → x = 0

open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem exists_isTrace (n : ℕ) : ∃ τ, IsTrace (A := Matrix (Fin n) (Fin n) ℂ) τ :=
  ⟨Complex.reCLM.comp (Matrix.traceLinearMap _ ℝ ℂ).toContinuousLinearMap, fun x y => congr($(x.trace_mul_comm y).re),
    fun x => congr($(x.trace_conjTranspose).re), fun x h =>
      have p := x.posSemidef_self_mul_conjTranspose.trace_nonneg
      Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 (le_antisymm (Complex.le_def.2 ⟨h, (Complex.le_def.1 p).2.symm⟩) p)⟩

variable {τ : A →L[ℝ] ℝ} (t : IsTrace τ) (ρ : G →* A) (c : Continuous ρ) (u : ∀ g, star (ρ g) = ρ g⁻¹)
include t c u

theorem IsTrace.unique_max :
    ∀ᶠ T in 𝓝 1, ∀ a b, (∀ g, τ (T * ρ g) ≤ τ (T * ρ a)) → (∀ g, τ (T * ρ g) ≤ τ (T * ρ b)) → ρ a = ρ b := by
  by_contra n
  obtain ⟨T, one, h⟩ := exists_seq_forall_of_frequently (not_eventually.1 n)
  push Not at h
  choose a b ha hb ne using h
  obtain ⟨U, l⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  replace one := one.mono_left l
  have tr {f : ℕ → A} {x} (h : Tendsto f U (𝓝 x)) : Tendsto (fun n => τ (f n)) U (𝓝 (τ x)) := (τ.continuous.tendsto _).comp h
  have lim {a : ℕ → G} (h : ∀ n g, τ (T n * ρ g) ≤ τ (T n * ρ (a n))) : Tendsto (fun n => ρ (a n)) U (𝓝 1) := by
    obtain ⟨g, -, l⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map a) univ_mem
    have l : Tendsto (fun n => ρ (a n)) U _ := (c.tendsto g).comp l
    have := le_of_tendsto_of_tendsto' (tr one) (tr (one.mul l)) fun n => by simpa using h n 1
    rwa [sub_eq_zero.1 (t.eq_zero (ρ g - 1) ?_)] at l
    have e : ρ g * star (ρ g) = 1 := by simp [u, ← map_mul]
    simp [mul_sub, sub_mul, e, t.map_star] at this ⊢; linarith
  let D (n) := ‖ρ (a n) - ρ (b n)‖⁻¹ • (ρ (a n) - ρ (b n))
  obtain ⟨X, m, l : Tendsto D U (𝓝 X)⟩ := (isCompact_sphere (0 : A) 1).ultrafilter_le_nhds' (U.map D)
    (univ_mem' (f := U.1) fun n => by simp [D, norm_smul, sub_eq_zero, ne])
  have orth {S : A} {k : G} (h : ∀ g, τ (S * ρ g) ≤ τ (S * ρ k)) : τ (S * ρ k * star X) = 0 := by
    have e (n g) : τ (S * ρ k * star (D n) * ρ g) = ‖ρ (a n) - ρ (b n)‖⁻¹ * (τ (S * ρ (k * (a n)⁻¹ * g)) - τ (S * ρ (k * (b n)⁻¹ * g))) := by
      simp [D, u, mul_sub, sub_mul, mul_assoc]
    rw [← mul_one (_ * star X)]
    refine le_antisymm (le_of_tendsto' (tr ((l.star.const_mul _).mul (lim hb))) fun n => ?_)
      (ge_of_tendsto' (tr ((l.star.const_mul _).mul (lim ha))) fun n => ?_) <;> rw [e, inv_mul_cancel_right]
    exacts [mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (h _)), mul_nonneg (by positivity) (sub_nonneg.2 (h _))]
  have := le_of_tendsto' (b := 0) (tr ((one.mul l).mul_const (star X))) fun n => by simp [D, mul_sub, sub_mul, orth (ha n), orth (hb n)]
  simp [t.eq_zero X (by simpa using this)] at m

theorem IsTrace.eventually_inner [IsTopologicalGroup G] {X : Type} [TopologicalSpace X] (α : X → G →* G)
    (k : Continuous fun p : X × G => α p.1 p.2) {o : X} (e : ∀ x, α o x = x) : ∀ᶠ z in 𝓝 o, ∃ a, ∀ x, ρ (α z x) = ρ (a⁻¹ * x * a) := by
  borelize G
  obtain ⟨μ, _, _⟩ := exists_haar G
  let T (z) := ∫ y, ρ (α z y * y⁻¹) ∂μ
  have k : Continuous fun p : X × G => ρ (α p.1 p.2 * p.2⁻¹) := c.comp (k.mul continuous_snd.inv)
  have : Continuous T := continuousOn_univ.1 (continuousOn_integral_of_compact_support isCompact_univ k.continuousOn (by simp))
  filter_upwards [(this.tendsto' o 1 (by simp [T, e, -map_mul])).eventually (t.unique_max ρ c u)] with z h
  have i : Integrable (fun y => ρ (α z y * y⁻¹)) μ := (k.comp (.prodMk_right z)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have comm (x) : T z * ρ x = ρ (α z x) * T z := by
    rw [← integral_mul_const_of_integrable i, ← integral_const_mul_of_integrable i, ← integral_mul_left_eq_self _ x]
    simp only [← ρ.map_mul]; simp [mul_assoc]
  obtain ⟨a, -, m⟩ := isCompact_univ.exists_isMaxOn (f := fun g => τ (T z * ρ g)) univ_nonempty (by fun_prop)
  rw [isMaxOn_univ_iff] at m
  refine ⟨a, fun x => ?_⟩
  have := h a (x * a * (α z x)⁻¹) m fun g => (m g).trans_eq <| by
    rw [ρ.map_mul, ρ.map_mul, ← mul_assoc, ← mul_assoc, comm x, t.comm _ (ρ _⁻¹), ← mul_assoc, ← mul_assoc, ← ρ.map_mul]; simp
  simpa only [← ρ.map_mul, mul_assoc, inv_mul_cancel, mul_one, one_mul] using congr(ρ a⁻¹ * $this * ρ (α z x))

end GaussianFoundations.Galois
