import Gln.GaussianModel.FormsAsCovers.Correspondence.Recurrences.Main
import Gln.GaussianModel.FormsAsCovers.Correspondence.GraphAverage
import Gln.GaussianModel.FormsAsCovers.Period.Basic

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Close Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place DegOne)

variable {F : Type} [Field F] [NumberField F] {Y : GaussianFoundations.Flow} {Fr : DegOne F → Y} {A : Submodule ℝ (Y → ℝ)} {φ : Y → ℝ}

variable (A φ) in
def IsLimit : Prop := ∃ r, SupportedInSlab r φ ∧ ∀ ε > 0, ∃ ψ ∈ A, SupportedInSlab r ψ ∧ ∀ y, |ψ y - φ y| ≤ ε

variable (A) in
structure IsDense : Prop where
  profile {ψ : Y → ℝ} : ψ ∈ A → Continuous ψ ∧ HasCompactSupport ψ
  limit {φ : Y → ℝ} : Continuous φ → HasCompactSupport φ → IsLimit A φ

theorem supportedInSlab_add {r s : ℝ} {ψ} (h : SupportedInSlab r φ) (k : SupportedInSlab s ψ) : SupportedInSlab (max r s) (φ + ψ) := fun y l => by simp [h y (max_lt_iff.1 l).1, k y (max_lt_iff.1 l).2]

theorem IsLimit.add {ψ} (h : IsLimit A φ) (k : IsLimit A ψ) : IsLimit A (φ + ψ) :=
  let ⟨_, a, h⟩ := h; let ⟨_, b, k⟩ := k; ⟨_, supportedInSlab_add a b, fun _ p => let ⟨_, x, a, h⟩ := h _ (half_pos p); let ⟨_, y, b, k⟩ := k _ (half_pos p)
    ⟨_, add_mem x y, supportedInSlab_add a b, fun y => by dsimp; grw [add_sub_add_comm, abs_add_le, h, k, add_halves]⟩⟩

theorem IsLimit.exists_moments (limit : IsLimit A φ) (h : ∀ {ψ}, ψ ∈ A → Continuous ψ ∧ HasCompactSupport ψ)
    (V : Submodule ℝ (Y → ℝ)) [FiniteDimensional ℝ V] (cont : ∀ f ∈ V, Continuous f) (c : Continuous φ) (k : HasCompactSupport φ) :
    ∃ r, SupportedInSlab r φ ∧ ∀ ε > 0, ∃ ψ ∈ A, SupportedInSlab r ψ ∧ (∀ y, |ψ y - φ y| ≤ ε) ∧ ∀ f ∈ V, ∫ y, ψ y * f y = ∫ y, φ y * f y := by
  let b := Module.finBasis ℝ V
  have int {ψ : Y → ℝ} (a : Continuous ψ ∧ HasCompactSupport ψ) (f : V) : Integrable fun y => ψ y * f.1 y := (a.1.mul (cont _ f.2)).integrable_of_hasCompactSupport a.2.mul_right
  let Λ : A →ₗ[ℝ] _ → ℝ := ⟨⟨fun ψ i => ∫ y, ψ.1 y * (b i).1 y, fun ψ χ => funext fun i => by simpa [add_mul] using integral_add (int (h ψ.2) (b i)) (int (h χ.2) (b i))⟩,
    fun r ψ => funext fun i => by simp [mul_assoc, integral_const_mul]⟩
  obtain ⟨r, slab, near⟩ := limit
  choose ψ m slabs near using fun j : ℕ => near _ (Nat.one_div_pos_of_nat (n := j))
  have lim : Tendsto (fun j => Λ ⟨ψ j, m j⟩) atTop (𝓝 fun i => ∫ y, φ y * (b i).1 y) := tendsto_pi_nhds.2 fun i => by
    have compact : IsCompact {y : Y | |Y.pos y| ≤ r} := by simpa using Period.isCompact_abs_pos_sub_le (Z := Y) r 0
    obtain ⟨C, le⟩ := compact.exists_bound_of_continuousOn (cont _ (b i).2).continuousOn
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun j => ?_)
      (by simpa only [zero_mul] using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const C).mul_const (volume.real {y : Y | |Y.pos y| ≤ r})))
    erw [← integral_sub (int (h (m j)) _) (int ⟨c, k⟩ _)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {y : Y | |Y.pos y| ≤ r}) fun y l => by simp [slab y (not_le.1 l), slabs j y (not_le.1 l)]]
    exact norm_setIntegral_le_of_norm_le_const compact.measure_lt_top fun y l => by grw [← sub_mul, norm_mul, le y l, Real.norm_eq_abs, near]; exact (norm_nonneg _).trans (le y l)
  have mem : _ ∈ Λ.range := Λ.range.closed_of_finiteDimensional.mem_of_tendsto lim (.of_forall fun _ => ⟨_, rfl⟩)
  let e := Module.finBasis ℝ Λ.range
  choose χ eq using fun i => (e i).2
  let a (j) := e.equivFun (⟨_, mem⟩ - ⟨Λ ⟨ψ j, m j⟩, _, rfl⟩)
  have zero : Tendsto a atTop (𝓝 0) := (e.equivFunL.continuous.tendsto' 0 0 (map_zero _)).comp (tendsto_subtype_rng.2 (by simpa using lim.const_sub fun i => ∫ y, φ y * (b i).1 y))
  choose C le using fun i => (h (χ i).2).1.bounded_above_of_compact_support (h (χ i).2).2
  choose s out using fun i => exists_supportedInSlab (h (χ i).2).2
  obtain ⟨R, big⟩ := Finite.exists_le s
  refine ⟨max r R, fun y l => slab y (max_lt_iff.1 l).1, fun ε p => ?_⟩
  obtain ⟨j, l⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.add (tendsto_finsetSum .univ fun i _ => (tendsto_pi_nhds.1 zero i).abs.mul_const (C i))).eventually_le_const
    (u := ε) (by simpa)).exists
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : A, Ψ = ⟨ψ j, m j⟩ + ∑ i, a j i • χ i := ⟨_, rfl⟩
  refine ⟨Ψ, Ψ.2, hΨ ▸ supportedInSlab_add (slabs j) fun y l => by simp [fun i => out i y ((big i).trans_lt l)], fun y => ?_, fun f i => ?_⟩
  · simp only [hΨ, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    grw [add_sub_right_comm, abs_add_le, near, Finset.abs_sum_le_sum_abs, ← l]
    gcongr with i; grw [abs_mul, ← le i y, Real.norm_eq_abs]
  have same : Λ Ψ = fun i => ∫ y, φ y * (b i).1 y := by
    have := congrArg Subtype.val (e.sum_equivFun (⟨_, mem⟩ - ⟨Λ ⟨ψ j, m j⟩, _, rfl⟩))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_sub] at this
    simp only [hΨ, map_add, map_sum, map_smul, eq, a, this, add_sub_cancel]
  let I (ψ : Y → ℝ) (a : Continuous ψ ∧ HasCompactSupport ψ) : V →ₗ[ℝ] ℝ :=
    ⟨⟨fun f => ∫ y, ψ y * f.1 y, fun f g => by simpa [mul_add] using integral_add (int a f) (int a g)⟩, fun r f => by simp [mul_left_comm _ r, integral_const_mul]⟩
  exact LinearMap.congr_fun (b.ext (f₁ := I Ψ (h Ψ.2)) (f₂ := I φ ⟨c, k⟩) (congrFun same)) ⟨f, i⟩

theorem IsDense.exists_moments (h : IsDense A) (V : Submodule ℝ (Y → ℝ)) [FiniteDimensional ℝ V] (cont : ∀ f ∈ V, Continuous f) (c : Continuous φ) (k : HasCompactSupport φ) :
    ∃ r, SupportedInSlab r φ ∧ ∀ ε > 0, ∃ ψ ∈ A, SupportedInSlab r ψ ∧ (∀ y, |ψ y - φ y| ≤ ε) ∧ ∀ f ∈ V, ∫ y, ψ y * f y = ∫ y, φ y * f y := (h.limit c k).exists_moments h.1 V cont c k

variable (R : Recurrence F)

variable (Fr φ) in
def Represents (σ : Y) : Prop := ∀ f, R.Holds Fr f → ∫ y, φ y * f y = f σ

theorem Represents.far {R : Recurrence F} {σ} {w : Weights} (h : Represents Fr φ R σ) (r : ∀ f, R.Holds Fr f → w.Recovers f) (c : Continuous φ) (k : HasCompactSupport φ) (L) :
    Represents Fr (w.far L φ) R σ := fun f m => ((r f m).integral_far m.1 c k L).trans (h f m)

variable (h : IsDense A) (cheb : IsChebotarev Fr) (lie : Y.Lie)
include h cheb lie

theorem IsDense.exists_represents (σ) : ∃ ψ ∈ A, Represents Fr ψ R σ := by
  have := R.finiteDimensional_solutions cheb lie
  obtain ⟨φ, ⟨_, l⟩, k, -, -, eq⟩ := R.exists_profile cheb lie univ_mem
  obtain ⟨_, -, near⟩ := h.exists_moments (R.solutions Fr) (fun _ m => m.1) (continuous_shift l.continuous σ) (compact_shift k σ)
  exact (near 1 one_pos).imp fun ψ h => ⟨h.1, fun f m => (h.2.2.2 f m).trans (eq f σ m)⟩

theorem IsDense.isSmall {b : Place F → ℝ} {B} (le : ∀ v, |b v| ≤ B) (w : Weights) {𝒰 : Filter ℝ} [𝒰.NeBot] (top : 𝒰 ≤ atTop)
    (small : ∀ σ, ∀ ψ ∈ A, Represents Fr ψ R σ → ∀ᶠ L in 𝒰, mean Fr b (w.far L ψ) ≤ 1 / 4) : IsSmall b := by
  have := R.finiteDimensional_solutions cheb lie
  obtain ⟨φ, ⟨_, l⟩, k, -, one, eq⟩ := R.exists_profile cheb lie univ_mem
  refine fun _ => ⟨Y, Fr, w, φ, 𝒰, cheb.1, l.continuous, k, one, ‹_›, top, fun σ _ => ?_⟩
  have c := continuous_shift l.continuous σ
  obtain ⟨r, slab, near⟩ := h.exists_moments (R.solutions Fr) (fun _ m => m.1) c (compact_shift k σ)
  obtain ⟨η, p, sum⟩ := w.small (ε := 1 / 12) (by simp)
  obtain ⟨δ, p, close⟩ := (mean_near cheb.1 le r p).exists_gt
  obtain ⟨ψ, m, s, near, same⟩ := near δ p
  filter_upwards [top (eventually_all.2 fun j => (w.tendsto_position j).eventually close), small σ ψ m fun f m => (same f m).trans (eq f σ m)] with L close l
  have := sum L _ fun j => close j (h.1 m).1 c s slab near
  simp only [mul_sub, Finset.sum_sub_distrib] at this
  rw [← mean_far cheb.1 w (h.1 m).1 (h.1 m).2, ← mean_far cheb.1 w c (compact_shift k σ), abs_lt] at this
  linarith

end FormsAsCovers.Summit.Fibres
