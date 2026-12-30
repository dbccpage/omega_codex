import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.BallVolume

noncomputable section
namespace SteinbergForms.Definite.Tests
open Set Function
open scoped BoundedContinuousFunction

variable (G : Type) [Group G] [TopologicalSpace G]

structure Height where
  val : G → ℝ
  continuous : Continuous val
  pos (x) : 0 < val x
  le (g) : ∃ C, ∀ x, val (x * g) ≤ C * val x
  finite : ∃ (ι : Type) (_ : Fintype ι) (a : ι → G → ℝ), ∀ g, ∃ b : ι → ℝ, ∀ x, val (x * g) = ∑ i, b i * a i x

namespace Height
variable {G} [IsTopologicalGroup G] (h : Height G)

def ratio (g : G) : G →ᵇ ℝ := .ofNormedAddCommGroup (fun x => h.val (x * g) / h.val x) ((h.continuous.comp (by fun_prop)).div h.continuous fun x => (h.pos x).ne') _
  fun x => (abs_of_pos (div_pos (h.pos _) (h.pos x))).trans_le ((div_le_iff₀ (h.pos x)).2 ((h.le g).choose_spec x))

@[simp] theorem ratio_apply (g x) : h.ratio g x = h.val (x * g) / h.val x := rfl

def space : Submodule ℝ (G →ᵇ ℝ) := .span ℝ (range h.ratio)

theorem ratio_mem (g) : h.ratio g ∈ h.space := Submodule.subset_span ⟨g, rfl⟩

def values : (G →ᵇ ℝ) →ₗ[ℝ] G → ℝ := ⟨⟨(⇑), fun _ _ => rfl⟩, fun _ _ => rfl⟩

instance : FiniteDimensional ℝ h.space := by
  obtain ⟨ι, _, a, e⟩ := h.finite
  have := FiniteDimensional.span_of_finite ℝ (finite_range fun i x => a i x / h.val x)
  refine Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_injective values DFunLike.coe_injective (Module.Finite.iff_fg.1
    (Submodule.finiteDimensional_of_le (S₂ := .span ℝ (range fun i x => a i x / h.val x)) ((Submodule.map_span_le ..).2 ?_))))
  rintro _ ⟨g, rfl⟩
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ((e g).imp fun b e => funext fun x => by simp [values, e, Finset.sum_div, mul_div_assoc])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (j : E ≃ₗᵢ[ℝ] h.space)

theorem exists_action : ∃ ρ : G →* E →L[ℝ] E, ∀ g f x, (j (ρ g f)).1 x = h.val (x * g) / h.val x * (j f).1 (x * g) := by
  have z (x) := (h.pos x).ne'
  have k (g) : ∃ A : E →L[ℝ] E, ∀ f x, (j (A f)).1 x = h.val (x * g) / h.val x * (j f).1 (x * g) := by
    let S := LinearMap.mulLeft ℝ (h.ratio g) ∘ₗ (BoundedContinuousFunction.compContinuousCLM ℝ ℝ (⟨(· * g), by fun_prop⟩ : C(G, G))).toLinearMap
    have m : h.space ≤ h.space.comap S := Submodule.span_le.2 <| by
      rintro _ ⟨y, rfl⟩
      exact Submodule.subset_span ⟨g * y, by ext x; simp [S, mul_assoc, z]⟩
    exact ⟨LinearMap.toContinuousLinearMap (j.symm.toLinearMap ∘ₗ S.restrict m ∘ₗ j.toLinearMap), fun f x => congr(($(j.apply_symm_apply (S.restrict m (j f)))).1 x)⟩
  choose ρ e using k
  exact ⟨⟨⟨ρ, by ext1; apply j.injective; ext; simp [e, z]⟩, fun a b => by ext1; apply j.injective; ext; simp [e, ← mul_assoc, z]⟩, e⟩

include j in
theorem exists_rep : ∃ (A : Type) (_ : NormedRing A) (_ : NormOneClass A) (_ : NormedAlgebra ℝ A) (_ : ProperSpace A) (ρ : G →* A), Continuous ρ ∧
    (∀ g, h.val g ≤ ‖ρ g‖ * h.val 1) ∧ (∀ g, ρ g = 1 ↔ ∀ x y, h.val (x * g * y) = h.val (x * y)) ∧
    ∀ α : G ≃ₜ* G, (∀ x, h.val (α x) = h.val x) → ∀ g, ‖ρ (α g) - 1‖ = ‖ρ g - 1‖ := by
  obtain ⟨ρ, e⟩ := h.exists_action j
  have z (x) := (h.pos x).ne'
  obtain ⟨o, one⟩ := j.surjective ⟨1, Submodule.subset_span ⟨1, by ext; simp [z]⟩⟩
  have unit : ‖o‖ = 1 := by rw [← j.norm_map, one]; exact norm_one (α := G →ᵇ ℝ)
  have : Nontrivial E := ⟨o, 0, fun e => by simp [e] at unit⟩
  have le (α : G ≃ₜ* G) (k : ∀ x, h.val (α x) = h.val x) (g) : ‖ρ (α g) - 1‖ ≤ ‖ρ g - 1‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    have m : h.space ≤ h.space.comap (BoundedContinuousFunction.compContinuousCLM ℝ ℝ (⟨α, map_continuous α⟩ : C(G, G))).toLinearMap := Submodule.span_le.2 <| by
      rintro _ ⟨y, rfl⟩
      exact Submodule.subset_span ⟨α.symm y, by ext x; simp [← k (x * _), k x]⟩
    obtain ⟨f', eq⟩ := j.surjective ⟨_, m (j f).2⟩
    refine le_trans ?_ ((ρ g - 1).le_opNorm_of_le (x := f') (by rw [← j.norm_map f', eq, ← j.norm_map f]; exact (j f).1.norm_compContinuous_le _))
    rw [← j.norm_map, ← j.norm_map]
    refine BoundedContinuousFunction.norm_le_of_nonempty.2 (α.surjective.forall.2 fun x => ?_)
    exact le_of_eq_of_le (by rw [sub_apply, sub_apply, j.map_sub, j.map_sub]; simp [e, ← map_mul, k, eq]) ((j ((ρ g - 1) f')).1.norm_coe_le_norm x)
  refine ⟨E →L[ℝ] E, inferInstance, inferInstance, inferInstance, inferInstance, ρ, continuous_clm_apply.2 fun f => ?_, fun g => ?_, fun g => ⟨fun k x y => ?_, fun k => ?_⟩,
    fun α k g => (le α k g).antisymm (by simpa only [α.symm_apply_apply] using le α.symm (fun x => by rw [← k, α.apply_symm_apply]) (α g))⟩
  · refine ((values ∘ₗ h.space.subtype ∘ₗ j.toLinearMap).isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2
      (DFunLike.coe_injective.comp (Subtype.val_injective.comp j.injective)))).continuous_iff.2 (continuous_pi fun x => .congr ?_ fun g => (e g f x).symm)
    have := h.continuous; fun_prop
  · simpa [e, one, div_le_iff₀ (h.pos 1)] using (BoundedContinuousFunction.apply_le_norm (j (ρ g o)).1 1).trans ((j.norm_map _).trans_le ((ρ g).unit_le_opNorm o unit.le))
  · simpa [k, z] using (e g (j.symm ⟨_, h.ratio_mem y⟩) x).symm
  · have m (x) : h.space ≤ LinearMap.eqLocus (.proj (x * g) ∘ₗ values) (.proj x ∘ₗ values : _ →ₗ[ℝ] ℝ) := Submodule.span_le.2 <| by
      rintro _ ⟨y, rfl⟩
      exact congrArg₂ (· / ·) (k x y) (by simpa using k x 1)
    ext1 f; apply j.injective; ext x
    rw [e, show h.val (x * g) = h.val x by simpa using k x 1, div_self (z x), one_mul]; exact m x (j f).2

end Height
end SteinbergForms.Definite.Tests
