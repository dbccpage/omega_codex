import Gln.GaussianModel.Foundations.Galois.CompactGroups.Defs
import Gln.GaussianModel.Foundations.Galois.CompactGroups.SplitExtension
import Gln.GaussianModel.Foundations.Galois.Action

noncomputable section
namespace GaussianFoundations.Galois
open Filter Topology

instance groupFacts : GroupFacts where
  split p c o s k :=
    have ⟨s, c, e, h⟩ := exists_section p (isProperMap_of_ker p c o s k) s
    ⟨s, c, e, fun t g _ => h t g⟩
  compact p c o s k := ⟨(isProperMap_of_ker p c o s k).isCompact_preimage isCompact_univ⟩

theorem noSmallSubgroups_of_injective {G A : Type} [Group G] [TopologicalSpace G] [NormedRing A] [NormedAlgebra ℝ A] (ρ : G →* A)
    (c : Continuous ρ) (i : Function.Injective ρ) : NoSmallSubgroups G := by
  refine ⟨_, c.tendsto' 1 1 ρ.map_one (Metric.closedBall_mem_nhds 1 one_half_pos), fun S h => S.eq_bot_iff_forall.2 fun g m => ?_⟩
  have h {g} (m : g ∈ S) : ‖ρ g - 1‖ ≤ 1 / 2 := mem_closedBall_iff_norm.1 (h m)
  have (n : ℕ) : ‖ρ g - 1‖ ≤ (2 / 3) ^ n := by
    induction n generalizing g with
    | zero => linarith [h m]
    | succ n ih =>
      have := norm_sub_le_of_le (ih _ (S.mul_mem m m)) (norm_mul_le_of_le (h m) (le_refl ‖ρ g - 1‖))
      rw [show ρ (g * g) - 1 - (ρ g - 1) * (ρ g - 1) = (2 : ℝ) • (ρ g - 1) by rw [map_mul, two_smul]; noncomm_ring, norm_smul, Real.norm_two] at this
      rw [pow_succ]; linarith
  exact i (by simpa [sub_eq_zero] using ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) this)

theorem exists_lie (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {V : Set G} (n : V ∈ 𝓝 1) :
    ∃ (H : Type) (_ : Group H) (_ : MetricSpace H) (_ : IsTopologicalGroup H) (_ : IsIsometricSMul H H) (_ : IsIsometricSMul Hᵐᵒᵖ H)
      (π : G →* H), NoSmallSubgroups H ∧ Continuous π ∧ Function.Surjective π ∧ ∀ g, π g = 1 → g ∈ V := by
  obtain ⟨A, _, ρ, c, u, h⟩ : ∃ (A : Type) (_ : CStarAlgebra A) (ρ : G →* A), Continuous ρ ∧ (∀ g, star (ρ g) = ρ g⁻¹) ∧ ∀ g, ρ g = 1 → g ∈ V :=
    have ⟨d, h⟩ := exists_rep n
    open scoped Matrix.Norms.L2Operator in ⟨Matrix (Fin d) (Fin d) ℂ, inferInstance, h⟩
  let π : G →* unitary A := ρ.codRestrict _ fun g => by simp [Unitary.mem_iff, u, ← map_mul]
  exact ⟨π.range, inferInstance, inferInstance, inferInstance,
    ⟨fun a => .of_dist_eq fun x y => by simp [Subtype.dist_eq, dist_eq_norm, ← mul_sub]⟩,
    ⟨fun a => .of_dist_eq fun x y => by simp [Subtype.dist_eq, dist_eq_norm, ← sub_mul]⟩, π.rangeRestrict,
    noSmallSubgroups_of_injective ((unitary A).subtype.comp π.range.subtype) (continuous_subtype_val.comp continuous_subtype_val)
      (Subtype.val_injective.comp Subtype.val_injective), (c.subtype_mk _).subtype_mk _, π.rangeRestrict_surjective, fun g e => h g congr($e.1.1)⟩

end GaussianFoundations.Galois
