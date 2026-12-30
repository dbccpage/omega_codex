import Gln.GaussianModel.RankTwo.Automorphic.EigenformExistence.CompactOperator
import Gln.GaussianModel.RankTwo.Automorphic.EigenformExistence.HeckeCosets

noncomputable section
namespace Automorphic.Existence
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate Vectors
open Matrix.GeneralLinearGroup (map upperRightHom continuous_upperRightHom)
variable {F : Type} [Field F] [NumberField F] {𝔫 : Ideal (𝓞 F)} {φ : Fn F} {v : Place F} {ϖ ϖ' : (v.adicCompletion F)ˣ}
attribute [local instance] Fintype.ofFinite

def hecke (v : Place F) (ϖ : (v.adicCompletion F)ˣ) : Module.End ℂ (Fn F) := ∑ i, (rightBy (localGL v (coset ϖ i))).1

theorem hecke_apply (g) : hecke v ϖ φ g = ∑ i, φ (g * localGL v (coset ϖ i)) := by
  rw [hecke, LinearMap.sum_apply, BoundedContinuousFunction.sum_apply]; rfl

theorem commute_hecke (ϖ : ∀ v : Place F, (v.adicCompletion F)ˣ) (v w) : Commute (hecke v (ϖ v)) (hecke w (ϖ w)) := by
  obtain rfl | n := eq_or_ne v w
  · rfl
  ext φ g
  simp only [Module.End.mul_apply, hecke_apply, mul_assoc, localGL_comm (ev_localGL_ne n _)]
  exact Finset.sum_comm

theorem periodic_of_left (left : ∀ (γ : GL (Fin 2) F) g, φ (rationalToAdelicGL2 γ * g) = φ g) (g : GA F) : Tate.Periodic fun x : Adele F => φ (upperRightHom x * g) :=
  fun a x => by dsimp only; rw [AddChar.map_add_eq_mul, mul_assoc, ← map_upper, left]

namespace IsCusp
variable (e : IsCusp 𝔫 φ)
include e

protected theorem hecke (n : ¬v.asIdeal ∣ 𝔫) (u : ‖ϖ.1‖ = (pnorm v : ℝ)⁻¹) : IsCusp 𝔫 (hecke v ϖ φ) where
  left _ _ := by simp only [hecke_apply, mul_assoc, e.left]
  central _ _ := by simp only [hecke_apply, mul_assoc, e.central]
  cuspidal g := by
    simp only [constTerm, hecke_apply, mul_assoc]
    exact (integral_finsetSum _ fun i _ => Tate.integrableOn_domain (φ.continuous.comp' (continuous_upperRightHom.mul_const (g * localGL v (coset ϖ i))))).trans
      (Finset.sum_eq_zero fun _ _ => e.cuspidal _)
  right g k m := by
    rw [mem_congruence] at m
    have t := localLevel_eq_top (absAt_eq_one n)
    obtain ⟨σ, s⟩ := exists_perm u (t ▸ m.2 v)
    simp only [hecke_apply]
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    rw [mul_assoc, ← mul_inv_cancel_left (localGL v (coset ϖ (σ i))) (k * _), ← mul_assoc, e.right]
    exact mem_congruence.2 ⟨by simp [m.1], fun w => by obtain rfl | n := eq_or_ne w v <;> simp [*]⟩

theorem hecke_congr (n : ¬v.asIdeal ∣ 𝔫) (u : ‖ϖ.1‖ = ‖ϖ'.1‖) (g) : hecke v ϖ φ g = hecke v ϖ' φ g := by
  simp only [hecke_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_inv_cancel_left (coset ϖ' i) (coset ϖ i), (localGL v).map_mul, ← mul_assoc, e.right _ (localGL_mem ?_)]
  rw [localLevel_eq_top (absAt_eq_one n), mem_top_iff, inv_coset_mul]
  cases i <;> simp [coset, u, -Valued.toNormedField.norm_le_one_iff]

theorem integral_out [MeasurableSpace (Adele F ⧸ AdeleRing.principalSubgroup (𝓞 F) F)] [BorelSpace (Adele F ⧸ AdeleRing.principalSubgroup (𝓞 F) F)]
    (μ : Measure (Adele F ⧸ AdeleRing.principalSubgroup (𝓞 F) F)) [μ.IsAddHaarMeasure] (g : GA F) : ∫ x, φ (upperRightHom x.out * g) ∂μ = 0 := by
  obtain ⟨ν, _, h⟩ := (periodic_of_left e.left g).exists_haar (φ.continuous.comp' (continuous_upperRightHom.mul_const g))
  rw [μ.isAddInvariant_eq_smul_of_compactSpace ν, integral_smul_nnreal_measure, h.trans (e.cuspidal g), smul_zero]

theorem exists_eigenform (n : 𝔫 ≠ ⊥) {g} (ne : φ g ≠ 0) : ∃ f : Eigenform F, f.level = 𝔫 ∧ f.ω = 1 := by
  obtain ⟨M, ne, _, stable⟩ := e.exists_admissible n ne
  choose ϖ u using fun v : Place F => show ∃ ϖ : (v.adicCompletion F)ˣ, ‖ϖ.1‖ = (pnorm v : ℝ)⁻¹ from ⟨fin v (primeIdele v), norm_ev_primeIdele v⟩
  obtain ⟨φ, ⟨-, (e : IsCusp 𝔫 φ)⟩, ne, common⟩ := Spectral.exists_common (fun v : {v : Place F // ¬v.asIdeal ∣ 𝔫} => hecke v.1 (ϖ v))
    (fun _ _ => commute_hecke ..) _ ne fun v φ ⟨m, (e : IsCusp 𝔫 φ)⟩ =>
      ⟨by rw [hecke, LinearMap.sum_apply]; exact M.sum_mem fun _ _ => stable _ _ φ m, e.hecke v.2 (u v)⟩
  have (v : Place F) : ∃ α β : ℂ, ¬v.asIdeal ∣ 𝔫 → hecke v (ϖ v) φ = (√(pnorm v : ℝ) * (α + β)) • φ ∧ α * β = 1 := by
    by_cases d : v.asIdeal ∣ 𝔫
    · exact ⟨1, 1, absurd d⟩
    obtain ⟨μ, h⟩ := common ⟨v, d⟩
    obtain ⟨a, rfl⟩ := mul_left_surjective₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pnorm_pos v)).ne') μ
    obtain ⟨b, q⟩ := IsAlgClosed.exists_eq_mul_self (a ^ 2 - 4)
    exact ⟨(a + b) / 2, (a - b) / 2, fun _ => ⟨h.trans (congrArg (· • φ) (by ring)), by linear_combination q / 4⟩⟩
  choose α β h using this
  refine ⟨{
    φ, α, β, ω := 1, level := 𝔫, level_ne_bot := n, ne_zero := fun z => ne (DFunLike.coe_injective z)
    continuous := φ.continuous, bounded := ⟨_, φ.norm_coe_le_norm⟩, left := e.left, central := e.isAutomorphic.central
    right := fun g k m => e.right g ((mem_congruence_iff n).2 m), cuspidal := e.integral_out
    hecke := fun v π d p g => ?_, det := fun v _ d _ => (h v d).2 }, rfl, rfl⟩
  refine Eq.trans ?_ ((e.hecke_congr d (by rw [u, norm_eq_zpow p, zpow_neg_one] : ‖π.1‖ = ‖(ϖ v).1‖) g).trans congr($((h v d).1) g))
  rw [hecke_apply, Fintype.sum_option, add_comm, finsum_eq_sum_of_fintype]
  simp only [coset, Option.elim, map_mul, localGL_upper, localGL_diagonal, map_one, mul_assoc]
  rfl

end IsCusp
end Automorphic.Existence
