import Gln.GaussianModel.RankTwo.Automorphic.Adelic.Ring
import Gln.GaussianModel.Foundations.Ideles.SiteEquidistribution

noncomputable section
namespace Automorphic.Whittaker
open NumberField Filter Topology GaussianFoundations.Ideles RankTwoForms.Statement
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

def Unramified (ψ : AddChar (Adele F) Circle) (v : Place F) : Prop :=
  (∀ x, ‖x‖ ≤ 1 → ψ (adeleAt v x) = 1) ∧ ¬∀ x, ‖x‖ ≤ pnorm v → ψ (adeleAt v x) = 1

theorem eventually_unramified {ψ : AddChar (Adele F) Circle} (c : Continuous ψ) (triv : ∀ a : F, ψ (algebraMap F _ a) = 1) (ne : ∃ z, ψ z ≠ 1) :
    ∀ᶠ v in cofinite, Unramified ψ v := by
  obtain ⟨U, nhds, one⟩ : ∃ U ∈ 𝓝 (0 : Adele F), (∀ z : Adele F, (∀ n : ℕ, n * z ∈ U) → ψ z = 1) ∧ ∀ z ∈ U, ∀ z', ψ (z - z') = 1 → z' ∈ U := by
    refine ⟨ψ ⁻¹' Circle.centeredArc (Real.pi / 2), ((Circle.isOpen_centeredArc _).preimage c).mem_nhds ⟨0, by simp [Real.pi_pos]⟩,
      fun z h => Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ => ?_, fun z m z' e => ?_⟩
    · rw [← ψ.map_nsmul_eq_pow, nsmul_eq_mul]; exact h n
    · rw [ψ.map_sub_eq_div, div_eq_one] at e; rwa [Set.mem_preimage, ← e]
  let P (x : Idele F) := ∀ z ∈ cube F 1, x.1 * z ∈ U
  obtain ⟨x₀, p⟩ : ∃ x, P x := by
    obtain ⟨N, n, sub⟩ := exists_small_subset nhds
    refine ⟨.mkOfMulEqOne (withArch (algebraMap ℝ _ (N : ℝ)⁻¹) N) (withArch (algebraMap ℝ _ N) (algebraMap F _ (N : F)⁻¹))
      (Adele.ext (by rw [map_mul, arch_withArch, arch_withArch, ← map_mul]; simp [n]) (by simp [n])), fun z m => sub ?_⟩
    simpa using mul_mem_small (r := (N : ℝ)⁻¹) (N := N) (z := withArch (algebraMap ℝ _ (N : ℝ)⁻¹) N)
      ⟨by rw [arch_withArch, Algebra.algebraMap_eq_smul_one, norm_le_iff_normAtPlace]; simp [mixedEmbedding.normAtPlace_smul],
        by simp [mem_multiples]⟩ m
  obtain ⟨B, le⟩ : ∃ B, ∀ x, P x → inorm x < B := by
    obtain ⟨r, pos, sub⟩ := exists_domain_subset F
    obtain ⟨A, -, red⟩ := exists_reduced (K := F)
    obtain ⟨z, ne⟩ := ne
    refine ⟨A / r⁻¹ ^ Module.finrank ℚ F, fun x p => not_le.1 fun l => ne (one.1 _ fun n => ?_)⟩
    obtain ⟨a, m⟩ := red x⁻¹ r⁻¹ (by positivity) (by rwa [map_inv, ← div_eq_mul_inv, div_le_comm₀ (inorm_pos x) (by positivity)])
    obtain ⟨b, d, -⟩ := existsUnique_add_mem_domain ((diag a)⁻¹.1 * ((n : Adele F) * z))
    refine one.2 _ (p _ (inv_mul_cancel₀ pos.ne' ▸ mul_mem_small (N := 1) (small_one.ge m) (sub d) |> small_one.le)) _ ?_
    rw [← triv (a * b), Units.val_mul, mul_assoc, x.mul_inv_cancel_left, mul_add, Units.mul_inv_cancel_left, add_sub_cancel_left, RingHom.map_mul]; rfl
  obtain ⟨x, p, max⟩ : ∃ x, P x ∧ ∀ v, ¬P (x * (primeIdele v)⁻¹) := by
    by_contra! H
    have (n : ℕ) : ∃ x, P x ∧ n * inorm x₀ + inorm x₀ ≤ inorm x := n.rec ⟨x₀, p, by simp⟩ fun n ⟨x, p, l⟩ => (H x p).elim fun v q => ⟨_, q, by
      have : (2 : ℝ) ≤ pnorm v := mod_cast one_lt_pnorm v
      simp only [map_mul, map_inv, inorm_primeIdele, inv_inv, Nat.cast_succ]
      nlinarith [inorm_pos x, mul_nonneg n.cast_nonneg (inorm_pos x₀).le]⟩
    obtain ⟨n, h⟩ := exists_nat_gt (B / inorm x₀)
    obtain ⟨x, p, l⟩ := this n
    linarith [le x p, (div_lt_iff₀ (inorm_pos x₀)).1 h, inorm_pos x₀]
  filter_upwards [eventually_unit x] with v (u : ‖ev v x.1‖ = 1)
  refine ⟨fun y l => one.1 _ fun n => ?_, fun h => max v fun z m => one.2 _ (p z m) _ ?_⟩
  · refine x.mul_inv_cancel_left (n * adeleAt v y) ▸ p _ ⟨by simp, fun w => ?_⟩
    obtain rfl | n := eq_or_ne w v
    · simp only [map_mul, ev_inv, norm_mul, norm_inv, u, map_natCast, ev_adeleAt]; grw [l, norm_nat_le]; simp
    · simp [n]
  · rw [← h (ev v (x.1 * z - (x * (primeIdele v)⁻¹).1 * z))]
    · congr 1
      have : arch (primeIdele v)⁻¹.1 = 1 := arch_eq_one_iff.2 (by simp)
      apply adele_ext_at v <;> simp +contextual [this, ev_primeIdele_ne]
    · grw [map_sub, norm_sub_le_max]
      simp only [Units.val_mul, map_mul, norm_mul, u, ev_inv, norm_inv, norm_ev_primeIdele, inv_inv]
      grw [mem_integral.1 m.2 v]; simpa using (one_lt_pnorm v).le

end Automorphic.Whittaker
