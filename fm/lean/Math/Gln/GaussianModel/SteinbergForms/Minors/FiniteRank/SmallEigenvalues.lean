import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

noncomputable section
namespace SteinbergForms.Minors
open Finset Polynomial Filter Topology
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} {t : ℝ} {n : ℕ} {φ : ℝ → ℝ}

def FewSmallRayleighVectors (A : E →L[ℂ] E) (t : ℝ) (n : ℕ) : Prop :=
  ∀ {α : Type} [Fintype α] {v : α → E}, Orthonormal ℂ v → (∀ a, (⟪v a, A (v a)⟫_ℂ).re ≤ t) → Fintype.card α ≤ n

theorem inner_cfc (φ : ℝ → ℝ) (x y) : ⟪cfc φ A x, y⟫_ℂ = ⟪x, cfc φ A y⟫_ℂ := IsSelfAdjoint.cfc.isSymmetric x y

variable (self : IsSelfAdjoint A)
include self

theorem energy_le (c : ContinuousOn φ (spectrum ℝ A)) (h : ∀ s ∈ spectrum ℝ A, t < s → φ s = 0) {v} (m : v ∈ (cfc φ A).range) (o : ‖v‖ = 1) :
    (⟪v, A v⟫_ℂ).re ≤ t := by
  obtain ⟨x, rfl⟩ := m
  have p : 0 ≤ cfc (fun s => φ s * ((t - s) * φ s)) A := cfc_nonneg fun s m => (le_or_gt s t).elim (fun _ => by nlinarith [sq_nonneg (φ s)]) (by simp +contextual [h s m])
  rw [cfc_mul .., cfc_mul .., cfc_sub .., cfc_const .., cfc_id' ..] at p
  have := (ContinuousLinearMap.nonneg_iff_isPositive.1 p).re_inner_nonneg_right x
  simp only [ContinuousLinearMap.coe_coe] at o
  simpa [← inner_cfc φ x, -map_sub, inner_sub_right, o, ← Complex.coe_smul, inner_smul_right] using this

theorem FewSmallRayleighVectors.card_le (h : FewSmallRayleighVectors A t n) {S : Finset ℝ} (sub : ↑S ⊆ spectrum ℝ A ∩ .Iio t) : #S ≤ n := by
  obtain ⟨U, o, d⟩ := S.finite_toSet.t2_separation
  choose φ zero one _ using fun s : S => exists_continuous_zero_one_of_isClosed ((o s).2.inter (isOpen_Iio (a := t))).isClosed_compl (isClosed_singleton (x := s.1))
    (by simpa using ⟨(o s).1, (sub s.2).2⟩)
  choose v mem unit using fun s => show ∃ v ∈ (cfc (φ s) A).range, ‖v‖ = 1 by
    obtain ⟨x, n⟩ := DFunLike.ne_iff.1 fun e : cfc (φ s) A = 0 => by
      simpa [one s rfl] using eqOn_of_cfc_eq_cfc (e.trans (cfc_zero ℝ A).symm) (φ s).2.continuousOn continuousOn_const self (sub s.2).1
    exact ⟨_, Submodule.smul_mem _ _ ⟨x, rfl⟩, norm_smul_inv_norm (𝕜 := ℂ) n⟩
  simpa using h ⟨unit, fun a b n => by
    obtain ⟨⟨x, p⟩, y, q⟩ := And.intro (mem a) (mem b)
    have e : cfc (φ a) A * cfc (φ b) A = 0 := (cfc_mul ..).symm.trans <| .trans (cfc_congr fun s _ => mul_eq_zero.2 <| (em' (s ∈ U a)).imp
      (fun k => zero a (k ·.1)) fun k => zero b fun l => Set.disjoint_left.1 (d a.2 b.2 (by simpa)) k l.1) (cfc_zero ℝ A)
    simpa [← p, ← q, inner_cfc] using congr(⟪x, $e y⟫_ℂ)⟩
    fun s => energy_le self (φ s).2.continuousOn (fun _ _ l => zero s (l.not_gt ·.2)) (mem s) (unit s)

theorem FewSmallRayleighVectors.exists_finset (h : FewSmallRayleighVectors A t n) : ∃ S : Finset ℝ, ↑S = spectrum ℝ A ∩ .Iio t :=
  Set.Finite.exists_finset_coe (Set.not_infinite.1 fun i => let ⟨_, s, e⟩ := i.exists_subset_card_eq (n + 1); by simpa [e] using h.card_le self s)

theorem FewSmallRayleighVectors.exists_small (h : FewSmallRayleighVectors A t n) (c : ContinuousOn φ (spectrum ℝ A)) {θ} (p : 0 ≤ θ) (l : ∀ s ∈ spectrum ℝ A, t < s → |φ s| ≤ θ)
    (x : Fin (n + 1) → E) : ∃ c : _ → ℂ, c ≠ 0 ∧ ‖cfc φ A (∑ i, c i • x i)‖ ≤ θ * ‖∑ i, c i • x i‖ := by
  let ψ (s) := -θ ⊔ φ s ⊓ θ
  obtain ⟨a, e, k⟩ := (Fintype.not_linearIndependent_iff (R := ℂ) (v := fun i => cfc (fun s => φ s - ψ s) A (x i))).1 fun i => by
    let V := Submodule.span ℂ (.range fun i => cfc (fun s => φ s - ψ s) A (x i))
    have : FiniteDimensional ℂ V := .span_of_finite _ (Set.finite_range _)
    have b := stdOrthonormalBasis ℂ V
    simpa [V, finrank_span_eq_card i] using h (b.orthonormal.comp_linearIsometry V.subtypeₗᵢ) fun j => energy_le self (φ := fun s => φ s - ψ s) (by fun_prop)
      (fun s m k => by simp [ψ, abs_le.1 (l s m k)]) (Submodule.span_le.2 (by rintro _ ⟨_, rfl⟩; exact ⟨_, rfl⟩) (b j).2) (b.norm_eq_one j)
  refine ⟨a, Function.ne_iff.2 k, ?_⟩
  simp only [← map_smul, ← map_sum] at e
  rw [cfc_sub .., sub_apply, sub_eq_zero] at e
  rw [e]
  exact ContinuousLinearMap.le_of_opNorm_le _ (norm_cfc_le p fun s _ => by simp [ψ, abs_le, p]) _

end SteinbergForms.Minors
