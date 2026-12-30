import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.GaussianFlags.Defs
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Limits
import Gln.GaussianModel.RankTwo.TameSystems.Perturbation.ClassSemicontinuity
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.HeightConvergence

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {k k' : Lin} [Tensor k] [Complete k] [Tensor k'] [Complete k'] {S : Surf k} {Y : (Fun k).Sub Unit} {α : S.SystemClass₂} {ε τ : ℝ}

namespace Flags

@[simp] theorem proj_chern (Y) : S.proj (S.V.family.chern fun _ => Y) = S.poles Y := by
  simp [poles_eq_chern, chern, Varieties.chern, Varieties.corank, Varieties.quot, proj_cls]

theorem dot_proj_le (a : Nef α) {ξ η} (l : Varieties.NumLe ξ η) : dot α (S.proj ξ) ≤ dot α (S.proj η) := by
  refine a.induction (isClosed_le (by fun_prop) (by fun_prop)) fun X _ => ?_
  simpa only [dot_cls_proj, Varieties.dot_apply] using l (.cls fun _ => X)

theorem norm_proj_le (ξ) : ‖S.proj ξ‖ ≤ ‖ξ‖ := by
  have h := inter_le_dot_proj (S := S) ξ
  have e := Varieties.length_sq ξ
  rw [Varieties.dot_rulings, Varieties.dot_apply] at e
  rw [dot_self, proj_fst, proj_fst] at h
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) ?_ <;>
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_ <;> (try rw [proj_fst, Real.norm_eq_abs, sq_abs]) <;>
    linarith [sq_nonneg (S.V.family.degree 0 ξ), sq_nonneg (S.V.family.degree 1 ξ), sq_nonneg ‖(S.proj ξ).2‖]

theorem fst_le_norm (α : S.SystemClass₂) (i) : α.1 i ≤ ‖α‖ := (le_abs_self _).trans ((norm_le_pi_norm α.1 i).trans (norm_fst_le α))

theorem tiltHt_map {T : Surf k'} {f} (h : S.IsChange T f) (y : S.V.Subsheaf Y) (t : 0 < τ) (i) :
    tiltHt τ ((T.V.height i).emb (Fun.map f Y)) = tiltHt τ ((S.V.height i).emb Y) := by
  obtain ⟨e, q⟩ := h
  simp only [tiltHt, dist_eq_excess_add_excess, mul_add, ← add_assoc]
  exact (q ▸ e.skew i y.1 t t :)

end Flags

open Flags in
theorem exists_le_trunc {D : ℝ} (d : 0 < D) (e : 0 < ε) : ∃ δ > 0, ∃ C > 0, ∀ {k : Lin} [Tensor k] [Complete k] {S : Surf k} {G u τ w α},
    S.V.Subsheaf G → 0 ≤ u → 0 ≤ τ → (∀ i, (S.poles G).1 i ≤ D * u) → (∀ i, (S.poles G).1 i ≤ tiltHt τ ((S.V.height i).emb G) + δ * u) →
      Nef α → C * τ * ‖α‖ ≤ w → dot α (S.poles G) - ε * u * ‖α‖ ≤ S.trunc α w G := by
  have c0 := Varieties.gapConst_pos
  set c := Varieties.gapConst
  refine ⟨ε ^ 2 / (16 * c ^ 2 * D), by positivity, 8 * c ^ 2 * D / ε, by positivity, fun {k _ _ S G u τ w α} g u0 t deg tail a l => ?_⟩
  have : Nonempty {X // S.V.Subsheaf X} := ⟨G, g⟩
  refine le_ciInf fun ⟨X, x⟩ => ?_
  have y := Varieties.subsheaf_family_iff.2 g
  have degree (i) : S.V.family.degree i (S.V.family.chern fun _ => G) = (S.poles G).1 i := by rw [← proj_fst, proj_chern]
  have tilt (i) : S.V.family.corank (fun _ => G) * S.V.family.tilt (Varieties.quot fun _ => G) i τ = tiltHt τ ((S.V.height i).emb G) :=
    tendsto_nhds_unique (Varieties.tendsto_tiltHt_quot y.field i t) (by simp; exact tendsto_const_nhds)
  have slack : S.V.family.slack S.V.family.rulings (fun _ => G) (2 * τ) ≤ 2 * (ε ^ 2 / (16 * c ^ 2 * D) * u) := by
    grw [y.slack_le_tail t]
    simp only [Varieties.tail, Fin.sum_univ_two, mul_add, mul_sub, tilt, ← y.degree_chern, degree]
    linarith [tail 0, tail 1]
  have := dot_proj_le a <| (y.chern_le (τ := 2 * τ) (Varieties.subsheaf_family_iff.2 x) (by positivity)).weaken
    (ε := (ε * u + 8 * c ^ 2 * D / ε * τ * dist X G) / 2) <| by
      have p := (Varieties.nef_chern (𝓕 := S.V.family) fun _ => G).total_nonneg
      rw [show S.V.family.gap (fun _ => X) (fun _ => G) = dist X G by simp [Varieties.gap], ← le_div_iff₀' c0, Real.sqrt_le_left (by positivity)]
      grw [slack, Varieties.dot_rulings, degree, degree, deg, deg]
      exact (le_add_of_nonneg_right (sq_nonneg (4 * c * D / ε * τ * dist X G))).trans_eq (by field_simp; ring)
  simp only [map_add, map_smul, proj_chern, Varieties.rulings, Fin.sum_univ_two, proj_ruling, dot_add_right, dot_smul_right, dot_rulings_right] at this
  norm_num at this
  grw [fst_le_norm α 0, fst_le_norm α 1] at this
  grw [← l]
  linarith

end RankTwoForms.Surf
