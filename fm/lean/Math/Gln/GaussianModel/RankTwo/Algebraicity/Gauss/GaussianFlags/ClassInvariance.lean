import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.GaussianFlags.TruncatedHeights
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.FlagClass

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Surf

theorem Ground.gaussian_flag_class_stable (A : Ground) {x X} {ε : ℝ} (s : IsStack A.S.V.const x 0 1 X) (b : x.LawSupportedIn (.Icc 0 1)) (y : A.S.V.Subsheaf X) (e : 0 < ε) :
    ∃ τ > 0, ∀ᶠ ρ : ℝ in atTop, ∀ d > 0, ∀ G, IsGauss A.S.V.const x d ρ G → letI u := √d / (2 * ρ)
      A.S.V.Subsheaf G ∧ ‖A.S.poles G‖ ≤ (‖A.S.poles X‖ + ε) * u ∧ ∀ (B : Ground) (f : A.Hom B) α, Nef α →
        dot α (f.cl (A.S.poles G)) ≤ u * (dot α (f.cl (A.S.poles X)) + ε * ‖α‖) ∧
          ∀ w, τ * √d * ‖α‖ ≤ w → u * (dot α (f.cl (A.S.poles X)) - ε * ‖α‖) ≤ B.S.trunc α w (Fun.map f.emb G) := by
  obtain ⟨δ, d0, C, c0, move⟩ := exists_le_trunc (D := ‖A.S.poles X‖ + ε) (by positivity) (half_pos e)
  obtain ⟨τ, t, tail⟩ := ((eventually_gt_atTop 0).and (s.tail_gauss_uniform b y (half_pos d0))).exists
  refine ⟨C * τ, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, s.chern_gauss b y (ε := ε / 8) (by positivity)] with ρ r h d p G i
  obtain ⟨g, near⟩ := h d p G i
  have u0 : 0 < √d / (2 * ρ) := by positivity
  set u := √d / (2 * ρ)
  obtain ⟨ξ, small, eq⟩ : ∃ ξ, ‖ξ‖ ≤ ε / 8 ∧ A.S.poles G = u • (A.S.poles X + ξ) := ⟨_, (Flags.norm_proj_le _).trans near, by
    rw [map_sub, map_smul, Flags.proj_chern, Flags.proj_chern, add_sub_cancel, ← inv_div, smul_inv_smul₀ u0.ne']⟩
  have norm : ‖A.S.poles G‖ ≤ (‖A.S.poles X‖ + ε) * u := by
    grw [eq, norm_smul_of_nonneg u0.le, norm_add_le, mul_comm]; gcongr; linarith
  refine ⟨g, norm, fun B f α a => ?_⟩
  have l : |dot α (f.cl ξ)| ≤ 4 * (‖α‖ * (ε / 8)) := by grw [abs_dot_le, ← small]; simp [Prod.norm_def]
  replace eq : dot α (f.cl (A.S.poles G)) = u * (dot α (f.cl (A.S.poles X)) + dot α (f.cl ξ)) := by simp [eq, mul_add]
  rw [abs_le] at l
  refine ⟨by rw [eq]; gcongr; linarith, fun w m => ?_⟩
  have g' := f.change.subsheaf g
  have := move (τ := τ * √d) (w := w) g' u0.le (by positivity) (fun i => f.change.cl_poles g ▸ (Flags.fst_le_norm (A.S.poles G) i).trans norm) (fun j => by
    rw [← f.change.cl_poles g, IsChange.cl_fst, poles_fst g, Flags.tiltHt_map f.change g (by positivity)]
    exact (tail ρ r d p G i j).trans_eq (by ring)) a (by linarith)
  rw [← f.change.cl_poles g, eq] at this
  linarith [mul_le_mul_of_nonneg_left l.1 u0.le]

end RankTwoForms
