import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.GaussianFlags.ClassInvariance

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Surf

theorem Ground.amplify (A : Ground) {Y : (Fun A.k).Sub Unit} {ε : ℝ} (y : A.S.V.Subsheaf Y) (e : 0 < ε) :
    ∃ C > 0, ∃ᶠ u : ℝ in atTop, ∃ G : (Fun A.k).Sub Unit, A.S.V.Subsheaf G ∧ ∀ (B : Ground) (f : A.Hom B) α, Nef α →
      dot α (f.cl (A.S.poles G)) ≤ u * (dot α (f.cl (A.S.poles Y)) + ε * ‖α‖) ∧
        u * (dot α (f.cl (A.S.poles Y)) - ε * ‖α‖) ≤ B.S.trunc α (C * u * ‖α‖) (Fun.map f.emb G) := by
  obtain ⟨τ, t, h⟩ := A.gaussian_flag_class_stable (isStack_ind A.S.V.packings Y) (Gauss.lawSupportedIn_ind₂ Y) y e
  obtain ⟨ρ, r, h⟩ := ((eventually_gt_atTop 0).and h).exists
  refine ⟨τ * (2 * ρ), by positivity, ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (mul_pos two_pos r)).frequently
    ((eventually_gt_atTop 0).frequently.mono fun d p => ?_)⟩
  obtain ⟨G, g⟩ := exists_isGauss A.S.V.packings (.ind Y) d r.le
  obtain ⟨s, -, h⟩ := h d p G g
  exact ⟨G, s, fun B f α a => (h B f α a).imp_right fun h => h _ (le_of_eq (by dsimp only [Function.comp]; field_simp))⟩

end RankTwoForms
