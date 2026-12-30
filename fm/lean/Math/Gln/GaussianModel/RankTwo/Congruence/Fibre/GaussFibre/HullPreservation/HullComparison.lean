import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.GaussValues
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Charts

namespace RankTwoForms.Congruence.Fibre.Keeps
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Heights.Complete
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝓢 : Surface K P) {X : Frame K P} {S M : K.Mod Unit} (x : X.Valid) (c : Chart S)
include x

theorem hull_le_add {Y} (_ : M ≤ X.lat) (_ : Y ≤ X.lat) (_ : X.lat ≲ Y) (k Λ : ℝ) (l : 0 ≤ Λ := by positivity) :
    X.hull 𝓢 k Λ M ≤ X.hull 𝓢 k Λ Y + X.len M Y := have := x.κ_pos
  (div_le_div_of_nonneg_right (𝓢.g.lenHull_le_add_len (Λ * X.κ) M Y (X.vanish fun _ => k)) x.unit_pos.le).trans_eq (add_div ..)

theorem allSteady {g : Weight P} (s : S ≤ X.lat) (h : X.toSample₂.Steady g) : g.SteadyUnderRelations (c.ker X.kernel) := by
  have := x.hasLim
  obtain ⟨e, -, k⟩ := Samp.exists_perm X.source X.kernel
  have l : c.E ≤ c.φ.preimage X.source := by rw [← Lin.Map.image_le_iff, c.image_eq]; simpa using span.mono s
  convert c.steady (Weight.SteadyUnderRelations.perm h e⁻¹) using 1
  ext1 z; simp [Space.toSample₂, k, Chart.ker, Hom.map_inf, Lin.Map.preimage_inf, ← inf_assoc, l]

theorem hull_leads_le (i : M ≤ S) (s : S ≤ X.lat) (v : X.lat ≲ M) (b θ Λ : ℝ) (p : 0 ≤ θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    θ * 𝓢.g.hull (Λ * X.κ) (c.leads M) (c.kernel X.kernel) ≤ (X.hull 𝓢 (b + θ) Λ M + Λ * excess 𝓢.g X.1 (twist b X.lat) M) * (X.κ * X.rank) := by
  have := x.κ_pos; have := x.rank_pos
  have : (𝓢.g fun z => len (M ⊓ X.vanish (fun _ => b + θ) z) (vanish S X.kernel (fun _ => θ) z)) ≤ 𝓢.g fun z => len (twist b X.lat) (M ⊔ sub (X.kernel z)) := by
    refine 𝓢.g.mono (fun z => ?_) (bdd_len_of_le (M := M) (fun _ => inf_le_left) (vanish S X.kernel fun _ => θ))
      (bdd_len (twist b X.lat) fun z => M ⊔ sub (X.kernel z))
    rw [← len_twist θ (twist b X.lat) (M ⊔ sub (X.kernel z)), Hom.map_sup, twist_sub, twist_twist, add_comm θ, ← len_sup_of_le (Y := twist _ _) le_sup_right]
    simp only [vanish]; gcongr len ?_ (twist θ ?_ ⊔ _); exact inf_le_right
  grw [c.hull_le 𝓢.g X.kernel i θ (Λ * X.κ), 𝓢.g.lenHull_le_add_kernel (Λ * X.κ) M (vanish S X.kernel fun _ => θ) (X.vanish fun _ => b + θ), this]
  exact le_of_eq (by unfold Frame.hull excess; field_simp)

end RankTwoForms.Congruence.Fibre.Keeps
