import Gln.GaussianModel.RankTwo.Leaf.Tube.LengthComparison
import Gln.GaussianModel.RankTwo.Congruence.Counting.FrameTypes

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Lattices ValuedField Rows Leaf Leaf.Column Leaf.Tube

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (T : Setting K 𝓛) (X : Marked 𝓛) {J : K.Sub Unit} {θ σ : ℝ}

theorem jetLen_le (o : On 𝒜.sitesᶜ J) (p : 0 ≤ θ) (m ρ g) :
    jetLen T.V X m ρ ⊥ (lat J ⊔ ball θ) (ball θ) g ≤ θ * (exc (J.pow _) (T.V.emb (X.jet g m)) / m) := by
  have := T.V.lies_polyLat m ρ
  have le : lat J • T.V.polyLat m ρ ≤ T.V.polyLat m ρ := by simpa using smul_le_left (Y := T.V.polyLat m ρ) (lat_le_ball J)
  rw [jetLen, sup_smul_eq, len_sup_of_le le_sup_left, ← mul_div_assoc, ball_smul]
  gcongr
  refine (len_le_mul_excess (A := T.V.emb (X.jet g m)) p (le_sup_of_le_left ((twist θ).mono le)) (le_sup_of_le_right (inf_le_of_right_le (sub.mono le_sup_left)))
    (.trans (by within) (T.V.polyLat_within m ρ).1)).trans_eq (by simp)

theorem excMod_le_of_jets (link : T.O.Linked) (o : On 𝒜.sitesᶜ J) (p : 0 < θ)
    (h : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, (mean T.𝒰 fun g => exc (J.pow _) (T.V.emb (X.jet g m)) / m) ≤ σ + ε) :
    (tubes T.𝒰 (T.S.point T.ρ) fun z => excMod θ J (T.V.tube X z)) ≤ σ := by
  refine le_of_forall_pos_le_add fun ε e => le_of_mul_le_mul_left ?_ p
  obtain ⟨m, near, h⟩ := ((integral_gap_le T.S link X T.inside (half_pos e)).and (h _ (half_pos e))).exists
  have l : Layer 𝒜 θ (lat J ⊔ ball θ) (ball θ) :=
    ⟨p.le, le_sup_right, by simpa using (twist θ).mono (sup_le (lat_le_ball J) (ball_le_ball p.le)), by sites, by simp⟩
  have c := l.continuous_gap (V := T.V) (X := X) (m := m) (ρ := T.ρ) (R := ⊥) (T.generic T.ρ)
  have eq g : tubeLen (T.S.point T.ρ) (fun z => T.V.tube X z ⊔ ⊥) (lat J ⊔ ball θ) (ball θ) g = θ * ultrafilterLimitMean (T.S.point T.ρ) fun q => excMod θ J (T.V.tube X (g, q)) := by
    rw [← Weight.const_mul]
    exact Weight.congr _ fun q => by rw [mul_excMod, len_sup_of_le le_sup_left, sup_comm]; simp
  have b : Bdd (gap T.V (T.S.point T.ρ) X m T.ρ ⊥ (lat J ⊔ ball θ) (ball θ)) :=
    .sub (.of_le (fun _ => div_nonneg (len_nonneg ..) m.cast_nonneg) (jetLen_le T X o p.le m T.ρ)) (bdd_tubeLen ..)
  have k := mean_le_const (f := fun g => |gap T.V (T.S.point T.ρ) X m T.ρ ⊥ (lat J ⊔ ball θ) (ball θ) g|) (a := ε / 2 * θ) T.le
    (fun η q => .of_forall fun g => (near g θ _ _ l ⟨by within, by within⟩).trans (by linarith)) c.abs.measurable
  suffices θ * (tubes T.𝒰 (T.S.point T.ρ) fun z => excMod θ J (T.V.tube X z)) ≤ θ * (σ + ε / 2) + ε / 2 * θ by linarith
  grw [← h, ← k, Weight.prod_apply, ← Weight.const_mul, ← Weight.const_mul, ← Weight.map_add]
  refine Weight.mono _ (fun g => ?_) (funext eq ▸ bdd_tubeLen ..)
  grw [← neg_le_abs, gap, eq, ← jetLen_le T X o p.le m T.ρ]; simp

end RankTwoForms.Congruence
