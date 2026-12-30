import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Amplification
import Gln.Reciprocity.FontaineMazur.Ground.Limit.CopiesInLimit

noncomputable section

open Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {Λ Λ' : DepthSpace} {E : Bundle Λ} {E' : Bundle Λ'} {ι : Type} {c : Scales ι} {d : ι → ℝ}

def NearHeight (d : ℝ) (U : E.Sub) (ε h : ℝ) : Prop := ∃ Y : E.Sub, d * dist Y U ≤ ε ∧ Y.DegGE (-(h / d))

structure SpreadLimit (c : Scales ι) (d : ι → ℝ) (R : ι → E.Sub) (E' : Bundle Λ') (φ : DepthHom Λ Λ') where
  Lim : (ι → E.Sub) → E'.Sub → Prop
  inf : ∀ {U W U' W'}, Lim U U' → Lim W W' → Lim (fun i => U i ⊓ W i) (U' ⊓ W')
  tendsto_val : ∀ {U U'}, Lim U U' → Tendsto (fun i => d i * val (U i)) c.filter (𝓝 (val U'))
  tendsto_lengthMod : ∀ {U W U' W' δ}, 0 ≤ δ → Lim U U' → Lim W W' → Tendsto
    (fun i => d i * lengthMod (c.factor i • δ) (U i) (W i) / c.factor i) c.filter (𝓝 (lengthMod (φ δ) U' W'))
  exists_lim : ∀ {U : ι → E.Sub}, (∀ i, U i ≤ R i) →
    (∀ ε > 0, ∃ h, ∀ᶠ i in c.filter, NearHeight (d i) (U i) ε (h * c.factor i)) → ∃ U', Lim U U'
  exists_near : ∀ {U U' ε h}, Lim U U' → (∀ᶠ i in c.filter, NearHeight (d i) (U i) ε (h * c.factor i)) →
    ∃ Y : E'.Sub, dist Y U' ≤ ε ∧ Y.DegGE (-h)

theorem exists_spreadLimit (G : Ground Λ) (c : Scales ι) [far : c.IsFar] {R : ι → G.Sub} (pos : ∀ i, 0 < d i)
    (hR : ∀ i, d i * val (R i) = 1) : ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'),
      G.IsIteratedLimit G' φ ∧ Nonempty (SpreadLimit c d R G'.toBundle φ) := by
  obtain ⟨Λ', Δ, G', ⟨L⟩⟩ := c.exists_limit fun _ => G
  have Θ i := (G.nonempty_amplifier (inv_pos.2 (pos i)) (inv_pos.2 (c.factor_pos i))).some
  have small : Tendsto (fun i => (c.factor i)⁻¹) c.filter (𝓝 0) := far.tendsto.inv_tendsto_atTop
  have fits {i} {U : G.Sub} (h : U ≤ R i) : val U ≤ (d i)⁻¹ := (val_mono h).trans (eq_inv_of_mul_eq_one_right (hR i)).le
  have near {i} {U : G.Sub} {ε h} (k : NearHeight (d i) U ε (h * c.factor i)) :
      ∃ T : G.Sub, T.DegGE (-h * c.factor i) ∧ dist ((Θ i).sub U) T ≤ ε := by
    obtain ⟨Y, a, b⟩ := k
    refine ⟨(Θ i).sub Y, ?_, ((Θ i).dist_le _ _).trans (by rwa [div_inv_eq_mul, mul_comm, dist_comm])⟩
    simpa [(pos i).ne'] using (Θ i).degGE b
  refine ⟨Λ', G', Δ.hom, L.backports_of_isFar, ⟨⟨fun U U' => (∀ i, U i ≤ R i) ∧ L.SubLim (fun i => (Θ i).sub (U i)) U',
    fun h k => ⟨fun i => inf_le_left.trans (h.1 i), ?_⟩, fun {U _} h => ?_, fun {U W _ _ δ} hδ h k => ?_,
    fun {U} le h => ?_, fun h k => ?_⟩⟩⟩
  · exact (h.2.inf k.2).of_near (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (dist_comm _ _).trans_le ((Θ i).dist_inf_le (fits (sup_le (h.1 i) (k.1 i))))) small)
  · refine h.2.tendsto_val.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) small)
    have a := (Θ i).val_le (U i)
    have b := (Θ i).le_val_of_le (fits (h.1 i))
    rw [div_inv_eq_mul] at a b
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine (h.2.tendsto_lengthMod k.2 (Δ.lim_hom δ)).congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (c.tendsto_const_div (size δ)))
    have nn := smul_nonneg (c.factor_pos i).le hδ
    have a := (Θ i).lengthMod_le nn (U i) (W i)
    have b := (Θ i).le_lengthMod nn (fits (sup_le (h.1 i) (k.1 i)))
    rw [div_inv_eq_mul, size_smul, inv_mul_cancel_left₀ (c.factor_ne i)] at a b
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (c.factor_pos i)]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (c.factor_pos i).le
  · obtain ⟨U', lim⟩ : L.HasLim fun i => (Θ i).sub (U i) :=
      .of_approx_degGE fun ε hε => let ⟨a, k⟩ := h ε hε; ⟨-a, k.mono fun _ => near⟩
    exact ⟨U', le, lim⟩
  · obtain ⟨Y, a, b⟩ := h.2.exists_degGE_near (k.mono fun _ => near)
    exact ⟨Y, (dist_comm _ _).trans_le b, a⟩

namespace SpreadLimit

variable {R U W : ι → E.Sub} {φ : DepthHom Λ Λ'} (A : SpreadLimit c d R E' φ) {U' W' : E'.Sub} {δ : Λ} {a : ℝ}
  (h : A.Lim U U') (k : A.Lim W W')
include h k

theorem tendsto_dist : Tendsto (fun i => d i * dist (U i) (W i)) c.filter (𝓝 (dist U' W')) := by
  simp only [dist_eq_val_add_sub]
  exact (((A.tendsto_val h).add (A.tendsto_val k)).sub ((A.tendsto_val (A.inf h k)).const_mul 2)).congr fun i => by ring

theorem dist_le (le : ∀ ε > 0, ∀ᶠ i in c.filter, d i * dist (U i) (W i) ≤ a + ε) : dist U' W' ≤ a :=
  le_of_forall_pos_le_add fun ε pos => le_of_tendsto (A.tendsto_dist h k) (le ε pos)

theorem eq (le : ∀ ε > 0, ∀ᶠ i in c.filter, d i * dist (U i) (W i) ≤ ε) : U' = W' :=
  dist_le_zero.1 (A.dist_le h k (by simpa only [zero_add] using le))

theorem tendsto_contact (hδ : 0 ≤ δ) : Tendsto (fun i => d i * contact (c.factor i • δ) (U i) (W i) / c.factor i)
    c.filter (𝓝 (contact (φ δ) U' W')) := by
  simp only [contact, relVal, size_smul, φ.size_map]
  refine ((((A.tendsto_val h).sub (A.tendsto_val (A.inf h k))).const_mul (size δ)).sub
    (A.tendsto_lengthMod hδ h k)).congr fun i => ?_
  have := c.factor_pos i
  field_simp

end SpreadLimit

end FontaineMazurTheory.Cover.Sheet
