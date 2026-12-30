import Gln.Reciprocity.FontaineMazur.BaseCurve.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Defs
import Gln.Reciprocity.FontaineMazur.BaseCurve.ExactHeights
import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.Density
import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.Translation
import Gln.Reciprocity.FontaineMazur.Ground.Limit.DegreesAndSlopes

open Real Filter

namespace FontaineMazurTheory

open Weil BaseCurve

theorem IsBaseCurve.exists_limit {ι : Type} {c : Scales ι} {Λ : ι → DepthSpace} {Λ' : DepthSpace}
    {Δ : c.DepthLimit Λ Λ'} {E : ∀ i, Bundle (Λ i)} {E' : Bundle Λ'} (A : c.BundleLimit Δ E E')
    {P : ∀ i, PrimeDepths (Λ i)} {P' : PrimeDepths Λ'} (hP : ∀ p, Δ.Lim (fun i => c.factor i • P i p) (P' p))
    {S : ∀ i, (ℝ → ℝ) → (E i).Sub} (hS : ∀ i, IsBaseCurve (P i) (S i)) :
    ∃ S' : (ℝ → ℝ) → E'.Sub, IsBaseCurve P' S' ∧
      ∀ D, IsDivisor D → A.SubLim (fun i => S i (translate (log (c.factor i)) D)) (S' D) := by
  let T (D : ℝ → ℝ) (i : ι) := S i (translate (log (c.factor i)) D)
  have exp_eq (i : ι) := exp_log (c.factor_pos i)
  have roch (i : ι) (M : ℝ → ℝ) : RochBelow (T · i) M := ((hS i).rochBelow _).comp_translate
  have height {D} (hD : IsTest D) (h0 : 0 ≤ D) (i : ι) :
      (T D i).DegGE (-(max ((E i).dim - deg D) 0 * wt D + Q D) * c.factor i) := by
    rcases le_total (deg D) (E i).dim with le | le
    · convert (hS i).degGE (hD.regular.translate (log (c.factor i))) (fun u => h0 (u - _)) (by simpa) using 1
      simp only [exactHeight, deg_translate, wt_translate, Q_translate, exp_eq, max_eq_left (sub_nonneg.2 le)]
      ring
    · rw [show T D i = ⊥ from (roch i D).eq_bot (.of_isTest hD h0) le_rfl le]
      exact ⟨.bot, by simpa [le] using mul_nonneg (Q_nonneg D) (c.factor_pos i).le⟩
  have dim (D : ℝ → ℝ) := (A.tendsto_dim.sub_const (deg D)).max (tendsto_const_nhds (x := 0))
  have bound {D} (hD : IsTest D) (h0 : 0 ≤ D) (b : ℝ) (lt : b < -(max (E'.dim - deg D) 0 * wt D + Q D)) :
      ∀ᶠ i in c.filter, (T D i).DegGE (b * c.factor i) := by
    filter_upwards [(((dim D).mul_const (wt D)).add_const (Q D)).neg.eventually_const_le lt] with i le
    exact ⟨(height hD h0 i).1, (mul_le_mul_of_nonneg_right le (c.factor_pos i).le).trans (height hD h0 i).2⟩
  have lim {D} (hD : IsDivisor D) : A.SubLim (T D) (A.limSub (T D)) := by
    refine (Scales.BundleLimit.HasLim.of_approx fun ε pos => ?_).subLim
    obtain ⟨D', hD', h0, near⟩ := hD.exists_test_near pos
    refine ⟨T D', .of_degGE (bound hD' h0 _ (sub_one_lt _)), .of_forall fun i => ?_⟩
    rw [dist_comm]
    exact ((roch i _).dist_le (.of_isTest hD' h0) hD le_sup_left le_sup_right).trans near
  have := fun i => (hS i).isNeutral
  refine ⟨fun D => A.limSub (T D), ⟨A.isNeutral, fun hD => ?_, fun hD hD' => ?_,
    fun hp hL hD hD' hj hδ dom => ?_, fun hp hL hD hD' hδ apart => ?_, 1, fun D hD h0 lt => ?_⟩, fun _ => lim⟩
  · exact (lim hD).val_eq_of_tendsto ((dim _).congr fun i => ((roch i _).val_eq hD le_rfl).symm)
  · exact (lim (hD.sup hD')).eq ((lim hD).inf (lim hD')) <| .of_forall fun i =>
      (roch i _).map_sup hD hD' le_sup_left le_sup_right
  · refine (lim (hL.add hD)).red_le_red (lim (hL.add hD')) ((hP _).smul _) (.of_forall fun i => ?_)
    rw [← exp_eq i]
    exact ((hS i).fermatBelow hp _).comp_translate hL hD hD' le_sup_left le_sup_right hj hδ dom
  · refine (lim (hL.add hD)).contact_eq_zero (lim (hL.add hD')) ((hP _).smul _) (.of_forall fun i => ?_)
    rw [← exp_eq i]
    exact ((hS i).unramifiedBelow hp _).comp_translate hL hD hD' le_rfl hδ apart
  · simpa [lt.le] using (lim (.of_isTest hD h0)).degGE_of_forall_lt (bound hD h0)

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} {φ : DepthHom Λ Λ'} {P : PrimeDepths Λ}

def Ground.HasBaseCurve (G : Ground Λ) (P : PrimeDepths Λ) : Prop := ∃ S : (ℝ → ℝ) → G.Sub, IsBaseCurve P S

theorem Ground.HasBaseCurve.hasBaseCurve_of_isIteratedLimit (h : G.HasBaseCurve P) (later : G.IsIteratedLimit G' φ) :
    G'.HasBaseCurve (P.map φ) := by
  induction later with
  | refl => exact h
  | limit L _ lim _ ih =>
    choose S hS using ih
    exact (IsBaseCurve.exists_limit L.toBundleLimit (P' := P.map _) (fun p => lim (P p)) hS).imp fun _ h => h.1

end FontaineMazurTheory
