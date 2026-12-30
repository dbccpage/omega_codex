import Gln.Reciprocity.FontaineMazur.Ground.Limit.Filtration
import Gln.Reciprocity.FontaineMazur.Ground.Limit.DegreesAndSlopes
import Gln.Reciprocity.FontaineMazur.Ground.Slope.LatticeHarderNarasimhan

noncomputable section

open Filter Topology RealFiltration
open scoped NNReal

namespace FontaineMazurTheory.Scales.BundleLimit

variable {ι : Type} {c : Scales ι} {Λ : ι → DepthSpace} {Λ' : DepthSpace} {D : c.DepthLimit Λ Λ'}
  {E : ∀ i, Bundle (Λ i)} {E' : Bundle Λ'} {A : c.BundleLimit D E E'} [∀ i, (E i).IsNeutral]
  [E'.IsNeutral] {Y : ∀ i, (E i).Lat} {Y' : E'.Lat} {δ : ∀ i, Λ i} {δ' : Λ'}

protected theorem LatLim.hn (h : A.LatLim Y Y') (k : D.Lim δ δ')
    (bd : ∀ᶠ i in c.filter, (Y i).BoundedBy (δ i)) :
    A.FiltLim (fun i => (c.factor i)⁻¹.toNNReal • (Y i).hn) Y'.hn := by
  have coe (i) : ((c.factor i)⁻¹.toNNReal : ℝ) = (c.factor i)⁻¹ :=
    Real.coe_toNNReal _ (inv_pos.2 (c.factor_pos i)).le
  have step (i a) : ((c.factor i)⁻¹.toNNReal • (Y i).hn).step a = (Y i).hn.step (a * c.factor i) := by
    rw [step_smul (by simpa using c.factor_pos i), coe, div_inv_eq_mul]
  have small := bd.and (eventually_le_of_tendsto_div k.tendsto_size (lt_add_one _))
  refine ⟨.of_between fun a b lt => ?_, .of_isBounded (R := size δ' + 1) <| small.mono fun i h =>
    (h.1.isBounded_harderNarasimhan.smul _).mono (by rw [coe]; exact (inv_mul_le_iff₀' (c.factor_pos i)).2 h.2)⟩
  obtain ⟨T', lim⟩ : A.HasLim fun i => (Y i).hn.step (a * c.factor i) :=
    .of_slopesGE (a := -(2 * (size δ' + 1))) <| small.mono fun i h =>
      (h.1.slopesGE_step_harderNarasimhan_of_boundedBy _).mono (by linarith [h.2])
  have top : A.Best (fun _ => ⊤) ⊤ := A.top.best_of_degGE_zero (.of_forall fun _ => ⟨.top, by simp⟩)
  exact ⟨_, T', lim,
    (top.lat_slopesLE lim h (.of_forall fun i => (Y i).slopesLE_step_harderNarasimhan _)).harderNarasimhanStep_le bot_le le_rfl lt,
    Bundle.Lat.le_step_harderNarasimhan (A.best_bot.lat_slopesGE lim h (.of_forall fun i => (Y i).slopesGE_step_harderNarasimhan _)),
    .of_forall fun i => ⟨(antitone_step _ lt.le).trans (step i a).le, (step i a).ge⟩⟩

end FontaineMazurTheory.Scales.BundleLimit
