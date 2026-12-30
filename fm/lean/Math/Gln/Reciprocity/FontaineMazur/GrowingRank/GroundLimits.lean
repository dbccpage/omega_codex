import Gln.Reciprocity.FontaineMazur.GrowingRank.BoundedHeight
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Basic

noncomputable section

open Filter Topology NumberField MetricLattice FontaineMazurTheory.Format

namespace FontaineMazurTheory.Formats

variable {F : Type} [Field F] [NumberField F] {ι : Type} {c : Scales ι} {Λ : ι → DepthSpace} {Λ' : DepthSpace}
  {D : c.DepthLimit Λ Λ'} {H : ∀ i, Ground (Λ i)} {G' : Ground Λ'} {P : ∀ i, PrimeDepths (Λ i)} {P' : PrimeDepths Λ'}
  {V : ∀ i, FieldDepths (P i) F} {V' : FieldDepths P' F} (L : c.GroundLimit D H G') (Φ : ∀ i, Formats (H i) (V i))
  {α : ℝ → Type} [∀ h, Fintype (α h)] (p : ∀ h, Placement (α h)) {U : ∀ h, Submodule F (α h → F)}

variable (c U) in
def rescaled (i : ι) : (H i).Sub := (Φ i).sub (fun h => p (c.factor i * h)) fun h => U (c.factor i * h)

theorem degGE_rescaled {a : ℝ} (hU : HeightLE U a) : ∀ᶠ i in c.filter, (rescaled c Φ p U i).DegGE (-a * c.factor i) :=
  .of_forall fun i => neg_mul a _ ▸ ((Φ i).isLimit _).degGE (hU.rescale (c.factor_pos i))

theorem subLim_rescaled (hU : Moderate U) : L.SubLim (rescaled c Φ p U) (L.limSub (rescaled c Φ p U)) :=
  (Scales.BundleLimit.HasLim.of_degGE (degGE_rescaled Φ p hU.choose_spec)).subLim

theorem tendsto_bind {f : ℝ → ℝ} {a : ι → ℝ} {b : ℝ} (lim : Tendsto a c.filter (𝓝 b))
    (h : ∀ i, Tendsto (fun h => f (c.factor i * h)) (Φ i).filter (𝓝 (a i))) :
    Tendsto f (c.filter.bind fun i => (Φ i).filter.map (c.factor i * ·)) (𝓝 b) := fun _ hs =>
  (lim.eventually (eventually_mem_nhds_iff.2 hs)).mono fun i hi => h i hi

def limit (lim : ∀ 𝔭, D.Lim (fun i => c.factor i • V i 𝔭) (V' 𝔭)) : Formats G' V' where
  filter := c.filter.bind fun i => (Φ i).filter.map (c.factor i * ·)
  le_atTop _ hs := Eventually.of_forall (f := (c.filter : Filter ι)) fun i =>
    (Φ i).le_atTop (tendsto_id.const_mul_atTop (c.factor_pos i) hs)
  sub p U := L.limSub (rescaled c Φ p U)
  isLimit p :=
    have sub {U} := subLim_rescaled (U := U) L Φ p
    have each (i) := (Φ i).isLimit fun h => p (c.factor i * h)
    { nonempty h := (p h).nonempty
      degGE hU := (sub ⟨_, hU⟩).degGE (degGE_rescaled Φ p hU)
      sup hU hU' := (sub (hU.sup hU')).eq ((sub hU).sup (sub hU')) <| .of_forall fun i =>
        (each i).sup (hU.rescale (c.factor_pos i)) (hU'.rescale (c.factor_pos i))
      inf hU hU' := (sub (hU.inf hU')).eq ((sub hU).inf (sub hU')) <| .of_forall fun i =>
        (each i).inf (hU.rescale (c.factor_pos i)) (hU'.rescale (c.factor_pos i))
      tendsto_val hU := tendsto_bind Φ (sub hU).tendsto_val fun i => (each i).tendsto_val (hU.rescale (c.factor_pos i))
      tendsto_colength 𝔭 J _ _ U d hU hd := by
        refine tendsto_bind Φ (Scales.BundleLimit.LatLim.finset_inf' _ fun j _ =>
          (sub (hU j)).red (D.smul (d j) (lim 𝔭))).tendsto_val.neg fun i => ?_
        have := ((each i).tendsto_colength 𝔭 (d := fun j => d j * c.factor i) (fun j => (hU j).rescale (c.factor_pos i))
          fun j => mul_nonneg (hd j) (c.factor_pos i).le).div_const (c.factor i)
        simp only [mul_smul, neg_div, mul_assoc (d _)] at this
        exact this.congr fun h => by ring }
  sub_left p q _ hU := (subLim_rescaled L Φ _ (hU.copies _)).eq (L.tensor.left (subLim_rescaled L Φ p hU)) <|
    .of_forall fun i => (Φ i).sub_left _ (fun h => q (c.factor i * h)) (hU.rescale (c.factor_pos i))
  sub_right p q _ hU := (subLim_rescaled L Φ _ (hU.copies _)).eq (L.tensor.right (subLim_rescaled L Φ q hU)) <|
    .of_forall fun i => (Φ i).sub_right (fun h => p (c.factor i * h)) _ (hU.rescale (c.factor_pos i))

theorem nonempty_formats_of_iteratedLimit {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {V : FieldDepths P F} (Φ : Formats G V) {φ}
    (h : G.IsIteratedLimit G' φ) : Nonempty (Formats G' (V.map φ)) := by
  induction h with
  | refl => exact ⟨Φ⟩
  | limit L _ lim _ ih => exact ⟨limit L (fun i => (ih i).some) fun _ => lim _⟩

end FontaineMazurTheory.Formats
