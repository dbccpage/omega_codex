import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.ThreeSheaves
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sheaf
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.StagesAndLimit

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub Filter Topology MeasureTheory Galois Poincare
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I I' ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.Equipped k] {W₀ W : Stages c U I}
  {𝒰 : Ultrafilter I} {𝒰' : Ultrafilter I'} {f : I' → I}

@[reducible] def repeated (W : Stages c U I) (f : I' → I) : Stages c U I' :=
  ⟨fun n => W (f n), W.sites, W.countable, fun _ => W.subset _, fun _ => W.on_lo _, fun _ => W.on_hi _⟩

@[reducible] def Degeneration.repeated (D : Degeneration W₀ W) (f : I' → I) : Degeneration (W₀.repeated f) (W.repeated f) where
  M n := D.M (f n)
  sites := D.sites
  V n := D.V (f n)
  weight n := D.weight (f n)
  over₀ n := D.over₀ (f n)
  over₁ n := D.over₁ (f n)
  part n := D.part (f n)
  subset n := D.subset (f n)
  on_lo n := D.on_lo (f n)
  on_hi n := D.on_hi (f n)
  on_part n := D.on_part (f n)
  vars₀ n := D.vars₀ (f n)
  vars n := D.vars (f n)
  probe_over_base n := D.probe_over_base (f n)
  probe n := D.probe (f n)
  weight₀ n := D.weight₀ (f n)
  weight_eq n := D.weight_eq (f n)
  fin_part n := D.fin_part (f n)
  part_inf n := D.part_inf (f n)
  part_sup n := D.part_sup (f n)
  part_deg n := D.part_deg (f n)
  fills₀ n := D.fills₀ (f n)
  fills n := D.fills (f n)
  hi_le n := D.hi_le (f n)

theorem IsFlat.repeated {B} (h : W.IsFlat 𝒰 B) (t : Tendsto f 𝒰' 𝒰) : (W.repeated f).IsFlat 𝒰' B :=
  ⟨h.size.comp t, h.moments.imp fun _ h q p => t.eventually (h q p)⟩

theorem Centred.repeated {g centre x v e} (h : W.Centred 𝒰 g centre x v e) (t : Tendsto f 𝒰' 𝒰) :
    (W.repeated f).Centred 𝒰' (fun n => g (f n)) (fun n => centre (f n)) x v e := ⟨h.near.comp t, h.moment.imp fun _ h => t.eventually h⟩

structure Marked.Repeats (R : W.Marked k 𝒰) (R' : (W.repeated f).Marked k 𝒰') (φ : Emb R.lin R'.lin) : Prop where
  tendsto : Tendsto f 𝒰' 𝒰
  scalars : φ.KeepsScalars k
  lim {ι : Type} [Finite ι] {X : W.Family ι} {Y} : R.limit.To X Y → R'.limit.To (fun n => X (f n)) (φ Y)
  chern : R'.chern = fun n => R.chern (f n)
  label : R'.label = R.label.image φ

theorem Marked.exists_repeats [Unbounded (𝒰' : Filter I')] (R : W.Marked k 𝒰) {B} (h : W.IsFlat 𝒰 B) (t : Tendsto f 𝒰' 𝒰) :
    ∃ (R' : (W.repeated f).Marked k 𝒰') (φ : _), R.Repeats R' φ := by
  obtain ⟨K, _, _, _, _, Λ, F, g⟩ := (h.repeated t).isWeaklyFlat_of_isFlat.exists_sheaf k (Curve.Equipped.swaps k)
  obtain ⟨φ, s, e⟩ := R.limit.exists_emb Λ (fun X n => X (f n)) (fun h => ⟨fun _ => h.has _, fun _ => h.on _⟩) (fun _ _ _ h _ => h _) (fun _ h => h.comp t)
    fun _ _ _ _ _ => le_rfl
  exact ⟨⟨K, Λ, F, g, fun n => R.chern (f n), R.label.image φ, fun B m z => e (R.labels B m z)⟩, φ, t, s, e, rfl, rfl⟩

namespace Marked.Repeats
variable {R : W.Marked k 𝒰} {R' : (W.repeated f).Marked k 𝒰'} {φ : Emb R.lin R'.lin} (h : R.Repeats R' φ) {x : U} {Y : R.lin.Sub ι}
include h

theorem ht_le (y : R.sheaf.Fin x Y) : R'.sheaf.Fin x (φ Y) ∧ R'.sheaf.ht x (φ Y) ≤ R.sheaf.ht x Y :=
  let ⟨_, t, fin, b⟩ := R.gives.exists_best_at y
  R'.gives.ht_le_of_tendsto (h.lim t) ⟨(h.lim t).has, fun _ => fin.fin _⟩ (.of_forall fun _ => le_rfl) ((R.gives.tendsto_ht t fin b).comp h.tendsto)

theorem neutral (y : R.sheaf.Neutral x Y) : R'.sheaf.Neutral x (φ Y) := R'.sheaf.neutral_iff_le.2 (R.sheaf.ht_of_neutral y ▸ h.ht_le y.1)

end Marked.Repeats
end GaussianFoundations.Points.Construction.Flat.Stages
