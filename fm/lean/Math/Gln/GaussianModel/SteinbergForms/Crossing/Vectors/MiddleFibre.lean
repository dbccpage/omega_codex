import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.ZeroBundle
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.LevelSets
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Twist
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.FlatField.GridSubfield
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.IdealPeaks
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericFibre.Main

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Descent Filling
open Filling.Divisor (std)
open Cover.Points (Tubular label leafLattice OfLabels haar Twin)

def _root_.SteinbergForms.Canonical.Mapping.Separates [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G : DimGroup} {Φ Γ : Type} [Group Φ] [TopologicalSpace Φ] [Group Γ] {E Fn K : Lin} [Tensor E]
    [Complete E] [Tensor Fn] [Complete Fn] [Tensor K] [ValuedField K] {𝓕 : Functions G Φ E Fn} {𝓜 : 𝓕.Framed} [𝓜.S.Generating] {Y : Fibre n K} {T : Y.Toric Γ} {W}
    (f : Canonical.Mapping 𝓜 T W) (A : Set Y.Pt) : Prop := (Canonical.Labels.exprs (𝓜.variety f.σ) (f.φ.mapped f.σ).pt).Separates Y.gauss.mean A

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn K : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] [Tensor K] [ValuedField K] {𝔰 : Scope C E} {𝓜₀ : Model 𝔰} {e : 𝔾c → ℝ} {B : Basis 𝓜₀ e} {Φ : Type} [Group Φ] [TopologicalSpace Φ]
  {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜 : 𝓕.Framed}

variable (B) in
def Gridded (σ : SitedFieldEmbedding B.K K) : Prop := ∃ (c : SitedFieldEmbedding B.k K) (D : SubField K) (i : SitedFieldEmbedding B.K D.lin),
  Canonical.Model.Good c D ∧ Canonical.Model.HasPoints D ∧ D.incl.comp i = σ ∧ Nonempty (Lifting.Field.Copies B i D.incl)

namespace Spread
variable (W : Spread B 𝓜) (S : Set Site)

structure Holds : Prop where
  comm : W.u.comp W.L.incl = B.legs.emb.comp 𝔰.incl
  countable : S.Countable
  bundle (a) : ∃ t v, W.Bundle (B.y a) v t S

def Counts [SteinbergRankThree.Datum] (Y : Fibre n K) (map : Y.Pt → SitedFieldEmbedding Fn K) (Z : Y.Pt → Bool) (q : ℕ) [NeZero q] (size : ℝ) (d : Width) (ξ : (Fin B.r → ℝ) × ℝ) : Prop :=
  ∀ y t, W.Bundle y size t S → ∃ x : 𝔾c → ℝ,
    (∀ g, HasNumber B.𝒰 (fun _ => Y) (fun _ => Z) q (fun i p => map p (𝓕.translate g (W.fn y (t i)))) (std n d) (x g)) ∧ ∫ g, e g * x g = value B y ξ

variable {W S} in
theorem Counts.linear [IsRich Fn] [𝓜₀.S.Smooth] [𝓜.S.Smooth] (T : Track 𝓜 n S) {size d ξ} (h : letI := T.datum; W.Counts S (T.Y none) (T.map none) (T.Z none) T.q size d ξ)
    (w : T.Wide (Cyc.size 𝔾c Unit size) d) : W.Linear T size d ξ := fun y t b => by
  let := T.datum
  obtain ⟨x, has, sum⟩ := h y t b
  convert sum with g
  exact tendsto_nhds_unique (w.tendsto b.lies g) ((w.shows b.lies tendsto_id (fun _ => none) fun _ => g).tendsto_far (by simpa only [fn_terms, id] using has g))

variable [𝓜.S.Generating] [SteinbergRankThree.Datum] {P : SplitPrime D SteinbergRankThree.Datum.ℓ} {I J : Type} {𝒰 : Ultrafilter I} {V : ValuedPow 𝒰 1 K} {out : I → J} {pt}

structure Middle (Y : Filled (leafLattice P) V out pt) where
  {width : Width →L[ℝ] Width}
  f : Canonical.Mapping 𝓜 Y.toric width
  whole : SitedFieldEmbedding B.K V.K
  const : f.j = whole.comp W.u
  grid : Gridded B whole
  act (w) : f.φ.act w = Full.toGc (adele P w)
  dense : ∃ᶠ x in 𝓜.S.generic, ∃ g : 𝔾c, g • 𝓜.v.pt = x
  atom {u : SitedFieldEmbedding E' V.K} (φ : Cover.ToModel Y.toric 𝓜 u) (s : Φ) : Continuous φ.act → (∀ y, (φ.pt y).emb = (f.map y).comp (𝓕.act s)) → Filling.FilledFibreOverMultiple.HasAtom φ
  tubular : Tubular Y {0, 1}
  separates {A} : OfLabels (leafLattice P) {0, 1} (· ∈ A) → haar P (frontier A) = 0 → (∀ z w, Twin P z w → Cover.Points.flip w ∈ A → Cover.Points.flip z ∈ A) →
    f.Separates (label Y {0, 1} ⁻¹' A)

end Spread

structure IsSide [SteinbergRankThree.Datum] {P : SplitPrime D SteinbergRankThree.Datum.ℓ} {I J : Type} {𝒰 : Ultrafilter I} {V : ValuedPow 𝒰 1 K} {out : I → J} {pt} (Y : Filled (leafLattice P) V out pt)
    (φ : (Full D)ˣ → ℂ) (j : ℕ) (s : Level) (Z : Y.Pt → Bool) : Prop where
  scheme : Y.HasScheme Z (SteinbergRankThree.Datum.ℓ ^ j)
  label : ∀ᶠ y in Y.gauss.mean.ae, Z y ↔ label Y {0, 1} y ∈ labels P φ j s

end SteinbergForms.Crossing
