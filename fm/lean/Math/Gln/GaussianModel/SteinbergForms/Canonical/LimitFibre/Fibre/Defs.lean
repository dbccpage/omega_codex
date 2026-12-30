import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.InvertingUnits
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.BoundedMaps
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GaussVertex
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

noncomputable section
namespace SteinbergForms.Filling.Fibre
open GaussianFoundations Maass RankTwoForms Filter
variable [SteinbergRankThree.Datum] {n k : ℕ} {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K)

structure Keeps (m : Y.Pt → Y.Pt) : Prop where
  tendsto : Tendsto m Y.large Y.large
  mem {D a} : a ∈ Y.forms D → a ∘ m ∈ Y.forms D
  length {D a} (s t) : a ∈ Y.forms D → Y.gauss.length s t (a ∘ m) = Y.gauss.length s t a

def Mixes (ε : ℝ) (m : Fin (k + 1) → Y.Pt → Y.Pt) : Prop := ∀ D, ∀ a ∈ Y.forms D, ∀ s t,
  Y.gauss.mean (fun y => |(∑ j, lenIn s t (a (m j y))) / (k + 1) - Y.gauss.length s t a|) ≤ ε * |t - s|

theorem Toric.keeps {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) (g : G) : Y.Keeps (T.move (g, 1)) :=
  ⟨T.tendsto_move _, fun h => by simpa [← Function.id_def] using T.move_mem (g, 1) h, fun s t h => by simpa [T.vertex_zero] using T.length_move (g, 1) 1 0 s t h⟩
end SteinbergForms.Filling.Fibre

namespace SteinbergForms.Canonical
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Limit (Scaled)
variable [SteinbergRankThree.Datum] {n : ℕ} {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ}

abbrev Goes (V : ValuedProd 𝒰 K M) (a : ∀ i, Bop (K i)) (b : Bop V.K) : Prop := Tends V (fun i => Bop.val (a i)) (Bop.val b)

variable (n) in
structure Sequence (V : ValuedProd 𝒰 K M) where
  [countable : Countable I]
  [unbounded : Unbounded (𝒰 : Filter I)]
  scaled : Scaled V
  Y (i) : Fibre n (K i)
  unit : ℝ
  unit_eq (i) : (Y i).unit = unit
  dim : Divisor n → ℕ
  dim_eq (i) : (Y i).dim = dim

namespace Sequence
variable {V : ValuedProd 𝒰 K M} (𝒴 : Sequence n V)

abbrev Fun := ∀ i, (𝒴.Y i).Pt → Bop (K i)

structure Regular (D : Divisor n) (t : ℝ) (a : 𝒴.Fun) : Prop where
  poles : ∃ E : I → Divisor n, (∀ i, D ≤ E i ∧ a i ∈ (𝒴.Y i).forms (E i)) ∧ Tendsto (fun i => Divisor.deg (E i)) 𝒰 (𝓝 (Divisor.deg D))
  deep (i) : ∀ᶠ y in (𝒴.Y i).gauss.mean.ae, Deep (t * M i) (a i y)

structure Limit extends Fibre n V.K where
  pt : Pt ≃ ∀ i, (𝒴.Y i).Pt
  mean_eq : gauss.mean.map pt = .ulim 𝒰 fun i => (𝒴.Y i).gauss.mean
  ord_eq : ord = 0
  height_eq : gauss.height = 0
  unit_eq : unit = 𝒴.unit
  dim_eq (i) : (𝒴.Y i).dim = dim
  sites_eq : sites = ⋃ i, (𝒴.Y i).sites
  large_of {p : ∀ i, (𝒴.Y i).Pt → Prop} : (∀ i, ∀ᶠ y in (𝒴.Y i).large, p i y) → ∀ᶠ x in large, ∀ᶠ i in 𝒰, p i (pt x i)
  exists_form {D t a S} : 𝒴.Regular D t a → (∀ i, Off S (a i)) → ∃ f ∈ forms D, Off S f ∧ ∀ᶠ x in large, Goes V (fun i => a i (pt x i)) (f x)
  fraction {J : Type} [Finite J] {D : J → Divisor n} {f : J → Pt → Bop V.K} {S : Set Site} : S.Countable → (∀ j, toForms.Integral (D j) (f j) ∧ Off S (f j)) →
    ∃ u p, toForms.Unital u ∧ Off S u ∧ 𝒴.Regular 0 0 p ∧ (∀ i, Off S (p i)) ∧ (∀ᶠ x in large, Goes V (fun i => p i (pt x i)) (u x)) ∧
      ∀ j, ∃ q, 𝒴.Regular (D j) 0 q ∧ (∀ i, Off S (q i)) ∧ ∀ᶠ x in large, Goes V (fun i => q i (pt x i)) (f j x * u x)
  tends_act {D E t f} {a : 𝒴.Fun} : (∀ i, (𝒴.Y i).gauss.height (E - D) = 0) → (∀ i, (𝒴.Y i).gauss.Vanishes (E - D) (t * M i) (a i) ∧ Off sites (a i)) →
    toFrames.Acts D E f → (∀ᶠ x in gauss.mean.ae, Goes V (fun i => a i (pt x i)) (f x)) →
    Tends V (fun i => (dim_eq i ▸ (𝒴.Y i).act D E (a i) : (K i).Map (Fin (dim D)) (Fin (dim E)))) (act D E f)
  tends_jet {D} (E) : (∀ i, (𝒴.Y i).gauss.height D = 0) → Tends V (fun i => (scalarMap 0).comp
    (dim_eq i ▸ (𝒴.Y i).gauss.jet D E : (K i).Map (Fin (dim D)) (Fin (dim E)))) (gauss.jet D E)
  goes_value {D t a f} : 𝒴.Regular D t a → (∀ i, Off sites (a i)) → f ∈ forms D → Off sites f → (∀ᶠ x in large, Goes V (fun i => a i (pt x i)) (f x)) →
    Goes V (fun i => (𝒴.Y i).gauss.value (a i)) (gauss.value f)
  keeps {m : ∀ i, (𝒴.Y i).Pt → (𝒴.Y i).Pt} : (∀ i, (𝒴.Y i).Keeps (m i)) → toFibre.Keeps fun x => pt.symm fun i => m i (pt x i)
  mixes {k ε} {m : ∀ i, Fin (k + 1) → (𝒴.Y i).Pt → (𝒴.Y i).Pt} : (∀ i j, (𝒴.Y i).Keeps (m i j)) → (∀ i, (𝒴.Y i).Mixes ε (m i)) →
    toFibre.Mixes ε fun j x => pt.symm fun i => m i j (pt x i)

end Sequence
end SteinbergForms.Canonical
