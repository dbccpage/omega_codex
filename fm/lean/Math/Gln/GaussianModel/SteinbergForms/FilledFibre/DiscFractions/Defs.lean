import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.LeafFractions
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.OneStage

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open scoped Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G}

variable (m) in
structure Spec (P : Outline) where
  walls : Finset (Wall (m + 1))
  size : ℕ
  (loss err : ℝ)
  le_loss : 4 * P.slack ≤ loss
  loss_le : loss ≤ err
  le_err : (4 * m + 3) * P.slack ≤ err
  err_le : err ≤ 1

variable (G) in
structure Design where
  plan : Cells.CellParameters G
  shape : Cells.Shape
  (width modulus : ℝ)
  leaves : Set G
  count : ℕ

def smallNhdsOne : Filter (Set G) := (𝓝 1).smallSets ⊓ 𝓟 {U | U ∈ 𝓝 1}

variable {P : Outline}

namespace Spec
variable (s : Spec m P)

def set (q : ℕ) : Set (Pt (m + 1)) := {z ∈ P.zone s.walls s.size | z.base ∈ P.disc q}

variable (G) in
def designs : Filter (Design G) := (atTop.curry <| (𝓝[>] 0).curry <| atTop.curry <| (𝓝[>] 0).curry (𝓝 1).smallSets).bind fun p : ℕ × ℝ × ℝ × ℝ × Set G =>
  (𝓟 {A : Cells.CellParameters G | A.err = s.err / (100 * (m + 1)) ∧ A.loss = s.loss * s.err / 100 ∧ A.depth = p.2.2.1 ∧ A.radius = p.2.2.2.1 ∧
    A.leaves.supp ⊆ p.2.2.2.2}).bind fun A => (Cells.thin.curry ((𝓝[>] 0).curry smallNhdsOne)).map fun x => ⟨A, x.1, p.2.1, x.2.1, x.2.2, p.1⟩

end Spec

structure Outline.Sharp (P : Outline) (v : Norm m) (q Q : ℕ) (W : Finset (Wall (m + 1))) (D : Divisor (m + 1)) (h : ℝ) (e : Bop K) (φ : L.Fun) : Prop where
  cut : L.left e φ = φ
  isSection : φ.IsSection (P.zone W Q) (Q + h)
  le : φ.IsBoundedByPow univ (P.zone W Q) fun z => Leaf.pw (h - P.weight v z D - P.rise q z)

structure DiscFractionData (b : Back L) (s : Spec m P) (d : Design G) (q Q : ℕ) (T Z : Set Site) (e : Bop K) where
  discs : Cells.Discs d.shape
  outer_eq : discs.outer = discs.inner
  inner_eq : discs.inner = Leaf.pw (P.frameCircle q).depth
  rise_eq : discs.rise = Real.logb ℓ (d.shape.wide / discs.inner)
  swap : Equiv.Perm Site
  fractionData : SectionFractionData b d.plan discs T Z swap e (s.set q) d.modulus s.loss s.err
  count_le : d.count ≤ fractionData.fractionConstruction.size
  narrow : P.Nice q Q s.walls (.std _ fun _ => d.width) 0 e fractionData.narrow

theorem Outline.zone_mono {Q Q' : ℕ} {W : Finset (Wall (m + 1))} (l : Q ≤ Q') : P.zone W Q ⊆ P.zone W Q' := fun _ h =>
  ⟨⟨h.1.1, fun w k => le_trans (by gcongr) (h.1.2 w k)⟩, h.2.trans (by gcongr)⟩

theorem Outline.Nice.quality {q Q Q' W W' D C e} {φ : L.Fun} (h : P.Nice q Q W D C e φ) (w : W ⊆ W') (l : Q' ≤ Q) : P.Nice q Q' W' D C e φ :=
  have s := (Outline.zone_anti w).trans (P.zone_mono l)
  ⟨h.cut, h.isSection.mono s (by gcongr), h.le.mono (subset_univ _) s fun _ _ => le_rfl⟩

def _root_.SteinbergForms.Filling.Stage.FractionConstructionData.comap {X Y : Type} {S Z g} {J t : X → Bop K} {μ δ ε η} (κ : FractionConstructionData S Z g J t μ δ ε) (f : Y → X) (l : ε ≤ η) :
    FractionConstructionData S Z g (fun y => J (f y)) (fun y => t (f y)) μ δ η :=
  have l := mul_le_mul_of_nonneg_right l κ.unit.rank_nonneg
  { κ with
    on_jets _ := κ.on_jets _, on_frame _ := κ.on_frame _, rank_jets _ := κ.rank_jets _
    plain := { κ.plain.comap f with left _ := (κ.plain.left _).trans l, right _ := (κ.plain.right _).trans l } }

def _root_.SteinbergForms.Filling.Stage.SectionFractionData.restrict {b : Back L} {A S} {D : Cells.Discs S} {T Z g e Y Y' ρ δ ε} (M : SectionFractionData b A D T Z g e Y ρ δ ε) (l : Y' ⊆ Y) :
    SectionFractionData b A D T Z g e Y' ρ δ ε :=
  have k : b.moves • Y' ⊆ b.moves • Y := smul_subset_smul_left l
  { M with
    fits := ⟨M.fits.thick_pos, M.fits.wide_pos, fun z h => M.fits.small z (k h), fun γ f z h => M.fits.move γ f z (k h), fun z h => M.fits.symm z (k h)⟩
    cell x := M.cell (x.1, inclusion l x.2)
    close x y := M.close (l x) (l y)
    fractionConstruction := M.fractionConstruction.comap (fun x : G × Y' => (x.1, inclusion l x.2)) le_rfl }

namespace DiscFractionData
variable {b : Back L} {s : Spec m P} {d : Design G} {q Q Q' : ℕ} {T Z : Set Site} {e : Bop K} (t : DiscFractionData b s d q Q T Z e) {W : Finset (Wall (m + 1))}

def restrict (w : s.walls ⊆ W) (l : Q' ≤ Q) : DiscFractionData b { s with walls := W } d q Q' T Z e :=
  { t with fractionData := t.fractionData.restrict fun _ h => ⟨Outline.zone_anti w h.1, h.2⟩, narrow := t.narrow.quality w l }

theorem frac_restrict (w : s.walls ⊆ W) (l : Q' ≤ Q) {x : G × Pt (m + 1)} (h : x.2 ∈ P.zone W s.size) (u φ) :
    (t.restrict w l).fractionData.frac u x φ = t.fractionData.frac u x φ := by
  by_cases k : x.2.base ∈ P.disc q
  · exact ((t.restrict w l).fractionData.frac_eq ⟨h, k⟩ u φ).trans (t.fractionData.frac_eq ⟨Outline.zone_anti w h, k⟩ u φ).symm
  · rw [SectionFractionData.frac_of_not _ (k ·.2), SectionFractionData.frac_of_not _ (k ·.2)]

end DiscFractionData

structure Rig (P : Outline) {v V} (X : L.Listing v V) (T : Set Site) (e : Bop K) (F : Divisor (m + 1)) where
  sites : Set Site
  subset : sites ⊆ T
  block : X.J → Bop K
  jets : X.Jets (P.thick F) sites e block
  blocks : Blocks T block
  rank (j) : (block j).rank = X.unit * e.rank * X.share (X.leaves j) * (X.rim j).volume m (P.thick F)

def Rig.read {v V} {X : L.Listing v V} {T e F} (R : Rig P X T e F) : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K := ∑ j, (R.jets j).read

variable (L) in
structure Probes (s : Spec m P) (d : Design G) (q : ℕ) (T : Set Site) where
  Idx : Type
  [fintype : Fintype Idx]
  pt : Idx → G × s.set q
  block : Idx → Bop K
  read : Idx → L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K
  blocks : Blocks T block
  mul_read (j φ) : block j * read j φ = read j φ
  on_read (j) {φ : L.Fun} : φ.On T → (read j φ).On T
  deep (j) {φ : L.Fun} {t} : Cells.Low φ ((pt j).1 • d.leaves) {z | Cells.apart (pt j).2 z ≤ d.modulus ∧ z.base ∈ P.disc q} t → Deep t (read j φ)

attribute [instance] Probes.fintype

end SteinbergForms.Filling.Limit
