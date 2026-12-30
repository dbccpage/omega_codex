import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Powers
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Koszul

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam Set Filter MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  [IsLamination P Γ H] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {p : Polarisation P Γ} {j : Cocycle σ P Γ} {ρ : σ → H → P → ℝ≥0}

@[reducible] def BasePointFreeSections.peaks (W : BasePointFreeSections P Γ H) : Peaks P H where
  ω := W.line.ω
  pos _ _ := NNReal.rpow_pos ell_pos
  nef := W.nef
  step R := (W.line.step R).map fun f z => (ℓ : ℝ≥0) ^ f z
  m := W.m
  α c := (W.sect c).α
  Z c := (W.sect c).Z
  θ c := (W.sect c).θ
  measurable c := (W.sect c).measurable
  isFn c a := ((W.sect c).unit a).1
  le {c _ _} := W.line_sect c ▸ (W.sect c).nnnorm_le
  small c := (W.sect c).eventually_le
  cover g z := (W.cover (g, z)).imp fun c => W.line_sect c ▸ (W.sect c).mem_supp.1
  apart {c _ _ _ _} := W.line_sect c ▸ (W.sect c).eq_of_lt

theorem BasePointFreeSections.koszul (W : BasePointFreeSections P Γ H) (L : Label K P Γ H) (h : IsWide p.ω ρ) (k : j.Keeps ρ) {w : Fin W.m → ℝ} (pos : ∀ c, 0 < w c) {f : Finset (Fin W.m) → L.Fun}
    (m : ∀ S, f S ∈ L.sections (j * W.line.cocycle (∑ c ∈ S, w c)) ∧ L.Le (f S) (ρ * W.line.weight (∑ c ∈ S, w c)))
    (e : kos (fun c => (W.sect c).scalar L.toCuts (w c)) f = 0) : ∃ g : Finset (Fin W.m) → L.Fun,
      (∀ S, g S ∈ L.sections (j * W.line.cocycle (∑ c ∈ S, w c)) ∧ L.Le (g S) (ρ * W.line.weight (∑ c ∈ S, w c))) ∧
        kos (fun c => (W.sect c).scalar L.toCuts (w c)) g = f := by
  lamination_instances P Γ H
  refine W.peaks.koszul L h (fun v => k.mul (W.line.keeps_weight v)) (fun v w s m a b c => ?_) pos m e
  have := (W.sect c).scalar_mem L m b
  rwa [W.line_sect, mul_assoc, ← L.sections_congr ((Cocycle.Same.refl j).mul (W.line.cocycle_add a b.le))] at this

end SteinbergRankThree.Bundles
