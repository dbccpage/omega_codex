import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Flags.Basic

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass intervalIntegral

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R : v.Symmetries Φ} {A B C : Ω.Sub Unit} {ε δ : ℝ} {s : Finset Φ} {ψ : Profile G} {U V : Set Site} {φ : Φ}

theorem _root_.SteinbergRankThree.Pads.dist_sup_le (h : dist A B ≤ δ * exc ⊤ A) (a : On U A) (b : On U B) (c : On Uᶜ C) :
    dist (A ⊔ C) (B ⊔ C) ≤ δ * exc ⊤ (A ⊔ C) := by
  have k {A B : Ω.Sub Unit} (a : On U A) (b : On U B) : exc (A ⊔ C) (B ⊔ C) = exc A B * exc ⊤ C := by
    rw [← excess_inf_sup_of_on_compl₂ a b (Class.top _) c, inf_top_eq, exc, exc, ← sup_sup_distrib_right, sup_assoc]
  rw [dist_eq_excess_add_excess] at h ⊢
  rw [← top_sup_eq C, k a b, k b a, k (Class.top _) a]
  nlinarith [exc_nonneg ⊤ C]

theorem KeepsShares.near (h : v.KeepsShares δ V (R.act φ B) (R.act φ C) fun τ => R.act φ (R.shade s ψ τ (B ⊔ C))) (e : R.Cells s ψ) (m : φ ∈ s)
    (a : R.field A) (b : R.field B) (c : R.field C) (oA : On U A) (oB : On U B) (oC : On Uᶜ C) (d : dist A B ≤ δ * exc ⊤ A) (p : 0 ≤ δ)
    (l : (3 + δ) * δ ≤ ε) : v.KeepsShares ε V (R.act φ A) (R.act φ C) fun τ => R.act φ (R.shade s ψ τ (A ⊔ C)) := by
  intro Y y o
  have flags {A B} (a : R.field A) (b : R.field B) :
      ∫ τ in 0..1, exc Y (R.act φ (R.shade s ψ τ B)) ≤ (∫ τ in 0..1, exc Y (R.act φ (R.shade s ψ τ A))) + dist A B := by
    have i {A} (a : R.field A) := Flags.integrable (monotone_const (c := Y)) (e.isShade a m).mono 0 1
    have j := Flags.integrable (e.monotone_shade a) (e.monotone_shade b) 0 1
    grw [← excess_le_dist₂, ← e.integral_excess_shade_shade_le a b, ← integral_add (i a) j]
    exact integral_mono zero_le_one (i b) ((i a).add j) fun τ =>
      (excess_triangle₄ ..).trans_eq (congrArg _ ((R.act φ).exc_apply_apply (e.field_shade a τ) (e.field_shade b τ)))
  have kernels {A B : Ω.Sub Unit} (a : R.field A) (b : R.field B) (Y) : exc Y (R.act φ B) ≤ exc Y (R.act φ A) + dist A B := by
    grw [← excess_le_dist₂, ← (R.act φ).exc_apply_apply a b]; exact excess_triangle₄ ..
  have r {A : Ω.Sub Unit} (a : R.field A) : exc ⊤ (R.act φ A) = exc ⊤ A := by simpa using (R.act φ).exc_apply_apply R.field.top a
  have d' := Pads.dist_sup_le d oA oB oC
  rw [← top_inf_eq ⊤, excess_inf_sup_of_on_compl₂ (Class.top _) oA (Class.top _) oC, ← r a, ← r c] at d'
  rw [← r a] at d
  have f := flags (Class.sup _ a c) (Class.sup _ b c)
  have g := flags (Class.sup _ b c) (Class.sup _ a c)
  have k := kernels b a Y
  rw [dist_comm] at g k
  have n := exc_nonneg ⊤ (R.act φ C)
  have n' := exc_nonneg ⊤ (R.act φ A)
  have ⟨lo, hi⟩ := abs_le.1 (h Y y o)
  have k' := kernels a b
  grw [d] at k k'
  refine abs_le.2 ⟨?_, ?_⟩
  · linear_combination lo + f + d' + exc ⊤ (R.act φ C) * (k + δ * k' ⊤ + exc ⊤ (R.act φ A) * l)
  · linear_combination hi + g + d' + exc ⊤ (R.act φ C) * (k' Y + δ * k' ⊤ + exc ⊤ (R.act φ A) * l)

end SteinbergRankThree.Surface.Var
