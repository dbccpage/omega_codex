import Gln.Reciprocity.FontaineMazur.JetTransfer.Curve.SheetwiseConstantDivisors
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Chart
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Pairing
import Gln.Reciprocity.FontaineMazur.Ground.Limit.FiltrationLaw
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch.Dimension

open Finset Filter Topology MetricLattice CompleteMetricLattice RealFiltration
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover

variable {Λ : DepthSpace} {G : Ground Λ} {K : Type} [Group K] [SheetGroup K] [Fintype K] {P : PrimeDepths Λ}
  {law : FrobeniusLaw K} {V : Cover.Places P law} {Q : Form K}

variable (X : Scales ℕ) [X.IsFar]

variable (V) in
def farWeight (u η : ℝ) (y : K → RealFiltration G.Sub) (Y : (X.farBundle G.toBundle).Sub) : ℝ :=
  ∑ γ, pairing (X.farDepth V (DeRham.cell (Set.Ico u (u + η)) γ)) (indicator Y) ((X.farLimit G.toBundle).filtrationInLimit (y γ))

theorem isLUB_sections [law.Along X] {d : ℝ} {S : (Pt K → ℝ) → G.Sub} (h : IsCurve V Q d S) {ι : Type} (s : Finset ι)
    (u η a : ι → ℝ) (y : ι → K → RealFiltration G.Sub) {v ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 < σ) (room : σ * ρ < d)
    (each : ∀ j ∈ s, 0 < η j ∧ v + ρ ≤ u j ∧ 0 ≤ a j ∧ ∀ γ, y j γ ∈ Set.Icc (const (-a j)) (const 0))
    (apart : (s : Set ι).PairwiseDisjoint fun j => Set.Ico (u j) (u j + η j)) (admissible : ∑ j ∈ s, a j * η j < d) :
    IsLUB ((fun Y : (X.farBundle G.toBundle).Sub =>
        (d - σ * ρ) * val Y + Y.deg + ∑ j ∈ s, farWeight V X (u j) (η j) (y j) Y) '' {Y | Y.FinDeg})
      (d * val (G.tensor.left (S (intervalSheetOrder v ρ fun _ => σ)) ⊓
        s.inf fun j => DeRham.sections G.tensor S (Set.Ico (u j) (u j + η j)) (y j))) := by
  have inside {I : Set ℝ} {γ : K} {x} (ne : DeRham.cell I γ x ≠ 0) : x ∈ {x : Pt K | x.u ∈ I ∧ x.sheet = γ} :=
    Set.mem_of_indicator_ne_zero (f := (1 : Pt K → ℝ)) ne
  have m : DeRham.IsMarked (s ×ˢ (univ : Finset K)) (fun i => DeRham.cell (Set.Ico (u i.1) (u i.1 + η i.1)) i.2)
      (fun i => y i.1 i.2) fun i => a i.1 := by
    refine ⟨fun _ _ => isDivisor_cell .., fun i hi j hj ne x => ?_, fun i hi => (each _ (mem_product.1 hi).1).2.2.1,
      fun i hi => (each _ (mem_product.1 hi).1).2.2.2 _⟩
    by_contra! c
    exact ne (Prod.ext (apart.elim_set (mem_product.1 hi).1 (mem_product.1 hj).1 _ (inside c.1).1 (inside c.2).1)
      ((inside c.1).2.symm.trans (inside c.2).2))
  have key := DeRham.Dimension.val_eq (L := intervalSheetOrder v ρ fun _ => σ) m h.isWeakCurve G.tensor X (isDivisor_intervalSheetOrder fun _ => hσ.le)
    (fun i hi x => or_iff_not_imp_right.2 fun ne => by
      simp [intervalSheetOrder, ((each _ (mem_product.1 hi).1).2.1.trans (inside ne).1.1).not_gt])
    (le_of_eq_of_le ((sum_product ..).trans (sum_congr rfl fun j hj => by
      simp only [deg_cell (each j hj).1.le, sum_const, card_univ, nsmul_eq_mul]
      field_simp)) admissible.le)
  have degree : deg (intervalSheetOrder (K := K) v ρ fun _ => σ) = σ * ρ := mul_left_cancel₀ (a := (Fintype.card K : ℝ)) (by positivity) <| by
    rw [card_mul_deg_band hρ, sum_const, card_univ, nsmul_eq_mul]; ring
  have eq := DeRham.Dimension.deg_farLat (V := V) m X
  generalize DeRham.farLat (W := G.toBundle) X V (s ×ˢ (univ : Finset K)) _ _ = M at key eq
  simp only [sum_product] at eq
  rw [inf_product_left, degree] at key
  simp only [DeRham.sections, farWeight]
  rw [key]
  refine IsGreatest.isLUB ⟨⟨_, M.finDeg_step_harderNarasimhan (σ * ρ - d), ?_⟩, Set.forall_mem_image.2 fun Y hY => ?_⟩
  · rw [DeRham.Dimension.excess_eq, eq]; ring
  · linarith [DeRham.Dimension.le_excess M (σ * ρ - d) hY, eq Y]

end FontaineMazurTheory.Transfer
