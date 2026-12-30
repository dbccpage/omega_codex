import Gln.Results.AllFields.SplitGroups.Statement
import Gln.Results.AllFields.SplitGroups.AdelicQuotientTopology
import Gln.Results.AllFields.SplitGroups.HeckeCell
import Gln.Results.AllFields.SplitGroups.FreeActionBound
import Gln.Results.AllFields.SplitGroups.PlaneWave
import Gln.Results.AllFields.SplitGroups.CosetCount

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SectionsAndComplements.Close.SplitReductiveGroups
open ArthurParameters NumberField IsDedekindDomain MeasureTheory Matrix ArthurParameters.Spectrum ArthurParameters.Spectrum.Induce
open scoped AdeleRing NNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem spectrum (measures : Measures) : Spectrum := fun ι κ n _ _ _ _ _ C D G E _ _ v g unit => by
  classical
  obtain ⟨m, ne, _, _⟩ := measures ι κ n C D G E
  obtain ⟨ρ, one, iw, f, W, wave, left, val⟩ := exists_planeWave G C.standard v g
  have c := isCompact_integral G v
  have o := isOpen_integral G v
  have fin := finite_cosets _ c o
  have f1 : f 1 = 1 := by simpa [tr_zero] using val 0
  refine ⟨m, f, ‹_›, ‹_›, wave, exists_unit (π := G.place v) (m := m) fin f1 (fun x => W.conv_eq (isHecke_cosetSum fin x)) fun ℓ b p =>
    W.norm_le_of_parts p fun ℓ b p le μ => ?_⟩
  obtain ⟨ν, s, ⟨d, d'⟩, e, const⟩ := exists_part W left p μ (good := fun ν => (∀ i, 0 ≤ D.root i ⬝ᵥ ν) ∧ ∀ i, 0 ≤ D.root i ⬝ᵥ (ν + μ))
    fun s h => (exists_deep G C.standard v s h μ).imp fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have q : (0 : ℝ) < v.asIdeal.absNorm := Nat.cast_pos.2 (Nat.pos_of_ne_zero (absNorm_ne_zero v))
  have bound : ‖s‖ ^ 2 * (cellSet G C.standard v ν).ncard ≤ b ^ 2 * (cellSet G C.standard v (ν + μ)).ncard := by
    let _ : MeasurableSpace (G.points (v.adicCompletion E)) := borel _
    have : BorelSpace (G.points (v.adicCompletion E)) := ⟨rfl⟩
    have cont : Continuous fun p : G.points (v.adicCompletion E) × G.Space E => G.place v p.1 • p.2 :=
      Continuous.smul (M := G.points 𝔸[E]) (X := G.Space E) ((continuous_place G v).comp continuous_fst) continuous_snd
    exact card_bound (π := G.place v) (m := m) c o (unimodular G v) cont (place_smul_eq G v) ne p le
      (finite_cellSet G C.standard v _) (finite_cellSet G C.standard v _) const
  rw [card_cellSet G C.standard v ρ one d, card_cellSet G C.standard v ρ one d'] at bound
  simp only [dotProduct_add, Int.cast_add, mul_add, Finset.sum_add_distrib, Real.rpow_add q] at bound
  rw [e, val]
  exact norm_le_of_counts b.2 (Real.rpow_pos_of_pos q _) (Real.rpow_pos_of_pos q _) (by simp [unit]) bound

end SectionsAndComplements.Close.SplitReductiveGroups
