import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.MeanProduct
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.LabelOverlap

noncomputable section
namespace SteinbergForms.Definite.Far
open Filter MeasureTheory Function IsLattice Crossing ComplexConjugate
open scoped NNReal
variable [Datum] {a a' : GaussianFoundations.Ideles.Place F → ℂ} {φ ψ : (Full D)ˣ → ℂ} {e : LeafGroup → ℝ}

def overlap (φ ψ : (Full D)ˣ → ℂ) (h h' : (Full D)ˣ) (s t : Level) (u : LeafGroup) : ℝ :=
  (prob (NormOneGroup.of (B := D) FullAdeleRing)).real {x | x.1 * h ∈ peak φ s ∧ x.1 * (h' * (surjInv Full.isOpenQuotientMap_toGc.surjective u).1) ∈ peak ψ t}

theorem measurable_overlap (c : Continuous φ) (f : IsForm a ψ) (h h' s t) : Measurable (overlap φ ψ h h' s t) := by
  have := f.continuous
  have m : Measurable fun z : LeafGroup × NormOneGroup D FullAdeleRing => ψ (z.2 * (h' * (surjInv Full.isOpenQuotientMap_toGc.surjective z.1).1)) := Continuous.measurable <|
    (Full.isOpenQuotientMap_toGc.prodMap .id).continuous_comp_iff.1 (by simp only [comp_def, Prod.map, id, f.lift_eq]; fun_prop)
  exact (measurable_measure_prodMk_left ((measurableSet_peak (f := fun z : LeafGroup × NormOneGroup D FullAdeleRing => φ (z.2 * h)) (Continuous.measurable (by fun_prop)) s).inter (measurableSet_peak m t))).ennreal_toReal

set_option maxHeartbeats 600000 in
theorem dot_layer {r : ℕ} {c : ℝ≥0} (haar : volume.map Full.toGc = c • volume) (i : Integrable e) (cφ : Continuous φ) (f : IsForm a ψ)
    (dot : (Fin r → ℂ) →ₗ⋆[ℂ] (Fin r → ℂ) →ₗ[ℂ] ℂ) {v w : Level → Fin r → ℂ} {κ : ℂ} {B C C' h h'} (b : ∀ g, ‖φ g‖ ≤ B) (b' : ∀ g, ‖ψ g‖ ≤ B) {p : Level → Prop}
    (good : ∀ᶠ s in levels, p s) (bv : ∀ s, p s → ‖v s‖ ≤ C) (bw : ∀ s, p s → ‖w s‖ ≤ C')
    (eq : ∀ s t, p s → p t → dot (v s) (w t) = κ * (c * ∫ u, e u * overlap φ ψ h h' s t u : ℝ)) : dot (layer B v) (layer B w) = κ * corr φ (act e ψ) h h' := by
  have := f.continuous
  have meas : AEMeasurable Full.toGc := Full.isOpenQuotientMap_toGc.continuous.aemeasurable
  let F (z : NormOneGroup D FullAdeleRing × NormOneGroup D FullAdeleRing) := φ (z.2 * h)
  let H (z : NormOneGroup D FullAdeleRing × NormOneGroup D FullAdeleRing) := ψ (z.2 * (h' * z.1))
  have mF : Measurable F := Continuous.measurable (by fun_prop)
  have mH : Measurable H := Continuous.measurable (by fun_prop)
  replace i : Integrable e (volume.map Full.toGc) := haar ▸ i.smul_measure_nnreal
  have int : Integrable (fun z : NormOneGroup D FullAdeleRing × _ => κ * e (Full.toGc z.1)) (volume.prod (prob (NormOneGroup.of (B := D) FullAdeleRing))) := ((i.comp_aemeasurable meas).ofReal.const_mul κ).comp_fst _
  rw [Crossing.dot_layer dot _ int mF mH (fun _ => b _) (fun _ => b' _) good bv bw]
  · rw [integral_prod_symm]
    · simp only [corr, act, ← integral_const_mul, F, H, mul_assoc, mul_left_comm (conj _)]
    exact int.mul_bdd (c := B * B) ((Complex.continuous_conj.measurable.comp mF).mul mH).aestronglyMeasurable (.of_forall fun z => norm_mul_le_of_le (by simpa using b _) (b' _))
  · intro s t x y
    have m := (measurableSet_peak mF s).inter (measurableSet_peak mH t)
    have map := integral_map meas (i.1.mul (measurable_overlap cφ f h h' s t).aestronglyMeasurable)
    simp only [haar, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, Pi.mul_apply] at map
    rw [eq s t x y, map, ← integral_indicator m, integral_prod _ (int.indicator m), ← integral_complex_ofReal, ← integral_const_mul]
    congr with u
    exact .trans (by rw [Complex.real_smul, Complex.ofReal_mul, ← mul_assoc, mul_comm]; simp only [overlap, peak, Set.mem_ofPred_eq, f.lift_eq]; rfl)
      (integral_indicator_const (κ * e (Full.toGc u)) (measurable_prodMk_left (x := u) m)).symm
  · refine Continuous.congr (f := fun z => ∑ j, z.2 j * ∑ i, conj (z.1 i) * dot (Pi.single i 1) (Pi.single j 1)) (by fun_prop) fun z => ?_
    conv_rhs => rw [pi_eq_sum_univ' z.1, pi_eq_sum_univ' z.2]
    simp

open Cover.Points (Pos)
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {P : SplitPrime D ℓ} {b : ℂ}

theorem exists_turn (int : ∀ g : NormOneGroup D FullAdeleRing, e (Full.toGc g) ≠ 0 → P.full.glAt g ∈ integralGL ℚ_[ℓ]) {g} (ne : e g ≠ 0) :
    ∃ w, Full.toGc (adele P w) = g ∧ P.full.glAt (adele P w) ∈ integralGL ℚ_[ℓ] ∧ ∀ i j, ‖w.2.1 i j‖ ≤ 1 := by
  obtain ⟨w, rfl⟩ := Full.isOpenQuotientMap_toGc.surjective.comp (adele P).surjective g
  refine ⟨w, rfl, int _ ne, fun i j => ?_⟩
  have : P.full.glAt (adele P w⁻¹) ∈ integralGL ℚ_[ℓ] := by simpa using inv_mem (int _ ne)
  simpa only [Units.coeHom_apply, glAt_adele, Prod.snd_inv, inv_inv] using! this.1 j i

theorem overlap_eq (f : IsForm a ψ) (trace : HasTrace P b ψ) {w} (int : P.full.glAt (adele P w) ∈ integralGL ℚ_[ℓ]) (i j s t) :
    overlap φ ψ (offset P i) (offset P j) s t (Full.toGc (adele P w)) =
      (prob (NormOneGroup.of (B := D) FullAdeleRing)).real ((adele P).symm ⁻¹' (labels P φ i s ∩ (· * (w.1, 1)) ⁻¹' labels P ψ j t)) := by
  have one : P.full.glAt (adele P (w.1, 1)) = 1 := Units.ext (by rw [glAt_adele]; simp)
  have comm : Commute (adele P (w.1, 1)).1 (offset P j) := ((P.full.commute_gl (one ▸ .one_left _)).pow_right j).inv_right
  have near : adele P (1, w.2) = P.full.sl (Cover.Points.flip ((1, w.2) : Pos P)).2 := P.sl.injective (by
    simp only [adele, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply]; simp [Prod.ext_iff]; exact NormOneGroup.ext (away_gl P _).symm)
  have split : adele P w = adele P (w.1, 1) * adele P (1, w.2) := by rw [← map_mul]; simp
  rw [split, Subgroup.coe_mul, map_mul, one, one_mul, near] at int
  have eq (x) : ψ (x * (offset P j * adele P w)) = ψ (x * adele P (w.1, 1) * offset P j) := by
    rw [split, Subgroup.coe_mul, ← comm.left_comm, near, ← mul_assoc, ← mul_assoc]; exact trace.unramified _ (by simpa using int)
  unfold overlap; congr 1; ext x
  simp only [labels, peak, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, f.lift_eq, eq, map_mul, ContinuousMulEquiv.apply_symm_apply, Subgroup.coe_mul]

end SteinbergForms.Definite.Far
