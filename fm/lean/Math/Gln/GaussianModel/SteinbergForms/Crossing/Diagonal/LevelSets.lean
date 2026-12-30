import Gln.GaussianModel.SteinbergForms.Crossing.GramMatrix
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.LevelSetApproximation
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.FilledFibreCovering
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.AutomorphicTwins

noncomputable section
namespace SteinbergForms.Crossing
open Filter Topology MeasureTheory Function Matrix GaussianFoundations.Ideles
open Cover.Points (Pos Twin IsAdele OfLabels leafLattice haar levi)
open RamanujanBound.Statement (heckeMatrix)

theorem eventually_frontier {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ] {f : X → ℂ} (c : Continuous f) :
    ∀ᶠ s in levels, μ (frontier (peak f s)) = 0 := eventually_levels.2 fun k =>
  have m : Continuous fun x => (Complex.I ^ k.1 * f x).re := by fun_prop
  mem_cocountable.2 <| (Measure.countable_meas_level_set_pos (μ := μ) m.measurable).mono fun _ h =>
    (pos_iff_ne_zero.2 h).trans_le (measure_mono fun _ x => (frontier_lt_subset_eq continuous_const m x).symm)

variable [Datum] [SteinbergRankThree.Datum] (P : SplitPrime D SteinbergRankThree.Datum.ℓ) {a : Place F → ℂ} {b : ℂ} {φ : (Full D)ˣ → ℂ} {j : ℕ} {s : Level}

def adele : Pos P ≃ₜ* NormOneGroup D FullAdeleRing := Cover.Points.flip.trans P.sl.symm

def labels (φ : (Full D)ˣ → ℂ) (j : ℕ) (s : Level) : Set (Pos P) := peak (fun w => φ (adele P w * offset P j)) s

theorem IsForm.eventually_null (f : IsForm a φ) : ∀ᶠ s in levels, ∀ j, haar P (frontier (labels P φ j s)) = 0 :=
  have : CountableInterFilter levels := inferInstanceAs (CountableInterFilter (comap ..))
  have := f.continuous
  eventually_countable_forall.2 fun _ => eventually_frontier _ (by fun_prop)

theorem glAt_offset (j) : (P.full.glAt (offset P j)).1 = diagonal (Cover.Points.step j) := by
  rw [offset, map_inv, map_pow, Split.glAt_gl]
  refine Units.inv_eq_of_mul_eq_one_left ?_
  have : (step SteinbergRankThree.Datum.ℓ).1 = diagonal fun i => if i = 0 then (SteinbergRankThree.Datum.ℓ : ℚ_[SteinbergRankThree.Datum.ℓ]) else 1 := by
    ext i k; by_cases h : i = 0 <;> simp [step, heckeMatrix, diagonal_apply, h]
  rw [Units.val_pow_eq_pow_val, this, diagonal_pow, diagonal_mul_diagonal, ← diagonal_one]
  congr with i
  by_cases h : i = 0 <;> simp [Cover.Points.step, h, NeZero.ne]

@[simp] theorem away_gl (k) : Alg.map (FullAdeleRing.away {P.place}) (P.full.gl k).1 = 1 := by
  obtain ⟨x, z, e⟩ := P.removed.exists_full 0 fun _ => k.1 - 1
  rw [Split.val_gl, ← show P.full.mat x = _ from e (), Split.single_mat, Algebra.smul_def]; simp [z]

theorem exists_central (b : ℚ_[SteinbergRankThree.Datum.ℓ]ˣ) : ∃ z, P.full.gl (b.map (algebraMap _ (Mat ℚ_[SteinbergRankThree.Datum.ℓ])).toMonoidHom) = central z := by
  refine ⟨unitReducedNorm (P.full.gl (heckeMatrix b 1)), Units.ext (P.removed.full_ext ?_ fun _ => show P.full.mat _ = P.full.mat _ from ?_)⟩
  · simp [central, ← reducedNorm_map₃]
  simp [central, Split.mat_algebraMap, ← Split.det_mat, val_heckeMatrix]

variable {P}

theorem IsForm.ofLabels (f : IsForm a φ) (t : HasTrace P b φ) {J} (m : j ∈ J) : OfLabels (leafLattice P) J (· ∈ labels P φ j s) := by
  rintro _ ⟨γ, rfl⟩ k h w
  have x : adele P (Cover.Points.flip.toMonoidHom.comp P.diag γ) = NormOneGroup.of _ γ := P.sl.injective (by simp [adele, -SplitPrime.sl_apply]; exact (Cover.Points.flip_flip _).trans (by simp))
  have y : adele P (1, k) = P.full.sl (Cover.Points.flip ((1, k) : Pos P)).2 := P.sl.injective (by
    simp only [adele, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply]; simp [Prod.ext_iff]; exact NormOneGroup.ext (away_gl P _).symm)
  have int {k} (h : k ∈ Cover.Points.keeps n J) (i l) : ‖((P.full.glAt (offset P j))⁻¹.1 * k.1ᵀ * (P.full.glAt (offset P j)).1) i l‖ ≤ 1 := by
    rw [Units.inv_eq_of_mul_eq_one_left (a := diagonal (Cover.Points.step j)⁻¹) (by rw [glAt_offset]; simp), glAt_offset, mul_diagonal, diagonal_mul, mul_assoc,
      norm_mul, Pi.inv_apply, norm_inv, mul_comm (k.1ᵀ i l)]
    exact inv_mul_le_one_of_le₀ (h j m l i) (norm_nonneg _)
  simp only [labels, peak, Set.mem_ofPred_eq, map_mul, x, y, Subgroup.coe_mul, mul_assoc, Split.val_sl]
  rw [gl_mul_eq]; simp only [← mul_assoc _ _ (P.full.gl _)]
  rw [t.unramified]
  · simp [f.left]
  exact ⟨by simpa only [Units.val_mul, ← Cover.Points.flip_snd ((1, k) : Pos P)] using! int h.2, by
    refine Submonoid.mem_inv.2 ?_
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc, ← map_inv Matrix.SpecialLinearGroup.toGL, ← Prod.snd_inv, ← map_inv Cover.Points.flip]
    simpa only [Submonoid.mem_comap, Units.coeHom_apply, Units.val_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Cover.Points.flip_snd, Prod.snd_inv, inv_inv] using! int h.1⟩

theorem IsForm.twin (f : IsForm a φ) (t : HasTrace P b φ) (z w) (h : Twin P z w) : Cover.Points.flip w ∈ labels P φ j s → Cover.Points.flip z ∈ labels P φ j s := by
  have x (z) : IsAdele (adele P (Cover.Points.flip z)).1 z := by
    obtain ⟨x, rfl⟩ := P.sl.surjective z
    rw [show adele P _ = x by simp [adele, -SplitPrime.sl_apply], P.sl_apply]; exact ⟨x.2, rfl, Units.ext rfl⟩
  simp only [labels, peak, Set.mem_ofPred_eq]
  rw [h.apply_eq (x z) (x w) f.fixed f.unsigned f.left (fun g k a b e q => ?_) (glAt_offset P j)]; exact id
  have nb : b ≠ 0 := by rintro rfl; exact GeneralLinearGroup.det_ne_zero k (by simp [q, levi, Fin.prod_univ_succ, show a = 0 by simpa using e])
  have na : a ≠ 0 := by rwa [← norm_ne_zero_iff, e, norm_ne_zero_iff]
  obtain ⟨z, c⟩ := exists_central P (.mk0 b nb)⁻¹
  have int {r : ℚ_[SteinbergRankThree.Datum.ℓ]} (h : ‖r‖ = 1) : levi r 1 ∈ integralMat _ := fun i l => by
    rw [levi, diagonal_apply]; split; exacts [by cases i using Fin.cases <;> simp [h], by simp]
  have v : (k * (Units.mk0 b nb)⁻¹.map (algebraMap _ (Mat ℚ_[SteinbergRankThree.Datum.ℓ])).toMonoidHom).1 = levi (a / b) 1 := by
    simp [q, levi, algebraMap_eq_diagonal, Fin.forall_fin_succ, nb, div_eq_mul_inv, -map_inv]
  rw [← f.fixed.central z, show central z * (g * _) = g * P.full.gl k * central z from Units.ext (Algebra.commutes ..), ← c, mul_assoc, ← map_mul]
  refine t.unramified _ ⟨(congrArg (· ∈ integralMat _) v).mpr (int (by simp [e, nb])), ?_⟩
  exact (congrArg (· ∈ integralMat _) (Units.inv_eq_of_mul_eq_one_left (a := levi (b / a) 1) (by rw [v]; simp [levi, funext_iff, Fin.forall_fin_succ, na, nb]))).mpr
    (int (by simp [e, nb]))

end SteinbergForms.Crossing
