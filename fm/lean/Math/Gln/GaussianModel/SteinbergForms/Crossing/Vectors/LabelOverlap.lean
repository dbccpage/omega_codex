import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.LevelSets

noncomputable section
namespace SteinbergForms
open Filter MeasureTheory Function IsLattice

theorem IsLattice.prob_preimage {Λ X X' : Type*} [Group Λ] [Countable Λ] [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasureSpace X] [BorelSpace X] [T2Space X]
    [SecondCountableTopology X] [(volume : Measure X).IsHaarMeasure] [Group X'] [TopologicalSpace X'] [IsTopologicalGroup X'] [MeasureSpace X'] [BorelSpace X'] [T2Space X']
    [SecondCountableTopology X'] [LocallyCompactSpace X'] [(volume : Measure X').IsHaarMeasure] {d : Λ →* X} {d' : Λ →* X'} [IsLattice d] [IsLattice d'] (f : X ≃ₜ* X')
    (e : ∀ γ, f (d γ) = d' γ) {s} (m : MeasurableSet s) (p : Periodic d' (· ∈ s)) : prob d (f ⁻¹' s) = prob d' s := by
  obtain ⟨c, h⟩ : ∃ c, ∀ s, MeasurableSet s → Periodic d' (· ∈ s) → prob d (f ⁻¹' s) = c * volume (s ∩ domain d') := by
    have : (volume.map f).IsHaarMeasure := f.isHaarMeasure_map _
    refine ⟨(volume (domain d))⁻¹ * (volume.map f).haarScalarFactor volume, fun s m p => ?_⟩
    obtain ⟨k, -, one⟩ : MeasurableSet (domain d') ∧ _ ∧ ∀ x, ∃! γ, d' γ * x ∈ domain d' := (exists_domain d').choose_spec
    have meas : Measurable f := f.continuous.measurable
    rw [mul_assoc, ← Measure.coe_nnreal_smul_apply, ← Measure.isMulLeftInvariant_eq_smul, Measure.map_apply meas (m.inter k), ← lintegral_indicator_one (meas (m.inter k)),
      ← lintegral_tsum d (measurable_one.indicator (meas (m.inter k))), ← lintegral_indicator_one (meas m)]
    congr; funext x
    obtain ⟨γ, mem, only⟩ := one (f x)
    rw [tsum_eq_single γ fun δ ne => Set.indicator_of_notMem (fun h => ne (only δ (by simpa [e] using h.2))) _]
    classical simp [Set.indicator_apply, e, mem, show _ = _ from p γ (f x)]
  rw [h s m p, ENNReal.eq_inv_of_mul_eq_one_left (a := c) (b := volume (domain d')) (by simpa using (h .univ .univ fun _ _ => rfl).symm)]; simp [prob, m]

namespace Crossing
open Cover.Points (Pos OfLabels leafLattice haar)
open SteinbergRankThree.Datum (ℓ)

variable [Datum] [SteinbergRankThree.Datum] {P : SplitPrime D ℓ} {a : GaussianFoundations.Ideles.Place F → ℂ} {b : ℂ} {φ : (Full D)ˣ → ℂ} {N : ℕ} {A : Set (Pos P)} {J : Finset ℕ}

theorem haar_eq (m : MeasurableSet A) (i : OfLabels (leafLattice P) J (· ∈ A)) (w) :
    haar P ((· * w) ⁻¹' A) = prob (NormOneGroup.of (B := D) FullAdeleRing) ((adele P).symm ⁻¹' A) := by
  have meas : Measurable (Cover.Points.flip : Pos P → Pos P) := (map_continuous _).measurable
  have p : Periodic P.diag (· ∈ Cover.Points.flip ⁻¹' A) := fun γ x => by simpa only [Set.mem_preimage, map_mul] using! i.left ⟨γ, rfl⟩ _
  refine .trans ?_ (prob_preimage P.sl (by simp) (meas m) p).symm
  rw [haar, Measure.map_apply meas (measurable_mul_const w m), ← measureReal_eq_measureReal_iff, ← integral_indicator_one (meas m),
    ← integral_indicator_one (meas (measurable_mul_const w m))]
  classical
  refine .trans ?_ (Periodic.integral_mul_right (d := P.diag) (fun γ x => by simp only [Set.indicator_apply, show _ = _ from p γ x]; rfl) (Cover.Points.flip w))
  simp only [Set.indicator_apply, Set.mem_preimage, map_mul, Cover.Points.flip_flip]; rfl

theorem IsForm.lift_eq (f : IsForm a φ) (g h) (x : NormOneGroup D FullAdeleRing) : φ (g * (h * (surjInv Full.isOpenQuotientMap_toGc.surjective (Full.toGc x)).1)) = φ (g * (h * x)) := by
  simpa [mul_assoc] using f.unseen (x := x⁻¹ * surjInv Full.isOpenQuotientMap_toGc.surjective (Full.toGc x)) (by simp [surjInv_eq]) (g * (h * x))

theorem IsForm.measurable_overlap (f : IsForm a φ) (h h' s t) : Measurable (overlap φ h h' s t) := by
  have := f.continuous
  have m : Measurable fun z : LeafGroup × NormOneGroup D FullAdeleRing => φ (z.2 * (h' * (surjInv Full.isOpenQuotientMap_toGc.surjective z.1).1)) := Continuous.measurable <|
    (Full.isOpenQuotientMap_toGc.prodMap .id).continuous_comp_iff.1 (by simp only [comp_def, Prod.map, id, f.lift_eq]; fun_prop)
  exact (measurable_measure_prodMk_left ((measurableSet_peak (f := fun z : LeafGroup × NormOneGroup D FullAdeleRing => φ (z.2 * h)) (Continuous.measurable (by fun_prop)) s).inter (measurableSet_peak m t))).ennreal_toReal

theorem glAt_adele (w : Pos P) : (P.full.glAt (adele P w)).1 = w.2⁻¹.1.transpose := by
  rw [← Cover.Points.flip_snd]; exact congr(($((P.sl_apply _).symm.trans (P.sl.apply_symm_apply (Cover.Points.flip w)))).2.1)

theorem Smoothing.exists_turn (e : Smoothing N φ) (int : P.full.Integral) {g} (ne : e.e g ≠ 0) :
    ∃ w, Full.toGc (adele P w) = g ∧ P.full.glAt (adele P w) ∈ integralGL ℚ_[ℓ] ∧ ∀ i j, ‖w.2.1 i j‖ ≤ 1 := by
  obtain ⟨k, m, r, rfl⟩ := e.support ne
  obtain ⟨w, eq⟩ := (adele P).surjective (k * NormOneGroup.real D ∅ r)
  have one : P.full.glAt (NormOneGroup.real D ∅ r) = 1 := Units.ext ((((P.isAt_split _).mat_eq_iff (y := 1)).2 (by rw [G.fin_real, map_one])).trans (map_one _))
  have le {x} (h : x - 1 ∈ Adelic.lattice D ∅ N) : P.full.mat x ∈ integralMat _ := fun i j => by
    have := (int.norm_mat_le h.2 i j).trans (IsUltrametricDist.norm_natCast_le_one ..)
    rw [← sub_add_cancel x 1, map_add, map_one]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le this (by rw [Matrix.one_apply]; split <;> simp))
  have mem : P.full.glAt (adele P w) ∈ integralGL ℚ_[ℓ] := by rw [eq, Subgroup.coe_mul, map_mul, one, mul_one]; exact ⟨le m.1, le m.2⟩
  refine ⟨w, by rw [eq], mem, fun i j => ?_⟩
  have : P.full.glAt (adele P w⁻¹) ∈ integralGL ℚ_[ℓ] := by simpa using inv_mem mem
  simpa only [Units.coeHom_apply, glAt_adele, Prod.snd_inv, inv_inv] using! this.1 j i

theorem IsForm.overlap_eq (f : IsForm a φ) (trace : HasTrace P b φ) {w} (int : P.full.glAt (adele P w) ∈ integralGL ℚ_[ℓ]) (i j s t) :
    overlap φ (offset P i) (offset P j) s t (Full.toGc (adele P w)) =
      (prob (NormOneGroup.of (B := D) FullAdeleRing)).real ((adele P).symm ⁻¹' (labels P φ i s ∩ (· * (w.1, 1)) ⁻¹' labels P φ j t)) := by
  have one : P.full.glAt (adele P (w.1, 1)) = 1 := Units.ext (by rw [glAt_adele]; simp)
  have comm : Commute (adele P (w.1, 1)).1 (offset P j) := ((P.full.commute_gl (one ▸ .one_left _)).pow_right j).inv_right
  have near : adele P (1, w.2) = P.full.sl (Cover.Points.flip ((1, w.2) : Pos P)).2 := P.sl.injective (by
    simp only [adele, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply]; simp [Prod.ext_iff]; exact NormOneGroup.ext (away_gl P _).symm)
  have split : adele P w = adele P (w.1, 1) * adele P (1, w.2) := by rw [← map_mul]; simp
  rw [split, Subgroup.coe_mul, map_mul, one, one_mul, near] at int
  have eq (x) : φ (x * (offset P j * adele P w)) = φ (x * adele P (w.1, 1) * offset P j) := by
    rw [split, Subgroup.coe_mul, ← comm.left_comm, near, ← mul_assoc, ← mul_assoc]; exact trace.unramified _ (by simpa using int)
  unfold overlap; congr 1; ext x
  simp only [labels, peak, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, f.lift_eq, eq, map_mul, ContinuousMulEquiv.apply_symm_apply, Subgroup.coe_mul]

end Crossing
end SteinbergForms
