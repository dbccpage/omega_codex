import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.FullAdeles
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Approximation.SL3AlmostSimple
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Lattice.HaarMeasure

namespace SteinbergRankThree

open NumberField GaussianFoundations.Ideles Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise NNReal

variable [Datum]

section
variable {A : Type*} [CommMonoid A] (χ : Addrˣ →* A) (l : ∀ h ∈ SteinbergRankThree.level 1, χ h = 1)
include l

private theorem of_finite (S : Finset (Place E)) {h : Addrˣ} (m : h ∈ G) (r : Addr.realUnit • h.1 = Addr.realUnit • 1)
    (k : ∀ v ∉ S, ∀ n, ‖Alg.coords (Addr.fin v n h.1 - 1)‖ ≤ 1 ∧ ‖Alg.coords (Addr.fin v n h⁻¹.1 - 1)‖ ≤ 1) : χ h = 1 := by
  induction S using Finset.cons_induction generalizing h with
  | empty =>
    have r' := congrArg (h⁻¹.1 * ·) r
    simp only [mul_smul_comm, h.inv_mul, mul_one] at r'
    refine l h ⟨⟨Addr.mem_finite.2 ?_, Addr.mem_multiples_iff_fin.2 fun v n => ?_⟩, Addr.mem_finite.2 ?_, Addr.mem_multiples_iff_fin.2 fun v n => ?_⟩
    · rw [smul_sub, r, sub_self]
    · simpa only [map_sub, map_one, Nat.cast_one, norm_one] using (k v (by simp) n).1
    · rw [smul_sub, r', sub_self]
    · simpa only [map_sub, map_one, Nat.cast_one, norm_one] using (k v (by simp) n).2
  | cons w S _ ih =>
    obtain rfl | n := eq_or_ne w lam
    · exact ih m r fun v s n => k v (by simp [s, n]) n
    let a := (Units.map (Addr.fin w n).toMonoidHom h)⁻¹
    have c : a ∈ commutator _ := inv_mem (Alg.mem_commutator ((Addr.reducedNorm_fin n _).trans (by rw [mem_G.1 m, map_one])))
    have := ih (h := Addr.unitAt w n a * h) (mul_mem (Haar.eq_one_of_commutator (unitReducedNorm₂.comp (Addr.unitAt w n)) c) m)
      (by rw [Units.val_mul, ← smul_mul_assoc, Addr.realUnit_smul_unitAt, smul_mul_assoc, one_mul, r]) fun v s n' => by
        simp only [mul_inv_rev, ← map_inv, Units.val_mul, map_mul]
        obtain rfl | e := eq_or_ne v w
        · rw [Addr.fin_unitAt, Addr.fin_unitAt, show a.1 * Addr.fin v n' h.1 = 1 from a.mul_inv, show Addr.fin v n' h⁻¹.1 * a⁻¹.1 = 1 from a.mul_inv]
          simp
        · rw [Addr.fin_unitAt_ne _ _ e, Addr.fin_unitAt_ne _ _ e, one_mul, mul_one]
          exact k v (by simp [s, e]) n'
    rwa [map_mul, show χ (Addr.unitAt w n a) = 1 from Haar.eq_one_of_commutator (χ.comp (Addr.unitAt w n)) c, one_mul] at this

theorem G.char_eq_one (g : G) : χ g = 1 := by
  classical
  have e : (χ.comp G.subtype).comp real = 1 := MonoidHom.pi_ext fun w m =>
    Haar.eq_one_of_commutator (((χ.comp G.subtype).comp real).comp (.mulSingle (fun _ => SL(3, ℝ)) w)) (SL3.commutator_eq_top.ge trivial)
  obtain ⟨m, g, r, rfl⟩ : ∃ m h, realPart h = 1 ∧ real m * h = g := ⟨realPart g, _, by simp, mul_inv_cancel_left ..⟩
  rw [Subgroup.coe_mul, map_mul, show χ (real m) = 1 from DFunLike.congr_fun e m, one_mul]
  have f := eventually_cofinite.1 ((Addr.eventually_integral (g.1.1 - 1)).and (Addr.eventually_integral (g.1⁻¹.1 - 1)))
  refine of_finite χ l f.toFinset g.2 ?_ fun v s n => ?_
  · rw [← sub_eq_zero, ← smul_sub, ← Addr.mem_finite, ← realMat_eq_zero, map_sub, map_one, sub_eq_zero]
    exact funext fun w => congrArg Subtype.val (congrFun r w)
  · have := not_not.1 (f.mem_toFinset.not.1 s)
    simpa only [map_sub, map_one] using And.intro (this.1 n) (this.2 n)

theorem char_central_unitReducedNorm₂ (h : Addrˣ) : χ (central (unitReducedNorm₂ h)) = χ h ^ 3 := by
  have e : unitReducedNorm₂ (central (unitReducedNorm₂ h)) = unitReducedNorm₂ h ^ 3 := Units.ext (by simp)
  rw [← mul_inv_cancel_left (h ^ 3) (central _), map_mul, G.char_eq_one χ l ⟨_ * _, show unitReducedNorm₂ _ = 1 by simp [e]⟩, mul_one, map_pow]

end

theorem Addr.volume_smul (z : Scalˣ) (s : Set Addr) : volume ((z.1 • ·) '' s) = .ofReal (inorm (Away.idele z) ^ 9) * volume s := by
  let e : Addr × (Fin 9 → ℚ_[ℓ]) ≃+ (Fin 9 → Adele E) :=
    (((AddEquiv.refl _).prodCongr coordsL.symm.toAddEquiv).trans Full.equiv.symm.toAddEquiv).trans Alg.coords.toAddEquiv
  let t : Addr × (Fin 9 → ℚ_[ℓ]) ≃ₜ (Fin 9 → Adele E) :=
    (((Homeomorph.refl _).prodCongr coordsL.symm.toHomeomorph).trans Full.homeomorph.symm).trans Alg.coords.toHomeomorph
  have k (x m i) : t (x, m) i = scalEquiv.symm (Alg.coords x i, m i) :=
    (Full.coords_symm (x, coordsL.symm m) i).trans (by simp only [coordsL.apply_symm_apply])
  have d : distribHaarChar (Fin 9 → Adele E) (Away.idele z) = (inorm (Away.idele z) ^ 9).toNNReal := by
    refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := .pi fun _ => volume) (s := Set.univ.pi fun _ => domain E) (by simp) (by simp) ?_
    rw [Set.smul_set_univ_pi, ← ENNReal.ofReal, ENNReal.ofReal_pow (inorm_pos _).le]
    simp [GaussianFoundations.Ideles.volume_smul]
  let _ : MeasurableSpace (Fin 9 → ℚ_[ℓ]) := borel _
  have : BorelSpace (Fin 9 → ℚ_[ℓ]) := ⟨rfl⟩
  let ν : Measure (Fin 9 → ℚ_[ℓ]) := .addHaar
  have : ((volume.prod ν).map t).IsAddHaarMeasure := e.isAddHaarMeasure_map _ t.continuous t.symm.continuous
  refine Haar.cancel ν fun C => ?_
  have := distribHaarChar_mul ((volume.prod ν).map t) (Away.idele z) (t '' s ×ˢ C)
  have i : Away.idele z • t '' s ×ˢ C = t '' ((z.1 • ·) '' s) ×ˢ (id '' C) := by
    rw [← Set.prodMap_image_prod, ← Set.image_smul, Set.image_image, Set.image_image]
    refine Set.image_congr fun ⟨x, m⟩ _ => funext fun i => ?_
    rw [Prod.map_apply, Pi.smul_apply, k, k, ← Full.ideles_symm_one, Units.smul_def, Full.val_ideles_symm, smul_eq_mul, ← map_mul]
    simp
  simp only [d, i, t.measurableEmbedding.map_apply, t.preimage_image, Measure.prod_prod, Set.image_id, ← mul_assoc] at this
  exact this.symm

end SteinbergRankThree
