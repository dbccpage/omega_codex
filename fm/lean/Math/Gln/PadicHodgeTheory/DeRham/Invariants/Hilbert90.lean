import Gln.PadicHodgeTheory.DeRham.Tilt.CyclotomicGaloisGroup
import Gln.PadicHodgeTheory.DeRham.RobbaRings.Action
import Gln.PadicHodgeTheory.DeRham.TateSen.Matrices
import Gln.PadicHodgeTheory.DeRham.Invariants.UnitsAndDeterminants

noncomputable section

namespace DeRhamLocal

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {d : Type} [Fintype d] [DecidableEq d]

def repIn (A : Type) [CommRing A] [Algebra ℚ_[p] A] (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) (g : PadicAbsoluteGaloisGroup₃ p) : Matrix d d A :=
  (ρ g).map fun c => algebraMap ℚ_[p] A c

def star (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) (g : PadicAbsoluteGaloisGroup₃ p) (Y : Matrix d d (ExtendedRobbaInterval p)) : Matrix d d (ExtendedRobbaInterval p) :=
  Y.map (g • ·) * repIn (ExtendedRobbaInterval p) ρ g⁻¹

variable {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}

namespace HilbertAux

theorem repIn_eq (g : PadicAbsoluteGaloisGroup₃ p) : repIn (ExtendedRobbaInterval p) ρ g = ((ainfToRobbaInterval p).comp (zW p)).mapMatrix (ρ g) := by
  ext i j : 2
  exact (jI_zW_eq_algebraMap _).symm

theorem map_smul_eq (g : PadicAbsoluteGaloisGroup₃ p) (Y : Matrix d d (ExtendedRobbaInterval p)) :
    Y.map (g • ·) = (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (ExtendedRobbaInterval p) g).mapMatrix Y := rfl

theorem map_smul_mul (g : PadicAbsoluteGaloisGroup₃ p) (Z Y : Matrix d d (ExtendedRobbaInterval p)) :
    (Z * Y).map (g • ·) = Z.map (g • ·) * Y.map (g • ·) := by
  rw [map_smul_eq, map_mul]
  rfl

theorem map_repIn (g g' : PadicAbsoluteGaloisGroup₃ p) : (repIn (ExtendedRobbaInterval p) ρ g').map (g • ·) = repIn (ExtendedRobbaInterval p) ρ g' := by
  ext i j : 2
  exact (robbaIntervalMap (.gal g)).commutes _

theorem norm_star_le (g : PadicAbsoluteGaloisGroup₃ p) (Y : Matrix d d (ExtendedRobbaInterval p)) : ‖star ρ g Y‖ ≤ ‖Y‖ := by
  have h₁ : ‖Y.map (g • ·)‖ ≤ ‖Y‖ := (mat_norm_le_iff (norm_nonneg _)).2 fun i j =>
    (norm_robbaIntervalMap (.gal g) (Y i j)).trans_le (mat_norm_entry_le Y i j)
  have h₂ : ‖repIn (ExtendedRobbaInterval p) ρ g⁻¹‖ ≤ 1 := (mat_norm_le_iff zero_le_one).2 fun i j => by
    rw [repIn_eq]
    exact norm_toInterval_le_one _
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h₂).trans h₁)

theorem star_smul (g : PadicAbsoluteGaloisGroup₃ p) (b : ExtendedRobbaInterval p) (Y : Matrix d d (ExtendedRobbaInterval p)) : star ρ g (b • Y) = (g • b) • star ρ g Y := by
  rw [star, star, ← Matrix.smul_mul]
  congr 1
  ext i j : 2
  exact smul_mul' g b (Y i j)

theorem continuous_entry (cont : Continuous ρ) (i j : d) : Continuous fun g => ρ g i j :=
  Continuous.matrix_elem cont i j

end HilbertAux

open HilbertAux

theorem star_one' (Y : Matrix d d (ExtendedRobbaInterval p)) : star ρ 1 Y = Y := by
  rw [star, repIn_eq, inv_one, map_one, map_one, mul_one]
  ext i j : 2
  exact one_smul (PadicAbsoluteGaloisGroup₃ p) (Y i j)
theorem star_mul' (g g' : PadicAbsoluteGaloisGroup₃ p) (Y : Matrix d d (ExtendedRobbaInterval p)) : star ρ (g * g') Y = star ρ g (star ρ g' Y) := by
  rw [star, star, star, map_smul_mul, map_repIn, mul_assoc, repIn_eq, repIn_eq, repIn_eq, mul_inv_rev, map_mul,
    map_mul]
  congr 1
  ext i j : 2
  exact mul_smul g g' (Y i j)
theorem star_mul_left (g : PadicAbsoluteGaloisGroup₃ p) (Z Y : Matrix d d (ExtendedRobbaInterval p)) : star ρ g (Z * Y) = Z.map (g • ·) * star ρ g Y := by
  rw [star, star, map_smul_mul, mul_assoc]
theorem norm_star (g : PadicAbsoluteGaloisGroup₃ p) (Y : Matrix d d (ExtendedRobbaInterval p)) : ‖star ρ g Y‖ = ‖Y‖ := by
  refine (norm_star_le g Y).antisymm ?_
  have := norm_star_le (ρ := ρ) g⁻¹ (star ρ g Y)
  rwa [← star_mul', inv_mul_cancel, star_one'] at this
theorem continuous_star (cont : Continuous ρ) (Y : Matrix d d (ExtendedRobbaInterval p)) : Continuous fun g => star ρ g Y := by
  refine continuous_matrix fun i j => ?_
  simp only [star, Matrix.mul_apply]
  refine continuous_finsetSum _ fun k _ => (continuous_orbit_robbaInterval (Y i k)).mul ?_
  exact (continuous_algebraMap ℚ_[p] (ExtendedRobbaInterval p)).comp
    (continuous_subtype_val.comp ((continuous_entry cont k j).comp continuous_inv))
theorem Level.exists_trace_one (l : Level p) {c : ℝ} (lt : 1 < c) : ∃ (a : Flat p) (v : ExtendedRobbaInterval p),
    (∀ u ∈ l.J, u • a = a) ∧ ‖v‖ ≤ c ∧
    (∑ᶠ h : (chi p).ker ⧸ l.J, ainfToRobbaInterval p (WittVector.teichmuller p (h.out • a))) * v = 1 := trace_one l lt
theorem exists_basis_mod (cont : Continuous ρ) {c : ℝ} (lt : c < 1) : ∃ P : Matrix d d (Flat p), c < nrm P.det ∧
    ∀ h ∈ (chi p).ker, P.map (h • ·) *
      (ρ h⁻¹).map ((ZMod.castHom (dvd_refl p) (Flat p)).comp PadicInt.toZMod) = P :=
  basis_mod (continuous_entry cont) lt

namespace HilbertAux

variable (ρ) in
@[reducible] def starAction : DistribMulAction (chi p).ker (Matrix d d (ExtendedRobbaInterval p)) where
  smul h Y := star ρ h Y
  one_smul Y := star_one' (ρ := ρ) Y
  mul_smul g g' Y := star_mul' (ρ := ρ) (g : PadicAbsoluteGaloisGroup₃ p) (g' : PadicAbsoluteGaloisGroup₃ p) Y
  smul_zero g := by
    change star ρ g 0 = 0
    rw [star, map_smul_eq, map_zero, zero_mul]
  smul_add g Y Z := by
    change star ρ g (Y + Z) = star ρ g Y + star ρ g Z
    rw [star, map_smul_eq, map_add, add_mul]
    rfl

theorem exists_average (cont : Continuous ρ) {c : ℝ} (lt : 1 < c) (w : Matrix d d (ExtendedRobbaInterval p)) (η : ℝ) (pos : 0 < η) :
    ∃ (J : Subgroup (chi p).ker) (_ : J.FiniteIndex) (m : Matrix d d (ExtendedRobbaInterval p) →+ Matrix d d (ExtendedRobbaInterval p)),
      (∀ u ∈ J, ‖star ρ u w - w‖ ≤ η) ∧ (∀ x, ‖m x‖ ≤ c * ‖x‖) ∧
      (∀ u ∈ J, ∀ x, star ρ u (m x) = m (star ρ u x)) ∧
      ∀ x, ∑ᶠ h : (chi p).ker ⧸ J, star ρ h.out (m (star ρ (h.out⁻¹ : (chi p).ker) x)) = x := by
  have hU : {g : PadicAbsoluteGaloisGroup₃ p | ‖star ρ g w - w‖ < η} ∈ 𝓝 (1 : PadicAbsoluteGaloisGroup₃ p) :=
    (isOpen_lt ((continuous_star cont w).sub continuous_const).norm continuous_const).mem_nhds (by
      simpa [star_one'] using pos)
  obtain ⟨l, hl, -⟩ := exists_level hU ∅ (by simp)
  obtain ⟨a, v, fix, nv, hv⟩ := l.exists_trace_one lt
  have := l.finiteIndex
  let : Fintype ((chi p).ker ⧸ l.J) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at hv
  have vfix : ∀ h : (chi p).ker, (h : PadicAbsoluteGaloisGroup₃ p) • v = v := by
    intro h
    have e := congrArg ((h : PadicAbsoluteGaloisGroup₃ p) • ·) hv
    have s := sum_out_mul (J := l.J) (fun g => ainfToRobbaInterval p (WittVector.teichmuller p (g • a)))
      (fun g u hu => by rw [mul_smul, fix u hu]) h
    simp only [smul_mul', smul_one, Finset.smul_sum, smul_toInterval_teichmuller₂] at e
    simp only [mul_smul] at s
    exact left_inv_eq_right_inv ((mul_comm _ _).trans (s ▸ e)) hv
  have bs : ∀ h : (chi p).ker, (h : PadicAbsoluteGaloisGroup₃ p) • (ainfToRobbaInterval p (WittVector.teichmuller p a) * v) =
      ainfToRobbaInterval p (WittVector.teichmuller p (h • a)) * v := fun h => by
    rw [smul_mul', smul_toInterval_teichmuller₂, vfix]
    rfl
  refine ⟨l.J, l.finiteIndex, DistribSMul.toAddMonoidHom _ (ainfToRobbaInterval p (WittVector.teichmuller p a) * v),
    fun u hu => (hl u hu).le, fun x => ?_, fun u hu x => ?_, fun x => ?_⟩
  · refine (mat_norm_le_iff (by positivity)).2 fun i j => (norm_mul_le _ (x i j)).trans ?_
    refine mul_le_mul ((norm_mul_le _ _).trans ?_) (mat_norm_entry_le x i j) (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_toInterval_le_one _)).trans nv
  · rw [DistribSMul.toAddMonoidHom_apply, DistribSMul.toAddMonoidHom_apply, star_smul, bs, fix u hu]
  · simp only [finsum_eq_sum_of_fintype, DistribSMul.toAddMonoidHom_apply, star_smul, bs, ← star_mul',
      Subgroup.coe_inv, mul_inv_cancel, star_one']
    rw [← Finset.sum_smul, ← Finset.sum_mul, hv, one_smul]

end HilbertAux

theorem exists_invariant_basis (cont : Continuous ρ) :
    ∃ Y Q : Matrix d d (ExtendedRobbaInterval p), Q * Y = 1 ∧ ∀ h ∈ (chi p).ker, star ρ h Y = Y := by
  have qpos := q_pos (p := p)
  have qle := q_le (p := p)
  have pos : 0 < 3 / 2 * 𝐪 := by positivity
  have lt : 3 / 2 * 𝐪 < 1 := by linarith
  obtain ⟨c, hc, hpow⟩ := exists_lt_pow (p := p) pos.le lt
  obtain ⟨P, hdet, hP⟩ := exists_basis_mod cont hc
  let Z : Matrix d d (Ainf p) := P.map (WittVector.teichmuller p)
  have cZ : (WittVector.constantCoeff).mapMatrix Z = P := by
    ext i j : 2
    exact constantCoeff_teichmuller _
  have near : ∀ h : (chi p).ker, ‖star ρ h ((ainfToRobbaInterval p).mapMatrix Z) - (ainfToRobbaInterval p).mapMatrix Z‖ ≤ 𝐪 := by
    intro h
    refine (mat_norm_le_iff qpos.le).2 fun i j => ?_
    have e := congrFun (congrFun (hP h h.2) i) j
    simp only [Matrix.mul_apply, Matrix.map_apply] at e
    simp only [star, repIn_eq, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, RingHom.mapMatrix_apply, Z,
      smul_toInterval_teichmuller₂, RingHom.comp_apply (ainfToRobbaInterval p), ← map_mul (ainfToRobbaInterval p), ← map_sum (ainfToRobbaInterval p), ← map_sub (ainfToRobbaInterval p)]
    refine norm_toInterval_le_of_constantCoeff_eq_zero ?_
    simp only [map_sub, map_sum, map_mul, constantCoeff_teichmuller, constantCoeff_padicIntToAinf, e, sub_self]
  obtain ⟨Y, fix, hY⟩ := @exists_fixed_near (chi p).ker (Matrix d d (ExtendedRobbaInterval p)) _ _ _ matComplete (starAction ρ)
    (fun h w => norm_star_le (ρ := ρ) (h : PadicAbsoluteGaloisGroup₃ p) w) (3 / 2) (by norm_num) (exists_average cont (by norm_num)) _ _ qpos near
  have n₀ : ∀ i j, ‖(ainfToRobbaInterval p).mapMatrix Z i j‖ ≤ 1 := fun i j => norm_toInterval_le_one _
  have n₁ : ∀ i j, ‖Y i j - (ainfToRobbaInterval p).mapMatrix Z i j‖ ≤ 3 / 2 * 𝐪 := (mat_norm_le_iff pos.le).1 hY
  have n₂ : ∀ i j, ‖Y i j‖ ≤ 1 := fun i j => by
    rw [← sub_add_cancel (Y i j) ((ainfToRobbaInterval p).mapMatrix Z i j)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((n₁ i j).trans lt.le) (n₀ i j))
  obtain ⟨v, -, hv⟩ := exists_inv_near (b := Y.det) pos (hpow _ hdet) (by
    rw [← sub_add_sub_cancel _ ((ainfToRobbaInterval p).mapMatrix Z).det]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_det_sub_le pos.le n₂ n₀ n₁) ?_)
    rw [← RingHom.map_det, ← map_sub]
    refine (norm_toInterval_le_of_constantCoeff_eq_zero ?_).trans (by linarith)
    rw [map_sub, RingHom.map_det, cZ, constantCoeff_teichmuller, sub_self])
  exact ⟨Y, Y⁻¹, Matrix.nonsing_inv_mul Y (IsUnit.of_mul_eq_one v hv), fun h hh => fix ⟨h, hh⟩⟩

end DeRhamLocal
