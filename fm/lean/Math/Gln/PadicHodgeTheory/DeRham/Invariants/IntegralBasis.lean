import Gln.PadicHodgeTheory.DeRham.Invariants.InvariantWittVectors

noncomputable section

namespace DeRhamLocal.IntegralAux

open Filter Topology HilbertAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem exists_fixed_near_mem {H W : Type} [Group H] [NormedAddCommGroup W] [IsUltrametricDist W] [CompleteSpace W]
    [DistribMulAction H W] (S : AddSubgroup W) (closed : IsClosed (S : Set W))
    (stable : ∀ (h : H), ∀ w ∈ S, h • w ∈ S) (iso : ∀ (h : H) (w : W), ‖h • w‖ ≤ ‖w‖) {c : ℝ} (one : 1 ≤ c)
    (trace : ∀ (w : W) (η : ℝ), 0 < η → ∃ (J : Subgroup H) (_ : J.FiniteIndex) (m : W →+ W), (∀ x ∈ S, m x ∈ S) ∧
      (∀ u ∈ J, ‖u • w - w‖ ≤ η) ∧ (∀ x, ‖m x‖ ≤ c * ‖x‖) ∧ (∀ u ∈ J, ∀ x, u • m x = m (u • x)) ∧
      ∀ x, ∑ᶠ h : H ⧸ J, h.out • m (h.out⁻¹ • x) = x)
    {w : W} (hw : w ∈ S) {δ : ℝ} (pos : 0 < δ) (near : ∀ h : H, ‖h • w - w‖ ≤ δ) :
    ∃ w' ∈ S, (∀ h : H, h • w' = w') ∧ ‖w' - w‖ ≤ c * δ := by
  have : CompleteSpace S := closed.completeSpace_coe
  let : DistribMulAction H S :=
    { smul := fun h x => ⟨h • x.1, stable h _ x.2⟩
      one_smul := fun x => Subtype.ext (one_smul H x.1)
      mul_smul := fun g h x => Subtype.ext (mul_smul g h x.1)
      smul_zero := fun h => Subtype.ext (smul_zero h)
      smul_add := fun h x y => Subtype.ext (smul_add h x.1 y.1) }
  obtain ⟨w', fix, le⟩ := exists_fixed_near (H := H) (W := S) (fun h x => iso h x.1) one (fun x η hη => by
    obtain ⟨J, fin, m, mem, h₁, h₂, h₃, h₄⟩ := trace x.1 η hη
    refine ⟨J, fin, (m.comp S.subtype).codRestrict S fun y => mem _ y.2, h₁, fun y => h₂ y.1,
      fun u hu y => Subtype.ext (h₃ u hu y.1), fun y => Subtype.ext ?_⟩
    let : Fintype (H ⧸ J) := Fintype.ofFinite _
    have := h₄ y.1
    rw [finsum_eq_sum_of_fintype] at this ⊢
    exact (map_sum S.subtype _ _).trans this) (w := ⟨w, hw⟩) pos near
  exact ⟨w'.1, w'.2, fun h => congrArg Subtype.val (fix h), le⟩

theorem exists_inv_mem_integralIntervalSubring_of_near {u : Flat p} {b : ExtendedRobbaInterval p} (mem : b ∈ AI₀ p) {t : ℝ} (pos : 0 < t) (lt : t < nrm u ^ p)
    (near : ‖b - ainfToRobbaInterval p (WittVector.teichmuller p u)‖ ≤ t) : ∃ v ∈ AI₀ p, b * v = 1 := by
  have ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have l₀ : t < nrm u := lt.trans_le (pow_le_of_le_one (nrm_nonneg u) (nrm_le_one u) ne)
  have l₁ : t < ‖res p (ainfToRobbaInterval p (WittVector.teichmuller p u))‖ := l₀.trans_le (nrm_le_norm u)
  have l₂ : t < ‖frob p (ainfToRobbaInterval p (WittVector.teichmuller p u))‖ := by
    rw [frob_toInterval, frobenius_teichmuller]
    exact (lt.trans_eq (nrm_pow u p).symm).trans_le (nrm_le_norm _)
  rw [norm_robbaInterval_eq_max, max_le_iff] at near
  exact exists_inv_mem isClosed_integralIntervalSubring₂ (teich_mul_inverse fun z => (pos.trans l₀).ne' (nrm_eq_zero.2 z))
    (inverse_teichmuller_mem_integralIntervalSubring₂ u) mem (near.1.trans_lt l₁) (near.2.trans_lt l₂)

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}

theorem repIn_eq' (g : PadicAbsoluteGaloisGroup₃ p) : repIn (ExtendedRobbaInterval p) ρ g = ((ainfToRobbaInterval p).comp (zW p)).mapMatrix (ρ g) := by
  ext i j : 2
  exact (jI_zW_eq_algebraMap _).symm

theorem map_smul_eq' (g : PadicAbsoluteGaloisGroup₃ p) (Y : Matrix d d (ExtendedRobbaInterval p)) :
    Y.map (g • ·) = (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (ExtendedRobbaInterval p) g).mapMatrix Y := rfl

theorem star_smul' (g : PadicAbsoluteGaloisGroup₃ p) (b : ExtendedRobbaInterval p) (Y : Matrix d d (ExtendedRobbaInterval p)) : star ρ g (b • Y) = (g • b) • star ρ g Y := by
  rw [star, star, ← Matrix.smul_mul]
  congr 1
  ext i j : 2
  exact smul_mul' g b (Y i j)

theorem repIn_mem (g : PadicAbsoluteGaloisGroup₃ p) (i j : d) : repIn (ExtendedRobbaInterval p) ρ g i j ∈ AI₀ p := by
  rw [repIn_eq']
  exact toInterval_mem_integralIntervalSubring₂ _

theorem star_mem_integralIntervalSubring₂ (g : PadicAbsoluteGaloisGroup₃ p) {Y : Matrix d d (ExtendedRobbaInterval p)} (hY : ∀ i j, Y i j ∈ AI₀ p) (i j : d) :
    star ρ g Y i j ∈ AI₀ p := by
  rw [star, Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (smul_mem_integralIntervalSubring₂ g (hY i k)) (repIn_mem _ k j)

variable (ρ) in
@[reducible] def starAction' : DistribMulAction (chi p).ker (Matrix d d (ExtendedRobbaInterval p)) where
  smul h Y := star ρ h Y
  one_smul Y := star_one' (ρ := ρ) Y
  mul_smul g g' Y := star_mul' (ρ := ρ) (g : PadicAbsoluteGaloisGroup₃ p) (g' : PadicAbsoluteGaloisGroup₃ p) Y
  smul_zero g := by
    change star ρ g 0 = 0
    rw [star, map_smul_eq', map_zero, zero_mul]
  smul_add g Y Z := by
    change star ρ g (Y + Z) = star ρ g Y + star ρ g Z
    rw [star, map_smul_eq', map_add, add_mul]
    rfl

theorem exists_mat_average (cont : Continuous ρ) {c : ℝ} (lt : 1 < c) (lt' : c < p)
    (w : Matrix d d (ExtendedRobbaInterval p)) (η : ℝ) (pos : 0 < η) :
    ∃ (J : Subgroup (chi p).ker) (_ : J.FiniteIndex) (m : Matrix d d (ExtendedRobbaInterval p) →+ Matrix d d (ExtendedRobbaInterval p)),
      (∀ x ∈ (AI₀ p).matrix.toAddSubgroup, m x ∈ (AI₀ p).matrix.toAddSubgroup) ∧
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
  have vmem : v ∈ AI₀ p := mem_integralIntervalSubring_of_mul_eq_one (by rw [map_sum]; exact hv) (nv.trans_lt lt')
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
    fun x hx i j => (AI₀ p).mul_mem (mul_mem (toInterval_mem_integralIntervalSubring₂ _) vmem) (hx i j), fun u hu => (hl u hu).le,
    fun x => ?_, fun u hu x => ?_, fun x => ?_⟩
  · refine (mat_norm_le_iff (by positivity)).2 fun i j => (norm_mul_le _ (x i j)).trans ?_
    refine mul_le_mul ((norm_mul_le _ _).trans ?_) (mat_norm_entry_le x i j) (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_toInterval_le_one _)).trans nv
  · rw [DistribSMul.toAddMonoidHom_apply, DistribSMul.toAddMonoidHom_apply, star_smul', bs, fix u hu]
  · simp only [finsum_eq_sum_of_fintype, DistribSMul.toAddMonoidHom_apply, star_smul', bs, ← star_mul',
      Subgroup.coe_inv, mul_inv_cancel, star_one']
    rw [← Finset.sum_smul, ← Finset.sum_mul, hv, one_smul]

theorem exists_invariant_basis_integralIntervalSubring₂ (cont : Continuous ρ) : ∃ Y Q : Matrix d d (ExtendedRobbaInterval p), Q * Y = 1 ∧
    (∀ h ∈ (chi p).ker, star ρ h Y = Y) ∧ ∀ i j, Y i j ∈ AI₀ p ∧ Q i j ∈ AI₀ p := by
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
    simp only [star, repIn_eq', Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, RingHom.mapMatrix_apply, Z,
      smul_toInterval_teichmuller₂, RingHom.comp_apply (ainfToRobbaInterval p), ← map_mul (ainfToRobbaInterval p), ← map_sum (ainfToRobbaInterval p), ← map_sub (ainfToRobbaInterval p)]
    refine norm_toInterval_le_of_constantCoeff_eq_zero ?_
    simp only [map_sub, map_sum, map_mul, constantCoeff_teichmuller, constantCoeff_padicIntToAinf, e, sub_self]
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have closed : IsClosed (((AI₀ p).matrix.toAddSubgroup : AddSubgroup (Matrix d d (ExtendedRobbaInterval p))) :
      Set (Matrix d d (ExtendedRobbaInterval p))) := by
    change IsClosed {M : Matrix d d (ExtendedRobbaInterval p) | ∀ i j, M i j ∈ AI₀ p}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_integralIntervalSubring₂.preimage (Continuous.matrix_elem continuous_id i j)
  obtain ⟨Y, mem, fix, hY⟩ := @exists_fixed_near_mem (chi p).ker (Matrix d d (ExtendedRobbaInterval p)) _ _ _ matComplete
    (starAction' ρ) (AI₀ p).matrix.toAddSubgroup closed (fun h w hw => star_mem_integralIntervalSubring₂ (ρ := ρ) (h : PadicAbsoluteGaloisGroup₃ p) hw)
    (fun h w => (norm_star (ρ := ρ) (h : PadicAbsoluteGaloisGroup₃ p) w).le) (3 / 2) (by norm_num)
    (exists_mat_average cont (by norm_num) (by linarith)) _ (fun i j => toInterval_mem_integralIntervalSubring₂ _) _ qpos near
  obtain ⟨Y', rfl⟩ : ∃ Y' : Matrix d d (AI₀ p), (AI₀ p).subtype.mapMatrix Y' = Y :=
    ⟨Matrix.of fun i j => ⟨Y i j, mem i j⟩, rfl⟩
  set Y := (AI₀ p).subtype.mapMatrix Y' with hY'
  have dY : Y.det = (Y'.det : ExtendedRobbaInterval p) := ((AI₀ p).subtype.map_det Y').symm
  have n₀ : ∀ i j, ‖(ainfToRobbaInterval p).mapMatrix Z i j‖ ≤ 1 := fun i j => norm_toInterval_le_one _
  have n₁ : ∀ i j, ‖Y i j - (ainfToRobbaInterval p).mapMatrix Z i j‖ ≤ 3 / 2 * 𝐪 := (mat_norm_le_iff pos.le).1 hY
  have n₂ : ∀ i j, ‖Y i j‖ ≤ 1 := fun i j => by
    rw [← sub_add_cancel (Y i j) ((ainfToRobbaInterval p).mapMatrix Z i j)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((n₁ i j).trans lt.le) (n₀ i j))
  obtain ⟨v, vm, hv⟩ := exists_inv_mem_integralIntervalSubring_of_near (b := Y.det) (dY ▸ Y'.det.2) pos (hpow _ hdet) (by
    rw [← sub_add_sub_cancel _ ((ainfToRobbaInterval p).mapMatrix Z).det]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_det_sub_le pos.le n₂ n₀ n₁) ?_)
    rw [← RingHom.map_det, ← map_sub]
    refine (norm_toInterval_le_of_constantCoeff_eq_zero ?_).trans (by linarith)
    rw [map_sub, RingHom.map_det, cZ, constantCoeff_teichmuller, sub_self])
  have u : IsUnit Y'.det := IsUnit.of_mul_eq_one ⟨v, vm⟩ (Subtype.ext ((congrArg (· * v) dY).symm.trans hv))
  refine ⟨Y, (AI₀ p).subtype.mapMatrix Y'⁻¹, ?_, fun h hh => fix ⟨h, hh⟩, fun i j => ⟨mem i j, (Y'⁻¹ i j).2⟩⟩
  rw [hY', ← map_mul, Matrix.nonsing_inv_mul Y' u, map_one]

end DeRhamLocal.IntegralAux
