import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.Petersson
import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.Cuspidal

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic Statement UpperHalfPlane MeasureTheory CongruenceSubgroup
open scoped MatrixGroups RealInnerProductSpace
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ} {E : Type} [NormedAddCommGroup E] {F : Edges ℓ → E} {odd : Bool}

variable (ℓ) in
abbrev turn (odd : Bool) (i : Option (Fin ℓ)) : G ℓ := rat (slToRationalGL (adjacentEdgeMatrix ℓ odd i))

theorem turn_mem (odd i) : turn ℓ odd i ∈ Γv ℓ odd.toInt := ⟨_, adjacentEdgeMatrix_mem odd i, rfl⟩

theorem sum_turn (F : Edges ℓ → E) (g) {γ} (m : γ ∈ Γv ℓ odd.toInt) : ∑ i, F ↑(g * γ * turn ℓ odd i) = ∑ i, F ↑(g * turn ℓ odd i) := by
  choose j a using fun i => (existsUnique_adjacentEdgeMatrix (mul_mem m (turn_mem odd i))).exists
  refine Fintype.sum_bijective j (Finite.injective_iff_bijective.1 fun x y e => ?_) _ _ fun i => congrArg F (QuotientGroup.eq.2 (by simpa [mul_assoc] using a i)).symm
  exact (existsUnique_adjacentEdgeMatrix (turn_mem odd y)).unique (by simpa [mul_assoc, e] using mul_mem (inv_mem (a x)) (a y)) (by simp)

def trace (odd : Bool) (F : Edges ℓ → E) (x : Edges ℓ) : E := ∑ i, F ↑(x.out * turn ℓ odd i)

theorem trace_mk (g : G ℓ) : trace odd F g = ∑ i, F ↑(g * turn ℓ odd i) := by
  obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul (Γe ℓ) g
  rw [trace, e, sum_turn F g (Γe_le odd γ.2)]

theorem trace_mul (g) {γ} (m : γ ∈ Γv ℓ odd.toInt) : trace odd F ↑(g * γ) = trace odd F g := by rw [trace_mk, trace_mk, sum_turn F g m]

theorem continuous_trace (c : Continuous F) (odd) : Continuous (trace odd F) := QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.1 <| by
  simp only [Function.comp_def, trace_mk]
  exact continuous_finsetSum _ fun i _ => c.comp (continuous_quot_mk.comp (continuous_mul_const _))

theorem memLp_trace (c : Continuous F) {C} (b : ∀ x, ‖F x‖ ≤ C) (odd) : MemLp (trace odd F) 2 :=
  .of_bound (continuous_trace c odd).aestronglyMeasurable _ (.of_forall fun _ => norm_sum_le_of_le _ fun _ _ => b _)

theorem exists_vector {F : Edges ℓ → ℝ} (m : MemLp F 2) (h : ∀ odd, trace odd F = 0) : ∃ v : H ℓ, v.toLp =ᵐ[volume] F := by
  obtain ⟨v, e⟩ := H.range_toLp.ge <| (mem_harmonic (f := m.toLp)).2 fun odd => by
    filter_upwards [ae_all_iff.2 fun i => (measurePreserving_mul_right volume (turn ℓ odd i)).quasiMeasurePreserving.ae ((ae_quotient _).1 m.coeFn_toLp)] with g e
    simp only [e, ← trace_mk, h, Pi.zero_apply]
  exact ⟨v, e ▸ m.coeFn_toLp⟩

def stretch (ℓ : ℕ) [Fact ℓ.Prime] (odd : Bool) : SL(2, ℝ) :=
  ⟨!![√(ℓ ^ odd.toNat), 0; 0, (√(ℓ ^ odd.toNat))⁻¹], by have := NeZero.pos ℓ; simp; field_simp⟩

theorem coe_stretch (z : ℍ) : ((stretch ℓ odd • z : ℍ) : ℂ) = (ℓ ^ odd.toNat : ℕ) * z := by
  rw [coe_specialLinearGroup_apply]; simp [stretch]
  rw [mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp

theorem rat_smul (γ : RationalGLUnitDet ℓ) (z : ℍ) : rat γ • z = ofRat γ.1 • z := congrArg (· • z) (Units.ext rfl : atReal (rationalToAdelicGL γ).1 = ofRat γ.1)

theorem exists_stretch (n : ¬ℓ ∣ M) (odd : Bool) {γ} (m : γ ∈ Gamma0 M) : ∃ g ∈ part ℓ M, g ∈ Γv ℓ odd.toInt ∧ ∀ z : ℍ, stretch ℓ odd • g • z = γ • stretch ℓ odd • z := by
  have z := NeZero.ne ℓ
  obtain ⟨δ, d⟩ : ∃ δ : SL(2, ℚ), δ.1 = !![(γ 0 0 : ℚ), γ 0 1 / ℓ ^ odd.toNat; γ 1 0 * ℓ ^ odd.toNat, γ 1 1] := CanLift.prf (β := {A : Matrix _ _ ℚ // A.det = 1}) _ (by
    have := γ.2; rw [Matrix.det_fin_two] at this; simp; field_simp; exact_mod_cast this)
  refine ⟨rat (slToRationalGL δ), ⟨_, _, mem_level.2 ⟨_, ?_, rfl⟩, (rat_slToRationalGL δ).symm⟩, ⟨_, ?_, rfl⟩, fun z => ?_⟩
  · have u (p : Away ℓ) : ‖(ℓ : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes p.2.1 Fact.out).2 p.2.2)
    obtain ⟨c, e⟩ := mem_Gamma0.1 m
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro p <;> simp [d, Padic.norm_int_le_one, u, e, mul_le_of_le_one_right]
  · cases odd <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [d, Padic.norm_int_le_one, z, mul_div_cancel₀]
  · ext
    rw [coe_stretch, coe_specialLinearGroup_apply γ, coe_stretch, rat_slToRationalGL, mul_smul, fin_smul, real_smul, coe_specialLinearGroup_apply]
    simp [d]; field_simp

theorem Over.traced {f} (h : Over F f) (n : ¬ℓ ∣ M) (i : Invariant (M * ℓ) f) (odd : Bool) :
    ∃ t : Option (Fin ℓ) → G ℓ, (∀ j, t j ∈ part ℓ M ∧ t j ∈ Γv ℓ odd.toInt) ∧ ∀ g ∈ part ℓ M, trace odd F g = ∑ j, f (t j • g⁻¹ • I) := by
  choose t m e using fun j => exists_part n (turn ℓ odd j)
  refine ⟨t⁻¹, fun j => ⟨inv_mem (m j), (mul_mem_cancel_right (turn_mem odd j)).1 (Γe_le odd (QuotientGroup.eq.1 (e j)))⟩, fun g a => ?_⟩
  rw [trace_mk]
  congr! 1 with j
  rw [← mul_smul, Pi.inv_apply, ← mul_inv_rev, ← h.eq_part n i _ (mul_mem a (m j))]
  exact congr(F (g • $((e j).symm)))

theorem Over.old {F : Edges ℓ → ℂ} {f} (h : Over F f) (n : ¬ℓ ∣ M) (c : IsCuspForm (M * ℓ) f) (odd) :
    ∃ g, IsCuspForm M g ∧ ∀ x ∈ part ℓ M, trace odd F x = g (stretch ℓ odd • x⁻¹ • I) := by
  obtain ⟨t, m, e⟩ := h.traced n c.invariant odd
  have p := NeZero.pos ℓ
  refine ⟨fun z => ∑ j, f (t j • (stretch ℓ odd)⁻¹ • z), isCuspForm_sum c (mul_ne_zero (ne_zero n) p.ne') (ne_zero n)
    (σ := fun j z => t j • (stretch ℓ odd)⁻¹ • z) (fun j => ?_) (fun j => ?_) (fun _ => rfl) fun γ a z => ?_, by simpa only [inv_smul_smul]⟩
  · obtain ⟨γ, -, q⟩ := (m j).2
    refine ⟨γ.1 * (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(ℓ ^ odd.toNat : ℚ), 0; 0, 1] (by simp [p.ne']))⁻¹, fun z => ?_⟩
    obtain ⟨z, rfl⟩ := MulAction.surjective (stretch ℓ odd) z
    rw [← q, rat_smul, map_mul, mul_smul, smul_left_cancel_iff, inv_smul_smul, map_inv, eq_inv_smul_iff]
    ext
    rw [coe_stretch, coe_smul_of_det_pos (by simp [Matrix.det_fin_two, p])]
    simp [num, denom]
  · obtain ⟨r, u, a, q⟩ := (m j).1
    exact ⟨r * (stretch ℓ odd)⁻¹, fun z => by simp only [← q, mul_smul, level_smul a, real_smul]⟩
  · obtain ⟨g, a, b, q⟩ := exists_stretch n odd a
    have r := inv_mem (real_mem (ℓ := ℓ) (M := M) ((stretch ℓ odd)⁻¹ • z).toSL2R)
    have k := e _ (mul_mem r (inv_mem a))
    rw [trace_mul _ (inv_mem b), e _ r] at k
    simpa only [mul_inv_rev, inv_inv, mul_smul, real_smul, toSL2R_smul_I, eq_inv_smul_iff.2 (q _), smul_inv_smul] using k.symm

theorem over_of_part {f} (c : Continuous F) (n : ¬ℓ ∣ M) (e : ∀ g ∈ part ℓ M, F g = f (g⁻¹ • I)) : Over F f ∧ Invariant (M * ℓ) f := by
  have h : Over F f := ⟨c, fun r => by rw [e _ (real_mem r), ← map_inv, real_smul]⟩
  refine ⟨h, (h.invariant_iff n).2 fun u m x => ?_⟩
  obtain ⟨g, a, rfl⟩ := exists_part n x
  refine (e _ (mul_mem (level_le m) a)).trans ?_
  rw [e g a, mul_inv_rev, mul_smul, level_smul (inv_mem m)]

end Maass.Automorphic.Lift
