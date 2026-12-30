import Gln.GaussianModel.MaassForms.Automorphic.NewformExistence.HeckeCommutativity
import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.Newform

noncomputable section
namespace Maass.Automorphic.Exists
open Adelic Lift Statement Finset UpperHalfPlane MeasureTheory
open scoped MatrixGroups
variable {ℓ : ℕ} [Fact ℓ.Prime] {v : H ℓ} {f : ℍ → ℝ} {F : Edges ℓ → ℝ}

variable (ℓ) in
theorem one : ¬ℓ ∣ 1 := Nat.Prime.not_dvd_one Fact.out

theorem coe_spoke (odd i) : (adjacentEdgeMatrix ℓ odd i).1 = match odd, i with
    | false, some j => !![1, 0; (j : ℚ), 1] | false, none => !![0, -1; 1, 0]
    | true, some j => !![1, (j / ℓ : ℚ); 0, 1] | true, none => !![0, (-1 / ℓ : ℚ); ℓ, 0] := by
  cases odd <;> cases i <;> simp [adjacentEdgeMatrix, NeZero.ne ℓ, mul_div_cancel₀]

theorem turn_part (odd i) : turn ℓ odd i ∈ part ℓ 1 := by
  have u (p : Away ℓ) : ‖(ℓ : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes p.2.1 Fact.out).2 p.2.2)
  refine ⟨_, _, mem_level.2 ⟨_, ?_, rfl⟩, (rat_slToRationalGL _).symm⟩
  cases odd <;> cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coe_spoke, mem_box, u, IsUltrametricDist.norm_natCast_le_one]

theorem coe_inv_smul (σ : SL(2, ℚ)) (z : ℍ) : (((rat (slToRationalGL (ℓ := ℓ) σ))⁻¹ • z : ℍ) : ℂ) = (σ 1 1 * z - σ 0 1) / (σ 0 0 - σ 1 0 * z) := by
  rw [← map_inv, ← map_inv, rat_slToRationalGL, mul_smul, fin_smul, Lift.real_smul, coe_specialLinearGroup_apply]
  simp [Matrix.adjugate_fin_two]; ring

theorem trace_eq_zero {E : Type} [NormedAddCommGroup E] {F : Edges ℓ → E} {f} (h : Over F f) (i : Invariant (1 * ℓ) f) (odd) :
    Lift.trace odd F = 0 ↔ ∀ z : ℍ, ∑ j, f ((turn ℓ odd j)⁻¹ • z) = 0 := by
  have e g (m : g ∈ part ℓ 1) : Lift.trace odd F g = ∑ j, f ((turn ℓ odd j)⁻¹ • g⁻¹ • I) := by
    simp only [trace_mk, h.eq_part (one ℓ) i _ (mul_mem m (turn_part _ _)), mul_inv_rev, mul_smul]
  refine ⟨fun k z => by simpa [k] using (e _ (real_mem z.toSL2R⁻¹)).symm, fun k => funext fun x => ?_⟩
  obtain ⟨g, m, rfl⟩ := exists_part (one ℓ) x
  exact (e g m).trans (k _)

variable (ℓ) in
def fricke : SL(2, ℝ) := ModularGroup.S * stretch ℓ true

theorem coe_fricke (z : ℍ) : ((fricke ℓ • z : ℍ) : ℂ) = -1 / (ℓ * z) := by
  rw [fricke, mul_smul]
  refine (congrArg _ (modular_S_smul _)).trans ?_
  simp [coe_stretch]; ring

@[simp] theorem fricke_fricke (z : ℍ) : fricke ℓ • fricke ℓ • z = z := by
  have := NeZero.ne (ℓ : ℂ)
  ext; simp only [coe_fricke]; field_simp

theorem exists_matrix {a b c d : ℤ} (h : a * d - b * c = 1) : ∃ γ : SL(2, ℤ), γ.1 = !![a, b; c, d] := ⟨⟨_, by simpa⟩, rfl⟩

theorem invariant_fricke (h : Invariant (1 * ℓ) f) : Invariant (1 * ℓ) (f <| fricke ℓ • ·) := fun γ m z => by
  obtain ⟨c, e⟩ := mem_Gamma0.1 m
  obtain ⟨δ, d⟩ := exists_matrix (a := γ 1 1) (b := -c) (c := -(ℓ * γ 0 1)) (d := γ 0 0) (by have := γ.2; rw [Matrix.det_fin_two, e] at this; grind)
  refine .trans (congrArg f (UpperHalfPlane.ext ?_)) (h δ (mem_Gamma0.2 (by simp [d])) _)
  have := NeZero.ne (ℓ : ℂ)
  have := z.ne_zero
  rw [coe_fricke, coe_specialLinearGroup_apply δ, coe_fricke, coe_specialLinearGroup_apply]
  simp [d, e]; field_simp; ring

theorem odd_trace (h : Over F f) (i : Invariant (1 * ℓ) f) : Lift.trace true F = 0 ↔ ∀ z : ℍ, f (fricke ℓ • z) + fold ℓ (padded f) z = 0 := by
  have n := NeZero.ne (ℓ : ℂ)
  rw [trace_eq_zero h i, iff_comm, (MulAction.surjective (stretch ℓ true)).forall]
  refine forall_congr' fun z => ?_
  have s := sum_periodic (p := ℓ) (F := fun b => padded f (z + b / ℓ)) (c := -1) (fun b => by simp [add_div, ← add_assoc, periodic_padded i _]) isCoprime_one_left.neg_left
  rw [← Complex.ofReal_eq_zero]
  push_cast at s ⊢
  simp only [← padded_coe, coe_inv_smul, coe_fricke, coe_stretch, Fintype.sum_option]
  congr! 2
  · congr 1; simp [coe_spoke]; ring
  · simpa [coe_spoke, fold, sum_range, add_div, neg_div, sub_eq_add_neg, n] using s.symm

theorem even_trace (h : Over F f) (i : Invariant (1 * ℓ) f) : Lift.trace false F = 0 ↔ ∀ z : ℍ, f z + fold ℓ (padded (f <| fricke ℓ • ·)) z = 0 := by
  have n := NeZero.ne (ℓ : ℂ)
  have p := NeZero.pos ℓ
  rw [trace_eq_zero h i, (MulAction.surjective ModularGroup.S).forall]
  refine forall_congr' fun z => ?_
  have := z.ne_zero
  rw [← Complex.ofReal_eq_zero, Fintype.sum_option, fold, sum_range]
  push_cast
  congr! 3 with j
  · congr 1; ext; rw [coe_inv_smul, modular_S_smul]; simp [coe_spoke]
  · refine .trans ?_ (padded_coe _ ⟨_, by simp; positivity⟩).symm
    congr 2; ext; rw [coe_inv_smul, modular_S_smul, coe_fricke]; simp [coe_spoke]; field_simp

theorem exists_fricke (h : Classic 1 v f) (b : ∃ C, ∀ z, ‖f z‖ ≤ C) :
    (∃ w : H ℓ, Classic 1 w (f <| fricke ℓ • ·)) ∧ heckeAll ℓ ℓ (padded f) = -padded (f <| fricke ℓ • ·) := by
  obtain ⟨F, o, e⟩ := h.1
  obtain ⟨C, b⟩ := b
  have i := invariant_fricke h.2
  have x := (odd_trace o h.2).1 (trace_vector e o.1 _)
  have y := (even_trace o h.2).1 (trace_vector e o.1 _)
  obtain ⟨F', k, -⟩ := exists_over (one ℓ) (by have := h.1.continuous; fun_prop) i
  obtain ⟨w, q⟩ := exists_vector (.of_bound k.1.aestronglyMeasurable C (.of_forall (k.norm_le fun _ => b _)))
    (by simp [odd_trace k i, even_trace k i, x, y])
  refine ⟨⟨w, ⟨F', k, q⟩, i⟩, funext fun z => ?_⟩
  rw [heckeAll_prime Fact.out, ite_eq_right (by simpa using one ℓ), add_zero]
  by_cases p : 0 < z.im
  · exact eq_neg_of_add_eq_zero_right (by rw [padded_coe _ ⟨z, p⟩]; exact x ⟨z, p⟩)
  · simp [fold, padded_apply, p, NeZero.pos ℓ]

theorem petersson_oldform_eq_zero (h : Classic 1 v f) (b : ∃ C, ∀ z, ‖f z‖ ≤ C) {g} (k : IsCuspForm 1 g) (odd : Bool) :
    Statement.petersson (1 * ℓ) (f ·) (fun z => g (ofComplex ((ℓ ^ odd.toNat : ℕ) * z))) = 0 := by
  have n := NeZero.ne (ℓ : ℂ)
  have t {z w : ℍ} (a b c d : ℤ) (h : a * d - b * c = 1) (e : (ℓ ^ odd.toNat * w : ℂ) = (a * (ℓ ^ odd.toNat * z) + b) / (c * (ℓ ^ odd.toNat * z) + d)) :
      g (stretch ℓ odd • w) = g (stretch ℓ odd • z) := by
    obtain ⟨δ, q⟩ := exists_matrix h
    refine .trans (congrArg g (UpperHalfPlane.ext ?_)) (k.invariant δ (mem_Gamma0.2 (one_dvd _)) _)
    rw [coe_specialLinearGroup_apply δ]; simpa [coe_stretch, q]
  have i : Invariant (1 * ℓ) (g <| stretch ℓ odd • ·) := fun γ m z => by
    obtain ⟨c, e⟩ : (ℓ ^ odd.toNat : ℤ) ∣ γ 1 0 := .trans (by cases odd <;> simp) (mem_Gamma0.1 m)
    refine t (γ 0 0) (ℓ ^ odd.toNat * γ 0 1) c (γ 1 1) (by have := γ.2; rw [Matrix.det_fin_two, e] at this; linarith) ?_
    rw [coe_specialLinearGroup_apply]; simp [e]; ring
  have s j (z : ℍ) : g (stretch ℓ odd • (turn ℓ odd j)⁻¹ • z) = g (stretch ℓ odd • z) := by
    rcases odd, j with ⟨_ | _, _ | j⟩ <;> [apply t 0 1 (-1) 0 rfl; apply t 1 0 (-j) 1 (by simp); apply t 0 1 (-1) 0 rfl; apply t 1 (-j) 0 1 (by simp)] <;>
      rw [coe_inv_smul] <;> simp [coe_spoke] <;> field_simp <;> ring
  obtain ⟨F, o, e⟩ := h.1
  obtain ⟨O, p, q⟩ := exists_over (one ℓ) (by have := k.isPeriodic.1; fun_prop) i
  obtain ⟨C, b⟩ := b
  obtain ⟨D, d⟩ := k.bounded one_ne_zero
  have c : Over (fun x => (F x : ℂ)) (f ·) := ⟨Complex.continuous_ofReal.comp o.1, fun r => congrArg _ (o.2 r)⟩
  have m : Integrable ((fun x => (F x : ℂ)) * star O) := .of_bound (c.1.mul p.1.star).aestronglyMeasurable (C * D) (.of_forall fun x =>
    norm_mul_le_of_le (by simpa using o.norm_le b x) (by simpa using p.norm_le (fun _ => d _) x))
  refine (petersson_eq_zero (one ℓ) c (h.2.map _) p.1 q m).2 (integral_of_trace m ((trace_eq_zero (f := fun z => f z * star (g (stretch ℓ odd • z)))
    ⟨c.1.mul p.1.star, fun r => congr($(c.2 r) * star $(p.2 r))⟩ (fun γ m z => by simp only [h.2 γ m, i γ m z]) odd).2 fun z => ?_))
  simp only [s, ← sum_mul, ← Complex.ofReal_sum, (trace_eq_zero o h.2 odd).1 (trace_vector e o.1 _), Complex.ofReal_zero, zero_mul]

end Maass.Automorphic.Exists
