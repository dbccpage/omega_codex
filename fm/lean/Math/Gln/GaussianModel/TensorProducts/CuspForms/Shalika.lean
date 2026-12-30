import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Grand.Cusp Grand.Cusp.Bessel FormsAsCovers.Boundary.Whittaker
open scoped ComplexConjugate

variable {E : Type} [Field E] [NumberField E] {n m : ℕ} {f w : GA (n + 1) E → ℂ} {Φ : (Fin (n + 1) → Adele E) → ℂ}

omit [NumberField E] in
theorem mem_pinned_last {γ : GL (Fin (n + 1)) E} : γ ∈ pinned (n + 1) E n ↔ γ.1 (.last n) = Pi.single (.last n) 1 := by
  refine ⟨fun h => funext fun j => by simp [h (.last n) le_rfl j j.le_last, Pi.single_apply, eq_comm (a := j)], fun h i l j _ => ?_⟩
  obtain rfl : i = .last n := Fin.last_le_iff.1 l
  simp [h, Pi.single_apply, eq_comm (a := j)]

theorem row_global (γ : GL (Fin (n + 1)) E) (g : GA (n + 1) E) (i) : (global γ * g).1 i = rat (γ.1 i) ᵥ* g.1 := rfl

variable (c : IsCusp f) (ne : f ≠ 0) (s : ∀ g, Summable fun γ => w (global γ * g))
include c ne s

theorem per_eq_stage (e : ∀ g, per 0 w g = Φ (g.1 (.last n)) * whittaker 1 f g) (k : Fin (n + 1)) (g) : per k w g = Φ (g.1 (.last n)) * stage k f g := by
  induction k using Fin.induction generalizing g with
  | zero => simpa [stage_zero] using e g
  | succ l ih =>
  have next : l.castSucc.1 + 1 = l.succ := rfl
  have a := (cosets E next).hasSum_iff.2 ((s g).subtype (· ∈ pinned (n + 1) E l.succ)).hasSum
  have b : HasSum (fun ξ : Frequency₂ E l.succ => Φ (g.1 (.last n)) * coeff (stage l.succ f) l.succ ξ g) (per l.succ w g) := a.prod_fiberwise fun ξ => by
    convert ((s (global (rep next ξ) * g)).subtype (· ∈ pinned (n + 1) E l.castSucc)).hasSum using 1
    · exact funext fun γ => congrArg w ((congrArg (· * g) (map_mul ..)).trans (mul_assoc ..))
    refine ((ih _).trans ?_).symm
    rw [stage_rep c, row_global, mem_pinned_last.1 (pinned_mono l.succ.is_le (block_le_pinned (rep_mem next ξ))), rat_single, single_one_vecMul]; rfl
  by_cases z : Φ (g.1 (.last n)) = 0
  · simpa [z] using b.tsum_eq.symm
  have st := isStage c ne l.succ
  have d : HasSum (coeff (stage l.succ f) l.succ · g) ((Φ (g.1 (.last n)))⁻¹ * per l.succ w g) := by
    refine (hasSum_subtype_iff_of_support_subset (s := {ξ | ξ ≠ 0 ∧ cut l.succ ξ = ξ}) fun ξ h => ⟨?_, funext fun i => ?_⟩).1
      (by simpa only [inv_mul_cancel_left₀ z] using! b.mul_left (Φ (g.1 (.last n)))⁻¹)
    · rintro rfl; exact h (st.coeff_zero l.succ_pos)
    · exact ite_eq_left_iff.2 fun o => by_contra fun x => o (st.lt_of_coeff h (Ne.symm x))
  have t := (st.onTorus g).hasSum d.summable 0
  simp only [dotProduct_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one,
    show column l.succ (0 : Fin (n + 1) → Adele E) = 1 by simpa using column_add (k := l.succ) (0 : Fin (n + 1) → Adele E) 0, one_mul] at t
  rw [t.unique d, mul_inv_cancel_left₀ z]

theorem tsum_eq_mul_one (e : ∀ g, per 0 w g = Φ (g.1 (.last n)) * whittaker 1 f g) (z : Φ 0 = 0) (g) :
    ∑' γ, w (global γ * g) = (∑' ξ, Φ (rat ξ ᵥ* g.1)) * f g := by
  rw [← ((s g).hasSum.tsum_fiberwise (·.1 (.last n))).tsum_eq, ← tsum_mul_right]
  refine tsum_congr fun ξ => ?_
  rcases eq_or_ne ξ 0 with rfl | nz
  · have : IsEmpty ((fun γ : GL (Fin (n + 1)) E => γ.1 (.last n)) ⁻¹' {0}) := ⟨fun γ => γ.1.det.ne_zero (det_eq_zero_of_row_eq_zero _ (congrFun γ.2))⟩
    simp [z]
  obtain ⟨δ, rfl⟩ := exists_row_eq nz (.last n)
  have := per_eq_stage c ne s e (.last n) (global δ * g)
  rw [Fin.val_last, stage_last, c.left, row_global] at this
  refine Eq.trans ?_ (this.trans (by rw [single_one_vecMul]; rfl))
  rw [← ((Equiv.mulRight δ).subtypeEquiv (p := (· ∈ pinned (n + 1) E n))
    (q := (· ∈ (fun γ : GL (Fin (n + 1)) E => γ.1 (.last n)) ⁻¹' {Pi.single (.last n) 1 ᵥ* δ.1}))
    fun γ => mem_pinned_last.trans (vecMul_injective_of_isUnit δ.isUnit).eq_iff.symm).tsum_eq]
  simp [per, mul_assoc]

omit c ne s in
theorem whittaker_neg (f : GA m E → ℂ) (g) : conj (whittaker (-1) f g) = whittaker 1 (fun g => conj (f g)) g := by
  simp [whittaker, ← integral_conj, adeleClassCharacter_apply, AddChar.map_neg_eq_inv, ← Circle.coe_inv_eq_conj]

theorem tsum_eq_mul (e : ∀ g, per 0 w g = Φ (g.1 (.last n)) * whittaker (-1) f g) (z : Φ 0 = 0) (g) :
    ∑' γ, w (global γ * g) = (∑' ξ, Φ (rat ξ ᵥ* g.1)) * f g := by
  have := tsum_eq_mul_one (w := fun g => conj (w g)) (Φ := fun x => conj (Φ x)) c.conjugate (by simpa [funext_iff] using ne) (fun g => (s g).star)
    (fun g => by rw [← whittaker_neg, ← map_mul, ← e, per, per, Complex.conj_tsum]) (by simpa) g
  simpa [← Complex.conj_tsum] using congrArg conj this

end GaussianTensorProducts.Cusp
