import Gln.GaussianModel.Ramanujan.FormalSchemes.Germs
import Gln.GaussianModel.Ramanujan.FormalSchemes.FrobeniusRoots.Frobenius

namespace RamanujanBound.Formal
open MulOpposite
variable {k : Type} [Field k] {p : ℕ} {R R' : Type} [Ring R] [Ring R']

@[simps] def Space.LocalSystem.map {𝔛 : Space k p} (𝒱 : 𝔛.LocalSystem R) (j : R →+* R') : 𝔛.LocalSystem R' where
  move x y := (𝒱.move x y).map j
  move_mul x := (𝒱.move_mul x).mono fun y h => h.mono fun z e => by rw [← e, map_mul]

def Space.LocalSystem.dual {𝔛 : Space k p} (𝒱 : 𝔛.LocalSystem R) : 𝔛.LocalSystem Rᵐᵒᵖ where
  move x y := Units.opEquiv.symm (.op (𝒱.move x y)⁻¹)
  move_mul x := (𝒱.move_mul x).mono fun y h => h.mono fun z e => by rw [← e]; simp

variable [Algebra k R] [Algebra k R']

def Twist.op (σ : Twist k R p) : Twist k Rᵐᵒᵖ p where
  toRingEquiv := σ.toRingEquiv.op
  commutes a := congrArg MulOpposite.op (σ.commutes a)
  periodic r := let ⟨n, h, e⟩ := σ.periodic r.unop
    ⟨n, h, unop_injective ((Function.Semiconj.iterate_right (f := unop) (gb := σ.toRingEquiv) (fun _ => rfl) n r).trans e)⟩

namespace Space
open MvPowerSeries (C coeff coeff_C coeff_mul)
variable [Fact p.Prime] [CharP k p] [IsAlgClosed k] (𝔛 : Space k p) {n : ℤ}

noncomputable def along (L : R →ₗ[k] R') : 𝔛.SeriesOver R →+ 𝔛.SeriesOver R' := .mk' (fun t α => L (t.coeff α)) fun _ _ => funext fun _ => map_add L ..

noncomputable def reverse : 𝔛.SeriesOver Rᵐᵒᵖ →+ 𝔛.SeriesOver R := 𝔛.along (opLinearEquiv k).symm.toLinearMap

variable {𝔛} {x : 𝔛.Z}

@[simp] theorem coeff_along (L : R →ₗ[k] R') (t α) : (𝔛.along L t).coeff α = L (t.coeff α) := rfl
@[simp] theorem coeff_reverse (t : 𝔛.SeriesOver Rᵐᵒᵖ) (α) : (𝔛.reverse t).coeff α = (t.coeff α).unop := rfl
@[simp] theorem reverse_C (r : Rᵐᵒᵖ) : 𝔛.reverse (C r) = C r.unop := by ext; simp [coeff_C, apply_ite unop]
@[simp] theorem reverse_scalar (φ) : 𝔛.reverse (𝔛.scalar Rᵐᵒᵖ φ) = 𝔛.scalar R φ := rfl

@[simp] theorem reverse_mul (s t : 𝔛.SeriesOver Rᵐᵒᵖ) : 𝔛.reverse (s * t) = 𝔛.reverse t * 𝔛.reverse s := by
  ext α; simpa [coeff_mul] using Finsupp.sum_antidiagonal_swap α fun a b => (t.coeff b).unop * (s.coeff a).unop

theorem reverse_surjective : Function.Surjective (𝔛.reverse (R := R)) := fun t => ⟨fun α => op (t.coeff α), rfl⟩

@[simp] theorem reverse_series (σ : Twist k R p) (t) : 𝔛.reverse (σ.op.series t) = σ.series (𝔛.reverse t) := by
  ext γ
  by_cases h : ∃ α, p • α = γ
  · obtain ⟨α, rfl⟩ := h; simp only [coeff_reverse, Twist.coeff_series]; rfl
  · simp [Twist.coeff_series_eq_zero _ _ h]

theorem IsGermOver.along {F : 𝔛.Z → 𝔛.SeriesOver R} (h : 𝔛.IsGermOver n x F) (L : R →ₗ[k] R') : 𝔛.IsGermOver n x fun y => 𝔛.along L (F y) :=
  h.map (fun _ => 𝔛.along L) (fun N => ⟨N, fun _ t o => MvPowerSeries.nat_le_order fun α l => by
    rw [coeff_along, MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (mod_cast l) o), map_zero]⟩) fun r f a =>
      (a.tmul (L r)).congr (.of_forall fun y => by ext; simp [← Algebra.commutes, ← Algebra.smul_def])

namespace LocalSystem
variable {𝒱 : 𝔛.LocalSystem R} {F : 𝔛.Z → 𝔛.SeriesOver R}

theorem IsRow.reverse {F : 𝔛.Z → 𝔛.SeriesOver Rᵐᵒᵖ} (h : 𝒱.dual.IsRow n F) : 𝒱.IsColumn n fun y => 𝔛.reverse (F y) :=
  fun x => ((h x).along _).congr (.of_forall fun _ => (reverse_mul ..).trans (by rw [reverse_C]; rfl))

theorem IsRow.map (h : 𝒱.IsRow n F) (j : R →ₐ[k] R') : (𝒱.map j.toRingHom).IsRow n fun y => (F y).map j.toRingHom :=
  fun x => ((h x).along j.toLinearMap).congr (.of_forall fun _ => by ext; simp)

theorem IsColumn.map (h : 𝒱.IsColumn n F) (j : R →ₐ[k] R') : (𝒱.map j.toRingHom).IsColumn n fun y => (F y).map j.toRingHom :=
  fun x => ((h x).along j.toLinearMap).congr (.of_forall fun _ => by ext; simp)

end LocalSystem
end Space
end RamanujanBound.Formal
