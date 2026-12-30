import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.FiniteFieldOfDefinition
section

open scoped Matrix

namespace SemistableCompatibility.DiagonalFrobeniusMonodromy
open PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F m : ℕ} [NeZero F] (α : ZMod F → Fin m → Qp p)

def PartialProduct₂ (k : ℕ) (l : Fin m) : Qp p := ∏ i ∈ Finset.range k, α ((i + 1 : ℕ) : ZMod F) l

theorem prod_zmod (f : ZMod F → Qp p) : ∏ ψ, f ψ = ∏ i ∈ Finset.range F, f (i : ZMod F) := by
  refine Finset.prod_bij' (fun ψ _ => ψ.val) (fun i _ => (i : ZMod F)) (fun ψ _ => Finset.mem_range.2 (ZMod.val_lt ψ))
    (fun _ _ => Finset.mem_univ _) (fun ψ _ => ZMod.natCast_zmod_val ψ)
    (fun i hi => ZMod.val_cast_of_lt (Finset.mem_range.1 hi)) (fun ψ _ => by rw [ZMod.natCast_zmod_val])

theorem prod_eq_zero_term_mul_partialProduct (l : Fin m) : ∏ ψ, α ψ l = α 0 l * PartialProduct₂ α (F - 1) l := by
  have hF : 1 ≤ F := NeZero.pos F
  rw [prod_zmod (fun ψ => α ψ l), show Finset.range F = Finset.range (F - 1 + 1) by congr 1; omega,
    Finset.prod_range_succ', PartialProduct₂]
  push_cast
  ring

variable {α} {ν : ZMod F → Matrix (Fin m) (Fin m) (Qp p)}
  (hR : ∀ ψ a b, ν ψ a b * α ψ b = p * α ψ a * ν (ψ - 1) a b)
include hR

omit [NeZero F] in
theorem nu_k (a b : Fin m) : ∀ k : ℕ, k < F →
    ν (k : ZMod F) a b * PartialProduct₂ α k b = (p : Qp p) ^ k * PartialProduct₂ α k a * ν 0 a b
  | 0, _ => by simp [PartialProduct₂]
  | k + 1, hk => by
    have ih := nu_k a b k (by omega)
    have r := hR ((k + 1 : ℕ) : ZMod F) a b
    rw [show ((k + 1 : ℕ) : ZMod F) - 1 = (k : ZMod F) by push_cast; ring] at r
    rw [show PartialProduct₂ α (k + 1) b = PartialProduct₂ α k b * α ((k + 1 : ℕ) : ZMod F) b from Finset.prod_range_succ _ _,
      show PartialProduct₂ α (k + 1) a = PartialProduct₂ α k a * α ((k + 1 : ℕ) : ZMod F) a from Finset.prod_range_succ _ _]
    linear_combination (PartialProduct₂ α k b) * r + (p : Qp p) * α ((k + 1 : ℕ) : ZMod F) a * ih

theorem nu_close (a b : Fin m) (h : ν 0 a b ≠ 0) : ∏ ψ, α ψ b = (p : Qp p) ^ F * ∏ ψ, α ψ a := by
  have hF : 1 ≤ F := NeZero.pos F
  have c := nu_k hR a b (F - 1) (by omega)
  have r := hR 0 a b
  rw [show (0 : ZMod F) - 1 = ((F - 1 : ℕ) : ZMod F) by rw [Nat.cast_sub hF, ZMod.natCast_self]; simp] at r
  rw [prod_eq_zero_term_mul_partialProduct, prod_eq_zero_term_mul_partialProduct]
  apply mul_left_cancel₀ h
  have e : (p : Qp p) ^ F = p * p ^ (F - 1) := by rw [← pow_succ', Nat.sub_add_cancel hF]
  rw [e]
  linear_combination (PartialProduct₂ α (F - 1) b) * r + (p : Qp p) * α 0 a * c

end
end SemistableCompatibility.DiagonalFrobeniusMonodromy
end
section

open scoped Matrix

namespace SemistableCompatibility.MonodromyComponentLevel
open PadicHodge SemistableCompatibility.DiagonalFrobeniusMonodromy
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F m : ℕ} [NeZero F]

def lev (F : ℕ) (x : Qp p) : ℤ := ⌊Real.logb ‖(p : Qp p)‖ ‖x‖ / F⌋

theorem p_ne : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

omit [NeZero F] in
theorem lev_mul (hF : 0 < F) {x : Qp p} (hx : x ≠ 0) : lev F ((p : Qp p) ^ F * x) = lev F x + 1 := by
  have c0 : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 p_ne
  have c1 : ‖(p : Qp p)‖ ≠ 1 := by rw [npQ]; exact (norm_p_lt (p := p)).ne
  have x0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have l1 : Real.logb ‖(p : Qp p)‖ ‖(p : Qp p)‖ = 1 :=
    div_self (Real.log_ne_zero_of_pos_of_ne_one c0 c1)
  have hF' : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hF.ne'
  rw [lev, lev, norm_mul, norm_pow, Real.logb_mul (pow_pos c0 F).ne' x0.ne', Real.logb_pow, l1, mul_one,
    add_div, div_self hF', add_comm, Int.floor_add_one]

variable {α : ZMod F → Fin m → Qp p}

def tk (α : ZMod F → Fin m → Qp p) (k : ℕ) (l : Fin m) : Qp p :=
  PartialProduct₂ α k l * (p : Qp p) ^ (-((k + 1 : ℤ) * lev F (∏ ψ, α ψ l)))

omit [NeZero F] in
theorem Pk_ne_zero (hα : ∀ ψ l, α ψ l ≠ 0) (k : ℕ) (l : Fin m) : PartialProduct₂ α k l ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => hα _ l

theorem tk_ne_zero (hα : ∀ ψ l, α ψ l ≠ 0) (k : ℕ) (l : Fin m) : tk α k l ≠ 0 :=
  mul_ne_zero (Pk_ne_zero hα k l) (zpow_ne_zero _ p_ne)

theorem p_mul_mul_tk_eq_tk_mul (hα : ∀ ψ l, α ψ l ≠ 0) {ν : ZMod F → Matrix (Fin m) (Fin m) (Qp p)}
    (hR : ∀ ψ a b, ν ψ a b * α ψ b = p * α ψ a * ν (ψ - 1) a b) {k : ℕ} (hk : k < F) (a b : Fin m) :
    (p : Qp p) * ν (k : ZMod F) a b * tk α k b = tk α k a * ν 0 a b := by
  have nk := nu_k hR a b k hk
  by_cases h : ν 0 a b = 0
  · rw [h, mul_zero] at nk
    rw [(mul_eq_zero.1 nk).resolve_right (Pk_ne_zero hα k b), h]; simp
  · have hl : lev F (∏ ψ, α ψ b) = lev F (∏ ψ, α ψ a) + 1 := by
      rw [nu_close hR a b h, lev_mul (NeZero.pos F) (Finset.prod_ne_zero_iff.2 fun ψ _ => hα ψ a)]
    set L := lev F (∏ ψ, α ψ a)
    have hz : (p : Qp p) ^ (k + 1) * (p : Qp p) ^ (-((k + 1 : ℤ) * (L + 1))) =
        (p : Qp p) ^ (-((k + 1 : ℤ) * L)) := by
      rw [← zpow_natCast, ← zpow_add₀ p_ne]; congr 1; push_cast; ring
    simp only [tk]
    rw [hl]
    linear_combination ((p : Qp p) * (p : Qp p) ^ (-((k + 1 : ℤ) * (L + 1)))) * nk + PartialProduct₂ α k a * ν 0 a b * hz

end
end SemistableCompatibility.MonodromyComponentLevel
end
