import Gln.Motives.WeilConjectures.Dwork.Robba
import Gln.Motives.WeilConjectures.Basic

open IsLocalRing MvPolynomial Nat
open scoped NormedField Valued

noncomputable section
namespace Weil

variable (K : semiOutParam Type) [semiOutParam (NormedField K)] (F : semiOutParam Type*)
  [semiOutParam (Field F)]

class Lifting extends IsUltrametricDist K, CompleteSpace K, IsAlgClosed K, CharZero K where
  [finite : Finite F]
  ι : F →+* 𝓀[K]
  τ : MulChar F 𝒪[K]
  residue_τ (x : F) : residue _ (τ x) = ι x
  π : Kˣ
  π_pow : (π : K) ^ (ringChar F - 1) = -ringChar F

variable {K F}

theorem residue_eq_zero_iff_norm_lt_one [IsUltrametricDist K] {a : 𝒪[K]} :
    residue _ a = 0 ↔ ‖(a : K)‖ < 1 :=
  (residue_eq_zero_iff a).trans Valuation.Integer.not_isUnit_iff_valuation_lt_one

namespace Lifting
attribute [instance] finite
variable [L : Lifting K F] {σ : Type}

def Lifts (P : MvPolynomial σ K) (G : MvPolynomial σ F) : Prop :=
  ∃ P' : MvPolynomial σ 𝒪[K], P'.map 𝒪[K].subtype = P ∧ P'.map (residue _) = G.map L.ι

namespace Lifts
variable {P Q : MvPolynomial σ K} {G G' : MvPolynomial σ F} (h : L.Lifts P G)
include h

theorem neg : L.Lifts (-P) (-G) := h.imp' (-·) (by simp +contextual)

theorem add (h' : L.Lifts Q G') : L.Lifts (P + Q) (G + G') :=
  h.elim fun P h ↦ h'.imp' (P + ·) (by simp +contextual [h])

end Lifts

variable (G : MvPolynomial σ F)

def lift : MvPolynomial σ K :=
  map 𝒪[K].subtype (.ofCoeff <| (AddMonoidAlgebra.coeff G).mapRange L.τ L.τ.map_zero)

@[simp] theorem coeff_lift (m) : (L.lift G).coeff m = L.τ (G.coeff m) := rfl

theorem lifts : L.Lifts (L.lift G) G :=
  ⟨_, rfl, ext _ _ fun _ ↦ L.residue_τ _⟩

theorem lift_killCompl {τ} (e : τ ↪ σ) :
    L.lift (G.killCompl e.injective) = (L.lift G).killCompl e.injective := by
  ext
  simp [coeff_killCompl]

theorem norm_natCast_lt_one {n : ℕ} : ‖(n : K)‖ < 1 ↔ ringChar F ∣ n := by
  rw [← ringChar.spec, ← map_eq_zero L.ι, map_natCast, ← map_natCast (residue _),
    residue_eq_zero_iff_norm_lt_one]
  rfl

theorem norm_π_lt_one : ‖(L.π : K)‖ < 1 := lt_of_pow_lt_pow_left₀ (ringChar F - 1) zero_le_one <| by
  simp [← norm_pow, L.π_pow, L.norm_natCast_lt_one]

instance : NontriviallyNormedField K := .ofNormNeOne ⟨L.π, L.π.ne_zero, L.norm_π_lt_one.ne⟩

theorem norm_pow_div_factorial (j : ℕ) :
    ‖(L.π : K) ^ j / (j ! : K)‖ = ‖(L.π : K)‖ ^ ((ringChar F).digits j).sum := by
  have unit : ‖((j !).divMaxPow (ringChar F) : K)‖ = 1 :=
    (IsUltrametricDist.norm_natCast_le_one ..).eq_of_not_lt <|
      L.norm_natCast_lt_one.not.2 (not_dvd_divMaxPow Fact.out j.factorial_ne_zero)
  have size : ‖(j ! : K)‖ = ‖(L.π : K)‖ ^ ((ringChar F - 1) * padicValNat (ringChar F) j !) := by
    conv_lhs => rw [← pow_padicValNat_mul_divMaxPow (ringChar F) j !, cast_mul]
    simp [unit, pow_mul, L.π_pow, ← norm_pow]
  simp [size, pow_sub₀, sub_one_mul_padicValNat_factorial, digit_sum_le, field]

abbrev growth : Growth (L.π : K ≃ₗ[K] K) where
  space := robba K
  move := kothe_move radii_order radii_room
  smul n hb := by
    refine kothe_absorb (f := fun i ↦ dividedPower K (n i) * (L.π ^ n i : K)) _ hb
      (radii_order.mono fun ⟨_, δ⟩ ⟨pos, _⟩ ↦ ?_) fun i ↦ by
        rw [LinearEquiv.smulOfUnit, ← DistribMulAction.toModuleAut_apply, ← map_zpow]
        simp [Units.smul_def, mul_assoc]
    have lt : 1 < δ.exp := Real.one_lt_exp_iff.2 pos
    obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt ‖L.π.1‖⁻¹ lt
    let p := ringChar F
    let C := A * p ^ A + A
    refine .of_const_mul_right (c := δ.exp ^ C) (.of_norm_le fun i ↦ ?_)
    rw [← pow_add]
    obtain m | l := n i
    ·
      calc _ = ‖L.π.1 ^ m / (m)!‖ := by simp [dividedPower, field]
        _ ≤ _ := by grw [L.norm_pow_div_factorial, L.norm_π_lt_one, one_pow, one_le_pow₀ lt.le]
    have hp : 1 < p := Fact.out
    have small : A * (p.digits l).sum ≤ A * p ^ A + l := by
      grw [← List.sum_take_add_sum_drop _ A, sum_le_ofDigits _ hp.le,
        sum_le_ofDigits (.drop ..) hp.le, ← self_mod_pow_eq_ofDigits_take A _ hp,
        ← self_div_pow_eq_ofDigits_drop A _ hp]
      grw [mod_lt _ (by positivity), mul_add, add_le_add_iff_left, A.lt_pow_self hp, mul_div_le]
    calc _ = ‖L.π.1 ^ l / (l)!‖⁻¹ * ‖L.π.1‖⁻¹ := by
          simp [dividedPower, sub_eq_add_neg, pow_succ, field]
      _ ≤ _ := by
          grw [L.norm_pow_div_factorial, ← inv_pow, ← pow_succ, hA, ← pow_mul]
          exact pow_le_pow_right₀ lt.le (by grind)

end Lifting

end Weil
