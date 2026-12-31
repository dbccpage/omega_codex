import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticCharacter.NormForm
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Quadratic
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
variable {E : Type} [Field E] [NumberField E] {Ψ : (Fin 2 → Adele E) → ℂ}

def chirp (c : Adele E) (Ψ : (Fin 2 → Adele E) → ℂ) (t : Adele E) : ℂ := ∫ z, Ψ z * psi (t * form c z)

section
variable {c : Adele E} {y : Fin 2 → Adele E} {ν : Idele E}

theorem exists_times (e : form c y = ν) : ∃ g : GL (Fin 2) (Adele E), g.1 = times c y ∧ g.det = ν :=
  ⟨.mk'' (times c y) (by rw [det_times, e]; exact ν.isUnit), rfl, Units.ext ((det_times ..).trans e)⟩

theorem chirp_times (e : form c y = ν) (Ψ t) : chirp c (fun z => Ψ (z ᵥ* times c y)) t = (inorm ν : ℂ)⁻¹ * chirp c Ψ (t * ν⁻¹.1) := by
  obtain ⟨g, eq, rfl⟩ := exists_times e
  have inv : Function.LeftInverse (· ᵥ* g⁻¹.1) (· ᵥ* g.1) := fun y => by simp only [vecMul_vecMul, g.mul_inv, vecMul_one]
  rw [← Complex.ofReal_inv, ← Complex.real_smul, chirp, chirp, ← ENNReal.toReal_ofReal (inv_pos.2 (inorm_pos g.det)).le,
    ← integral_smul_measure, ← Automorphic.map_vecMul, (inv.isClosedEmbedding (by fun_prop) (by fun_prop)).integral_map]
  simp only [eq, form_times, e, mul_assoc, Units.inv_mul_cancel_left]

theorem chirp_smul (ν : Idele E) (Ψ t) : chirp c (fun z => Ψ (ν.1 • z)) t = (inorm (ν ^ 2) : ℂ)⁻¹ * chirp c Ψ (t * (ν ^ 2)⁻¹.1) := by
  rw [← chirp_times (y := ![ν.1, 0]) (by simp [form])]
  congr! 3 with z
  ext1 i; fin_cases i <;> simp [times, vecMul, dotProduct, mul_comm]

theorem chirp_const_mul (a : ℂ) (Ψ t) : chirp c (fun z => a * Ψ z) t = a * chirp c Ψ t := by simp only [chirp, mul_assoc, integral_const_mul]

end

theorem sum_chirp {c x : E} (d : 1 + 4 * c ≠ 0) (ne : x ≠ 0) (b : Bruhat Ψ) {C X : Adele E} (hc : C = algebraMap E _ c) (hx : X = algebraMap E _ x) (z) :
    ∑' γ, Ψ (rat γ + z) * psi (X * form C (rat γ + z)) =
      ∑' γ, symplectic Ψ ((rat γ + z) ᵥ* times C ![-X, 2 * X]) * psi (-X * form C (rat γ + z)) := by
  let ρ : (Fin 2 → E) ≃ (Fin 2 → E) := .ofBijective (· ᵥ* !![-2 * x, -x; -x, 2 * c * x]) <|
    have : IsUnit !![-2 * x, -x; -x, 2 * c * x] := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e =>
      mul_ne_zero d (mul_ne_zero ne ne) (by rw [det_fin_two_of] at e; linear_combination -e))
    ⟨vecMul_injective_iff_isUnit.2 this, vecMul_surjective_iff_isUnit.2 this⟩
  have e := (((b.translate z).modulate ![X * (2 * z 0 + z 1), X * (z 0 - 2 * C * z 1)]).const_mul (psi (X * form C z))).sum_rat
  have triv (γ : Fin 2 → E) (y : Adele E) : psi (y + X * form C (rat γ)) = psi y := by
    rw [show X * form C (rat γ) = algebraMap E _ (x * form c γ) by simp [hc, hx, form], psi.map_add_eq_mul, psi_algebraMap, mul_one]
  refine .trans (tsum_congr fun γ => ?_) (e.trans ((ρ.tsum_eq _).symm.trans (tsum_congr fun γ => ?_)))
  · rw [mul_left_comm, ← coe_psi_add, eq_comm, ← triv γ]
    congr 3; simp [form, dotProduct]; ring
  · rw [transform_const_mul, transform_modulate, transform_translate, mul_left_comm, ← coe_psi_add, eq_comm, ← triv γ, symplectic_eq]
    congr 2
    · ext1 i; fin_cases i <;> simp [ρ, times, vecHead, vecTail, vecMul, dotProduct, hc, hx, map_ofNat] <;> ring
    · congr 1; simp [ρ, form, vecHead, vecTail, vecMul, dotProduct, hc, hx, map_ofNat]; ring

theorem chirp_rational {c : E} {d : Eˣ} (e : d = 1 + 4 * c) (x : Eˣ) (b : Bruhat Ψ) :
    chirp (algebraMap E _ c) (symplectic Ψ) (GaussianFoundations.Ideles.diag (x * d)⁻¹).1 = chirp (algebraMap E _ c) Ψ (GaussianFoundations.Ideles.diag x).1 := by
  have rapid {Ψ : (Fin 2 → Adele E) → ℂ} (r : Rapid Ψ) (t : Adele E) : Rapid fun z => Ψ z * psi (t * form (algebraMap E _ c) z) :=
    r.of_le (r.1.mul (by fun_prop)) zero_le_one (by simp)
  have norm : form (algebraMap E (Adele E) c) ![-algebraMap E _ x, 2 * algebraMap E _ x] = (GaussianFoundations.Ideles.diag (-x * (x * d))).1 := by
    simp [form, e, map_ofNat]; ring
  obtain ⟨g, eq, -⟩ := exists_times norm
  have a := chirp_times norm (symplectic Ψ) (GaussianFoundations.Ideles.diag (-x)).1
  rw [inorm_diag, Complex.ofReal_one, inv_one, one_mul, ← map_inv, ← Units.val_mul, ← map_mul, mul_inv (-x), mul_inv_cancel_left] at a
  rw [← a, ← eq, chirp, chirp, ← (rapid b.1 _).integral_sum, ← (rapid (b.symplectic.1.vecMul g) _).integral_sum]
  simp only [diag_val, sum_chirp (e ▸ d.ne_zero) x.ne_zero b rfl rfl, eq, Units.val_neg, map_neg]

theorem chirp_symplectic {c : E} {d : Eˣ} (e : d = 1 + 4 * c) (x : Eˣ) (b : Bruhat Ψ) {y} {ν t : Idele E} (h : form (algebraMap E _ c) y = ν.1)
    (eq : t * ν = GaussianFoundations.Ideles.diag x) :
    chirp (algebraMap E _ c) (symplectic Ψ) (t * GaussianFoundations.Ideles.diag d)⁻¹.1 = inorm t * chirp (algebraMap E _ c) Ψ t.1 := by
  obtain ⟨g, val, det⟩ := exists_times h
  have a := chirp_rational e x (b.vecMul g)
  rw [funext (symplectic_vecMul Ψ g), chirp_const_mul, det, val] at a
  simp only [← smul_vecMul] at a
  rw [chirp_smul ν⁻¹ fun z => symplectic Ψ (z ᵥ* times (algebraMap E (Adele E) c) y), chirp_times h, chirp_times h, map_inv GaussianFoundations.Ideles.diag, map_mul, ← eq] at a
  simp only [← Units.val_mul, mul_inv_cancel_right] at a
  rw [show (t * ν * GaussianFoundations.Ideles.diag d)⁻¹ * (ν⁻¹ ^ 2)⁻¹ * ν⁻¹ = (t * GaussianFoundations.Ideles.diag d)⁻¹ by rw [mul_comm t ν]; group] at a
  have one : inorm t * inorm ν = 1 := by rw [← map_mul, eq, inorm_diag]
  have ne : (inorm ν : ℂ) ≠ 0 := mod_cast (inorm_pos ν).ne'
  rw [eq_inv_of_mul_eq_one_left one, Complex.ofReal_inv, ← a, map_pow, map_inv]
  push_cast; field_simp

end RamanujanBound.Change.Quadratic
