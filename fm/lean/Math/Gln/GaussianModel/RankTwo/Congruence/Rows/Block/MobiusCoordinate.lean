import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.Defs
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.SlopeClasses

noncomputable section
namespace RankTwoForms.Congruence.Rows.Block
open Lattices Finset
open Points (toLine)

variable {p : RayPrime} {ρ : ℝ} {g h : G} {a b : FldInt} {u w : Fld}

variable (p) in
def reductionModPrime (w : Fld) : ZMod p.1 := if l : p.abv w ≤ 1 then PadicInt.toZMod ⟨p.toPadic w, l⟩ else 0

theorem norm_frac (n : p.residue b ≠ 0) : p.abv (a / b) ≤ 1 := by
  rw [map_div₀, p.abv_apply b, p.notMem_iff_norm.1 (p.mem_ideal.not.2 n), div_one]; exact p.norm_int_le a

theorem coe_ne_zero (n : p.residue b ≠ 0) : (b : Fld) ≠ 0 := by aesop

theorem cast_frac (n : p.residue b ≠ 0) : reductionModPrime p (a / b) = p.residue a / p.residue b := by
  rw [reductionModPrime, dite_eq_left (norm_frac n), eq_div_iff n, p.residue_apply, p.residue_apply]
  exact (map_mul ..).symm.trans (congrArg _ (Subtype.ext ((map_mul p.toPadic ..).symm.trans (congrArg _ (div_mul_cancel₀ _ (coe_ne_zero n))))))

theorem cast_eq_iff (k : p.abv u ≤ 1) (l : p.abv w ≤ 1) : reductionModPrime p u = reductionModPrime p w ↔ p.abv (u - w) < 1 := by
  have (x y : ℤ_[p.1]) : x.toZMod = y.toZMod ↔ ‖x - y‖ < 1 := by
    rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
  rw [reductionModPrime, reductionModPrime, dite_eq_left k, dite_eq_left l, p.abv_apply, map_sub]; exact this ..

variable (p) in
def along (g h : G) : Fld := (slope h - slope g) / p.gen

theorem add_along : slope g + p.gen * along p g h = slope h := by simp [along, mul_div_cancel₀]

theorem norm_div_prime : p.abv (w / p.gen) = p.abv w * p := by simp [p.abv_apply]

theorem norm_lt_one : p.abv w < 1 ↔ p.abv w ≤ (p : ℝ)⁻¹ := by
  simpa [p.abv_apply] using (Padic.norm_le_pow_iff_norm_lt_pow_add_one (p.toPadic w) (-1)).symm

theorem norm_lt_one_iff : p.abv w < 1 ↔ p.abv (w / p.gen) ≤ 1 := by
  rw [norm_div_prime, ← le_div_iff₀ (mod_cast p.2.pos), one_div, norm_lt_one]

variable (p) in
theorem residue_ne_zero (d : a ∣ auxMu) : p.residue a ≠ 0 := ne_zero_of_dvd_ne_zero p.residue_mu (map_dvd _ d)

theorem exists_gen_mul {x : AuxInt} (l : ‖p.toPadic x‖ < 1) : ∃ y, x = algebraMap _ _ p.gen * y := by
  obtain ⟨n, t, e⟩ := IsLocalization.Away.surj auxMu x
  obtain ⟨y, k, -⟩ := PrimeDilation.exists_div_int (p := p) (t := t) (p.mem_iff_norm.2 (by rw [← show x.1 * (auxMu : Fld) ^ n = t from congrArg Subtype.val e]; simpa))
  exact ((IsLocalization.Away.algebraMap_isUnit auxMu).pow n).dvd_mul_right.1 ⟨y, e.trans k.symm⟩

variable (p) in
theorem exists_ratio : ∃ t : FldInt, p.residue t ≠ 0 ∧ ∀ {γ δ b}, ofInt δ * toLine p = toLine p * ofInt γ → γ 0 1 * p.nu = p.gen * b →
    p.residue (δ 0 1) * p.residue (γ 1 1) = p.residue t * p.residue b * p.residue (δ 1 1) := by
  obtain ⟨ω, c, q⟩ := Points.exists_toLine p
  have o : (1 : ℝ) < p := mod_cast p.2.one_lt
  obtain ⟨α, e⟩ := exists_gen_mul c.lt_one
  obtain ⟨β, rfl⟩ := exists_gen_mul (p := p) (x := α) <| by
    have := c.small.trans_lt (inv_pow_lt_inv_pow_of_lt o p.2.one_lt)
    simpa [e, mul_lt_iff_lt_one_right (inv_pos.2 (one_pos.trans o))] using this
  have det : PrimeDilation.res p (ω 0 0) * PrimeDilation.res p (ω 1 1) = 1 := by simpa [e] using congrArg (PrimeDilation.res p) (det_eq ω)
  refine ⟨(PrimeDilation.res p (ω 0 0) ^ 2).val, by simpa [-ZMod.natCast_val, ZMod.natCast_zmod_val] using left_ne_zero_of_mul_eq_one det, fun {γ δ b} k l => ?_⟩
  let ι := algebraMap FldInt AuxInt
  have x : ι p.nu * (ι (δ 0 0 * p.gen) * β + ι (δ 0 1) * ω 1 1) * (ω 1 0 * ι (γ 0 1) + ω 1 1 * ι (γ 1 1)) =
      (ι (δ 1 0 * p.gen) * β + ι (δ 1 1) * ω 1 1) * (ω 0 0 * ι b + ι (p.nu * p.gen * γ 1 1) * β) := PrimeDilation.aux_injective <| by
    have r := p.leg.root_mul_inv
    have u := congr($k 0 1); have v := congr($k 1 1); have l := congrArg toAdele l
    simp only [q, mul_entry, coe_dil, inv_inv] at u v
    simp [e, ← p.val_leg, ← Leg.root_sq, -Leg.root_mul_inv, -Leg.root_inv_mul, -Leg.root_mul_self] at u v l
    simp only [ι, map_add, map_mul, auxAdele_int, IntMat.coe_apply, ← p.val_leg, ← Leg.root_sq] at l ⊢
    grobner
  have z : p.residue (γ 0 1) = 0 := by simpa using congrArg p.residue l
  replace x := congrArg (PrimeDilation.res p) x
  rw [map_natCast, ZMod.natCast_zmod_val]; simp [ι, z] at x; grind

variable (i : coord g 1 1 ∉ p.asIdeal)
include i

theorem norm_along (m : h ∈ row p ρ g) : coord h 1 1 ∉ p.asIdeal ∧ p.abv (along p g h) ≤ 1 :=
  ((neighbour_eq_iff p (mem_line.1 (row_subset m)).2 i).1 (mem_row.1 m).2).imp_right norm_lt_one_iff.1

theorem mem_disc (l : p.abv u ≤ 1) : h ∈ disc p 2 ρ g (slope g + p.gen * u) ↔ h ∈ row p ρ g ∧ p.abv (along p g h - u) < 1 := by
  have o : (0 : ℝ) < p := mod_cast p.2.pos
  have e : p.abv (slope h - (slope g + p.gen * u)) ≤ ((p : ℝ) ^ 2)⁻¹ ↔ p.abv (along p g h - u) < 1 := by
    rw [norm_lt_one_iff, along, div_sub' (by simp), norm_div_prime, norm_div_prime, sub_sub]; field_simp
  have k (k : p.abv (along p g h - u) < 1) : p.abv (slope h - slope g) ≤ ((p : ℝ) ^ 1)⁻¹ := by
    have := (p.isNonarchimedean_abv ..).trans (max_le k.le l)
    rw [sub_add_cancel, along, norm_div_prime] at this; field_simp; exact this
  simp only [row_eq_disc p i, disc, mem_filter, e]; tauto

theorem exists_matrix : ∃ M : Matrix (Fin 2) (Fin 2) FldInt, p.residue M.det ≠ 0 ∧ ∀ h ∈ row p ρ g, ∀ x : ZMod p.1,
    p.residue (M 0 0) * reductionModPrime p (along p g h) + p.residue (M 0 1) = x * (p.residue (M 1 0) * reductionModPrime p (along p g h) + p.residue (M 1 1)) → residue p h = x.val := by
  obtain ⟨t, t0, ratio⟩ := exists_ratio p
  have d := p.mem_ideal.not.1 i
  have unit (γ : IntMat) := residue_ne_zero p γ.det_dvd
  refine ⟨(coord (g * (toLine p)⁻¹)).mat * !![t * coord g 1 1 ^ 2, 0; 0, (coord g).det], ?_, fun h m x e => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_fin_two (IntMat.mat _), IntMat.det_eq]; simp [d, unit, t0]
  have d' := p.mem_ideal.not.1 (norm_along i m).1
  obtain ⟨δ, k⟩ := mk_eq_mk.1 ((mk_mul_toLine_inv p g).trans ((mk_mul_toLine_inv p h).trans (mem_row.1 m).2).symm)
  obtain ⟨γ, rfl⟩ := mk_eq_mk.1 (mem_line.1 (row_subset m)).2.symm
  have z : p.residue (γ 0 1) = 0 := by simpa using (keeps_gen_eq_iff.1 ((mul_dil_eq_iff p g γ 1).1 (by simpa using! (mem_row.1 m).2))).symm
  obtain ⟨b, l⟩ := p.dvd_mul_nu.2 (p.mem_ideal.2 z)
  replace ratio := ratio (δ := δ) (by rw [eq_inv_mul_of_mul_eq k]; group) l
  have c (γ δ : IntMat) := residue_ne_zero p (γ.carry_dvd δ)
  have n : p.residue (p.nu * coord g 1 1 * ((coord g).carry γ * coord (g * ofInt γ) 1 1)) ≠ 0 := by simpa [d, c] using d'
  have w : along p g (g * ofInt γ) = (b * (coord g).det : FldInt) / (p.nu * coord g 1 1 * ((coord g).carry γ * coord (g * ofInt γ) 1 1) : FldInt) := by
    rw [along, slope, slope, div_sub_div _ _ (coe_ne_zero d') (coe_ne_zero d), div_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (coe_ne_zero d') (coe_ne_zero d)) (by simp)) (coe_ne_zero n)]
    simp only [← map_mul, ← map_sub, coord_mul]; congr 1
    have := (coord g).mul_entry γ 0 1; have := (coord g).mul_entry γ 1 1; have := (coord g).det_eq
    grobner
  rw [w, cast_frac n, coord_mul _ γ, IntMat.mul_entry] at e
  rw [coord_mul, IntMat.mul_entry] at n
  rw [residue, ← k, coord_mul]; congr 1
  generalize coord (g * (toLine p)⁻¹) = C at e
  have r j := congrArg p.residue (C.mul_entry δ j 1)
  have u := unit (C * δ); have := unit (coord g); have := c C δ
  simp only [← (C * δ).det_eq, map_sub, map_mul, map_add] at r u
  simp [Matrix.mul_apply, z, d] at e n; field_simp at e
  have : p.residue ((C * δ) 0 1) = x * p.residue ((C * δ) 1 1) := by have := r 0; have := r 1; clear r c unit; grind
  rw [this, mul_inv_cancel_right₀ fun o => u (by simp [this, o])]

theorem exists_name : ∃ (M : Matrix (Fin 2) (Fin 2) FldInt) (name : Fld → ℕ) (pole : ℕ), M.det ∉ p.asIdeal ∧ (∀ w, name w < p) ∧
    (∀ u w, p.abv u ≤ 1 → p.abv w ≤ 1 → (name u = name w ↔ p.abv (u - w) < 1)) ∧
    (∀ x < p.1, ∃ u, p.abv u ≤ 1 ∧ name u = x ∧ (x ≠ pole → M 0 0 * u + M 0 1 = x * (M 1 0 * u + M 1 1))) ∧
    ∀ h ∈ row p ρ g, name (along p g h) ≠ pole → residue p h = name (along p g h) := by
  obtain ⟨M, det, H⟩ := exists_matrix (ρ := ρ) i
  have d := det; simp only [Matrix.det_fin_two, map_sub, map_mul] at d
  obtain ⟨y, n⟩ : ∃ y, ∀ x ≠ y, p.residue (M 0 0) - x * p.residue (M 1 0) ≠ 0 := ⟨p.residue (M 0 0) / p.residue (M 1 0), by grind⟩
  obtain ⟨π, e⟩ := Equiv.Perm.exists_extending_pair
    (fun x : {x // x ≠ y} => (x.1 * p.residue (M 1 1) - p.residue (M 0 1)) / (p.residue (M 0 0) - x * p.residue (M 1 0))) Subtype.val
    (fun x x' e => Subtype.ext (by rw [div_eq_div_iff (n _ x.2) (n _ x'.2)] at e; grind)) Subtype.val_injective
  refine ⟨M, fun w => (π (reductionModPrime p w)).val, y.val, p.mem_ideal.not.2 det, fun _ => ZMod.val_lt _,
    fun u w k l => by simp [(ZMod.val_injective p).eq_iff, cast_eq_iff k l], fun x l => ?_, fun h m k => H h m _ ?_⟩
  · by_cases k : x = y.val
    · have z : p.residue 1 ≠ 0 := by simp
      exact ⟨_, norm_frac (a := (π.symm y).val) z, by simp only [cast_frac z]; simp [k], fun n => (n k).elim⟩
    have k : (x : ZMod p.1) ≠ y := fun e => k (e ▸ (ZMod.val_cast_of_lt l).symm)
    have z : p.residue (M 0 0 - x * M 1 0) ≠ 0 := by simpa using n _ k
    refine ⟨_, norm_frac (a := x * M 1 1 - M 0 1) z, ?_, fun _ => ?_⟩
    · simp only [cast_frac z]; simp only [map_sub, map_mul, map_natCast]; rw [e ⟨x, k⟩, ZMod.val_cast_of_lt l]
    · have := coe_ne_zero z
      push_cast at this ⊢; grind
  · have k : π (reductionModPrime p (along p g h)) ≠ y := fun e => k congr(ZMod.val $e)
    linear_combination -(div_eq_iff (n _ k)).1 (π.injective (e ⟨_, k⟩))

end RankTwoForms.Congruence.Rows.Block
