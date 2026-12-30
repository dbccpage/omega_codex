import Gln.GaussianModel.RankTwo.Points.FarLegs
import Gln.GaussianModel.RankTwo.Lattices.Hecke
import Gln.GaussianModel.RankTwo.Lattices.PrimeDilation
import Gln.GaussianModel.RankTwo.Planes.Directions

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations Maass Lattices Planes Real
open GaussianFoundations.Motives (Qbar)
open scoped Nat MatrixGroups
variable {p : RayPrime} {ω : SL(2, AuxInt)} {s w : Leg} {z z' : Qbar}

theorem exists_int_norm (p : RayPrime) (x : AuxInt) : ∃ t : FldInt, ‖p.toPadic x‖ = ‖p.toPadic t‖ ∧ (PrimeDilation.res p x = 0 ↔ t ∈ p.asIdeal) := by
  obtain ⟨n, t, e⟩ := IsLocalization.Away.surj auxMu x
  refine ⟨t, ?_, by simpa [p.mem_ideal] using congrArg (PrimeDilation.res p · = 0) e⟩
  rw [← show x.1 * (auxMu : Fld) ^ n = t from congrArg Subtype.val e]; simp

theorem norm_auxInt_le (p : RayPrime) (x : AuxInt) : ‖p.toPadic x‖ ≤ 1 := let ⟨t, e, _⟩ := exists_int_norm p x; e ▸ p.norm_int_le t

structure Converts (p : RayPrime) (ω : SL(2, AuxInt)) : Prop where
  fits : PrimeDilation.Fits 0 (-p.cls) ω
  small : ‖p.toPadic (ω 0 1)‖ ≤ (p.1 ^ p.1 : ℝ)⁻¹

theorem padic_det (p : RayPrime) (ω : SL(2, AuxInt)) : p.toPadic (ω 0 0) * p.toPadic (ω 1 1) - p.toPadic (ω 0 1) * p.toPadic (ω 1 0) = 1 := by
  simpa using congrArg (fun x : AuxInt => p.toPadic x) (det_eq ω)

theorem exists_converts (p : RayPrime) : ∃ ω, Converts p ω ∧ (p.Principal → ω = 1) := by
  by_cases h : p.Principal
  · exact ⟨1, ⟨by simpa [h.cls_eq] using PrimeDilation.fits_omega 0, by simp⟩, fun _ => rfl⟩
  obtain ⟨ω, f, u⟩ : ∃ ω, PrimeDilation.Fits 0 (-p.cls) ω ∧ 1 ≤ ‖p.toPadic (ω 0 0)‖ := by
    have f := PrimeDilation.fits_omega (-p.cls); generalize omegaMat _ = ω at f
    by_contra! n
    have b := n _ (f.mul (PrimeDilation.fits_int (γ := lower auxMu) (by simp)))
    have e : p.toPadic auxMu = p.toPadic (ω 0 0) * p.toPadic (algebraMap _ _ auxMu * ω 1 1 + ω 1 0 : AuxInt) +
        p.toPadic ((ω * PrimeDilation.toAux (lower auxMu)) 0 0) * p.toPadic (-ω 1 0 : AuxInt) := by
      rw [mul_entry]; simp [-Matrix.SpecialLinearGroup.coe_mul]; linear_combination -p.toPadic auxMu * padic_det p ω
    refine p.norm_mu.not_lt (e ▸ (Padic.nonarchimedean ..).trans_lt (max_lt ?_ ?_)) <;> refine (norm_mul_le_of_le le_rfl (norm_auxInt_le ..)).trans_lt ?_ <;> rw [mul_one]
    exacts [n _ f, b]
  replace u := u.antisymm' (norm_auxInt_le ..)
  obtain ⟨n, close⟩ := PadicInt.denseRange_natCast.exists_dist_lt (⟨-p.toPadic (ω 0 1) / p.toPadic (ω 0 0), by simp [u, norm_auxInt_le]⟩ : ℤ_[p.1])
    (inv_pos.2 (pow_pos (prime_pos p) p.1))
  refine ⟨_, ⟨f.mul (PrimeDilation.fits_int (γ := upper (n : FldInt)) (by simp)), le_trans ?_ (show ‖-p.toPadic (ω 0 1) / p.toPadic (ω 0 0) - n‖ ≤ _ from close.le)⟩, h.elim⟩
  rw [div_sub' (norm_ne_zero_iff.1 (u ▸ one_ne_zero)), norm_div, u, div_one, norm_sub_rev, mul_entry]; simp

namespace Converts
variable (h : Converts p ω)
include h

theorem lt_one : ‖p.toPadic (ω 0 1)‖ < 1 := h.small.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (mod_cast p.2.one_lt) p.2.ne_zero))

theorem norm_diag : ‖p.toPadic (ω 0 0)‖ = 1 ∧ ‖p.toPadic (ω 1 1)‖ = 1 := by
  have := Padic.nonarchimedean (p.toPadic (ω 0 0) * p.toPadic (ω 1 1)) (-(p.toPadic (ω 0 1) * p.toPadic (ω 1 0)))
  rw [← sub_eq_add_neg, padic_det, norm_one, norm_neg, norm_mul, norm_mul, le_max_iff] at this
  have := this.resolve_right ((mul_le_of_le_one_right (norm_nonneg _) (norm_auxInt_le ..)).trans_lt h.lt_one).not_ge
  exact ⟨(norm_auxInt_le ..).antisymm (this.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_auxInt_le ..))),
    (norm_auxInt_le ..).antisymm (this.trans (mul_le_of_le_one_left (norm_nonneg _) (norm_auxInt_le ..)))⟩

theorem ne_zero (i) : (ω i i : Fld) ≠ 0 := fun e => by have := h.norm_diag; fin_cases i <;> simp_all

theorem randomPoints_lemma1 (g : G) : ((g * (dil p.leg⁻¹ * ofAux ω) * hop p.leg : G) : Lattices.Lat) = g := by
  obtain ⟨t, e, z⟩ := exists_int_norm p (ω 0 1)
  simpa [hop, mul_assoc, dil_inv] using (h.fits.conj (z.2 (p.mem_iff_norm.2 (e ▸ h.lt_one)))).mk_eq g

theorem near (B) (l : (w : ℝ) ≤ s) (e : (datum.emb (ω 1 0) * z + datum.emb (ω 1 1)) * z' = datum.emb (ω 0 0) * z + datum.emb (ω 0 1)) :
    Near 0 ⟨B * ofAux ω, s, w, z⟩ (.on (-p.cls) B s w z') := .carry (e := 0) ω l h.fits.carries e

theorem congruent {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {j : ℕ} {δ : ℝ} (l : (w : ℝ) ≤ s) (k : 0 ≤ δ) (e : j + (⌊(s : ℝ) / w⌋₊ !).factorization p ≤ p) (B) :
    Congruent W (power W p (δ * w * j)) δ ⟨B * ofAux ω, s, w, 0⟩ (.on (-p.cls) B s w 0) := by
  have := Exact.of_close (W := W) (B := B * ofAux ω) (α := (0 : Fld)) (α' := -(ω 0 1).1 / (ω 0 0).1) datum.emb {p.ideal} (fun _ => j * log p) l k fun _ m => Finset.mem_singleton.1 m ▸
    ⟨by positivity, fun k _ => by simpa using abs_choose_int (K := Fld) 0 k, by
      rw [abs_ray, abs_ray, neg_div, zero_sub, neg_neg, map_div₀, norm_div, h.norm_diag.1, div_one, map_natCast,
        Padic.norm_eq_zpow_neg_valuation (x := (_ : ℕ)) (mod_cast Nat.factorial_ne_zero _), Padic.valuation_natCast, ← Nat.factorization_def _ p.2,
        exp_neg, exp_nat_mul, exp_log (prime_pos p), zpow_neg, zpow_natCast, ← mul_inv_rev, ← pow_add]
      exact h.small.trans (inv_pow_le_inv_pow_of_le (mod_cast p.2.one_le) e)⟩
  rw [Finset.sum_singleton, map_zero, ← mul_assoc] at this
  exact this.congruent.congr .refl (.symm (h.near B l (by rw [mul_zero, ← map_mul, mul_div_cancel₀ _ (h.ne_zero 0)]; simp)))

end Converts

irreducible_def toLine (p : RayPrime) : G := dil p.leg⁻¹ * ofAux (exists_converts p).choose

theorem toLine_eq (p : RayPrime) [h : p.Principal] : toLine p = dil p.leg⁻¹ := by simp [toLine_def, (exists_converts p).choose_spec.2 h]

theorem exists_toLine (p) : ∃ ω, Converts p ω ∧ toLine p = dil p.leg⁻¹ * ofAux ω := ⟨_, (exists_converts p).choose_spec.1, toLine_def p⟩

@[simp] theorem randomPoints_lemma2 (p) (g : G) : ((g * toLine p * hop p.leg : G) : Lattices.Lat) = g := let ⟨_, h, e⟩ := exists_toLine p; e ▸ h.randomPoints_lemma1 g

theorem mk_toLine (p) (g : G) : ((g * toLine p : G) : Lattices.Lat) = (g * hop p.leg⁻¹ : G) := by
  obtain ⟨ω, h, e⟩ := exists_toLine p
  simpa [e, hop, mul_assoc] using! h.fits.carries.mk_eq (g * dil p.leg⁻¹)

theorem congruent_toLine {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {j : ℕ} {h : ℝ} (l : (w : ℝ) ≤ s) (k : 0 ≤ h) (e : j + (⌊(s : ℝ) / w⌋₊ !).factorization p ≤ p) (g) :
    Congruent W (power W p (h * w * j)) h ⟨g * toLine p, s, w, 0⟩ (.on (-p.cls) (g * dil p.leg⁻¹) s w 0) := by
  obtain ⟨ω, c, q⟩ := exists_toLine p
  rw [q, ← mul_assoc g]; exact c.congruent W l k e _

theorem exists_conj {δ : IntMat} (h : p.residue (δ 1 0) = 0) : ∃ γ, ofInt δ * toLine p = toLine p * ofInt γ ∧ γ ∈ keeps p.asIdeal ∧
    ∀ J ≤ p.1, δ ∈ keeps (p.asIdeal ^ J) → γ ∈ keeps (p.asIdeal ^ J) := by
  obtain ⟨γ, e⟩ : (toLine p)⁻¹ * (ofInt δ * toLine p) ∈ ofInt.range := by
    have := (mul_dil_eq_iff p 1 .fricke (δ * .fricke)).2 <| keeps_gen_eq_iff.2 <| by
      simpa [h, ne_zero_of_dvd_ne_zero p.residue_mu (map_dvd _ (δ.carry_dvd _)), eq_comm (a := (0 : ZMod p.1))] using congrArg p.residue (δ.mul_entry .fricke 1 1)
    rw [map_mul, ofInt_fricke, ← mul_assoc, mk_fricke_heckeMatrix, mk_fricke_heckeMatrix, ← mk_toLine, ← mk_toLine] at this
    simpa only [range_ofInt, one_mul] using QuotientGroup.eq.1 this
  suffices k : ∀ J ≤ p.1, p.gen * δ 0 1 ∈ p.asIdeal ^ J → γ ∈ keeps (p.asIdeal ^ J) from
    ⟨γ, by simp [e], by simpa using k 1 p.2.pos (by simpa using Ideal.mul_mem_right _ _ p.gen_mem), fun J l m => k J l (Ideal.mul_mem_left _ _ (mem_keeps.1 m))⟩
  obtain ⟨ω, c, q⟩ := exists_toLine p
  let ι := algebraMap FldInt AuxInt
  let X := ω 0 1 * (ι p.gen * (ω 1 1 * ι (δ 0 0 - δ 1 1)) + ι (δ 1 0) * -ω 0 1) + ι (p.gen * δ 0 1) * (ι p.gen * ω 1 1 ^ 2)
  have x : δ.leg.root * (p.gen * γ 0 1) = γ.leg.root * auxAdele X := by
    have := p.leg.root_mul_inv
    simp only [X, ι, map_add, map_mul, map_sub, map_neg, map_pow, auxAdele_int, IntMat.coe_apply, e, q, mul_entry, inv_entries, coe_dil, ← p.val_leg, ← Leg.root_sq, inv_inv]
    simp [-Leg.root_mul_inv, -Leg.root_inv_mul, -Leg.root_mul_self]; grobner
  have y : ι δ.det * (ι p.gen * ι (γ 0 1)) ^ 2 = ι γ.det * X ^ 2 := PrimeDilation.aux_injective <| by
    simp only [ι, map_mul, map_pow, auxAdele_int, ← Leg.root_mul_self, ← IntMat.val_leg]; linear_combination congrArg (fun a => a * a) x
  let n (x : AuxInt) := ‖p.toPadic x‖
  have mul x y : n (x * y) = n x * n y := by simp [n]
  have add {x y r} (a : n x ≤ r) (b : n y ≤ r) : n (x + y) ≤ r := by simpa [n] using (Padic.nonarchimedean ..).trans (max_le a b)
  have det (γ : IntMat) : n (ι γ.det) = 1 := p.notMem_iff_norm.1 fun m => p.mu_notMem (Ideal.mem_of_dvd _ γ.det_dvd m)
  have low {a} (m : a ∈ p.asIdeal) (x) : n (ι a * x) ≤ n (ι p.gen) :=
    (mul ..).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (norm_auxInt_le ..)).trans ((p.mem_pow_iff_norm (k := 1)).1 (by simpa) |>.trans_eq (by rw [pow_one]; exact p.norm_gen.symm)))
  replace y : n (ι p.gen) * n (ι (γ 0 1)) = n X := (mul_self_inj (by positivity) (by positivity)).1 (by simpa only [sq, mul, det, one_mul] using congrArg n y)
  refine fun J l m => mem_keeps.2 (p.mem_pow_iff_norm.2 (le_of_mul_le_mul_left (y.trans_le (add ?_ ?_)) (p.norm_gen.ge.trans_lt' (inv_pos.2 (prime_pos p))))) <;>
    rw [mul, mul_comm] <;> gcongr ?_ * ?_
  exacts [add (low p.gen_mem _) (low (p.mem_ideal.2 h) _), c.small.trans (inv_pow_le_inv_pow_of_le (mod_cast p.2.one_le) l), low p.gen_mem _, p.mem_pow_iff_norm.1 m]

def ofFar (p : RayPrime) (B : G) (z : Qbar := 0) : G × Qbar := (B * dil p.leg, z)

theorem far_ofFar_on (p : RayPrime) (B z) : far p (ofFar p B z) = .on (-p.cls) B p.leg 1 z := by simp [far, ofFar, dil_inv]

@[simp] theorem far_ofFar (p : RayPrime) [p.Principal] (B z) : far p (ofFar p B z) = ⟨B, p.leg, 1, z⟩ := by simp [far_eq, ofFar, dil_inv]

theorem exists_fromLine (p : RayPrime) (z) : ∃ a : G × Qbar, (p.Principal → a = (1, z)) ∧ ∀ B : G, ((B * a.1 * dil p.leg : G) : Lattices.Lat) = (B * hop p.leg : G) ∧
    ∀ s w : Leg, (w : ℝ) ≤ s → Near 0 (.on (-p.cls) (B * a.1) s w a.2) ⟨B, s, w, z⟩ := by
  by_cases h : p.Principal
  · exact ⟨(1, z), fun _ => rfl, fun B => ⟨by rw [hop_eq_dilation_of_class_eq_zero h.cls_eq, mul_one], fun _ _ _ => by rw [h.cls_eq, mul_one]; exact .refl⟩⟩
  obtain ⟨ω, c, n⟩ : ∃ ω, Converts p ω ∧ datum.emb (ω 1 0) * z + datum.emb (ω 1 1) ≠ 0 := by
    obtain ⟨ω, c, -⟩ := exists_converts p
    by_contra! n
    have b := n _ ⟨c.fits.mul (PrimeDilation.fits_int (γ := lower auxMu) (by simp)), by rw [mul_entry]; simpa using c.small⟩
    have := n _ c; have := (map_ne_zero datum.emb).2 (c.ne_zero 1); have : datum.emb auxMu ≠ 0 := by simp
    simp only [mul_entry] at b; simp at b; grind
  obtain ⟨z', e⟩ := mul_left_surjective₀ n (datum.emb (ω 0 0) * z + datum.emb (ω 0 1))
  exact ⟨((ofAux ω)⁻¹, z'), h.elim, fun B => ⟨by simpa [mul_assoc, dil_inv] using (c.randomPoints_lemma1 (B * (ofAux ω)⁻¹ * dil p.leg)).symm,
    fun s w l => by simpa using (c.near (B * (ofAux ω)⁻¹) l e).symm⟩⟩

def fromLine (p : RayPrime) (B : G) (z : Qbar := 0) : G × Qbar := ofFar p (B * (exists_fromLine p z).choose.1) (exists_fromLine p z).choose.2

theorem fromLine_eq (p : RayPrime) [h : p.Principal] (B z) : fromLine p B z = ofFar p B z := by rw [fromLine, (exists_fromLine p z).choose_spec.1 h, mul_one]

@[simp] theorem far_fromLine (p : RayPrime) [p.Principal] (B z) : far p (fromLine p B z) = ⟨B, p.leg, 1, z⟩ := by rw [fromLine_eq, far_ofFar]

@[simp] theorem mk_fromLine (p B z) : ((fromLine p B z).1 : Lattices.Lat) = (B * hop p.leg : G) := ((exists_fromLine p z).choose_spec.2 B).1

theorem fromLine_mul (p) (g B : G) (z) : fromLine p (g * B) z = (g * (fromLine p B z).1, (fromLine p B z).2) := by simp only [fromLine, ofFar, mul_assoc]

theorem coe_far (m : Member) (p : RayPrime) : (m.leg 0 * p.leg : Leg) = m.scale 0 * p := by rw [Leg.coe_mul, m.coe_leg, p.coe_leg]

theorem near_fromLine {m : Member} (l : m.scale 1 ≤ m.scale 0 * p) (B z) : Near 0 (m.problem (far p (fromLine p B z))) (m.problem ⟨B, p.leg, 1, z⟩) := by
  rw [fromLine, far_ofFar_on]
  simpa only [mul_assoc] using! ((exists_fromLine p z).choose_spec.2 (m.g * B)).2 (m.leg 0 * p.leg) (m.leg 1 * 1) (by rwa [coe_far, mul_one])

end RankTwoForms.Points
