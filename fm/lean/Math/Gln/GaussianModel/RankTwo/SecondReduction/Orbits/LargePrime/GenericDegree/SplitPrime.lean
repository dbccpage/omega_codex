import Gln.GaussianModel.RankTwo.Planes.Polynomials.Frame
import Gln.GaussianModel.RankTwo.Planes.Basic

noncomputable section
namespace RankTwoForms.Integers.Orbits.Sharp
open GaussianFoundations Maass Planes NumberField
open GaussianFoundations.Motives (Qbar)

structure Frac where
  val : Fld
  (num den : FldInt)
  mul_den : val * den = num
  coprime : IsCoprime (auxMu * num) den
  one_le (v) : 1 ≤ ‖toArch den v‖

namespace Frac
instance : Coe Frac Qbar := ⟨fun z => datum.emb z.val⟩
variable (z : Frac)

theorem den_ne : z.den ≠ 0 := fun h => (z.one_le (Classical.arbitrary _)).not_gt (by simp [h])
theorem emb_ne : intEmb z.den ≠ 0 := by simpa [intEmb] using z.den_ne
theorem emb_mul : (z : Qbar) * intEmb z.den = intEmb z.num := (map_mul ..).symm.trans (congrArg datum.emb z.mul_den)

end Frac

theorem house_le_norm (x : Fld) : house x ≤ ‖toArch x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun φ => (norm_toArch_apply x (.mk φ)).ge.trans (ArchOf.norm_apply_le ..)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {V : L.Div} {p : SplitPrime} {θ : ℝ} {x y : Fld}

theorem abs_le_one (h : ‖p.toPadic x‖ ≤ 1) : Spot.abs (some p.ideal) x ≤ 1 := by
  have key {n d : FldInt} (m : d ∉ p.ideal.asIdeal) (e : x * d = n) : Spot.abs (some p.ideal) x ≤ 1 := by
    have a : HeightOneSpectrum.adicAbv Fld p.ideal d = 1 := (p.ideal.adicAbv_coe_eq_one_iff _ d).2 m
    have b : HeightOneSpectrum.adicAbv Fld p.ideal n ≤ 1 := p.ideal.adicAbv_coe_le_one _ n
    rwa [← e, map_mul, a, mul_one] at b
  obtain ⟨n, d, e | e⟩ := p.ideal.exists_primeCompl_mul_eq_or_mul_eq x
  · exact key d.2 e
  refine key (fun m => d.2 (p.residue_eq_zero.2 ?_)) e
  rw [show (d.1 : Fld) = x * n from e.symm, map_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt (p.residue_eq_zero.1 m)

theorem norm_div_le (h : ‖p.toPadic x‖ < 1) : ‖p.toPadic (x / p.1)‖ ≤ 1 := by
  rw [map_div₀, norm_div, map_natCast]
  exact div_le_one_of_le₀ (by simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one (p.toPadic x) (-1)).2 (by simpa)) (norm_nonneg _)

theorem exists_class (h : ‖p.toPadic x‖ ≤ 1) : ∃ j : Fin p.1, ‖p.toPadic (x - (j : ℕ))‖ < 1 :=
  have ⟨j, l, m⟩ := PadicInt.exists_mem_range (p := p.1) ⟨_, h⟩
  ⟨⟨j, l⟩, by rw [map_sub, map_natCast]; exact PadicInt.mem_nonunits.1 m⟩

theorem Frac.norm_le (z : Frac) (h : ‖p.toPadic z.den‖ = 1) : ‖p.toPadic z.val‖ ≤ 1 := by simpa [← z.mul_den, h] using p.norm_int_le z.num

variable (W) in
structure Local (p : SplitPrime) (θ : ℝ) (V : L.Div) : Prop where
  pos : 0 < θ
  modulus : Modulus W V
  le : V ≤ powerAt W datum.emb p.ideal θ

namespace Local

theorem split (h : 0 < θ) : Local W p θ (powerAt W datum.emb p.ideal θ) := ⟨h, modulus_powerAt h, le_rfl⟩
theorem ray {p : RayPrime} (h : 0 < θ) : Local W p.split θ (power W p θ) := ⟨h, modulus_power h, p.ideal_split ▸ power_le_powerAt h.le⟩
theorem fact (h : Local W p θ V) : Fact (W.infty ⊓ V = 0) := let ⟨_, _, l⟩ := h.modulus.finite; fact_infty_of_sum h.modulus.nonneg l
theorem powers (h : Local W p θ V) (l : ‖p.toPadic x‖ ≤ 1) : Powers (W.Integral V) (datum.emb x) := .of_abs _ h.modulus.nonneg h.le (abs_le_one l)

theorem distinct (h : Local W p θ V) (l : ‖p.toPadic (x - y)‖ = 1) : Distinct (W.Integral V) (datum.emb x) (datum.emb y) :=
  ⟨datum.emb.injective.ne (by rintro rfl; simp at l), by rw [← map_sub, ← map_inv₀]; exact h.powers (by rw [map_inv₀, norm_inv, l, inv_one])⟩

theorem unit (h : Local W p θ V) (l : ‖p.toPadic x‖ = 1) : Distinct (W.Integral V) (datum.emb x) 0 := map_zero datum.emb ▸ h.distinct (by rwa [sub_zero])

theorem kills {Q : Width τ} [Q.Linear] (Φ : Frame W Q) (h : Local W p (θ * Q.scale) V) (z : 0 ≤ θ) : (Φ.mod V).Kills fun i => (p.1 : Qbar) ^ Q.len θ i := by
  have := h.fact
  simpa only [mul_one] using Φ.kills_prime ⟨p.1, p.2⟩ h.modulus.1 z (h.le.trans (by
    rw [powerAt, p.absNorm_ideal]
    exact smul_le_smul_of_nonneg_left (div_le_part.trans (part_le_splitting (p.mem_ideal.2 (by simp)))) (mul_nonneg h.pos.le (Real.log_natCast_nonneg _)))) .one

theorem cases (h : Local W p θ V) (z : Frac) : ∃ y, Powers (W.Integral V) y ∧ (intEmb z.den = p.1 * y ∨ ∃ j : Fin p.1, (z : Qbar) = (j : ℕ) + p.1 * y) := by
  have n : (p.1 : Qbar) ≠ 0 := mod_cast p.2.ne_zero
  obtain l | l := (p.norm_int_le z.den).lt_or_eq
  · exact ⟨_, h.powers (norm_div_le l), .inl (by simp [mul_div_cancel₀ _ n, intEmb])⟩
  obtain ⟨j, l⟩ := exists_class (z.norm_le l)
  exact ⟨_, h.powers (norm_div_le l), .inr ⟨j, by simp [mul_div_cancel₀ _ n]⟩⟩

end Local
end RankTwoForms.Integers.Orbits.Sharp
