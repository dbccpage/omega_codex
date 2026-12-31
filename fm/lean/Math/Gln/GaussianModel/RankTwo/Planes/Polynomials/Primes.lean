import Gln.GaussianModel.RankTwo.Planes.Directions
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Main

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Real NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar)
open NumberField.HeightOneSpectrum (adicAbv adicAbv_natCast_le_one)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {V : L.Div} {p : RayPrime} {θ t : ℝ} {n : τ → ℕ}

theorem eventually_pow_le {x c : ℝ} (r : (Width.N τ).Ratio n θ) (z : 0 ≤ x) (l : x ≤ exp t) (k : θ * t < c) : ∀ᶠ i in τ.𝒰, x ^ n i ≤ exp (c * τ.N i) := by
  filter_upwards [(Tendsto.mul_const t r).eventually_le_const k, τ.tendsto_N.eventually_gt_atTop 0] with i h p
  grw [l, ← exp_nat_mul, ← h]
  exact le_of_eq (congrArg exp (by simp [Width.N]; field))

theorem Depths.Divides.vanishes {D : Depths} {k x} (d : D.Divides k x) (r : (Width.N τ).Ratio n θ) : W.Vanishes (θ • depthDiv W D) fun i => intEmb x ^ n i := by
  have := AllFields.vanishes_of_abs (W := W) datum.emb (y := fun i => x ^ n i) (by simpa using Adm.pow _ (.of_ratio r)) (S := D.support) (d := (θ * D ·))
    (smul_nonneg (Width.ratio_nonneg _ r) (depthDiv_nonneg d.nonneg)) (by simp only [depthDiv_eq, Finset.smul_sum, smul_smul]; rfl) fun 𝔭 m c l => by
      simpa only [Spot.abs, map_pow] using eventually_pow_le r (apply_nonneg ..)
        (((d 𝔭).2 (Finsupp.mem_support_iff.1 m)).trans (mul_le_of_le_one_left (exp_nonneg _) (adicAbv_natCast_le_one ..))) (by simpa using l)
  simpa only [map_pow] using! this

theorem le_ideal (z : 0 ≤ V) (l : V ≤ power W p θ) : V ≤ (θ * log p) • (W.wide datum.emb).div (some p.ideal) := by
  have := divisor_degree_nonneg (z.trans l)
  rw [divisorDegree_power, le_div_iff₀ (mod_cast fldDeg_pos), zero_mul] at this
  simpa only [powerAt, p.absNorm_ideal] using l.trans (power_le_powerAt (nonneg_of_mul_nonneg_left this (log_prime_pos p)))

theorem le_splitting (z : 0 ≤ V) (l : V ≤ power W p θ) : V ≤ (θ * log p) • W.splitting.div p.rat := by
  have := divisor_degree_nonneg (z.trans l)
  rw [divisorDegree_power, le_div_iff₀ (mod_cast fldDeg_pos), zero_mul] at this
  exact l.trans (power_le (nonneg_of_mul_nonneg_left this (log_prime_pos p)))

variable (z : 0 ≤ V) (l : V ≤ power W p θ)
include z l

theorem infty_inf_power : W.infty ⊓ V = 0 := AllFields.infty_inf_of_le_prime z (le_splitting z l)

theorem integral_of_padic {y : τ → Fld} (a : Adm fun i => datum.emb (y i)) (h : ∀ᶠ i in τ.𝒰, ‖p.toPadic (y i)‖ ≤ 1) : W.Integral V fun i => datum.emb (y i) :=
  AllFields.integral_of_abs _ a (S := {p.ideal}) (d := fun _ => θ * log p) z (by simpa using le_ideal z l) fun _ m c o =>
    h.mono fun i h => by rw [Finset.mem_singleton.1 m, abs_ray]; exact h.trans (one_le_exp (by positivity))

theorem vanishes_of_padic {y : τ → Fld} (a : Adm fun i => datum.emb (y i)) (r : (Width.N τ).Ratio n θ) (h : ∀ᶠ i in τ.𝒰, ‖p.toPadic (y i)‖ ≤ (p : ℝ)⁻¹ ^ n i) :
    W.Vanishes V fun i => datum.emb (y i) :=
  AllFields.vanishes_of_abs _ a (S := {p.ideal}) (d := fun _ => θ * log p) z (by simpa using le_ideal z l) fun _ m c o => by
    filter_upwards [h, eventually_pow_le (x := (p : ℝ)⁻¹) (t := -log p) r (by positivity) (by rw [exp_neg, exp_log (prime_pos p)]) (by simpa using o)] with i h k
    rw [Finset.mem_singleton.1 m, abs_ray]; exact h.trans k

theorem vanishes_pow {y : Fld} (r : (Width.N τ).Ratio n θ) (h : ‖p.toPadic y‖ ≤ (p : ℝ)⁻¹) : W.Vanishes V fun i => datum.emb y ^ n i := by
  simpa using vanishes_of_padic z l (y := (y ^ n ·)) (by simpa using Adm.pow _ (.of_ratio r)) r (.of_forall fun i => by rw [map_pow, norm_pow]; gcongr)

theorem Powers.of_padic {y : Fld} (h : ‖p.toPadic y‖ ≤ 1) : Powers (W.Integral V) (datum.emb y) := .of_abs _ z (le_ideal z l) ((abs_ray p y).trans_le h)

theorem Distinct.of_padic {x y : Fld} (h : ‖p.toPadic (x - y)‖ = 1) : Distinct (W.Integral V) (datum.emb x) (datum.emb y) :=
  ⟨fun e => by simp [datum.emb.injective e] at h, by simpa using Powers.of_padic z l (y := (x - y)⁻¹) (by rw [map_inv₀, norm_inv, h, inv_one])⟩

theorem Distinct.of_residue {x y : FldInt} (h : p.residue x ≠ p.residue y) : Distinct (W.Integral V) (intEmb x) (intEmb y) :=
  .of_padic z l ((p.notMem_iff_norm (a := x - y)).1 (by rwa [p.mem_ideal, map_sub, sub_eq_zero]))

end RankTwoForms.Planes
