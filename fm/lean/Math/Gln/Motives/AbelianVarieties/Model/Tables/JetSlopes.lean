import Gln.Motives.AbelianVarieties.Model.Tables.Strip
import Gln.Motives.AbelianVarieties.Covers.Curve.Twist
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real Scaling Set
open AbelianMotives.Cloth (IsRed Drawn InPeriod above fil kf lift)
open GaussianFoundations (Lin Sheaves Places Flow Bdl)
open GaussianFoundations.Rules (IsOpenProfile)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Onto RegularPlace redAt)
open GaussianFoundations.Crossings (IsFrob Arith)
open GaussianFoundations.Integers (PrimePlace placesOver)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {𝒵 : Flow} {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}
  {G : Type} [Group G] [Fintype G] {r : GalQ →* G} {A : Finset ℕ}

open GaussianFoundations (ht rk) in
theorem le_ht [Arith c] {p : Nat.Primes} (d : Drawn c p) {ξ h w : ℝ} {B : 𝒵 → ℝ} (b : InPeriod p ξ h B) (l : h * log p.val ≤ w) (l' : w ≤ 1)
    {R : L.Sub Unit} (bd : Bdl R) (lo : kf c p B w ≤ R) (hi : R ≤ fil c p w) :
    (w - GaussianFoundations.Rules.mass B - h * log p.val) * exp ξ * (w - rk R) ≤ ht R := by
  have m0 := GaussianFoundations.Rules.mass_nonneg b.profile
  have mw := b.mass_le.trans l
  have hw : w ∈ Icc (0 : ℝ) 1 := ⟨m0.trans mw, l'⟩
  have hm : GaussianFoundations.Rules.mass B ∈ Icc (0 : ℝ) 1 := ⟨m0, mw.trans l'⟩
  have van := AbelianMotives.Cloth.ae_above_iff.1 ((AbelianMotives.Cloth.ae_vanish d).and d.ae_regular)
  have sub := AbelianMotives.Cloth.fil_mono (c := c) p mw
  have r1 := AbelianMotives.Cloth.rk_kf (c := c) (p := p) b.profile hw
  have r2 := AbelianMotives.Cloth.rk_kf (c := c) (p := p) b.profile hm
  have r3 := AbelianMotives.Cloth.rk_fil (c := c) (p := p) hm
  have r4 := AbelianMotives.Cloth.rk_fil (c := c) (p := p) hw
  have e : kf c p B w ⊓ fil c p (GaussianFoundations.Rules.mass B) = kf c p B (GaussianFoundations.Rules.mass B) := by rw [kf, inf_assoc, inf_eq_right.2 sub, kf]
  have n := AbelianMotives.Cloth.neutral_fil (c := c) p (GaussianFoundations.Rules.mass B)
  rw [min_eq_right mw] at r1
  rw [min_self] at r2
  generalize GaussianFoundations.Rules.mass B = m at *
  obtain ⟨Δ, eq⟩ : ∃ Δ, Δ = (w - m - h * log p.val) * exp ξ := ⟨_, rfl⟩
  rw [← eq]
  have rR : rk R ≤ w := r4 ▸ GaussianFoundations.rk_mono hi
  obtain neg | pos := le_or_gt Δ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg neg (sub_nonneg.2 rR)).trans (GaussianFoundations.ht_nonneg bd)
  have r5 : rk (R ⊓ fil c p m) ≤ rk R + m - w := by
    have a := GaussianFoundations.rk_sup_add_inf (kf c p B w) (fil c p m)
    have a' := GaussianFoundations.rk_sup_add_inf R (fil c p m)
    have := GaussianFoundations.rk_mono (sup_le_sup_right lo (fil c p m))
    rw [e] at a
    linarith
  obtain ⟨δ, i, z, le, k⟩ := GaussianFoundations.Motives.cost_lengthBound_inf bd n.1
  have : ∫ v, Δ * (w - rk R) * c.ord p v ≤ ∫ v, δ v := by
    refine integral_mono_ae ((GaussianFoundations.Crossings.integrable_ord c p).const_mul _) i ?_
    filter_upwards [van, z, k] with v van z k
    obtain o | o := le_or_gt (c.ord p v) 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg pos.le (sub_nonneg.2 rR)) o).trans z
    obtain ⟨van, reg⟩ := van o
    have red := isRed_redAt reg (mul_pos pos o)
    have s := (red.le (mul_pos pos o) (van ξ h B m w Δ b m0 l' pos eq.le)).trans (GaussianFoundations.Flag.Map.mono _ lo)
    refine le_trans ?_ (k reg _ (mul_pos pos o))
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos pos o).le
    erw [inf_eq_right.2 s]
    erw [GaussianFoundations.Spec.rk_eq]
    linarith
  rw [integral_const_mul, GaussianFoundations.Crossings.integral_ord, mul_one] at this
  linarith [n.2, GaussianFoundations.ht_nonneg (Bdl.inf bd n.1), GaussianFoundations.ht_nonneg (Bdl.sup bd n.1)]

theorem Deck.StripEnergyBound.gentle {D : Deck Zn c γ r A} {cost : ℝ} (k : D.StripEnergyBound cost) (c0 : 0 ≤ cost) {p : Nat.Primes} {B : Strip G} {w : ℝ}
    (m : p.val ∈ A) (ok : B.Ok) (lt : B.lo < B.hi) (l : B.h * logPrime p ≤ w) (l' : w ≤ 1) :
    Gentle (kf c p (D.stripProfile B) w) (fil c p w) (w * exp B.lo)
      (B.mass * exp B.lo * (2 * (B.hi - B.lo + B.h * (cost * log (2 / (B.hi - B.lo)) + logPrime p)))) := by
  have := D.tied.arith
  intro R bd lo hi
  have b := D.inPeriod_stripProfile ok p
  have a := le_ht (D.tied.drawn (D.good m).2) b l l' bd lo hi
  have m0 := GaussianFoundations.Rules.mass_nonneg b.profile
  have mw := b.mass_le.trans l
  rw [D.mass_stripProfile ok] at a m0 mw
  have hk := (k.ht_kf (p := p) ok (m0.trans mw) l').2
  have lk : GaussianFoundations.rk (kf c p (D.stripProfile B) w) = w - B.mass := D.len_ker ok mw l'
  have x0 : w - B.mass ≤ GaussianFoundations.rk R := lk ▸ FiniteCoverTheory.Flags.rk_monotone lo
  rw [max_eq_left (sub_nonneg.2 mw)] at hk
  rw [lk]
  change (w - B.mass - B.h * logPrime p) * exp B.lo * (w - GaussianFoundations.rk R) ≤ _ at a
  have i0 := sub_pos.2 lt
  have nu : B.comass ≤ B.mass * exp B.lo * (1 + (B.hi - B.lo)) := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := B.hi - B.lo) (by rw [abs_of_pos i0]; linarith [ok.short]))).2
    have e : exp B.hi = exp B.lo * exp (B.hi - B.lo) := by rw [← exp_add]; ring_nf
    rw [Motives.Strip.comass, Motives.Strip.mass, e, div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg ok.nonneg (exp_pos B.lo).le)]
  have lg : 0 ≤ cost * B.h * log (2 / (B.hi - B.lo)) :=
    mul_nonneg (mul_nonneg c0 ok.nonneg) (log_nonneg ((one_le_div i0).2 (by linarith [ok.short])))
  have hp : 0 ≤ B.h * logPrime p := mul_nonneg ok.nonneg (AbelianMotives.logPrime_pos p).le
  have sh := ok.short
  have e0 := (exp_pos B.lo).le
  replace hk := hk.trans (mul_le_mul_of_nonneg_right nu (add_nonneg (sub_nonneg.2 mw) lg))
  rw [mul_add B.h, ← mul_assoc B.h, mul_comm B.h cost]
  generalize cost * B.h * log (2 / (B.hi - B.lo)) = E at *
  generalize B.h * logPrime p = P at *
  generalize B.hi - B.lo = ι at *
  generalize exp B.lo = e at *
  generalize B.mass = μ at *
  obtain ⟨x, hx⟩ : ∃ x, GaussianFoundations.rk R = w - μ + x := ⟨GaussianFoundations.rk R - (w - μ), by ring⟩
  rw [hx] at a x0 ⊢
  have x1 : 0 ≤ x := by linarith
  have me := mul_nonneg m0 e0
  nlinarith [mul_nonneg me x1, mul_nonneg (mul_nonneg hp e0) x1, mul_nonneg me hp, mul_nonneg (mul_nonneg me i0.le) (by linarith : 0 ≤ 2 - (w - μ)),
    mul_nonneg (mul_nonneg me lg) (by linarith : 0 ≤ 1 - ι)]

end ShtukaTheory.ModelOverPrimes
