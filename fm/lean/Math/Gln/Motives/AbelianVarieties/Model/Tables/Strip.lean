import Gln.Motives.AbelianVarieties.Model.Tables.Defs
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

theorem exists_pos_zero {χ : 𝒵 →* G} (s : Function.Surjective χ) (σ : G) : ∃ g, 𝒵.pos g = 0 ∧ χ g = σ := by
  obtain ⟨z, rfl⟩ := s σ
  refine ⟨𝒵.phase z, 𝒵.pos_phase z, ?_⟩
  have n : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [𝒵.phase_apply, map_mul, ← mul_div_cancel₀ (-𝒵.pos z) n, 𝒵.real_nat_mul, map_pow, pow_card_eq_one, one_mul]

theorem integral_fibre {χ : 𝒵 →* G} (s : Function.Surjective χ) (m : ∀ σ, MeasurableSet {z | χ z = σ}) {f : ℝ → ℝ} (i : Integrable f)
    (σ : G) : ∫ z, {z | χ z = σ}.indicator (fun z => f (𝒵.pos z)) z = (∫ x, f x) / Fintype.card G := by
  have n : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have i' : Integrable fun z => f (𝒵.pos z) := 𝒵.measurePreserving_pos.integrable_comp_of_integrable i
  have same τ : ∫ z, {z | χ z = τ}.indicator (fun z => f (𝒵.pos z)) z = ∫ z, {z | χ z = σ}.indicator (fun z => f (𝒵.pos z)) z := by
    obtain ⟨g, p, e⟩ := exists_pos_zero s (τ * σ⁻¹)
    rw [← integral_mul_left_eq_self _ g]
    refine congrArg _ (funext fun z => ?_)
    have : χ (g * z) = τ ↔ χ z = σ := by
      rw [map_mul, e, mul_assoc, mul_eq_left, inv_mul_eq_one, eq_comm]
    by_cases k : χ z = σ
    · rw [indicator_of_mem (s := {z | χ z = τ}) (this.2 k), indicator_of_mem (s := {z | χ z = σ}) k, 𝒵.pos_mul, p, zero_add]
    · rw [indicator_of_notMem (s := {z | χ z = τ}) (mt this.1 k), indicator_of_notMem (s := {z | χ z = σ}) k]
  have all : ∫ x, f x = ∑ τ, ∫ z, {z | χ z = τ}.indicator (fun z => f (𝒵.pos z)) z := by
    rw [← integral_finsetSum _ fun τ _ => i'.indicator (m τ)]
    conv_lhs => rw [← 𝒵.measurePreserving_pos.map_eq]
    rw [integral_map 𝒵.measurable_pos.aemeasurable (𝒵.measurePreserving_pos.map_eq.symm ▸ i.1)]
    refine congrArg _ (funext fun z => ?_)
    rw [Finset.sum_eq_single (χ z) (fun τ _ k => indicator_of_notMem (s := {z | χ z = τ}) k.symm _) (by simp),
      indicator_of_mem (s := {y | χ y = χ z}) rfl]
  rw [all, Finset.sum_congr rfl fun τ _ => same τ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ n]

namespace Deck
variable (D : Deck Zn c γ r A) {B B' : Strip G} {p : Nat.Primes} {w cost : ℝ}

theorem isOpen_cell (B) : IsOpen (D.cell B) :=
  (isOpen_Ioo.preimage D.Z'.continuous_pos).inter ((D.locConst.comp D.down).isOpen_fiber _)

theorem pos_cell {z} (m : z ∈ D.cell B) : D.Z'.pos z ∈ Icc B.lo B.hi := Ioo_subset_Icc_self m.1

theorem isOpenProfile_stripProfile (n : 0 ≤ B.h) : IsOpenProfile (D.stripProfile B) := AbelianMotives.Cloth.open_lift (D.isOpen_cell B) (fun _ => D.pos_cell) n

theorem isProfile_stripProfile (n : 0 ≤ B.h) : GaussianFoundations.IsProfile (D.stripProfile B) := (D.isOpenProfile_stripProfile n).profile

omit [Fintype G] in
theorem surjective_colour : Function.Surjective (D.down.comp D.κ) := fun σ => by
  obtain ⟨g, rfl⟩ := D.onto σ
  obtain ⟨z, rfl⟩ := D.tied.surjective g
  exact ⟨D.pr z, (congrArg D.down (D.kappa_projection z)).trans (D.down_s _)⟩

theorem integral_cell (l : B.lo ≤ B.hi) {f : ℝ → ℝ} (k : Continuous f) :
    ∫ z, (D.cell B).indicator (fun z => f (D.Z'.pos z)) z = (∫ x in B.lo..B.hi, f x) / Fintype.card G := by
  have i : Integrable ((Ioo B.lo B.hi).indicator f) :=
    (integrable_indicator_iff measurableSet_Ioo).2 (k.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  rw [intervalIntegral.integral_of_le l, integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_fibre D.surjective_colour (fun σ => ((D.locConst.comp D.down).isOpen_fiber σ).measurableSet) i B.σ⁻¹]
  refine congrArg _ (funext fun z => ?_)
  by_cases a : D.Z'.pos z ∈ Ioo B.lo B.hi <;> by_cases b : D.down (D.κ z) = B.σ⁻¹ <;>
    simp only [cell, indicator, mem_ofPred_eq, MonoidHom.comp_apply, a, b, and_self, and_true, and_false, ↓reduceIte]

theorem volume_cell (l : B.lo ≤ B.hi) : volume.real (D.cell B) = (B.hi - B.lo) / Fintype.card G := by
  have := D.integral_cell l (continuous_const (y := 1))
  rw [integral_indicator_const _ (D.isOpen_cell B).measurableSet, intervalIntegral.integral_const] at this
  simpa using this

theorem mass_stripProfile (ok : B.Ok) : GaussianFoundations.Rules.mass (D.stripProfile B) = B.mass := by
  rw [stripProfile, AbelianMotives.Cloth.mass_lift (D.isOpen_cell B).measurableSet, D.volume_cell ok.le, Motives.Strip.mass, mul_div_assoc]

theorem comass_stripProfile (ok : B.Ok) : GaussianFoundations.Rules.comass (D.stripProfile B) = B.comass := by
  have := D.integral_cell ok.le continuous_exp
  rw [integral_exp, ← D.pr.measurePreserving.map_eq, integral_map D.pr.measurePreserving.aemeasurable
    (D.Z'.continuous_pos.rexp.measurable.indicator (D.isOpen_cell B).measurableSet).aestronglyMeasurable] at this
  rw [Motives.Strip.comass, mul_div_assoc, ← this, ← integral_const_mul, GaussianFoundations.Rules.comass]
  refine congrArg _ (funext fun z => ?_)
  show exp (𝒵.pos z) * (D.cell B).indicator (fun _ => B.h) (D.pr z) = B.h * (D.cell B).indicator (fun y => exp (D.Z'.pos y)) (D.pr z)
  by_cases a : D.pr z ∈ D.cell B
  · rw [indicator_of_mem a, indicator_of_mem a, D.pr.pos_hom, mul_comm]
  · rw [indicator_of_notMem a, indicator_of_notMem a, mul_zero, mul_zero]

theorem inPeriod_stripProfile (ok : B.Ok) (p) : InPeriod p B.lo B.h (D.stripProfile B) := by
  refine AbelianMotives.Cloth.inPeriod_lift (D.isOpen_cell B).measurableSet (fun z m => ⟨m.1.1.le, m.1.2.le.trans ?_⟩) ok.nonneg
  have : log 2 ≤ log (p.val : ℝ) := log_le_log two_pos (mod_cast p.2.two_le)
  exact (by linarith [ok.short, log_two_gt_d9] : B.hi ≤ B.lo + log (p.val : ℝ))

theorem ker_anti (ok : B.Ok) (ok' : B'.Ok) (e : B.σ = B'.σ) (lo : B.lo ≤ B'.lo) (hi : B'.hi ≤ B.hi) (h : B'.h ≤ B.h) :
    D.table.ker B ≤ D.table.ker B' :=
  (c.factor 1).K_anti (D.isProfile_stripProfile ok'.nonneg) (D.isProfile_stripProfile ok.nonneg)
    (AbelianMotives.Cloth.lift_mono (fun _ m => ⟨Ioo_subset_Ioo lo hi m.1, m.2.trans (congrArg _ e.symm)⟩) ok.nonneg h)

omit [Group G] in
theorem _root_.Motives.Strip.Ok.mass_nonneg' (ok : B.Ok) : 0 ≤ B.mass :=
  div_nonneg (mul_nonneg ok.nonneg (sub_nonneg.2 ok.le)) (Nat.cast_nonneg _)

omit [Group G] in
theorem _root_.Motives.Strip.Ok.comass_nonneg' (ok : B.Ok) : 0 ≤ B.comass :=
  div_nonneg (mul_nonneg ok.nonneg (sub_nonneg.2 (exp_le_exp.2 ok.le))) (Nat.cast_nonneg _)

theorem len_ker (ok : B.Ok) (m : B.mass ≤ w) (l : w ≤ 1) : GaussianFoundations.rk (D.table.ker B ⊓ D.table.fil p w) = w - B.mass := by
  have := D.tied.arith
  rw [ker_inf_fil]
  refine (AbelianMotives.Cloth.rk_kf (D.isProfile_stripProfile ok.nonneg) ⟨ok.mass_nonneg'.trans m, l⟩).trans ?_
  rw [D.mass_stripProfile ok, min_eq_right m]

variable {D}

theorem StripEnergyBound.ht_kf (k : D.StripEnergyBound cost) (ok : B.Ok) (n : 0 ≤ w) (l : w ≤ 1) : Bdl (kf c p (D.stripProfile B) w) ∧
    GaussianFoundations.ht (kf c p (D.stripProfile B) w) ≤ B.comass * (max (w - B.mass) 0 + cost * B.h * log (2 / (B.hi - B.lo))) := by
  have _ := n
  have := D.tied.arith
  have a := AbelianMotives.Cloth.ht_kf (p := p) (k B ok).1 l
  rw [D.mass_stripProfile ok, D.comass_stripProfile ok] at a
  exact ⟨a.1, by linarith [a.2, (k B ok).2]⟩

theorem ker_eq_kf (p) : D.table.ker B = kf c p (D.stripProfile B) 1 := by
  rw [kf, AbelianMotives.Cloth.fil_one, inf_top_eq]; rfl

theorem StripEnergyBound.bundle_table_ker (k : D.StripEnergyBound cost) (ok : B.Ok) : Bdl (D.table.ker B) := by
  rw [ker_eq_kf ⟨2, Nat.prime_two⟩]
  exact (k.ht_kf ok zero_le_one le_rfl).1

theorem StripEnergyBound.ht_ker (k : D.StripEnergyBound cost) (ok : B.Ok) :
    extendedHeight (D.table.ker B) ≤ .ofReal (B.comass * (1 + cost * B.h * log (2 / (B.hi - B.lo)))) := by
  rw [GaussianFoundations.Flag.eht_eq_ofReal_of_finiteHeight (k.bundle_table_ker ok), ker_eq_kf ⟨2, Nat.prime_two⟩]
  refine ENNReal.ofReal_le_ofReal ((k.ht_kf ok zero_le_one le_rfl).2.trans (mul_le_mul_of_nonneg_left ?_ ok.comass_nonneg'))
  linarith [max_le (sub_le_self 1 ok.mass_nonneg') zero_le_one]

end Deck

end ShtukaTheory.ModelOverPrimes
