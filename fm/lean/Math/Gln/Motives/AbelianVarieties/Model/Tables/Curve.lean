import Gln.Motives.AbelianVarieties.Model.Tables.FiniteCover
import Gln.Motives.AbelianVarieties.Model.Tables.Strip
import Gln.Motives.AbelianVarieties.Covers.Curve.Horizontal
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

namespace Deck
variable (D : Deck Zn c γ r A) {B B' : Strip G} {p : Nat.Primes} {w cost : ℝ}

omit [Fintype G] in
theorem isOpen_hue_set (u) : IsOpen (D.hue u) := D.locConst {x | ∃ g, r g = 1 ∧ x = D.s (g * u.frob * g⁻¹)}

omit [Fintype G] in
theorem part_eq {u : AlgebraicPrime} (h : u.p.Prime) (a) : D.part u a = max a 0 • (D.θ ⟨u.p, h⟩ ⁻¹' D.hue u).indicator (c.ord ⟨u.p, h⟩) := dite_eq_left h

omit [Fintype G] in
theorem regular_part {u : AlgebraicPrime} (m : u.p ∈ A) (a) : c.Regular (D.part u a) := by
  have := D.tied.arith
  rw [D.part_eq (D.good m).1]
  exact AbelianMotives.Cloth.regular_colour (D.isFrob (q := ⟨u.p, (D.good m).1⟩) m) (D.isOpen_hue_set u).measurableSet (le_max_right ..)

theorem curve_eq {u : AlgebraicPrime} (m : u.p ∈ A) (a) :
    D.table.curve u a = (c.factor 1).van (⟨D.part u a, D.regular_part m a⟩ : c.regulars) := dite_eq_left (D.regular_part m a)

theorem ht_curve (u a) : extendedHeight (D.table.curve u a) = 0 := by
  by_cases h : c.Regular (D.part u a)
  · rw [show D.table.curve u a = _ from dite_eq_left h]
    exact GaussianFoundations.Flag.eheight_eq_zero.2 ((c.factor 1).neutral_van _)
  · rw [show D.table.curve u a = _ from dite_eq_right h]
    exact GaussianFoundations.Flag.eheight_top

theorem curve_anti {u : AlgebraicPrime} (m : u.p ∈ A) : Antitone (D.table.curve u) := fun a b l => by
  rw [D.curve_eq m, D.curve_eq m]
  refine AbelianMotives.Cloth.van_anti (.of_forall fun v => ?_)
  show D.part u a v ≤ D.part u b v
  rw [D.part_eq (D.good m).1, D.part_eq (D.good m).1]
  exact mul_le_mul_of_nonneg_right (max_le_max_right 0 l) (indicator_nonneg (fun _ _ => GaussianFoundations.Crossings.ord_nonneg ..) v)

theorem real_preimage_hue_le_localDegree {u : AlgebraicPrime} (m : u.p ∈ A) (h : u.p.Prime) :
    (above c ⟨u.p, h⟩).real (D.θ ⟨u.p, h⟩ ⁻¹' D.hue u) ≤ localDegree r u := by
  have l : 5 ≤ (⟨u.p, h⟩ : Nat.Primes).val := (D.good m).2
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_trans (measure_mono fun v (⟨g, _, e⟩ : ∃ g, r g = 1 ∧ g • u = v) => show v.p = u.p from e ▸ rfl) (AlgebraicPrime.volume_over_le u.p))) ?_
  refine (measure_mono_ae ?_).trans (((D.tied.measurePreserving_underlyingPrime l).measure_preimage_le _).trans
    ((AlgebraicPrime.volume_restrict (.inr h)).symm.le.trans Measure.restrict_le_self _))
  filter_upwards [D.tied.ae_above D.ae_colour l] with v k ⟨g, one, e⟩
  have p : (Zn.pri (rationalPrimeOfIndex u.p, v)).p = u.p := (Zn.divisor_underlyingPrime_p _).trans (natOf_rpOf_of_prime (.inr h))
  have f := AlgebraicPrime.isFrob_frob (v := Zn.pri (rationalPrimeOfIndex u.p, v)) (p.symm ▸ h)
  obtain ⟨g', one', e'⟩ := D.det (u := g • u) m p ((AlgebraicPrime.isFrob_frob h).conj g) f (e.symm.trans (k ⟨u.p, h⟩ _ m p f))
  exact ⟨g' * g, by rw [map_mul, one, one', one_mul], (mul_smul ..).trans e'⟩

theorem real_above (q : Nat.Primes) {S : Set L.Place} (s : MeasurableSet S) : (above c q).real S = ∫ v, S.indicator (c.ord q) v := by
  rw [integral_indicator s, above, Measure.real, withDensity_apply _ s, integral_eq_lintegral_of_nonneg_ae
    (.of_forall (GaussianFoundations.Crossings.ord_nonneg c q)) (GaussianFoundations.Crossings.measurable_ord c q).aestronglyMeasurable]

theorem len_curve {u : AlgebraicPrime} {a} (m : u.p ∈ A) (n : 0 ≤ a) : 1 - localDegree r u * a ≤ GaussianFoundations.rk (D.table.curve u a) := by
  have h := (D.good m).1
  have k : _ = max (_ - ∫ v, D.part u a v) 0 := (c.factor 1).rk_van (⟨_, D.regular_part m a⟩ : c.regulars)
  have s := (D.isFrob (q := ⟨u.p, h⟩) m).1 (D.isOpen_hue_set u).measurableSet
  have e : ∫ v, D.part u a v = a * (above c ⟨u.p, h⟩).real (D.θ ⟨u.p, h⟩ ⁻¹' D.hue u) := by
    rw [D.part_eq h, max_eq_left n]
    exact (integral_const_mul ..).trans (congrArg _ (real_above _ s).symm)
  rw [AbelianMotives.Cloth.width_one, one_mul, e] at k
  rw [D.curve_eq m, k, mul_comm]
  exact le_max_of_le_left (sub_le_sub_left (mul_le_mul_of_nonneg_left (D.real_preimage_hue_le_localDegree m h) n) 1)

omit [Fintype G] in
theorem κ_pow (x : D.Z') (n : ℕ) : D.κ (x ^ (Nat.card D.G' * n + 1)) = D.κ x := by
  rw [map_pow, pow_succ, pow_mul, pow_card_eq_one', one_pow, one_mul]

omit [Fintype G] in
theorem conj_mem_hue_of_mem_cell {u : AlgebraicPrime} {g x z} (e : r g = B.σ) (k : D.κ x = D.s (g * u.frob * g⁻¹)) (m : z ∈ D.cell B) :
    z * x * z⁻¹ ∈ D.hue u := by
  obtain ⟨y, rfl⟩ := D.pr.surjective z
  have a := m.2
  rw [D.kappa_projection, D.down_s] at a
  refine ⟨γ y * g, by rw [map_mul, a, e, inv_mul_cancel], ?_⟩
  rw [map_mul, map_mul, map_inv, D.kappa_projection, k]
  simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]

theorem ae_curve_vanish : ∀ᵐ ω ∂allPlaces Zn.D, ∀ (u : AlgebraicPrime) (g) (B : Strip G) (a Δ), u.p ∈ A → B.Ok → r g = B.σ → g • u = Zn.pri ω →
    B.h * log u.p ≤ 1 → 0 < Δ → Δ ≤ (a - B.h * log u.p) * exp B.lo →
    redTo Zn.D ω Δ (D.table.curve u a) ≤ redTo Zn.D ω Δ (D.table.ker B) := by
  have := D.tied.arith
  have key := D.ae_good fun q m => ae_all_iff.2 fun n : ℕ => ae_all_iff.2 fun S : Set D.G' =>
    AbelianMotives.Cloth.ae_kills_lift (D.isFrob m) (Nat.card D.G' * n).succ_ne_zero (D.locConst S).measurableSet
  filter_upwards [key, D.ae_colour, D.tied.ae_isRed] with ω key col red u g B a Δ m ok e sm thin pos le
  have h := (D.good m).1
  let q : Nat.Primes := ⟨u.p, h⟩
  have p : (Zn.pri ω).p = q := sm ▸ rfl
  obtain ⟨po, red⟩ := red q (D.good m).2 p
  have col := col q _ m p (sm ▸ (AlgebraicPrime.isFrob_frob h).conj g)
  have two : 0.6931471803 < log u.p := log_two_gt_d9.trans_le (log_le_log two_pos (GaussianFoundations.Crossings.two_le q))
  have n := ok.nonneg
  have ms := (D.isOpen_cell B).measurableSet
  have s z (i : z ∈ D.cell B) : D.Z'.pos z ∈ Icc B.lo (B.lo + 1 / 2) := ⟨i.1.1.le, by linarith [i.1.2, ok.short]⟩
  have lt : GaussianFoundations.Rules.mass (D.stripProfile B) < 1 := by
    have : volume.real (D.cell B) ≤ 1 / 2 := ENNReal.toReal_le_of_le_ofReal (by norm_num)
      ((measure_mono (t := {z | B.lo ≤ D.Z'.pos z ∧ D.Z'.pos z ≤ B.lo + 1 / 2}) s).trans_eq
        (by rw [D.Z'.volume_pos_mem_Icc, add_sub_cancel_left]))
    rw [stripProfile, AbelianMotives.Cloth.mass_lift ms]; nlinarith
  rw [D.curve_eq m]
  refine (red Δ pos).le (mul_pos pos po) (GaussianFoundations.Crossings.excTo_eq_zero.2 fun d l => ?_)
  have j : Filter.Tendsto (fun n : ℕ => (((u.p : ℝ)) ^ (Nat.card D.G' * n + 1))⁻¹) Filter.atTop (nhds 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 h.one_lt)).comp (Filter.tendsto_atTop_mono
      (fun n => (Nat.le_mul_of_pos_left n Nat.card_pos).trans (Nat.le_succ _)) Filter.tendsto_id)).inv_tendsto_atTop
  have j' := (((((j.const_add 1).mul_const (B.h * log u.p)).const_sub a).mul_const (exp B.lo)).mul_const (c.ord q ω.2)).eventually
    (lt_mem_nhds (show d < _ by rw [add_zero, one_mul]; exact l.2.trans_le (mul_le_mul_of_nonneg_right le po.le)))
  obtain ⟨i, big⟩ := j'.exists
  have lo := sub_pos.1 (pos_of_mul_pos_left (pos_of_mul_pos_left (l.1.trans_lt big) po.le) (exp_pos _).le)
  have k := key q m p i {x | ∃ g, r g = 1 ∧ x = D.s (g * u.frob * g⁻¹)} a B.h B.lo (D.cell B) ms n
    (fun z i => ⟨(s z i).1, (s z i).2.trans (by show _ ≤ _ + log u.p; linarith)⟩)
    (fun z t => D.conj_mem_hue_of_mem_cell e ((D.κ_pow _ i).trans col) t) lo
  have E : a • {v | D.θ q v ^ (Nat.card D.G' * i).succ ∈ D.κ ⁻¹' {x | ∃ g, r g = 1 ∧ x = D.s (g * u.frob * g⁻¹)}}.indicator (c.ord q) =
      D.part u a := by
    rw [D.part_eq h, max_eq_left (lo.le.trans' (by positivity))]
    congr 2
    ext v
    simp only [mem_ofPred_eq, mem_preimage, Nat.succ_eq_add_one, D.κ_pow]
    rfl
  rw [E] at k
  exact GaussianFoundations.Crossings.excTo_eq_zero.1 (AbelianMotives.Cloth.excTo_of_kills (J := ⟨_, D.regular_part m a⟩)
    (AbelianMotives.Cloth.profile_lift ms s n) lt k) d ⟨l.1, big⟩

end Deck

end ShtukaTheory.ModelOverPrimes
