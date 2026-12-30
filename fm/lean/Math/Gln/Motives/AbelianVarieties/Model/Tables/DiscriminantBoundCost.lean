import Gln.Motives.AbelianVarieties.Model.Tables.Strip
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Main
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

theorem Tied.cost_exists_stripEnergyBound (t : Tied Zn c γ) : ∃ C : ℝ, ∀ K : Level, ∃ cost, 0 ≤ cost ∧ cost ≤ C * (1 + K.cost) ∧
    ∀ (G : Type) [Group G] [Fintype G] (r : GalQ →* G) (A) (D : Deck Zn c γ r A), (∀ g, r g = 1 ↔ g ∈ K.H) → D.StripEnergyBound cost := by
  obtain ⟨C, strips⟩ := GaussianFoundations.Motives.Conductors.Strips.out t.isMatch
  refine ⟨|C| * 2, fun K => ?_⟩
  obtain ⟨_, _, fix⟩ := GaussianFoundations.Motives.GalQ.fixedField_spec K.H.toSubgroup K.H.isOpen
  generalize IntermediateField.fixedField K.H.toSubgroup = E at *
  have one := GaussianFoundations.Motives.Arithmetic.one_le_genus E
  have up := GaussianFoundations.Motives.genus_le E K.S fun p m h => fix ▸ inertia_le h K.H.isOpen fun v σ e => K.unram v σ (e ▸ m)
  have deg : Module.finrank ℚ E = K.H.toSubgroup.index := by
    rw [← fix]; exact IntermediateField.finrank_eq_fixingSubgroup_index ..
  refine ⟨|C| * 2 * GaussianFoundations.Motives.genus E, by positivity, mul_le_mul_of_nonneg_left ?_ (by positivity), fun G _ _ r A D ker B ok => ?_⟩
  · rw [Level.cost, ← deg]; linarith
  by_cases pos : 0 < B.h ∧ B.lo < B.hi
  · obtain ⟨g, e⟩ := D.onto B.σ⁻¹
    have ι : 0 < B.hi - B.lo := sub_pos.2 pos.2
    have eq : D.stripProfile B = GaussianFoundations.Motives.constIndicatorProfile B.h {z | 𝒵.pos z ∈ Ioo B.lo (B.lo + (B.hi - B.lo)) ∧ g⁻¹ * γ z ∈ E.fixingSubgroup} := by
      refine congrArg (GaussianFoundations.Motives.constIndicatorProfile B.h) (Set.ext fun z => and_congr ?_ ?_)
      · rw [D.pr.pos_hom, add_sub_cancel]
      · rw [D.kappa_projection, D.down_s, fix, ← e]
        refine .trans ?_ (ker _)
        rw [map_mul, map_inv, inv_mul_eq_one, eq_comm]
    have k := strips E g B.lo B.h pos.1 _ ⟨ι, ok.short⟩
    simp only [← eq, D.comass_stripProfile ok] at k
    refine ⟨k.1, k.2.trans ?_⟩
    have n : 0 ≤ B.comass := div_nonneg (mul_nonneg ok.nonneg (sub_nonneg.2 (exp_le_exp.2 ok.le))) (Nat.cast_nonneg _)
    have a : 0 ≤ log (B.hi - B.lo)⁻¹ := log_nonneg ((one_le_inv₀ ι).2 (by linarith [ok.short]))
    have b : log (B.hi - B.lo)⁻¹ ≤ log (2 / (B.hi - B.lo)) :=
      log_le_log (inv_pos.2 ι) (by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right one_le_two ι.le)
    have d : 1 ≤ log (2 / (B.hi - B.lo)) := (le_log_iff_exp_le (by positivity)).2 <| exp_one_lt_d9.le.trans <|
      (le_div_iff₀ ι).2 (by linarith [ok.short])
    have h := ok.nonneg
    calc _ ≤ |C| * B.h * B.comass * (2 * GaussianFoundations.Motives.genus E * log (2 / (B.hi - B.lo))) :=
          mul_le_mul (by gcongr; exact le_abs_self C) (by nlinarith) (by linarith) (by positivity)
      _ = _ := by ring
  · have z : D.stripProfile B = 0 ∧ B.comass = 0 := by
      rcases not_and_or.1 pos with k | k
      · have e := le_antisymm (not_lt.1 k) ok.nonneg
        exact ⟨by rw [Deck.stripProfile, e]; exact indicator_zero' _, by rw [Motives.Strip.comass, e, zero_mul, zero_div]⟩
      · exact ⟨funext fun z => indicator_of_notMem (s := D.pr ⁻¹' D.cell B) (fun m => k (m.1.1.trans m.1.2)) fun _ => B.h,
          by rw [Motives.Strip.comass, le_antisymm ok.le (not_lt.1 k), sub_self, mul_zero, zero_div]⟩
    rw [z.1, z.2, zero_mul]
    exact ⟨.zero, (GaussianFoundations.Rules.Square.E_zero ..).le⟩

end ShtukaTheory.ModelOverPrimes
