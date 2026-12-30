import Gln.GaussianModel.RankTwo.BaseField.RayClass.LargerCovers
import Gln.GaussianModel.RankTwo.BaseField.RayClass.ArtinMap
import Gln.GaussianModel.MaassForms.Congruence.Isogenies.Covers.GaloisGroupInvariance
import Gln.GaussianModel.MaassForms.TwoLegs.Square.HighLegLimit

noncomputable section
namespace RayClassTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory Set
open GaussianFoundations.Ideles (Place pnorm DegOne)
open Maass.Legs hiding Splits
open Maass.Congruence (SameCover)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] [HasCopies L'] {F : Type} [Field F] [NumberField F]
  {Θ : Integers.Theta L} {Z : Flow} {div : Place F → L.Div} {N : Cover Θ Z} {φ : Ext L L'} {N' : Cover (Θ.map φ.weak) Z}

omit [HasCopies L] in
theorem isClosed_periods (N : Cover Θ Z) {C : Set Z} (k : IsCompact C) : IsClosed {v | ∃ u ∈ C, u ∈ N.act.periods v} := by
  have := isCompact_iff_compactSpace.1 k
  convert isClosedMap_fst_of_compactSpace {x : L.Place × C | x.2.1 ∈ N.act.periods x.1} <| isClosed_of_closure_subset fun x c ι _ X m => ?_
  · ext; simp
  have : Continuous fun x : L.Sub ι × L.Place => dist (val x.2 x.1) (val x.2 X) := continuous_prod_of_continuous_lipschitzWith _ 1
    (fun Y => continuous_dist_val Y X) fun v => .mk_one fun _ _ => (dist_dist_dist_le_left ..).trans ((val v).dist_le ..)
  exact dist_eq_zero.1 <| closure_minimal (s := {x : L.Place × C | x.2.1 ∈ N.act.periods x.1}) (fun _ h => dist_eq_zero.2 (h ι X m))
    (isClosed_eq (this.comp (((N.act.continuous m).comp continuous_subtype_val).snd'.prodMk continuous_fst)) continuous_const) c

theorem isCompact_conj {T : Set Z} (c : IsClosed T) (h : ∀ g ∈ T, ∀ t, g * Z.real t ∈ T) (u : Z) : IsCompact ((fun g => g * u * g⁻¹) '' T) := by
  convert (Z.isCompact_ker.inter_right c).image (f := fun g => g * u * g⁻¹) (by fun_prop) using 1
  refine subset_antisymm (image_subset_iff.2 fun g m => ⟨_, ⟨by simp, h g m (-Z.pos g)⟩, ?_⟩) (image_mono inter_subset_right)
  simp [mul_assoc, Z.real_comm _ u]

omit [HasCopies L] [HasCopies L'] in
theorem placesOver_periods_le (c : SameCover φ N N') (D p) {C : Set Z} (k : IsCompact C) :
    placesOver D p {v | ∃ u ∈ C, u ∈ N.act.periods v}ᶜ ≤ placesOver (φ.weak.primes D) p {v | ∃ u ∈ C, u ∈ N'.act.periods v}ᶜ :=
  (N.act.placesOver_periods_le φ.weak D p k).trans <| measure_mono fun _ => mt <| .imp fun u => .imp_right fun h _ _ _ m =>
    (congrArg _ (c.act u m)).symm.trans (h _ _ (c.mem m))

theorem Part.period_map (P : Part div N) (c : SameCover φ N N') : ∀ᶠ x in likely (Θ.map φ.weak).primes, ∀ 𝔭 : DegOne F,
    Selects (Θ.map φ.weak).primes (φ.div <| div ·) x.1 x.2 𝔭 → ∀ g : Z, g * P.Fr 𝔭 * g⁻¹ ∈ N'.act.periods x.2 → g ∈ P.S := likely_of_small fun δ d => by
  have n : 0 < Module.finrank ℚ F := Module.finrank_pos
  have f := Square.factors_map P.factors φ
  let C 𝔭 := (fun g : Z => g * P.Fr 𝔭 * g⁻¹) '' (P.S : Set Z)ᶜ
  refine ⟨fun p => ⋃ 𝔭 ∈ primesAbove F p, {v | ∃ h, (∃ u ∈ C ⟨𝔭, h⟩, u ∈ N'.act.periods v) ∧ Selects (Θ.map φ.weak).primes (φ.div <| div ·) p v 𝔭}, ?_,
    .of_forall fun x h 𝔭 s g per => by_contra fun m => h (mem_biUnion s.mem ⟨𝔭.2, ⟨_, ⟨g, m, rfl⟩, per⟩, s⟩)⟩
  filter_upwards [Square.eventually_union f, withDensity_eq f, withDensity_eq P.factors, eventually_degOne.2 P.mem_of_conj,
    (likely_iff.1 (P.period.and (period_unique N P.lie))).eventually_le_const (ENNReal.ofReal_pos.2 (div_pos d (Nat.cast_pos.2 n)))] with p un eq' eq mem small
  refine un _ _ fun 𝔭 a => ?_
  by_cases h : (pnorm 𝔭).Prime; swap; · simp [h]
  have e := pnorm_eq (𝔭 := ⟨𝔭, h⟩) a
  have k : IsCompact (C ⟨𝔭, h⟩) := isCompact_conj P.isOpen.isClosed_compl (fun g m t => mt (P.S.mul_mem_cancel_right (real_mem P.isOpen t)).1 m) _
  obtain ⟨D, div_eq⟩ : ∃ D : PrimeDivisors L Nat.Primes, D.div p = (Module.finrank ℚ F : ℝ) • div 𝔭 := by
    classical
    have : Infinite (Place F) := Set.infinite_univ_iff.1 <| frequently_cofinite_iff_infinite (p := fun _ => True) |>.1 fun h =>
      ((eventually_primesAbove.2 h).and (exists_of_likely P.factors.likely_selects)).exists.elim fun _ ⟨a, _, _, s⟩ => a _ s.mem trivial
    let i : Nat.Primes ↪ Place F := (Function.Embedding.trans ⟨_, Nat.Primes.coe_nat_injective⟩ (Infinite.natEmbedding _)).setValue p 𝔭
    exact ⟨⟨fun q => (Module.finrank ℚ F : ℝ) • div (i q), fun _ => smul_nonneg (Nat.cast_nonneg _) (P.factors.nonneg _), by simp [P.factors.divisorDegree_div, n.ne'],
      fun h => ((OrderIso.smulRight (β := L.Div) (Nat.cast_pos (α := ℝ).2 n)).map_inf ..).symm.trans (by simp [P.factors.div_inf (i.injective.ne h)])⟩, congrArg (_ • div ·) (@Function.Embedding.setValue_eq _ _ _ _ _ (_) (_))⟩
  have le : placesOver (φ.weak.primes D) p {v | ∃ u ∈ C ⟨𝔭, h⟩, u ∈ N'.act.periods v} ≤ placesOver D p {v | ∃ u ∈ C ⟨𝔭, h⟩, u ∈ N.act.periods v} := by
    rw [← compl_compl {v | _}, ← compl_compl {v : L.Place | _}, prob_compl_eq_one_sub (isClosed_periods N k).measurableSet.compl,
      prob_compl_eq_one_sub (isClosed_periods N' k).measurableSet.compl]
    exact tsub_le_tsub_left (placesOver_periods_le c D p k) _
  rw [placesOver, placesOver, φ.weak.primes_div, div_eq, map_smul, Ext.weak_div, eq 𝔭 e, eq' 𝔭 e, ENNReal.mul_le_mul_iff_right (mod_cast n.ne') (by simp)] at le
  refine le_trans (measure_mono fun v m => m.2) (le.trans (le_trans (measure_mono ?_) small))
  rintro v ⟨⟨_, ⟨g, m, rfl⟩, per⟩, s⟩ ⟨period, unique⟩
  obtain ⟨w, k, per'⟩ := period ⟨𝔭, h⟩ s
  exact m (mem _ e w g k (unique _ per w per' (by simpa using pos_of_isConj (P.S.subtype.map_isConj k.symm))))

def Part.map (P : Part div N) (c : SameCover φ N N') : Part (fun 𝔭 => φ.div (div 𝔭)) N' :=
  have key : ∀ᶠ x in likely (Θ.map φ.weak).primes, ∀ u ∈ N'.act.periods x.2, Z.pos u = Real.log x.1 →
      ∀ w : P.S, IsConj u w ↔ ∃ 𝔭 : DegOne F, pnorm 𝔭.1 = x.1 ∧ IsConj (P.Fr 𝔭) w := by
    obtain ⟨-, Fr, pos, conj, -⟩ := HasFrobenius.out N' P.lie
    have := P.isConj_iff_exists pos <| likely_iff.2 <| tendsto_nhds_bot_mono' (likely_iff.1 conj) fun p => by
      simpa only [image_univ, mem_range, isConj_iff, and_comm] using! placesOver_periods_le c Θ.primes p (isCompact_conj isClosed_univ (by simp) (Fr p))
    filter_upwards [conj, period_unique N' P.lie, tendsto_fst_likely.eventually this] with x ⟨y, per', k⟩ unique h u per p w
    obtain rfl := unique u per y per' (by rw [p, pos_of_isConj k, pos])
    exact .trans ⟨k.trans, k.symm.trans⟩ (h w)
  { P with
    factors := Square.factors_map P.factors φ
    period := by
      filter_upwards [key, N'.exists_period, P.period_map c] with x h ⟨u, per, p⟩ mem 𝔭 s
      obtain ⟨g, rfl⟩ := isConj_iff.1 ((h u per p _).2 ⟨𝔭, pnorm_eq s.mem, .refl _⟩).symm
      exact ⟨_, isConj_iff.2 ⟨⟨g, mem 𝔭 s g per⟩, rfl⟩, per⟩
    exists_prime := key.mono fun _ h u per p w k => ((h u per p w).1 k).imp fun _ => And.right }

end RayClassTheory
