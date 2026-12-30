import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.PrimeIdeals
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.BaseField
import Gln.GaussianModel.Foundations.SlidingFunctions.Assembly.CommonExtension
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.LargeExtension
import Gln.GaussianModel.RankTwo.BaseField.RayClass.Extension

noncomputable section
namespace SteinbergRankThree.Full
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Motives Filter Topology Set MeasureTheory Automorphic.Tower
open GaussianFoundations.SlidingFunctions.Consequences (Lift lift)
open Maass.Legs (covers eventually_le_covers)
open Maass.Congruence (SameCover)

variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Θ : Integers.Theta L} {Y Z : Flow}

structure Carries (K : Cover Θ Y) (𝒢 : Lift Y) : Prop where
  pos (p : ℕ) : p.Prime → Y.pos (𝒢.frob p) = Real.log p
  systems : HasSystems 𝒢.frob
  isConj {Z : Flow} (π : Y.Hom Z) : Z.Lie → Usually K fun p u => IsConj (π (𝒢.frob p)) (π u)

abbrev HasMotives (Θ : Integers.Theta L) : Prop := ∀ᶠ K in covers Θ, ∃ 𝒢, Carries K.2 𝒢

theorem spread_frobenius [HasCopies L] {D} (s : GaloisCurveConstruction.Spread Θ D) (K : Cover Θ Y) (π : Y.Hom Z) (lie : Z.Lie) : ∃ Fr : ℕ → Z,
    (Usually K fun p u => IsConj (Fr p) (π u)) ∧ ∀ᶠ x in likely D, ∃ u, (Y.pos u = Real.log x.1 ∧ IsConj (Fr x.1) (π u)) ∧ u ∈ K.act.periods x.2 := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out K
  have := Zeros.riemann Main.riemann
  have A := Crossings.arith (GaloisCurveConstruction.arithmetic R)
  obtain ⟨Fr, conj, h⟩ := exists_frobenius R π lie
  refine ⟨Fr, conj, likely_of_ae (h.mono fun p h => nonpos_iff_eq_zero.1 ((GaloisCurveConstruction.measure_periods_le R D p
    ((Y.isCompact_preimage_pos (isCompact_singleton (x := Real.log p))).inter_right ((isClosed_isConj (Fr p)).preimage (map_continuous π)))).trans_eq
      (ae_iff.1 (Values.ae_placesOver.2 ?_))))⟩
  have : (ae (Conductors.slice R.curve.κTotal p 1)).NeBot :=
    ae_neBot.2 (Measure.measure_univ_ne_zero.1 (by simp [Conductors.slice_univ A.solved.choose_spec.full p.2 one_pos, p.2.log_pos]))
  filter_upwards [s.ord_eq R p, PrimeCrossings.ord_pos_iff (c := R.curve) p] with v e iff pos
  obtain ⟨_, ⟨g, u, m, pos, rfl⟩, c⟩ := ((ae_classes (iff.1 (e ▸ pos)) p.2 one_pos).and (h 1 one_pos)).exists
  exact ⟨u, ⟨by simpa using pos, (pow_one (Fr p) ▸ c).trans (isConj_iff.2 ⟨(π g)⁻¹, by simp [mul_assoc]⟩)⟩, m⟩

theorem hasMotives_of_spread [Integers.Large L] [GaloisCurveConstruction.Saturated L] [HasReadings L] {D} (s : GaloisCurveConstruction.Spread Θ D) (fields : RayClassTheory.HasNumberFields Θ) :
    HasMotives Θ := by
  obtain ⟨Θ', F, rfl, same, G⟩ := exists_ground s fields.choose_spec
  obtain ⟨_, M, packets⟩ := G.finally_packets
  obtain ⟨_, M', ext⟩ := G.extension
  filter_upwards [eventually_le_covers (same.symm.cover M), eventually_le_covers (same.symm.cover M')] with ⟨Y, K⟩ l l'
  obtain ⟨E, e⟩ := ext _ (same.cover K) l'
  have := packets _ E (e ▸ l)
  have := G.sections.2.2
  let T := G.tower E
  let 𝒢 : Lift Y := ⟨T.galois, T.surjective, fun p => if h : p.Prime then T.cls ⟨p, h⟩ else 1, fun h =>
    ((lift T).isFrobenius h).imp fun _ k => SlidingFunctions.Packets.galois_phase T _ ▸ k⟩
  refine ⟨𝒢, fun p h => (congrArg _ (dite_eq_left h)).trans (T.pos_cls _), hasSystems 𝒢 fun {k _ _ _} U => ?_, fun {Z} π lie => ?_⟩
  · obtain ⟨π, h, -⟩ := Lift.Carries.out (𝒢 := lift T) U
    have e g : (lift T).galois (Zeros.toKer Y g) = 𝒢.galois g := SlidingFunctions.Packets.galois_phase T g
    let q : 𝒢.above k →ₜ* (lift T).above k := ⟨((Zeros.toKer Y).comp (Subgroup.subtype _)).codRestrict _ fun g =>
      mem_of_eq_of_mem (s := k.fixingSubgroup.carrier) (e g.1) g.2,
      ((Zeros.continuous_toKer Y).comp continuous_subtype_val).subtype_mk _⟩
    exact ⟨π.comp q, h.mono fun p h prime j g c => (h prime j (q g) (map_pow (Zeros.toKer Y) .. ▸ (Zeros.toKer Y).map_isConj c)).trans
      (by congr 2; exact Subtype.ext (e g))⟩
  obtain ⟨Fr, old, new⟩ := spread_frobenius s K π lie
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out (same.cover K)
  obtain ⟨Fr', all, -⟩ := exists_frobenius R π lie
  obtain ⟨V, n, small⟩ := lie
  have typical : ∀ᶠ x in likely Θ'.primes, T.θ x ∈ (same.cover K).act.periods x.2 ∧ T.InClass x.1 (T.θ x) :=
    likely_of_ae (.of_forall fun p => (e ▸ E.period p).and (SlidingFunctions.Packets.ae_inClass T p))
  suffices h : ∀ᶠ p in cofinite, IsConj (π (T.cls p)) (Fr p) by
    filter_upwards [old, tendsto_fst_likely.eventually h] with x old h u per pos
    exact (show 𝒢.frob x.1 = T.cls x.1 from dite_eq_left x.1.2) ▸ h.trans (old u per pos)
  filter_upwards [exists_of_likely (new.and (all.and typical)), SlidingFunctions.Packets.inertia_small T ((map_continuous π).tendsto' 1 1 (map_one π) n)]
    with p ⟨v, ⟨u, ⟨pos, c⟩, per⟩, all, per', g, m⟩ near
  have : π (T.θ (p, v)) = π (g * T.cls p * g⁻¹) :=
    (π : Y →* Z).eq_iff.2 ((Subgroup.map_eq_bot_iff _).1 (small ((T.inertia p).map (π : Y →* Z)) (image_subset_iff.2 near)) m)
  exact IsConj.trans (isConj_iff.2 ⟨π g, by simpa using this.symm⟩) ((all _ per' (T.pos_θ _)).symm.trans ((all u per pos).trans c.symm))

theorem hasNumberFields_map [HasCopies L] [HasCopies L'] {φ : Ext L L'} (keeps : φ.KeepsSlopes) (fields : RayClassTheory.HasNumberFields Θ) :
    RayClassTheory.HasNumberFields (Θ.map φ.weak) := by
  obtain ⟨M, true⟩ := fields
  obtain ⟨M', same⟩ := Maass.Congruence.Covers.exists_sameCover M φ keeps
  refine ⟨M', fun U n => ?_⟩
  obtain ⟨O, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 n)
  have o : (O : Set GalQ) ∈ 𝓝 1 := O.isOpen.mem_nhds (one_mem O)
  obtain ⟨Z, π, lie, small⟩ := exists_lie_hom ((map_continuous (Flow.snd GalQ)).tendsto' 1 1 (map_one _) o)
  obtain ⟨N, mem, act⟩ := M'.exists_quotient π
  have r : Maass.Legs.Restricts M' N π.1 := ⟨fun _ _ _ m => (mem.1 m).1, π.surjective', π.pos_map, act⟩
  obtain ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out M'
  obtain ⟨Fr, all, -⟩ := exists_frobenius R π lie
  let C (p : Nat.Primes) := {u | (Flow.prod GalQ).pos u = Real.log p ∧ IsConj (Fr p) (π u)}
  have up : ∀ᶠ x in likely (Θ.map φ.weak).primes, ∃ u ∈ C x.1, u ∈ M'.act.periods x.2 := by
    filter_upwards [all, M'.exists_period] with x all ⟨u, per, pos⟩ using ⟨u, ⟨pos, all u per pos⟩, per⟩
  have down : ∀ᶠ x in likely Θ.primes, ∃ u ∈ C x.1, u ∈ M.act.periods x.2 := likely_iff.2 <| tendsto_nhds_bot_mono' (likely_iff.1 up) fun p =>
    RayClassTheory.placesOver_periods_le same Θ.primes p (C := C p)
      (((Flow.prod GalQ).isCompact_preimage_pos isCompact_singleton).inter_right ((isClosed_isConj (Fr p)).preimage (map_continuous π)))
  filter_upwards [tendsto_fst_likely.eventually (exists_of_likely (down.and (true _ o))), up, RayClassTheory.period_unique N lie]
    with x ⟨_, ⟨u, ⟨pos, c⟩, per⟩, σ, frob, near⟩ ⟨w, ⟨pos', c'⟩, per'⟩ unique
  obtain ⟨g, e⟩ := (show Function.Surjective π from π.surjective').exists.1 (isConj_iff.1 (c.symm.trans c'))
  refine ⟨_, frob.conj (Flow.snd GalQ g), fun y m p => interior_subset (sub ?_)⟩
  have : π y = π w := unique _ (r.periods m) _ (r.periods per') ((π.pos_map y).trans (p.trans ((π.pos_map w).trans pos').symm))
  have m : Flow.snd GalQ _ ∈ O.toSubgroup := small ((g * u * g⁻¹)⁻¹ * y) (by simp only [map_mul, map_inv, this, e, inv_mul_cancel])
  simpa [mul_assoc] using! mul_mem (O.isNormal'.conj_mem _ (near u per pos) (Flow.snd GalQ g)) m

theorem exists_hasMotives [HasCopies L] [readings : HasReadings L] (fields : RayClassTheory.HasNumberFields Θ) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (φ : Ext L L'), Integers.Large L' ∧ φ.KeepsSlopes ∧ HasMotives (Θ.map φ.weak) := by
  obtain ⟨L', _, _, _, φ, D, keeps, large, _, s⟩ := exists_spread_keeps Θ HasCopies.swaps
  have := chargedBitReadingsExist_holds.emb φ.toEmb φ.map_perm φ.neutral_iff.2 readings
  exact ⟨L', _, ‹_›, ‹_›, φ, large, keeps.slopes, hasMotives_of_spread s (hasNumberFields_map keeps.slopes fields)⟩

end SteinbergRankThree.Full
