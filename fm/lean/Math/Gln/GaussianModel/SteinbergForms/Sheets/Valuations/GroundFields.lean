import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.LimitOfPlaces
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.Main
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology MeasureTheory Sheets
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (ord numbersOf)
variable {Z : GaussianFoundations.Flow} {ι κ : Type} [Finite ι] [Finite κ]

theorem Sheets.eventually_dist_red {L : Lin} [World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} (N : GaussianFoundations.Integers.Cover Θ Z) {X Y : L.Sub ι}
    (a : N.field X) (b : N.field Y) {ε : ℝ} (z : 0 < ε) : ∀ᶠ p : Nat.Primes in cofinite, ∀ {K : Lin} [Tensor K] [ValuedField K] {e : Maass.PPoint N.field K} {φ},
      Sheets.HasFrobenius N e φ → Z.pos φ = Real.log p → dist X Y ≤ dist (red (e X)) (red (e Y)) + ε := by
  obtain ⟨_⟩ : Nonempty (Sheaves L) := ⟨inferInstance⟩
  obtain ⟨_⟩ : Nonempty (Places L) := ⟨inferInstance⟩
  filter_upwards [GaussianFoundations.Integers.exists_of_likely ((Reduction.Primes.likely_orbit N a b (half_pos z)).and ((Reduction.Primes.likely_moved Θ).and N.exists_period))]
  rintro p ⟨v, l, ⟨s, t, ne⟩, u, m, k⟩ K _ _ e φ h pos
  have len : Z.HasLength (Maass.Legs.CoverPoint.place N v).periods (Z.pos φ) := by
    refine pos ▸ Maass.Legs.CoverPoint.hasLength (.place N v) p.2 m k fun all => ?_
    obtain ⟨u, (m : u ∈ N.act.periods v), e⟩ := all (s - t)
    exact ne (by simpa [N.act_theta, e] using m _ _ (N.le (Θ.mem t)))
  obtain ⟨g, c⟩ := Maass.Legs.ConstantOrbits.meet _ _ h.length h.unramified len
  obtain ⟨⟨C, c, x, x'⟩, D, d, y, y'⟩ := And.intro (c _ _ (N.act.mem g⁻¹ a)) (c _ _ (N.act.mem g⁻¹ b))
  have r {Ω : Lin} [Tensor Ω] (y : Maass.Legs.CoverPoint N Ω) : exc (y C) (y D) = exc C D := y.const.exc_apply_apply c d
  have : _ ≤ exc (Maass.Legs.CoverPoint.place N v (N.act g⁻¹ X)) (Maass.Legs.CoverPoint.place N v (N.act g⁻¹ Y)) + _ := l g⁻¹
  rw [x', y', r, ← r h.flat.reduce, ← x, ← y] at this
  simp only [N.act.apply_apply _ _ a, N.act.apply_apply _ _ b, inv_mul_cancel, N.act.one_apply a, N.act.one_apply b, Flat.reduce_apply] at this
  rw [dist_eq_two_mul_excess, dist_eq_two_mul_excess, red.rk_eq, red.rk_eq, e.rk_eq a, e.rk_eq b]
  linarith

variable {O : Origin}

structure GroundField.Typical [SteinbergRankThree.Datum] {S : O.Stretch} {𝒱} (𝔊 : GroundField S 𝒱) {Θ : GaussianFoundations.Integers.Theta O.L} (N : GaussianFoundations.Integers.Cover Θ Z) (φ : Z) : Prop where
  pos : Z.pos φ = Real.log ℓ
  frobenius : Sheets.HasFrobenius N (𝔊.leg N) φ
  contracts : Contracts Θ (Real.log ℓ)
  rk_map {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) {X} : N.field X → rk ((𝔊.leg N X).map f) = rk (X.map f)

namespace Sheets
variable [Sheaves O.L] [Places O.L]

theorem exists_liouville [SteinbergRankThree.Datum] (S : O.Stretch) (f : GaussianFoundations.Mat ι κ) {X : S.L.Sub ι} (b : Bdl X) {c H : ℝ} (z : 0 < c) (l : ht X < H) :
    ∃ bad : ℕ → Set O.L.Place, (∀ᶠ t in S.𝒯, placesOf (ellDiv O.W) (bad t) ≤ .ofReal c⁻¹) ∧ ∀ {𝒱} {𝔊 : GroundField S 𝒱} {𝒰}, 𝔊.IsLimit 𝒰 →
      (∀ᶠ x in 𝒰.1, x.2 ∉ bad x.1) → ∀ θ > 0, rk (X.map f) ≤ test θ f (𝔊.point X) + c * H / (θ * Real.log ℓ) := by
  obtain ⟨Y, best⟩ := S.Λ.exists_best b
  have law := placeLaw_ellDiv O.W
  have := law.isProbability; have := Place.log_pos; have := (ht_nonneg b).trans_lt l
  have e t : (0 : ℝ) < S.e t := by simp
  refine ⟨fun t => {v | ∃ θ, c * H / Real.log ℓ * S.e t ≤ θ * (rk ((Y t).map f) - testAt (ellDiv O.W) v θ f (Y t))},
    (best.tendsto_ht.eventually_le_const l).mono fun t h => ?_, fun lim off θ p => ?_⟩
  · refine (measure_mono_ae (t := {v | c * H / Real.log ℓ * S.e t ≤ lossAt (ellDiv O.W) v f (Y t)})
      ((law.ae_mul_loss_le f (best.bdl t)).mono fun v k (m : ∃ _, _ ≤ _) => m.elim fun θ m => le_trans m (k θ))).trans ?_
    have m := (mul_meas_ge_le_integral_of_nonneg (.of_forall (by simp)) (law.integrable_lossAt f (Y t)) (c * H / Real.log ℓ * S.e t)).trans
      (law.integral_lossAt_le f (best.bdl t))
    grw [ddeg_ellDiv_eq_log, (div_le_iff₀ (e t)).1 h] at m
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left (m.trans_eq (by field_simp)) (mul_pos (by positivity) (e t)))
  refine le_of_tendsto_of_tendsto ((best.lim.map f).tendsto_rk.comp lim.tendsto_fst) ((lim.tendsto_test f best.lim p).add_const _) (off.mono fun x h => ?_)
  refine sub_le_iff_le_add'.1 (le_of_mul_le_mul_left ((not_le.1 (not_exists.1 h _)).le.trans_eq ?_) (mul_pos p (e x.1)))
  field_simp

variable (N : GaussianFoundations.Integers.Cover O.codes.Θ Z) (lie : Z.Lie) {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) {Q : GaussianFoundations.Integers.PrimePlace O.L → Prop}
  (q : ∀ᶠ x in GaussianFoundations.Integers.likely O.codes.Θ.primes, Q x)

variable (Q) in
def frobeniusAt (p : Nat.Primes) (𝔭 : Ideles.Place F) : Set Z := closure {u | ∃ v, Q (p, v) ∧
  Maass.Legs.Selects O.codes.Θ.primes (fun 𝔮 => (O.W.wide i).div (some 𝔮)) p v 𝔭 ∧ u ∈ N.act.periods v ∧ Z.pos u = Real.log p}

include lie q

theorem eventually_typical {δ : ENNReal} (z : δ ≠ 0) : ∀ᶠ p : Nat.Primes in cofinite, ∀ [SteinbergRankThree.Datum], ℓ = p.1 → ∃ bad, placesOf (ellDiv O.W) bad ≤ δ ∧
    ∀ {S : O.Stretch} {𝒱} {𝔊 : GroundField S 𝒱} {𝒰} {𝔭 : Ideles.Place F}, 𝔊.IsLimit 𝒰 → (ℓ : NumberField.RingOfIntegers F) ∈ 𝔭.asIdeal →
      (∀ᶠ x in 𝒰.1, x.2 ∉ bad ∧ 0 < ord ((O.W.wide i).div (some 𝔭)) x.2) → ∃ φ ∈ frobeniusAt N i Q p 𝔭, 𝔊.Typical N φ := by
  have n := numbersOf O.W.rat O.codes.same
  have selects : ∀ᶠ x in GaussianFoundations.Integers.likely O.codes.Θ.primes, ∀ 𝔭 ∈ Maass.Legs.primesAbove F x.1, 0 < ord ((O.W.wide i).div (some 𝔭)) x.2 →
      Maass.Legs.Selects O.codes.Θ.primes (fun 𝔮 => (O.W.wide i).div (some 𝔮)) x.1 x.2 𝔭 :=
    GaussianFoundations.Integers.likely_of_ae <| (O.codes.factors i).ae_selects_iff.mono fun p h => (GaussianFoundations.Integers.placesOver_ac ..).ae_le <| by
      filter_upwards [h, (Maass.Legs.primesAbove F p).eventually_all.2 fun 𝔭 _ => ae_ord_eq_order ((O.W.wide i).div (some 𝔭))] with v h e 𝔭 m l
      exact h.1 𝔭 m (l.trans_eq (e 𝔭 m))
  filter_upwards [Valuations.eventually_goodLimits N lie n (ENNReal.half_pos z).ne', eventually_contracts n,
    (GaussianFoundations.Integers.likely_iff.1 (q.and selects)).eventually_le_const (ENNReal.half_pos z)] with p ⟨bad, small, good⟩ con rare _ e
  obtain rfl : ⟨ℓ, Fact.out⟩ = p := Subtype.ext e
  have div : ellDiv O.W = Real.log ℓ • O.codes.Θ.primes.div ⟨ℓ, Fact.out⟩ := congrArg _ (O.codes.same _).symm
  have law : placesOf (ellDiv O.W) = GaussianFoundations.Integers.placesOver O.codes.Θ.primes ⟨ℓ, Fact.out⟩ := by
    have d := O.codes.Θ.primes.divisorDegree_div ⟨ℓ, Fact.out⟩
    rw [div, ← ((PlaceLaw.of ⟨O.codes.Θ.primes.div_nonneg _, one_pos.trans_eq d.symm⟩).smul Place.log_pos).eq, placesOf, d]; simp only [div_one]; rfl
  refine ⟨_, law ▸ (measure_union_le ..).trans ((add_le_add small rare).trans_eq δ.add_halves), fun {S _ 𝔊 𝒰 𝔭} lim m off => ?_⟩
  obtain ⟨emb, φ, u, frob, pos, t, per⟩ := good (v := Prod.snd) (𝒰 := 𝒰) (fun x => Real.log (S.e x.1)) (𝔊.leg N) Place.log_pos
    (off.mono fun _ h k => h.1 (.inl k)) fun θ z _ _ _ _ f X a => (lim.tendsto_test f (S.stretches N a) z).congr fun x => by
      erw [div, testAt_smul _ _ _ _ (O.codes.Θ.primes.div_nonneg _) Place.log_pos.le, Real.exp_log (by simp), mul_left_comm, mul_assoc]
  refine ⟨φ, mem_closure_of_tendsto t ((off.and per).mono fun x h => ?_), pos, frob, con, fun f _ a => emb f a⟩
  obtain ⟨q, s⟩ := not_not.1 (not_or.1 h.1.1).2
  exact ⟨_, q, s 𝔭 (Maass.Legs.mem_primesAbove.2 m) h.1.2, h.2⟩

theorem exists_typical : ∀ᶠ p : Nat.Primes in cofinite, ∀ [SteinbergRankThree.Datum], ℓ = p.1 → ∀ {k : Lin} [Tensor k] [Complete k] [IsRich k]
    {e : PartialFieldEmb (GaussianFoundations.Integers.constants O.L) k}, AbsoluteOver e → ∀ {σ : F →+* Cl} {𝔭 : Ideles.Place F},
    ((ℓ : NumberField.RingOfIntegers F) ∈ 𝔭.asIdeal ∧ ∀ a, ‖σ a‖ ≤ 1 → Spot.abs (some 𝔭) a ≤ 1) →
    ∃ S : O.Stretch, (∀ n : ℕ+, ∀ᶠ t in S.𝒯, n ∣ S.e t) ∧ ∀ ⦃𝒱 : Ultrafilter ℕ⦄, (𝒱 : Filter ℕ) ≤ atTop → ∀ ⦃s : Set (RankTest S.L)⦄, s.Countable →
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) {X : S.L.Sub ι} {H : ℝ}, Bdl X → ht X < H →
      ∀ {E : ℕ → Set O.L.Place}, (∀ᶠ t in S.𝒯, placesOf (ellDiv O.W) (E t) ≤ .ofReal (16 * Module.finrank ℚ F)⁻¹) →
      ∃ (𝔊 : GroundField S 𝒱) (_ : 𝔊.Contains e), ∃ φ ∈ frobeniusAt N i Q p 𝔭, 𝔊.Typical N φ ∧ KeepsRanks (fun Y => 𝔊.point Y) s ∧ 𝔊.deep.num.comp i = σ ∧
        (∃ 𝒰, 𝔊.IsLimit 𝒰 ∧ ∀ᶠ x in 𝒰.1, x.2 ∉ E x.1) ∧ ∀ θ > 0, rk (X.map f) ≤ test θ f (𝔊.point X) + 8 * Module.finrank ℚ F * H / (θ * Real.log ℓ) := by
  have d : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  filter_upwards [eventually_typical N lie i q (δ := .ofReal (16 * Module.finrank ℚ F)⁻¹) (by positivity)] with p h _ eq k _ _ _ e abs σ 𝔭 prime
  obtain ⟨bad, small, good⟩ := h eq
  obtain ⟨_, _, _, 𝓔, rfl⟩ := Constants.exists_enlargement N e
  obtain ⟨S, t, h⟩ := exists_groundField_along 𝓔 abs i prime Set.countable_empty divisibleScales.big divisibleScales.stable
  refine ⟨S, fun n => t (divisibleScales.dvd n), fun 𝒱 free s c _ _ _ _ f X H b l E more => ?_⟩
  obtain ⟨B, rare, bound⟩ := exists_liouville S f b (c := 8 * Module.finrank ℚ F) (by positivity) l
  obtain ⟨𝔊, 𝓒, -, keeps, num, 𝒰, lim, off⟩ := h free c (fun t => bad ∪ E t ∪ B t) <| (rare.and more).mono fun t r => by
    grw [measure_union_le, measure_union_le, small, r.1, r.2, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (16 * Module.finrank ℚ F : ℝ)⁻¹ + (16 * Module.finrank ℚ F : ℝ)⁻¹ + (8 * Module.finrank ℚ F : ℝ)⁻¹ = (4 * Module.finrank ℚ F : ℝ)⁻¹ by ring, ENNReal.ofReal_inv_of_pos (by positivity)]
    simp
  obtain ⟨φ, m, typical⟩ := good lim prime.1 (off.mono fun _ h => ⟨fun k => h.1 (.inl (.inl k)), h.2⟩)
  exact ⟨𝔊, 𝓒.toContains, φ, m, typical, keeps, num, ⟨𝒰, lim, off.mono fun _ h k => h.1 (.inl (.inr k))⟩, bound lim (off.mono fun _ h k => h.1 (.inr k))⟩

end Sheets
end SteinbergForms
