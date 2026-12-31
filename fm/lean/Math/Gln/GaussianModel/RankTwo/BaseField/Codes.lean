import Gln.GaussianModel.RankTwo.BaseField.OverIntegers
import Gln.GaussianModel.RankTwo.BaseField.Basic
import Gln.GaussianModel.RankTwo.BaseField.RayClass.LargerCovers
import Gln.GaussianModel.RankTwo.BaseField.RayClass.Codes

noncomputable section
namespace RankTwoForms.Integers.Theta.Over
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Filter Topology Real MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Theta L} (O : Θ.Over) {ι : Type} [Finite ι] {A : Posn → L.Sub ι}

def Crosses (D : PrimeDivisors L RayPrime) (A : Posn → L.Sub ι) : Prop :=
  ∀ ε > 0, ∃ h > 0, ∀ t, ∀ᶠ P in atTop, window D 1 P {x | ε < thickenedDistance D x (h * exp t.1) (A t) (A (t - x.1.frob))} ≤ .ofReal ε

omit [HasCopies L] in
theorem crosses_of_congruent {D : PrimeDivisors L RayPrime}
    (k : ∀ ε > 0, ∃ h > 0, ∀ᶠ p : RayPrime in cofinite, ∀ t, distAt ((h * exp t.1 * log p) • D.div p) (A (t + p.frob)) (A t) ≤ ε) : Crosses D A := fun ε e => by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (fldDeg * log 4 * exp 1)
  obtain ⟨h, o, k⟩ := k _ (mul_pos d e)
  refine ⟨h, o, fun t => (eventually_primesIn k 1).mono fun P k => (window_le (c := .ofReal δ) fun p m => ?_).trans (by rw [← ENNReal.ofReal_mul' d.le]; gcongr)⟩
  let f (v : L.Place) := locDist v (h * exp t.1 * (log p / p) * order (D.div p) v) (A t) (A (t - p.frob))
  have i : Integrable f (placesOver D p) := .of_bound (measurable_locDist _ _ measurable_id ((measurable_order _).const_mul _)).aestronglyMeasurable _
    (.of_forall fun v => (norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le ..))
  refine (measure_mono fun v m => ?_).trans ((placesOver_lt_le i (fun _ => locDist_nonneg ..) e).trans ?_)
  · simpa [f, thickenedDistance, mul_assoc] using le_of_lt (α := ℝ) m
  rw [integral_placesOver, integral_locDist_mul _ _ (D.div_nonneg p) (mul_pos (by positivity) (weight_pos p)), D.divisorDegree_div, one_mul]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ e).2 ?_)
  specialize k p m (t - p.frob)
  rwa [sub_add_cancel, Prod.fst_sub, exp_sub, p.frob_fst, exp_log (prime_pos p), ← mul_div_assoc, mul_comm_div] at k

open Maass.Legs.Square (selecting) in
omit [HasCopies L] in
theorem exists_classes : ∃ θ : Classes O.old.primes posFlow, (∀ p : RayPrime, selecting O.old.primes O.div p.ideal ⊆ θ.given) ∧
    ∀ {ι : Type} [Finite ι] {A : Posn → L.Sub ι}, Crosses Θ.primes A → θ.Crosses (A <| posFlow.out ·) := by
  let S (p : RayPrime) := selecting O.old.primes O.div p.ideal
  have m p : MeasurableSet (S p) := Maass.Legs.Square.measurableSet_selecting _
  have := (Motives.PrimeWeights.neBot_most Θ.primes).nonempty.map Prod.fst
  obtain ⟨turn, meas, eq⟩ := exists_measurable_piecewise S m (fun p _ => p.frob.2) (fun _ => measurable_const)
    fun p q n x h => (n (RayPrime.ideal_injective (h.1.2.unique h.2.2))).elim
  have law := eventually_primesIn (RayPrime.tendsto_rat.eventually (RayClassTheory.withDensity_eq O.part.factors)) 1
  replace law : ∀ᶠ P in atTop, ∀ p ∈ primesIn 1 P, ∀ s, placesOver Θ.primes p s =
      fldDeg * GaussianFoundations.Integers.placesOver O.old.primes p.rat (s ∩ {v | Maass.Legs.Selects O.old.primes O.div p.rat v p.ideal}) :=
    law.mono fun P h p m s => by rw [placesOver, O.div_eq]; exact h p m _ p.absNorm_ideal s
  have maps {P} p (m : p ∈ primesIn 1 P) : p.rat ∈ GaussianFoundations.Integers.primesIn 1 P := by simpa using m
  refine ⟨⟨⋃ p, S p, fun x => posFlow.of (log x.1, turn x), .iUnion m,
    posFlow.measurable_of.comp (((Measurable.of_discrete (f := fun p : Nat.Primes => log p)).comp measurable_fst).prodMk meas), fun _ => rfl, 1, ?_⟩,
    Set.subset_iUnion S, fun {_ _ A} k ε e => (k ε e).imp fun h ⟨pos, k⟩ => ⟨pos, fun z => ?_⟩⟩
  · obtain ⟨c, pos, heavy⟩ := exists_pos_eventually_le_window_univ₂ Θ.primes one_pos
    refine ⟨c / (fldDeg * fldDeg), ENNReal.div_pos pos.ne' (by finiteness), ?_⟩
    filter_upwards [law, heavy] with P law heavy
    refine ENNReal.div_le_of_le_mul' (heavy.trans ?_)
    rw [window_apply, GaussianFoundations.Integers.window_apply, ← Finset.sum_fiberwise_of_maps_to maps, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [mul_assoc, ← nsmul_eq_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun p m => ?_).trans (nsmul_le_nsmul_left zero_le (RayPrime.card_over_le _ q (by simp)))
    obtain ⟨m', rfl⟩ := Finset.mem_filter.1 m
    rw [law p m', mul_left_comm]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono fun v h => Set.mem_iUnion.2 ⟨p, p.absNorm_ideal, h.2⟩))
  filter_upwards [law, k (posFlow.out z)] with P law k
  refine le_trans ?_ k
  rw [window_apply, GaussianFoundations.Integers.window_apply, ← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_le_sum fun q i => ?_
  refine (mul_le_mul' le_rfl ((measure_mono ?_).trans (measure_biUnion_finset_le {p ∈ primesIn 1 P | p.rat = q} fun p =>
    {v | ε < GaussianFoundations.Integers.thickDist O.old.primes (q, v) (h * posFlow.exp z) (A (posFlow.out z)) (A (posFlow.out z - p.frob)) ∧ (q, v) ∈ S p}))).trans ?_
  · rintro v ⟨⟨_, ⟨p, rfl⟩, s⟩, l⟩
    obtain rfl : p.rat = q := Subtype.ext (p.absNorm_ideal.symm.trans s.1)
    simp only [eq p s] at l
    exact Set.mem_biUnion (x := p) (by simpa using i) ⟨by rwa [sub_eq_add_neg], s⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p m => ?_
  obtain ⟨m', rfl⟩ := Finset.mem_filter.1 m
  rw [law p m']
  refine mul_le_mul' le_rfl (le_mul_of_one_le_of_le (mod_cast fldDeg_pos) (measure_mono_ae ((GaussianFoundations.Integers.placesOver_ac ..).ae_le ?_)))
  filter_upwards [order_smul (O.part.factors.nonneg p.ideal) fldDeg.cast_nonneg] with v o ⟨l, _, s⟩
  refine ⟨l.trans_le (monotone_locDist _ _ _ ?_), s⟩
  simp only [s.order_eq, O.div_eq, o, p.absNorm_ideal, p.rat_coe, logb_self_eq_one (Nat.one_lt_cast.2 p.2.one_lt)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 fldDeg_pos) (order_nonneg (O.div p.ideal) v))
    (weight_pos p).le) (mul_pos pos (exp_pos _)).le

omit [HasCopies L] in
theorem eventually_degOne : ∀ᶠ 𝔭 : Ideles.DegOne Fld in cofinite, ∃ p : RayPrime, p.degOne = 𝔭 :=
  (datum.cofinite.preimage Subtype.val_injective.injOn).subset fun 𝔭 n => ⟨𝔭.2, fun m => n ⟨RayPrime.equiv.symm ⟨_, m⟩, rfl⟩⟩

include O

theorem exists_translates (u : UniformContinuous A) (cheap : SubspaceFamilyCondition (A <| posFlow.out ·)) (k : Crosses Θ.primes A) (t) :
    ∃ (Z : Flow) (N : GaussianFoundations.Integers.Cover O.old Z) (f : _), Maass.Legs.Restricts N O.N f ∧ N.field (A t) ∧
      ∀ u, f u ∈ O.part.S → ∀ {s}, N.act u (Θ.A t) = Θ.A s → N.act u (A t) = A s := by
  obtain ⟨θ, given, cross⟩ := O.exists_classes
  have base : θ.IsCode (Θ.A <| posFlow.out ·) := ⟨Θ.code.uniformContinuous, FiniteHeight.auxCondition_of_finiteHeight (Θ.ht_le.imp fun _ h _ => h _),
    cross (crosses_of_congruent fun ε e => (Θ.code.congruent ε e).imp fun h k => ⟨k.1, k.2.mono fun p k t => by simpa using k (posFlow.of t)⟩)⟩
  have code := base.sum (B := (A <| posFlow.out ·)) ⟨u.comp posFlow.isometry_out.uniformContinuous, cheap, cross k⟩
  obtain ⟨Z, N, lie, le, m⟩ := RayClassTheory.exists_lie O.N code O.part.lie posFlow.lie fun g p h => posFlow.ext (by simpa using Θ.injective (prod_eq_prod.1 (h 1)).1)
  obtain ⟨f, r⟩ := Maass.Legs.exists_restricts N O.N le
  obtain ⟨P, mem, -⟩ := O.part.exists_lift r lie
  obtain ⟨o, most⟩ := RayClassTheory.group_spec N m code
  have sub := P.le_of_most o <| by
    filter_upwards [most, GaussianFoundations.Integers.most_le_likely (GaussianFoundations.Integers.tendsto_fst_likely.eventually (RayClassTheory.eventually_degOne.2 eventually_degOne))] with x h k 𝔭 s
    obtain ⟨p, rfl⟩ := k 𝔭 (RayClassTheory.pnorm_eq s.mem)
    exact h (given p ⟨RayClassTheory.pnorm_eq (𝔭 := p.degOne) s.mem, s⟩)
  obtain ⟨a, b⟩ := prod_mem_iff.1 (m (posFlow.of t))
  refine ⟨Z, N, f, r, b, fun u h s e => ?_⟩
  obtain ⟨w, -, k⟩ := sub ((mem u).2 h)
  specialize k (posFlow.of t)
  rw [PHom.map_prod _ a b, prod_eq_prod, posFlow.out_of, e] at k
  rw [k.2, Θ.injective k.1]

theorem mem_of_crosses (u : UniformContinuous A) (cheap : ∀ ε > 0, ∃ C, ∀ t, ∃ X, Bdl X ∧ dist X (A t) ≤ ε ∧ ht X ≤ C * exp t.1)
    (k : ∀ ε > 0, ∃ h > 0, ∀ t, ∀ᶠ P in atTop, window Θ.primes 1 P {x | ε < thickenedDistance Θ.primes x (h * exp t.1) (A t) (A (t - x.1.frob))} ≤ .ofReal ε) (t) :
    Θ.field (A t) ∧ ∀ s, Θ.tr s (A t) = A (t + s) := by
  obtain ⟨Z, N, f, r, b, act⟩ := O.exists_translates u (fun ε e => (cheap ε e).imp fun _ h _ => h _) k t
  have le := r.le
  have field : Θ.field (A t) := N.facts.intermediate O.auxiliary_comparison (O.le.trans le) b fun g h =>
    act g (O.mem_of_fix fun t => (r.act_eq _ (O.le (Θ.mem t))).trans (h _ _ (Θ.mem t))) (h _ _ (Θ.mem t))
  refine ⟨field, O.position_surjective.forall.2 fun w => ?_⟩
  obtain ⟨u, e⟩ := r.surjective w
  have k t : N.act u (Θ.A t) = Θ.A (t + O.posn w) := by rw [← r.act_eq _ (O.le (Θ.mem t)), e, O.act_theta]
  exact (fieldOf_ext _ (N.act u) le_rfl (O.le.trans le) (fun n => (Θ.cover.act.const _ n).trans (N.act.const _ n).symm)
    (fun t => (Θ.cover.act_theta ..).trans (k t).symm) field).trans (act u (e ▸ w.2) (k t))

theorem mem_of_code {H : ℝ} (u : UniformContinuous A) (low : ∀ t, Bdl (A t) ∧ ht (A t) ≤ H * exp t.1)
    (k : ∀ ε > 0, ∃ h > 0, ∀ᶠ p : RayPrime in cofinite, ∀ t, distAt ((h * exp t.1 * log p) • Θ.primes.div p) (A t) (A (t + p.frob)) ≤ ε) (t) :
    Θ.field (A t) ∧ ∀ s, Θ.tr s (A t) = A (t + s) := by
  refine O.mem_of_crosses u (fun ε e => ⟨H, fun t => ⟨_, (low t).1, by simpa using e.le, (low t).2⟩⟩) (crosses_of_congruent fun ε e => ?_) t
  obtain ⟨h, o, k⟩ := k ε e
  exact ⟨h, o, k.mono fun p k t => (distAt_comm (PosDiv.smul ⟨Θ.primes.div_nonneg p, by simp [Θ.primes.divisorDegree_div]⟩
    (mul_pos (by positivity) (log_prime_pos p))) ..).trans_le (k t)⟩

end RankTwoForms.Integers.Theta.Over
