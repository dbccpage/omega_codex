import Gln.GaussianModel.RankTwo.Square.Crossings.ValuesPerPeriod

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Filter Topology MeasureTheory Set
open Real (exp log)
open Maass.Legs (Selects)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) {v : L.Place} {p q : RayPrime} {θ z : Q.O.Z}

def frobClass (p : RayPrime) : Set Q.O.Z := (fun g => g * Q.O.part.Fr p.degOne * g⁻¹) '' Q.O.part.S

theorem measurableSet_frobClass (p) : MeasurableSet (Q.frobClass p) := by
  obtain ⟨K, k, e⟩ : IsSigmaCompact (Q.frobClass p) := (isSigmaCompact_univ.of_isClosed_subset Q.O.isClopen_S.1 (subset_univ _)).image (by fun_prop)
  exact e ▸ .iUnion fun n => (k n).measurableSet

@[simp] theorem pos_partFr (p : RayPrime) : Q.O.Z.pos (Q.O.part.Fr p.degOne) = log p := (Q.O.part.pos_Fr _).trans (congrArg (fun n : ℕ => log n) p.norm_eq)

variable {Q} in
theorem pos_of_frobClass (m : θ ∈ Q.frobClass p) : Q.O.Z.pos θ = log p := by obtain ⟨g, -, rfl⟩ := m; simp

variable {Q} in
theorem mem_of_frobClass (m : θ ∈ Q.frobClass p) : θ ∈ Q.O.part.S := by obtain ⟨g, m, rfl⟩ := m; exact mul_mem (mul_mem m (SetLike.coe_mem _)) (inv_mem m)

private theorem eventually_selects_of_eventually {P : GaussianFoundations.Integers.PrimePlace L → Prop} (h : ∀ᶠ x in GaussianFoundations.Integers.likely Q.O.old.primes, P x) :
    ∀ᶠ x in likely Θ.primes, P (x.1.rat, x.2) ∧ Selects Q.O.old.primes Q.O.div x.1.rat x.2 x.1.above := by
  have s : ∀ᶠ p : RayPrime in cofinite, ∀ᵐ v, 0 < order (Θ.primes.div p) v → Selects Q.O.old.primes Q.O.div p.rat v p.above ∧
      order (Θ.primes.div p) v = classDeg * order (Q.O.old.primes.div p.rat) v := by
    filter_upwards [RayPrime.tendsto_rat.eventually Q.O.part.factors.ae_selects_iff] with p h
    filter_upwards [h, order_smul (Q.O.part.factors.1 p.above) (Nat.cast_nonneg classDeg)] with v h e pos
    rw [Q.O.div_eq, e] at pos ⊢
    have s := h.1 p.above (Maass.Legs.mem_primesAbove.2 (show (p.1 : NumberField.RingOfIntegers ClassFld) ∈ p.above.asIdeal from p.norm_eq ▸ Ideal.absNorm_mem p.above.asIdeal)) (pos_of_mul_pos_right pos (Nat.cast_nonneg _))
    exact ⟨s, congrArg _ (mul_left_cancel₀ (log_prime_pos p).ne' (by have := s.log_mul.symm; rwa [show Ideles.pnorm p.above = p.1 from p.norm_eq] at this))⟩
  refine .and (likely_iff.2 ?_) (likely_of_ae (s.mono fun p h => ?_))
  · have := ENNReal.Tendsto.const_mul (a := classDeg) (GaussianFoundations.Integers.likely_iff.1 h |>.comp RayPrime.tendsto_rat) (by simp)
    rw [mul_zero] at this
    refine tendsto_nhds_bot_mono this (s.mono fun p h => ?_)
    refine (withDensity_mono (h.mono fun v h => ?_)).trans_eq (withDensity_smul' (classDeg : ℝ≥0∞) _ (by simp)) _
    obtain z | z := le_or_gt (order (Θ.primes.div p) v) 0
    · simp [ENNReal.ofReal_of_nonpos z]
    · simp [(h z).2]
  filter_upwards [(placesOver_ac ..).ae_le h, ae_order_pos Θ.primes p] with v h z using (h z).1

theorem likely_frobClass : ∀ᶠ x in likely Θ.primes, 0 < Q.normal.big.ord x.1.rat x.2 ∧ ∃ θ ∈ Q.frobClass x.1, θ ∈ Q.normal.big.stab x.2 := by
  have cyclic : ∀ᶠ x in likely Θ.primes, ∃ τ, 0 < posFlow.pos τ ∧ Q.curve.stab x.2 = .zpowers τ ∧ posFlow.of x.1.frob ∈ Q.curve.stab x.2 :=
    likely_iff.2 (Q.lipschitz_code.tendsto_periodic posFlow.lie 0)
  have loc : ∀ᶠ x in likely Θ.primes, Q.normal.big.IsLocal x.2 (Q.normal.big.κ x.2) :=
    likely_of_ae (.of_forall fun _ => (placesOver_ac ..).ae_le Q.normal.big.isLocal)
  filter_upwards [Q.eventually_selects_of_eventually Q.O.part.period, cyclic, loc] with ⟨p, v⟩ ⟨h, s⟩ ⟨τ, pos, e, _⟩ loc
  obtain ⟨θ, c, h⟩ := h p.degOne s
  replace h := Q.mem_stab_big h
  have m : θ.1 ∈ Q.frobClass p := by obtain ⟨g, rfl⟩ := isConj_iff.1 c; exact ⟨g, g.2, rfl⟩
  refine ⟨loc.ord_pos ?_, θ, m, h⟩
  obtain ⟨ℓ, l⟩ := exists_hasLength (t := posFlow.pos τ / (classDeg + 1)) (Q.normal.big.isClosed_stab v) h (pos_of_frobClass m ▸ (log_prime_pos p).ne') fun u h k => by
    obtain ⟨j, j₀, l, m⟩ := Q.O.part.S.exists_pow_mem_of_index_ne_zero (Q.O.part.index ▸ classDeg_pos.ne') u
    obtain ⟨n, d⟩ := (posFlow.hasLength_zpowers pos).dvd _ (e ▸ Q.proj_mem_stab m (pow_mem h j))
    rw [posFlow.pos_eq, posFlow.out_of, Q.O.proj_fst m, Flow.pos_pow, k] at d
    have : (j : ℝ) = (classDeg + 1) * n := by field_simp at d; exact d
    have : classDeg + 1 ∣ j := Int.natCast_dvd_natCast.1 ⟨n, mod_cast this⟩
    exact (l.trans_eq Q.O.part.index).not_gt (Nat.le_of_dvd j₀ this)
  obtain ⟨q, rfl⟩ := exists_prime l
  obtain ⟨n, k⟩ := l.dvd _ h
  rwa [prime_eq (p := p.rat) (q := q) (n := n) one_ne_zero (by simpa [pos_of_frobClass m] using k)]

structure HasOrbit (p : RayPrime) : Prop where
  proj_Fr : Q.O.proj (Q.O.part.Fr p.degOne) = p.frob
  mem_of_commute (g) : Commute g (Q.O.part.Fr p.degOne).1 → g ∈ Q.O.part.S
  eq_of_isConj (q : RayPrime) : IsConj (Q.O.part.Fr p.degOne) (Q.O.part.Fr q.degOne) → p = q
  reference : HasCopies L → Q.HasReference p.rat
  ae_stab : ∀ᵐ v, 0 < Q.normal.big.ord p.rat v → ∃ g, Q.normal.big.stab v = .zpowers (g * Q.O.part.Fr p.degOne * g⁻¹)

theorem eventually_hasOrbit : ∀ᶠ p in cofinite, Q.HasOrbit p := by
  have i : Function.Injective RayPrime.degOne := .of_comp (f := Subtype.val) RayPrime.above_injective
  choose f _ _ frob using exists_frob Q.normal.big ⟨.id _, Function.surjective_id, fun _ => rfl⟩
  have one : ∀ᶠ p : RayPrime in cofinite, ∃ g, ∀ᵐ v, 0 < Q.normal.big.ord p.rat v → IsConj g (f p.rat v) ∧ Q.normal.big.stab v = .zpowers (f p.rat v) ∧
      ∀ θ ∈ Q.normal.big.stab v, Q.O.Z.pos θ = log p → θ = f p.rat v := by
    filter_upwards [RayPrime.tendsto_rat.eventually (eventually_unramified Q.normal.big ⟨.id _, Function.surjective_id, fun _ => rfl⟩ Q.O.part.lie)] with p u
    refine ((frob _ u).one_class u).imp fun g h => ?_
    filter_upwards [h, (frob _ u).image_stab, (frob _ u).eq] with v a b c z using ⟨a z, SetLike.ext' ((image_id _).symm.trans (b z)), c z⟩
  obtain ⟨g, one⟩ := Filter.skolem.1 one
  filter_upwards [RayPrime.tendsto_rat.eventually (eventually_imp_distrib_left.2 fun _ : HasCopies L => Q.eventually_hasReference),
    one, Q.O.position_frobenius, i.tendsto_cofinite.eventually (Q.O.part.mem_of_commute.and Q.O.part.eq_of_isConj),
    exists_of_likely (Q.likely_frobClass.and (likely_of_ae (Q := fun x => 0 < Q.normal.big.ord x.1.rat x.2 → ∀ θ ∈ Q.normal.big.stab x.2,
      Q.O.Z.pos θ = log x.1 → IsConj (g x.1) θ) (one.mono fun p h => (placesOver_ac ..).ae_le (h.mono fun v h z θ m e => (h z).2.2 θ m e ▸ (h z).1))))]
    with p ref h e k ⟨v, ⟨z, θ, m, s⟩, c⟩
  refine ⟨by simpa, k.1, fun _ h => i (k.2 _ h), ref, h.mono fun w h pos => ?_⟩
  obtain ⟨x, e⟩ := isConj_iff.1 (((isConj_iff.2 (m.imp fun _ => And.right)).trans (c z θ s (pos_of_frobClass m)).symm).trans (h pos).1)
  exact ⟨x, e ▸ (h pos).2.1⟩

theorem _root_.GaussianFoundations.Flow.eq_of_mem_zpowers {Z : Flow} {θ z : Z} (m : z ∈ Subgroup.zpowers θ) (e : Z.pos z = Z.pos θ) (ne : Z.pos θ ≠ 0) : z = θ := by
  obtain ⟨n, rfl⟩ := m
  simp [show n = 1 by simpa [ne] using e]

namespace HasOrbit
variable {Q} (h : Q.HasOrbit p)
include h

theorem proj_eq (m : θ ∈ Q.frobClass p) : Q.O.proj θ = p.frob := by
  obtain ⟨g, m, rfl⟩ := m
  have f := (Q.O.part.Fr p.degOne).2
  rw [Q.O.proj_mul (mul_mem m f) (inv_mem m), Q.O.proj_mul m f, Q.O.proj_inv m, h.proj_Fr]; abel

theorem mem_of_conj {g} (m : θ ∈ Q.frobClass p) (k : g * θ * g⁻¹ ∈ Q.frobClass p) : g ∈ Q.O.part.S := by
  obtain ⟨a, m, rfl⟩ := m; obtain ⟨b, k, e⟩ := k
  have := h.mem_of_commute (b⁻¹ * g * a) (by simpa [commute_iff_eq, mul_assoc] using congrArg (b⁻¹ * · * g * a) e.symm)
  rwa [mul_mem_cancel_right m, mul_mem_cancel_left (inv_mem k)] at this

theorem prime_eq (m : θ ∈ Q.frobClass p) (k : θ ∈ Q.frobClass q) : p = q := by
  obtain ⟨a, m, rfl⟩ := m; obtain ⟨b, k, e⟩ := k
  exact h.eq_of_isConj q (isConj_iff.2 ⟨⟨b, k⟩⁻¹ * ⟨a, m⟩, Subtype.ext (by simpa [mul_assoc] using congrArg (b⁻¹ * · * b) e.symm)⟩)

theorem total : classDeg * Q.normal.big.κTotal (Q.frobClass p) = .ofReal (log p) := by
  let C (g : Q.O.Z ⧸ Q.O.part.S) := (fun z => g.out⁻¹ * z * g.out⁻¹⁻¹) ⁻¹' Q.frobClass p
  have m g : MeasurableSet (C g) := (Q.measurableSet_frobClass p).preimage (by fun_prop)
  have e g : Q.normal.big.κTotal (C g) = Q.normal.big.κTotal (Q.frobClass p) := by
    rw [← Measure.map_apply (by fun_prop) (Q.measurableSet_frobClass p), Q.normal.big.crosses_total.conj]
  have : Q.O.part.S.FiniteIndex := ⟨Q.O.part.index ▸ classDeg_pos.ne'⟩
  have sum := measure_iUnion (μ := Q.normal.big.κTotal) (fun a b ne => disjoint_left.2 fun z x y => ne (by
    simpa using QuotientGroup.eq.2 (h.mem_of_conj (g := a.out⁻¹ * b.out) y (by simpa [C, mul_assoc] using x)))) m
  simp only [e, ENNReal.tsum_const, ENat.card_eq_coe_natCard, ENat.toENNReal_coe] at sum
  rw [← Subgroup.index, Q.O.part.index] at sum
  refine sum.symm.trans (.trans (measure_eq_measure_of_null_sdiff (t := level _ (log p)) (iUnion_subset fun g z m => by simpa using pos_of_frobClass m) ?_)
    (by simpa using total_level Q.normal.big p.rat one_ne_zero))
  rw [total_apply _ ((measurableSet_level _).diff (.iUnion m))]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [h.ae_stab, Q.normal.big.isLocal] with v k loc
  obtain z | z := (ord_nonneg Q.normal.big p.rat v).eq_or_lt
  · exact measure_mono_null sdiff_subset ((measureReal_eq_zero_iff (loc.radon.level (log_prime_pos p).ne')).1
      ((log_mul_ord _ p.rat v).symm.trans (by rw [← z, mul_zero])))
  obtain ⟨g, e⟩ := k z
  refine measure_eq_zero_iff_ae_notMem.2 (loc.ae_mem.mono fun z m ⟨(l : _ = _), n⟩ => n (mem_iUnion.2 ⟨g, ?_⟩))
  obtain rfl := Flow.eq_of_mem_zpowers (e ▸ m) (by simpa) (by simpa [-Real.log_eq_zero] using (log_prime_pos p).ne')
  exact ⟨_, QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : _ ⧸ Q.O.part.S)), by group⟩

end HasOrbit

open Classical in
def orbitOrd (p : RayPrime) (v : L.Place) : ℝ := (if Q.HasOrbit p then classDeg / log p else 0) * (Q.normal.big.κ v).real (Q.frobClass p)

theorem orbitOrd_nonneg (p v) : 0 ≤ Q.orbitOrd p v := by unfold orbitOrd; positivity

theorem measurable_orbitOrd (p) : Measurable (Q.orbitOrd p) := (measurable_κ _ (Q.measurableSet_frobClass p)).ennreal_toReal.const_mul _

variable {Q} in
theorem HasOrbit.integral_eq (h : Q.HasOrbit p) : ∫ v, Q.orbitOrd p v = 1 := by
  have e := congrArg ENNReal.toReal h.total; have l := log_prime_pos p
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal l.le] at e
  simp only [orbitOrd, h, ↓reduceIte]
  rw [integral_const_mul, integral_real _ (Q.measurableSet_frobClass p) fun z => l.ne (by simpa [z] using e), div_mul_eq_mul_div, Measure.real, e, div_self l.ne']

theorem integrable_orbitOrd (p) : Integrable (Q.orbitOrd p) := by
  by_cases h : Q.HasOrbit p
  · exact integrable_of_integral_eq_one h.integral_eq
  · unfold orbitOrd; simp [h]

theorem ae_orbitOrd (p) : ∀ᵐ v, 0 < Q.orbitOrd p v → Q.HasOrbit p ∧ Q.orbitOrd p v = classDeg * Q.normal.big.ord p.rat v ∧
    ∃ θ ∈ Q.frobClass p, Q.normal.big.stab v = .zpowers θ := by
  by_cases h : Q.HasOrbit p; swap
  · simp [orbitOrd, h]
  filter_upwards [h.ae_stab, Q.normal.big.isLocal] with v k loc pos
  have l := log_prime_pos p
  simp only [orbitOrd, h, ↓reduceIte, true_and] at pos ⊢
  replace pos := pos_of_mul_pos_right pos (by positivity)
  obtain ⟨g, e⟩ := k (div_pos (pos.trans_le (measureReal_mono (fun _ => pos_of_frobClass) (loc.radon.level l.ne'))) l)
  have one {z} (m : z ∈ Q.normal.big.stab v) (k : Q.O.Z.pos z = log p) := Flow.eq_of_mem_zpowers (e ▸ m) (by simpa) (by simpa [-Real.log_eq_zero] using l.ne')
  obtain ⟨θ, m, s⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (ENNReal.toReal_pos_iff.1 pos).1.ne' (ae_restrict_of_ae loc.ae_mem)
  obtain rfl := one s (pos_of_frobClass m)
  refine ⟨?_, _, m, e⟩
  rw [measureReal_congr (t := level _ (log p)) (eventuallyEqSet_iff.2 (loc.ae_mem.mono fun z s => ⟨pos_of_frobClass, fun k => one s k ▸ m⟩)), div_mul_eq_mul_div, mul_div_assoc]; rfl

theorem likely_orbitOrd_pos : ∀ᶠ x in likely Θ.primes, 0 < Q.orbitOrd x.1 x.2 := by
  refine Q.likely_frobClass.mp (likely_of_ae (Q.eventually_hasOrbit.mono fun p h => (placesOver_ac ..).ae_le ?_))
  filter_upwards [h.ae_stab, Q.normal.big.isLocal] with v k loc ⟨pos, θ, m, s⟩
  have l := log_prime_pos p; have := classDeg_pos
  obtain ⟨g, e⟩ := k pos
  have one {z} (m : z ∈ Q.normal.big.stab v) (k : Q.O.Z.pos z = log p) := Flow.eq_of_mem_zpowers (e ▸ m) (by simpa) (by simpa [-Real.log_eq_zero] using l.ne')
  obtain rfl := one s (pos_of_frobClass m)
  simp only [orbitOrd, h, ↓reduceIte]
  rw [measureReal_congr (t := level _ (log p)) (eventuallyEqSet_iff.2 (loc.ae_mem.mono fun z s => ⟨pos_of_frobClass, fun k => one s k ▸ m⟩))]
  exact mul_pos (by positivity) ((div_pos_iff_of_pos_right l).1 pos)

end RankTwoForms.Square
