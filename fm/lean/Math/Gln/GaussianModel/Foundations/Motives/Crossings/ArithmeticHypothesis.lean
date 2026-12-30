import Gln.GaussianModel.Foundations.Motives.Crossings.InertiaFrobenius

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Rules MeasureTheory Set
open Motives (Onto constIndicatorProfile)
variable {Z Z' : Flow} {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] [Arith c] {p : Nat.Primes}

variable (Z) in
def ontoSelf : Onto Z Z := ⟨.id Z, Function.surjective_id, fun _ => rfl⟩

variable (c) in
theorem eventually_periodic (lie : Z.Lie) : ∀ᶠ p : Nat.Primes in cofinite, ∃ v : c.Periodic, Z.pos v.period = Real.log p := by
  refine (eventually_unramified c (ontoSelf Z) lie).mono fun p u => ?_
  obtain ⟨f, -, e, h⟩ := exists_frob c (ontoSelf Z) p
  obtain ⟨v, s⟩ := ((frequently_ord c p).mp (h u).image_stab).exists
  exact ⟨⟨v, f v, e v ▸ log_pos p, SetLike.coe_injective ((image_id _).symm.trans s)⟩, e v⟩

theorem ae_frobenius (w : c.Periodic) (e : Z.pos w.period = Real.log p) : ∀ᵐ v, 0 < c.ord p v → ∃ θ, IsConj w.period θ ∧ c.stab v = .zpowers θ ∧
    ∀ (U : Set Z) (N h h' : ℝ), IsOpen U → Bornology.IsBounded U → 0 ≤ N → (∀ z ∈ U, N ≤ Z.exp z) → 0 ≤ h' → h' ≤ h →
      c.Vanishes (Z.shift θ⁻¹ (constIndicatorProfile h U)) (constIndicatorProfile h' U) v ((h - h') * N / p * (Real.log p * c.ord p v)) := by
  have u : ∀ u ∈ c.stab w.place, Z.pos u = 0 → u = 1 := w.stab_eq ▸ Subgroup.forall_mem_zpowers.2 (by simp [w.pos.ne'])
  have l : Z.HasLength (c.stab w.place) (Real.log p) := w.stab_eq ▸ e ▸ Z.hasLength_zpowers w.pos
  obtain ⟨f, -, pos, k⟩ := exists_frob c (ontoSelf Z) p
  specialize k ⟨_, l, u⟩
  filter_upwards [ae_over c p, k.image_stab, k.2, ae_conj_period l one_ne_zero] with v o s eq conj q
  replace s : c.stab v = .zpowers (f v) := SetLike.coe_injective ((image_id _).symm.trans (s q))
  obtain ⟨g, x, m, ex, conj⟩ := conj (o q) (f v) (by simp [s]) (by simp [pos])
  refine ⟨f v, isConj_iff.2 ⟨g, div_eq_one.1 (u (x / w.period) (div_mem m (by simp [w.stab_eq])) (by simp [ex, e])) ▸ conj⟩, s, fun U N h h' op b n le n' l => ?_⟩
  have pr {h} (n : 0 ≤ h) : IsOpenProfile (constIndicatorProfile h U) := have p := IsProfile.const op.measurableSet b n
    ⟨p.1, op.lowerSemicontinuous_indicator n, ⟨h, forall_mem_range.2 (indicator_le_self' fun _ _ => n)⟩, p.3⟩
  have := (o q).crosses (pr n') ((pr (n'.trans l)).shift (f v)⁻¹) (log_pos p).ne' (mul_nonneg (sub_nonneg.2 l) n) fun θ m e z p => by
    have m' := mem_of_indicator_ne_zero p.ne'
    have := sub_nonneg.2 l; have := Z.exp_pos z
    grw [le z m', show θ = _ from eq q θ m e]; simp [constIndicatorProfile, Flow.shift, m', this.ne']
  rwa [exp_log, ← log_mul_ord] at this

theorem IsFrob.regular {q : Onto Z Z'} {f} (h : IsFrob c q p f) {U} (m : MeasurableSet U) {t : ℝ} (n : 0 ≤ t) :
    c.Regular ((f ⁻¹' U).indicator (t • c.ord p)) := by
  have P := log_pos p
  refine c.C.regularLaws.congr (regular_real c (S := q ⁻¹' U ∩ level Z (Real.log p)) ((q.hom.continuous.measurable m).inter (measurableSet_level _))
    (measure_ne_top_of_subset inter_subset_right (c.crosses_total.radon.level P.ne')) (div_nonneg n P.le)) ?_
  filter_upwards [h.2, ae_over c p] with v e o
  obtain z | z := (ord_nonneg c p v).eq_or_lt
  · rw [measureReal_mono_null inter_subset_right (by simp [← log_mul_ord, ← z]) ((c.radon_κ v).level P.ne')]; by_cases k : f v ∈ U <;> simp [k, ← z]
  · rw [Measure.real, (o z).κ_preimage (e z)]; by_cases k : f v ∈ U <;> simp [k, P.le, z.le]; field_simp

end GaussianFoundations.Crossings
