import Gln.GaussianModel.RankTwo.Planes.States.AlmostAllResidues
import Gln.GaussianModel.RankTwo.Points.Blocks.TypicalPlace
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Constants

noncomputable section
namespace RankTwoForms.Planes.States
open GaussianFoundations Maass Points Points.Blocks Filter Topology MeasureTheory
open scoped Classical
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L}

abbrev fibre {ι : Type} [Finite ι] (F : Far W) (A : F.I → L.Sub ι) : F.K.Res.Sub ι := ValuedField.red (F.limit.lim A)

def share (Y : Problem → L.Sub Unit) (X : L.Sub Unit) (F : Far W) (Q : F.I → Problem) : ℝ := rk (fibre F (fun i => Y (Q i)) ⊓ fibre F fun _ => X)

theorem trivialOn (F : Far W) : ∀ᶠ i in F.𝒰, (testAt (power W (F.p i) 1) (F.v i)).TrivialOn Neutral := .of_forall fun _ _ _ _ _ _ _ _ _ n => by simp [n]

variable (W) in
def Sure (𝒬 : RayPrime → Problem → Prop) (Φ : ∀ F : Far W, (F.I → Problem) → Prop) : Prop := ∃ ok : RayPrime → Problem → L.Place → Prop,
  (∀ p Q, 𝒬 p Q → (placesOver W.primes p).real {v | ¬ok p Q v} ≤ 1 / 10) ∧ ∀ F Q, (∀ᶠ i in F.𝒰, 𝒬 (F.p i) (Q i) ∧ ok (F.p i) (Q i) (F.v i)) → Φ F Q

variable {𝒬 𝒬' : RayPrime → Problem → Prop} {Φ Φ' : ∀ F : Far W, (F.I → Problem) → Prop} {Q Q' : RayPrime → ℕ × ℕ → Problem}

theorem Sure.mono (h : Sure W 𝒬 Φ) (k : ∀ F Q, (∀ᶠ i in F.𝒰, 𝒬 (F.p i) (Q i)) → Φ F Q → Φ' F Q) : Sure W 𝒬 Φ' :=
  h.imp fun _ h => ⟨h.1, fun F Q e => k F Q (e.mono fun _ => And.left) (h.2 F Q e)⟩

theorem Sure.meanLE (h : Sure W 𝒬 Φ) (q : ∀ᶠ x in usual, ∀ a, a.2 % x.1.1 = x.2 → 𝒬 x.1 (Q x.1 a)) : ∃ φ : Far W → ℝ, MeanLE φ (1 / 10) ∧
    ∀ F, 0 ≤ φ F ∧ (φ F < 1 → ∃ᶠ a in (F.slope.prod F.slope).ae, Φ F fun i => Q (F.p i) (a.1 i, a.2 i)) := by
  obtain ⟨ok, small, h⟩ := h
  let bad p a := if 𝒬 p (Q p a) then toMeasurable (placesOver W.primes p) {v | ¬ok p (Q p a) v} else .univ
  have m p a : MeasurableSet (bad p a) := .ite' (fun _ => measurableSet_toMeasurable ..) fun _ => .univ
  let w p := (Points.slopes p).prod (Points.slopes p)
  let g p v a := (bad p a).indicator (fun _ => (1 : ℝ)) v
  have mg p : Measurable fun z : _ × _ => g p z.1 z.2 := measurable_from_prod_countable_left fun a => measurable_const.indicator (m p a)
  have mem p v a : g p v a ∈ Set.Icc 0 1 := by simp only [g, Set.indicator]; split <;> simp
  have b p : Bdd fun z : _ × _ => g p z.1 z.2 := .of_mem fun _ => mem ..
  refine ⟨_, .of_rare (g := fun p v => w p (g p v)) (fun p => Weight.IsIntegral.measurable _ (mg p) (b p))
    (Weight.bdd_apply' (fun x : _ × _ => w x.1) (.of_mem fun _ => mem ..)) (fun p v => Weight.nonneg _ (fun _ => (mem ..).1) (.of_mem (mem p v))) ?_, fun F => ?_⟩
  · refine (usual_iff_slopes.1 q).mono (.of_forall fun p => ?_)
    rw [Weight.IsIntegral.integral _ _ (mg p) (b p), sub_le_iff_le_add]
    refine (Weight.IsFinite.mono (w p) (g := fun a => (if ¬∀ b : ℕ × ℕ, b.2 % p = a.2 % p → 𝒬 p (Q p b) then 1 else 0) + 1 / 10) fun a => ?_).trans ?_
    · rw [integral_indicator_const _ (m p a), smul_eq_mul, mul_one]
      split_ifs with k
      · simpa [bad, k a rfl, Measure.real] using small _ _ (k a rfl)
      · exact measureReal_le_one.trans (by simp)
    · have this (f : ℕ → ℝ) : (w p fun a => f a.2 + 1 / 10) = Points.slopes p f + 1 / 10 := by simp [w]
      exact (this fun y => if ¬∀ b : ℕ × ℕ, b.2 % p = y % p → 𝒬 p (Q p b) then 1 else 0).le
  have l := Weight.isLimit_ultralimit F.𝒰 fun i => Points.slopes (F.p i)
  have t := (l.map₂ l fun _ => Prod.mk).tendsto_prob fun i a => F.v i ∈ bad (F.p i) a
  erw [ultrafilterLimitMean_eq t]
  refine ⟨Weight.prob_nonneg .., fun k => ?_⟩
  have : ∃ᶠ a in (F.slope.prod F.slope).ae, ¬∀ᶠ i in F.𝒰, F.v i ∈ bad (F.p i) (a.1 i, a.2 i) := by
    rwa [Weight.frequently_iff, Weight.prob_not, Weight.IsMean.mass_eq, sub_pos]
  refine this.mono fun a n => h F _ ((Ultrafilter.eventually_not.2 n).mono fun i n => ?_)
  simp only [bad] at n; split_ifs at n with k
  exacts [⟨k, not_not.1 (mt (subset_toMeasurable _ _ ·) n)⟩, (n trivial).elim]

variable [HasCopies L]

theorem frequently_lt {φ : Far W → ℝ} {c} (h : MeanLE φ c) (l : c < 1) : ∃ᶠ F in typicalFar W, φ F < 1 := fun n => by
  obtain ⟨g, m, b, p, i, h⟩ := h _ (half_pos (sub_pos.2 l))
  have law := isFarLaw_farLaw W (𝒰 := .of atTop) (t := id) (Ultrafilter.of_le _)
  have B : Bdd fun F : Far W => ultrafilterLimitMean F.𝒰 fun i => g (F.p i, F.v i) :=
    b.imp fun C k F => le_of_tendsto' (tendsto_ultrafilterLimitMean _ _ (b.comp _)).abs fun _ => k _
  have u := law.apply_le (f := fun p v => g (p, v)) ⟨fun _ _ => p _, b, fun _ => by fun_prop⟩ B (.of_forall fun F => tendsto_ultrafilterLimitMean _ _ (b.comp _)) i
  have v := (farLaw W (.of atTop) id).mono_ae (f := fun _ => 1) (law.ae_le (n.mono fun F n => (not_lt.1 n).trans (h F))) (by fun_prop) B
  rw [Weight.const, Weight.IsMean.mass_eq, one_mul] at v; linarith

theorem Sure.frequently (h : Sure W 𝒬 Φ) (h' : Sure W 𝒬' Φ') (q : ∀ᶠ x in usual, ∀ a, a.2 % x.1.1 = x.2 → 𝒬 x.1 (Q x.1 a))
    (q' : ∀ᶠ x in usual, ∀ a, a.2 % x.1.1 = x.2 → 𝒬' x.1 (Q' x.1 a)) : ∃ᶠ F in typicalFar W,
      (∃ᶠ a in (F.slope.prod F.slope).ae, Φ F fun i => Q (F.p i) (a.1 i, a.2 i)) ∧ ∃ᶠ a in (F.slope.prod F.slope).ae, Φ' F fun i => Q' (F.p i) (a.1 i, a.2 i) := by
  obtain ⟨⟨φ, m, h⟩, ψ, n, k⟩ := And.intro (h.meanLE q) (h'.meanLE q')
  exact (frequently_lt (m.add n) (by norm_num)).mono fun F l => ⟨(h F).2 (by linarith [(k F).1]), (k F).2 (by linarith [(h F).1])⟩

theorem Sure.eventually (h : Sure W 𝒬 Φ) (h' : Sure W 𝒬' Φ') {R : Problem → Problem → Prop}
    (k : ∀ F Q Q', Φ F Q → Φ' F Q' → ∃ᶠ i in F.𝒰, R (Q i) (Q' i)) : ∀ᶠ p in cofinite, ∀ Q Q', 𝒬 p Q → 𝒬' p Q' → R Q Q' := by
  obtain ⟨⟨ok, s, h⟩, ok', s', h'⟩ := And.intro h h'
  by_contra n
  have this (N : ℕ) : ∃ p Q Q' v, N ≤ p.1 ∧ (𝒬 p Q ∧ ok p Q v) ∧ (𝒬' p Q' ∧ ok' p Q' v) ∧ ¬R Q Q' ∧ 0 < Reduction.ValuationRanks.Valuations.ord (power W p 1) v := by
    obtain ⟨p, n, l⟩ := ((not_eventually.1 n).and_eventually (tendsto_prime.eventually_ge_atTop N)).exists
    push Not at n
    obtain ⟨Q, Q', a, b, n⟩ := n
    by_contra! e
    have : (placesOver W.primes p).real .univ ≤ (placesOver W.primes p).real ({v | ¬ok p Q v} ∪ {v | ¬ok' p Q' v}) := ENNReal.toReal_mono (measure_ne_top _ _) <| measure_mono_ae <|
      (placeLaw_power (θ := 1) W p).ae_ord_pos.mono fun v o _ => not_and_or.1 fun z => (e p Q Q' v (mod_cast l) ⟨a, z.1⟩ ⟨b, z.2⟩ n).not_gt o
    grw [measureReal_union_le, s p Q a, s' p Q' b] at this; norm_num at this
  choose p Q Q' v l a b n o using this
  obtain ⟨V, -⟩ := ValuedLimits.of_places (hyperfilter ℕ) (fun _ => L) (fun i => Reduction.ValuationRanks.Valuations.Numbers.power W (p i) one_pos) v
    (.of_forall fun i => ⟨o i, one_pos⟩)
  let F : Far W := ⟨ℕ, hyperfilter ℕ, p, v, tendsto_atTop_mono l Nat.hyperfilter_le_atTop, by simpa using V⟩
  exact k F Q Q' (h F _ (.of_forall a)) (h' F _ (.of_forall b)) (.of_forall n)

end RankTwoForms.Planes.States
