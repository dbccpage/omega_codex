import Gln.GaussianModel.Foundations.Motives.FlagCodes.Corrections
import Gln.GaussianModel.Foundations.Motives.FlagCodes.CodeOrbits
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.ReducedStacks
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.StackLimits

noncomputable section
namespace GaussianFoundations.Motives.Arms
open Filter Topology MeasureTheory Set GaussianFoundations.Flag Real Galois
open Integers (PrimePlace placesOver window most most_iff Acts)
variable {L : Lin} [World L] {S : Set Site} {A C : ℕ → ℝ × ℝ → L.SubspaceFlag} {K : Ladder L S} {ε : ℝ}

variable (S A) in
structure Family : Prop where
  on (a i) : (A a i).In (On S ·)
  height_le (a κ ξ) : (A a (κ, ξ)).height ≤ .ofReal (exp ξ)
  position (a κ) : UniformContinuous fun ξ => Sq.mk (A a (κ, ξ))
  push (a ξ) : Continuous fun κ => Sq.mk (A a (κ, ξ))

theorem Family.family_of_corrects (h : Family S A) (c : K.Corrects A C) : Family S C := ⟨fun a i => c.on a (h.on · i), fun a κ ξ => c.height_le a (h.height_le · κ ξ),
  fun a κ => c.uniformContinuous a (h.position · κ), fun a ξ => c.continuous a (h.push · ξ)⟩

variable (Q : IndependentSpectators L S (ℕ × ℚ))

def stacked (C : ℕ → ℝ × ℝ → L.SubspaceFlag) (ξ : ℝ) : L.Sub Unit := Q.sum fun i => C i.1 (i.2, ξ)

theorem Family.exists_line (h : Family S C) {Z : Flow} {N : SubField L} {ρ : Acts Z N} (l : LiesAlong ρ (stacked Q C)) :
    ∃ l : Line Z, ∀ a κ, l.Holds ρ fun ξ => C a (κ, ξ) := by
  obtain ⟨n, z, c, add, e⟩ := l
  have rat ξ := Q.recover (ρ (z ξ)) (fun _ n => ⟨ρ.constants_le n, ρ.const _ n⟩) (fun _ => h.on _ _) (fun _ => h.on _ _) n (e ξ).2.symm
  refine ⟨⟨z, c, add, fun ξ => (e ξ).1⟩, fun a κ => ?_⟩
  have m κ : (C a (κ, 0)).In (N ·) := Rat.denseRange_cast.induction_on κ
    ((isClosed_in (N.closed _)).preimage (Sq.continuous_val.comp (h.push a 0))) fun q t => (rat 0 (a, q) t).1
  refine ⟨m κ, fun ξ => congrArg Sq.val (congrFun (Rat.denseRange_cast.equalizer (g := fun κ => Sq.mk (move ρ (z ξ) (C a (κ, 0)))) ?_ (h.push a ξ)
    (funext fun q => Sq.ext (Flag.ext fun t => (move_apply (m _) t).trans (rat ξ (a, q) t).2))) κ)⟩
  simpa only [Metric.continuous_iff', Sq.dist_eq, d2_move (m _) (m _)] using (h.push a 0)

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

variable (D) in
def HasPositiveWindowDensity (P : PrimePlace L → Prop) : Prop := ∀ ι > 0, ∃ c > 0, ∀ᶠ t in atTop, c ≤ window D ι t {ω | P ω}

theorem HasPositiveWindowDensity.mp {P P' : PrimePlace L → Prop} (h : HasPositiveWindowDensity D P) (k : ∀ᶠ ω in most D, P ω → P' ω) : HasPositiveWindowDensity D P' := fun ι i => by
  obtain ⟨c, p, h⟩ := h ι i
  refine ⟨c / 2, ENNReal.half_pos p.ne', ?_⟩
  filter_upwards [h, (most_iff.2 k ι).eventually_lt_const (ENNReal.half_pos p.ne')] with t h k
  contrapose! h
  exact ((measure_mono fun ω => by grind).trans (measure_union_le ..)).trans_lt ((ENNReal.add_lt_add h k).trans_eq c.add_halves)

variable (D) in
def IsRecurrentFamily (A : ℕ → ℝ × ℝ → L.SubspaceFlag) : Prop := ∀ s : Finset (ℝ × ℝ), ∀ ε > 0, ∀ᶠ a in atTop, ∃ h > 0,
  HasPositiveWindowDensity D fun ω => ∀ i ∈ s, rampDist ω.2 (lowOrder D h ω) (A a i) (A a (i.1, i.2 - log ω.1)) ≤ ε

theorem most_liesOver : ∀ᶠ ω in most D, LiesOver D ω.1 ω.2 := Integers.most_le_likely (Integers.likely_of_ae (.of_forall (ae_liesOver D)))

variable [Averages L]

theorem Family.recurs (f : Family S A) (c : K.Corrects A C) (r : IsRecurrentFamily D A) (s : Finset (ℕ × ℝ × ℝ)) (e : 0 < ε) : ∃ h > 0,
    HasPositiveWindowDensity D fun ω => ∀ i ∈ s, flagDist ω.2 (lowOrder D h ω) (C i.1 i.2) (C i.1 (i.2.1, i.2.2 - log ω.1)) ≤ ε := by
  have e : 0 < ε / 5 := by positivity
  obtain ⟨l, ⟨h, p, r⟩, c, le⟩ := ((r (s.image Prod.snd) _ e).and ((c _ e).and (s.eventually_all.2 fun i _ => eventually_ge_atTop i.1))).exists
  refine ⟨ε / 5 * h, by positivity, r.mp ?_⟩
  filter_upwards [most_liesOver, s.eventually_all.2 fun i _ => K.most_descend (D := D) (List.Ico i.1 l) e p (f.height_le l i.2.1) i.2.2] with ω o t r i m
  have a : 0 < lowOrder D h ω := mul_pos (mul_pos p (Integers.weight_pos _)) o.pos
  rw [show lowOrder D (ε / 5 * h) ω = ε / 5 * lowOrder D h ω by simp only [lowOrder, mul_assoc]]
  grw [flagDist, reduced_le_rampDist₁ o.regular _ _ a (mul_pos e a), rampDist₁_le, mul_div_cancel_right₀ _ a.ne']
  have := abs_le.1 ((abs_rampDist_sub_le ω.2 (lowOrder D h ω) ..).trans (add_le_add (c _ (le i m) i.2) (c _ (le i m) (i.2.1, i.2.2 - log ω.1))))
  linarith [t i m, r _ (Finset.mem_image_of_mem _ m)]

theorem Family.recurrent [Locals L] (f : Family S A) (c : K.Corrects A C) (r : IsRecurrentFamily D A) : Recurrent D (stacked Q C) := by
  have g := f.family_of_corrects c
  refine ⟨Metric.uniformity_basis_dist_le.tendsto_right_iff.2 fun ε e => ?_, fun ε e => ?_, fun Ξ ε e ι i => ?_⟩
  · obtain ⟨s, h⟩ := (Q.eventually_sum (half_pos e)).exists
    have t := tendsto_finsetSum s fun i _ => tendsto_uniformity_iff_dist_tendsto_zero.1 (g.position i.1 i.2)
    filter_upwards [t.eventually_le_const (u := ε / 2) (by simpa)] with x l
    refine ((h _ fun _ => g.on _ _).2 _ fun _ => g.on _ _).trans (le_trans ?_ (add_halves ε).le)
    gcongr
    exact le_trans (Finset.sum_le_sum fun _ _ => by simpa using dist_le_d2 (α := L.Sub Unit) _ _) l
  · obtain ⟨s, h⟩ := (Q.eventually_sum e).exists
    refine ⟨s.card, fun ξ => ?_⟩
    obtain ⟨X, d, l⟩ := (h (fun i => C i.1 (i.2, ξ)) fun _ => g.on _ _).1
    have := (eheight_le_iff (c := s.card * exp ξ) (by positivity)).1 (l.trans ((Finset.sum_le_sum fun _ _ => g.height_le ..).trans (by simp)))
    exact ⟨X, this.1, d, this.2⟩
  · obtain ⟨s, l⟩ := (Q.eventually_locDist (half_pos e)).exists
    obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) s.card
    obtain ⟨h, p, r⟩ := f.recurs c r ((s ×ˢ Ξ).image fun i => (i.1.1, i.1.2, i.2)) d
    refine ⟨h, p, r.mp (most_liesOver.mono fun ω o r ξ m => ?_) ι i⟩
    rw [Integers.thickDist, ← mul_assoc]
    refine (l _ o.regular _ (mul_pos (mul_pos p (Integers.weight_pos _)) o.pos) _ _ (fun _ => g.on _ _) fun _ => g.on _ _).trans ?_
    have := Finset.sum_le_card_nsmul s _ δ fun i k => r _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product k m))
    rw [nsmul_eq_mul] at this; linarith

end GaussianFoundations.Motives.Arms
