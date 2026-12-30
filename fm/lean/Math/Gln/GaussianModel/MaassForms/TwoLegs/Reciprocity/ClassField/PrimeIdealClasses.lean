import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.FieldOfCodes

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place pnorm primeClass Onto toFlow)
open Square (selecting)

variable {F : Type} [Field F] [NumberField F] {L L' : Lin} [World L] {D : PrimeDivisors L Nat.Primes} {Y Y' : Flow} {ι : Type} [Finite ι]
  {q : Onto F Y} {div : Place F → L.Div} {A : Y → L.Sub ι}

variable (q div A) in
def MeanRule : Prop := ∀ ℓ, ∀ ε > 0, ∃ h > 0, ∀ c, ∀ᶠ P in atTop, ∑ p ∈ primesIn ℓ P, Real.log p / p * ∑ 𝔭 ∈ primesAbove F p with pnorm 𝔭 = p,
  distAt ((h * Y.exp c / p * Real.log (pnorm 𝔭)) • div 𝔭) (A c) (A (c * (q.map (primeClass 𝔭))⁻¹)) ≤ ε

variable (q div) in
structure IsLipschitz (A : Y → L.Sub Unit) : Prop where
  uniformContinuous : UniformContinuous A
  height : FiniteHeight A
  congruent : ∃ C, ∀ h > 0, ∀ᶠ 𝔭 in cofinite, (pnorm 𝔭).Prime → ∀ c, ∀ j ≥ (1 : ℕ),
    distAt ((h * Y.exp c * Real.log (pnorm 𝔭)) • div 𝔭) (A (c * q.map (primeClass 𝔭) ^ j)) (A c) ≤ C * h

variable (div) in
def EnoughCodes : Prop := ∀ ⦃Y : Flow⦄ (q : Onto F Y), Y.Lie → (∀ c, q.map c = 1 → c ∈ Ideles.U F 1) → ∃ A, IsLipschitz q div A ∧ A.Injective

theorem sum_factors_le (h : Factors D div) : ∀ᶠ p : Nat.Primes in cofinite, ∀ (f : Place F → ℝ), ∀ a ≥ 0, (∀ 𝔭, pnorm 𝔭 = p → f 𝔭 ≤ a) →
    ∑ 𝔭 ∈ primesAbove F p with pnorm 𝔭 = p, f 𝔭 ≤ Module.finrank ℚ F * a := h.sum_logb.mono fun p e f a n k => by
  rw [← e, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_le_sum fun 𝔭 m => le_trans ?_ (le_mul_of_one_le_left n (logb_pnorm_mem m).1)
  split; exacts [k _ ‹_›, n]

theorem factors_map [World L'] (h : Factors D div) (φ : WeakExt L L') : Factors (φ.primes D) (φ.div <| div ·) where
  nonneg 𝔭 := by simpa [h.nonneg] using φ.div_sup 0 (div 𝔭)
  divisorDegree_div 𝔭 := (φ.divisorDegree_div _).trans (h.divisorDegree_div 𝔭)
  div_inf n := by rw [← φ.div_inf, h.div_inf n, map_zero]
  sum := h.eventually_ddeg_abs_sub_eq_zero.mono fun p e => by
    rw [finsum_cond_eq_sum_of_cond_iff _ fun _ => (mem_primesAbove (p := p)).symm, ← e, ← φ.divisorDegree_div]
    simp only [abs, φ.div_sup, map_neg, map_sub, map_sum, map_smul, φ.primes_div]

variable [Sheaves L] [Places L] {θ : Classes D Y}

theorem distAt_le_chance (h : Factors D div) : ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭, pnorm 𝔭 = p → ∀ (X X' : L.Sub ι), ∀ t > 0, ∀ η ≥ 0,
    distAt ((t / p * Real.log (pnorm 𝔭)) • div 𝔭) X X' ≤
      Module.finrank ℚ F * (η + (placesOver D p).real {v | Selects D div p v 𝔭 ∧ η < thickDist D (p, v) t X X'} * Nat.card ι) := by
  refine h.ae_selects_iff.mono fun p sel 𝔭 deg X X' t pt η n => ?_
  have e := integral_locDist_mul X X' (h.nonneg 𝔭) (mul_pos (div_pos pt (prime_pos p)) (log_prime_pos p))
  have m : Measurable fun v => thickDist D (p, v) t X X' := by have := measurable_order (D.div p); unfold thickDist; dsimp only; fun_prop
  replace m : MeasurableSet {v | Selects D div p v 𝔭 ∧ η < thickDist D (p, v) t X X'} := by
    rw [Set.ofPred_and]; exact measurableSet_selects.inter (measurableSet_lt measurable_const m)
  have i := integral_add (μ := placesOver D p) (integrable_const η) ((integrable_const (Nat.card ι : ℝ)).indicator m)
  rw [integral_indicator_const _ m, integral_const, probReal_univ, one_smul, smul_eq_mul, integral_placesOver] at i
  rw [← inv_mul_le_iff₀ (mod_cast Module.finrank_pos), ← h.divisorDegree_div 𝔭, deg, ← e, ← i]
  refine integral_mono_of_nonneg (.of_forall fun v => mul_nonneg (order_nonneg _ _) (locDist_nonneg ..)) ((integrable_order _).mul_bdd (c := ‖η‖ + ‖(Nat.card ι : ℝ)‖)
    (measurable_const.add (measurable_const.indicator m)).aestronglyMeasurable (.of_forall fun v => norm_add_le_of_le le_rfl (norm_indicator_le_norm_self ..)))
    (sel.mono fun v s => ?_)
  beta_reduce
  obtain z | z := (order_nonneg (div 𝔭) v).eq_or_lt
  · rw [← z, zero_mul]; exact mul_nonneg (order_nonneg _ _) (add_nonneg n (Set.indicator_nonneg (by simp) _))
  replace s := s.1 𝔭 (mem_primesAbove_of_eq deg) z
  rw [show order (div 𝔭) v = order (D.div p) v by rw [s.order_eq, deg, Real.logb_self_eq_one (mod_cast p.2.one_lt), one_mul],
    show locDist v (t / p * Real.log p * order (D.div p) v) X X' = thickDist D (p, v) t X X' by unfold thickDist; ring_nf]
  refine mul_le_mul_of_nonneg_left ?_ (order_nonneg _ _)
  by_cases! l : η < thickDist D (p, v) t X X'
  · rw [Set.indicator_of_mem (by exact ⟨s, l⟩)]; exact le_add_of_nonneg_of_le n (locDist_le_card ..)
  · exact le_add_of_le_of_nonneg l (Set.indicator_nonneg (by simp) _)

variable (q div θ) in
structure GivesPrimeIdealClasses : Prop where
  factors : Factors D div
  given {x} : x ∈ θ.given ↔ ∃ 𝔭, x ∈ selecting D div 𝔭
  cls {x 𝔭} : x ∈ selecting D div 𝔭 → θ.cls x = q.map (primeClass 𝔭)

variable (q) in
theorem exists_primeIdealClasses_of_factors (h : Factors D div) : ∃ θ : Classes D Y, GivesPrimeIdealClasses q div θ := by
  have := countable_place (F := F)
  obtain ⟨θ, e, -⟩ := Square.exists_classes h
  obtain ⟨c, pc, w⟩ := Square.hecke_weight h one_pos
  obtain ⟨t, -, w⟩ := (atTop_basis.comap _).eventually_iff.1 w
  refine ⟨⟨⋃ 𝔭, selecting D div 𝔭, q.hom ∘ θ.cls, .iUnion Square.measurableSet_selecting, (map_continuous q.hom).measurable.comp θ.measurable,
    by simp [θ.pos_cls], 2 * 1, c, pc, (eventually_ge_atTop t).mono fun P l => ?_⟩, h, Set.mem_iUnion, fun o => congrArg q.hom (e _ _ o).2⟩
  have := @w ((Ideles.flow F).real (P + 1)) (by simp; linarith)
  rw [Flow.pos_real, add_sub_cancel_right] at this
  exact this.trans (measure_mono fun x ⟨𝔭, o, _⟩ => Set.mem_iUnion.2 ⟨𝔭, o⟩)

theorem likely_large {Q : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, Q p) : ∀ᶠ x in likely D, Q x.1 :=
  likely_of_ae (Q := fun x => Q x.1) (h.mono fun _ q => .of_forall fun _ => q)

namespace GivesPrimeIdealClasses
variable (o : GivesPrimeIdealClasses q div θ)
include o

theorem spread : Spread θ := fun Q m r p => by
  obtain ⟨δ, d, u⟩ := Metric.uniformContinuous_iff.1 q.hom.uniformContinuous r p
  refine eventually_comap.2 ((eventually_comap.1 (Square.hecke o.factors m d)).mono fun t k => q.hom.surjective.forall.2 fun z e => ?_)
  obtain ⟨x, 𝔭, a, b, c⟩ := k z (by simpa using e)
  exact ⟨x, o.given.2 ⟨𝔭, b⟩, a, o.cls b ▸ u c⟩

theorem crosses_iff : θ.Crosses A ↔ MeanRule q div A := by
  refine ⟨fun h ℓ ε e => ?_, fun h ε e => (h θ.length _ (mul_pos e e)).imp fun t ⟨pt, k⟩ => ⟨pt, fun c => (k c).mono fun P l => ?_⟩⟩
  · set n : ℝ := (Module.finrank ℚ F : ℝ)
    have : 0 ≤ n := Nat.cast_nonneg _
    obtain ⟨η, pos, lt⟩ := exists_pos_mul_lt e (n * n * (Real.log 4 * Real.exp ℓ / 2 + Nat.card ι))
    refine (crosses_length h ℓ pos).imp fun t ⟨pt, k⟩ => ⟨pt, fun c => ?_⟩
    filter_upwards [k c, eventually_primesIn ((sum_factors_le o.factors).and (distAt_le_chance (ι := ι) o.factors)) ℓ] with P w big
    generalize hS : {x ∈ θ.given | η / 2 < thickDist D x (t * Y.exp c) (A c) (A (c * (θ.cls x)⁻¹))} = S at w
    replace w := ENNReal.toReal_le_of_le_ofReal pos.le w
    rw [window_apply, ENNReal.toReal_sum (by intros; finiteness)] at w
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (weight_pos _).le] at w
    calc _ ≤ ∑ p ∈ primesIn ℓ P, Real.log p / p * (n * (n * (η / 2 + (placesOver D p).real {v | (p, v) ∈ S} * Nat.card ι))) := by
          refine Finset.sum_le_sum fun p m => mul_le_mul_of_nonneg_left ((big p m).1 _ _ (by positivity) fun 𝔭 deg =>
            ((big p m).2 𝔭 deg _ _ _ (mul_pos pt (Y.exp_pos c)) _ (half_pos pos).le).trans ?_) (weight_pos p).le
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right (measureReal_mono ?_) (Nat.cast_nonneg _))) this
          exact fun v s => hS ▸ ⟨o.given.2 ⟨𝔭, deg, s.1⟩, o.cls (x := (p, v)) ⟨deg, s.1⟩ ▸ s.2⟩
      _ = n * n * (η / 2 * ∑ p ∈ primesIn ℓ P, Real.log p / p +
          Nat.card ι * ∑ p ∈ primesIn ℓ P, Real.log p / p * (placesOver D p {v | (p, v) ∈ S}).toReal) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Measure.real]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ε := by grw [w, sum_primesIn_le]; linarith
  · rw [← div_le_iff₀ e, Finset.sum_div] at l
    have n (p : Nat.Primes) 𝔭 (X X' : L.Sub ι) := div_nonneg ((integral_nonneg fun _ => locDist_nonneg ..).trans
      (o.factors.integral_locDist_le X X' (div_pos (mul_pos pt (Y.exp_pos c)) (prime_pos p)) p 𝔭)) e.le
    simp only [mul_div_assoc _ _ ε, Finset.sum_div] at l
    grw [← ENNReal.ofReal_le_ofReal l, window_apply, ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (weight_pos p).le (Finset.sum_nonneg fun _ _ => n ..)]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [ENNReal.ofReal_mul (weight_pos p).le, ENNReal.ofReal_sum_of_nonneg fun _ _ => n ..]
    refine mul_le_mul' le_rfl (le_trans (measure_mono ?_) ((measure_biUnion_finset_le ..).trans
      (Finset.sum_le_sum fun 𝔭 _ => o.factors.markov_thickDist _ _ (mul_pos pt (Y.exp_pos c)) e p 𝔭)))
    rintro v ⟨g, d⟩
    obtain ⟨𝔭, s⟩ := o.given.1 g
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨s.2.mem, s.1⟩) ⟨s.2, o.cls s ▸ d.le⟩

theorem isCode {A} (a : IsLipschitz q div A) : θ.IsCode A := by
  refine ⟨a.uniformContinuous, a.height.auxCondition_of_finiteHeight, o.crosses_iff.2 fun ℓ ε e => ?_⟩
  obtain ⟨η, pos, lt⟩ := exists_pos_mul_lt e (Real.log 4 * Real.exp ℓ * Module.finrank ℚ F)
  obtain ⟨C, k⟩ := a.congruent
  obtain ⟨t, pt, l⟩ := exists_pos_mul_lt pos C
  refine ⟨t, pt, fun c => (eventually_primesIn ((sum_factors_le o.factors).and (eventually_primesAbove.2 (k t pt))) ℓ).mono fun P k => ?_⟩
  refine (Finset.sum_le_sum fun p m => mul_le_mul_of_nonneg_left ((k p m).1 _ η pos.le fun 𝔭 deg => ?_) (weight_pos p).le).trans ?_
  · simpa [deg, Flow.exp, Real.exp_add, Real.exp_neg, Real.exp_log (prime_pos p), div_eq_mul_inv, mul_assoc] using
      ((k p m).2 𝔭 (mem_primesAbove_of_eq deg) (deg ▸ p.2) (c * (q.map (primeClass 𝔭))⁻¹) 1 le_rfl).trans l.le
  · grw [← Finset.sum_mul, sum_primesIn_le]; linarith

theorem isCode_map [World L'] [Sheaves L'] [Places L'] (φ : Ext L L') {D'} {θ' : Classes D' Y} (o' : GivesPrimeIdealClasses q (φ.div <| div ·) θ') (h : θ.IsCode A) :
    θ'.IsCode fun c => φ (A c) := by
  refine ⟨φ.isometry.uniformContinuous.comp h.uniformContinuous, fun ε e => (h.cheap ε e).imp fun C k c => ?_, o'.crosses_iff.2 ?_⟩
  · obtain ⟨X, b, d, l⟩ := k c
    exact ⟨φ X, φ.bdl_iff.2 b, (φ.dist_eq ..).trans_le d, (φ.ht_eq b).trans_le l⟩
  · simpa only [MeanRule, ← map_smul, φ.distAt_eq] using o.crosses_iff.1 h.crosses

theorem isCode_quotient {q' : Onto F Y'} {f : Y →ₜ* Y'} (e : ∀ c, f (q.map c) = q'.map c) {A} (a : IsLipschitz q' div A) : θ.IsCode fun c => A (f c) := by
  obtain ⟨θ', o'⟩ := exists_primeIdealClasses_of_factors q' o.factors
  refine isCode_comp (o'.isCode a) f (q.surjective.forall.2 (by simp [e])) fun ε p => .of_forall fun x g => ?_
  obtain ⟨𝔭, s⟩ := o.given.1 g
  exact ⟨o'.given.2 ⟨𝔭, s⟩, by simpa [o.cls s, o'.cls s, e]⟩

end GivesPrimeIdealClasses

variable (θ) in
def Moves : Prop := ∀ g : Y, g ≠ 1 → ∃ A : Y → L.Sub Unit, θ.IsCode A ∧ A g ≠ A 1

theorem GivesPrimeIdealClasses.moves (o : GivesPrimeIdealClasses q div θ) (codes : EnoughCodes div) (ker : ∀ c, q.map c = 1 → c ∈ Ideles.U F 1) : Moves θ := q.surjective.forall.2 fun g n => by
  obtain ⟨N, z, sub⟩ := Ideles.exists_U_subset ((map_continuous q.map).tendsto' 1 1 (map_one _) (isOpen_ne.mem_nhds n.symm))
  let S := q.map.ker ⊔ Ideles.U F N
  have closed : IsClosed (S : Set (Cl F)) := by
    rw [Subgroup.mul_normal]; exact (isClosed_singleton.preimage (map_continuous q.map)).mul_right_of_isCompact Ideles.isCompact_U
  have le : S ≤ Ideles.U F 1 := sup_le (fun c => ker c) (Ideles.U_le (one_dvd N))
  let q' := Ideles.toQuotient S closed fun _ m => Ideles.pos_of_U (le m)
  obtain ⟨A, a, inj⟩ := codes q' (Ideles.lie_quotient z le_sup_right) fun c e => le (Ideles.toQuotient_eq_one.1 e)
  obtain ⟨f, e⟩ := q.exists_factor q'.map fun c m => Ideles.toQuotient_eq_one.2 (Subgroup.mem_sup_left m)
  refine ⟨_, o.isCode_quotient e a, inj.ne fun k => ?_⟩
  obtain ⟨x, m, u, l, rfl⟩ := Subgroup.mem_sup.1 (Ideles.toQuotient_eq_one.1 ((e g).symm.trans (k.trans (map_one f))))
  exact sub l (by rw [map_mul, show q.map x = 1 from m, one_mul])

end Maass.Legs.ReciprocityClassField.ClassField
