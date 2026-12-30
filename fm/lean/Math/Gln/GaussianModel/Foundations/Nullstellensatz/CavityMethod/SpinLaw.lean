import Gln.GaussianModel.Foundations.Nullstellensatz.CavityMethod.Spins
import Gln.GaussianModel.Foundations.Nullstellensatz.CavityMethod.GibbsConditioning
import Gln.GaussianModel.Foundations.Nullstellensatz.CavityMethod.SpinDirection
import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Averages
import Gln.GaussianModel.Foundations.Nullstellensatz.Symmetry.CompactLieGroups

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Cavity
open Galois MeasureTheory Set Filter Topology Correction

section
variable {T : Type*} [MeasurableSpace T] (μ : Measure T) [IsFiniteMeasure μ]

theorem exists_measure {f : Set T → ℝ} {C : ℝ} (pos : ∀ V, 0 ≤ f V) (le : ∀ V, MeasurableSet V → f V ≤ C * μ.real V)
    (add : ∀ V W, MeasurableSet V → MeasurableSet W → Disjoint V W → f (V ∪ W) = f V + f W) :
    ∃ ν : Measure T, ∀ V, MeasurableSet V → ν V = .ofReal (f V) := by
  refine ⟨.ofMeasurable (fun V _ => .ofReal (f V)) (by simpa using le ∅ .empty) fun V m d => ?_, Measure.ofMeasurable_apply⟩
  have k n : MeasurableSet (⋃ k ≥ n, V k) := .biUnion (to_countable _) fun _ _ => m _
  have s n : f (⋃ k, V k) - f (⋃ k ≥ n, V k) = ∑ k ∈ .range n, f (V k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, show ⋃ k ≥ n, V k = V n ∪ ⋃ k ≥ n + 1, V k from
          (congrArg (⋃ k ∈ ·, V k) (Ioi_insert (a := n))).symm.trans (biUnion_insert ..),
        add _ _ (m n) (k _) (disjoint_iUnion₂_right.2 fun k l => d (by omega))]; ring
  have t := (Flag.tendsto_real (l := atTop) μ k (T := ∅) fun x => by
    by_cases! h : ∃ k, x ∈ V k
    · obtain ⟨k, h⟩ := h
      exact (eventually_gt_atTop k).mono fun n l => by simpa using fun j (_ : n ≤ j) => disjoint_left.1 (d (by omega : k ≠ j)) h
    · simp [h]).const_mul C
  replace t := (squeeze_zero (fun _ => pos _) (fun n => le _ (k n)) (by simpa only [measureReal_empty, mul_zero] using t)).const_sub (f (⋃ k, V k))
  simp only [s, sub_zero, ← hasSum_iff_tendsto_nat_of_nonneg fun n => pos (V n)] at t
  rw [← t.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => pos _) t.summable]

theorem rounded {d : T → ℝ} (m : Measurable d) (i : Integrable d μ) {δ : ℝ} {N : ℕ} (δ0 : 0 ≤ δ) (b : ∀ t, d t ∈ Icc 0 (N * δ)) :
    δ * ∑ k ∈ .range N, (μ.real univ - μ.real {t | d t ≤ k * δ}) ∈ Icc (∫ t, d t ∂μ) (∫ t, d t ∂μ + μ.real univ * δ) := by
  have s (k : ℕ) : MeasurableSet {t | d t ≤ k * δ} := m measurableSet_Iic
  have j (k : ℕ) : Integrable ({t | d t ≤ k * δ}ᶜ.indicator fun _ => δ) μ := (integrable_const δ).indicator (s k).compl
  have e : δ * ∑ k ∈ .range N, (μ.real univ - μ.real {t | d t ≤ k * δ}) = ∫ t, ∑ k ∈ .range N, {t | d t ≤ k * δ}ᶜ.indicator (fun _ => δ) t ∂μ := by
    rw [integral_finsetSum _ fun k _ => j k, Finset.mul_sum]
    simp only [integral_indicator_const _ (s _).compl, measureReal_compl (s _), smul_eq_mul, mul_comm δ]
  have p t (n : ℕ) : ∑ k ∈ .range n, {t | d t ≤ k * δ}ᶜ.indicator (fun _ => δ) t ∈ Icc (min (d t) (n * δ)) (min (d t + δ) (n * δ)) := by
    induction n with
    | zero => simpa using add_nonneg (b t).1 δ0
    | succ n ih => rw [Finset.sum_range_succ, indicator_apply]; simp only [mem_compl_iff, mem_ofPred_eq, Nat.cast_succ, add_mul]; grind
  rw [e, ← smul_eq_mul, ← integral_const, ← integral_add i (integrable_const _)]
  exact ⟨integral_mono i (integrable_finsetSum _ fun k _ => j k) fun t => (le_min le_rfl (b t).2).trans (p t N).1,
    integral_mono (integrable_finsetSum _ fun k _ => j k) (i.add (integrable_const _)) fun t => (p t N).2.trans (min_le_left ..)⟩

end

def cost {α : Type*} [Lattice α] (δ : ℝ) (N : ℕ) (Z : ℕ → α) (f : α → ℝ) (X : α) : ℝ := δ * ∑ k ∈ .range N, (f X - f (X ⊓ Z k))

variable {L : Lin} [Tensor L] {G : Type} [Group G] [TopologicalSpace G] {P : Spins} {Z : ℕ → ℕ → ℕ → L.Sub Unit} {Pr : L.Sub Unit → ℝ} {n l N : ℕ} {α m r : ℝ}

structure Splits (P : Spins) (Z : ℕ → ℕ → ℕ → L.Sub Unit) (n : ℕ) (X X' : L.Sub Unit) : Prop where
  left : On (P.sites (Iic n)) X
  right : On (P.sites (Iic n)) X'
  isCompl : IsCompl X X'
  le (v w k) : Z v w k ≤ split X X' (Z v w k)

theorem splits_event {T : Type} [MeasurableSpace T] {u : Label L T} {V} (h : MeasurableSet[events u (P.sites (Iic n))] V)
    (i : ∀ v w k, u.Inv (Z v w k)) : Splits P Z n (u V) (u Vᶜ) :=
  ⟨h.2.1, h.2.2, u.isCompl h.1, fun v w k => by simpa [split] using Label.inv_iff.1 (i v w k) V h.1⟩

structure IsLaw (P : Spins) (Z : ℕ → ℕ → ℕ → L.Sub Unit) (n : ℕ) (Pr : L.Sub Unit → ℝ) : Prop where
  top : Pr ⊤ = 1
  bound : ∃ C, ∀ X, On (P.sites (Iic n)) X → Pr X ∈ Icc 0 (C * rk X)
  super {X Y} : On (P.sites (Iic n)) X → On (P.sites (Iic n)) Y → Pr X + Pr Y ≤ Pr (X ⊔ Y) + Pr (X ⊓ Y)
  compl {X X'} : Splits P Z n X X' → 1 ≤ Pr X + Pr X'
  indep {D X Y} : On (P.sites {0} ∩ D) X → On (P.sites (Iic n) ∩ Dᶜ) Y → Pr (X ⊓ Y) = rk X * Pr Y

theorem IsLaw.exists_measure (h : IsLaw P Z n Pr) {T : Type} [MeasurableSpace T] {u : Label L T} (o : u.In (On (P.sites (Iic n))))
    (i : ∀ v w k, u.Inv (Z v w k)) : ∃ ν : Measure T, IsProbabilityMeasure ν ∧ ∀ V, MeasurableSet V → Pr (u V) = ν.real V := by
  obtain ⟨C, b⟩ := h.bound
  have bot : Pr ⊥ = 0 := by simpa using b ⊥ (Class.bot _)
  have s {V W} (v : MeasurableSet V) (w : MeasurableSet W) : Pr (u V) + Pr (u W) ≤ Pr (u (V ∪ W)) + Pr (u (V ∩ W)) := by
    rw [u.union v w, u.inter v w]; exact h.super (o V) (o W)
  have c {V} (v : MeasurableSet V) := h.compl (splits_event ⟨v, o _, o _⟩ i)
  obtain ⟨ν, e⟩ := Cavity.exists_measure u.law (fun V => (b _ (o V)).1) (fun V m => u.rk_eq m ▸ (b _ (o V)).2) fun V W v w d => by
    have h₁ := s v w; have h₂ := s v.compl w.compl; have h₃ := s (v.union w) (v.union w).compl
    simp only [← compl_inter, ← compl_union, d.inter_eq, compl_empty, union_compl_self, inter_compl_self, u.empty, u.univ, h.top, bot] at h₁ h₂ h₃
    linarith [c v, c w]
  exact ⟨ν, ⟨by simp [e, h.top]⟩, fun V m => by simp [Measure.real, e V m, (b _ (o V)).1]⟩

def price (M : MatrixGroup G) : ℝ := 8 * (8 + (2 * M.κ + 1) ^ 2) + 2

variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {M : MatrixGroup G} {y : ℕ → Label L G} {A : Finset G}

def near (M : MatrixGroup G) (y : ℕ → Label L G) (δ : ℝ) (v w k : ℕ) : L.Sub Unit := (y v * (y w)⁻¹) {g | ‖M g - 1‖ ^ 2 ≤ k * δ}

theorem near_eq [Complete L] {T : Type} [MeasurableSpace T] (u : Label L T) {a b : T → G} (ma : Measurable a) (mb : Measurable b) (s : ℝ) :
    (u.map a ma * (u.map b mb)⁻¹) {g | ‖M g - 1‖ ^ 2 ≤ s} = u {t | ‖M (a t) - M (b t)‖ ^ 2 ≤ s} := by
  rw [Label.inv_map, Label.map_mul_map, Label.map_apply _ (measurableSet_le (by fun_prop) (by fun_prop))]
  congr 1; ext t; simp [← M.norm_sub_right (b t)⁻¹ (a t)]

structure Choices (M : MatrixGroup G) (y : ℕ → Label L G) (α : ℝ) (N l : ℕ) (A : Finset G) (r : ℝ) : Prop where
  pos : 0 < α
  diam (g h) : ‖M g - M h‖ ^ 2 ≤ N * α ^ 2
  two : 2 ≤ l
  large : 1 ≤ l * α
  net (g) : ∃ a ∈ A, ‖M g - M a‖ ≤ α
  r_pos : 0 < r
  dial : ∀ a ∈ A, r ≤ rk (y 0 {a})

variable [CompactSpace G] [Complete L]

theorem IsLaw.exists_event (h : IsLaw P (near M y (α ^ 2)) (2 * l) Pr) (d : Dials P y) (c : Choices M y α N l A r) (m0 : 0 ≤ m) (ma : m ≤ α)
    (mean : ∀ p ∈ (Finset.Ioc 0 (2 * l)).offDiag, cost (α ^ 2) N (near M y (α ^ 2) p.1 p.2) Pr ⊤ = m) :
    ∃ X X', Splits P (near M y (α ^ 2)) l X X' ∧ r * (5 * A.card : ℝ)⁻¹ ≤ Pr X ∧ ∃ p ∈ (Finset.Ioc l (2 * l)).offDiag,
      cost (α ^ 2) N (near M y (α ^ 2) p.1 0) Pr X + cost (α ^ 2) N (near M y (α ^ 2) 0 p.2) Pr X -
        cost (α ^ 2) N (near M y (α ^ 2) p.1 p.2) Pr X ≤ price M * α ^ 2 * Pr X := by
  obtain ⟨u, e, mem⟩ := exists_joint d.commute (.Iic (2 * l))
  simp only [Finset.mem_Iic] at e mem
  have o : u.In (On (P.sites (Iic (2 * l)))) := mem _ (On.closed _) fun v _ V => P.on_mono (d.on v V)
  have com v : u.Commute (y v) := .symm (mem _ (y v).closed_inv fun w _ => d.commute v w)
  have inv v w k : u.Inv (near M y (α ^ 2) v w k) := (com v).mul_right (com w).inv_right _
  obtain ⟨ν, _, law⟩ := h.exists_measure o inv
  have z {v w} (a : v ≤ 2 * l) (b : w ≤ 2 * l) (k) : near M y (α ^ 2) v w k = u {t | ‖M (t v) - M (t w)‖ ^ 2 ≤ k * α ^ 2} := by
    rw [near, ← e v a, ← e w b, near_eq]
  have meas v w (k : ℕ) : MeasurableSet {t : ℕ → G | ‖M (t v) - M (t w)‖ ^ 2 ≤ k * α ^ 2} := measurableSet_le (by fun_prop) (by fun_prop)
  have round (μ : Measure (ℕ → G)) [IsFiniteMeasure μ] {a b : (ℕ → G) → G} (_ : Continuous a) (_ : Continuous b) :=
    rounded μ (d := fun t => ‖M (a t) - M (b t)‖ ^ 2) (by fun_prop) integrable_cont (sq_nonneg α) fun t => ⟨sq_nonneg _, c.diam _ _⟩
  have two : (2 : ℝ) ≤ l := mod_cast c.two
  obtain ⟨g, a, W, w, big, p, off, le⟩ := exists_direction (ν := ν) (x := fun t v => M (t v)) (B := .Ioc 0 l) (B' := .Ioc l (2 * l)) (κ := 2 * M.κ + 1)
    (A := A) (by fun_prop) (by simp) (by simp) (by simp [two_mul]) two (fun v a w b n => by
      have r := round ν (continuous_apply v) (continuous_apply w)
      have q := mean (v, w) (by grind)
      simp only [cost, z (by grind : v ≤ _) (by grind : w ≤ _), top_inf_eq, law _ (meas ..), h.top] at q
      rw [probReal_univ, q] at r; exact ⟨by linarith [r.2], r.1⟩) m0 c.pos ma c.large M fun t s => by
      obtain ⟨g, n⟩ := M.exists_nearest (centre (.Ioc 0 l) fun v => M (t v))
      have : Nonempty (Finset.Ioc 0 l) := ⟨l, by have := c.two; grind⟩
      have k := n.average_le (x := fun v : Finset.Ioc 0 l => t v) (by rw [Finset.sum_coe_sort _ fun v => M (t v), Fintype.card_coe, centre])
      have := M.κ_pos
      grw [Finset.sum_coe_sort _ fun v => ‖M (t v) - _‖ ^ 2, s, Fintype.card_coe, Nat.card_Ioc, Nat.sub_zero, inv_mul_cancel_left₀ (by linarith)] at k
      exact (c.net g).imp fun a h => ⟨h.1, (norm_sub_le_norm_sub_add_norm_sub _ (M g) _).trans (by linarith [h.2])⟩
  set Y := {t : ℕ → G | centre (.Ioc 0 l) (fun v => M (t v)) ∈ W}
  obtain ⟨D, dial, rest⟩ := d.apart
  have coord {v S} (a : v ≤ 2 * l) (o : (y v).In (On S)) : Measurable[events u S] fun t => t v := (measurable_events (by fun_prop)).2 (by rwa [e v a])
  have mY {S} (o : ∀ v ∈ Finset.Ioc 0 l, (y v).In (On S)) : MeasurableSet[events u S] Y :=
    (Finset.measurable_sum _ fun v a => M.measurable.comp (coord (by grind) (o v a))).const_smul (_ : ℝ) w
  have y' := mY fun v a => rest v (by grind)
  have d0 : MeasurableSet[events u (P.sites {0} ∩ D)] {t | t 0 = g} :=
    have := M.isClosedEmbedding.t2Space
    coord (Nat.zero_le _) (fun V => On.inter (P.on_mono (d.on 0 V)) (dial V)) (measurableSet_singleton g)
  have factor {V} (v : MeasurableSet[events u Dᶜ] V) : Pr (u ({t | t 0 = g} ∩ V)) = rk (y 0 {g}) * ν.real V := by
    have := M.isClosedEmbedding.t2Space
    rw [u.inter d0.1 v.1, h.indep d0.2.1 (On.inter (o V) v.2.1), law V v.1, ← e 0 (Nat.zero_le _), Label.map_apply _ (measurableSet_singleton g)]; rfl
  have key {v w} (a : v ≤ 2 * l) (b : w ≤ 2 * l) : cost (α ^ 2) N (near M y (α ^ 2) v w) Pr (u ({t | t 0 = g} ∩ Y)) = rk (y 0 {g}) * (α ^ 2 *
      ∑ k ∈ .range N, ((ν.restrict Y).real univ - (ν.restrict Y).real {t | ‖M (Function.update t 0 g v) - M (Function.update t 0 g w)‖ ^ 2 ≤ k * α ^ 2})) := by
    have q {v} (a : v ≤ 2 * l) : Measurable[events u Dᶜ] fun t => M (Function.update t 0 g v) := by
      obtain rfl | n := eq_or_ne v 0
      · simp
      · simp only [Function.update_of_ne n]; exact M.measurable.comp (coord a (rest v n))
    simp only [cost, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    have f := factor ((((q a).sub (q b)) (t := {x | ‖x‖ ^ 2 ≤ k * α ^ 2}) (measurableSet_le (by fun_prop) (by fun_prop))).inter y')
    rw [z a b, ← u.inter (d0.1.inter y'.1) (meas ..), factor y', measureReal_restrict_apply_univ, measureReal_restrict_apply' y'.1, mul_left_comm, mul_sub (rk _)]
    congr 2; refine .trans ?_ f; congr 2; ext t
    by_cases x : t 0 = g
    · simp [← x, and_comm]
    · simp [x]
  refine ⟨_, _, splits_event ((events_mono (inter_subset_left.trans (P.sites_mono (by simp))) _ d0).inter (mY fun v _ V => P.on_mono (d.on v V))) inv,
    by rw [factor y']; exact mul_le_mul (c.dial g a) big (by positivity) (rk_nonneg _), p, off, ?_⟩
  have r v w := round (ν.restrict Y) (a := fun t => Function.update t 0 g v) (b := fun t => Function.update t 0 g w) (by fun_prop) (by fun_prop)
  rw [key (by grind) (by simp), key (by simp) (by grind), key (by grind) (by grind), factor y', ← mul_add, ← mul_sub, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((sub_le_sub (add_le_add (r _ _).2 (r _ _).2) (r _ _).1).trans ?_) (rk_nonneg _)
  rw [integral_sub integrable_cont integrable_cont, integral_add integrable_cont integrable_cont] at le
  simp only [Function.update_of_ne (by grind : p.1 ≠ 0), Function.update_of_ne (by grind : p.2 ≠ 0), Function.update_self, norm_sub_rev (M g), price,
    measureReal_restrict_apply_univ]
  linarith

end GaussianFoundations.Nullstellensatz.Cavity
