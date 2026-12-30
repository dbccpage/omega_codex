import Gln.GaussianModel.Foundations.Moduli.Germ.Defs
import Gln.GaussianModel.Foundations.Moduli.Germ.Strip.Volume

noncomputable section
namespace GaussianFoundations.Moduli.Germ.Strip
open Set MeasureTheory Filter Topology
variable {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] {N t : ℝ} {y y' : Fin 4 → ℝ → α}
  {U V : Set (Fin 4 → ℝ)} {W Y : α} {i j : Fin 4}

theorem forall_four {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by simp [Fin.forall_fin_succ]

macro "coords" : tactic => `(tactic| (simp only [IsUpperSet, Pi.le_def, forall_four, mem_ofPred_eq, mem_Icc, mem_inter_iff, mem_union, prism,
  ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true, false_implies, true_implies]; grind -funext (splits := 40)))

theorem event_le (h : ∀ c ∈ U, (∀ i, c i ∈ Icc 0 N) → ∀ W, (∀ i, W ≤ y i (c i)) → W ≤ Y) : event N y U ≤ Y :=
  Flag.lub_le fun c => h c c.2.1 c.2.2 _ fun i => Finset.inf_le (Finset.mem_univ i)

theorem le_event {c} (m : c ∈ U) (b : ∀ i, c i ∈ Icc 0 N) (h : ∀ i, W ≤ y i (c i)) : W ≤ event N y U :=
  le_trans (by simpa using h) (Flag.le_lub _ ⟨c, m, b⟩)

theorem event_mono (h : ∀ c ∈ U, (∀ i, c i ∈ Icc 0 N) → c ∈ V := by coords) : event N y U ≤ event N y V :=
  event_le fun c m b _ => le_event (h c m b) b

theorem event_union : event N y U ⊔ event N y V = event N y (U ∪ V) :=
  le_antisymm (sup_le (event_mono fun _ m _ => .inl m) (event_mono fun _ m _ => .inr m))
    (event_le fun _ m b _ h => m.elim (fun m => le_sup_of_le_left (le_event m b h)) fun m => le_sup_of_le_right (le_event m b h))

theorem upper_coord (i : Fin 4) (t : ℝ) : IsUpperSet {p : Fin 4 → ℝ | t ≤ p i} := fun _ _ l h => h.out.trans (l i)
theorem upper_sum (i j : Fin 4) (t : ℝ) : IsUpperSet {p : Fin 4 → ℝ | t ≤ p i + p j} := fun _ _ l h => h.out.trans (add_le_add (l i) (l j))

structure IsTree (N : ℝ) (y : Fin 4 → ℝ → α) : Prop where
  pos : 0 < N
  anti (i : Fin 4) : Antitone (y i)
  top (i : Fin 4) : y i 0 = ⊤
  law : IsLaw N y

def region (N : ℝ) (U : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ) := {p | (∀ i, p i ∈ Icc 0 (side N i)) ∧ (fun i => min (p i) N) ∈ U}

theorem le_side (h : 0 < N) (i) : N ≤ side N i := le_mul_of_one_le_left h.le (by simp)

theorem region_eq : region N U = Icc 0 (side N) ∩ (fun p i => min (p i) N) ⁻¹' U := by ext; simp [region, forall_and, Pi.le_def]

theorem region_ne_top : volume (region N U) ≠ ⊤ := region_eq ▸ measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne

theorem measurable_region (u : IsUpperSet U) : NullMeasurableSet (region N U) :=
  region_eq ▸ measurableSet_Icc.nullMeasurableSet.inter
    (u.preimage (f := fun (p : Fin 4 → ℝ) i => min (p i) N) fun _ _ l i => min_le_min_right _ (Pi.le_def.1 l i)).ordConnected.nullMeasurableSet

namespace IsTree
variable (T : IsTree N y)
include T

theorem rk_eq (u : IsUpperSet U) : rk (event N y U) = volume.real (region N U) / (24 * N ^ 4) := T.law u

theorem coord (i) (l : t ≤ N) : y i t = event N y {p | t ≤ p i} := by
  refine le_antisymm (le_event (c := Pi.single i (max t 0)) (by simp) (fun k => ?_) fun k => ?_) (event_le fun c m _ _ h => (h i).trans (T.anti i m))
  · by_cases e : k = i <;> simp [e, l, T.pos.le]
  · by_cases e : k = i <;> obtain h | h := le_total t 0 <;> simp [e, h, T.top]

theorem inter (u : IsUpperSet U := by coords) (v : IsUpperSet V := by coords) : event N y U ⊓ event N y V = event N y (U ∩ V) := by
  refine (eq_of_le_of_rk_le (le_inf (event_mono fun _ m _ => m.1) (event_mono fun _ m _ => m.2)) ?_).symm
  have h := rk_sup_add_inf (event N y U) (event N y V)
  have k := measureReal_union_add_inter₀ (s := region N U) (measurable_region (N := N) v) region_ne_top region_ne_top
  rw [show region N U ∪ region N V = region N (U ∪ V) by ext; simp only [region, mem_union, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]; tauto,
    show region N U ∩ region N V = region N (U ∩ V) by ext; simp only [region, mem_union, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]; tauto] at k
  rw [event_union, T.rk_eq u, T.rk_eq v, T.rk_eq (u.union v)] at h
  rw [T.rk_eq (u.inter v)]
  linear_combination h - k / (24 * N ^ 4)

theorem le_iInter {β : Type} [Countable β] {U : β → Set (Fin 4 → ℝ)} (u : ∀ b, IsUpperSet (U b)) (h : ∀ b, W ≤ event N y (U b)) :
    W ≤ event N y (⋂ b, U b) := by
  classical
  have up (s : Finset β) : IsUpperSet (⋂ b ∈ s, U b) := isUpperSet_iInter₂ fun b _ => u b
  have fin (s : Finset β) : W ≤ event N y (⋂ b ∈ s, U b) := by
    induction s using Finset.induction with
    | empty => exact le_event (c := 0) (by simp) (by simp [T.pos.le]) (by simp [T.top])
    | insert b s _ ih => rw [Finset.set_biInter_insert, ← T.inter (u b) (up s)]; exact le_inf (h b) ih
  have lim := tendsto_measure_iInter_atTop (μ := volume) (s := fun s : Finset β => region N (⋂ b ∈ s, U b)) (fun s => measurable_region (up s))
    (fun s t l p m => ⟨m.1, biInter_subset_biInter_left l m.2⟩) ⟨∅, region_ne_top⟩
  rw [show ⋂ s : Finset β, region N (⋂ b ∈ s, U b) = region N (⋂ b, U b) by
    ext; simp only [region, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨(h ∅).1, fun b => (h {b}).2 b (by simp)⟩, fun h _ => ⟨h.1, fun b _ => h.2 b⟩⟩] at lim
  refine sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right ?_).symm
  rw [T.rk_eq (isUpperSet_iInter u)]
  exact ge_of_tendsto' (((ENNReal.tendsto_toReal region_ne_top).comp lim).div_const _) fun s =>
    (rk_mono (sup_le (fin s) (event_mono (by simp +contextual)))).trans (T.rk_eq (up s)).le

theorem le_sum (l : t ≤ N) (h : ∀ a, 0 ≤ a → a ≤ t → W ≤ y i a ⊔ y j (t - a)) : W ≤ event N y {p | t ≤ p i + p j} := by
  refine (T.le_iInter (U := fun a : {a : ℚ // 0 ≤ (a : ℝ) ∧ a ≤ t} => {p | a.1 ≤ p i} ∪ {p | t - a.1 ≤ p j})
    (fun _ => (upper_coord ..).union (upper_coord ..)) fun ⟨a, p, q⟩ => ?_).trans (event_mono fun c m b => ?_)
  · rw [← event_union, ← T.coord i (q.trans l), ← T.coord j (by linarith)]; exact h a p q
  · refine le_of_not_gt (α := ℝ) fun n => ?_
    obtain ⟨a, p, q⟩ := exists_rat_btwn (lt_sub_iff_add_lt.2 n)
    obtain m | m := mem_iInter.1 m ⟨a, (b i).1.trans p.le, by linarith [(b j).1]⟩ <;> linarith [m.out]

theorem move (anti : Antitone (y' j)) (n : j ≠ i) (e : ∀ k ≠ i, y' k = y k) (b : Below N (y' i) (y i) (y' j)) (v : IsUpperSet V)
    (h : ∀ c ∈ U, (∀ k, c k ∈ Icc 0 N) → ∀ p : Fin 4 → ℝ, 0 ≤ p i → min (c i + c j) N ≤ p i + p j → (∀ k ≠ i, c k ≤ p k) → p ∈ V) :
    event N y' U ≤ event N y V := event_le fun c m k W w => by
  have l : c i ≤ min (c i + c j) N := le_min (by simpa using (k j).1) (k i).2
  have h₁ : W ≤ event N y {p | min (c i + c j) N ≤ p i + p j} := T.le_sum (min_le_right ..) fun a p q =>
    (le_inf (w i) ((w j).trans (anti (sub_le_iff_le_add'.2 (min_le_left (c i + c j) N))))).trans
      ((b (k i).1 (sub_nonneg.2 l) p (sub_nonneg.2 q) (by ring) (by simp)).trans_eq (by rw [e j n]))
  have h₂ : W ≤ event N y (Ici (Function.update c i 0)) := le_event (c := Function.update c i 0) self_mem_Ici
    (fun r => by by_cases q : r = i <;> simp [q, T.pos.le, (k r).1, (k r).2]) fun r => by
      by_cases q : r = i
      · simp [q, T.top]
      · simpa [q, e r q] using w r
  refine (le_inf h₁ h₂).trans ((T.inter (upper_sum ..) (isUpperSet_Ici _)).trans_le (event_mono fun p q r => h c m k p (r i).1 q.1 fun r n => ?_))
  simpa [n] using q.2 r

theorem exc_event_eq_volume (u : IsUpperSet U) (v : IsUpperSet V) : exc (event N y U) (event N y V) = volume.real (region N (U \ V)) / (24 * N ^ 4) := by
  have := measureReal_inter_add_sdiff₀ (s := region N U) (measurable_region (N := N) v) region_ne_top
  rw [show region N U \ region N V = region N (U \ V) by ext; simp only [region, mem_union, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]; tauto,
    show region N U ∩ region N V = region N (U ∩ V) by ext; simp only [region, mem_union, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]; tauto] at this
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, T.inter u v, T.rk_eq u, T.rk_eq (u.inter v), ← this]; ring

theorem excess_two_flags (n : i ≠ j) {a b} (ha : a ∈ Icc 0 N) (hb : b ∈ Icc 0 N) (l : t ≤ N) :
    exc (y i a ⊓ y j b) (event N y {p | t ≤ p i + p j}) = area (t - a - b) / (side N i * side N j) := by
  obtain ⟨k, r, bij⟩ : ∃ k r, Function.Bijective ![r, k, i, j] := by revert i j; decide
  have s i := le_side T.pos i
  have p i := T.pos.trans_le (s i)
  have e : 24 * N ^ 4 = side N r * side N k * side N i * side N j := by
    refine .trans ?_ ((bij.prod_comp (side N)).symm.trans (Fin.prod_univ_four _))
    simp [Fin.prod_univ_four, side]; ring
  have v := volume_prism (preserving_shear i j k r (fun _ => 0) (fun _ => 0) bij) (measurableSet_triangle a b t)
    (measurableSet_Icc (a := 0) (b := side N k)) (measurableSet_Icc (a := 0) (b := side N r))
  rw [T.coord i ha.2, T.coord j hb.2, T.inter (upper_coord ..) (upper_coord ..), T.exc_event_eq_volume ((upper_coord ..).inter (upper_coord ..)) (upper_sum ..),
    Measure.real, Eq.trans (a := volume (region N (({p | a ≤ p i} ∩ {p | b ≤ p j}) \ {p | t ≤ p i + p j}))) (congrArg (volume : Measure (Fin 4 → ℝ)) ?_) v, e]
  · have := p k; have := p r
    simp [volume_triangle, area_nonneg, (p _).le]; field_simp
  · ext q
    have := s i; have := s j
    simp only [region, triangle, mem_ofPred_eq]; rw [bij.2.forall, forall_four]
    simp only [Matrix.cons_val, mem_Icc, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod, zero_add] at ha hb ⊢
    clear v e s p bij; grind -funext (splits := 40)

theorem region_diff (v : ∀ p, (∀ i, 0 ≤ p i) → p ∉ V → ∀ i, p i < N) : region N (U \ V) = {p | (∀ i, 0 ≤ p i) ∧ p ∈ U ∧ p ∉ V} := by
  have e {p : Fin 4 → ℝ} (h : ∀ i, p i < N) : (fun i => min (p i) N) = p := funext fun i => min_eq_left (h i).le
  ext p; constructor
  · rintro ⟨b, m⟩
    rw [e fun i => by simpa using v _ (fun i => le_min (b i).1 T.pos.le) m.2 i] at m
    exact ⟨fun i => (b i).1, m⟩
  · rintro ⟨b, m⟩
    exact ⟨fun i => ⟨b i, (v p b m.2 i).le.trans (le_side T.pos i)⟩, by rwa [e (v p b m.2)]⟩

variable {f g : (Fin 4 → ℝ) → ℝ} (C : Coords f g) {c A B : ℝ} (hc : 0 ≤ c) (t a : ℝ) (hA : 0 ≤ A) (b : ℝ) (hB : 0 ≤ B)
include C hc hA hB

omit T C in
theorem prism_nonneg : 0 ≤ (area t - area (t - c)) * A * B := mul_nonneg (mul_nonneg (sub_nonneg.2 (area_mono (sub_le_self _ hc))) hA) hB

theorem excess_le_of_isUpperSet (u : IsUpperSet U := by coords) (v : IsUpperSet V := by coords) (low : ∀ p, (∀ i, 0 ≤ p i) → p ∉ V → ∀ i, p i < N := by coords)
    (h : ∀ p, (∀ i, 0 ≤ p i) ∧ p ∈ U ∧ p ∉ V → p ∈ prism f g c t a A b B := by coords) :
    exc (event N y U) (event N y V) ≤ (area t - area (t - c)) * A * B / (24 * N ^ 4) := by
  rw [T.exc_event_eq_volume u v, T.region_diff low]; gcongr
  exact ENNReal.toReal_le_of_le_ofReal (prism_nonneg hc t hA hB) ((measure_mono h).trans (C.volume hc hA hB t a b).le)

theorem le_excess_of_isUpperSet (u : IsUpperSet U := by coords) (v : IsUpperSet V := by coords) (low : ∀ p, (∀ i, 0 ≤ p i) → p ∉ V → ∀ i, p i < N := by coords)
    (h : ∀ p ∈ prism f g c t a A b B, (∀ i, 0 ≤ p i) ∧ p ∈ U ∧ p ∉ V := by coords) :
    (area t - area (t - c)) * A * B / (24 * N ^ 4) ≤ exc (event N y U) (event N y V) := by
  rw [T.exc_event_eq_volume u v]; gcongr
  refine (ENNReal.ofReal_le_iff_le_toReal region_ne_top).1 ((C.volume hc hA hB t a b).ge.trans (measure_mono ?_))
  rwa [T.region_diff low]

end IsTree
end GaussianFoundations.Moduli.Germ.Strip
