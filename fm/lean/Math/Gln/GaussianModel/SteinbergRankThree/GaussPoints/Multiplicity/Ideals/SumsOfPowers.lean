import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.Comparison

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Finset
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {V : Hodge.Variety F} (B : Fibre V.const) (a : Letters F) {α β : Type*}

open Classical in
def sumColength (s : Finset α) (I : α → ℝ → B.κ.Sub Unit) (ε r : ℝ) : ℝ :=
  B.colengths (a.power V.const r).1.source (a.power V.const r).1.kernel (s.image fun i => (I i r, ε)) / r ^ 2

@[irreducible] def multOf (s : Finset α) (h : α → B.Arc → ℝ≥0∞) : ℝ :=
  sSup {x | ∃ I : α → _, ∃ ε > 0, (∀ i ∈ s, B.Ideals a (h i) (I i)) ∧ scaleMean (B.sumColength a s I ε) = x}

def mults (s : Finset (B.Arc → ℝ≥0∞)) : ℝ := B.multOf a s id

def Reached (h : B.Arc → ℝ≥0∞) : Prop := ∃ K, B.Approach a h K

variable {B a} {s : Finset α} {t : Finset β} {f : α → B.Arc → ℝ≥0∞} {g : β → B.Arc → ℝ≥0∞} {h : B.Arc → ℝ≥0∞} {I : α → ℝ → B.κ.Sub Unit} {ε c d : ℝ}

theorem multOf_le (l : ∀ I : α → _, ∀ ε > 0, (∀ i ∈ s, B.Ideals a (f i) (I i)) → scaleMean (B.sumColength a s I ε) ≤ c) : B.multOf a s f ≤ c := by
  unfold multOf; exact csSup_le ⟨_, _, 1, one_pos, fun _ _ => ideals_unit, rfl⟩ fun _ ⟨I, ε, p, i, e⟩ => e ▸ l I ε p i

variable [Complete F] (fin : a.Finite V)
include fin

theorem abs_sumColength_le (r) : |B.sumColength a s I ε r| ≤ a.cls V ⬝ a.cls V := by
  rw [sumColength, abs_of_nonneg (div_nonneg (colengths_mem (finite_source fin r)).1 (sq_nonneg r))]
  exact div_le_of_le_mul₀ (sq_nonneg r) (by simpa using (Variety.cls_dot_nonneg ..).trans (fin.volume_power 1))
    ((colengths_mem (finite_source fin r)).2.trans (by simpa using fin.volume_power r))

theorem bounded_sum : ∃ C, ∀ r, |B.sumColength a s I ε r| ≤ C := ⟨_, abs_sumColength_le fin⟩

theorem mean_le_volume : scaleMean (B.sumColength a s I ε) ≤ a.cls V ⬝ a.cls V :=
  (isScaleMean _ (bounded_sum fin)).1 _ (.of_forall fun r => le_of_abs_le (abs_sumColength_le fin r))

theorem le_multOf (i : ∀ i ∈ s, B.Ideals a (f i) (I i)) (e : 0 < ε) : scaleMean (B.sumColength a s I ε) ≤ B.multOf a s f := by
  unfold multOf; exact le_csSup ⟨_, fun _ ⟨_, _, _, _, e⟩ => e ▸ mean_le_volume fin⟩ ⟨I, ε, e, i, rfl⟩

theorem mults_le_volume {s} : B.mults a s ≤ a.cls V ⬝ a.cls V := multOf_le fun _ _ _ _ => mean_le_volume fin

theorem multOf_singleton (i : α) : B.multOf a {i} f = B.mult a (f i) :=
  le_antisymm (multOf_le fun _ _ e h => (h i (mem_singleton_self i)).le_mult fin e)
    (mult_le fun I _ e h => le_multOf (s := {i}) (I := fun _ => I) fin (by simpa) e)

theorem mults_singleton : B.mults a {h} = B.mult a h := multOf_singleton fin h

variable (W : Whole V)
include W

theorem eventually_mean_le {K : β → ℝ → ℝ → B.κ.Sub Unit} (i : ∀ i ∈ s, B.Ideals a (f i) (I i)) (k : ∀ j ∈ t, B.Approach a (g j) (K j)) (e : 0 < ε)
    (p : 0 < d) (l : ∀ j ∈ t, ∃ i ∈ s, ∀ w, min (f i w) 1 ≤ g j w + .ofReal d) : ∀ᶠ δ in 𝓝[>] 0,
      scaleMean (B.sumColength a s I ε) ≤ scaleMean (B.sumColength a t (K · δ) δ) + #t * (8 / ε * (a.cls V ⬝ a.cls V)) * d := by
  classical
  choose π m l using fun j : t => l j j.2
  filter_upwards [eventually_all.2 fun j : t => (k j j.2).potential_le (i _ (m j)) (l j) p, Ioo_mem_nhdsGT (half_pos e)] with δ h ⟨z, q⟩
  refine scaleMean_le (bounded_sum fin) (bounded_sum fin) ?_
  filter_upwards [eventually_all.2 h, eventually_gt_atTop 0] with r h r0
  have x := finite_source fin r
  have error := mul_le_mul (div_le_div_of_nonneg_left (a := 4 * d) (b := ε - δ) (by positivity) (half_pos e) (by linarith)) (fin.volume_power r)
    (Variety.cls_dot_nonneg ..) (by positivity)
  have step (u : Finset t) : B.colengths (a.power V.const r).1.source (a.power V.const r).1.kernel (s.image fun i => (I i r, ε)) ≤
      B.colengths (a.power V.const r).1.source (a.power V.const r).1.kernel (u.image (fun j => (K j.1 δ r, δ)) ∪ s.image fun i => (I i r, ε)) +
        #u * (4 * d / (ε / 2) * (a.cls V ⬝ a.cls V * r ^ 2)) := by
    induction u using Finset.induction with
    | empty => simp
    | insert j u n ih =>
      rw [image_insert, insert_union, card_insert_of_notMem n, Nat.cast_succ]
      grw [ih, colengths_absorb x W r0 (by positivity) (show δ < ε by linarith) (((k j j.2).ideals δ z).le r) ((i _ (m j)).le r) (h j)
        (mem_union_right _ (mem_image_of_mem (fun i => (I i r, ε)) (m j))), Sys.sys_source]
      linarith
  grw [sumColength, step univ, add_div]
  refine add_le_add (div_le_div_of_nonneg_right (colengths_anti x fun p m => ⟨p, mem_union_left _ (by simpa using m), le_rfl⟩) (sq_nonneg r)) (le_of_eq ?_)
  rw [card_univ, Fintype.card_coe]; field_simp; ring

theorem tendsto_multOf {K : α → ℝ → ℝ → B.κ.Sub Unit} (k : ∀ i ∈ s, B.Approach a (f i) (K i)) :
    Tendsto (fun δ => scaleMean (B.sumColength a s (K · δ) δ)) (𝓝[>] 0) (𝓝 (B.multOf a s f)) := by
  refine tendsto_order.2 ⟨fun c l => ?_, fun c l => eventually_mem_nhdsWithin.mono fun δ p => (le_multOf fin (fun i m => (k i m).ideals δ p) p).trans_lt l⟩
  refine by_contra fun n => l.not_ge (multOf_le fun I ε e i => not_lt.1 fun l => n ?_)
  obtain ⟨d, p, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (#s * (8 / ε * (a.cls V ⬝ a.cls V)))
  exact (eventually_mean_le fin W i k e p fun i m => ⟨i, m, by simp⟩).mono fun δ h => by linarith

theorem Approach.mult_le {K} (k : B.Approach a h K) (l : ∀ δ > 0, B.meanColength a (K δ) δ ≤ c) : B.mult a h ≤ c :=
  (multOf_singleton (f := fun _ => h) fin ()).ge.trans (le_of_tendsto (tendsto_multOf fin W fun _ _ => k) (eventually_mem_nhdsWithin.mono l))

theorem exists_lt_multOf (l : c < B.multOf a s f) (n : ℕ) : ∃ d > 0, ∀ (t : Finset β) (g : β → B.Arc → ℝ≥0∞), #t ≤ n → (∀ j ∈ t, B.Reached a (g j)) →
    (∀ j ∈ t, ∃ i ∈ s, ∀ w, min (f i w) 1 ≤ g j w + .ofReal d) → c < B.multOf a t g := by
  refine by_contra fun no => l.not_ge (multOf_le fun I ε e i => not_lt.1 fun l => no ?_)
  obtain ⟨d, p, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (n * (8 / ε * (a.cls V ⬝ a.cls V)))
  refine ⟨d, p, fun t g few k near => ?_⟩
  choose! K k using k
  obtain ⟨δ, h, z⟩ := ((eventually_mean_le fin W i k e p near).and eventually_mem_nhdsWithin).exists
  have := (abs_nonneg _).trans (abs_sumColength_le (s := s) (I := I) (ε := ε) fin 0)
  grw [few] at h
  linarith [le_multOf fin (fun i m => (k i m).ideals δ z) z]

theorem multOf_mono (k : ∀ j ∈ t, B.Reached a (g j)) (l : ∀ j ∈ t, ∃ i ∈ s, f i ≤ g j) : B.multOf a s f ≤ B.multOf a t g :=
  le_of_forall_lt fun _ lt => let ⟨_, _, h⟩ := exists_lt_multOf fin W lt #t
    h t g le_rfl k fun j m => (l j m).imp fun _ h => ⟨h.1, fun w => min_le_of_left_le (le_add_right (h.2 w))⟩

variable {s t : Finset (B.Arc → ℝ≥0∞)}

theorem mults_mono (k : ∀ g ∈ t, B.Reached a g) (l : ∀ g ∈ t, ∃ f ∈ s, f ≤ g) : B.mults a s ≤ B.mults a t := multOf_mono fin W k l

theorem mults_anti (k : ∀ f ∈ s, B.Reached a f) (l : s ⊆ t) : B.mults a t ≤ B.mults a s := mults_mono fin W k fun f m => ⟨f, l m, le_rfl⟩

variable [DecidableEq (B.Arc → ℝ≥0∞)]

theorem mults_absorb {f} (k : ∀ g ∈ insert h s, B.Reached a g) (m : f ∈ s) (l : f ≤ h) : B.mults a s ≤ B.mults a (insert h s) :=
  mults_mono fin W k ((forall_mem_insert ..).2 ⟨⟨f, m, l⟩, fun g m => ⟨g, m, le_rfl⟩⟩)

theorem mults_super (k : ∀ f ∈ s ∪ t, B.Reached a f) : B.mults a s + B.mults a t ≤ B.mults a (s ∩ t) + B.mults a (s ∪ t) := by
  choose! K k using k
  have h {u} (l : u ⊆ s ∪ t) := tendsto_multOf (f := id) fin W fun f m => k f (l m)
  refine le_of_tendsto_of_tendsto' ((h subset_union_left).add (h subset_union_right)) ((h inter_subset_union).add (h le_rfl)) fun δ => ?_
  simp only [← _root_.map_add]
  refine (scaleMean_le (bounded_add (bounded_sum fin) (bounded_sum fin)) (bounded_add (bounded_sum fin) (bounded_sum fin))
    (.of_forall fun r => ?_)).trans_eq (add_zero _)
  simp only [Pi.add_apply, sumColength, ← add_div, add_zero]; gcongr ?_ / _
  classical
  exact colengths_super (finite_source fin r) (image_subset_image inter_subset_left) (image_subset_image inter_subset_right)
    fun p m => by rwa [image_union, mem_union] at m

theorem eventually_lt_mults (k : ∀ f ∈ s, B.Reached a f) (l : c < B.mults a (insert h s)) :
    ∀ᶠ u : ℝ≥0 in 𝓝 1, ∀ g, B.Reached a g → u • h ≤ g → c < B.mults a (insert g s) := by
  obtain ⟨d, p, near⟩ := exists_lt_multOf (β := B.Arc → ℝ≥0∞) fin W l (#s + 1)
  filter_upwards [(NNReal.continuous_coe.tendsto 1).eventually_const_le (sub_lt_self 1 p)] with u big g r le
  refine near _ _ (card_insert_le ..) (by simpa [r] using k) ((forall_mem_insert ..).2 ⟨⟨h, by simp, fun w => ?_⟩, fun f m => ⟨f, by simp [m]⟩⟩)
  have one : (1 : ℝ≥0∞) ≤ u + .ofReal d := by simpa [ENNReal.ofReal_add, p.le] using ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.1 big)
  refine (le_mul_of_one_le_left' one).trans ((add_mul ..).trans_le (add_le_add ?_ (mul_le_of_le_one_right' (min_le_right ..))))
  exact (mul_le_mul_right (min_le_left ..) _).trans (le w)

end SteinbergRankThree.Gauss.Fibre
