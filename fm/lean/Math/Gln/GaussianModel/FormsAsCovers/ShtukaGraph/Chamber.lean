import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.SmallCharts
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.ThinSimplex
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.PairFibres
import Gln.GaussianModel.AllRanks.TestFunctions.Families

namespace FormsAsCovers.Graph
open Grand Grand.Limit NumberField Tube Filter Topology Module
noncomputable section

theorem eventually_of_nhds {T P : Type*} [TopologicalSpace T] [SecondCountableTopology T] {l : Filter P} [CountableInterFilter l] {s : Set T}
    {Q : P → T → Prop} (h : ∀ t ∈ s, ∃ N ∈ 𝓝 t, ∀ᶠ p in l, ∀ t ∈ N, Q p t) : ∀ᶠ p in l, ∀ t ∈ s, Q p t := by
  choose! N m k using h
  obtain ⟨c, sub, count, cover⟩ := TopologicalSpace.countable_cover_nhdsWithin fun t i => mem_nhdsWithin_of_mem_nhds (m t i)
  filter_upwards [(eventually_countable_ball count).2 fun t i => k t (sub i)] with p h t i
  obtain ⟨u, a, b⟩ := Set.mem_iUnion₂.1 (cover i)
  exact h u a t b

section
variable {k : ℕ} {ι : Type}

abbrev Coord (k : ℕ) := Fin k ⊕ Fin k → ℝ

def cone (L : ι → Dual ℝ (Coord k)) : ConvexCone ℝ (Coord k) where
  carrier := {y | ∀ i, 0 < L i y}
  smul_mem' c z y h i := by simpa using mul_pos z (h i)
  add_mem' x a y b i := by simpa using add_pos (a i) (b i)

@[simp] theorem mem_cone {L : ι → Dual ℝ (Coord k)} {y} : y ∈ cone L ↔ ∀ i, 0 < L i y := .rfl

theorem isOpen_cone [Finite ι] (L : ι → Dual ℝ (Coord k)) : IsOpen (cone L : Set (Coord k)) :=
  isOpen_iff_eventually.2 fun y m => eventually_all.2 fun i => ((L i).continuous_of_finiteDimensional.tendsto y).eventually_const_lt (m i)

variable [NeZero k]

def pack (a b : Fin k → ℝ) (t : ℝ) : Coord k := Sum.elim (a · + b 0) (b · - b 0 + t)

def last : Dual ℝ (Coord k) := .proj (.inr 0)

def entry (i j : Fin k) : Dual ℝ (Coord k) := ⟨⟨fun y => y (.inl i) + y (.inr j) - y (.inr 0), fun _ _ => by simp; ring⟩, fun _ _ => by simp; ring⟩

@[simp] theorem last_pack (a b : Fin k → ℝ) (t) : last (pack a b t) = t := by simp [last, pack]
@[simp] theorem entry_pack (a b : Fin k → ℝ) (t i j) : entry i j (pack a b t) = a i + b j := by simp [entry, pack]; ring

end

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [PairPlaces n P] {ι : Type} {h : linearGL n} {N : Set (linearGL n)} {C : ℝ} {p : P} {B : P → ℝ}

abbrev point (c : Chain n) (t : ℝ) : Coord (frank n) := pack (duration c + left c ·) (right c) t

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem continuous_position : Continuous fun h : linearGL n => position h.1 :=
  ((𝔸.continuous_absDet.comp continuous_subtype_val).log fun _ => (𝔸.absDet_pos _).ne').neg

instance instSecondCountableTopologySubtypeGeneralLinearGroupFin𝔸MemSubgroupLinearGL : SecondCountableTopology (linearGL n) := IsInducing.subtypeVal.secondCountableTopology

namespace Chart
variable (χ : Chart P h N C)

def Has (p : P) : Prop := pole p = 0 ∧ 0 < χ.depth p

theorem exists_chamber_le_depth_and_min [Fintype ι] [Nonempty ι] {f : ι → P → ℝ} (flat : ∀ i, FlatOn {p | χ.Has p} (f i)) : ∃ D, IsDivisor D ∧ 0 ≤ D ∧
    (∀ p, D p ≤ 1 * max (χ.depth p) 0) ∧ (∀ p, χ.Has p → (∀ i, 0 < f i p) → 0 < D p) ∧ ∀ p, pole p = 0 → 0 < D p →
      χ.Has p ∧ D p ≤ χ.depth p ∧ (∀ i, D p ≤ f i p) ∧ ∀ j, f j p ≤ χ.depth p → ∃ i, f i p = D p := by
  choose H _ c _ e using flat
  refine ⟨_, (χ.divisor.min (.inf' Finset.univ_nonempty fun i => (c i).isDivisor)).max .zero, fun _ => le_max_right .., fun p => by grw [one_mul, min_le_left],
    fun p m k => by simp [m.2, ← fun i => (e i p m).1, k], fun p z l => ?_⟩
  have pos := (lt_max_iff.1 l).resolve_right (lt_irrefl _)
  have m : χ.Has p := ⟨z, (lt_min_iff.1 pos).1⟩
  simp only [max_eq_left pos.le, fun i => (e i p m).1]
  have le (i) := Finset.inf'_le (H · p) (Finset.mem_univ i)
  exact ⟨m, min_le_left .., fun i => min_le_of_right_le (le i), fun j k => (Finset.exists_mem_eq_inf' Finset.univ_nonempty (H · p)).imp fun _ q =>
    ((min_eq_right ((le j).trans k)).trans q.2).symm⟩

theorem flat_finite (flat : FlatOn {p | IsFinite (pair p).chain} B) : FlatOn {p | χ.Has p} B := flat.mono fun p m => isFinite_of_stays (χ.tube p m).1

theorem flat_form (flat : FlatOn {p | χ.Has p} B) (L : Dual ℝ (Coord (frank n))) : FlatOn {p | χ.Has p} fun p => L (point (seen p (χ.frame p)) (B p)) := by
  refine FlatOn.congr (.sum fun i _ => ?_) fun p _ => (L.pi_apply_eq_sum_univ _).symm
  refine FlatOn.congr (.const_mul ?_ _) fun _ _ => mul_comm ..
  obtain i | j := i
  exacts [χ.flat i 0, (((χ.flat 0 j).sub (χ.flat 0 0)).add flat).congr (by simp [pack])]

end Chart

theorem chamber [IsGauss (Fld n)] [Finite ι] (L : ι → Dual ℝ (Coord (frank n))) (I : Set ℝ) (flat : FlatOn {p | IsFinite (pair p).chain} B)
    (vertical : ∀ C ≥ 1, ∀ σ ∈ I, ∃ ε > 0, ∀ D, IsDivisor D → 0 ≤ D → (∀ p, pole p = 0 → 0 < D p → ∃ h, Stays (seen p h) ∧ |position h.1 - σ| ≤ ε ∧
      D p ≤ duration (seen p h) ∧ ∀ i, duration (seen p h) ≤ C * L i (point (seen p h) (B p))) → IsVertical pole D)
    (empty : ∀ h : linearGL n, position h.1 ∈ I → ∃ U : ConvexCone ℝ (Coord (frank n)), IsOpen (U : Set (Coord (frank n))) ∧
      (∃ y ∈ U, (∀ i, 0 < L i y) ∧ ∀ i j, 0 < entry i j y) ∧ ∃ N ∈ 𝓝 h, ∀ᶠ p in almost P, ∀ k ∈ N, Stays (seen p k) → point (seen p k) (B p) ∉ U) :
    ∀ᶠ p in almost P, ∀ h : linearGL n, position h.1 ∈ I → Stays (seen p h) → ∃ i, L i (point (seen p h) (B p)) ≤ 0 := by
  classical
  let M := Sum.elim L (Function.uncurry (entry (k := frank n)))
  suffices ∀ᶠ p in almost P, ∀ t ∈ {t : linearGL n × _ | position t.1.1 ∈ I ∧ t.2 ∈ cone M}, Stays (seen p t.1) → point (seen p t.1) (B p) ≠ t.2 by
    filter_upwards [this] with p k h m s
    by_contra! l
    refine k (h, _) ⟨m, Sum.forall.2 ⟨l, fun (i, j) => ?_⟩⟩ s rfl
    exact (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg s.duration_pos (s.age_nonneg _)) (s.mirror.age_nonneg _)).trans_eq 
      (entry_pack (duration (seen p h) + left (seen p h) ·) (right (seen p h)) (B p) i j).symm
  refine eventually_of_nhds fun (h, v) ⟨mI, mv⟩ => ?_
  obtain ⟨U, op, ⟨y, mU, y₁, y₂⟩, N, mN, empty⟩ := empty h mI
  have pos := fieldRank_pos n
  obtain ⟨κ, _, b, o, mem, inside, base⟩ := exists_simplex (U := cone M ⊓ U) (isOpen_cone M) ((isOpen_cone M).inter op) inf_le_left
    ⟨y, Sum.forall.2 ⟨y₁, fun _ => y₂ ..⟩, mU⟩ (by simp; omega) mv fun (e : v = 0) => by simpa [e] using mv (.inr 0)
  have big (l : Dual ℝ _) (a) : ∀ᶠ C in atTop, ∀ y, (∀ i, 0 ≤ b.coord i y) → l y ≤ C * M a y := by
    filter_upwards [eventually_all.2 fun i => (tendsto_id.atTop_mul_const (mem i a)).eventually_ge_atTop (l (b i))] with C le y z
    rw [← b.sum_repr y, map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (le i) (z i)
  obtain ⟨C, one, le₁, le₂⟩ := ((eventually_ge_atTop 1).and ((eventually_all.2 fun a => eventually_all.2 (big (M a))).and (eventually_all.2 (big (b.coord o))))).exists
  have zC : 0 < C := by positivity
  have bounds {p : P} {k} (s : Stays (seen p k)) (z : ∀ i, 0 ≤ b.coord i (point (seen p k) (B p))) : (∀ j, left (seen p k) j + right (seen p k) j ≤ C * duration (seen p k)) ∧
      C⁻¹ * b.coord o (point (seen p k) (B p)) ≤ duration (seen p k) ∧ ∀ i, duration (seen p k) ≤ C * L i (point (seen p k) (B p)) := by
    obtain ⟨i, a⟩ := s.exists_left (pair p).fixed k.2
    obtain ⟨j, b⟩ := s.exists_right (pair p).fixed k.2
    exact ⟨fun l => (le_add_of_nonneg_left s.duration_pos.le).trans (by simpa [M, a, b, add_assoc] using le₁ (.inr (l, l)) (.inr (i, j)) _ z),
      (inv_mul_le_iff₀ zC).2 (by simpa [M, a, b] using le₂ (.inr (i, j)) _ z), fun l => by simpa [M, a, b] using le₁ (.inr (i, j)) (.inl l) _ z⟩
  obtain ⟨ε, zε, vertical⟩ := vertical C one _ mI
  obtain ⟨χ⟩ := nonempty_chart P (inter_mem mN (continuous_position.tendsto h (Metric.closedBall_mem_nhds _ zε))) C
  have : Nonempty κ := ⟨o⟩
  have flats (i) := (χ.flat_form (χ.flat_finite flat) (b.coord i)).const_mul C⁻¹
  obtain ⟨D, div, D0, le, up, down⟩ := χ.exists_chamber_le_depth_and_min flats
  have bounded (p z l) := bounds (χ.tube p (down p z l).1).1 fun i => (pos_of_mul_pos_right (l.trans_le ((down p z l).2.2.1 i)) (by positivity)).le
  have null := (vertical D div D0 fun p z l => have t := χ.tube p (down p z l).1; ⟨_, t.1, t.2.2.2, (down p z l).2.1.trans t.2.1, (bounded p z l).2.2⟩).rees
    (ι := {i // i ≠ o}) (o := χ.centre) (r := χ.radius) χ.isLabel le χ.affine (by simp [← finrank_eq_card_basis b]; omega) (flats ·.1) <| by
      filter_upwards [empty] with p out z near l
      obtain ⟨m, -, low, eq⟩ := down p z l
      obtain ⟨i, e⟩ := eq o ((bounded p z l).2.1.trans_eq (χ.eq p m near (bounded p z l).1).symm)
      refine ⟨m, ?_, Set.forall_mem_range.2 (low ·.1)⟩
      obtain rfl | ne := eq_or_ne i o
      · rw [← e] at l low
        exact (out _ (χ.tube p m).2.2.1 (χ.tube p m).1 (base _ (pos_of_mul_pos_right l (by positivity)) fun j => le_of_mul_le_mul_left (low j) (by positivity)).2).elim
      · exact ⟨⟨i, ne⟩, e⟩
  refine ⟨_, prod_mem_nhds χ.near ((isOpen_cone b.coord).mem_nhds inside), null.mono ?_⟩
  rintro p null ⟨k, y⟩ ⟨near, z⟩ s (rfl : point (seen p k) (B p) = y)
  obtain ⟨l, near, e₁, e₂, e₃⟩ := near p s (bounds s (z · |>.le)).1
  have sharp := (isFinite_of_stays s).1
  exact (up p ⟨sharp, l⟩ fun i => mul_pos (by positivity) (by rw [point, e₁, e₂, e₃]; exact z i)).ne' (null sharp near)

end
end FormsAsCovers.Graph
