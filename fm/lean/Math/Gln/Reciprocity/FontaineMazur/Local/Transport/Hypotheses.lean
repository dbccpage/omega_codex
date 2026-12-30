import Gln.Reciprocity.FontaineMazur.Local.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Group
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Existence
import Gln.Reciprocity.FontaineMazur.Registers.Model

noncomputable section

open MeasureTheory Set Real Filter Topology Function FontaineMazurTheory.Fine

namespace FontaineMazurTheory.Local

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {T : Sites K Λ} {q : ℕ} {A : Set T.Place}

variable (T q A) in
structure Sites.IsBand : Prop where
  prime : q.Prime
  measurableSet : MeasurableSet A
  subset : A ⊆ {v | T.prime v = q}
  ne_zero : volume A ≠ 0

variable (T) in
theorem Sites.isBand_over (hq : q.Prime) : T.IsBand q {v | T.prime v = q} :=
  ⟨hq, T.measurable_prime (.singleton q), subset_rfl, by
    simpa [T.volume_prime hq] using log_pos (Nat.one_lt_cast.2 hq.one_lt)⟩

namespace Sites.IsBand

variable (h : T.IsBand q A)
include h

theorem ne_top : volume A ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [T.volume_prime h.prime]) (measure_mono h.subset)

theorem real_pos : 0 < volume.real A := ENNReal.toReal_pos h.ne_zero h.ne_top

theorem integrable : Integrable (A.indicator (1 : T.Place → ℝ)) :=
  (integrable_indicator_iff h.measurableSet).2 (integrableOn_const h.ne_top)

theorem size_depth : size (T.depth A) = volume.real A := by
  rw [Sites.depth, T.chart.size_eq h.integrable, integral_indicator_one h.measurableSet]

theorem depth_pos : 0 < T.depth A :=
  (T.chart.nonneg h.integrable (indicator_nonneg fun _ _ => zero_le_one)).lt_of_ne' fun e =>
    h.real_pos.ne' (by rw [← h.size_depth, Sites.depth, e, size_zero])

theorem depth_le : T.depth A ≤ T.primes q :=
  T.chart_prime h.prime ▸ T.chart.mono h.integrable (T.isBand_over h.prime).integrable
    (indicator_le_indicator_of_subset h.subset zero_le_one)

end Sites.IsBand

variable (T q) in
structure Situation where
  filter : Ultrafilter ℕ
  le_atTop : (filter : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  δ : ℕ → ℝ
  le_δ : ∀ k : ℕ, exp (u k - 1 - √k) ≤ δ k
  δ_le : ∀ k, δ k ≤ exp (u k - 1)
  band : ℕ → Set T.Place
  isBand : ∀ k, T.IsBand q (band k)

namespace Situation

variable (s : Situation T q) (G : Ground Λ) [Registers G] (k : ℕ) {f : ℕ → ℝ}

def scale : Scale ℕ :=
  .littleO s.filter (fun k => k) (fun k => k.cast_nonneg) (tendsto_natCast_atTop_atTop.mono_left s.le_atTop)

@[simp] theorem scale_size : s.scale.size k = k := rfl

theorem small_iff : s.scale.Small f ↔ ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in s.filter, f k ≤ ε * k := Iff.rfl

theorem small_of_eventually {g : ℕ → ℝ} (h : s.scale.Small g) (le : ∀ᶠ k in s.filter, f k ≤ g k) :
    s.scale.Small f := fun ε pos => (le.and (h ε pos)).mono fun _ h => h.1.trans h.2

theorem moderate {V : ℕ → Type} [∀ k, Finite (V k)] (C : ℝ) (h : ∀ k : ℕ, log (Nat.card (V k)) ≤ C * (k + 1)) :
    s.scale.Moderate V :=
  ⟨inferInstance, C, (s.scale.small_const C).mono fun k => by simp only [scale_size]; linarith [h k]⟩

theorem δ_pos : 0 < s.δ k := (exp_pos _).trans_le (s.le_δ k)

theorem δ_le_half : s.δ k ≤ exp (s.u k) / 2 := by
  grw [s.δ_le, exp_sub, ← add_one_le_exp 1]; norm_num

theorem comparable : s.scale.Small fun k => s.u k - log (s.δ k) :=
  (s.scale.small_one.add s.scale.bounded_size.small_sqrt).mono fun k => by
    have := (le_log_iff_exp_le (s.δ_pos k)).2 (s.le_δ k)
    simp only [scale_size]; linarith

def depth : Λ := s.δ k • T.depth (s.band k)

theorem depth_pos : 0 < s.depth k := 
  (smul_nonneg (s.δ_pos k).le (s.isBand k).depth_pos.le).lt_of_ne' (smul_ne_zero (s.δ_pos k).ne' (s.isBand k).depth_pos.ne')

theorem size_depth : size (s.depth k) = s.δ k * volume.real (s.band k) := by
  rw [depth, size_smul, (s.isBand k).size_depth]

theorem depth_le : s.depth k ≤ (exp (s.u k) / 2) • T.primes q :=
  smul_le_smul (s.δ_le_half k) (s.isBand k).depth_le (s.δ_pos k).le (T.primes.nonneg q)

abbrev pairing : G.points.Pairing := G.pairingAt (s.depth k)

abbrev Model := Elements s.scale (s.pairing G)

abbrev point : Pt K := .central (s.u k)

@[simps] def whole : Situation T q := { s with band := _, isBand := fun _ => T.isBand_over (s.isBand 0).prime }

theorem whole_depth : s.whole.depth k = s.δ k • T.primes q := congrArg _ (T.chart_prime (s.isBand 0).prime)

end Situation

variable (T q) in
structure TransportConstraints where
  start : ℕ → ℝ := 0
  part : ℕ → T.Place → ℕ := 0
  measurable_part : ∀ k, Measurable (part k) := by exact fun _ => measurable_const
  excess : ℕ → ℝ → Set T.Place → ℝ := 0
  nonneg : ∀ k u A, T.IsBand q A → 0 ≤ excess k u A := by simp
  sum_le : ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ u ≥ start k, ∀ (t : Finset ℕ) (A : ℕ → Set T.Place),
    (∀ i ∈ t, T.IsBand q (A i)) → Pairwise (Disjoint on A) → ∑ i ∈ t, excess k u (A i) ≤ ε * k := by
      exact fun _ _ => .of_forall fun _ _ _ _ _ _ _ => by simp; positivity

structure Situation.Meets (s : Situation T q) (d : TransportConstraints T q) : Prop where
  start : ∀ k, d.start k ≤ s.u k
  part : ∀ k, ∃ n, ∀ v ∈ s.band k, d.part k v = n
  excess : s.scale.Small fun k => d.excess k (s.u k) (s.band k) / volume.real (s.band k)

def TransportConstraints.both (d e : TransportConstraints T q) : TransportConstraints T q where
  start k := max (d.start k) (e.start k)
  part k v := Nat.pair (d.part k v) (e.part k v)
  measurable_part k := (measurable_of_countable (uncurry Nat.pair)).comp
    ((d.measurable_part k).prodMk (e.measurable_part k))
  excess k u A := d.excess k u A + e.excess k u A
  nonneg k u A h := add_nonneg (d.nonneg k u A h) (e.nonneg k u A h)
  sum_le ε pos := by
    filter_upwards [d.sum_le _ (half_pos pos), e.sum_le _ (half_pos pos)] with k hd he u le t A hA dj
    rw [Finset.sum_add_distrib]
    linarith [hd u (le_of_max_le_left le) t A hA dj, he u (le_of_max_le_right le) t A hA dj]

variable (T q) in
def Sites.generic : Filter (Situation T q) where
  sets := {P | ∃ d : TransportConstraints T q, ∀ s, s.Meets d → s ∈ P}
  univ_sets := ⟨{}, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨d, h⟩ le => ⟨d, fun s m => le (h s m)⟩
  inter_sets := fun ⟨d, hd⟩ ⟨e, he⟩ => ⟨d.both e, fun s m => by
    choose n hn using m.part
    refine ⟨hd s ⟨fun k => le_of_max_le_left (m.start k), fun k => ⟨(n k).unpair.1, fun v hv => ?_⟩, m.excess.mono fun k => ?_⟩,
      he s ⟨fun k => le_of_max_le_right (m.start k), fun k => ⟨(n k).unpair.2, fun v hv => ?_⟩, m.excess.mono fun k => ?_⟩⟩
    · simp [← hn k v hv, TransportConstraints.both]
    · gcongr; exact le_add_of_nonneg_right (e.nonneg _ _ _ (s.isBand k))
    · simp [← hn k v hv, TransportConstraints.both]
    · gcongr; exact le_add_of_nonneg_left (d.nonneg _ _ _ (s.isBand k))⟩

theorem TransportConstraints.eventually (d : TransportConstraints T q) : ∀ᶠ s in T.generic q, s.Meets d := ⟨d, fun _ => id⟩

variable (T q)

theorem Sites.generic_le (u₀ : ℕ → ℝ) : ∀ᶠ s in T.generic q, ∀ k, u₀ k ≤ s.u k :=
  ⟨{ start := u₀ }, fun _ m => m.start⟩

theorem Sites.generic_subset {ι : ℕ → Type*} [∀ k, Countable (ι k)] (A : ∀ k, ι k → Set T.Place)
    (hA : ∀ k i, MeasurableSet (A k i)) (cover : ∀ k, ∀ᵐ v, T.prime v = q → ∃ i, v ∈ A k i) :
    ∀ᶠ s in T.generic q, ∀ k, ∃ i, s.band k ⊆ A k i := by
  classical
  choose e he using fun k => exists_surjective_nat (Option (ι k))
  let B k n : Set T.Place := (e k n).elim (⋃ i, A k i)ᶜ (A k)
  have ex k v : ∃ n, v ∈ B k n := by
    by_cases h : ∃ i, v ∈ A k i
    · obtain ⟨i, h⟩ := h
      exact (he k (some i)).imp fun n hn => by simpa [B, hn]
    · exact (he k none).imp fun n hn => by simpa [B, hn] using h
  have meas k n : MeasurableSet (B k n) := by
    unfold B; cases e k n
    exacts [.compl (.iUnion (hA k)), hA _ _]
  refine ⟨{ part := fun k v => Nat.find (ex k v), measurable_part := fun k => measurable_find _ (meas k) }, fun s m k => ?_⟩
  obtain ⟨n, hn⟩ := m.part k
  have sub : s.band k ⊆ B k n := fun v hv => hn v hv ▸ Nat.find_spec (ex k v)
  unfold B at sub
  generalize e k n = o at sub
  cases o with
  | some i => exact ⟨i, sub⟩
  | none =>
    refine ((s.isBand k).ne_zero (measure_mono_null ?_ (ae_iff.1 (cover k)))).elim
    exact fun v hv h => sub hv (mem_iUnion.2 (h ((s.isBand k).subset hv)))

end FontaineMazurTheory.Local
