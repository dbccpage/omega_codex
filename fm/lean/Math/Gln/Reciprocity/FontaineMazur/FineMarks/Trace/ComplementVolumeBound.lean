import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.ReadingTheorem
import Gln.Reciprocity.FontaineMazur.Character.Cover.LargePrimes

open Finset Filter MeasureTheory Real FontaineMazurTheory.Boxes FontaineMazurTheory.Registers FontaineMazurTheory.Monodromy FontaineMazurTheory.Character

namespace FontaineMazurTheory.Fine

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {bad : Finset ℕ} {Λ : DepthSpace} {G : Ground Λ}
  {V : Places Λ} {U : Subgroup Gal(Ω/ℚ)} {p : ℕ} {K : Type} [Group K] [CompactGroup K] {F : Frobenius V.primes K}
  {q : Filter ℕ} {ε ε' : ℝ} {Q Q' : ℕ → K → Gal(Ω/ℚ) → Prop}

theorem isGoodFrobenius_spot (h : IsLevel bad U) (hp : p.Prime) (good : p ∉ bad) (v : Spot U p) :
    IsGoodFrobenius bad p (spotFrob v) :=
  ⟨hp, good, isFrobenius_liftFrob (h.notMem_ramified good) ((mem_frobenii hp (h.notMem_ramified good)).1 v.2)⟩

variable (V) in
theorem divides_spot (h : IsLevel bad U) (hp : p.Prime) (good : p ∉ bad) :
    Divides univ (fun v : Spot U p => spotDepth V v) (V.primes p) := by
  have out := h.notMem_ramified good
  let D := V.galoisIn Ω (fieldOf U)
  refine ⟨⟨fun _ _ => D.nonneg _ _, fun _ _ _ _ ne => D.disjoint p (Subtype.coe_ne_coe.2 ne)⟩, ?_⟩
  refine Eq.trans (Depth.eq_of_le_of_size_le ?_ ?_) (D.sum_eq out)
  · exact (sum_coe_sort _ (D p)).trans_le (sum_le_univ_sum_of_nonneg (D.nonneg p))
  · simp only [size_sum]
    exact (D.sum_frobenii hp out (fun g => size (D p g)) fun g e => by simp only [e, size_zero]).ge

theorem eventually_notMem (bad : Finset ℕ) : ∀ᶠ p in atTop, p ∉ bad :=
  Nat.cofinite_eq_atTop ▸ bad.eventually_cofinite_notMem

namespace Usually

theorem mono (h : Usually bad F q ε Q) (le : ε ≤ ε') (imp : ∀ p k φ, IsGoodFrobenius bad p φ → Q p k φ → Q' p k φ) :
    Usually bad F q ε' Q' := by
  filter_upwards [h] with p h hp good
  filter_upwards [h hp good, eventually_isLevel bad] with U h l
  exact h.mono le fun k v => imp p k _ (isGoodFrobenius_spot l hp good v)

theorem and (h : Usually bad F q ε Q) (h' : Usually bad F q ε' Q') :
    Usually bad F q (ε + ε') fun p k φ => Q p k φ ∧ Q' p k φ := by
  filter_upwards [h, h'] with p h h' hp good
  filter_upwards [h hp good, h' hp good, eventually_isLevel bad] with U h h' l
  exact h.and (divides_spot V l hp good) h'

theorem all {ι : Type} (s : Finset ι) {ε : ι → ℝ} {Q : ι → ℕ → K → Gal(Ω/ℚ) → Prop}
    (h : ∀ i ∈ s, Usually bad F q (ε i) (Q i)) : Usually bad F q (∑ i ∈ s, ε i) fun p k φ => ∀ i ∈ s, Q i p k φ := by
  filter_upwards [s.eventually_all.2 h] with p h hp good
  filter_upwards [s.eventually_all.2 fun i m => h i m hp good, eventually_isLevel bad] with U h l
  exact atMost_all (divides_spot V l hp good) h

theorem law_le (h : Usually bad F q ε Q) :
    ∀ᶠ p in q, p.Prime → p ∉ bad → (F.law p).real {k | ∃ φ, IsGoodFrobenius bad p φ ∧ Q p k φ}ᶜ ≤ ε := by
  filter_upwards [h] with p h hp good
  obtain ⟨U, h, l⟩ := ((h hp good).and (eventually_isLevel bad)).exists
  exact h.law_le (divides_spot V l hp good) hp fun k v hk => ⟨_, isGoodFrobenius_spot l hp good v, hk⟩

end Usually

theorem volume_compl_le {𝓠} (base : G.HasBaseCurve V.primes) (cover : F.IsCover G 𝓠) {Z : Set K} (closed : IsClosed Z)
    (h : ∀ O, IsOpen O → Z ⊆ O → Usually bad F atTop ε fun _ k (_ : Gal(Ω/ℚ)) => k ∈ O) : volume Zᶜ ≤ .ofReal ε := by
  rw [closed.isOpen_compl.measure_eq_iSup_isClosed]
  refine iSup₂_le fun C sub => iSup_le fun hC => ?_
  obtain ⟨f, zero, one, mem⟩ := exists_continuous_zero_one_of_isClosed closed hC (Set.subset_compl_iff_disjoint_left.1 sub)
  have int (μ : Measure K) [IsFiniteMeasure μ] : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace f)
  refine ((int _).measure_le_integral (.of_forall fun k => (mem k).1) fun k hk => (one hk).ge).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have := integral_le_of_hasMean base cover (F := fun k => f k - ε) (a := 0) (m := 0) (by fun_prop) (by simp [HasMean])
    fun η pos => by
      have op : IsOpen {k | f k < η} := isOpen_lt f.continuous continuous_const
      filter_upwards [(h _ op fun k hk => (zero hk).trans_lt pos).law_le, eventually_notMem bad] with p le good hp
      have := F.isProbabilityMeasure hp
      have le : (F.law p).real {k | f k < η}ᶜ ≤ ε :=
        (le hp good).trans' (measureReal_mono (Set.compl_subset_compl.2 fun _ ⟨_, _, h⟩ => h))
      have := integral_mono (μ := F.law p) ((int _).sub (integrable_const η))
        ((integrable_const (1 : ℝ)).indicator op.measurableSet.compl) fun k => by
          by_cases lt : f k < η
          · simp [lt, lt.le]
          · simp [lt]; linarith [(mem k).2]
      rw [integral_indicator_const _ op.measurableSet.compl] at this
      simp only [Pi.sub_apply, integral_sub (int _) (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        Pi.zero_apply, Complex.zero_re] at this ⊢
      linarith
  simpa [integral_sub (int _) (integrable_const _)] using this

end FontaineMazurTheory.Fine
