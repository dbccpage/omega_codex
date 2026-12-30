import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Defs
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open scoped Pointwise
variable {n : ℕ} {B B' S S' U Q : Set (V n)} {M M' δ r : ℝ} {ι : Type*}

theorem volume_le_of_separated (z : 0 ∈ Q) (even : ∀ u ∈ Q, -u ∈ Q) (h : ∀ s : Finset (V n), ↑s ⊆ S → (s : Set (V n)).Pairwise (· - · ∉ Q) → s.card ≤ r) :
    volume S ≤ .ofReal r * volume Q := by
  classical
  let T := {k | ∃ s : Finset (V n), ↑s ⊆ S ∧ (s : Set (V n)).Pairwise (· - · ∉ Q) ∧ s.card = k}
  have b : BddAbove T := ⟨⌊r⌋₊, by rintro _ ⟨s, a, b, rfl⟩; exact Nat.le_floor (h s a b)⟩
  obtain ⟨s, l, p, e⟩ := Nat.sSup_mem (s := T) ⟨0, ∅, by simp⟩ b
  have c : S ⊆ ⋃ a ∈ s, (· + -a) ⁻¹' Q := fun x m => by
    by_contra k
    replace k : ∀ a ∈ s, x - a ∉ Q := by simpa [sub_eq_add_neg] using k
    have := le_csSup b ⟨insert x s, by simpa [insert_subset_iff, m] using l,
      by rw [Finset.coe_insert]; exact p.insert fun a i _ => ⟨k a i, fun q => k a i (by simpa using even _ q)⟩, rfl⟩
    rw [Finset.card_insert_of_notMem fun i => k x i (by simpa)] at this; omega
  refine (measure_mono c).trans ((measure_biUnion_finset_le ..).trans ?_)
  simp only [measure_preimage_add_right, Finset.sum_const, nsmul_eq_mul]
  gcongr; simpa using ENNReal.ofReal_le_ofReal (h s l p)

namespace TranslateVolumeLe

theorem mono (h : TranslateVolumeLe B M S) (b : B' ⊆ B) (l : M ≤ M') (s : S' ⊆ S) : TranslateVolumeLe B' M' S' := fun w =>
  (le_trans (measure_mono fun _ m => by exact ⟨b m.1, s m.2⟩) (h w)).trans (ENNReal.ofReal_le_ofReal l)
theorem sub (h : TranslateVolumeLe B M S) (s : S' ⊆ S) : TranslateVolumeLe B M S' := h.mono le_rfl le_rfl s
theorem empty : TranslateVolumeLe B M ∅ := by simp [TranslateVolumeLe]
theorem union (h : TranslateVolumeLe B M S) (k : TranslateVolumeLe B M' S') (p : 0 ≤ M) (q : 0 ≤ M') : TranslateVolumeLe B (M + M') (S ∪ S') := fun w => by
  rw [ENNReal.ofReal_add p q]
  exact ((measure_mono fun _ => and_or_left.1).trans (measure_union_le ..)).trans (add_le_add (h w) (k w))
theorem shift (h : TranslateVolumeLe B M S) (d) : TranslateVolumeLe B M {a | a + d ∈ S} := fun w => by simpa [add_right_comm] using h (w + d)

theorem card_le (h : TranslateVolumeLe B M S) (p : 0 ≤ M) (m : MeasurableSet U) (s : Finset ι) (x : ι → V n) (w : V n)
    (sep : (s : Set ι).Pairwise fun i j => x i - x j ∉ U - U) (sub : ∀ i ∈ s, ∀ u ∈ U, x i + u ∈ B)
    (l : ∀ i ∈ s, .ofReal r ≤ volume {u ∈ U | w + x i + u ∈ S}) : s.card * r ≤ M := by
  let μ := volume.restrict {a ∈ B | w + a ∈ S}
  have c (i) : MeasurableSet ((-x i + ·) ⁻¹' U) := measurable_const_add _ m
  have e := measure_biUnion_finset (μ := μ) (s := s) (f := fun i => (-x i + ·) ⁻¹' U)
    (fun i a j b k => disjoint_left.2 fun u p q => sep a b k ⟨_, q, _, p, by dsimp only; abel⟩) fun i _ => c i
  rw [← ENNReal.ofReal_le_ofReal_iff p, ← nsmul_eq_mul, ENNReal.ofReal_nsmul]
  refine (Finset.card_nsmul_le_sum _ _ _ fun i a => ?_).trans (e.ge.trans ((measure_mono (subset_univ _)).trans (by simpa [μ] using h w)))
  rw [Measure.restrict_apply (c i), ← measure_preimage_add _ (x i)]
  exact (l i a).trans (measure_mono fun u k => ⟨by simpa using k.1, sub i a u k.1, by simpa [add_assoc] using k.2⟩)

theorem far {ν} (h : TranslateVolumeLe B M S) (f : Far B δ ν) (b : IsCompact B) (m : MeasurableSet S) (p : 0 ≤ M) : (ν.real S - δ) * volume.real B ≤ M := by
  have := f.prob
  have k : MeasurableSet {p : V n × V n | p.1 + p.2 ∈ S} := measurable_add m
  rw [← ENNReal.ofReal_le_ofReal_iff p, ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal b.measure_ne_top, ← setLIntegral_const]
  calc _ ≤ ν.prod (volume.restrict B) {p | p.1 + p.2 ∈ S} := by
        rw [Measure.prod_apply_symm k]
        exact setLIntegral_mono' b.measurableSet fun u i => ENNReal.ofReal_le_of_le_toReal (sub_le_iff_le_add.2 (f.le m u i))
    _ ≤ ∫⁻ _, .ofReal M ∂ν := by
        rw [Measure.prod_apply k]
        exact lintegral_mono fun w => by rw [Measure.restrict_apply' b.measurableSet, inter_comm]; exact h w
    _ = _ := by simp

theorem fubini {P : Set (V n × V n)} (m : MeasurableSet P) (u : IsCompact U) (p : 0 ≤ M) (rows : ∀ d ∈ U, TranslateVolumeLe U M {b | (b, d) ∈ P})
    (s : TranslateVolumeLe U M S) (cols : ∀ b ∉ S, TranslateVolumeLe U M {d | (b, d) ∉ P}) : volume.real U ≤ 3 * M := by
  let μ := volume.restrict U
  have le {S} (h : TranslateVolumeLe U M S) : μ S ≤ .ofReal M := by
    rw [Measure.restrict_apply' u.measurableSet, inter_comm]; have := h 0; simp only [zero_add] at this; exact this
  have a : μ.prod μ P ≤ .ofReal M * volume U := by
    rw [Measure.prod_apply_symm m, ← setLIntegral_const]; exact setLIntegral_mono' u.measurableSet fun d i => le (rows d i)
  have b : μ.prod μ Pᶜ ≤ volume U * .ofReal M + .ofReal M * volume U := calc
    _ ≤ ∫⁻ b, S.indicator (fun _ => volume U) b + .ofReal M ∂μ := by
      rw [Measure.prod_apply m.compl]
      refine lintegral_mono fun b => ?_
      by_cases i : b ∈ S
      · exact le_add_right ((measure_mono (subset_univ _)).trans (by simp [i, μ]))
      · exact le_add_left (le (cols b i))
    _ ≤ _ := by grw [lintegral_add_right _ measurable_const, lintegral_indicator_const_le, le s, setLIntegral_const]
  have c := add_le_add a b
  rw [measure_add_measure_compl m, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, ← ofReal_measureReal (μ := volume) u.measure_ne_top] at c
  have q : 0 ≤ volume.real U := measureReal_nonneg
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ENNReal.ofReal_le_ofReal_iff] at c
  nlinarith

end TranslateVolumeLe

theorem exists_smul_notMem {u : V n} (z : u ≠ 0) (c : IsCompact B) : ∃ q : ℚ, q • u ∉ B := by
  by_contra! h
  obtain ⟨N, l, p⟩ := ((𝔸.eventually_subset_lattice (c.image 𝔸.continuous_finite)).and 𝔸.divisible_ne_zero).exists
  obtain ⟨R, b⟩ := c.exists_bound_of_continuousOn 𝔸.continuous_real.continuousOn
  have a : 𝔸.real u = 0 := by
    by_contra z
    obtain ⟨k, l⟩ := exists_lt_nsmul (norm_pos_iff.2 z) R
    have := b _ (h k)
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, RCLike.norm_nsmul (K := ℝ)] at this; linarith
  have f (M : ℕ) (m : M ≠ 0) : 𝔸.finite u ∈ 𝔸.lattice _ M := by
    have := l _ ⟨_, h ((N : ℚ)⁻¹ * (M : ℚ)⁻¹), rfl⟩
    rw [map_smul, 𝔸.smul_mem_lattice_iff (by simp [p, m])] at this
    simpa [p] using this
  replace f : 𝔸.finite u = 0 := funext fun i => (𝔸.eq_zero_of_multiples fun M m => 𝔸.mem_lattice.1 (f M m) i)
  exact z (by rw [← 𝔸.vec_real_finite u, a, f]; simp)

theorem exists_separated {g : V n →+ V n} (z : g ≠ 0) (c : IsCompact Q) : ∃ x : ℕ → V n, Pairwise fun i j => g (x i) - g (x j) ∉ Q := by
  obtain ⟨u, z⟩ := DFunLike.ne_iff.1 z
  obtain ⟨x, -, h⟩ := exists_seq_of_forall_finset_exists (fun _ => True) (fun a b => g a - g b ∉ Q ∧ g b - g a ∉ Q) fun s _ => by
    obtain ⟨q, h⟩ := exists_smul_notMem z ((s.finite_toSet.image g).isCompact.add (c.union c.neg))
    rw [← map_rat_smul] at h
    exact ⟨q • u, trivial, fun a m => ⟨fun k => h ⟨_, ⟨a, m, rfl⟩, g (q • u) - g a, .inr (by simpa using k), by simp⟩,
      fun k => h ⟨_, ⟨a, m, rfl⟩, _, .inl k, by simp⟩⟩⟩
  exact ⟨x, fun i j k => k.lt_or_gt.elim (fun l => (h i j l).1) fun l => (h j i l).2⟩

theorem exists_large (n : ℕ) [NeZero n] (r : ℝ) : ∃ B : Set (V n), IsCompact B ∧ r < volume.real B := by
  obtain ⟨B, -, c, l⟩ := isOpen_univ.exists_lt_isCompact (μ := (volume : Measure (V n))) (r := .ofReal (max r 0))
    (by rw [measure_univ_of_isAddLeftInvariant]; exact ENNReal.ofReal_lt_top)
  exact ⟨B, c, (le_max_left ..).trans_lt ((ENNReal.ofReal_lt_iff_lt_toReal (le_max_right ..) c.measure_ne_top).1 l)⟩

theorem exists_third (h : U ∈ 𝓝 0) : ∃ Q ∈ 𝓝 (0 : V n), IsCompact Q ∧ 0 < volume.real Q ∧ Q - Q ⊆ U ∧ ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a + b + c ∈ U := by
  obtain ⟨A, a, k⟩ := exists_nhds_zero_quarter h
  obtain ⟨B, b, l⟩ := exists_nhds_half_neg h
  obtain ⟨Q, q, s, c⟩ := local_compact_nhds (inter_mem a b)
  exact ⟨Q, q, c, ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ q).ne' c.measure_ne_top, sub_subset_iff.2 fun x i y j => l _ (s i).2 _ (s j).2,
    fun x i y j z m => by simpa using k (s i).1 (s j).1 (s m).1 (mem_of_mem_nhds a)⟩

end FormsAsCovers.Blur.Curves
