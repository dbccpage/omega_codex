import Gln.Reciprocity.FontaineMazur.Zeros.CoverPairingOnProducts
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.TestFunctions

open MeasureTheory Set Filter Topology

namespace FontaineMazurTheory.Zeros.Reflect

open Cover

variable {K : Type} [Group K] [SheetGroup K] {A B D : Pt K → ℝ} {F : Pt K → Pt K → ℝ}

theorem eq_of_integral_test {f g : Pt K → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ A, IsTest A → ∫ x, f x * A x = ∫ x, g x * A x) (x : Pt K) : f x = g x := by
  by_contra ne
  wlog lt : f x < g x generalizing f g
  · exact this hg hf (fun A hA => (h A hA).symm) (Ne.symm ne) ((not_lt.1 lt).lt_of_ne' ne)
  have embedding : IsClosedEmbedding fun y : Pt K => y.coord :=
    (IsClosedEmbedding.id.prodMap (continuous_entries.isClosedEmbedding injective_entries)).comp
      Pt.isometryProd.toHomeomorph.isClosedEmbedding
  have near := (isOpen_lt hf hg).mem_nhds lt
  rw [embedding.isInducing.nhds_eq_comap] at near
  obtain ⟨U, hU, inside⟩ := near
  obtain ⟨b, support, compact, smooth, range, one⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  have hA : IsTest fun y : Pt K => b y.coord := ⟨⟨b, smooth, fun _ => rfl⟩, compact.comp_isClosedEmbedding embedding⟩
  have pos : 0 < ∫ y, (g y - f y) * b y.coord := by
    refine ((hg.sub hf).mul hA.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x) hA.2.mul_left (fun y => ?_)
      (by simpa [one, sub_eq_zero] using lt.ne')
    by_cases zero : b y.coord = 0
    · simp [zero]
    · exact mul_nonneg (sub_nonneg.2 (le_of_lt (inside (support (subset_tsupport b zero))))) (range ⟨_, rfl⟩).1
  simp [sub_mul, integral_sub (hA.integrable_mul hg) (hA.integrable_mul hf), h _ hA] at pos

theorem integral_test_swap (hA : IsTest A) (hB : IsTest B) (hF : Continuous (Function.uncurry F)) :
    ∫ x, (∫ y, F x y * B y) * A x = ∫ y, (∫ x, F x y * A x) * B y := by
  simp only [← integral_mul_const, mul_right_comm _ (A _) (B _)]
  refine integral_integral_swap_of_hasCompactSupport ((hF.mul hB.continuous.snd').mul hA.continuous.fst')
    (.intro (IsCompact.prod hA.2 hB.2) fun p out => ?_)
  obtain h | h := not_and_or.1 out <;> simp [Function.uncurry, image_eq_zero_of_notMem_tsupport h]

theorem continuous_integral_test (hB : IsTest B) (hF : Continuous (Function.uncurry F)) : Continuous fun x => ∫ y, F x y * B y :=
  continuousOn_univ.1 (continuousOn_integral_of_compact_support hB.2 (hF.mul hB.continuous.snd').continuousOn
    fun _ _ _ out => by rw [image_eq_zero_of_notMem_tsupport out, mul_zero])

theorem pairing_eq_reflect (Q : Form K) (hB : IsTest B) (y : Pt K) : Q B y = y.freq * Q (reflect B) y⁻¹ := by
  have : Continuous (Q (reflect B)) := Q.continuous hB.reflect
  refine eq_of_integral_test (g := fun y => y.freq * Q (reflect B) y⁻¹) (Q.continuous hB) (by fun_prop) (fun D hD => ?_) y
  have : Continuous (Q D) := Q.continuous hD
  suffices ∀ x, ∫ g, Q D (g * x) * B g = ∫ y, y.freq * Q (reflect B) (x * y⁻¹) * D y by
    simpa only [mul_one, one_mul, Q.symm hB hD] using this 1
  refine eq_of_integral_test (continuous_integral_test hB (by fun_prop)) (continuous_integral_test hD (by fun_prop)) fun A hA => ?_
  have : Continuous (Q A) := Q.continuous hA
  have first (g : Pt K) : ∫ x, Q D (g * x) * A x = ∫ y, g.freq * Q A (g⁻¹ * y) * D y := by
    simp only [← Q.map_left hA, mul_inv_cancel_left]
    rw [Q.symm (hA.left g) hD, eq_comm, ← integral_mul_left_eq_self _ g]
    simp
  have second (y : Pt K) : ∫ x, y.freq * Q (reflect B) (x * y⁻¹) * A x = ∫ g, g.freq * Q A (g⁻¹ * y) * B g := by
    simp only [← Q.map_right hB.reflect, mul_assoc, integral_const_mul]
    rw [Q.symm (hB.reflect.right _) hA, ← integral_const_mul, ← integral_mul_right_eq_self _ y, ← integral_inv_eq_self]
    congr 1 with g
    simp [field]
  rw [integral_test_swap hA hB (by fun_prop), integral_test_swap hA hD (by fun_prop)]
  simp only [first, second]
  exact integral_test_swap hB hD (by fun_prop)

end FontaineMazurTheory.Zeros.Reflect
