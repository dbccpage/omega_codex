import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Main

namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Rules Motives Motives.GaloisCurveConstruction Galois GaussianFoundations.Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : GaussianFoundations.Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {C : FullCurve Θ.primes Z}

theorem exists_test_near {ψ : Z → ℝ} (o : IsOpenProfile ψ) {ε : ℝ} (e : 0 < ε) :
    ∃ φ, ∃ B ∈ Zeros.flowTestFunctions Z, IsOpenProfile φ ∧ φ ≤ ψ ∧ φ ≤ B ∧ mass ψ - ε < mass φ ∧ mass B < mass φ + ε := by
  obtain ⟨φ, i, l, -⟩ := o.exists_within e
  obtain ⟨r, -, sub⟩ := (i.profile.compact.image Z.continuous_pos).isBounded.exists_pos_norm_lt
  have b := (Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one ((isOpen_Ioo (a := -r) (b := r)).preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)).profile
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (mass (constIndicatorProfile 1 (Z.pos ⁻¹' Ioo (-r) r)))
  obtain ⟨B, t, s, h⟩ := Zeros.flowTestFunctions.dense i.continuous i.profile.compact (isOpen_Ioo (a := -r) (b := r)) (fun z m => abs_lt.1 (sub _ ⟨z, m, rfl⟩)) d
  refine ⟨φ, B, t, i.isOpen, i.le o, (h · |>.1), l, (mass_mono (.of_continuous (Zeros.flowTestFunctions.continuous t) (Zeros.flowTestFunctions.compact t)
    fun z => (i.profile.nonneg z).trans (h z).1) (i.profile.add (b.smul d.le)) fun z => ?_).trans_lt (by simpa [mass_add i.profile (b.smul d.le), mul_comm δ])⟩
  by_cases m : z ∈ Z.pos ⁻¹' Ioo (-r) r
  · simpa [constIndicatorProfile, indicator_of_mem m] using (h z).2
  · simpa [constIndicatorProfile, indicator_of_notMem m, image_eq_zero_of_notMem_tsupport (mt (s ·) m)] using i.profile.nonneg z

theorem le_of_kernels (b : C.BelongsTo N) {P : SubField L} (c : constants L ≤ P) (h : ∀ w, ∀ ψ ∈ Zeros.flowTestFunctions Z, 0 ≤ ψ → P (C.K w ψ)) : N.field ≤ P := by
  have i : GaloisCurveConstruction.Inside N.act (.ofHom (.id Z)) C := ⟨b.mem_K, b.act_K⟩
  have all {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : P (C.K w ψ) := (P.closed _).closure_subset <| Metric.mem_closure_iff.2 fun ε e => by
    have w0 := (mass_nonneg o.profile).trans_lt m
    obtain ⟨δ, d, l⟩ := exists_between (lt_min (sub_pos.2 m) (half_pos (mul_pos e w0)))
    obtain ⟨φ, B, t, a, p, q, _, _⟩ := exists_test_near o d
    have o' := IsOpenProfile.of_continuous (.of_continuous (Zeros.flowTestFunctions.continuous t) (Zeros.flowTestFunctions.compact t) (a.nonneg.trans q)) (Zeros.flowTestFunctions.continuous t)
    have := mass_mono a.profile o.profile p
    rw [lt_min_iff] at l
    refine ⟨_, h w B t o'.nonneg, (dist_triangle_right _ _ (C.K w φ)).trans_lt ?_⟩
    rw [C.dist_K_of_le a o m p, C.dist_K_of_le a o' (by linarith) q, ← add_div, div_lt_iff₀ w0]; linarith
  refine fun _ _ X x => (N.facts.intermediate (F := P ⊓ N.field) (le_inf (i.le_fieldOf.trans (fieldOf_le.2 ⟨c, fun u => ?_⟩)) N.le) inf_le_right x fun g fix => ?_).1
  · rw [i.act u isOpenProfile_band₃ (by simp)]; exact all (isOpenProfile_band₃.shift _) (by simp)
  obtain ⟨p, good⟩ := C.eventually_good.exists
  obtain ⟨v, s⟩ := (C.apart_all p good).exists
  obtain rfl : g = 1 := Subtype.ext (Separates.eq_one s C.rk_K (by simpa using log_prime_pos p) fun w ψ o m =>
    congrArg (Places.val v ·) ((i.act g o m).symm.trans (fix _ _ ⟨all o m, i.mem ..⟩)))
  exact N.act.one_apply x

end GaussianFoundations.SlidingFunctions.Curves
