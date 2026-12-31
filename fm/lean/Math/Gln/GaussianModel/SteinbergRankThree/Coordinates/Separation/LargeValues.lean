import Gln.GaussianModel.SteinbergRankThree.Coordinates.Separation.DisjointSupports
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.PolynomialSequences
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.InterpolationCost

namespace SteinbergRankThree.Coordinates.Separate
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Set MeasureTheory

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  (𝒜 : Adic σ F K) {z : Fin 3 → F} {B w w' η : ℝ} {A A' : Addr → ℝ} {M : Set (Mark F K)} {U : Set Addr}

theorem exists_cutoff (B : ℝ) (m : σ → ℕ) : ∃ C > 0, ∀ {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F]
    {z : Fin 3 → F} {η A A'}, HasBoundedDistortion z B → 0 < η → Under η (Addr.small 1 1) A → Under η (Addr.small 1 1) A' → Misses A A' →
      ∃ f, OfDegree m (C * η) f ∧ Tame z m f ∧ Vanishes z m 0 A (f · - 1) ∧ Vanishes z m 0 A' f := by
  obtain ⟨r, p, g⟩ := Values.exists_gap
  obtain ⟨C, c, h⟩ := exists_interpolate B p
  refine ⟨2 * C, by positivity, fun {F} _ _ _ z η A A' hz p a b d => ?_⟩
  choose L k using fun i => h F z hz (m i) ⌈η * σ.N i⌉₊ (fun a : {a : D // matL a ∈ matricesWithRowsInSubgroup (m i) ∧ addr a ∈ Addr.small 1 1} => matL a.1) (·.2.1)
    fun a b n => g _ _ a.2.2 b.2.2 (Subtype.coe_ne_coe.2 n)
  have l : ∀ᶠ i in σ.𝒰, C * ⌈η * σ.N i⌉₊ ≤ 2 * C * η * σ.N i :=
    ((σ.tendsto_cast.const_mul_atTop p).eventually_ge_atTop 1).mono fun i h => by nlinarith [Nat.ceil_lt_add_one (zero_le_one.trans h)]
  let f i := L i fun q => (if 0 < A (addr q.1.1) then 1 else 0 : Pol F).coeff q.2
  have v {A' t} (b : Under η (Addr.small 1 1) A') (e : ∀ u, 0 < A' u → (if 0 < A u then 1 else 0) = t) : Vanishes z m 0 A' (f · - t) :=
    vanishes_iff.2 fun _ => .of_forall fun i a x n y => by
      have q := pos_of_mul_pos_left (y.trans_le' (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      rw [map_sub, MvPolynomial.coeff_sub, add_zero, (k i _).2.1 ⟨a, x, (b.2 _ q).1⟩ n (Nat.lt_ceil.2 (y.trans_le (by grw [(b.2 _ q).2]))), ← e _ q]
      split <;> simp [Real.exp_nonneg]
  refine ⟨f, l.mono fun i l => below_mono ?_ (k i _).1, tame_iff.2 ⟨2 * C * η, l.mono fun i l => ((k i _).2.2 1 zero_le_one fun _ _ _ => ?_).trans
    (by simpa)⟩, v a fun _ h => ite_eq_left h, by simpa using v b fun u h => ite_eq_right (d u · h)⟩
  · grw [l]; simp [unitDeg, mul_assoc]
  · split <;> simp [MvPolynomial.coeff_one, apply_ite, ite_le_one]

variable (z w' η U) in
def Free : Prop := ∀ w > 0, ∀ M, IsProblem M → ∀ A A', Under η U A → Under η U A' → Misses A A' →
  count 𝒜 z w M - count 𝒜 z w (insert ⟨0, A, ⊥⟩ M) ≤
    count 𝒜 z (w + w') (insert ⟨0, A', ⊥⟩ M) - count 𝒜 z (w + w') (insert ⟨0, A, ⊥⟩ (insert ⟨0, A', ⊥⟩ M))

theorem exists_free (B : ℝ) : ∃ C > 0, ∀ {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F]
    (𝒜 : Adic σ F K) {z η}, HasBoundedDistortion z B → 0 < η → Free 𝒜 z (C * η) η (Addr.small 1 1) := by
  obtain ⟨m, hm⟩ : ∃ m, IsLevel m := ⟨_, isLevel_stdLevel σ⟩
  obtain ⟨C, c, h⟩ := exists_cutoff B m
  refine ⟨C, c, fun {F} _ _ _ 𝒜 z η hz p w hw M hM A A' a b d => ?_⟩
  obtain ⟨f, d, t, one, zero⟩ := h hz p a b d
  have hw' : 0 < w + C * η := by positivity
  have P := hm.poly
  let T (i) : (Idx m w i → F) →ₗ[F] _ := polyInverse z m (w + C * η) i ∘ₗ LinearMap.mulRight F (f i) ∘ₗ poly z i
  have e (x : ∀ i, Idx m w i → F) : ∀ᶠ i in σ.𝒰, poly z i (x i) * f i = poly z i (T i (x i)) :=
    d.mono fun i d => (hz.poly_polyInverse (add_mul w .. ▸ mul_mem_below (poly_mem_below _) d)).symm
  let g (j : Mark F K × (Addr → ℝ)) : Mark F K := ⟨j.1.shift, j.2, j.1.sub⟩
  have := portion_sub_le 𝒜 (P := fun j => j.1.cond z m w) (Q := fun j => (g j).cond z m _) (Y := (·.1.sub))
    (t := insert (⟨0, 0, ⊥⟩, A') ((fun μ => (μ, μ.thick)) '' M)) (hasSize_idx P hw.le) (hasSize_idx P hw'.le)
    (((hM.finite.image _).insert _).insert (⟨0, A, ⊥⟩, A)) (fun _ _ => Mark.isCond _ hz.indep P) (fun _ _ => Mark.isCond _ hz.indep P) T
    (fun x h => hz.moderate_polyInverse P (((hz.tame_poly P).2 h).mul t) _) (subset_insert ..) ?_ ?_
  · rw [← portion_image 𝒜 Prod.fst, ← portion_image 𝒜 Prod.fst, ← portion_image 𝒜 (Y := Mark.sub) g, ← portion_image 𝒜 (Y := Mark.sub) g] at this
    simp only [image_insert_eq, image_image, image_id', g, mul_sub] at this
    have h0 := hM.insert (μ := ⟨0, 0, ⊥⟩) .zero
    rw [← count_eq_portion 𝒜 hz.indep hm hw h0, ← count_eq_portion 𝒜 hz.indep hm hw (h0.insert a.1),
      ← count_eq_portion 𝒜 hz.indep hm hw' (hM.insert b.1), ← count_eq_portion 𝒜 hz.indep hm hw' ((hM.insert b.1).insert a.1)] at this
    refine le_trans (sub_le_sub ?_ (count_anti 𝒜 hz.indep hw (h0.insert a.1) (insert_subset_insert (subset_insert ..)))) this
    simpa [mass_of_nonpos] using count_sub_insert_le_mass 𝒜 hz.indep hw hM (μ := ⟨0, 0, ⊥⟩) .zero
  · rintro _ (rfl | ⟨μ, -, rfl⟩) x h v <;> refine Vanishes.congr ?_ (e x)
    · simpa only [mul_comm] using zero.mul (g := fun i => poly z i (x i)) (by simpa using (hz.tame_poly P).2 h)
    · exact Vanishes.mul v (hz.tame_shifted P d t (.of_forall fun _ => le_rfl))
  · rintro _ (rfl | i) n x h v; swap; exact (n i).elim
    exact (Vanishes.sub v (one.mul (g := fun i => poly z i (x i)) (by simpa using (hz.tame_poly P).2 h))).congr
      ((e x).mono fun i e => by rw [← e]; ring)

variable {𝒜} in
theorem Free.dilate (h : Free 𝒜 z w' η U) (hz : HasBoundedDistortion z B) (p : 0 < w') {δ : Dˣ} {n : ℕ} (e : δ.1 = n) :
    Free 𝒜 z (w' * modulus (unitAddr δ)) η ((· * (unitAddr δ).1) '' U) := fun w hw M hM A A' a b d => by
  have t := modulus_pos (unitAddr δ)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] F).injective
  have n0 : (n : F) ≠ 0 := by simpa [e] using δ.ne_zero
  let g (μ : Mark F K) : Mark F K := ⟨(n : F)⁻¹ • μ.shift, fun u => μ.thick (u * addr δ), μ.sub⟩
  have k {w M} (hw : 0 < w) (hM : IsProblem M) : count 𝒜 z w M = count 𝒜 z (w / modulus (unitAddr δ)) (g '' M) * modulus (unitAddr δ) ^ 3 := by
    rw [← div_eq_iff (by positivity), ← count_units 𝒜 hz.indep hw hM,
      ← count_smul 𝒜 (.image hM.finite fun μ m => (hM.thick μ m).comp_mul (unitAddr δ)) (inv_ne_zero n0), image_image]
    congr 1; ext j; simp [e, site_apply, dot_apply, Matrix.natCast_apply, Nat.cast_smul_eq_nsmul, n0]
  have u {A} (a : Under η ((· * (unitAddr δ).1) '' U) A) : Under η U fun u => A (u * addr δ) :=
    ⟨a.1.comp_mul (unitAddr δ), fun u p => (a.2 _ p).imp_left (unitAddr δ).mulRight.injective.mem_set_image.1⟩
  have hw' : 0 < w + w' * modulus (unitAddr δ) := by positivity
  rw [k hw hM, k hw (hM.insert a.1), k hw' (hM.insert b.1), k hw' ((hM.insert b.1).insert a.1), ← sub_mul, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simpa only [image_insert_eq, g, smul_zero, add_div, mul_div_cancel_right₀ _ t.ne'] using
    h _ (div_pos hw t) (g '' M) (.image hM.finite fun μ m => (hM.thick μ m).comp_mul (unitAddr δ)) _ _ (u a) (u b) fun _ => d _

theorem exists_fill (B : ℝ) : ∃ c > 0, ∀ T ∈ thinThicknessFilter, ∃ s : Finset D,
    ∀ {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] (𝒜 : Adic σ F K) {z w M r}, HasBoundedDistortion z B → 0 < w →
      IsProblem M → (∀ a ∈ s, ∀ β ∈ T, r * mass β ≤ count 𝒜 z w M - count 𝒜 z w (insert ⟨0, fun u => β (u - addr a), ⊥⟩ M)) →
        c * r ≤ count 𝒜 z (w + 1) M := by
  classical
  obtain ⟨C, c, free⟩ := exists_free (σ := σ) (K := K) B
  obtain ⟨W, n, l, k⟩ := local_compact_nhds (interior_mem_nhds.2 (Addr.small_mem_nhds one_ne_zero one_pos))
  have v : 0 < volume.real W := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ n).ne' k.measure_ne_top
  have := density_pos
  refine ⟨density * (C⁻¹ ^ 3 / 6) * (volume.real W / 2), by positivity, fun T h => ?_⟩
  obtain ⟨⟨V, ε⟩, ⟨n, e⟩, thin⟩ := hasBasis_thinThicknessFilter.mem_iff.1 h
  obtain ⟨δ, j, d, e⟩ : ∃ (δ : Dˣ) (j : ℕ), δ.1 = j ∧ C⁻¹ / ε < modulus (unitAddr δ) := by
    obtain ⟨j, h⟩ := pow_unbounded_of_one_lt (C⁻¹ / ε) (one_lt_pow₀ (Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt) three_ne_zero)
    refine ⟨.mk0 ℓ (NeZero.ne _) ^ j, ℓ ^ j, by simp, ?_⟩
    simpa [modulus_unitAddr, ← Matrix.diagonal_natCast] using h
  have t := modulus_pos (unitAddr δ)
  let η := C⁻¹ / modulus (unitAddr δ)
  let U := (· * (unitAddr δ).1) '' interior (Addr.small 1 1)
  have p : 0 < η := by positivity
  obtain ⟨A, a, ⟨s, q⟩, m⟩ := exists_of_narrow (U := U) (t := modulus (unitAddr δ) ^ 3 * volume.real W / 2) (Q := fun A => ∃ s : Finset D,
    ∀ {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] (𝒜 : Adic σ F K) {z w M r}, HasBoundedDistortion z B → 0 < w →
      IsProblem M → (∀ a ∈ s, ∀ β ∈ T, r * mass β ≤ count 𝒜 z w M - count 𝒜 z w (insert ⟨0, fun u => β (u - addr a), ⊥⟩ M)) →
        ∀ A', Under η U A' → Misses A A' →
          r * mass A ≤ count 𝒜 z (w + 1) (insert ⟨0, A', ⊥⟩ M) - count 𝒜 z (w + 1) (insert ⟨0, A ⊔ A', ⊥⟩ M))
    p n (k.image (continuous_mul_const _)) (by
      simpa [U] using ((unitAddr δ).mulRight.image_eq_preimage_symm _).symm ▸ isOpen_interior.preimage (continuous_mul_const (unitAddr δ)⁻¹.1))
    (image_mono l) (fun A a narrow => by
      by_cases! o : ∀ u, A u ≤ 0
      · refine ⟨∅, fun 𝒜 z w M r hz hw hM _ A' b _ => ?_⟩
        rw [mass_of_nonpos o, mul_zero, sub_nonneg, count_insert_sup 𝒜 hz.indep (by positivity) hM a.1 b.1]
        exact count_insert_le 𝒜 hz.indep (by positivity) (hM.insert b.1) a.1
      obtain ⟨x, o⟩ := denseRange_addr.exists_mem_open (isOpen_lt continuous_const a.1.1) o
      refine ⟨{x}, fun 𝒜 z w M r hz hw hM h A' b i => ?_⟩
      have f := (free 𝒜 hz p).dilate hz (mul_pos c p) d w hw M hM A A' (a.mono (image_mono interior_subset)) (b.mono (image_mono interior_subset)) i
      rw [show C * η * _ = 1 by unfold η; field_simp] at f
      grw [count_insert_sup 𝒜 hz.indep (by positivity) hM a.1 b.1, ← f]
      simpa [mass_comp_add] using h x (by simp) (fun u => A (u + addr x)) (thin ⟨a.1.comp_add _, by simpa using o,
        fun u => (le_or_gt _ 0).elim (·.trans ‹0 < ε›.le) fun q => (a.2 _ q).2.trans ((div_lt_comm₀ ‹_› t).1 e).le,
        fun u n => not_lt.1 fun q => n (by simpa using narrow _ _ q o)⟩))
    (fun A₁ A₂ a₁ a₂ d ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ => ⟨s₁ ∪ s₂, fun 𝒜 z w M r hz hw hM h A' b i => by
      rw [Finset.forall_mem_union] at h
      rw [d.mass_sup a₁.1 a₂.1, sup_assoc]
      linarith [h₁ 𝒜 hz hw hM h.1 _ (a₂.sup b) fun u p q => (lt_sup_iff.1 q).elim (d u p) (i u (lt_sup_of_lt_left p)),
        h₂ 𝒜 hz hw hM h.2 _ b fun u p => i u (lt_sup_of_lt_right p)]⟩)
    (by rw [Measure.real_def _ (_ '' _), Addr.volume_mul_right, ENNReal.toReal_ofReal_mul _ _ (by positivity)]; exact half_lt_self (by positivity))
  refine ⟨s, fun 𝒜 z w M r hz hw hM h => ?_⟩
  have hw' : 0 < w + 1 := by positivity
  obtain o | o := le_total r 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) o).trans (count_nonneg 𝒜 hw')
  have := q 𝒜 hz hw hM h 0 .zero fun _ _ => lt_irrefl _
  grw [← m, count_insert_le 𝒜 hz.indep hw' hM (μ := ⟨0, 0, ⊥⟩) .zero, ← count_nonneg 𝒜 (M := insert _ _) hw', sub_zero] at this
  refine le_of_eq_of_le ?_ this
  unfold η; field_simp

end SteinbergRankThree.Coordinates.Separate
