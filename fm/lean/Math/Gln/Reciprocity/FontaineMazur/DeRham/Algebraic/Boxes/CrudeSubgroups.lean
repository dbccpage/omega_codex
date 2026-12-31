import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Boxes.Digits

noncomputable section

open Function Set Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open scoped Pointwise RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.Algebraic

section

variable {A : Type} [AddCommGroup A] [Finite A]

theorem shearDist_eq_move (P : Points) (θ : A → A) (x y : P.Point A) : P.shearDist θ x y = P.move (shear θ) (P.sum y x) := by
  rw [← P.relabel_prodComm x y]
  exact (Boxes.move_relabel (e := shearBy θ) (e' := shear θ) (.prodComm A A) (fun _ => rfl) _).symm

theorem shearDist_le_of_data {M : Model} {θ : A → A} {X B c : ℝ} {z z'} {η η' : M.Point A} (pos : 0 < X) (nonneg : 0 ≤ c)
    (h : M.IsBarycentre (window 1 X) B z η) (h' : M.IsBarycentre (window 1 X) B z' η')
    (le : ∀ p v, M.shearDist θ (z p v) (z' p v) ≤ c) : M.shearDist θ η η' ≤ 4 * c := by
  grw [← Window.weight_le_four le_rfl pos]
  exact (((h.sum h').relabel _).dist_le (h.sum h')).trans (M.integral_le fun p _ => le p)

end

namespace Setting

variable {R : Rep} (s : Setting R) {D D' : ∀ i, Digits R.ℓ (s.n i)} {Ψ : ∀ i, Set (ZMod (R.ℓ ^ s.n i))} {X b : ℕ → ℝ}

variable (D X) in
def lower (i : ℕ) : (s.M i).Point (R.Sample (s.n i)) := R.secondBarycentreNoise (s.M i) (D i) (X i)

variable (D b) in
def upper (i : ℕ) : (s.M i).Point (R.Sample (s.n i)) := R.readingBarycentre (s.M i) (D i) (b i) (s.X₁ i) ∔ (s.M i).neg _

theorem short_of_carry {f : ℕ → ℝ} (h : s.scale.Small f) :
    s.scale.Short fun i => 4 * (R.copies * √(4 * (Fintype.card R.Index * f i))) :=
  (((h.const_mul _).const_mul 4).short_sqrt.const_mul _).const_mul 4

theorem arrow_lower {a : ∀ i, ZMod (R.ℓ ^ s.n i)} (le : ∀ i, s.X₁ i ≤ X i)
    (h : s.scale.Small fun i => (D i).carry (a i • (D' i).diff)) :
    s.scale.Arrow (fun i x => a i • x) (s.lower D' X) (s.lower D X) := by
  refine (s.short_of_carry h).arrow fun i => ?_
  have pos := (s.X₁_pos i).trans_le (le i)
  refine shearDist_le_of_data pos (by positivity) (R.isBarycentre_secondBarycentreNoise _ _ pos)
    (R.isBarycentre_secondBarycentreNoise _ _ pos) fun p v => ?_
  simp only [Rep.noiseMark, Points.relabel_smul, R.relabel_left_noise, Points.shearDist_smul]
  gcongr
  rw [shearDist_eq_move]
  exact le_sqrt_of_sq_le (R.noise_move_shear_sum_sq_le _ _ _ ((mul_right_injective _).comp R.inv_base_injective) _ _)

theorem arrow_upper (pos : ∀ i, 0 < b i) (h : s.scale.Small fun i => (D i).carry (D' i).diff) :
    s.scale.Arrow (fun _ x => x) (s.upper D' b) (s.upper D b) := by
  refine (s.short_of_carry h).arrow fun i => ?_
  rw [upper, upper, Points.shearDist_coneAdd_neg]
  refine shearDist_le_of_data (s.X₁_pos i) (by positivity) ((s.M i).isBarycentre_eta _ _ _ (pos i) (s.X₁_pos i))
    ((s.M i).isBarycentre_eta _ _ _ (pos i) (s.X₁_pos i)) fun p v => ?_
  simp only [Rep.readingPoint, Points.relabel_smul, R.relabel_right_info_reading, Points.shearDist_smul]
  gcongr
  rw [shearDist_eq_move]
  have inj := (mul_left_injective (R.copy ((s.M i).φ p v))⁻¹).comp R.base_injective
  have mem u u' : (D i).top (u + u') - (D i).top u - (D i).top ((D' i).top u') ∈ (D i).carries (D' i).diff := by
    convert (D i).top_add_add_sub_mem u ((D' i).top u') ((D' i).mem_diff_of_mem ((D' i).low_mem u')) using 4
    linear_combination -(D' i).low_add_top u'
  refine le_sqrt_of_sq_le ((s.M i).move_shear_info_sq_le (R.isUniform_sampleReading _ inj _) (R.isUniform_sampleReading _ inj _)
    (fun w a => (D i).top (w a)) id fun x y => ⟨_, fun a => ?_, (add_sub_cancel ..).symm⟩)
  simpa [Rep.sampleReading_apply, sub_sub] using mem _ _

theorem exists_digits_eq {k : ℕ → ℕ} (le : ∀ i, k i ≤ s.n i) : ∃ D : ∀ i, Digits R.ℓ (s.n i), ∀ i, (D i).k = k i := by
  choose D h _ using fun i => Digits.exists_subset (ℓ := R.ℓ) (le i) (mem_univ _) fun u => ⟨u, trivial, by simp⟩
  exact ⟨D, h⟩

variable {s}

theorem AreDigits.isCrudeSubgroup_lower (h : s.AreDigits D Ψ) (le : ∀ i, s.X₁ i ≤ X i) : s.scale.IsCrudeSubgroup₂ (s.lower D X) := by
  have arrow {D D' : ∀ i, Digits R.ℓ (s.n i)} (h : s.scale.Small fun i => (D i).carry (D' i).diff) :
      s.scale.Arrow (fun _ x => x) (s.lower D' X) (s.lower D X) :=
    (s.arrow_lower (a := fun _ => 1) le (by simpa using h)).congr (by simp)
  refine ⟨?_, arrow h.small_carry_diff, ?_⟩
  · choose D₁ _ zero using fun i => Digits.exists_subset (ℓ := R.ℓ) (s.n i).zero_le (mem_singleton 0) fun u => ⟨0, rfl, by simp⟩
    have sub i := (zero i).trans (singleton_subset_iff.2 (D i).zero_mem)
    refine (arrow (D' := D₁) (h.small_carry_diff.mono fun i => (D i).carry_mono (sub_subset_sub (sub i) (sub i)))).near_left
      (short_of_eq fun i => ?_)
    simpa [Rep.box, lower] using congrArg (· ∔ (s.M i).neg _) (R.box_eq_whole (s.M i) (zero i) ((s.X₁_pos i).trans_le (le i)))
  · obtain ⟨D₀, eq⟩ := s.exists_digits_eq fun i => (s.n i).sub_le R.copyLevel
    have few : s.scale.Small fun i => (D₀ i).logCardTops := (small_const _ (R.copyLevel * log R.ℓ)).mono fun i => by
      rw [Digits.logCardTops, eq, Nat.cast_sub (s.finest i).level_le, sub_sub_cancel]
    refine (arrow (D := D₀) (few.mono fun i => (D₀ i).carry_le_logCardTops _)).near_right
      (((few.const_mul R.dim).add (s.small_unit.const_mul 5)).mono fun i => ?_)
    dsimp only
    rw [← Points.dist_coneAdd_whole, Points.neg_coneAdd_whole]
    change ‖R.box (s.M i) (D₀ i) (X i)‖ ^ 2 ≤ _
    grw [(s.finest i).norm_box_sq_le (by rw [eq]; have := s.le_n i; omega) (le i), (s.finest i).mass_box_le _ (le i)]
    linarith

theorem AreDigits.isCrudeSubgroup_upper (h : s.AreDigits D Ψ) (pos : ∀ i, 0 < b i) : s.scale.IsCrudeSubgroup₂ (s.upper D b) := by
  refine ⟨?_, s.arrow_upper pos h.small_carry_diff, (short_const _ (4 * 0)).arrow fun i => ?_⟩
  · obtain ⟨D₁, eq⟩ := s.exists_digits_eq fun i => (s.finest i).level_le
    have few : s.scale.HasSmallRange fun i (x : (D₁ i).set) => x.1 := fewValues_of_mem_finite (F := fun i => (D₁ i).set) (fun _ => toFinite _)
      ((small_const _ (log (R.ℓ ^ R.copyLevel : ℕ))).mono fun i => by rw [← Nat.card_coe_set_eq, Digits.card_set, eq]) fun _ x => x.2
    choose u hu w hw diff using fun i (x : (D₁ i).diff) => x.2
    refine (s.arrow_upper (D' := D₁) pos (h.small_carry (h.approx.of_hasSmallRange (((few.comp fun i x => ⟨_, hu i x⟩).sub
      (few.comp fun i x => ⟨_, hw i x⟩)).of_eq diff)))).near_left
      (((small_const _ (R.dim * (R.copyLevel * log R.ℓ))).add (s.small_unit.const_mul 5)).mono fun i => ?_)
    have F := s.finest i
    have m0 : 0 ≤ R.dim * (D₁ i).logCardTops := by have := (D₁ i).logCardTops_nonneg; positivity
    have norm := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (F.norm_readingBarycentre_le (eq i).ge (pos i) le_rfl) 2
    grw [mul_pow, sq_sqrt m0, show (1 + (s.n i : ℝ)⁻¹) ^ 2 ≤ 1 + 3 * (s.n i : ℝ)⁻¹ by nlinarith [F.pos, F.le_one]] at norm
    have tops : (D₁ i).logCardTops = (s.n i - R.copyLevel) * log R.ℓ := by rw [Digits.logCardTops, eq]
    change ‖s.upper D₁ b i‖ ^ 2 ≤ _
    rw [upper, ← EuclideanCone.inner_self, Points.inner_coneAdd_neg, Points.coneAdd_neg_inner, Points.mass_coneAdd, Points.mass_neg,
      EuclideanCone.inner_self, ← (s.M i).norm_whole_sq]
    linear_combination norm + 2 * F.le_mass_readingBarycentre (S := D₁ i) (pos i) le_rfl + R.norm_whole_sq_le (s.M i).toPoints (s.n i) +
      3 * (s.n i : ℝ)⁻¹ * R.dim_mul_le_unit_sq (D₁ i).logCardTops_le - R.dim * tops
  · have centre := (s.M i).isBarycentre_eta (fun p v => R.right (s.n i) ((s.M i).φ p v)) (R.readingPoint _ (D i)) 1 (pos i) (s.X₁_pos i)
    rw [← Points.shearDist_coneAdd_whole, upper, Points.coneAdd_neg_whole, Points.neg_coneAdd_whole]
    refine shearDist_le_of_data (s.X₁_pos i) le_rfl centre ((s.M i).isBarycentre_zero centre.prime centre.pos) fun p v => ?_
    rw [Rep.readingPoint, Points.relabel_smul, R.relabel_right_info_reading, ← EuclideanCone.smul_zero R.copies, Points.shearDist_smul]
    simp

end Setting

end FontaineMazurTheory.DeRham.Algebraic
