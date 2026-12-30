import Gln.Reciprocity.FontaineMazur.Traces.Readings.ShortBarycentres
import Gln.Reciprocity.FontaineMazur.Traces.Readings.BarycentreFibres

noncomputable section

open Finset Function Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators Pointwise

namespace FontaineMazurTheory.Traces.Rep

variable (R : Rep) (P : Points) {n : ℕ} {γ : ℝ} (M : R.Level (R.level n) γ) (S : Digits R.ℓ n)

def copies : ℝ≥0 := Fintype.card R.Copy

theorem one_le_copies : (1 : ℝ) ≤ R.copies := Nat.one_le_cast.2 Fintype.card_pos

theorem copies_pos : 0 < R.copies := Nat.cast_pos.2 Fintype.card_pos

theorem one_le_dim : (1 : ℝ) ≤ R.dim := mod_cast R.dim_pos

theorem dim_eq : (R.dim : ℝ) = R.copies * Fintype.card R.Index := Nat.cast_mul ..

theorem copies_le_dim : (R.copies : ℝ) ≤ R.dim :=
  Nat.cast_le.2 (Nat.le_mul_of_pos_right _ Fintype.card_pos)

def unit (n : ℕ) : ℝ := √(R.copies * (R.dim * (n * log R.ℓ)))

theorem unit_nonneg (n : ℕ) : 0 ≤ R.unit n := sqrt_nonneg _

theorem unit_sq (n : ℕ) : R.unit n ^ 2 = R.copies * (R.dim * (n * log R.ℓ)) := sq_sqrt (by positivity)

theorem dim_mul_le_unit_sq {t : ℝ} (le : t ≤ n * log R.ℓ) : R.dim * t ≤ R.unit n ^ 2 := by
  grw [unit_sq, le, ← R.one_le_copies, one_mul]

theorem le_unit_sq {t : ℝ} (le : t ≤ n * log R.ℓ) : t ≤ R.unit n ^ 2 := by
  grw [← R.dim_mul_le_unit_sq le_rfl, ← R.one_le_dim, one_mul, le]

theorem k_mul_log_le : S.k * log R.ℓ ≤ n * log R.ℓ := by grw [S.le]

theorem norm_whole_le_unit (n : ℕ) : ‖P.whole (R.Sample n)‖ ≤ R.unit n :=
  le_of_sq_le_sq ((R.norm_whole_sq_le P n).trans (R.dim_mul_le_unit_sq le_rfl)) (R.unit_nonneg n)

theorem unit_le (n : ℕ) : R.unit n ≤ R.dim * ‖P.whole (R.Sample n)‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (EuclideanCone.norm_nonneg _))
  grw [unit_sq, copies_le_dim, R.le_norm_whole_sq P]
  linarith

def readingPoint : P.Point (R.Sample n) := R.copies • P.info (R.reading S R.base 1)

def noiseMark : P.Point (R.Sample n) := R.copies • P.noise (R.kept S (fun i => (R.base i)⁻¹) 1)

theorem norm_readingPoint_sq : ‖R.readingPoint P S‖ ^ 2 = R.copies * (R.dim * S.logCardTops) := by
  rw [readingPoint, EuclideanCone.norm_smul, mul_pow, R.norm_info_reading_sq P S R.base_injective, dim_eq]
  ring

theorem norm_readingMark_le_unit : ‖R.readingPoint P S‖ ≤ R.unit n :=
  le_sqrt_of_sq_le (by grw [norm_readingPoint_sq, S.logCardTops_le])

theorem norm_noiseMark_le : ‖R.noiseMark P S‖ ≤ R.unit n := le_sqrt_of_sq_le <| by
  grw [noiseMark, EuclideanCone.norm_smul, mul_pow, R.norm_noise_sq P S R.inv_base_injective, dim_eq,
    S.le]
  linarith

theorem mass_readingPoint : P.mass (R.readingPoint P S) = R.dim * S.logCardTops := by
  rw [readingPoint, P.mass_smul, R.mass_info_reading P S R.base_injective, dim_eq, mul_assoc]

theorem mass_noiseMark : P.mass (R.noiseMark P S) = -(R.dim * (S.k * log R.ℓ)) := by
  rw [noiseMark, P.mass_smul, R.mass_noise P S R.inv_base_injective, dim_eq]
  ring

def readingBarycentre (b X : ℝ) : M.Point (R.Sample n) :=
  M.eta (fun p v => R.right n (M.φ p v)) (R.readingPoint M.toPoints S) 1 b X

def secondBarycentreNoise (X : ℝ) : M.Point (R.Sample n) :=
  M.eta (fun p v => R.left n (M.φ p v)) (R.noiseMark M.toPoints S) 1 1 X

def box (X : ℝ) : M.Point (R.Sample n) := R.secondBarycentreNoise M S X ∔ M.whole _

variable {ε e b X X₁ Q : ℝ}

theorem isBarycentre_secondBarycentreNoise (hX : 0 < X) : M.IsBarycentre (window 1 X) X
    (fun p v => M.relabel (R.left n (M.φ p v)) (R.noiseMark M.toPoints S)) (R.secondBarycentreNoise M S X) := by
  simpa [secondBarycentreNoise] using M.isBarycentre_eta _ (R.noiseMark M.toPoints S) 1 one_pos hX

theorem norm_box_le (hX : 0 < X) : ‖R.box M S X‖ ≤ 5 * R.unit n := by
  grw [box, norm_coneAdd_le, secondBarycentreNoise, M.norm_eta_le_four_mul _ _ one_pos hX, norm_noiseMark_le,
    norm_whole_le_unit]
  linarith

theorem height_box (hX : 0 < X) : M.HeightLE (R.box M S X) (4 * X * R.unit n ^ 2) :=
  M.height_mono (M.height_coneAdd (M.height_eta_le_four_mul _ (R.norm_noiseMark_le _ S) one_pos hX)
    (M.height_whole _)) (by simp)

structure Precise (ε X₁ : ℝ) : Prop where
  pos : 0 < ε
  le_one : ε ≤ 1
  level_le : R.copyLevel ≤ n
  first_le : R.first ≤ X₁
  large : 416 ≤ ε ^ 3 * X₁
  fibres : ∃ L ≤ X₁, 2 * L ^ 2 ≤ ε ^ 2 * X₁ ∧ ∀ S : Digits R.ℓ n,
    M.Fibres (fun p v => R.right n (M.φ p v)) R.first L (ε * R.unit n) (R.readingPoint M.toPoints S) ∧
    M.Fibres (fun p v => R.left n (M.φ p v)) R.first L (ε * R.unit n) (R.noiseMark M.toPoints S)
  equidistributed : ∀ {X}, X₁ ≤ X → ∀ c, |(M.integral (window 1 X) fun p v =>
    if R.copy (M.φ p v) = c then 1 else 0) - (R.copies : ℝ)⁻¹| ≤ ε / R.copies

theorem fibres_readingPoint {Λ L : ℝ} (level : R.copyLevel ≤ n) (le : γ ≤ Λ) (hL : Λ ^ (2 * R.C₀) ≤ L)
    (he : ‖R.readingPoint M.toPoints S‖ / Λ ≤ e) :
    M.Fibres (fun p v => R.right n (M.φ p v)) R.first L e (R.readingPoint M.toPoints S) :=
  (M.hasFibres _ (R.level_le_ker_right level)
    (M.isMark_info (R.isUniform_sampleReading S R.base_injective 1))).fibres_smul M.two_le le hL R.copies_pos he

theorem exists_precise : ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ} {γ ε Λ X₁ : ℝ} (M : R.Level (R.level n) γ),
    R.copyLevel ≤ n → ε ≤ 1 → γ ≤ Λ → Λ⁻¹ ≤ ε → Λ ^ C ≤ X₁ → R.Precise M ε X₁ := by
  obtain ⟨C, equi⟩ := R.equidistributed R.copyLevel
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt (R.copies : ℝ) one_lt_two
  refine ⟨(D + 1) * C + 4 * R.C₀ + 12, by omega, fun {n γ ε Λ X₁} M level le_one hγ hε hX => ?_⟩
  have two := M.two_le.trans hγ
  have one : 1 ≤ Λ := by linarith
  have pos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have power (m : ℕ) (le : m ≤ (D + 1) * C + 4 * R.C₀ + 12) : Λ ^ m ≤ X₁ :=
    (pow_le_pow_right₀ one le).trans hX
  have error {t : ℝ} (le : t ≤ R.unit n) : t / Λ ≤ ε * R.unit n := by
    have := R.unit_nonneg n
    grw [le, div_eq_inv_mul, hε]
  refine ⟨pos, le_one, level, (M.first_le.trans hγ).trans (by simpa using power 1 (by omega)), ?_,
    ⟨Λ ^ (2 * R.C₀), power _ (by omega), ?_, fun S => ⟨?_, ?_⟩⟩, fun {X} le c => ?_⟩
  · grw [← power 12 (by omega), ← hε, show Λ⁻¹ ^ 3 * Λ ^ 12 = Λ ^ 9 by field_simp, ← two]
    norm_num
  · grw [← power (2 * R.C₀ * 2 + 3) (by omega), ← hε, two, pow_add, pow_mul Λ _ 2]
    exact le_of_eq (by field_simp)
  · exact R.fibres_readingPoint M S level hγ le_rfl (error (R.norm_readingMark_le_unit _ S))
  · exact (M.hasFibres _ (R.level_le_ker_left level) (M.isMark_infoSubWhole_for_noise
      (R.isUniform_kept S R.inv_base_injective 1))).fibres_smul M.two_le hγ le_rfl R.copies_pos
      (error (R.norm_noiseMark_le _ S))
  · obtain ⟨g, rfl⟩ := R.copy_surjective c
    have := equi M (R.level_le_level level) (Λ := Λ ^ (D + 1)) (X := X)
      (two.trans (le_self_pow₀ one (by omega))) (by rw [← pow_mul]; exact (power _ (by omega)).trans le) g
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · rw [R.index_level_copyLevel]
      congr 2
      refine M.integral_congr fun p _ v => ?_
      congr 1
      rw [eq_comm (a := R.copy _), copy_eq_copy]
    · have := R.copies_pos
      grw [hD, two, ← hε, pow_succ, mul_inv_rev, div_eq_mul_inv]

variable {R M S} {S' : Digits R.ℓ n}

theorem Fits.le_integral (h : R.Fits e S S' Q) (first : R.first ≤ Q) (ge : Q ≤ X) (le : X ≤ exp 1 * Q)
    {a : ℝ} (ha : 0 ≤ a) {f : ∀ p, M.Place p → ℝ}
    (hf : ∀ p v, -(a * S.carry (R.trMod n (M.φ p v) • S'.diff)) ≤ f p v) :
    -(a * e) ≤ M.integral (window 1 X) f := by
  refine le_trans ?_ (M.integral_mono
    (f := fun p _ => -(a * S.carry (PadicInt.toZModPow n (R.trace p 1) • S'.diff))) fun p hp v => ?_)
  · rw [M.integral_neg, M.integral_const_mul, M.integral_of_primes]
    refine neg_le_neg (mul_le_mul_of_nonneg_left (le_trans ?_ h.2) ha)
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ =>
      mul_nonneg (by positivity) (S.carry_nonneg _)
    obtain ⟨prime, ge', lt⟩ := mem_window.1 hp
    refine mem_window.2 ⟨prime, ge.trans ge', lt.trans_le ?_⟩
    grw [le, ← mul_assoc, ← exp_add, one_add_one_eq_two]
  · obtain ⟨prime, ge', -⟩ := mem_window.1 hp
    rw [← R.trMod_of_isConj n (M.isConj ⟨prime, mod_cast first.trans (ge.trans ge')⟩ v)]
    exact hf p v

variable (M) in
theorem Fits.le_inner_readingBarycentre (h : R.Fits e S S' Q) (first : R.first ≤ Q) (hb : 0 < b)
    (hX : 0 < X) (ge : Q ≤ X) (le : X ≤ exp 1 * Q) {σ : Type} [Fintype σ] {𝒞 : σ → R.Copy}
    (h𝒞 : Injective 𝒞) : -(2 * R.dim * e) ≤ ⟪M.noise (R.kept S' 𝒞 1), R.readingBarycentre M S b X⟫ := by
  refine le_trans (h.le_integral first ge le (by positivity) fun p v => ?_)
    ((M.isBarycentre_eta _ _ 1 hb hX).test (M.noise_heightLE_infoSubWhole _))
  grw [EuclideanCone.inner_comm, readingPoint, M.relabel_smul, CatZeroCone.inner_smul_left,
    relabel_right_info_reading, ← R.neg_carry_le_inner _ h.1
      (𝒞 := fun i => R.base i * (R.copy (M.φ p v))⁻¹) ((mul_left_injective _).comp R.base_injective) h𝒞]
  simp only [one_mul, mul_one, dim_eq]
  linarith

variable (M) in
theorem Fits.le_inner_box (h : R.Fits e S S' X) (first : R.first ≤ X) (hX : 0 < X) (c : R.Copy) :
    S.logCardTops - 2 * R.copies * e ≤ ⟪M.info (R.reading S (fun _ : Unit => c) 1), R.box M S' X⟫ := by
  have one := injective_of_subsingleton fun _ : Unit => c
  suffices -(2 * R.copies * e) ≤ ⟪M.info (R.reading S (fun _ : Unit => c) 1), R.secondBarycentreNoise M S' X⟫ by
    rw [box, M.inner_coneAdd_whole, R.mass_info_reading _ S one, Fintype.card_unit, Nat.cast_one]
    linarith
  refine le_trans (h.le_integral first le_rfl (le_mul_of_one_le_left hX.le (by simp)) (by positivity)
    fun p v => ?_) ((R.isBarycentre_secondBarycentreNoise M S' hX).test (M.height_info _))
  grw [noiseMark, M.relabel_smul, EuclideanCone.inner_smul_right, relabel_left_noise,
    ← R.neg_carry_le_inner _ h.1 one (𝒞' := fun i => R.copy (M.φ p v) * (R.base i)⁻¹)
      ((mul_right_injective _).comp R.inv_base_injective)]
  simp only [mul_one, Fintype.card_unit, Nat.cast_one]
  linarith

namespace Precise

variable (h : R.Precise M ε X₁)
include h

theorem one_le : 1 ≤ X₁ := by
  nlinarith [h.large, pow_pos h.pos 3, pow_le_one₀ (n := 3) h.pos.le h.le_one]

theorem pos_of_le (le : X₁ ≤ X) : 0 < X := by linarith [h.one_le]

theorem unit_pos : 0 < R.unit n := by
  have := R.one_le_copies
  have := R.dim_pos
  have := R.half_le_log_ℓ
  have : 0 < n := (Nat.succ_pos _).trans_le h.level_le
  exact sqrt_pos.2 (mul_pos (by positivity) (mul_pos (by positivity)
    (mul_pos (by positivity) (by linarith))))

theorem abs_weight_sub_le (le : X₁ ≤ X) : |weight (window 1 X) - 1| ≤ ε := by
  have := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun c _ => h.equidistributed le c)
  rw [sum_sub_distrib, ← M.integral_sum] at this
  simpa [copies, mul_div_cancel₀] using this

theorem integral_le (le : X₁ ≤ X) (c : R.Copy) :
    (M.integral (window 1 X) fun p v => if R.copy (M.φ p v) = c then 1 else 0) ≤ (1 + ε) / R.copies := by
  linear_combination (abs_le.1 (h.equidistributed le c)).2

theorem norm_readingBarycentre_le (hS : R.copyLevel ≤ S.k) (hb : 0 < b) (le : X₁ ≤ X) :
    ‖R.readingBarycentre M S b X‖ ≤ (1 + ε) * √(R.dim * S.logCardTops) := by
  have := R.copies_pos
  have := h.pos
  have := S.logCardTops_nonneg
  refine le_of_sq_le_sq ?_ (by positivity)
  grw [readingBarycentre, readingPoint, M.eta_smul _ _ R.copies_pos 1 hb (h.pos_of_le le),
    EuclideanCone.norm_smul, mul_pow, mul_pow, sq_sqrt (by positivity),
    R.norm_eta_info_reading_sq_le S M.toModel M.φ hS (by positivity) (h.pos_of_le le) (h.integral_le le)]
  exact le_of_eq (by field_simp)

theorem le_mass_readingBarycentre (hb : 0 < b) (le : X₁ ≤ X) :
    R.dim * S.logCardTops - ε * R.unit n ^ 2 ≤ M.mass (R.readingBarycentre M S b X) := by
  have := h.pos
  grw [readingBarycentre, M.mass_eta_eq_weight_mul _ _ hb (h.pos_of_le le), mass_readingPoint,
    ← R.dim_mul_le_unit_sq S.logCardTops_le]
  have := S.logCardTops_nonneg
  linear_combination R.dim * S.logCardTops * (abs_le.1 (h.abs_weight_sub_le le)).1

variable (S) in
theorem abs_mass_box_sub_le (le : X₁ ≤ X) :
    |M.mass (R.box M S X) - (‖M.whole (R.Sample n)‖ ^ 2 - R.dim * (S.k * log R.ℓ))| ≤
      ε * R.unit n ^ 2 := by
  have := h.pos
  rw [box, M.mass_coneAdd, secondBarycentreNoise, M.mass_eta_eq_weight_mul _ _ one_pos (h.pos_of_le le),
    mass_noiseMark, M.mass_whole, M.norm_whole_sq]
  grw [← R.dim_mul_le_unit_sq (R.k_mul_log_le S)]
  obtain ⟨lower, upper⟩ := abs_le.1 (h.abs_weight_sub_le le)
  exact abs_le.2 ⟨by linear_combination R.dim * (S.k * log R.ℓ) * upper,
    by linear_combination R.dim * (S.k * log R.ℓ) * lower⟩

variable (S) in
theorem mass_box_le (le : X₁ ≤ X) : M.mass (R.box M S X) ≤ R.dim * S.logCardTops + ε * R.unit n ^ 2 := by
  rw [Digits.logCardTops]
  linarith [(abs_le.1 (h.abs_mass_box_sub_le S le)).2, R.norm_whole_sq_le M.toPoints n]

theorem norm_box_sq_le (hS : S.k + R.copyLevel ≤ n) (le : X₁ ≤ X) :
    ‖R.box M S X‖ ^ 2 ≤ M.mass (R.box M S X) + 4 * ε * R.unit n ^ 2 := by
  have := R.copies_pos
  have pos := h.pos
  have short : ‖R.secondBarycentreNoise M S X‖ ^ 2 ≤ (1 + ε) ^ 2 * (R.dim * (S.k * log R.ℓ)) := by
    grw [secondBarycentreNoise, noiseMark, M.eta_smul _ _ R.copies_pos 1 one_pos (h.pos_of_le le),
      EuclideanCone.norm_smul, mul_pow,
      R.norm_eta_noise_sq_le S M.toModel M.φ hS (by positivity) (h.pos_of_le le) (h.integral_le le)]
    exact le_of_eq (by field_simp)
  grw [show (1 + ε) ^ 2 ≤ 1 + 3 * ε by nlinarith [h.le_one]] at short
  have mass := (abs_le.1 (h.abs_mass_box_sub_le S le)).2
  simp only [box, norm_coneAdd_sq, M.inner_whole, M.mass_coneAdd, M.mass_whole, M.norm_whole_sq]
    at mass ⊢
  linear_combination short + mass + 3 * ε * R.dim_mul_le_unit_sq (R.k_mul_log_le S)

variable (S) in
theorem congruent {δ : ℝ} {q : ℕ} (j : ℕ) (le : X₁ ≤ X) (hq : R.Good q) (pos : 0 < δ)
    (hδ : δ ≤ X / X₁) : 𝔼 v, (M.atDepth v δ).dis (R.box M S (q ^ j * X))
      (M.relabel (R.left n (M.φ q v ^ j)) (R.box M S X)) ≤ ε * R.unit n := by
  obtain ⟨L, hL, -, fibres⟩ := h.fibres
  have := (fibres S).2.one_le
  have := h.pos_of_le le
  refine le_trans (expect_le_expect fun v _ => ?_)
    ((fibres S).2.of_large j one_pos (hL.trans le) hq.1 hq.2 pos (by grw [hδ, one_mul, hL]))
  rw [box, box, M.relabel_coneAdd, M.relabel_whole, map_pow]
  exact Points.Pairing.pairingDist_coneAdd_whole_le ..

end Precise

end FontaineMazurTheory.Traces.Rep
