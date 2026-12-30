import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Ideals.NefProduct
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Ideals.PeakLoci

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Topology
open Function Set Filter Ideals

variable [Datum] {𝕜 : Coef} {x y z : Hs} {B : ℝ≥0}

private theorem minor_le (γ δ y z) : ‖logForm γ y * logForm δ z - logForm δ y * logForm γ z‖₊ ≤ canon y * canon z := by
  apply Ideals.sub_le <;> grw [nnnorm_mul, logForm_le, logForm_le]

theorem gap_le_iff : gap y z ≤ B ↔ ∀ γ δ, ‖logForm γ y * logForm δ z - logForm δ y * logForm γ z‖₊ ≤ canon y * canon z * B := by
  rw [gap, div_le_iff₀' (mul_pos (canon_pos y) (canon_pos z)), ciSup_le_iff ⟨_, forall_mem_range.2 fun _ => minor_le ..⟩, Prod.forall]

theorem le_gap (γ δ y z) : ‖logForm γ y * logForm δ z - logForm δ y * logForm γ z‖₊ ≤ canon y * canon z * gap y z := gap_le_iff.1 le_rfl γ δ

theorem gap_comm (y z) : gap y z = gap z y := by
  suffices ∀ y z, gap y z ≤ gap z y from (this ..).antisymm (this ..)
  exact fun y z => gap_le_iff.2 fun γ δ => by simpa only [mul_comm] using le_gap δ γ z y

@[simp] theorem gap_le_one (y z) : gap y z ≤ 1 := gap_le_iff.2 fun _ _ => by rw [mul_one]; exact minor_le ..
@[simp] theorem gap_self (z) : gap z z = 0 := nonpos_iff_eq_zero.1 (gap_le_iff.2 fun _ _ => by simp [mul_comm])

theorem gap_triangle (x y z) : gap x z ≤ gap x y ⊔ gap y z := gap_le_iff.2 fun γ δ => by
  obtain ⟨ε, e⟩ := exists_logForm_eq y
  refine le_of_mul_le_mul_left ?_ (canon_pos y)
  nth_rw 1 [← e, ← nnnorm_mul, show logForm ε y * _ = (logForm γ x * logForm ε y - logForm ε x * logForm γ y) * logForm δ z -
    (logForm δ x * logForm ε y - logForm ε x * logForm δ y) * logForm γ z + (logForm γ y * logForm δ z - logForm δ y * logForm γ z) * logForm ε x by ring]
  refine Ideals.add_le (Ideals.sub_le ?_ ?_) ?_
  iterate 2 grw [nnnorm_mul, logForm_le, gap_le_iff.1 (le_sup_left (a := gap x y) (b := gap y z))]; exact le_of_eq (by ring)
  grw [nnnorm_mul, logForm_le, gap_le_iff.1 (le_sup_right (a := gap x y) (b := gap y z))]; exact le_of_eq (by ring)

@[simp] theorem gap_smul (γ : GL (Fin 3) ℚ_[ℓ]) (y z) : gap (γ • y) (γ • z) = gap y z := by
  suffices ∀ (γ : GL (Fin 3) ℚ_[ℓ]) y z, gap y z ≤ gap (γ • y) (γ • z) from le_antisymm (by simpa using this γ⁻¹ (γ • y) (γ • z)) (this ..)
  refine fun γ y z => gap_le_iff.2 fun α β => ?_
  have e (α z) : logForm α z = slash 1 γ 1 z * logForm (α * γ⁻¹) (γ • z) := by
    simpa [slash] using (congrFun (slash_logForm γ (α * γ⁻¹)) z).symm
  have c (z) : canon z = ‖slash 1 γ 1 z‖₊ * canon (γ • z) := by have := canon_pos (γ • z); simp [nnnorm_slash]; field_simp
  rw [e α y, e α z, e β y, e β z, mul_mul_mul_comm, mul_mul_mul_comm _ (logForm _ _), ← mul_sub, nnnorm_mul, nnnorm_mul, c y, c z]
  grw [le_gap]; exact le_of_eq (by ring)

@[simp] theorem gap_sl_smul (γ : SL(3, ℚ_[ℓ])) (y z) : gap (γ • y) (γ • z) = gap y z := gap_smul γ.toGL y z

theorem logForm_eq_of_gap (l : gap y z < 1) {γ} (h : ‖logForm γ y‖₊ = canon y) : ‖logForm γ z‖₊ = canon z := by
  obtain ⟨δ, e⟩ := exists_logForm_eq z
  refine (logForm_le γ z).eq_of_not_lt fun k => (le_gap γ δ y z).not_gt ?_
  rw [Ideals.sub_eq, nnnorm_mul, h, e]
  · exact mul_lt_of_lt_one_right (mul_pos (canon_pos y) (canon_pos z)) l
  · grw [nnnorm_mul, nnnorm_mul, h, e, logForm_le δ]; exact mul_lt_mul_of_pos_left k (canon_pos y)

theorem spread_le_of_gap (l : gap y z < 1) : spread y z ≤ ℓ ^ 4 := by
  obtain ⟨γ, h⟩ := exists_crest y
  refine spread_crest h ?_
  have u : ‖(ℓ + 1 : Cl)‖₊ = 1 := by simpa [add_comm] using Ideals.sub_eq (a := 1) (b := -ℓ) (by simpa using inv_lt)
  have d : algebraMap ℚ_[ℓ] Cl !![1, 1, 0; 0, 1, 1; 1, 0, (ℓ : ℚ_[ℓ])].det = ℓ + 1 := by simp [Matrix.det_fin_three]
  obtain ⟨δ, e⟩ : ∃ δ, ∀ z, ‖peak z‖₊ = ‖logForm 1 z‖₊ * ‖logForm δ z‖₊ := by
    refine ⟨.mkOfDetNeZero !![1, 1, 0; 0, 1, 1; 1, 0, ℓ] fun e => by simp [← d, e] at u, fun z => ?_⟩
    rw [logForm_one, logForm, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, d, nnnorm_mul (_ + _), u]
    simp [peak, Fin.prod_univ_three, Hs.form_apply, Fin.sum_univ_three, z.vec_two, Algebra.smul_def]; ring
  rw [← gap_smul γ] at l
  simp only [crest, mem_ofPred, e, sq] at h ⊢
  obtain ⟨a, b⟩ := (mul_eq_mul_iff_eq_and_eq_of_pos (logForm_le ..) (logForm_le ..) (logForm_pos ..) (canon_pos _)).1 h
  rw [logForm_eq_of_gap l a, logForm_eq_of_gap l b]

theorem exists_spread_le_of_gap : ∃ K, ∀ y z, gap y z < 1 → spread y z ≤ K := ⟨_, fun _ _ => spread_le_of_gap⟩

theorem Hs.form_sub_le (y z : Hs) (a) : ‖y.form a - z.form a‖₊ ≤ height y * ‖y.vec - z.vec‖₊ * ‖y.form a‖₊ := by
  rw [mul_right_comm]; grw [← y.le_height_mul_form]
  simp only [Hs.form_apply, ← Finset.sum_sub_distrib, ← smul_sub]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => ?_
  rw [nnnorm_smul]; exact mul_le_mul' (nnnorm_le_pi_nnnorm a i) (nnnorm_le_pi_nnnorm (y.vec - z.vec) i)

theorem spread_eq_one_of_lt (h : height y * ‖y.vec - z.vec‖₊ < 1) : spread y z = 1 := spread_eq_one.2 fun a => by
  obtain rfl | n := eq_or_ne a 0
  · simp
  · simpa using (Ideals.sub_eq ((y.form_sub_le z a).trans_lt (mul_lt_of_lt_one_left (by simpa) h))).symm

theorem gap_le_height (y z : Hs) : gap y z ≤ height y * ‖y.vec - z.vec‖₊ := by
  obtain l | l := le_or_gt 1 (height y * ‖y.vec - z.vec‖₊)
  · exact (gap_le_one ..).trans l
  have e := spread_eq_one.1 (spread_eq_one_of_lt l)
  have k := y.form_sub_le z
  generalize height y * _ = r at k
  have p (a : Fin 3 → Fin 3 → ℚ_[ℓ]) (s : Finset (Fin 3)) : ‖∏ i ∈ s, y.form (a i) - ∏ i ∈ s, z.form (a i)‖₊ ≤ r * ∏ i ∈ s, ‖z.form (a i)‖₊ := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s n ih =>
      simp only [Finset.prod_cons, show ∀ a b c d : Cl, a * b - c * d = (a - c) * d + a * (b - d) by intros; ring]
      apply Ideals.add_le
      · grw [nnnorm_mul, k, e, nnnorm_prod, mul_assoc]
      · grw [nnnorm_mul, ih, e, mul_left_comm]
  have q (γ) : ‖logForm γ z - logForm γ y‖₊ ≤ r * canon y := by
    have n (z : Hs) : ∏ i, z.form (γ i) ≠ 0 := by simp [Finset.prod_eq_zero_iff]
    rw [show logForm γ z - logForm γ y = (∏ i, y.form (γ i) - ∏ i, z.form (γ i)) / (∏ i, z.form (γ i)) * logForm γ y by
      have := n y; have := n z; simp only [logForm, Finset.prod_inv_distrib]; field_simp]
    grw [nnnorm_mul, nnnorm_div, p fun i => γ i, logForm_le, nnnorm_prod, mul_div_cancel_right₀ _ (z.prod_row_pos γ).ne']
  refine gap_le_iff.2 fun γ δ => ?_
  rw [show logForm γ y * logForm δ z - _ = (logForm δ z - logForm δ y) * logForm γ z - (logForm γ z - logForm γ y) * logForm δ z by ring]
  apply Ideals.sub_le <;> grw [nnnorm_mul, q, logForm_le, mul_rotate]

theorem vec_sub_le_gap (y z : Hs) : ‖y.vec - z.vec‖₊ ≤ (height y * height z) ^ 6 * gap y z := by
  refine pi_nnnorm_le_iff.2 fun i => ?_
  obtain rfl | n := eq_or_ne i 2
  · simp
  obtain ⟨γ, e⟩ : ∃ γ, ∀ z, logForm 1 z = logForm γ z * (z.vec i + 1) := by
    obtain ⟨γ, d, a, b, c⟩ : ∃ γ : GL (Fin 3) ℚ_[ℓ], γ.1.det = 1 ∧ γ 0 = Pi.single 0 1 ∧ γ 1 = Pi.single 1 1 ∧ γ 2 = Pi.single i 1 + Pi.single 2 1 := by
      have d : (Matrix.of ![(Pi.single 0 1 : Fin 3 → ℚ_[ℓ]), Pi.single 1 1, Pi.single i 1 + Pi.single 2 1]).det = 1 := by simp [Matrix.det_fin_three, n]
      exact ⟨.mkOfDetNeZero _ (d.trans_ne one_ne_zero), d, rfl, rfl, rfl⟩
    refine ⟨γ, fun z => ?_⟩
    have : z.vec i + 1 ≠ 0 := by simpa [c] using z.row_pos γ 2
    rw [logForm_one, logForm, Fin.prod_univ_three, a, b, c, d]; simp; field_simp
  have b (z) : canon z ≤ ‖logForm γ z‖₊ * height z ^ 6 := by
    have : 1 = ‖logForm 1 z * (z.vec 0 * z.vec 1)‖₊ := by rw [logForm_one, inv_mul_cancel₀ (by simp), nnnorm_one]
    grw [canon_le, ← one_mul (height z ^ 3), this, e, nnnorm_mul, nnnorm_mul, nnnorm_mul, Hs.vec_le_height, Hs.vec_le_height,
      Ideals.add_le (z.vec_le_height i) (by simp : ‖(1 : Cl)‖₊ ≤ _)]
    exact le_of_eq (by ring)
  refine le_of_mul_le_mul_left ?_ (mul_pos (logForm_pos γ y) (logForm_pos γ z))
  refine le_of_eq_of_le ?_ ((le_gap 1 γ y z).trans (by grw [b y, b z]; exact le_of_eq (by ring)))
  simp only [e, ← nnnorm_mul, Pi.sub_apply]; congr 1; ring

theorem exists_gap_le (R) : ∃ C : ℝ≥0, ∀ y ∈ region Hs R, ∀ z ∈ region Hs R,
    gap y z ≤ C * ‖y.vec - z.vec‖₊ ∧ ‖y.vec - z.vec‖₊ ≤ C * gap y z := by
  simp only [mem_region_iff_height]
  exact ⟨ℓ ^ R ⊔ (ℓ ^ R * ℓ ^ R) ^ 6, fun y a z b => ⟨by grw [gap_le_height, a, ← le_sup_left], by grw [vec_sub_le_gap, a, b, ← le_sup_right]⟩⟩

@[simp] theorem gap_eq_zero : gap y z = 0 ↔ y = z :=
  ⟨fun h => Hs.ext (by simpa [h, sub_eq_zero] using vec_sub_le_gap y z), fun h => h ▸ gap_self y⟩

theorem nef_gap (𝕜) : Nef 𝕜 fun z : Hs × Hs => canon z.1 * canon z.2 * gap z.1 z.2 := by
  refine (((nef_canon 𝕜).comp isFn_fst).mul ((nef_canon 𝕜).comp isFn_snd)).of_sup (fun z => mul_le_of_le_one_right' (gap_le_one ..))
    fun R z _ B h => ?_
  have p := mul_pos (canon_pos z.1) (canon_pos z.2)
  refine (le_div_iff₀' p).1 (gap_le_iff.2 fun γ δ => ?_)
  rw [mul_div_cancel₀ _ p.ne']
  exact h (fun z => logForm γ z.1 * logForm δ z.2 - logForm δ z.1 * logForm γ z.2) ⟨by is_fn, fun z _ => le_gap ..⟩

end SteinbergRankThree.Half
