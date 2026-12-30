import Gln.Reciprocity.FontaineMazur.Traces.Readings.Barycentres

noncomputable section

open Finset Function Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators Pointwise

namespace FontaineMazurTheory.Traces.Rep.Precise

variable {R : Rep} {n : ℕ} {γ ε θ X X' X₁ Q ν : ℝ} {M : R.Level (R.level n) γ} {S S' : Digits R.ℓ n}

theorem exists_fibre (h : R.Precise M ε X₁) (hS : R.copyLevel ≤ S.k) (hν : 0 < ν) : ∃ b > 0, ∃ y,
    M.IsFibre (fun p v => R.right n (M.φ p v)) (R.readingBarycentre M S b) (ε * R.unit n) ν y ∧
    ‖y‖ ^ 2 ≤ R.dim * S.logCardTops + 8 * ε * R.unit n ^ 2 ∧
    ∀ {S' X}, X₁ ≤ X → X₁ ≤ X * ν → R.Fits (ε * (n * log R.ℓ)) S S' (X * ν) →
      R.dim * S.logCardTops - 22 * ε * R.unit n ^ 2 ≤ ⟪y, R.box M S' X⟫ := by
  have pos := h.pos
  have T0 := R.unit_nonneg n
  obtain ⟨L, -, hL, fibres⟩ := h.fibres
  obtain ⟨b, hb, y, fibre, reciprocal⟩ :=
    (fibres S).1.exists_reciprocal (R.norm_readingMark_le_unit _ S) pos h.le_one hν
  obtain ⟨Z, far, norm, mass⟩ := fibre.exists_far X₁
  rw [← readingBarycentre] at norm mass
  refine ⟨b, hb, y, fibre, ?_, fun {S' X} le le' fits => ?_⟩
  · have root : √(R.dim * S.logCardTops) ≤ R.unit n :=
      sqrt_le_iff.2 ⟨T0, R.dim_mul_le_unit_sq S.logCardTops_le⟩
    have : ‖y‖ ≤ √(R.dim * S.logCardTops) + 2 * ε * R.unit n := by
      linear_combination norm + h.norm_readingBarycentre_le hS hb far + ε * root
    linear_combination pow_le_pow_left₀ (EuclideanCone.norm_nonneg y) this 2 +
      sq_sqrt (mul_nonneg R.dim.cast_nonneg S.logCardTops_nonneg) + 4 * ε * R.unit n * root +
      4 * ε * R.unit n ^ 2 * h.le_one
  have acute := reciprocal (R.isBarycentre_secondBarycentreNoise M S' (h.pos_of_le le)) (h.first_le.trans le)
    (by grw [hL, le]) (by grw [hL, le']) (fun p v => by simpa using R.norm_noiseMark_le _ S')
    fun p hp v => by
      obtain ⟨prime, ge, lt⟩ := mem_window.1 hp
      have := prime.pos
      rw [noiseMark, M.relabel_smul, M.relabel_smul, relabel_left_noise, relabel_right_noise, mul_one,
        mul_inv_cancel, CatZeroCone.inner_smul_left, ← readingBarycentre]
      grw [← fits.le_inner_readingBarycentre M (X := p * ν) (h.first_le.trans le') hb (by positivity)
        (by gcongr) (by grw [lt, mul_assoc]) fun i j e => R.base_injective (by simpa using e), unit_sq]
      linarith
  grw [norm_whole_le_unit] at mass
  rw [box, M.inner_coneAdd_whole]
  linarith [h.le_mass_readingBarycentre (S := S) hb far]

variable (S S') in
theorem general (h : R.Precise M ε X₁) (le : X₁ ≤ X) (hQ : 1 ≤ Q) : ∃ exceptions : Finset ℕ,
    #exceptions ≤ X₁ ^ 2 * Q ∧ ∀ {q δ} (j : ℕ), R.Good q → q ∉ exceptions → X / X₁ ≤ δ →
      M.rel (R.box M S X) (R.box M S' (Q * X)) ≤
        𝔼 v : M.Place q, (M.atDepth v δ).rel (R.box M S (q ^ j * X)) (R.box M S' (q ^ j * (Q * X))) +
          26 * ε * R.unit n ^ 2 := by
  have pos := h.pos
  have T0 := h.unit_pos
  have hX := h.pos_of_le le
  have hX₁ := h.pos_of_le le_rfl
  have hQX : 0 < Q * X := by positivity
  have XQ : X ≤ Q * X := le_mul_of_one_le_left hX.le hQ
  obtain ⟨E, few, liouville⟩ := M.exists_card_le_of_height (δ := ε * (X / X₁)) (e := ε * R.unit n ^ 2)
    (by positivity) (R.height_box M S' hQX) (R.height_box M S hX) (by positivity)
  refine ⟨E, ?_, fun {q δ} j hq out hδ => ?_⟩
  · have := EuclideanCone.norm_nonneg (R.box M S' (Q * X))
    grw [R.norm_box_le M S' hQX] at few
    refine le_of_mul_le_mul_left (few.trans ?_) (by positivity)
    calc _ = (16 * ε * Q + 400) * (X / ε ^ 2) := by field_simp; ring
      _ ≤ ε ^ 3 * X₁ * Q * (X / ε ^ 2) := by gcongr; nlinarith [h.large, h.le_one]
      _ = _ := by field_simp
  have le' : X₁ ≤ q ^ j * X :=
    le.trans (le_mul_of_one_le_left hX.le (one_le_pow₀ (mod_cast hq.1.one_le)))
  have := M.expect_pair_le_of_congruent pos h.le_one (by positivity) hδ
    (R.norm_box_le M S (h.pos_of_le le')) (R.norm_box_le M S' hQX)
    (h.congruent S j le hq (by positivity) le_rfl)
    (h.congruent S' j (le.trans XQ) hq (by positivity) (by gcongr))
  grw [liouville q hq.1 out, EuclideanCone.inner_comm] at this
  simp only [Points.rel, Points.Pairing.rel, M.inner_whole, expect_sub_distrib, Fintype.expect_const]
  linarith [(abs_le.1 (h.abs_mass_box_sub_le S le)).2, (abs_le.1 (h.abs_mass_box_sub_le S le')).1,
    show 0 ≤ ε * R.unit n ^ 2 by positivity]

variable (h : R.Precise M (θ ^ 2) X₁) (pos : 0 < θ)
include h pos

theorem sq_le : θ ^ 2 ≤ θ := by nlinarith [h.le_one]

variable (hS : R.Admissible (θ ^ 2 * (n * log R.ℓ)) X₁ S)
include hS

theorem exists_fibre_near (hν : 0 < ν) : ∃ b > 0, ∃ y,
    M.IsFibre (fun p v => R.right n (M.φ p v)) (R.readingBarycentre M S b) (θ ^ 2 * R.unit n) ν y ∧
    (∀ {X}, X₁ ≤ X → X₁ ≤ X * ν → X * ν ≤ X₁ ^ 2 → dist y (R.box M S X) ≤ 8 * θ * R.unit n ∧
      R.dim * S.logCardTops - 52 * θ ^ 2 * R.unit n ^ 2 ≤ ‖R.box M S X‖ ^ 2) ∧
    ∀ {S' X}, X₁ ≤ X → X₁ ≤ X * ν → R.Fits (θ ^ 2 * (n * log R.ℓ)) S S' (X * ν) →
      R.dim * S.logCardTops - 22 * θ ^ 2 * R.unit n ^ 2 ≤ ⟪y, R.box M S' X⟫ := by
  obtain ⟨b, hb, y, fibre, norm, inner⟩ := h.exists_fibre hS.le_k hν
  refine ⟨b, hb, y, fibre, fun {X} le ge' le' => ?_, inner⟩
  have := inner le ge' (hS.fits ge' le')
  have := dist_sq_eq y (R.box M S X)
  have := R.unit_nonneg n
  refine ⟨le_of_sq_le_sq ?_ (by positivity), by linarith [sq_nonneg (dist y (R.box M S X))]⟩
  linarith [h.norm_box_sq_le hS.k_le le, h.mass_box_le S le, sq_nonneg (θ * R.unit n)]

theorem exists_near (le : X₁ ≤ X) : ∃ y,
    (∀ {X'}, X ≤ X' → X' ≤ X₁ * X → dist y (R.box M S X') ≤ 8 * θ * R.unit n ∧
      R.dim * S.logCardTops - 52 * θ ^ 2 * R.unit n ^ 2 ≤ ‖R.box M S X'‖ ^ 2) ∧
    ∀ {S' Q}, X₁ ≤ Q → R.Fits (θ ^ 2 * (n * log R.ℓ)) S S' Q →
      R.dim * S.logCardTops - 22 * θ ^ 2 * R.unit n ^ 2 ≤ ⟪y, R.box M S' (X * Q / X₁)⟫ := by
  have hX := h.pos_of_le le
  have hX₁ := h.pos_of_le le_rfl
  obtain ⟨-, -, y, -, near, inner⟩ := h.exists_fibre_near pos hS (div_pos hX₁ hX)
  refine ⟨y, fun {X'} ge le' => near (le.trans ge) ?_ ?_, fun {S' Q} hQ fits => ?_⟩
  · grw [← ge, mul_div_cancel₀ _ hX.ne']
  · grw [le', mul_assoc, mul_div_cancel₀ _ hX.ne', sq]
  · have : X * Q / X₁ * (X₁ / X) = Q := by field_simp
    exact inner (by rw [le_div_iff₀ hX₁]; gcongr) (by rwa [this]) (by rwa [this])

theorem abs_sub_le (le : X₁ ≤ X) :
    |‖R.box M S X‖ ^ 2 - M.mass (R.box M S X)| ≤ 56 * θ * R.unit n ^ 2 ∧
    |M.mass (R.box M S X) - R.dim * S.logCardTops| ≤ 56 * θ * R.unit n ^ 2 := by
  obtain ⟨y, near, -⟩ := h.exists_near pos hS le
  have := (near le_rfl (le_mul_of_one_le_left (h.pos_of_le le).le h.one_le)).2
  have := h.norm_box_sq_le hS.k_le le
  have := h.mass_box_le S le
  have := mul_le_mul_of_nonneg_right (h.sq_le pos) (sq_nonneg (R.unit n))
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem flat (hX : X₁ ≤ X) (ge : X ≤ X') (le : X' ≤ X₁ * X) :
    dist (R.box M S X) (R.box M S X') ≤ 16 * θ * R.unit n := by
  obtain ⟨y, near, -⟩ := h.exists_near pos hS hX
  linarith [dist_triangle_left (R.box M S X) (R.box M S X') y, (near ge le).1,
    (near le_rfl (ge.trans le)).1]

theorem rel_le (le : X₁ ≤ X) (hQ : X₁ ≤ Q) (fits : R.Fits (θ ^ 2 * (n * log R.ℓ)) S S' Q) :
    M.rel (R.box M S X) (R.box M S' (X * Q / X₁)) ≤ 63 * θ * R.unit n ^ 2 := by
  obtain ⟨y, near, inner⟩ := h.exists_near pos hS le
  have near := (near le_rfl (le_mul_of_one_le_left (h.pos_of_le le).le h.one_le)).1
  have moved := inner_le_inner_add_of_dist_le ((dist_comm ..).trans_le near) (R.box M S' (X * Q / X₁))
  have := R.unit_nonneg n
  grw [R.norm_box_le M S' (div_pos (mul_pos (h.pos_of_le le) (h.pos_of_le hQ)) (h.pos_of_le le_rfl))]
    at moved
  rw [Points.rel, M.inner_whole]
  linarith [inner hQ fits, h.mass_box_le S le,
    mul_le_mul_of_nonneg_right (h.sq_le pos) (sq_nonneg (R.unit n))]

theorem exists_abs_inner_sub_le {L e : ℝ}
    (coarse : M.Fibres (fun p v => R.right n (M.φ p v)) R.first L e (R.readingPoint M.toPoints S))
    (ge : L ≤ ν) (le : ν ≤ X₁) : ∃ b > 0, ∀ {u}, M.HeightLE u 0 →
      |⟪u, R.readingBarycentre M S b ν⟫ - ⟪u, R.box M S X₁⟫| ≤ ‖u‖ * (9 * θ * R.unit n + e) := by
  have one := coarse.one_le.trans ge
  have hX₁ := h.pos_of_le le_rfl
  obtain ⟨b, hb, y, fibre, near, -⟩ := h.exists_fibre_near pos hS (one_pos.trans_le one)
  have near := (near le_rfl (le_mul_of_one_le_right hX₁.le one) (by grw [le, sq])).1
  have own : M.IsFibre _ (R.readingBarycentre M S b) e ν (R.readingBarycentre M S b ν) :=
    coarse.isFibre_eta hb ge
  refine ⟨b, hb, fun {u} hu => ?_⟩
  have := EuclideanCone.norm_nonneg u
  have := R.unit_nonneg n
  refine abs_le.2 ⟨?_, ?_⟩
  · linear_combination fibre.inner_le own hu + inner_sub_inner_le u (R.box M S X₁) y +
      ‖u‖ * (dist_comm ..).trans_le near + ‖u‖ * R.unit n * h.sq_le pos
  · linear_combination own.inner_le fibre hu + inner_sub_inner_le u y (R.box M S X₁) + ‖u‖ * near +
      ‖u‖ * R.unit n * h.sq_le pos

omit pos in
theorem le_inner_box (c : R.Copy) : S.logCardTops - 2 * θ ^ 2 * R.unit n ^ 2 ≤
    ⟪M.info (R.reading S (fun _ : Unit => c) 1), R.box M S X₁⟫ := by
  grw [← (hS.fits le_rfl (le_self_pow₀ h.one_le two_ne_zero)).le_inner_box M h.first_le
    (h.pos_of_le le_rfl) c, unit_sq, ← R.one_le_dim]
  linarith

theorem rel_info_reading_box_le (c : R.Copy) :
    M.rel (M.info (R.reading S (fun _ : Unit => c) 1)) (R.box M S X₁) ≤ 2 * θ * R.unit n ^ 2 := by
  grw [Points.rel, M.inner_whole, R.mass_info_reading _ S (injective_of_subsingleton _),
    ← h.le_inner_box hS c, h.sq_le pos]
  simp

theorem rel_kept_le (c : R.Copy) :
    M.rel (R.box M S X₁) (M.info (R.kept S (fun _ : Unit => c) 1)) ≤ 12 * θ * R.unit n ^ 2 := by
  have one := injective_of_subsingleton fun _ : Unit => c
  have hX₁ := h.pos_of_le le_rfl
  have T0 := R.unit_nonneg n
  obtain ⟨L, hL, -, fibres⟩ := h.fibres
  obtain ⟨b, hb, near⟩ := h.exists_abs_inner_sub_le pos hS (fibres S).1 hL le_rfl
  have near := (abs_le.1 (near (M.noise_heightLE_infoSubWhole (R.kept S (fun _ : Unit => c) 1)))).2
  have norm : ‖M.noise (R.kept S (fun _ : Unit => c) 1)‖ ≤ R.unit n := le_of_sq_le_sq
    (by simpa [R.norm_noise_sq _ S one] using R.le_unit_sq (R.k_mul_log_le S)) T0
  grw [norm, ← (hS.fits le_rfl (le_self_pow₀ h.one_le two_ne_zero)).le_inner_readingBarycentre M h.first_le
    hb hX₁ le_rfl (le_mul_of_one_le_left hX₁.le (by simp)) one, EuclideanCone.inner_comm,
    M.noise_inner_infoSubWhole_right] at near
  rw [Points.rel, M.inner_whole]
  linear_combination near + 2 * θ ^ 2 * R.dim_mul_le_unit_sq (n := n) le_rfl +
    3 * R.unit n ^ 2 * h.sq_le pos

end FontaineMazurTheory.Traces.Rep.Precise
