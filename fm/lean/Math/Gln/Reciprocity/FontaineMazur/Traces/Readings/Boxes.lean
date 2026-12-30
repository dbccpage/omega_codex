import Gln.Reciprocity.FontaineMazur.Traces.Readings.BarycentresAgree
import Gln.Reciprocity.FontaineMazur.Traces.Readings.ReadingsNoisesBoxes

noncomputable section

open Finset Function Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators Pointwise

namespace FontaineMazurTheory.Traces.Rep

variable (R : Rep) {n : ℕ} {γ θ ζ X X₁ : ℝ} (M : R.Level (R.level n) γ) {S S' : Digits R.ℓ n}

theorem move_box_le (pos : 0 < θ) (hX : 0 < X) {a : ZMod (R.ℓ ^ n)}
    (carry : S.carry (a • S'.diff) ≤ θ ^ 2 * (n * log R.ℓ)) :
    M.move (shear (a • ·)) (M.sum (R.box M S X) (R.box M S' X)) ≤ 8 * θ * R.unit n := by
  have T0 := R.unit_nonneg n
  have both := (R.isBarycentre_secondBarycentreNoise M S hX).sum (R.isBarycentre_secondBarycentreNoise M S' hX)
  rw [Points.move, box, box, ← M.sum_coneAdd_sum, M.sum_whole, M.relabel_coneAdd, M.relabel_whole,
    M.dist_coneAdd_whole]
  refine (((both.relabel _).dist_le both).trans
    (M.integral_le (c := 2 * θ * R.unit n) fun p _ v => ?_)).trans ?_
  · refine le_of_sq_le_sq ?_ (by positivity)
    simp only [noiseMark, M.relabel_smul, relabel_left_noise, ← M.smul_sum, dist_smul_smul, mul_pow]
    rw [← Points.move]
    grw [R.noise_move_shear_sum_sq_le S S' M.toPoints (𝒞 := fun i => R.copy (M.φ p v) * (R.base i)⁻¹)
      ((mul_right_injective _).comp R.inv_base_injective), carry, unit_sq, dim_eq]
    linarith
  · grw [Window.weight_le_four le_rfl hX]
    linarith

theorem box_eq_whole (hS : S.set ⊆ {0}) (hX : 0 < X) : R.box M S X = M.whole _ := by
  have low (u : ZMod (R.ℓ ^ n)) : S.low u = 0 := hS (S.low_mem u)
  have mark : R.noiseMark M.toPoints S = 0 := by
    rw [noiseMark, M.noise_infoSubWhole_of_injective fun x y e => by simpa [kept, Digits.kept, low] using e,
      EuclideanCone.smul_zero]
  have : ‖R.secondBarycentreNoise M S X‖ ≤ 0 :=
    (M.norm_eta_le_four_mul _ _ one_pos hX).trans (by simp [mark])
  rw [box, EuclideanCone.norm_eq_zero.1 (this.antisymm (EuclideanCone.norm_nonneg _)), zero_coneAdd]

variable {R M}

theorem Precise.areBoxes (h : R.Precise M (θ ^ 2) X₁) (pos : 0 < θ) (posζ : 0 < ζ) (ζ1 : ζ ≤ 1)
    (small : 100 * θ * R.dim ^ 2 ≤ ζ ^ 2) (large : R.copyLevel ≤ θ ^ 2 * n) {e θ' : ℝ}
    (he : e ≤ θ ^ 2 * (n * log R.ℓ)) (hθ : 1000 * ζ ≤ θ') : R.AreBoxes M θ' e X₁ (R.box M) := by
  have T0 := R.unit_nonneg n
  have I0 := EuclideanCone.norm_nonneg (M.whole (R.Sample n))
  have ζζ : ζ ^ 2 ≤ ζ := by nlinarith
  have ζθ : ζ ^ 2 ≤ θ' := by linarith
  have θθ := h.sq_le pos
  have θζ : 100 * θ ≤ ζ ^ 2 := by grw [← small, ← R.one_le_dim, one_pow, mul_one]
  have length (c : ℝ) (hc : 0 ≤ c) : c * θ * R.unit n ≤ c / 100 * ζ ^ 2 * ‖M.whole (R.Sample n)‖ := by
    grw [← small, ← le_self_pow₀ R.one_le_dim two_ne_zero, R.unit_le M.toPoints]
    linarith
  have short {t c : ℝ} (le : t ≤ c * θ * R.unit n) (hc : c ≤ 100) :
      t ≤ ζ ^ 2 * ‖M.whole (R.Sample n)‖ := by
    grw [le, hc, length 100 (by norm_num)]
    linarith
  have area {t c : ℝ} (le : t ≤ c * θ * R.unit n ^ 2) (hc : c ≤ 100) :
      t ≤ ζ ^ 2 * ‖M.whole (R.Sample n)‖ ^ 2 := by
    grw [le, hc, ← small, R.unit_le M.toPoints]
    linarith
  have below {S S' : Digits R.ℓ n} {X} (le : X₁ ≤ X) (carry : S.carry S'.diff ≤ θ ^ 2 * (n * log R.ℓ)) :
      M.Below (8 / 100 * ζ ^ 2) id (R.box M S X) (R.box M S' X) := by
    have := (R.move_box_le M (S := S) (S' := S') (a := 1) pos (h.pos_of_le le)
      (by rwa [one_smul])).trans (length 8 (by norm_num))
    simpa only [one_smul] using! this
  have isBox {S X} (hS : R.Admissible e X₁ S) (le : X₁ ≤ X) : M.IsBox (ζ ^ 2) (R.box M S X) := by
    refine .of_le_one (by positivity) (ζζ.trans ζ1) ?_
      ((below le (hS.carry_le.trans he)).mono (by linarith)) ?_
      (area (h.abs_sub_le pos (hS.mono he) le).1 (by norm_num))
    ·
      obtain ⟨S₀, hk, -⟩ := Digits.exists_subset (ℓ := R.ℓ) (n.sub_le R.copyLevel) (Set.mem_univ _)
        fun u => ⟨u, trivial, by simp⟩
      have few : S₀.logCardTops ≤ θ ^ 2 * (n * log R.ℓ) := by
        grw [Digits.logCardTops, hk, Nat.cast_sub h.level_le, sub_sub_cancel, large, mul_assoc]
      have norm : ‖R.box M S₀ X‖ ≤ 3 * θ * R.unit n := by
        refine le_of_sq_le_sq ?_ (by positivity)
        grw [h.norm_box_sq_le (by have := h.level_le; omega) le, h.mass_box_le S₀ le, few]
        linear_combination θ ^ 2 * R.dim_mul_le_unit_sq (n := n) le_rfl + 3 * sq_nonneg (θ * R.unit n)
      refine ((below (S' := S) le ((S₀.carry_le_logCardTops _).trans few)).of_dist_le
        (θ' := 3 / 100 * ζ ^ 2) ?_).mono (by linarith)
      rw [dist_self, add_zero]
      exact norm.trans (length 3 (by norm_num))
    · obtain ⟨S₁, -, zero⟩ := Digits.exists_subset (ℓ := R.ℓ) n.zero_le (Set.mem_singleton 0)
        fun u => ⟨0, rfl, by simp⟩
      have sub := zero.trans (Set.singleton_subset_iff.2 S.zero_mem)
      rw [← R.box_eq_whole M zero (h.pos_of_le le)]
      exact (below le ((S.carry_mono (Set.sub_subset_sub sub sub)).trans (hS.carry_le.trans he))).mono
        (by linarith)
  have agree : θ ^ 2 * R.unit n ≤ ζ ^ 2 * ‖M.whole (R.Sample n)‖ :=
    short (c := 1) (by grw [θθ, one_mul]) (by norm_num)
  have hX₁ := h.pos_of_le le_rfl
  refine
    { isBox hS le := (isBox hS le).mono ζθ
      mass hS le := (area (h.abs_sub_le pos (hS.mono he) le).2 (by norm_num)).trans (by gcongr)
      below le carry := (short (R.move_box_le M pos (h.pos_of_le le) (carry.trans he))
        (by norm_num)).trans (by gcongr)
      flat hS hX ge le := (short (h.flat pos (hS.mono he) hX ge le) (by norm_num)).trans (by gcongr)
      below_of_fits {S S' X Q} hS hS' le hQ fits := ?_
      congruent S X δ q j le hq hδ low := by grw [h.congruent S j le hq hδ low, agree, ζθ]
      spread_le {S S' q} j hS hS' hq := ?_
      general S S' X Q le hQ := ?_ }
  · have := h.pos_of_le le
    exact (Points.below_of_rel_le posζ.le (isBox hS le) (isBox hS' (by rw [le_div_iff₀ hX₁]; gcongr))
      (area (h.rel_le pos (hS.mono he) le hQ (fits.mono he)) (by norm_num))).mono (by linarith)
  · obtain ⟨v, -, near⟩ := exists_le_of_expect_le univ_nonempty
      (h.congruent S' j le_rfl hq (div_pos hX₁ hX₁) le_rfl)
    have carry {S : Digits R.ℓ n} (hS : R.Admissible e X₁ S) :
        4 * S.carry S.diff ≤ ζ ^ 4 * ‖M.whole (R.Sample n)‖ ^ 2 := by
      grw [hS.carry_le, he, R.le_norm_whole_sq M.toPoints, ← mul_assoc]
      gcongr ?_ * _
      linarith [pow_le_pow_left₀ (by positivity) θζ 2, sq_nonneg θ]
    grw [← R.trMod_pow_of_isConj n (M.isConj hq v), ← hθ]
    exact R.spread_le_rel M.toModel v posζ ζ1
      ((Nat.one_le_cast.2 (Nat.succ_pos _)).trans (large.trans (by gcongr ?_ * _; linarith)))
      (carry hS) (carry hS') (isBox hS le_rfl) (isBox hS' le_rfl)
      (isBox hS' (le_mul_of_one_le_left hX₁.le (one_le_pow₀ (mod_cast hq.1.one_le))))
      (fun c => area (h.rel_info_reading_box_le pos (hS.mono he) c) (by norm_num))
      (fun c => area (h.rel_kept_le pos (hS'.mono he) c) (by norm_num))
      (near.trans (agree.trans (by gcongr)))
  · obtain ⟨E, few, general⟩ := h.general S S' le hQ
    refine ⟨E, few, fun {q δ} j hq out hδ => (general j hq out hδ).trans (add_le_add le_rfl ?_)⟩
    grw [θθ, ← ζθ]
    exact area le_rfl (by norm_num)

theorem exists_areBoxes (R : Rep) : ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ} {γ Λ X₁ : ℝ}
    (M : R.Level (R.level n) γ), 2 ≤ Λ → Λ ^ C ≤ n → (γ * Λ) ^ C ≤ X₁ →
    ∃ B, R.AreBoxes M Λ⁻¹ (n / Λ ^ C) X₁ B := by
  obtain ⟨C, hC, precise⟩ := R.exists_precise
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt (1000 * R.dim + R.copyLevel : ℝ) one_lt_two
  refine ⟨(D + 1) * 9 * C, Nat.succ_le_of_lt (by positivity), fun {n γ Λ X₁} M two hn hX => ⟨R.box M, ?_⟩⟩
  have hγ := M.two_le
  have one : 1 ≤ Λ := by linarith
  have dim := R.one_le_dim
  have := R.copyLevel.cast_nonneg (α := ℝ)
  obtain ⟨A, hA⟩ : ∃ A, A = Λ ^ (D + 1) := ⟨_, rfl⟩
  have big : (1000 * R.dim + R.copyLevel) * Λ ≤ A := by grw [hA, pow_succ, hD, two]
  have big' : 1000 * R.dim + R.copyLevel ≤ A := (le_mul_of_one_le_right (by positivity) one).trans big
  have oneA : 1 ≤ A := by linarith
  have power : A ^ 9 ≤ Λ ^ ((D + 1) * 9 * C) := by
    rw [pow_mul, pow_mul, ← hA]
    exact le_self_pow₀ (one_le_pow₀ oneA) (by omega)
  have inv : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ oneA
  have le_one : (A⁻¹ ^ 4) ^ 2 ≤ 1 := by grw [inv]; simp
  have large : R.copyLevel ≤ (A⁻¹ ^ 4) ^ 2 * n := by
    grw [← hn, ← power, show (A⁻¹ ^ 4) ^ 2 * A ^ 9 = A by field_simp]
    linarith
  have both : Λ ≤ γ * Λ := by nlinarith
  refine (precise M (Λ := (γ * Λ) ^ ((D + 1) * 9))
    (mod_cast large.trans (mul_le_of_le_one_left n.cast_nonneg le_one)) le_one
    (le_trans (by nlinarith) (le_self_pow₀ (one.trans both) (by omega))) ?_
    (by rwa [← pow_mul])).areBoxes (ζ := A⁻¹) (by positivity) (by positivity) inv ?_ large ?_ ?_
  · grw [← both, pow_mul, ← hA, ← inv_pow, ← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) inv (by norm_num)
  · grw [show (R.dim : ℝ) ≤ A / 10 by linarith]
    exact le_of_eq (by field_simp; norm_num)
  · grw [← power, ← R.half_le_log_ℓ, show (2 : ℝ) ≤ A by linarith]
    exact le_of_eq (by field_simp)
  · grw [← show 1000 * Λ ≤ A by nlinarith]
    exact le_of_eq (by field_simp)

end FontaineMazurTheory.Traces.Rep
