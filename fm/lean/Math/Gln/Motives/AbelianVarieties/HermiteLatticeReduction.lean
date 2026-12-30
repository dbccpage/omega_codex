import Mathlib

noncomputable section
namespace AbelianMotives
open Module Submodule Filter
open scoped RealInnerProductSpace

theorem exists_reduced (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ (U : Submodule ℝ V) (C : Submodule ℤ V), finrank ℝ U ≤ n → (∀ c ∈ C, c ∈ U) →
      (∃ ε > 0, ∀ c ∈ C, c ≠ 0 → ε ≤ ‖c‖) → ∃ b : Fin n → V, (∀ k, b k ∈ C) ∧
      ∀ x ∈ C, ∃ a : Fin n → ℤ, ∑ k, a k • b k = x ∧ ∀ k, ‖a k • b k‖ ≤ K * ‖x‖ := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun U C hU hC _ => ⟨0, fun k => k.elim0, fun c hc => ?_⟩⟩
    have : U = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hU)
    simp [show c = 0 by simpa [this] using hC c hc]
  | succ n ih =>
    obtain ⟨K, K0, ih⟩ := ih
    refine ⟨1 + (n + 1) * (8 * K), by positivity, ?_⟩
    rintro U C hU hC ⟨ε, hε, disc⟩
    by_cases triv : ∀ c ∈ C, c = 0
    · exact ⟨0, fun k => C.zero_mem, fun c hc => by simp [triv c hc]⟩
    push Not at triv
    obtain ⟨v, vC, v0, least⟩ : ∃ v ∈ C, v ≠ 0 ∧ ∀ c ∈ C, c ≠ 0 → 2 / 3 * ‖v‖ ≤ ‖c‖ := by
      let S := (‖·‖) '' {c | c ∈ C ∧ c ≠ 0}
      have ne : S.Nonempty := Set.Nonempty.image _ triv
      have lo : ∀ x ∈ S, ε ≤ x := by rintro _ ⟨c, h, rfl⟩; exact disc c h.1 h.2
      have := le_csInf ne lo
      obtain ⟨_, ⟨v, hv, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne (show sInf S < 3 / 2 * sInf S by linarith)
      refine ⟨v, hv.1, hv.2, fun c a b => ?_⟩
      have : sInf S ≤ ‖c‖ := csInf_le ⟨ε, lo⟩ ⟨c, ⟨a, b⟩, rfl⟩
      linarith
    have vp : 0 < ‖v‖ := norm_pos_iff.2 v0
    let t (c : V) := ⟪v, c⟫ / ‖v‖ ^ 2
    let π : V →ₗ[ℤ] V := (AddMonoidHom.mk' (fun c => c - t c • v) fun a b => by
      simp only [t, inner_add_right, add_div, add_smul]; abel).toIntLinearMap
    have hπ (c) : π c = c - t c • v := rfl
    have πv : π v = 0 := by simp [hπ, t, v0]
    have lift (c) : ∃ k : ℤ, ‖c - k • v‖ ≤ ‖π c‖ + ‖v‖ / 2 := by
      refine ⟨round (t c), ?_⟩
      rw [show c - round (t c) • v = π c + (t c - round (t c)) • v by
        rw [hπ, sub_smul, Int.cast_smul_eq_zsmul]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [abs_sub_round (t c)]
    have alt (c) (hc : c ∈ C) : (∃ k : ℤ, c = k • v) ∨ ‖v‖ / 6 ≤ ‖π c‖ := by
      obtain ⟨k, le⟩ := lift c
      by_cases e : c - k • v = 0
      · exact .inl ⟨k, sub_eq_zero.1 e⟩
      · have := least _ (C.sub_mem hc (C.smul_mem k vC)) e
        exact .inr (by linarith)
    have ker (c) (hc : c ∈ C) (e : π c = 0) : ∃ k : ℤ, c = k • v :=
      (alt c hc).resolve_right (by rw [e, norm_zero]; linarith)
    have big (c) (hc : c ∈ C) (e : π c ≠ 0) : ‖v‖ / 6 ≤ ‖π c‖ :=
      (alt c hc).resolve_left (by rintro ⟨k, rfl⟩; simp [πv] at e)
    obtain ⟨b, hb, sp⟩ := ih (U ⊓ (ℝ ∙ v)ᗮ) (C.map π)
      (Nat.le_of_lt_succ <| (Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun le =>
        v0 (inner_self_eq_zero.1 (mem_orthogonal_singleton_iff_inner_right.1 (le (hC v vC)))))).trans_le hU)
      (by
        rintro _ ⟨c, hc, rfl⟩
        refine ⟨U.sub_mem (hC c hc) (U.smul_mem _ (hC v vC)), mem_orthogonal_singleton_iff_inner_right.2 ?_⟩
        simp [hπ, t, inner_sub_right, inner_smul_right, v0])
      ⟨‖v‖ / 6, by positivity, by rintro _ ⟨c, hc, rfl⟩; exact big c hc⟩
    have pre (k) : ∃ c ∈ C, π c = b k ∧ ‖c‖ ≤ 4 * ‖b k‖ := by
      by_cases z : b k = 0
      · exact ⟨0, C.zero_mem, by simp [z]⟩
      obtain ⟨c, hc, e⟩ := hb k
      obtain ⟨j, le⟩ := lift c
      have := big c hc (e ▸ z)
      exact ⟨_, C.sub_mem hc (C.smul_mem j vC), by simp [πv, e], by rw [← e]; linarith⟩
    choose c cC πc le using pre
    refine ⟨Fin.cons v c, Fin.cases vC cC, fun x hx => ?_⟩
    obtain ⟨a, e, small⟩ := sp _ ⟨x, hx, rfl⟩
    have πx : ‖π x‖ ≤ 2 * ‖x‖ := by
      grw [hπ, norm_sub_le, norm_smul, norm_div, norm_inner_le_norm, norm_pow, norm_norm]
      exact le_of_eq (by field_simp; ring)
    have each (k : Fin n) : ‖a k • c k‖ ≤ 8 * K * ‖x‖ := by
      have := (small k).trans (mul_le_mul_of_nonneg_left πx K0)
      rw [norm_zsmul ℝ] at this ⊢
      grw [le]; linarith
    obtain ⟨j, e⟩ := ker (x - ∑ k, a k • c k) (C.sub_mem hx (C.sum_mem fun k _ => C.smul_mem _ (cC k))) (by simp [πc, e])
    have h0 : 0 ≤ K * ‖x‖ := by positivity
    refine ⟨Fin.cons j a, by simp [Fin.sum_univ_succ, ← e], Fin.cases ?_ fun k => (each k).trans ?_⟩
    · grw [Fin.cons_zero, Fin.cons_zero, ← e, norm_sub_le, norm_sum_le_of_le _ fun k _ => each k]
      simp; linarith
    · nlinarith [norm_nonneg x, mul_nonneg n.cast_nonneg h0]

open Matrix WithLp in
theorem real_of_int {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {ν K : ℝ} {k : Fin n}
    (h : ∀ a : Fin n → ℤ, |(a k : ℝ)| * ν ≤ K * ‖toLp 2 (B *ᵥ fun i => (a i : ℝ))‖) (a : Fin n → ℝ) :
    |a k| * ν ≤ K * ‖toLp 2 (B *ᵥ a)‖ := by
  refine (DenseRange.piMap fun _ : Fin n => Rat.denseRange_cast (𝕜 := ℝ)).induction_on a
    (isClosed_le (by fun_prop) (by fun_prop)) fun q => ?_
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose a ha using hd
  have d0 : 0 < |((d : ℤ) : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d))
  have e : (fun i => (a i : ℝ)) = ((d : ℤ) : ℝ) • Pi.map (fun _ => ((↑) : ℚ → ℝ)) q := funext fun i => by
    simpa using congrArg ((↑) : ℚ → ℝ) (ha i)
  have := h a
  rw [congrFun e k, e, mulVec_smul, toLp_smul, norm_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs,
    mul_assoc, mul_left_comm K] at this
  exact le_of_mul_le_mul_left this d0

open Matrix WithLp in
theorem hermite_reduction (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 →
    ∃ (U : Matrix (Fin n) (Fin n) ℤ) (ν : Fin n → ℝ), IsUnit U.det ∧ (∀ j, 0 < ν j) ∧ ∏ j, ν j ≤ C * |A.det| ∧
      ∀ i j, |(A * U.map (Int.cast : ℤ → ℝ)) i j| ≤ C * ν j := by
  obtain ⟨K, K0, H⟩ := exists_reduced (EuclideanSpace ℝ (Fin n)) n
  have C0 : 0 ≤ (n.factorial : ℝ) * K ^ n := by positivity
  refine ⟨n.factorial * K ^ n + 1, by positivity, fun A hA => ?_⟩
  let g : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ A.mulVecLin
  have gi : Function.Injective g := (WithLp.linearEquiv 2 ℝ _).symm.injective.comp
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hA.isUnit))
  let f : (Fin n → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin n) :=
    g.restrictScalars ℤ ∘ₗ (Int.castAddHom ℝ).toIntLinearMap.compLeft (Fin n)
  have hf (t) : f t = toLp 2 (A *ᵥ fun i => (t i : ℝ)) := rfl
  have fi : Function.Injective f := gi.comp fun s t e => funext fun i => Int.cast_injective (α := ℝ) (congrFun e i)
  obtain ⟨L, L0, anti⟩ := g.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 gi)
  obtain ⟨b, hb, sp⟩ := H ⊤ (LinearMap.range f) (by simp) (fun _ _ => trivial) ⟨L⁻¹, by positivity, by
    rintro _ ⟨t, rfl⟩ ne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (show t ≠ 0 from fun z => ne (by rw [z, map_zero]))
    have one : (1 : ℝ) ≤ ‖fun i => (t i : ℝ)‖ :=
      le_trans (by rw [Real.norm_eq_abs]; exact_mod_cast Int.one_le_abs hi) (norm_le_pi_norm _ i)
    rw [inv_le_iff_one_le_mul₀' (by positivity)]
    exact one.trans (anti.le_mul_norm (map_zero g) _)⟩
  choose u hu using hb
  let U : Matrix (Fin n) (Fin n) ℤ := of fun i k => u k i
  have sum (a : Fin n → ℤ) : ∑ k, a k • b k = f (U *ᵥ a) := by
    simp only [← hu, ← map_zsmul, ← map_sum]
    congr 1
    ext i
    simp [U, mulVec, dotProduct, mul_comm]
  have hU : IsUnit U.det := by
    obtain ⟨W, hW⟩ := (mulVec_surjective_iff_exists_right_inverse (A := U)).1 fun t =>
      let ⟨a, e, _⟩ := sp _ ⟨t, rfl⟩; ⟨a, fi ((sum a).symm.trans e)⟩
    exact isUnit_det_of_right_inverse hW
  set B := A * U.map (Int.cast : ℤ → ℝ) with hB
  have dB : |B.det| = |A.det| := by
    rw [det_mul, abs_mul, ← Int.cast_det, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 hU, Int.cast_one, mul_one]
  have B0 : B.det ≠ 0 := abs_pos.1 (dB ▸ abs_pos.2 hA)
  have col (i j) : B i j = b j i := by rw [← hu, hf]; rfl
  have bound (k) := real_of_int (B := B) (ν := ‖b k‖) (K := K) (k := k) fun a => by
    obtain ⟨a', e, le⟩ := sp _ ⟨U *ᵥ a, rfl⟩
    obtain rfl : a' = a := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 hU) (fi ((sum a').symm.trans e))
    have := le k
    rw [norm_zsmul ℝ, hf] at this
    convert this using 4
    rw [← mulVec_mulVec]
    congr 1
    ext i
    simp [mulVec, dotProduct]
  refine ⟨U, fun j => ‖b j‖, hU, fun j => norm_pos_iff.2 fun z => B0 (det_eq_zero_of_column_eq_zero j fun i => ?_), ?_,
    fun i j => ?_⟩
  · rw [col, z]; rfl
  · have := det_le (A := diagonal (fun k => ‖b k‖) * B⁻¹) (abv := AbsoluteValue.abs) (x := K) fun k i => by
      have := bound k (B⁻¹ *ᵥ Pi.single i 1)
      rw [mulVec_mulVec, mul_nonsing_inv _ B0.isUnit, one_mulVec] at this
      simpa [abs_mul, mul_comm] using this
    rw [AbsoluteValue.abs_apply, det_mul, det_diagonal, det_nonsing_inv, Ring.inverse_eq_inv', abs_mul, abs_inv, dB,
      mul_inv_le_iff₀ (abs_pos.2 hA), Fintype.card_fin, nsmul_eq_mul] at this
    exact (le_abs_self _).trans (this.trans (by gcongr; linarith))
  · rw [← hB, col]
    exact (PiLp.norm_apply_le (b j) i).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))

end AbelianMotives
