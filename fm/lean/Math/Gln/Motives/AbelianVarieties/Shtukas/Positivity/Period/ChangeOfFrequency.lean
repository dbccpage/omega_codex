import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.ChangeOfFrame
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive.Setting
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct Matrix
variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)

def stretched (i : I) (ν : ℝ) (α β : S.X.Γ) : Matrix (Fin S.k) (Fin S.k) ℤ :=
  .of fun l l' => round ((S.M i : ℝ) ^ 2 * (ν⁻¹ * S.twoSidedMulMatrix₂ (S.F.π α.1) (S.F.π β.1) l l'))

def stride (i : I) (ν : ℝ) (α β : S.X.Γ) : S.A →ₗ[ℤ_[2]] S.A :=
  S.turn ((S.M i : ℤ) ^ 2 • LinearMap.mulLeftRight ℤ_[2] (m.V.ρ α.2, m.V.ρ β.2)) (S.stretched i ν α β)

theorem abs_mul_twoSidedMul_le_two {ν : ℝ} (h : |ν| ≤ 2) (α β l l') : |ν * S.twoSidedMulMatrix₂ (S.F.π α) (S.F.π β) l l'| ≤ 2 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le_one_of_orthogonal (S.twoSidedMul_orthogonal _ _) _ _)).trans h

theorem abs_le_two_of_tendsto {ν : I → ℝ} (h : Tendsto ν I.𝒰 (𝓝 1)) : ∀ᶠ i in I.𝒰, |ν i| ≤ 2 ∧ |(ν i)⁻¹| ≤ 2 :=
  (h.abs.eventually_le_const (by norm_num)).and ((h.inv₀ one_ne_zero).abs.eventually_le_const (by norm_num))

variable {S} in
theorem Averages.stride {a b a' b' α β : I → S.X.Γ} {x' s x'' s' ν : I → ℝ} {B Out : Type} [AddCommGroup B]
    [Module ℤ_[2] B] [AddCommGroup Out] [Module ℤ_[2] Out]
    {e : S.A ⊗[ℤ_[2]] B ≃ₗ[ℤ_[2]] Out} {y y'} (h : S.Averages e y) (hy : (W.generic I).State y')
    (z : ∀ z : I → ℤ, I.SizeLE (fun i => z i) 6 → (W.generic I).Mor y y' fun i => z i • .id _)
    (f : S.Fit x' s a b) (hα : S.Keeps α) (hβ : S.Keeps β) (ha : a' = α * a) (hb : b' = b * β)
    (pos : ∀ i, 0 < ν i) (hν : Tendsto ν I.𝒰 (𝓝 1)) (hx : ∀ i, x'' i = ν i * x' i) (hs : ∀ i, s' i = ν i * s i) :
    (W.generic I).Mor (S.avg e y x' s a b) (S.avg e y' x'' s' a' b')
      fun i => Res.map (S.n i) (e.conj ((S.stride i (ν i) (α i) (β i)).rTensor B)) := by
  subst ha hb
  obtain rfl : x'' = ν * x' := funext hx
  obtain rfl : s' = ν * s := funext hs
  have assoc {G : Type} [Group G] (α a g b β : G) : α * a * g * (b * β) = α * (a * g * b) * β := by group
  refine h.stretch (C := 2) (Θ := fun i => (ν i)⁻¹ • S.twoSidedMulMatrix₂ (S.F.π (α i).1) (S.F.π (β i).1)) pos hν f
    ⟨f.size, f.pos, hα.over.mul f.left, f.right.mul hβ.over⟩ hy (by norm_num) z (sizeLE_of_intSize S.size_sq)
    ((abs_le_two_of_tendsto hν).mono fun i k l l' => ⟨S.abs_mul_twoSidedMul_le_two k.2 _ _ _ _, ?_⟩) ?_ ?_
  · have : (1 : ℝ) ≤ S.M i := by exact_mod_cast S.M_pos i
    have := abs_sub_round ((S.M i : ℝ) ^ 2 * ((ν i)⁻¹ * S.twoSidedMulMatrix₂ (S.F.π (α i).1) (S.F.π (β i).1) l l'))
    simp only [stretched, of_apply, Int.cast_pow, Int.cast_natCast, abs_pow, Nat.abs_cast, Matrix.smul_apply, smul_eq_mul]
    rw [abs_sub_comm]
    nlinarith
  · filter_upwards [hα, hβ, f.left, f.right] with i hα hβ ha hb g hg
    simp only [Pi.mul_apply, Prod.snd_mul, assoc]
    exact ⟨(frame_iff hα.2 hβ.2).symm,
      (m.V.map_mul₃ (m.V.ker_le _ hα.2) (mul_mem (mul_mem ha.2 hg) hb.2) (m.V.ker_le _ hβ.2)).symm⟩
  · filter_upwards [hα, hβ, f.left, f.right] with i hα hβ ha hb g hg
    have k := mul_mem (mul_mem ha.1 hg) hb.1
    simp only [Pi.mul_apply, Prod.fst_mul, assoc]
    rw [smul_mulVec, twoSidedMul_mulVec_flat, S.F.map_mul _ (mul_mem hα.1 k) _ hβ.1, S.F.map_mul _ hα.1 _ k]

theorem stretched_mul (i : I) {ν : ℝ} (h0 : ν ≠ 0) (h : |ν| ≤ 2 ∧ |ν⁻¹| ≤ 2) (α β α' β' : S.X.Γ) (l l') :
    |((S.stretched i ν⁻¹ α β * S.stretched i ν α' β') l l' : ℝ) -
    (S.M i : ℝ) ^ 4 * S.twoSidedMulMatrix₂ (S.F.π α.1 * S.F.π α'.1) (S.F.π β'.1 * S.F.π β.1) l l'| ≤ 3 * S.k * (S.M i : ℝ) ^ 2 := by
  have key {c u v : ℝ} (hc : 1 ≤ c) (hu : |u| ≤ 2) (hv : |v| ≤ 2) :
      |(round (c * u) : ℝ) * round (c * v) - c ^ 2 * (u * v)| ≤ 3 * c := by
    have p := abs_sub_round (c * u)
    have q := abs_sub_round (c * v)
    rw [show (round (c * u) : ℝ) * round (c * v) - c ^ 2 * (u * v) = (c * u - round (c * u)) * (c * v - round (c * v)) +
      -(c * u * (c * v - round (c * v))) + -(c * v * (c * u - round (c * u))) by ring]
    refine (abs_add_three _ _ _).trans ?_
    simp only [abs_neg, abs_mul, abs_of_nonneg (zero_le_one.trans hc)]
    calc _ ≤ 1 / 2 * (1 / 2) + c * 2 * (1 / 2) + c * 2 * (1 / 2) := by gcongr
      _ ≤ _ := by linarith
  rw [← twoSidedMul_mul, Matrix.mul_apply, Matrix.mul_apply, Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (3 * (S.M i : ℝ) ^ 2) fun j _ => ?_).trans (le_of_eq (by simp; ring)))
  have := key (one_le_pow₀ (n := 2) (Nat.one_le_cast.2 (S.M_pos i)))
    (S.abs_mul_twoSidedMul_le_two h.1 α.1 β.1 l j) (S.abs_mul_twoSidedMul_le_two h.2 α'.1 β'.1 j l')
  rw [mul_mul_mul_comm ν, mul_inv_cancel₀ h0] at this
  simpa [stretched, ← pow_mul] using this

end ShtukaTheory.Positive.Setting
