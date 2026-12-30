import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.CombBarycentre
import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.SlowDecrease

noncomputable section

open Finset Filter Real FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point FontaineMazurTheory.Fibres
open FontaineMazurTheory.Traces (weight)

namespace FontaineMazurTheory.DeRham.Tate

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : Type} [AddCommGroup V] [Finite V]
  {u : Point G V} {J w : ℕ} {A : Finset ℕ} {β x x₀ ε K : ℝ}

theorem abs_weight_sq_sub_le (hJ : 1 ≤ (J : ℝ)) (small : 8 * J ^ 3 * ε ≤ 1) (spread : Spread ε x) (sub : A ⊆ range J)
    {b : ℝ} (b₀ : 0 ≤ b) (b₁ : b ≤ J ^ 2) : |J ^ 2 * (weight (teeth J A x) ^ 2 * b) - #A ^ 2 * b| ≤ #A ^ 2 := by
  have ε₀ := spread.nonneg
  have h := abs_weight_teeth_sub_le spread sub
  obtain ⟨e, he⟩ : ∃ e, weight (teeth J A x) = #A / J + e := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [he, add_sub_cancel_left] at h
  have one : J * ε ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right (le_self_pow₀ hJ three_ne_zero) ε₀]
  have three : |2 * #A + J * e| ≤ 3 * #A := by
    grw [abs_add_le, abs_mul, abs_mul, h]
    simp only [Nat.abs_cast, abs_two]
    linarith [mul_le_mul_of_nonneg_left one (#A).cast_nonneg]
  calc _ = |J * e * (2 * #A + J * e) * b| := by rw [he]; congr 1; field_simp; ring
    _ ≤ J * (#A * ε) * (3 * #A) * J ^ 2 := by rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg b₀]; gcongr
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left small (sq_nonneg (#A : ℝ)), sq_nonneg (#A : ℝ)]

theorem exists_teeth (hJ : 2 ≤ J) (norm : ‖u‖ ≤ J) (ht : HtLE u.filt 0) (small : 8 * J ^ 3 * ε ≤ 1)
    (spread : Spread ε x₀) (hK : 2 ≤ K * log J)
    (same : ∀ A ⊆ range J, ∀ x ≥ x₀, ∀ x' ≥ x₀, ‖comb P w u J A β x‖ ≤ ‖comb P w u J A β x'‖ + ε)
    (near : ∀ p : ℕ, p.Prime → x₀ ≤ log p → log p ≤ x₀ + 1 → dist (times (p ^ w) u) u ^ 2 + 2 ≤ K * log J) :
    ∃ A ⊆ range J, A.Nonempty ∧
      ∀ x ≥ x₀, HtLE (comb P w u J A β x).filt (exp (β + x) * ((2 * K + 2) * (#A / J) ^ 2)) := by
  have J₁ : (1 : ℝ) ≤ J := by exact_mod_cast one_le_two.trans hJ
  have J₂ := sq_nonneg (J : ℝ)
  have sq := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) norm 2
  have up {A : Finset ℕ} (sub : A ⊆ range J) {x : ℝ} (hx : x₀ ≤ x) :
      J ^ 2 * (weight (teeth J A x) * ‖u‖) ^ 2 ≤ #A ^ 2 * (‖u‖ ^ 2 + 1) := by
    linarith [abs_le.1 (abs_weight_sq_sub_le J₁ small (spread.mono le_rfl hx) sub (sq_nonneg _) sq)]
  have diff {A : Finset ℕ} (sub : A ⊆ range J) {x x' : ℝ} (hx : x₀ ≤ x) (hx' : x₀ ≤ x') :
      J ^ 2 * ‖comb P w u J A β x‖ ^ 2 ≤ J ^ 2 * ‖comb P w u J A β x'‖ ^ 2 + 1 := by
    have b (x : ℝ) := norm_comb_le_four P (J := J) (A := A) (x := x) w u β
    have : (‖comb P w u J A β x‖ - ‖comb P w u J A β x'‖) * (‖comb P w u J A β x‖ + ‖comb P w u J A β x'‖) ≤ ε * (8 * J) :=
      mul_le_mul (by linarith [same A sub x hx x' hx']) (by linarith [b x, b x'])
        (add_nonneg (EuclideanCone.norm_nonneg _) (EuclideanCone.norm_nonneg _)) spread.nonneg
    linarith [mul_le_mul_of_nonneg_left this J₂]
  obtain ⟨A, sub, ne, slow⟩ := exists_slow hJ (fun A => J ^ 2 * ‖comb P w u J A β x₀‖ ^ 2) (a := ‖u‖ ^ 2 + 1)
    (pos_of_mul_pos_left (two_pos.trans_le hK) (log_natCast_nonneg J))
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (norm_comb_le ..) 2) J₂).trans
      (by simpa using up subset_rfl le_rfl)) fun A sub => by
      obtain neg | pos := le_total (‖u‖ ^ 2 + 2 - K * log J) 0
      · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)).trans (by positivity)
      have test : weight (teeth J A x₀) ^ 2 * (‖u‖ ^ 2 + 2 - K * log J) ≤ ‖comb P w u J A β x₀‖ ^ 2 :=
        sub_nonneg.1 <| (sq_nonneg _).trans <|
          dist_smul_pool_sq_le P _ prime_teeth (z := fun p => (times (p ^ w) u).filt) ht fun p hp => by
            obtain ⟨a, b, c⟩ := of_mem_teeth hp
            rw [norm_filt, dist_comm, dist_filt, norm_relabel]
            linarith [near p a b c]
      linarith [abs_le.1 (abs_weight_sq_sub_le J₁ small spread sub pos (by linarith)), mul_le_mul_of_nonneg_left test J₂]
  refine ⟨A, sub, ne, fun x hx => ?_⟩
  let Φ (s : Finset ℕ) := gain P (β + x) s (fun p => (times (p ^ w) u).filt) (comb P w u J A β x).filt
  refine HtLE.mono (h := exp (β + x) * (Φ (teeth J A x) - ‖comb P w u J A β x‖ ^ 2)) (htLE_pool ..)
    (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  have each (i : ℕ) (hi : i ∈ A) : J ^ 2 * ‖comb P w u J (A.erase i) β x₀‖ ^ 2 + 2 * J ^ 2 * Φ (teeth J {i} x) ≤
      J ^ 2 * ‖comb P w u J A β x‖ ^ 2 + ‖u‖ ^ 2 + 2 := by
    have drop := norm_pool_sq_le P (β + x) (s := teeth J {i} x) (s' := teeth J (A.erase i) x) prime_teeth
      (z := fun p => (times (p ^ w) u).filt) (a := ‖u‖) (by simp) <| by
        rw [teeth, singleton_biUnion]
        exact (disjoint_biUnion_right ..).2 fun j hj => disjoint_toothPrimes (ne_of_mem_erase hj).symm
    rw [show teeth J {i} x ∪ teeth J (A.erase i) x = teeth J A x by
      simp only [teeth, singleton_biUnion]; rw [← biUnion_insert (t := fun i => toothPrimes J i x), insert_erase hi]] at drop
    change ‖comb P w u J (A.erase i) β x‖ ^ 2 ≤ ‖comb P w u J A β x‖ ^ 2 - 2 * Φ (teeth J {i} x) + _ at drop
    have one := up (singleton_subset_iff.2 (sub hi)) hx
    rw [card_singleton, Nat.cast_one] at one
    linarith [mul_le_mul_of_nonneg_left drop J₂, diff ((erase_subset i A).trans sub) le_rfl hx]
  have add : ∑ i ∈ A, 2 * J ^ 2 * Φ (teeth J {i} x) = 2 * J ^ 2 * Φ (teeth J A x) := by
    simp only [Φ, gain, sum_teeth, sum_singleton, ← mul_sum]
  have total := sum_le_card_nsmul _ _ _ each
  rw [sum_add_distrib, add, nsmul_eq_mul] at total
  have j : (1 : ℝ) ≤ #A := by exact_mod_cast ne.card_pos
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (diff sub hx le_rfl) (#A).cast_nonneg, diff sub le_rfl hx, le_self_pow₀ j two_ne_zero]

theorem eventually_exists_teeth {ℓ : ℕ} {loss : ∀ k : ℕ, ((ZMod k)ˣ → RealFiltration G.Sub) → ℝ} {C : ℝ} (hC : 21 ≤ C)
    (h : ∀ᶠ l in atTop, HasCombs P ℓ loss C l) (ι : Type) [Fintype ι] (w : ℕ) :
    ∃ H ≥ (0 : ℝ), ∀ᶠ J : ℕ in atTop, ∀ (K T : ℕ) [NeZero K] [NeZero T], Bounds (K * T) J → ‖top ι G K T‖ ≤ J → ∀ β,
      ∃ A ⊆ range J, A.Nonempty ∧
        ∀ x ≥ C * (4 * log J), HtLE (comb P w (top ι G K T) J A β x).filt (exp (β + x) * (H * (#A / J) ^ 2)) := by
  have lim : Tendsto (fun J : ℕ => 4 * log J) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop four_pos
  refine ⟨2 * (8 * Fintype.card ι * w * (4 * C + 1) + 2) + 2, by positivity, ?_⟩
  filter_upwards [lim.eventually h, lim.eventually eventually_spread_exp, lim.eventually_ge_atTop 4, eventually_ge_atTop 8]
    with J combs spread one hJ K T _ _ bounds norm β
  have J₈ : (8 : ℝ) ≤ J := by exact_mod_cast hJ
  have pow : exp (4 * log J) = J ^ 4 := by rw [← exp_log (x := (J : ℝ) ^ 4) (by positivity), log_pow]; rfl
  have le : J ≤ exp (4 * log J) := pow ▸ le_self_pow₀ (by linarith) four_ne_zero
  have far : 21 * (4 * log J) ≤ C * (4 * log J) := by gcongr
  refine exists_teeth (by omega) norm (htLE_of_isMark (isMark_top K T)) ?_ (spread _ far) ?_
    (fun A sub x hx x' hx' => (combs ⟨bounds.mono le, killed_pi _, isMark_top K T, norm.trans le, le, sub⟩ w β).norm_le hx hx')
    fun p hp h₁ h₂ => ?_
  · rw [exp_neg, pow]; field_simp; exact J₈
  · linarith [show 0 ≤ 8 * Fintype.card ι * w * (4 * C + 1) * log J by positivity]
  · grw [dist_times_top_sq_le K T (pow_pos hp.pos w) (((bounds.mono le).coprime hp (by linarith)).pow_left w),
      Nat.cast_pow, log_pow, show log p ≤ (4 * C + 1) * log J by linarith]
    linarith

end FontaineMazurTheory.DeRham.Tate
