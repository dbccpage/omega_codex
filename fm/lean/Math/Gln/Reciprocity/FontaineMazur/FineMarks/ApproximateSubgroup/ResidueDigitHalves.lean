import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.FloorMultiplication

noncomputable section

open Function Real NumberField FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Fine

variable {I : Type*} {S : Scale I} (B : Base)

abbrev lowHalf (k : ℕ) : B.Digits k → B.Digits (2 * k) := B.mul 1 k (2 * k)

abbrev topHalf (k : ℕ) : B.Digits (2 * k) → B.Digits k := B.mul (B.radix ^ k / B.radix ^ (2 * k)) (2 * k) k

theorem shift_lowHalf {k : ℕ} (z : B.Digits k) : B.shift (2 * k) k (lowHalf B k z) = z := by
  rw [lowHalf, B.shift_mul_of_le _ (by omega), B.one_mul_digits]

theorem radix_div_mul (k : ℕ) : B.radix ^ k / B.radix ^ (2 * k) * B.radix ^ k = 1 := by
  ext w; simp [two_mul, pow_add]

theorem topHalf_shift {k : ℕ} (z : B.Digits k) : topHalf B k (B.shift k (2 * k) z) = z := by
  rw [topHalf, B.mul_shift_of_le _ (by omega), show 2 * k - k = k by omega, radix_div_mul, B.one_mul_digits]

namespace Scale

variable (S) (k : I → ℕ)

theorem isAlmostHom_lowHalf : S.IsAlmostHom fun i => lowHalf B (k i) := isAlmostHom_mul ..

theorem isAlmostHom_topHalf : S.IsAlmostHom fun i => topHalf B (k i) := isAlmostHom_mul ..

theorem fewValues_topHalf_lowHalf : S.HasSmallRange fun i z => topHalf B (k i) (lowHalf B (k i) z) :=
  (close_mul_mul (k := k) (fun _ z => z) (fun _ => mul_one _) (.inl (mild_radix_div fun _ => by omega))
    (.inr fun i => ⟨1, by simp⟩)).fewValues_of_close (((mild_const 1).of_eq fun i => (radix_div_mul B (k i)).symm).hasSmallRange_mul _ k)

variable {S B} {c ω : I → B.Space}

theorem Mild.close_lowHalf (h : S.Mild c) : S.Close (fun i z => lowHalf B (k i) (B.mul (c i) (k i) (k i) z))
    fun i z => B.mul (c i) (2 * k i) (2 * k i) (lowHalf B (k i) z) :=
  ((mild_const 1).close_mul_mul (fun _ z => z) h).trans <| by
    simpa using (h.close_mul_mul (k := k) (m := fun i => 2 * k i) (n := fun i => 2 * k i) (fun _ z => z) (mild_const 1)
      fun _ => by omega).symm

theorem Mild.close_topHalf (h : S.Mild c) : S.Close (fun i z => topHalf B (k i) (B.mul (c i) (2 * k i) (2 * k i) z))
    fun i z => B.mul (c i) (k i) (k i) (topHalf B (k i) z) :=
  ((mild_radix_div fun _ => by omega).close_mul_mul (fun _ z => z) h).trans
    (Scale.close_mul_mul (fun _ z => z) (fun _ => mul_comm ..) (.inl h)
      (.inl (by simpa using mild_radix_div (S := S) (B := B) (m := k) fun _ => le_rfl))).symm

theorem close_mul_fraction {x : I → B.Adic} {a : I → 𝓞 B.E} {d : I → ℕ} (ha : S.Mild fun i => B.emb (a i))
    (hd : S.Small fun i => log (d i)) (h : ∀ i, 0 < d i ∧ algebraMap _ _ (a i) = d i * x i ∧ d i * c i = ω i * B.emb (a i)) :
    S.Close (fun i z => B.mul (ω i) (k i) (k i) (x i • z)) fun i => B.mul (c i) (k i) (k i) := by
  have mild : S.Mild fun i => B.emb (d i) := hd.mild fun i => by simpa using Nat.norm_cast_le (α := B.Space) (d i)
  obtain ⟨y, close⟩ : ∃ y : ∀ i, B.Digits (k i) → B.Digits (k i),
      S.Close (fun i z => algebraMap (𝓞 B.E) B.Adic (d i) • y i z) fun _ z => z :=
    ⟨_, (mild.close_smul_mul (fun _ z => z) (fun i => (d i)⁻¹) k).trans (close_of_eq fun i z => by
      rw [show B.emb (d i) * (d i : B.Space)⁻¹ = 1 by ext; simp [(h i).1.ne'], B.one_mul_digits])⟩
  refine (((isAlmostHom_mul ω k k).comp (isAlmostHom_of_add fun i => smul_add (x i))).close close).symm.trans
    (.trans ?_ ((mild.close_mul_smul y c k).symm.trans ((isAlmostHom_mul c k k).close close)))
  exact (ha.close_mul_smul y ω k).of_sub fun i z => by
    rw [(h i).2.1, ← (h i).2.2, map_natCast, map_natCast, smul_smul, mul_comm (x i), mul_comm (c i)]

end Scale

end FontaineMazurTheory.Fine
