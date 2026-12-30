import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.RegularSequences
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.SharpLowerBound

namespace SteinbergRankThree.Picard.Modules.Count

open GaussianFoundations Maass Hulls Hodge Numbers Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} [V.HasWidths] {𝓕 : Family V} {L L' Y : ℕ → Sys Ω} {Q : ℕ → Pair Ω} {d : ℕ} {q : ℝ}
  {W : Fin 3 → ℕ → Sys Ω} {κ : ℕ → ℝ} {N A : ℕ → Ω.Sub Unit}

theorem le_dimOf (t : 𝓕.Tempered κ N A) (y : 𝓕.Mild Y) : 𝓕.shareOf κ N A * 𝓕.dim Y ≤ 𝓕.dimOf κ N A Y := by
  obtain ⟨X, x⟩ := t.exists_packed
  rw [t.dimOf_packed y.over x]
  obtain z | z := t.shareOf_nonneg.eq_or_lt'
  · simp [z]
  have m := t.modest_packed x z
  refine mul_le_mul_of_nonneg_left (𝓕.dim_le fun Λ l => (𝓕.hull_le_mul y.over m.over l).trans ?_) z.le
  rw [mul_comm]; exact (y.out m).finiteDim.hull_le (y.out m).over.sourced l

theorem IsMildOverVariety.exists_tendsto (f : IsMildOverVariety 𝓕 Q) : ∃ σ : ℝ, ∀ Y q, 𝓕.Mild Y → Tendsto (fun n : ℕ => 𝓕.dim (Y ^ n) / n ^ 2) atTop (𝓝 q) →
    Tendsto (fun n : ℕ => 𝓕.dim (whole Q * Y ^ n) / n ^ 2) atTop (𝓝 q) → Tendsto (fun n : ℕ => mass 𝓕 (Q * twist (Y ^ n)) / n ^ 2) atTop (𝓝 (σ * q)) := by
  obtain ⟨x, -, rfl⟩ := exists_pairs Q fun _ => Set.countable_empty
  let σ (N) := 𝓕.shareOf (fun n => exc (x n).source (x n).kernel) N fun n => (x n).kernel
  refine ⟨σ (fun n => (x n).upper) - σ fun n => (x n).lower, fun Y q y a b => ?_⟩
  suffices h : ∀ N, (∀ n, V.const (N n)) → (∀ n, N n ≤ (x n).source) → Tendsto (fun n : ℕ => part 𝓕 x N (Y ^ n) / n ^ 2) atTop (𝓝 (σ N * q)) by
    simpa only [f.mass_twist (y.pow _).over, sub_div, sub_mul] using
      (h _ f.upper.source fun _ => inf_le_left).sub (h _ f.lower.source fun _ => inf_le_left.trans inf_le_left)
  intro N c l
  have t := f.tempered c l
  have s := f.tempered (fun n => (f.over n rfl).source) fun _ => le_rfl
  have r := s.image (f := fun _ => 1) (B := fun n => (x n).kernel ⊔ N n) (fun _ => Class.HasMap.one) (fun n => Class.sup _ (t.kernel n) (V.le (c n)))
    fun _ => by simpa using inf_le_right.trans le_sup_left
  simp only [Lin.Map.image_one] at r
  have e := tendsto_nhds_unique (t.tendsto_shareOf.add r.tendsto_shareOf) <| (tendsto_const_nhds (x := 1)).congr fun n => by
    rw [← add_div, ← excess_sup_eq_add₅, sup_eq_left.2 (l n), div_self (t.pos n).ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (a.const_mul _) (by convert b.sub (a.const_mul (1 - σ N)) using 2; ring) (fun n => ?_) fun n => ?_ <;>
    simp only [← mul_div_assoc, ← sub_div] <;> gcongr ?_ / _
  · exact le_dimOf t (y.pow n)
  rw [← eq_sub_of_add_eq' e]
  have k := s.dimOf_image_add_le (y.pow n) r (f := fun _ => 1) ⟨fun _ => .one, by simp, by simp⟩ ⟨s.source, fun _ => le_rfl⟩ ⟨c, l⟩
    ((Family.Little.const (.of_forall t.pos) le_rfl).mono fun n => by simp [excess_eq_zero₂.2 le_sup_right])
  simp only [Lin.Map.image_one] at k
  linarith [le_dimOf r (y.pow n), f.part_le ⟨s.source, fun _ => le_rfl⟩ (y.pow n)]

theorem region_deep (d : ℕ) : Region {p | Deep d p.1 p.2} where
  succ := by simp [Deep]; intros; constructor <;> linarith
  enter p := (eventually_ge_atTop (d * (p.1 + p.2))).mono fun n l => by simp [Deep]; constructor <;> nlinarith [Nat.zero_le (d * p.1), Nat.zero_le (d * p.2)]

theorem IsList.isCount (h : IsList 𝓕 L L' Q {p | Deep d p.1 p.2} W) (f : IsMildOverVariety 𝓕 Q) (i : 𝓕.Inverse L L')
    (w : ∀ i, 𝓕.Equivalent (W i) (L * L')) (e : 𝓕.Equivalent (whole Q) (L * L')) (vol : ∀ a b : ℕ, 𝓕.dim (L ^ a * L' ^ b) = square q a b)
    (z : ∀ p : ℕ × ℕ, Deep d p.1 p.2 → fwdDiff 1 (fwdDiff 1 (fwdDiff 1 fun p => mass 𝓕 (twisted L L' Q p))) p ≤ 0) :
    IsCount d q fun a b => mass 𝓕 (twisted L L' Q (a, b)) := by
  have r := region_deep d
  have y (a b : ℕ) := (i.mild.pow a).mul (i.symm.mild.pow b)
  obtain ⟨A, B, C, c₁, c₂, c₀, k⟩ := r.quadratic_of_subset r.inner.inner.inner.inner.inner (fun _ m => m.1.1.1.1.1)
    (fun p m a x b s c t => (((h.update i f r (w 0) x).update i f r.inner (i := 1) (w 1) s).update i f r.inner.inner (i := 2) (w 2) t).nonneg i f ![a, b, c]
      (fun j => by fin_cases j <;> exact .refl (y ..).over) m.1.1 (m.1.2 a x) (m.1.2 b s) ((m.2 a x).2 b s))
    fun p m => (z p m).antisymm (h.nonneg i f 1 (by simpa) m (r.succ m) (r.succ m) (r.succ (r.succ m)))
  obtain ⟨σ, s⟩ := f.exists_tendsto
  refine ⟨c₀, c₁, c₂, σ, fun a b m => (k (a, b) m).trans (congrArg _ ?_)⟩
  have t (c : ℕ) : Tendsto (fun n : ℕ => 𝓕.dim ((L * L') ^ c * (L ^ a * L' ^ b) ^ n) / n ^ 2) atTop (𝓝 (square q a b)) := by
    refine ((Continuous.tendsto' (f := fun t : ℝ => square q (c * t + a) (c * t + b)) (by unfold square; fun_prop) 0 _ (by simp)).comp
      tendsto_inv_atTop_nhds_zero_nat).congr' ((eventually_gt_atTop 0).mono fun n p => ?_)
    simp only [mul_pow, ← pow_mul, mul_mul_mul_comm (L ^ c), ← pow_add, vol, Function.comp, square]
    push_cast; field_simp
  refine leading (b := c₁ * a + c₂ * b) (c := c₀) (fun n _ => ?_) (s _ _ (y a b) (by simpa using t 0) ((t 1).congr fun n => ?_))
  · have := k (a * n, b * n) ⟨by nlinarith [m.1], by nlinarith [m.2]⟩
    simp only [twisted, pow_mul, ← mul_pow] at this
    rw [this]; push_cast; ring
  · rw [pow_one, mul_comm, mul_comm (whole Q)]
    exact congrArg (· / _) (iSup_congr fun Λ => (e.hull_eq ((y a b).pow n).modest Λ.cast_nonneg).symm)

end SteinbergRankThree.Picard.Modules.Count
