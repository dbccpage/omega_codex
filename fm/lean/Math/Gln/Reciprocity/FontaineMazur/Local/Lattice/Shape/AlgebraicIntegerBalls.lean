import Gln.Reciprocity.FontaineMazur.Local.Lattice.DigitReadings
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.RealDigits
import Gln.Reciprocity.FontaineMazur.Boxes.Digits.Levels

noncomputable section

open Real NumberField FontaineMazurTheory.Fine FontaineMazurTheory.Boxes
open scoped NNReal

namespace FontaineMazurTheory.Local.Lattice

variable (B : Base)

def intBall (r : InfinitePlace B.E → ℝ) : Set (𝓞 B.E) := {a | ∀ w, ‖B.emb a w‖ ≤ exp (r w)}

theorem mult_eq_two (w : InfinitePlace B.E) : w.mult = 2 := IsTotallyComplex.mult_eq w

theorem sum_log_radix : ∑ w, 2 * log ‖B.radix w‖ = B.unit := by
  have h := congrArg log (InfinitePlace.prod_eq_abs_norm (B.ϖ : B.E))
  have card := B.card_quotient_pow 1
  rw [pow_one, pow_one, Ideal.absNorm_span_singleton] at card
  rw [log_prod fun w _ => pow_ne_zero _ (two_pos.trans_le (B.two_le w)).ne', ← Algebra.coe_norm_int] at h
  rw [Base.unit, card]
  simpa [← B.emb_ϖ, -Base.emb_ϖ, B.norm_emb_apply] using h

open mixedEmbedding in
theorem exists_short : ∃ C : ℝ, ∀ r : InfinitePlace B.E → ℝ, 0 ≤ ∑ w, 2 * r w →
    ∃ t : 𝓞 B.E, t ≠ 0 ∧ ∀ w, ‖B.emb t w‖ ≤ exp (r w + C) := by
  classical
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (minkowskiBound_lt_top B.E 1).ne
  refine ⟨n, fun r hr => ?_⟩
  obtain ⟨t, ne, lt⟩ := exists_ne_zero_mem_ringOfIntegers_lt B.E (f := fun w => (exp (r w + n)).toNNReal) <| hn.trans_le <| by
    rw [convexBodyLT_volume]
    norm_cast
    refine le_mul_of_one_le_of_le (one_le_convexBodyLTFactor _) (NNReal.coe_le_coe.1 ?_)
    simp only [NNReal.coe_prod, NNReal.coe_pow, coe_toNNReal _ (exp_pos _).le, mult_eq_two, ← exp_nat_mul, ← exp_sum,
      NNReal.coe_natCast, Nat.cast_ofNat, mul_add, Finset.sum_add_distrib]
    have := Finset.single_le_sum (f := fun _ : InfinitePlace B.E => 2 * (n : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ (Classical.arbitrary _))
    exact le_trans (by linarith [n.cast_nonneg (α := ℝ)]) (add_one_le_exp _)
  exact ⟨t, ne, fun w => by rw [B.norm_emb_apply]; exact (lt w).le.trans (coe_toNNReal _ (exp_pos _).le).le⟩

variable {B} {I : Type} {S : Scale I} {Ω Ω' α : I → Type} {r r' : I → InfinitePlace B.E → ℝ} {f g : ∀ i, Ω i → B.Space}
  {a : ∀ i, Ω i → 𝓞 B.E}

theorem exists_fewValues_section {c : ∀ i, Ω i → α i} (h : S.HasSmallRange c) : ∃ s : ∀ i, Ω i → Ω i, S.HasSmallRange s ∧ ∀ i x, c i (s i x) = c i x :=
  ⟨fun i x => Set.rangeSplitting (c i) ⟨_, x, rfl⟩, h.of_factors fun _ _ _ e => congrArg _ (Subtype.ext e),
    fun _ _ => Set.apply_rangeSplitting ..⟩

variable (S) in
def Sized (r : I → InfinitePlace B.E → ℝ) (f : ∀ i, Ω i → B.Space) : Prop :=
  ∃ c, Mild S c ∧ ∀ i x w, ‖f i x w‖ ≤ c i * exp (r i w)

theorem sized_of_le (le : ∀ i x w, ‖f i x w‖ ≤ exp (r i w)) : Sized S r f := ⟨_, mild_const 1, by simpa using le⟩

theorem Sized.exists_small : Sized S r f → ∃ e, S.Small e ∧ (∀ i, 0 ≤ e i) ∧ ∀ i x w, ‖f i x w‖ ≤ exp (e i + r i w)
  | ⟨_, ⟨_, h, le⟩, k⟩ => by
    obtain ⟨e, he, pos, le'⟩ := h.exists_nonneg
    exact ⟨e, he, pos, fun i x w => by grw [k, le, le', exp_add]⟩

theorem sized_of_small {e : I → ℝ} (h : S.Small e) (le : ∀ i x w, ‖f i x w‖ ≤ exp (e i + r i w)) : Sized S r f :=
  ⟨_, mild_exp h, by simpa [exp_add] using le⟩

theorem Sized.of_eq (h : Sized S r f) (e : ∀ i x, f i x = g i x) : Sized S r g := funext₂ e ▸ h

theorem Sized.comp : Sized S r f → ∀ u : ∀ i, Ω' i → Ω i, Sized S r fun i x => f i (u i x)
  | ⟨c, h, le⟩, _ => ⟨c, h, fun _ _ => le _ _⟩

theorem Sized.mono (h : Sized S r f) (le : ∀ i w, r i w ≤ r' i w) : Sized S r' f :=
  let ⟨_, he, _, k⟩ := h.exists_small; sized_of_small he fun i x w => by grw [k, le]

theorem Sized.sub : Sized S r f → Sized S r g → Sized S r fun i x => f i x - g i x
  | ⟨_, h, le⟩, ⟨_, k, le'⟩ => ⟨_, h.add k, fun i x w => by rw [add_mul]; exact norm_sub_le_of_le (le ..) (le' ..)⟩

theorem Sized.mul (h : Sized S r f) (k : Sized S r' g) : Sized S (fun i w => r i w + r' i w) fun i x => f i x * g i x := by
  obtain ⟨e, he, -, h⟩ := h.exists_small
  obtain ⟨e', he', -, k⟩ := k.exists_small
  exact sized_of_small (he.add he') fun i x w => by rw [add_add_add_comm, exp_add]; exact norm_mul_le_of_le (h ..) (k ..)

theorem sized_sub_floor (f : ∀ i, Ω i → B.Space) : Sized S 0 fun i x => f i x - B.emb (B.floor (f i x)) :=
  let ⟨C, h, _⟩ := B.exists_cell_bound
  ⟨_, mild_const C, fun i x w => by simpa using (norm_le_pi_norm _ w).trans (h (f i x))⟩

theorem exists_sized (h : S.Small fun i => -∑ w, 2 * r i w) :
    ∃ t : I → 𝓞 B.E, (∀ i, t i ≠ 0) ∧ Sized S r fun i (_ : Ω i) => B.emb (t i) := by
  obtain ⟨C, hC⟩ := exists_short B
  obtain ⟨e, he, pos, le⟩ := h.exists_nonneg
  choose t ne ht using fun i => hC (fun w => r i w + e i) <| by
    have := Finset.single_le_sum (f := fun _ : InfinitePlace B.E => 2 * e i) (fun _ _ => by linarith [pos i]) (Finset.mem_univ (Classical.arbitrary _))
    simp only [mul_add, Finset.sum_add_distrib]
    linarith [le i, pos i]
  exact ⟨t, ne, sized_of_small (he.add (S.small_const C)) fun i _ w => (ht i w).trans_eq (by ring_nf)⟩

theorem Sized.few (h : Sized S r fun i x => B.emb (a i x)) (small : S.Small fun i => ∑ w, 2 * r i w) : S.HasSmallRange a := by
  obtain ⟨t, ne, ht⟩ := exists_sized (S := S) (Ω := Ω) (r := fun i w => -r i w) (by simpa using small)
  obtain ⟨e, he, pos, le⟩ := (h.mul ht).exists_small
  have box i := B.finite_box (R := fun _ => exp (e i)) fun _ => one_le_exp (pos i)
  have : S.HasSmallRange fun i x => a i x * t i := Scale.fewValues_of_mem_finite (fun i => (box i).1)
    ((Scale.small_sum (s := Finset.univ (α := InfinitePlace B.E)) fun _ _ => ((S.small_const (log 7)).add he).const_mul 2).mono
      fun i => (box i).2.trans_eq (by rw [log_mul (by norm_num) (exp_ne_zero _), log_exp])) fun i x w => by simpa using le i x w
  exact this.of_factors fun i _ _ => mul_right_cancel₀ (ne i)

theorem exists_sized_sub (h : S.Small fun i => -∑ w, 2 * r i w) (f : ∀ i, Ω i → B.Space) :
    ∃ a : ∀ i, Ω i → 𝓞 B.E, Sized S r fun i x => f i x - B.emb (a i x) := by
  obtain ⟨t, ne, ht⟩ := exists_sized (Ω := Ω) h
  refine ⟨fun i x => t i * B.floor (f i x / B.emb (t i)),
    ((ht.mul (sized_sub_floor fun i x => f i x / B.emb (t i))).mono (by simp)).of_eq fun i x => funext fun w => ?_⟩
  have : B.emb (t i) w ≠ 0 := by simpa [B.emb_apply] using ne i
  simp [mul_sub, mul_div_cancel₀ _ this]

theorem Sized.exists_hasSmallRange_sub_mem_intBall (h : Sized S r fun i x => B.emb (a i x)) :
    ∃ s : ∀ i, Ω i → Ω i, S.HasSmallRange s ∧ ∀ i x, a i x - a i (s i x) ∈ intBall B (r i) := by
  obtain ⟨C, hC, -⟩ := B.exists_cell_bound
  have pos : 0 < 2 * C + 1 := by linarith [(norm_nonneg _).trans (hC 0)]
  obtain ⟨u, hu⟩ : ∃ u : I → B.Space, ∀ i w, ‖u i w‖ = (2 * C + 1) * exp (-r i w) :=
    ⟨fun i w => ((2 * C + 1) * exp (-r i w) : ℝ), fun i w => Complex.norm_of_nonneg (by positivity)⟩
  have k : Sized S 0 fun i x => B.emb (a i x) * u i :=
    (h.mul (r' := fun i w => -r i w) (g := fun i _ => u i) ⟨_, mild_const _, fun i _ w => (hu i w).le⟩).mono (by simp)
  obtain ⟨s, few, hs⟩ := exists_fewValues_section (((k.sub (sized_sub_floor _)).of_eq fun _ _ => sub_sub_cancel ..).few (by simpa using S.small_const 0))
  refine ⟨s, few, fun i x w => ?_⟩
  have le := (norm_le_pi_norm _ w).trans (norm_sub_le_of_le (hC (B.emb (a i x) * u i)) (hC (B.emb (a i (s i x)) * u i)))
  rw [hs, sub_sub_sub_cancel_right, ← sub_mul, ← map_sub, Pi.mul_apply, norm_mul, hu, exp_neg, ← mul_assoc, mul_inv_le_iff₀ (exp_pos _)] at le
  exact le_of_mul_le_mul_right (by nlinarith [exp_pos (r i w)]) pos

theorem Sized.within (h : Sized S r fun i x => B.emb (a i x)) : S.Within a fun i => intBall B (r i) :=
  let ⟨_, few, mem⟩ := h.exists_hasSmallRange_sub_mem_intBall; ⟨_, ⟨(few.map a).of_eq fun _ _ => (sub_sub_cancel ..).symm⟩, mem⟩

theorem isApprox_intBall : S.IsApprox fun i => intBall B (r i) :=
  ⟨fun _ => ⟨0, fun _ => by simp [(exp_pos _).le]⟩, Sized.within <|
    ((sized_of_le fun i (x : intBall B (r i) × intBall B (r i)) => x.1.2).sub (sized_of_le fun _ x => x.2.2)).of_eq (by simp)⟩

theorem norm_radix_pow (m : ℕ) (w) : ‖(B.radix ^ m) w‖ = exp (m * log ‖B.radix w‖) := by
  rw [exp_nat_mul, exp_log (by simp)]; simp

theorem sum_sub_radix (r : InfinitePlace B.E → ℝ) (m : ℕ) : ∑ w, 2 * (r w - m * log ‖B.radix w‖) = ∑ w, 2 * r w - m * B.unit := by
  rw [← sum_log_radix, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {m : I → ℕ}

theorem Sized.fewValues_of_dvd (h : Sized S r fun i x => B.emb (a i x)) (dvd : ∀ i x, B.ϖ ^ m i ∣ a i x)
    (small : S.Small fun i => ∑ w, 2 * r i w - m i * B.unit) : S.HasSmallRange a := by
  choose b hb using dvd
  obtain ⟨c, hc, le⟩ := h
  have : Sized S (fun i w => r i w - m i * log ‖B.radix w‖) fun i x => B.emb (b i x) := ⟨c, hc, fun i x w => by
    rw [exp_sub, ← mul_div_assoc, le_div_iff₀' (exp_pos _), ← norm_radix_pow]
    simpa [hb] using le i x w⟩
  exact (this.few (by simpa only [sum_sub_radix] using small)).of_factors fun i x y e => by rw [hb, hb, e]

theorem exists_congruent_sized (small : S.Small fun i => m i * B.unit - ∑ w, 2 * r i w) (a : ∀ i, Ω i → 𝓞 B.E) (f : ∀ i, Ω i → B.Space) :
    ∃ b : ∀ i, Ω i → 𝓞 B.E, (∀ i x, B.ϖ ^ m i ∣ a i x - b i x) ∧ Sized S r fun i x => f i x - B.emb (b i x) := by
  obtain ⟨b, hb⟩ := exists_sized_sub (S := S) (r := fun i w => r i w - m i * log ‖B.radix w‖)
    (by simpa only [sum_sub_radix, neg_sub] using small) fun i x => (f i x - B.emb (a i x)) / B.radix ^ m i
  refine ⟨fun i x => a i x + B.ϖ ^ m i * b i x, by simp,
    (((sized_of_le fun i (_ : Ω i) w => (norm_radix_pow (m i) w).le).mul hb).mono (by simp)).of_eq fun i x => ?_⟩
  rw [mul_sub, B.radix_pow_mul_div_self]; simp [sub_sub]

end FontaineMazurTheory.Local.Lattice
