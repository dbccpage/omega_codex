import Gln.GaussianModel.MaassForms.Adelic.Unipotent
import Gln.GaussianModel.MaassForms.Automorphic.SpectralGap.Kloosterman
import Gln.GaussianModel.MaassForms.Automorphic.SpectralGap.MeanValue

noncomputable section
namespace Maass.Automorphic.Gap
open Adelic Function MeasureTheory Set
open scoped MatrixGroups

def square : Set (ℝ × ℝ) := Ico 0 1 ×ˢ Ico 0 1

theorem hasSum_square {h : ℝ × ℝ → ℂ} (i : Integrable h) :
    HasSum (fun n : ℤ × ℤ => ∫ z in square, h (z + ((n.1 : ℝ), (n.2 : ℝ)))) (∫ z, h z) := by
  have k := hasSum_integral_iUnion (s := fun n : ℤ × ℤ => (fun z : ℝ × ℝ => (⌊z.1⌋, ⌊z.2⌋)) ⁻¹' {n})
    (fun n => (measurableSet_singleton n).preimage (by fun_prop)) (pairwise_disjoint_fiber _) i.integrableOn
  rw [← preimage_iUnion, iUnion_of_singleton, preimage_univ, Measure.restrict_univ] at k
  refine k.congr_fun fun n => ?_
  rw [Measure.volume_eq_prod, ← (measurePreserving_add_right _ ((n.1 : ℝ), (n.2 : ℝ))).setIntegral_preimage_emb (measurableEmbedding_addRight _) h]
  congr 2; ext z; simp [square, Prod.ext_iff]

theorem hasSum_weights {h : ℝ × ℝ → ℂ} (i : Integrable h) {q : ℕ} [NeZero q] (K : ZMod q × ZMod q → ℂ) :
    HasSum (fun n : ℤ × ℤ => K (n.1, n.2) * ∫ z in square, h (z + ((n.1 / q : ℝ), (n.2 / q : ℝ)))) ((∑ p, K p) * ∫ z, h z) := by
  have k (p : ZMod q × ZMod q) :
      HasSum (fun n : ℤ × ℤ => if (↑n.1, ↑n.2) = p then ∫ z in square, h (z + ((n.1 / q : ℝ), (n.2 / q : ℝ))) else 0) (∫ z, h z) := by
    obtain ⟨⟨a, b⟩, rfl⟩ := ZMod.intCast_surjective.prodMap ZMod.intCast_surjective p
    have j : Injective fun n : ℤ × ℤ => (q * n.1 + a, q * n.2 + b) := fun _ _ => by simp [Prod.ext_iff, NeZero.ne q]
    refine (j.hasSum_iff fun n m => ite_eq_right_iff.2 fun e => m.elim ?_).1 ?_
    · obtain ⟨⟨x, e⟩, y, f⟩ : (q : ℤ) ∣ n.1 - a ∧ (q : ℤ) ∣ n.2 - b := by simpa [ZMod.intCast_eq_intCast_iff_dvd_sub] using e.symm
      exact ⟨(x, y), by simp [← e, ← f]⟩
    · rw [Measure.volume_eq_prod] at i ⊢
      rw [← integral_add_right_eq_self h (a / q, b / q)]
      refine (hasSum_square (i.comp_add_right _)).congr_fun fun n => ?_
      simp [add_div, NeZero.ne q, add_assoc, Measure.volume_eq_prod]
  simpa [Finset.sum_mul] using hasSum_sum (s := .univ) fun p _ => (k p).mul_left (K p)

theorem norm_integral_le_of_width {f : ℝ → ℂ} {B L : ℝ} (z : 0 ≤ L) (b : ∀ x, ‖f x‖ ≤ B) (w : ∀ x y, f x ≠ 0 → f y ≠ 0 → |x - y| ≤ L) :
    ‖∫ x, f x‖ ≤ B * L := by
  have k := (Real.volume_le_diam (support f)).trans (Metric.ediam_le_of_forall_dist_le fun x a y b => w x y a b)
  rw [← setIntegral_support]
  exact (norm_setIntegral_le_of_norm_le_const (k.trans_lt ENNReal.ofReal_lt_top) fun x _ => b x).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal z k) ((norm_nonneg _).trans (b 0)))

def slide (M : ℕ) (g : SL(2, ℝ)) (z : ℝ × ℝ) : SL(2, ℝ) := upper (M * z.1) * g * upper (M * z.2)

def horocycleFourierIntegrand (M : ℕ) (φ : SL(2, ℝ) → ℝ) (m k : ℤ) (g : SL(2, ℝ)) (z : ℝ × ℝ) : ℂ := φ (slide M g z) * phase (m * z.1 + k * z.2)

def corner (c : ℕ) [NeZero c] : SL(2, ℝ) := ⟨!![0, -(c : ℝ)⁻¹; c, 0], by simp⟩

def size (r : SL(2, ℝ)) : ℝ := max |r 0 0| |r 1 0|

theorem size_pos (r) : 0 < size r := by
  have := det_entries r
  simp only [size, lt_max_iff, abs_pos]; grind

variable {M : ℕ} [NeZero M] {φ : SL(2, ℝ) → ℝ} {m k : ℤ} {A : Finset (ZMod M)}

theorem integrable_horocycleFourierIntegrand (h : Continuous φ) (s : HasCompactSupport φ) (c) [NeZero c] : Integrable (horocycleFourierIntegrand M φ m k (corner c)) := by
  have l : LeftInverse (fun g : SL(2, ℝ) => (g 0 0 / c / M, g 1 1 / c / M)) (slide M (corner c)) := fun z => by
    simp only [slide, Matrix.SpecialLinearGroup.coe_mul]; simp [corner, NeZero.ne]
  have e := l.isClosedEmbedding (by fun_prop) (by unfold slide; fun_prop)
  exact Continuous.integrable_of_hasCompactSupport (by unfold horocycleFourierIntegrand slide; fun_prop)
    ((s.comp_isClosedEmbedding e).comp_left Complex.ofReal_zero).mul_right

def bigCell (A : Finset (ZMod M)) : Set SL(2, ℤ) := {δ | 0 < δ 1 0 ∧ ↑M ∣ δ 0 1 ∧ ↑M ∣ δ 1 0 ∧ ↑(δ 0 0) ∈ A}

theorem hasSum_corner (h : Continuous φ) (s : HasCompactSupport φ) {c} [NeZero c] (d : M ∣ c) (π : ZMod (c * M) →+* ZMod M) :
    HasSum (fun δ : {δ : bigCell A // (δ.1 1 0).toNat = c} => ∫ z in square, horocycleFourierIntegrand M φ m k δ.1.1 z)
      (kloostermanSum {x : (ZMod (c * M))ˣ | π x ∈ A} (-m) (-k : ℤ) * ∫ z, horocycleFourierIntegrand M φ m k (corner c) z) := by
  let K (p : ZMod (c * M) × ZMod (c * M)) : ℂ := if p.1 * p.2 = 1 ∧ π p.1 ∈ A then ZMod.stdAddChar (-m * p.1 + -k * p.2 : ZMod (c * M)) else 0
  have e : kloostermanSum {x : (ZMod (c * M))ˣ | π x ∈ A} (-m) (-k : ℤ) = ∑ p, K p := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => (x.1, x⁻¹.1)) (by simp) (fun _ _ _ _ e => Units.ext (congrArg Prod.fst e)) (fun p l => ?_) (by simp)
    rw [Finset.mem_filter_univ] at l
    exact ⟨.mkOfMulEqOne _ _ l.1, by simpa using l.2, rfl⟩
  have t (δ : {δ : bigCell A // (δ.1 1 0).toNat = c}) : δ.1.1 1 0 = c := by have := δ.2; have := δ.1.2.1; omega
  have j : Injective fun δ : {δ : bigCell A // (δ.1 1 0).toNat = c} => (δ.1.1 0 0, δ.1.1 1 1) := fun a b e => by
    simp only [Prod.mk.injEq] at e
    have f : a.1.1 0 1 = b.1.1 0 1 := by simpa [e, t, NeZero.ne] using (det_entries a.1.1).trans (det_entries b.1.1).symm
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, f, t]
  rw [e]
  refine ((j.hasSum_iff ?_).2 (hasSum_weights (integrable_horocycleFourierIntegrand h s c) K)).congr_fun fun δ => ?_
  · refine fun (a, b) n => mul_eq_zero_of_left (ite_eq_right_iff.2 fun l => n.elim ?_) _
    obtain ⟨x, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (a * b) (c * M)).1 (by simpa using l.1.symm)
    push_cast at e
    exact ⟨⟨⟨⟨!![a, M * x; c, b], by simp; linarith⟩, by simp [NeZero.pos], by simp, Int.ofNat_dvd.2 d, by simpa using l.2⟩, by simp⟩, rfl⟩
  · specialize t δ
    obtain ⟨⟨δ, _, ⟨x, b⟩, _, a⟩, _⟩ := δ
    have f := det_entries δ
    dsimp only [comp_apply] at t ⊢
    rw [t, b] at f
    have u : (δ 0 0 * δ 1 1 : ZMod (c * M)) = 1 := by
      simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub (δ 0 0 * δ 1 1) 1 (c * M)).2 ⟨-x, by push_cast; linarith⟩
    have v : K (δ 0 0, δ 1 1) = phase ((-m * δ 0 0 + -k * δ 1 1) / (c * M)) := by
      have := ZMod.stdAddChar_coe (N := c * M) (-m * δ 0 0 + -k * δ 1 1)
      push_cast at this
      simp only [K, u, map_intCast, a, and_self, ite_true, this, phase]; congr 1; push_cast; ring
    have := NeZero.ne (c : ℝ); have := NeZero.ne (M : ℝ)
    rw [v, ← integral_const_mul]; congr 1; ext z
    rw [horocycleFourierIntegrand, horocycleFourierIntegrand, mul_left_comm, ← phase_add]; congr 2
    · congr 1; ext i j
      rify at f
      simp only [slide, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [corner, t, b] <;> field_simp <;> linarith
    · simp; ring

section
variable {B R : ℝ} (o : 0 ≤ R) (b : ∀ g, ‖φ g‖ ≤ B) (w : ∀ g, φ g ≠ 0 → ∀ i j, |g i j| ≤ R) {r : SL(2, ℝ)} {c : ℕ} [NeZero c]

theorem abs_det_le {a b c d : ℝ} (p : |a| ≤ R) (q : |b| ≤ B) (r : |c| ≤ R) (s : |d| ≤ B) : |a * b - c * d| ≤ 2 * R * B :=
  (norm_sub_le_of_le (norm_mul_le_of_le (a₁ := a) p q) (norm_mul_le_of_le r s)).trans_eq (by ring)

omit [NeZero M] in
theorem slide_apply (z i) : (r * slide M (corner c) z) i 0 = c * (r i 0 * M * z.1 + r i 1) ∧
    (r * slide M (corner c) z) i 1 = c * (r i 0 * M * z.1 + r i 1) * M * z.2 - r i 0 / c := by
  simp only [slide, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  constructor <;> simp [corner] <;> ring

include w

omit [NeZero M] in
theorem corner_le {z} (h : φ (r * slide M (corner c) z) ≠ 0) : c ≤ 2 * R * size r := by
  refine le_trans ?_ (le_of_abs_le (abs_det_le (w _ h 1 0) (le_max_left _ _) (w _ h 0 0) (le_max_right _ _)))
  simp only [slide_apply]; linear_combination -c * det_entries r

include o b

theorem norm_integral_poincareTerm_corner_le : ‖∫ z, horocycleFourierIntegrand M (φ <| r * ·) m k (corner c) z‖ ≤ B * (2 * R * R / M) * (2 * R / (c * M * size r)) := by
  have p := size_pos r; have := NeZero.pos M; have := NeZero.pos c; have := (norm_nonneg _).trans (b 1)
  by_cases i : Integrable (horocycleFourierIntegrand M (φ <| r * ·) m k (corner c))
  swap; · rw [integral_undef i, norm_zero]; positivity
  have n {z} (h : horocycleFourierIntegrand M (φ <| r * ·) m k (corner c) z ≠ 0) := w _ (Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul h))
  rw [Measure.volume_eq_prod, integral_prod _ i]
  refine norm_integral_le_of_width (by positivity) (fun x => norm_integral_le_of_width (by positivity)
    (fun y => by simpa [horocycleFourierIntegrand] using b _) fun y y' e f => ?_) fun x x' e f => ?_
  · rw [le_div_iff₀ (by positivity), ← Nat.abs_cast M, ← abs_mul]
    refine le_of_eq_of_le (congrArg _ ?_) (abs_det_le (n e 1 1) (n f 0 1) (n e 0 1) (n f 1 1) |>.trans_eq' (abs_sub_comm _ _))
    simp only [slide_apply]; field_simp; linear_combination -(y - y') * M * c ^ 2 * det_entries r
  · obtain ⟨y, e⟩ := exists_ne_zero_of_integral_ne_zero e
    obtain ⟨y', f⟩ := exists_ne_zero_of_integral_ne_zero f
    obtain ⟨i, s⟩ : ∃ i, size r = |r i 0| := Fin.exists_fin_two.2 (max_choice _ _)
    rw [le_div_iff₀ (by positivity), s, ← Nat.abs_cast M, ← Nat.abs_cast c, two_mul]
    refine le_of_eq_of_le ?_ ((abs_sub _ _).trans (add_le_add (n e i 0) (n f i 0)))
    simp only [slide_apply, ← abs_mul]; congr 1; ring

end

theorem exists_entry_le (s : HasCompactSupport φ) : ∃ R > 0, ∀ g, φ g ≠ 0 → ∀ i j, |g i j| ≤ R := by
  obtain ⟨R, p, b⟩ := (s.image (f := fun (g : SL(2, ℝ)) i j => g i j) (by fun_prop)).isBounded.exists_pos_norm_le
  exact ⟨R, p, fun g h => by simpa [pi_norm_le_iff_of_nonneg p.le] using b _ ⟨g, subset_tsupport _ h, rfl⟩⟩

theorem norm_sum_poincareTerm_le_rpow_size (h : Continuous φ) (s : HasCompactSupport φ) (M) [NeZero M] (n : k ≠ 0) : ∃ C, ∀ r (A : Finset (ZMod M)) m,
    ‖∑' δ : bigCell A, ∫ z in square, horocycleFourierIntegrand M (φ <| r * ·) m k δ.1 z‖ ≤ C * size r ^ (-1 / 20 : ℝ) := by
  obtain ⟨B, b⟩ := s.exists_bound_of_continuous h
  obtain ⟨R, o, w⟩ := exists_entry_le s
  obtain ⟨C, _, l⟩ := kloostermanSum_le M (neg_ne_zero.2 n)
  have := (norm_nonneg _).trans (b 1)
  let D := C * (M : ℝ) ^ (9 / 10 : ℝ) * (B * (2 * R * R / M) * (2 * R / M)) * (2 * R) ^ (19 / 20 : ℝ)
  refine ⟨(∑' c : ℕ, (c : ℝ) ^ (-21 / 20 : ℝ)) * D, fun r A m => ?_⟩
  have p := size_pos r
  by_cases u : Summable fun δ : bigCell A => ∫ z in square, horocycleFourierIntegrand M (φ <| r * ·) m k δ.1 z
  swap; · rw [tsum_eq_zero_of_not_summable u, norm_zero]; positivity
  refine (u.hasSum.tsum_fiberwise fun δ => (δ.1 1 0).toNat).norm_le_of_bounded
    (((Real.summable_nat_rpow.2 (by norm_num)).hasSum.mul_right _).mul_right _) fun c => ?_
  obtain e | ⟨δ, e : _ = c⟩ := eq_empty_or_nonempty ((fun δ : bigCell A => (δ.1 1 0).toNat) ⁻¹' {c})
  · rw [e, tsum_empty, norm_zero]; positivity
  obtain ⟨z, e⟩ : 0 < c ∧ δ.1 1 0 = c := by have := δ.2.1; beta_reduce at e; omega
  have := NeZero.of_pos z
  refine (congrArg norm (hasSum_corner (φ := (φ <| r * ·)) (by fun_prop) (s.comp_homeomorph (.mulLeft r))
    (Int.ofNat_dvd.1 (e ▸ δ.2.2.2.1)) (ZMod.castHom (dvd_mul_left _ _) _)).tsum_eq).trans_le ?_
  by_cases t : c ≤ 2 * R * size r
  swap; · simp only [horocycleFourierIntegrand, not_not.1 (mt (corner_le w) t)]; simp; positivity
  grw [norm_mul, l, norm_integral_poincareTerm_corner_le o.le b w]
  trans (c : ℝ) ^ (-21 / 20 : ℝ) * (C * (M : ℝ) ^ (9 / 10 : ℝ) * (B * (2 * R * R / M) * (2 * R / M))) * (c : ℝ) ^ (19 / 20 : ℝ) / size r
  · rw [Nat.cast_mul, Real.mul_rpow c.cast_nonneg M.cast_nonneg]
    generalize (M : ℝ) ^ (9 / 10 : ℝ) = N
    rw [show (9 / 10 : ℝ) = -21 / 20 + 19 / 20 + 1 by norm_num, Real.rpow_add_one (by positivity), Real.rpow_add (by positivity)]
    apply le_of_eq; field_simp
  · grw [Real.rpow_le_rpow (z := 19 / 20) c.cast_nonneg t (by norm_num)]
    rw [Real.mul_rpow (by positivity) p.le, show (-1 / 20 : ℝ) = 19 / 20 - 1 by norm_num, Real.rpow_sub_one p.ne']
    apply le_of_eq; simp only [D]; ring

end Maass.Automorphic.Gap
