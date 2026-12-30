import Gln.GaussianModel.Foundations.Integers.Rigidity.PrimesPreserved

noncomputable section
namespace GaussianFoundations.Integers.Rigid
open Filter Topology GaussianFoundations.Flow Places MeasureTheory Orbits
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {b : Curve L .line} {c : Curve L Z}

def drops (v : c.Periodic) (X Y : L.Sub Unit) (δ : ℝ) : Set Z :=
  domain v.period ∩ {z | dist (val v.place (c.tr z X)) (val v.place (c.tr z Y)) + δ ≤ dist X Y}

def RarelyDrops (c : Curve L Z) (X Y : L.Sub Unit) : Prop := ∀ δ > 0, ∀ᶠ C in atTop, ∀ s ≥ C, ∀ s' ≥ C,
  ∀ {α : Type} (v : α → c.Periodic), (Pairwise fun i j => ¬v i ≈ v j) →
    ∑' i, volume (drops (v i) (c.tr (Z.real s) X) (c.tr (Z.real s') Y) δ) ≤ .ofReal (C * (Real.exp s + Real.exp s'))

private theorem not_forall_le_tsum_of_tsum_le_exp {S : Set Nat.Primes} (s : S ∈ cofinite) {m : S → ℤ → ℝ≥0∞} {r C : ℝ} {V : ℝ≥0∞} (pos : 0 < r) (ne : V ≠ 0)
    (few : ∀ n : ℤ, ∑' p, m p n ≤ .ofReal (C * Real.exp |n * r|)) : ¬∀ p : S, V ≤ ∑' n : {n : ℤ | |n * r| ≤ Real.log p.1 / 2 + r}, m p n := by
  intro many
  let w (n : ℤ) := ENNReal.ofReal (Real.exp (2 * r - 2 * |n * r|))
  have l (p : S) : .ofReal (1 / p.1) * V ≤ ∑' n, w n * m p n := by
    grw [many p, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_comp_le_tsum_of_injective (β := ℤ) Subtype.val_injective]
    refine ENNReal.tsum_le_tsum fun n => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    refine Real.le_exp_of_log_le ?_
    rw [one_div, Real.log_inv]; linarith [n.2.out]
  have g : Summable fun n : ℤ => Real.exp (-|n * r|) := by
    apply Summable.of_nat_of_neg <;> simpa [abs_of_pos pos] using Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 pos)
  have : (∑' p : S, .ofReal (1 / p.1)) * V < ∞ := by
    grw [← ENNReal.tsum_mul_right, ENNReal.tsum_le_tsum l, ENNReal.tsum_comm]
    refine (ENNReal.tsum_le_tsum fun n => ?_).trans_lt (g.mul_left (C * Real.exp (2 * r))).tsum_ofReal_lt_top
    grw [ENNReal.tsum_mul_left, few, ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf; rfl
  have := ENNReal.summable_toReal (ENNReal.lt_top_of_mul_ne_top_left this.ne ne).ne
  exact Nat.Primes.not_summable_one_div (summable_subtype_and_compl (s := S) |>.1 ⟨by simpa using this, (mem_cofinite.1 s).summable fun p => 1 / (p : ℝ)⟩)

theorem Embedding.exists_translation [MovingDivisors b] [PurePlaces b] [Fibres b] (τ i : Embedding b c) (P : PrimePoints b) (V : PrimePlaces τ i)
    (incl : ∀ z, i.Respects z (Z.pos z)) (few : ∀ u, RarelyDrops c (τ (b.A u)) (i (b.A u))) : ∃ s, ∀ t, τ (b.A t) = i (b.A (t * s)) := by
  by_contra no
  obtain ⟨U, δ, d, iso⟩ := isolated b c one_pos
  have far ξ : ∃ u ∈ U, δ < dist (τ (b.A u)) (c.tr (Z.real ξ) (i (b.A u))) := by
    by_contra! h
    obtain ⟨s, -, e⟩ := iso (i.tr (Z.real ξ)) τ (by simpa [dist_comm] using h)
    exact no ⟨s * line.real ξ, by simp [e, incl _ _, mul_assoc]⟩
  choose u mem far using far
  obtain ⟨r, pos, slow⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (U.eventually_all.2 fun u _ =>
    Metric.tendsto_nhds.1 (((c.continuous_tr (i (b.A u))).comp Z.continuous_real).tendsto 0) _ (half_pos d))
  obtain ⟨C, C₀, few⟩ := ((eventually_ge_atTop 0).and (U.eventually_all.2 fun u _ => few u _ (half_pos d))).exists
  obtain ⟨S, large, h⟩ := ((τ.exists_angle P V).and ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite))).eventually_ge_atTop (2 * (C + r + 2)))).exists_mem
  choose v len angle using fun p : S => (h p p.2).1
  have ne : Pairwise fun p q => ¬v p ≈ v q := fun p q => mt fun e => by
    have : Z.pos _ = Z.pos _ := (isConj_iff_eq (α := Multiplicative ℝ)).1 (Z.posHom.map_isConj (Curve.Periodic.isConj e))
    exact Subtype.ext (Subtype.ext (by simpa [len, Real.exp_log, p.1.2.pos, q.1.2.pos] using congrArg Real.exp this))
  let s (n : ℤ) := C + max 0 (-(n * r))
  refine not_forall_le_tsum_of_tsum_le_exp large (C := C * (2 * Real.exp C)) pos (Measure.measure_pos_of_mem_nhds volume (τ.eventually_respects one_pos |>.and
    (Metric.tendsto_nhds.1 (Z.continuous_pos.tendsto 1) 1 one_pos))).ne'
    (fun n => (few _ (mem (n * r)) (s n) (by grind) (n * r + s n) (by grind) v ne).trans ?_) fun p => ?_
  · rw [mul_assoc, mul_assoc, ← Real.exp_add, two_mul]; gcongr ENNReal.ofReal (C * (Real.exp ?_ + Real.exp ?_)) <;> grind
  refine le_trans (measure_mono ?_) ((measure_biUnion_le _ (Set.to_countable _) fun n => (Z.real (Real.log p.1 - 1 - s n) * ·) ⁻¹'
    drops (v p) (c.tr (Z.real (s n)) (τ (b.A (u (n * r))))) (c.tr (Z.real (n * r + s n)) (i (b.A (u (n * r))))) (δ / 2)).trans_eq
    (tsum_congr fun _ => measure_preimage_mul ..))
  rintro z ⟨⟨_, -, resp⟩, near⟩
  obtain ⟨a, speed⟩ := τ.exists_speed.1
  replace resp := (speed (Real.log p.1 - 1)).mul resp
  set x := Z.real (Real.log p.1 - 1) * z
  obtain ⟨ξ, small, e⟩ : ∃ ξ, |ξ| ≤ Real.log p.1 / 2 ∧
      ∀ u, val (v p).place (c.tr x (τ (b.A u))) = val (v p).place (c.tr (Z.real ξ * x) (i (b.A u))) := by
    simp only [resp _, incl _ _, Z.pos_mul (Z.real _) x, Z.pos_real, ← b.tr_code]
    exact (angle p _ _).imp fun _ h => ⟨h.1, fun u => h.2 _ (b.alg_code u)⟩
  obtain ⟨n, ⟨l, l'⟩, -⟩ := existsUnique_sub_zsmul_mem_Ico pos ξ 0
  simp only [zsmul_eq_mul, Z.pos_one, Real.dist_0_eq_abs] at l l' near
  have big : _ ≤ Real.log p.1 := (h p p.2).2
  refine Set.mem_biUnion (x := n) (show |n * r| ≤ Real.log p.1 / 2 + r from abs_le.2 (by constructor <;> linarith [abs_le.1 small])) ⟨?_, show dist _ _ + _ ≤ _ from ?_⟩
  · simp only [domain, Set.mem_preimage, Z.pos_mul, Z.pos_real, len, Set.mem_Ico, s]; clear * - l l' near big small C₀; grind
  have shift : Z.real (s n) * (Z.real (Real.log p.1 - 1 - s n) * z) = x := by simp [x, ← mul_assoc, ← Z.real_add]
  have k := @slow (ξ - n * r) (by simpa [abs_of_nonneg l] using l'.le) _ (mem (n * r))
  rw [Z.real_add (n * r), ← c.tr_tr (Z.real (n * r)), PartialRankEmbedding.dist_eq _ (by simp) (by simp), c.tr_tr, c.tr_tr, shift, e]
  grw [Spec.dist_le, c.tr_tr, c.dist_tr, ← div_eq_mul_inv, mul_div_mul_right_eq_div, ← Z.real_sub]
  simp only [Function.comp, Z.real_zero, c.tr_one] at k
  linarith [far (n * r)]

end GaussianFoundations.Integers.Rigid
