import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.VanishingOrderAtPoint

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite Stokes Stokes.Make
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf.Potential (lg)
open SteinbergRankThree (Bop AdicField)
open SteinbergForms.Leaf (Pt Setting Rim Roots)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {c : Rim} {μ ε : ℝ}
  {c' : Rim} {y : Roots ℂ_[ℓ]} {γ : NNRat} {D ω : ℝ}

def dip (c : Rim) (y : Roots ℂ_[ℓ]) : ℝ := -lg (c.size y)

theorem le_loweredWeight {t : ℝ} : t ≤ dip c y ↔ ‖y - c.centre‖₊ ≤ Leaf.pw t ∧ t ≤ c.depth := by
  rw [dip, le_neg, Leaf.Potential.log_le_iff_le_powNeg (size_pos c y).ne']; simp [Rim.size]

theorem truncatedDepth_eq_min (e : c.centre = c'.centre) (l : (c.depth : ℝ) ≤ c'.depth) (y) : dip c y = min (dip c' y) c.depth := eq_of_forall_le_iff fun t => by
  simp only [le_min_iff, le_loweredWeight, e]; grind

theorem depthSum_single (t : ℝ) : baseWeightValuation y (.single c t) = t * dip c y := by simp [dip]

theorem truncatedDepth_nonneg : 0 ≤ dip c y := le_loweredWeight.2 ⟨Leaf.negPower_zero.symm ▸ (Roots.norm_lt_one _).le, mod_cast c.pos.le⟩

theorem loweredWeight_le {t : ℝ} (h : Leaf.pw t ≤ ‖y - c.centre‖₊) : dip c y ≤ t := Leaf.negPower_le_negPower.1 (h.trans (le_loweredWeight.1 le_rfl).1)

theorem le_sum_levels {f : ℕ → ℝ} {j k : ℕ} (p : ∀ i, 0 ≤ f i) (h : ∀ l < j, ∀ i, i ≡ k [MOD ℓ ^ l] → ℓ ^ l ≤ f i) : j * ℓ ^ j ≤ 2 * ∑ i ∈ Finset.range (ℓ ^ j), f i := by
  have two : (2 : ℝ) ≤ ℓ := mod_cast Leaf.Curve.prime.two_le
  have this (i) : ∀ n ≤ j, ∑ l ∈ Finset.range n, (if i ≡ k [MOD ℓ ^ l] then (ℓ : ℝ) ^ l else 0) ≤ min ((ℓ : ℝ) ^ n) (2 * f i) := fun n => by
    induction n with
    | zero => simp [p]
    | succ n ih =>
      intro l; obtain ⟨a, b⟩ := le_min_iff.1 (ih (by omega)); have : (0 : ℝ) ≤ ℓ ^ n := by positivity
      rw [Finset.sum_range_succ, pow_succ]; split; exacts [le_min (by nlinarith) (by linarith [h n l i ‹_›]), le_min (by nlinarith) (by linarith)]
  refine le_of_eq_of_le ?_ ((Finset.sum_le_sum fun i _ => (this i j le_rfl).trans inf_le_right).trans (Finset.mul_sum _ f 2).ge)
  rw [Finset.sum_comm, Finset.sum_eq_card_nsmul (b := (ℓ : ℝ) ^ j) fun l i => ?_]; · simp
  have d := pow_dvd_pow ℓ (Finset.mem_range.1 i).le
  rw [← Finset.sum_filter, Finset.sum_const, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (pow_pos Leaf.Curve.prime.pos _), Nat.mod_eq_zero_of_dvd d]
  simp only [Nat.not_lt_zero, ↓reduceIte, add_zero, nsmul_eq_mul]; exact mod_cast Nat.div_mul_cancel d

theorem nnnorm_smul_le_power {s : ℝ} {t : ℚ_[ℓ]} {l : ℕ} (le : ‖y‖₊ ≤ Leaf.pw s) (s0 : 0 ≤ s) (h : ‖t‖ ≤ (ℓ : ℝ) ^ (-l : ℤ)) : ‖t • y‖₊ ≤ Leaf.pw (s * ℓ ^ l) := by
  obtain rfl | n := eq_or_ne t 0; · simp
  grw [show ‖t • y‖₊ = ‖y‖₊ ^ ‖t‖⁻¹ from NNReal.eq (by simpa using Roots.norm_smul n y), le, Leaf.negPower_rpow, Leaf.negPower_le_negPower]
  gcongr; exact le_inv_of_le_inv₀ (norm_pos_iff.2 n) (by simpa using h)

theorem exists_zeros (x : Roots ℂ_[ℓ]) {r : ℝ} (r0 : 0 < r) : ∃ a : Roots ℂ_[ℓ], Roots.log a = 0 ∧ ∀ q ≥ r, ∃ d > 0, ∀ y, ‖y - x‖₊ ≤ Leaf.pw r →
    d ≤ ‖Roots.log y‖ ∨ ∃ t : ℤ_[ℓ], ‖y - (t : ℚ_[ℓ]) • a‖₊ < Leaf.pw q := by
  obtain ⟨C, -, bound⟩ := Roots.exists_height_le ℂ_[ℓ] (max_lt (show (Leaf.pw r : ℝ) < 1 from Leaf.powNeg_lt_one_iff.2 r0) x.norm_lt_one)
  obtain ⟨a, big⟩ := NormedField.exists_lt_norm ℚ_[ℓ] (C / (Roots.unity : Roots ℂ_[ℓ]).height : NNReal)
  have a0 : 0 < ‖a‖ := big.trans_le' (NNReal.coe_nonneg _)
  refine ⟨a • Roots.unity, by simp, fun q l => ?_⟩
  obtain ⟨d, pos, lo⟩ := Roots.exists_le_height ℂ_[ℓ] (NNReal.coe_pos.2 (Leaf.negPower_pos q))
  refine ⟨d, pos, fun y u => ?_⟩
  obtain ⟨t, e⟩ := Roots.exists_leg_eq Roots.unity_ne y
  rw [Roots.leg_unity, Roots.size_unity] at e
  refine (le_or_gt (Leaf.pw q) ‖y - t • Roots.unity‖₊).imp (fun k => NNReal.coe_le_coe.2 ((lo _ (NNReal.coe_le_coe.2 k)).trans e.ge)) fun k => ?_
  have near : ‖y - x - (y - t • Roots.unity)‖₊ ≤ Leaf.pw r := (nn_tri _ 0 _).trans (max_le (by rwa [sub_zero]) (by grw [zero_sub, nnnorm_neg, k, ← l]))
  have := bound (_ + x) (Local.add_le (le_max_of_le_left (NNReal.coe_le_coe.2 near)) le_sup_right)
  rw [sub_sub_sub_cancel_left, sub_add_cancel, Roots.height_smul, ← le_div_iff₀ Roots.height_unity_pos] at this
  exact ⟨⟨t / a, by rw [norm_div, div_le_one a0]; exact (NNReal.coe_le_coe.2 this).trans big.le⟩, by simpa only [smul_smul, div_mul_cancel₀ _ (norm_pos_iff.1 a0)]⟩

variable (A c γ D ω) in
structure Well where
  pos : (0 : ℝ) < γ
  centre : A.centre = c.centre
  outer : (A.depth + 4 * γ : ℝ) ≤ c.depth
  le : (c.depth : ℝ) ≤ D
  holes : ∀ h ∈ A.holes, D + 4 * γ ≤ h.2 ∧ (h.1 = c.centre ∨ Roots.log h.1 = 0)
  auxiliary_fact₅ : Rim
  hole_centre : auxiliary_fact₅.centre = c.centre
  hole_deep : A.Misses auxiliary_fact₅ ∧ D < auxiliary_fact₅.depth
  rep : Rim →₀ ℝ
  rep_deep (r) : rep r ≠ 0 → A.Misses r ∧ D < r.depth
  nonneg : ∀ y, 0 ≤ baseWeightValuation y rep
  small : ∀ y, (∀ h ∈ A.holes, Leaf.pw D ≤ ‖y - h.1‖₊) → baseWeightValuation y rep ≤ ω
  edge : ∀ y, ∀ h ∈ A.holes, ‖y - h.1‖₊ ≤ Leaf.pw (h.2 - 2 * γ) → 1 ≤ baseWeightValuation y rep

theorem exists_well (g0 : (0 : ℝ) < γ) {r : ℚ} (r0 : 0 < r) (lr : (r + 5 * γ : ℝ) ≤ c.depth) (lD : (c.depth : ℝ) ≤ D) (o : 0 < ω) :
    ∃ A : Leaf.Annulus, A.depth = r ∧ Nonempty (Well (shrink A γ) c γ D ω) := by
  classical
  have D0 : 0 < D := lD.trans_lt' (mod_cast c.pos); have one := Local.Lengths.ell_gt
  obtain ⟨a, zero, cover⟩ := exists_zeros c.centre (r := r) (mod_cast r0)
  obtain ⟨s, le, s0⟩ := Leaf.Potential.exists_btwn (show ‖a‖₊ < 1 from Roots.norm_lt_one _)
  rw [Leaf.powNeg_lt_one_iff] at s0
  have shrink {t : ℚ_[ℓ]} {l : ℕ} := nnnorm_smul_le_power (t := t) (l := l) le.le s0.le
  obtain ⟨j, lj, deep⟩ := (((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < ω / (2 * D) * s)).eventually_ge_atTop 4).and
    (((tendsto_pow_atTop_atTop_of_one_lt one).const_mul_atTop s0).eventually_ge_atTop (D + 8 * γ))).exists
  obtain ⟨q, eq⟩ : ∃ q : ℚ, (q : ℝ) = s * ℓ ^ j - γ := ⟨s * ℓ ^ j - γ, by simp⟩
  have q0 : 0 < q := mod_cast (by linarith : (0 : ℝ) < q)
  let p (i : ℕ) : Roots ℂ_[ℓ] := (i : ℚ_[ℓ]) • a
  obtain ⟨B, centre, depth, eB⟩ : ∃ B : Leaf.Annulus, B.centre = c.centre ∧ B.depth = r ∧ B.holes = (insert c.centre ((Finset.range (ℓ ^ j)).image p)).image (·, q) := by
    refine ⟨⟨_, _, _, r0, (cover q (by linarith)).imp fun _ => .imp_right fun h y u v => (h y u).resolve_right fun ⟨x, k⟩ => ?_⟩, rfl, rfl, rfl⟩
    have near := shrink (t := x - x.appr j) ((PadicInt.norm_le_pow_iff_mem_span_pow ..).2 (x.appr_spec j))
    rw [sub_smul] at near
    exact (v (p (x.appr j), q) (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2 (x.appr_lt j)))))).not_gt
      ((nn_tri ..).trans_lt (max_lt k (near.trans_lt (Leaf.powNeg_lt_powNeg_iff.2 (by linarith)))))
  refine ⟨B, depth, ?_⟩
  generalize hA : Stokes.shrink B γ = A
  have holes {P : _ → Prop} : (∀ h ∈ A.holes, P h) ↔ P (c.centre, q - γ) ∧ ∀ i ∈ Finset.range (ℓ ^ j), P (p i, q - γ) := by
    subst hA; simp only [Stokes.shrink, eB, Finset.forall_mem_image, Finset.forall_mem_insert]
  have miss := (holes (P := fun h => A.Misses ⟨h.1, q, q0⟩ ∧ D < q)).1 fun h i => ⟨fun y k => (k.2 h i).trans' (Leaf.negPower_anti (by
    simp [(holes (P := (·.2 = q - γ))).2 (by simp) h i, g0.le])), by linarith⟩
  have val (y) : baseWeightValuation y ((ω / (2 * D)) • (.single ⟨c.centre, q, q0⟩ 1 + ∑ i ∈ Finset.range (ℓ ^ j), .single ⟨p i, q, q0⟩ ((ℓ : ℝ) ^ j)⁻¹)) =
      ω / (2 * D) * (dip ⟨c.centre, q, q0⟩ y + ((ℓ : ℝ) ^ j)⁻¹ * ∑ i ∈ Finset.range (ℓ ^ j), dip ⟨p i, q, q0⟩ y) := by
    simp only [map_smul, map_add, map_sum, depthSum_single, Finset.mul_sum, one_mul, smul_eq_mul]
  have sum (y) : 0 ≤ ∑ i ∈ Finset.range (ℓ ^ j), dip ⟨p i, q, q0⟩ y := Finset.sum_nonneg fun _ _ => truncatedDepth_nonneg
  refine ⟨g0, hA ▸ centre, by simp [← hA, Stokes.shrink, depth]; linarith, lD, holes.2 ⟨⟨by simp; linarith, .inl rfl⟩, fun _ _ => ⟨by simp; linarith, .inr (by simp [p, zero])⟩⟩, ⟨_, q, q0⟩, rfl, miss.1,
    _, fun x n => by_contra fun k => n ?_, fun y => (val y).symm ▸ mul_nonneg (by positivity) (add_nonneg truncatedDepth_nonneg (mul_nonneg (by positivity) (sum y))), fun y h => ?_, fun y => ?_⟩
  · have this (y) (t : ℝ) (h : A.Misses ⟨y, q, q0⟩ ∧ D < q) : Finsupp.single ⟨y, q, q0⟩ t x = 0 := Finsupp.single_eq_of_ne fun e => k (e ▸ h)
    simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.finsetSum_apply, this _ _ miss.1, Finset.sum_eq_zero fun i k => this _ _ (miss.2 i k), add_zero, smul_zero]
  · grw [val, loweredWeight_le (c := ⟨_, q, q0⟩) (holes.1 h).1, Finset.sum_le_card_nsmul _ _ D fun i k => loweredWeight_le (c := ⟨_, q, q0⟩) ((holes.1 h).2 i k)]
    simp only [Finset.card_range, nsmul_eq_mul, Nat.cast_pow]; exact le_of_eq (by field_simp; norm_num)
  have key (h : s * j ≤ 4 * (dip ⟨c.centre, q, q0⟩ y + ((ℓ : ℝ) ^ j)⁻¹ * ∑ i ∈ Finset.range (ℓ ^ j), dip ⟨p i, q, q0⟩ y)) :=
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ω / (2 * D))
  have lt : (j : ℝ) ≤ ℓ ^ j := mod_cast (Nat.lt_pow_self Leaf.Curve.prime.one_lt).le
  have half : Leaf.pw ((q - γ : ℚ) - 2 * γ) ≤ Leaf.pw (s / 2 * ℓ ^ j) := Leaf.negPower_anti (by simp; linarith)
  rw [val]; refine holes.2 ⟨fun h => ?_, fun k _ h => ?_⟩
  · have := (le_loweredWeight (c := ⟨_, q, q0⟩)).2 ⟨h.trans half, by linarith⟩
    linarith [key (by nlinarith [mul_nonneg (by positivity : 0 ≤ ((ℓ : ℝ) ^ j)⁻¹) (sum y)])]
  have := le_sum_levels (f := fun i => dip ⟨p i, q, q0⟩ y / (s / 2)) (j := j) (k := k) (fun _ => div_nonneg truncatedDepth_nonneg (by positivity)) fun l lt i e => by
    have : s * (ℓ : ℝ) ^ l ≤ s * ℓ ^ j := by gcongr; exact one.le
    have z : 0 ≤ s * (ℓ : ℝ) ^ l := by positivity
    refine (le_div_iff₀' (by positivity)).2 (le_loweredWeight.2 ⟨(nn_tri _ (p k) _).trans (max_le (h.trans (half.trans (Leaf.negPower_anti (by linarith)))) ?_), by linarith⟩)
    exact (sub_smul (k : ℚ_[ℓ]) (i : ℚ_[ℓ]) a ▸ shrink (l := l)
      (by simpa using (Padic.norm_int_le_pow_iff_dvd (p := ℓ) (k - i) l).2 (by simpa using e.dvd))).trans (Leaf.negPower_anti (by linarith))
  rw [← Finset.sum_div, ← le_inv_mul_iff₀' (by positivity)] at this
  linarith [key (by grw [this, ← truncatedDepth_nonneg (c := ⟨c.centre, q, q0⟩)]; exact le_of_eq (by field_simp; ring))]

end SteinbergForms.Filling.Chow
