import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.PolynomialSequences

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology Maass Maass.Adic Real

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {z : Fin 3 → F}
  {B w w' δ r : ℝ} {γ : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]}

omit [Datum] [NormedAlgebra ℚ_[ℓ] F] in
open Matrix in
theorem exists_bounded_inverse {ι κ : Type} [Fintype ι] [Fintype κ] (A : (ι → F) →ₗ[F] κ → F) (p : 0 ≤ r) (h : ∀ x, ‖x‖ ≤ r * ‖A x‖) :
    ∃ L : (κ → F) →ₗ[F] ι → F, (∀ y, ‖L y‖ ≤ r * ‖y‖) ∧ ∀ x, L (A x) = x := by
  classical
  obtain ⟨g, e⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e => by simpa [e] using h x)
  have e (x) : g (A x) = x := congr($e x)
  obtain ⟨-, q, pr, -⟩ := exists_pivots (LinearMap.range A)
  refine ⟨g ∘ₗ q.mulVecLin, fun y => ?_, fun x => by simp [pr.fix (A x) ⟨x, rfl⟩, e]⟩
  obtain ⟨x, k⟩ := pr.mem y
  grw [LinearMap.comp_apply, mulVecLin_apply, ← k, e, h, k]
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u =>
    (norm_dotProduct_le zero_le_one (norm_nonneg y) (pr.norm_le u) (norm_le_pi_norm y)).trans_eq (one_mul _)

omit [IsUltrametricDist F] in
theorem truncateBinomials_apply_sum (m : ℕ) (d : ℝ) (f) : truncateBinomials z m d f = ∑ k : Fin 3 → Fin ⌈d⌉₊, coef₃ z m (k ·) f • binom₃ z m (k ·) := by simp [truncateBinomials]

theorem HasBoundedDistortion.truncateBinomials_binom₃ (h : HasBoundedDistortion z B) {m : ℕ} {d : ℝ} {k : Fin 3 → ℕ} {j} (l : d ≤ k j) : truncateBinomials z m d (binom₃ z m k) = 0 := by
  rw [truncateBinomials_apply_sum]
  refine Finset.sum_eq_zero fun k' _ => ?_
  rw [h.coef₃_binom₃, ite_eq_right, zero_smul]
  rintro rfl; exact l.not_gt (Nat.lt_ceil.1 (k' j).2)

variable (F) in
theorem eventually_size_zero_le {m : σ → ℕ} (P : σ.Poly fun i => ℓ ^ m i) (B w : ℝ) (p : 0 < δ) :
    ∀ᶠ i in σ.𝒰, ∀ z : Fin 3 → F, HasBoundedDistortion z B → ∀ x : Idx m w i → F, size z (m i) 0 (poly z i x) ≤ exp (δ * σ.N i) * ‖x‖ :=
  eventually_size_poly_le F P (r := 0) le_rfl (by simpa)

theorem HasBoundedDistortion.size_sub_truncateBinomials_le (h : HasBoundedDistortion z B) {m : ℕ} {f : Pol F} {d d' u R M : ℝ} (b : f ∈ below F d) (p : 0 ≤ r) (l : r ≤ R)
    (c : B * R ≤ ℓ ^ m) (g : ∀ ρ : Fin 3 → ℝ, (∀ j, ρ j = r ∨ ρ j = R) → size z m ρ f ≤ M * exp (u * ∑ j, potential z (ρ j))) :
    size z m (fun _ => r) (f - truncateBinomials z m d' f) ≤
      (d + 2) ^ (6 * slack B) * M * exp (3 * u * potential z r - (d' / ℓ ^ (3 * m) - u) * (potential z R - potential z r)) := by
  have pM : 0 ≤ M := nonneg_of_mul_nonneg_left (size_nonneg.trans (g (fun _ => r) fun _ => .inl rfl)) (exp_pos _)
  have pd : 0 ≤ (d + 2) ^ (6 * slack B) := Even.pow_nonneg ⟨3 * slack B, by ring⟩ _
  have : f - truncateBinomials z m d' f = ∑ k : Fin 3 → Fin ⌈d⌉₊, coef₃ z m (k ·) f • (binom₃ z m (k ·) - truncateBinomials z m d' (binom₃ z m (k ·))) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul (truncateBinomials z m d'), ← map_sum (truncateBinomials z m d'), ← truncateBinomials_apply_sum, h.truncateBinomials_eq b]
  rw [this]
  refine size_sum_le (by positivity) fun k _ => ?_
  have bk (j) : (k j : ℝ) ≤ d := (Nat.lt_ceil.1 (k j).2).le
  by_cases! low : ∀ j, (k j : ℝ) < d'
  · rw [h.truncateBinomials_eq (binom₃_mem_below low), sub_self, smul_zero, size_zero]; positivity
  obtain ⟨j, high⟩ := low
  rw [h.truncateBinomials_binom₃ (k := (k ·)) high, sub_zero, size_smul]
  let ρ : Fin 3 → ℝ := fun i => if i = j then R else r
  have e (i) : ρ i = r ∨ ρ i = R := (ite_eq_or_eq ..).symm
  have sum (t : Fin 3 → ℝ) : ∑ i, t i * potential z (ρ i) = ∑ i, t i * potential z r + t j * (potential z R - potential z r) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Fintype.sum_eq_single j fun i n => by simp [ρ, n]]; simp [ρ, mul_sub]
  have one := sum 1
  simp only [Pi.one_apply, one_mul, Fin.sum_const] at one
  have pB := h.pos
  have co := h.norm_coef₃_le (m := m) (ρ := ρ) (fun i => by obtain e | e := e i <;> rw [e]; exacts [p, p.trans l])
    (fun i => by obtain e | e := e i <;> rw [e] <;> nlinarith) (k ·) f
  grw [g ρ e, sum, one, ← le_div_iff₀ (exp_pos _)] at co
  have po : ∏ j, (k j + 2 : ℝ) ^ slack B ≤ (d + 2) ^ (slack B * 3) := by rw [pow_mul, ← Fin.prod_const 3]; gcongr with j; exact bk j
  have : 0 ≤ d := (Nat.cast_nonneg _).trans (bk 0)
  have := sub_nonneg.2 (h.potential_mono l)
  grw [h.size_binom₃_le fun _ => p, co, po, po, high]
  simp only [mul_add, sub_mul _ u, exp_sub, exp_add, nsmul_eq_mul, Nat.cast_ofNat]
  exact le_of_eq (by field_simp; ring)

theorem exists_truncateBinomials_level (B : ℝ) (n : γ.det ≠ 0) (l : w * ‖γ.det‖ < w') (r M : ℝ) : ∃ m₀ : ℕ,
    ∀ (F : Type) [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {m : σ → ℕ}, (σ.Poly fun i => ℓ ^ m i) →
    ∀ᶠ i in σ.𝒰, ∀ z : Fin 3 → F, HasBoundedDistortion z B → ∀ m' ≥ m₀, Inside γ m' (m i) → ∀ f ∈ below F (w * unitDeg m i),
      size (site z γ) m' (fun _ => r) (f - truncateBinomials (site z γ) m' (w' * unitDeg (fun _ => m') i) f) ≤ exp (-M * σ.N i) * size z (m i) 0 f := by
  rcases le_or_gt B 0 with pB | pB
  · exact ⟨0, fun F _ _ _ σ m _ => .of_forall fun i z h => absurd h.pos pB.not_gt⟩
  rcases le_or_gt w 0 with pw | pw
  · exact ⟨0, fun F _ _ _ σ m _ => .of_forall fun i z _ _ _ _ f b => by simp [below_nonpos b (mul_nonpos_of_nonpos_of_nonneg pw (Nat.cast_nonneg _))]⟩
  have ps : 0 < stretch γ := one_pos.trans_le (le_sup_of_le_left le_sup_left)
  have pl : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt
  set B' := stretch γ * B
  have : Tendsto (fun R : ℝ => (w' - w * ‖γ.det‖) * ((R / (ℓ * B')) ^ 3 / 3 - (B' * |r|) ^ 3)) atTop atTop :=
    ((((tendsto_pow_atTop three_ne_zero).comp (tendsto_id.atTop_div_const (by positivity))).atTop_div_const three_pos).atTop_add
      tendsto_const_nhds).const_mul_atTop (sub_pos.2 l)
  obtain ⟨R, lR, deep⟩ := ((eventually_ge_atTop |r|).and (this.eventually_ge_atTop (M + 2 + 3 * (w * ‖γ.det‖) * (B' * |r|) ^ 3))).exists
  obtain ⟨m₀, large⟩ := pow_unbounded_of_one_lt (B' * R) pl
  refine ⟨m₀, fun F _ _ _ σ m P => ?_⟩
  filter_upwards [eventually_slack_le P w (6 * slack B) one_pos, eventually_slack_le P w (6 * slack B') one_pos] with i s s' z h m' lm ins f b
  have h' : HasBoundedDistortion _ B' := h.site n
  have := size_nonneg (z := z) (m := m i) (ρ := 0) (f := f)
  rw [← size_abs]
  refine (h'.size_sub_truncateBinomials_le (M := exp (1 * σ.N i) * size z (m i) 0 f) (u := w * ‖γ.det‖ * σ.N i) b (abs_nonneg r) lR
    (large.le.trans (pow_le_pow_right₀ pl.le lm)) fun ρ e => ?_).trans ?_
  · have p : 0 ≤ ρ := fun j => by obtain e | e := e j <;> rw [e]; exacts [abs_nonneg r, (abs_nonneg r).trans lR]
    grw [ins.size_le, h.size_le b p, s, unitDeg_div, mul_right_comm]
    simp only [h.potential_site n, ← Finset.sum_div]
    gcongr _ * exp ?_
    exact le_of_eq (by have := norm_ne_zero_iff.2 n; field_simp)
  grw [s', unitDeg_div, ← mul_assoc, mul_right_comm, ← exp_add, ← exp_add]
  gcongr exp ?_ * _
  have := (sub_pos.2 l).le
  grw [← h'.potential_le (abs_nonneg r), h'.le_potential ((abs_nonneg r).trans lR)] at deep
  linear_combination mul_le_mul_of_nonneg_right deep (Nat.cast_nonneg (σ.N i))

variable {m m' : σ → ℕ}

def cutMap (z : Fin 3 → F) (γ : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (m' : σ → ℕ) (w' : ℝ) (i : σ) (a : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) :
    (Idx m w i → F) →ₗ[F] Idx m' w' i → F := polyInverse (site z γ) m' w' i ∘ₗ (shifted (site z a)).toLinearMap ∘ₗ poly z i

omit [IsUltrametricDist F] in
theorem cutMap_apply {i a} (x : Idx m w i → F) : cutMap z γ m' w' i a x = polyInverse (site z γ) m' w' i (shifted (site z a) (poly z i x)) := rfl

variable (m m' w w') in
structure IsCut (z : Fin 3 → F) (γ : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (r M δ : ℝ) (i : σ) : Prop where
  error : ∀ a ∈ matricesWithRowsInSubgroup (m i), ∀ x : Idx m w i → F,
    size (site z γ) (m' i) (fun _ => r) (shifted (site z a) (poly z i x) - poly (site z γ) i (cutMap z γ m' w' i a x)) ≤ exp (-M * σ.N i) * ‖x‖
  norm_le : ∀ a ∈ matricesWithRowsInSubgroup (m i), ∀ x : Idx m w i → F, ‖cutMap z γ m' w' i a x‖ ≤ exp (δ * σ.N i) * ‖x‖
  inverse {S : Type} [Fintype S] (a : S → Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) : (∀ s, a s ∈ matricesWithRowsInSubgroup (m i)) →
    (∀ b ∈ matricesWithRowsInSubgroup (m i), ∃ s, ∃ c ∈ matricesWithRowsInSubgroup (m' i), b = c * γ + a s) → ∃ L : (S × Idx m' w' i → F) →ₗ[F] Idx m w i → F,
      (∀ y, ‖L y‖ ≤ exp (δ * σ.N i) * ‖y‖) ∧ ∀ x, L (fun p => cutMap z γ m' w' i (a p.1) x p.2) = x

theorem exists_isCut (B : ℝ) (n : γ.det ≠ 0) (l : w * ‖γ.det‖ < w') (r M : ℝ) : ∃ m₀ : ℕ,
    ∀ (F : Type) [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {m m' : σ → ℕ},
    (σ.Poly fun i => ℓ ^ m i) → (σ.Poly fun i => ℓ ^ m' i) → (∀ᶠ i in σ.𝒰, m₀ ≤ m' i) → (∀ᶠ i in σ.𝒰, Inside γ (m' i) (m i)) → ∀ δ > 0,
    ∀ᶠ i in σ.𝒰, ∀ z : Fin 3 → F, HasBoundedDistortion z B → IsCut w w' m m' z γ r M δ i := by
  obtain ⟨m₀, H⟩ := exists_truncateBinomials_level B n l r (max M 0 + 1)
  refine ⟨m₀, fun F _ _ _ σ m m' P P' lm ins δ p => ?_⟩
  have q := half_pos p
  filter_upwards [H F P, lm, ins, eventually_norm_polyInverse_le F P B w q, eventually_norm_polyInverse_le F P' (stretch γ * B) w' q,
    eventually_size_zero_le F P B w (lt_min q one_pos), eventually_size_zero_le F P' (stretch γ * B) w' q] with i H lm ins un un' po po' z h
  have h' := h.site n
  have half (t) : exp (δ / 2 * σ.N i) * (exp (δ / 2 * σ.N i) * t) = exp (δ * σ.N i) * t := by rw [← mul_assoc, ← exp_add, ← add_mul, add_halves]
  have err {a} (c : a ∈ matricesWithRowsInSubgroup (m i)) (x : Idx m w i → F) : size (site z γ) (m' i) (fun _ => r)
      (shifted (site z a) (poly z i x) - poly (site z γ) i (cutMap z γ m' w' i a x)) ≤ exp (-(max M 0 + 1) * σ.N i) * size z (m i) 0 (poly z i x) := by
    rw [cutMap_apply, poly_polyInverse, ← size_shifted_site (ρ := 0) c]
    exact H z h _ lm ins _ (shifted_mem_below (poly_mem_below x) _)
  refine ⟨fun a c x => ?_, fun a c x => ?_, fun {S} _ a c cover => ?_⟩
  · grw [err c, po z h, min_le_right, ← le_max_left, ← mul_assoc, ← exp_add]; exact le_of_eq (by ring_nf)
  · grw [cutMap_apply, un' _ h', ins.size_le, size_shifted_site c, po z h, min_le_left, half]
  let A : (Idx m w i → F) →ₗ[F] S × Idx m' w' i → F := .pi fun p => .proj p.2 ∘ₗ cutMap z γ m' w' i (a p.1)
  refine exists_bounded_inverse A (exp_nonneg _) fun x => ?_
  have := un z h (poly z i x)
  grw [h.polyInverse_poly] at this
  grw [this, ← half]
  gcongr _ * ?_
  have pN : (0 : ℝ) < σ.N i := Nat.cast_pos.2 (σ.N_pos i)
  refine le_of_le_max_mul (θ := exp (-(max M 0 + 1) * σ.N i)) (by rw [exp_lt_one_iff, neg_mul, neg_lt_zero]; positivity) (by positivity)
    (size_le_iff_gauss.2 fun b cb => ?_)
  obtain ⟨s, e, ce, rfl⟩ := cover b cb
  rw [map_add, ← shifted_shifted, ← site_site, ← sub_add_cancel (shifted (site z (a s)) _) (poly (site z γ) i (cutMap z γ m' w' i (a s) x))]
  refine (gauss_le_size ce).trans (size_add_le.trans (max_le_max (le_trans ?_ (err (c s) x)) ((po' _ h' _).trans ?_)))
  · rw [← size_abs]; exact size_mono le_rfl fun _ => abs_nonneg r
  · gcongr; exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => norm_le_pi_norm (A x) (s, k)

theorem HasBoundedDistortion.faint_cut (h : HasBoundedDistortion z B) (n : γ.det ≠ 0) (l : w * ‖γ.det‖ < w') (P : σ.Poly fun i => ℓ ^ m i) (L : IsLevel m')
    (s : ∀ᶠ i in σ.𝒰, Inside γ (m' i) (m i)) {a : σ → Matrix (Fin 3) (Fin 3) ℚ_[ℓ]} (c : ∀ᶠ i in σ.𝒰, a i ∈ matricesWithRowsInSubgroup (m i))
    {x : ∀ i, Idx m w i → F} (t : Moderate x) (ζ) : Faint (Coordinates.site z γ) m' fun i =>
      shifted ζ (shifted (Coordinates.site z (a i)) (poly z i (x i)) - poly (Coordinates.site z γ) i (cutMap z γ m' w' i (a i) (x i))) := by
  obtain ⟨C', t⟩ := moderate_iff.1 t
  refine Coordinates.faint_iff.2 fun C => ?_
  obtain ⟨m₀, H⟩ := exists_isCut B n l (max 1 ‖ζ‖) (C' - C)
  filter_upwards [H F P L.poly (L.tendsto.eventually_ge_atTop m₀) s 1 one_pos, c, t] with i H c t
  grw [size_mono (ρ' := fun _ => max 1 ‖ζ‖) zero_le_one fun _ => le_max_left ..,
    size_shifted fun j => le_max_of_le_right (norm_le_pi_norm ζ j), (H z h).error _ c, t, ← exp_add]
  exact le_of_eq (by ring_nf)

end SteinbergRankThree.Coordinates
