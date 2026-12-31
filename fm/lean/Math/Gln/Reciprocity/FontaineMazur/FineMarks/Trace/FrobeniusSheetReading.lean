import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.PlacesOverPrime
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.ReadingSeparatesNumbers

noncomputable section

open Function Finset Filter Topology MeasureTheory Real FontaineMazurTheory.Monodromy FontaineMazurTheory.Registers FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Fine

variable {A B R : Type} [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B] [AddCommGroup R] [Finite R]

variable (A R) in
def testNorm : ℝ := √(log (Nat.card (A × R × R)))

theorem norm_triangle (P : Points) (ι : A →+ B) : ‖P.subgroupPointNoise (triangle R ι).range‖ = testNorm A R := by
  have inj : Injective (triangle R ι) := fun a b h => Prod.ext congr($h.2.1.1) congr($h.2.2)
  rw [testNorm, Nat.card_congr (AddMonoidHom.ofInjective inj).toEquiv, ← P.norm_subgroupPointNoise_sq,
    sqrt_sq (EuclideanCone.norm_nonneg _)]

theorem miss_le_inner {P : Points} (β : P.Pairing) (ι : A →+ B) (x l) (m : R → R) :
    miss β ι x l m ≤ miss P.innerPairing ι x l m := by
  simpa [miss, agreement, sub_le_sub_iff_left, -tsub_le_iff_right] using β.inner_le_pair _ _

theorem miss_le_add {P : Points} (β : P.Pairing) (ι : A →+ B) (x x' l) (m m' : R → R) :
    miss β ι x l m ≤ miss β ι x' l m' + testNorm A R *
      (dist x' x + dist (P.noise fun z : R × R => z.2 - m' z.1) (P.noise fun z => z.2 - m z.1)) := by
  have := (le_abs_self _).trans (β.abs_pair_sub_le_right (P.subgroupPointNoise (triangle R ι).range)
    (P.sum x' (P.sum l (P.noise fun z : R × R => z.2 - m' z.1))) (P.sum x (P.sum l (P.noise fun z => z.2 - m z.1))))
  have n : 0 ≤ testNorm A R := sqrt_nonneg _
  grw [norm_triangle, P.dist_sum_le, P.dist_sum_right] at this
  unfold miss agreement; linarith

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K]
  {V : Frobenius P K} {q : Filter ℕ} {θ : ℝ}

theorem abs_miss_sub_le {δ : Λ} (pos : 0 < δ) {x x' : Point G (B × R)} {y y' : RealFiltration G.Sub}
    (h : dist y x.filt ≤ 1) (h' : dist y' x'.filt ≤ 1) (ι : A →+ B) (l) (m : R → R) :
    |miss (G.pairingAt δ) ι x' l m - miss (G.pairingAt δ) ι x l m| ≤ testNorm A R * (3 + defect δ y y' / size δ) := by
  rw [miss, miss, sub_sub_sub_cancel_left, ← norm_triangle G.points ι]
  exact abs_pair_sum_sub_le pos h h' _ _

theorem Averages.miss (hθ : 0 < θ) (ι : A →+ B) (x l) (m : R → R) : Averages fun δ => miss (G.pairingAt (θ • δ)) ι x l m :=
  (Averages.const _).sub (.pair hθ _ _)

theorem tendsto_miss (P : PrimeDepths Λ) (hθ : 0 < θ) (ι : A →+ B) (x l) (m : R → R) :
    Tendsto (fun p => miss G.points.innerPairing ι x l m - miss (G.pairingAt (θ • P p)) ι x l m)
      (atTop ⊓ 𝓟 {p | p.Prime}) (𝓝 0) := by
  simp only [miss, agreement, sub_sub_sub_cancel_left, tendsto_sub_nhds_zero_iff]
  exact tendsto_pairingAt P hθ _ _

theorem exists_badReduction (P : PrimeDepths Λ) (q : Filter ℕ) (hθ : 0 < θ) (s : Finset K) (x : K → Point G (B × R))
    (l : Point G (A × R)) {e : ℝ} (pos : 0 < e) : ∃ Z : Λ → ℝ, Averages Z ∧ (∀ δ, 0 ≤ Z δ) ∧
      (∀ᶠ p in q, p.Prime → Z (P p) < e) ∧ (q ≤ atTop → ∀ a ∈ s, ∀ ι m δ,
        miss G.points.innerPairing ι (x a) l m - miss (G.pairingAt (θ • δ)) ι (x a) l m ≤ Z δ) := by
  by_cases large : q ≤ atTop
  swap
  · exact ⟨fun _ => 0, .const 0, by simp [large, pos]⟩
  have : Finite (A →+ B) := DFunLike.finite _
  have := Fintype.ofFinite (s × (A →+ B) × (R → R))
  obtain ⟨F, eq⟩ : ∃ F : s × (A →+ B) × (R → R) → Λ → ℝ, ∀ v, F v = fun δ =>
    miss G.points.innerPairing v.2.1 (x v.1) l v.2.2 - miss (G.pairingAt (θ • δ)) v.2.1 (x v.1) l v.2.2 := ⟨_, fun _ => rfl⟩
  have nonneg (δ) (v) (_ : v ∈ univ) : 0 ≤ F v δ := by rw [eq]; exact sub_nonneg.2 (miss_le_inner ..)
  have mean (v) : Averages (F v) := by rw [eq]; exact (Averages.const _).sub (.miss hθ _ _ _ _)
  have lim (v) : Tendsto (fun p => F v (P p)) (atTop ⊓ 𝓟 {p | p.Prime}) (𝓝 0) := by rw [eq]; exact tendsto_miss P hθ _ _ _ _
  refine ⟨fun δ => ∑ v, F v δ, .sum _ mean, fun δ => sum_nonneg (nonneg δ), .filter_mono large ?_, fun _ a ha ι m δ => ?_⟩
  · exact eventually_inf_principal.1 ((tendsto_finsetSum univ fun v _ => lim v).eventually_lt_const (by simpa))
  · have := single_le_sum (nonneg δ) (mem_univ (⟨a, ha⟩, ι, m))
    rwa [eq] at this

variable {y : K → ℝ → RealFiltration G.Sub} {X : K → ℝ → Point G (B × R)} (near : ∀ κ u, dist (y κ u) (X κ u).filt ≤ 1)
  (u : ℝ) (cont : Continuous (y · u)) (congruent : V.CongruentFor (fun δ a b => defect δ a b) q y) (i : ℕ)
include near cont congruent

variable (A) in
theorem exists_chain : ∃ (r : SimpleFunc K K) (θ : ℝ), 0 < θ ∧ θ ≤ exp u ∧
    (∀ k, dist (X (k ^ i)⁻¹ u) (X (r k ^ i)⁻¹ u) ≤ 3) ∧ ∀ᶠ p in q, p.Prime → ∃ H : K → Λ → ℝ, (∀ a, Averages (H a)) ∧
      ∑ a ∈ r.range, size (V.above p (r ⁻¹' {a})) * H a (V.above p (r ⁻¹' {a})) ≤ i * (testNorm A R * (5 * log p)) ∧
      ∀ a δ, 0 < δ → ∀ (ι : A →+ B) l m, |miss (G.pairingAt (θ • δ)) ι (X 1 (u + i * log p)) l m -
        miss (G.pairingAt (θ • δ)) ι (X (a ^ i)⁻¹ u) l m| ≤ H a δ := by
  obtain ⟨ρ, hρ, h⟩ := congruent 1 one_pos
  obtain ⟨ρ', hρ', close⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (cont.comp (continuous_pow (M := K) i).inv)) 1 one_pos
  obtain ⟨r, hr⟩ := exists_rounding (K := K) (lt_min hρ hρ')
  have card : (0 : ℝ) < #r.range := mod_cast card_pos.2 ⟨_, r.mem_range_self 1⟩
  obtain ⟨θ₀, hθ₀, h⟩ := h _ (inv_pos.2 card)
  obtain ⟨θ, hθ, le, le'⟩ : ∃ θ, 0 < θ ∧ θ ≤ exp u ∧ θ ≤ θ₀ * exp u := ⟨min _ _, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨r, θ, hθ, le, fun k => ?_, h.mono fun p h hp => ?_⟩
  · have : dist (y (k ^ i)⁻¹ u) (y (r k ^ i)⁻¹ u) < 1 := close (lt_min_iff.1 (hr k)).2
    grw [← Point.dist_filt, dist_triangle4 _ (y (k ^ i)⁻¹ u) (y (r k ^ i)⁻¹ u), near, this, dist_comm, near]; norm_num
  let z (a : K) (j : ℕ) := y (a ^ j * (a ^ i)⁻¹) (u + j * log p)
  refine ⟨fun a δ => ∑ j ∈ range i, testNorm A R * (3 + defect (θ • δ) (z a j) (z a (j + 1)) / size (θ • δ)),
    fun a => .sum _ fun j => ((Averages.const 3).add (.defect hθ _ _)).const_mul _, ?_, fun a δ pos ι l m => ?_⟩
  · simp only [mul_sum, mul_left_comm (size _)]
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ (testNorm A R * (5 * log p)) fun j _ => ?_).trans (by simp)
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum (g := fun a => 4 * size (V.above p (r ⁻¹' {a})) + (#r.range : ℝ)⁻¹ * log p)
      fun a _ => ?_).trans_eq ?_) (sqrt_nonneg _)
    · have m := r.measurableSet_preimage {a}
      have := h (u + j * log p) a (a ^ j * (a ^ i)⁻¹) θ ⟨hθ.le, le'.trans (by gcongr; exact le_add_of_nonneg_right (by positivity))⟩ _
        ⟨V.above_nonneg p m, V.above_mono p m measurableSet_closedBall (by rintro k rfl; exact (lt_min_iff.1 (hr k)).1.le)⟩
      rw [smul_eq_mul, ← mul_assoc, ← pow_succ', add_assoc, ← add_one_mul, ← Nat.cast_add_one] at this
      obtain zero | pos := (size_nonneg (V.above_nonneg p m)).eq_or_lt
      · rw [← zero, zero_mul]; positivity
      · simp only [z, size_smul] at this ⊢; grw [this]; apply le_of_eq; field_simp; ring
    · rw [sum_add_distrib, ← mul_sum, ← size_sum, V.sum_above_fibre, P.size_eq hp, sum_const, nsmul_eq_mul]
      field_simp; ring
  · have := sum_range_sub (fun j : ℕ => miss (G.pairingAt (θ • δ)) ι (X (a ^ j * (a ^ i)⁻¹) (u + j * log p)) l m) i
    simp only [mul_inv_cancel, pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero] at this
    rw [← this]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => abs_miss_sub_le (smul_pos_depth hθ pos) (near _ _) (near _ _) ι l m)

theorem eventually_atMost {ι : A →+ B} {l : Point G (A × R)} {mul : ℂ → R → R} {e E C rank ε : ℝ} (he : 0 < e) (hE : 0 < E)
    (sound : ∀ v, IsSound (P := G.points) e C rank mul ι (X 1 v) l) (norm : 5 * (i + 1) * testNorm A R ≤ e) (le : 9 * e ≤ ε * E) :
    ∀ᶠ p in q, p.Prime → (∀ θ > (0 : ℝ), vectorPole (G.pairingAt (θ • P p)) ι (X 1 (u + i * log p)) ≤ e ∧
        formPole (G.pairingAt (θ • P p)) l ≤ e) →
      ∀ {J : Type} [Fintype J] {d : J → Λ} {s : J → A →+ A} {b : J → ℂ}, Divides univ d (P p) → (∀ γ, Bijective (s γ)) →
      (∀ γ, ‖b γ‖ ≤ C) →
      ∑ γ, size (d γ) * miss (G.pairingAt (exp u • d γ)) (ι.comp (s γ)) (X 1 (u + i * log p)) l (mul (b γ)) ≤ e * log p →
      AtMost ε V p d fun k γ =>
        (∀ c, ‖c‖ ≤ C → C⁻¹ ≤ ‖b γ - c‖ → rank - E ≤ miss G.points.innerPairing (ι.comp (s γ)) (X (k ^ i)⁻¹ u) l (mul c)) ∧
        (q ≤ atTop → miss G.points.innerPairing (ι.comp (s γ)) (X (k ^ i)⁻¹ u) l (mul (b γ)) ≤ E) := by
  obtain ⟨r, θ, hθ, low, round, chain⟩ := exists_chain A near u cont congruent i
  obtain ⟨Z, hZ, nonneg, small, bad⟩ := exists_badReduction P q hθ r.range (fun a => X (a ^ i)⁻¹ u) l he
  filter_upwards [chain, small] with p chain small hp poles J _ d s b div bij bounded reads
  obtain ⟨H, hH, total, link⟩ := chain hp
  have n : 0 ≤ testNorm A R := sqrt_nonneg _
  have lp : 0 ≤ log p := by positivity
  have sound := sound (u + i * log p)
  generalize X 1 (u + i * log p) = x at *
  let W (δ : Λ) := 2 * vectorPole (G.pairingAt (θ • δ)) ι x + formPole (G.pairingAt (θ • δ)) l + Z δ + (3 * e + 3 * testNorm A R)
  have hW : Averages W := ((((Averages.pair hθ _ _).const_mul 2).add (.pair hθ _ _)).add hZ).add (.const _)
  refine (atMost_of_averages (ε := ε) div r (fun γ => (Averages.miss hθ (ι.comp (s γ)) x l (mul (b γ))).add hW) hH
    (fun a γ δ pos => ?_) hE ?_).mono le_rfl ?_
  · simp only [W]
    linarith [sound.vector (G.pairingAt (θ • δ)), sound.form (G.pairingAt (θ • δ)), nonneg δ,
      sound.le_miss (G.pairingAt (θ • δ)) (bij γ) (bounded γ), (abs_nonneg _).trans (link a δ pos ι l id)]
  · have : ∑ γ, size (d γ) * miss (G.pairingAt (θ • d γ)) (ι.comp (s γ)) x l (mul (b γ)) ≤ e * log p :=
      reads.trans' <| sum_le_sum fun γ m => mul_le_mul_of_nonneg_left
        (sub_le_sub_left (pairingAt_anti (div.apart.nonneg γ m) hθ low _ _) _) (size_nonneg (div.apart.nonneg γ m))
    have w : e + W (P p) + 5 * i * testNorm A R ≤ ε * E := by simp only [W]; linarith [poles θ hθ, small hp]
    simp only [mul_add (size _), sum_add_distrib, hW.sum_eq div, P.size_eq hp]
    linarith [mul_le_mul_of_nonneg_left w lp]
  · rintro k γ ⟨δ, pos, h⟩
    simp only [W] at h
    have link (c) := abs_le.1 (link (r k) δ pos (ι.comp (s γ)) l (mul c))
    refine ⟨fun c hc far => ?_, fun large => ?_⟩
    · have := miss_le_add G.points.innerPairing (ι.comp (s γ)) (X (r k ^ i)⁻¹ u) (X (k ^ i)⁻¹ u) l (mul c) (mul c)
      grw [dist_self, round k, ← miss_le_inner (G.pairingAt (θ • δ)) _ (X (r k ^ i)⁻¹ u)] at this
      linarith [link c, nonneg δ, sound.le_add (G.pairingAt (θ • δ)) (bij γ) (bounded γ) hc far]
    · have := miss_le_add G.points.innerPairing (ι.comp (s γ)) (X (k ^ i)⁻¹ u) (X (r k ^ i)⁻¹ u) l (mul (b γ)) (mul (b γ))
      grw [dist_self, dist_comm, round k] at this
      linarith [link (b γ), bad large _ (r.mem_range_self k) (ι.comp (s γ)) (mul (b γ)) δ,
        sound.vector (G.pairingAt (θ • δ)), sound.form (G.pairingAt (θ • δ))]

end FontaineMazurTheory.Fine
