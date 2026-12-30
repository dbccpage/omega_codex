import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Carriers
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.TestAmplification
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.GaugeFactors

namespace SteinbergRankThree.Separation.Coords.BezoutWitnessCost
open GaussianFoundations Filter Topology Finset
open scoped Pointwise

private theorem prod_le_add {J : Type} (F : Finset J) {f g : J → ℝ} {e : ℝ} (h : ∀ j ∈ F, 0 ≤ f j ∧ f j ≤ g j ∧ g j ≤ 1 ∧ g j ≤ f j + e) :
    ∏ j ∈ F, g j ≤ ∏ j ∈ F, f j + #F * e := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons i F n H =>
    obtain ⟨⟨a, b, c, d⟩, h⟩ := (forall_mem_cons n _).1 h
    have p := prod_nonneg fun j m => (h j m).1
    have q : ∏ j ∈ F, f j ≤ 1 := prod_le_one₀ (fun j m => (h j m).1) fun j m => (h j m).2.1.trans (h j m).2.2.1
    have z : 0 ≤ e := by linarith
    rw [prod_cons, prod_cons, card_cons, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_left (H h) (a.trans b), mul_nonneg (#F).cast_nonneg z]

variable [Datum] {K : Lin} [Tensor K] {ι J : Type} [Fintype ι] {𝒞 : Coords K} (𝒮 : 𝒞.BezoutWitnessCost ι)

theorem carries_words {N : Type} {F : Finset J} {l : J → 𝒞.Letter ι} {X : J → _} {S : J → _} {α : J → ℝ} {y η t c} {m r : ℕ} (u : N → ι → Addr) (e : 0 < η)
    (h : ∀ j ∈ F, 𝒮.IsFactor y (l j) (S j) (α j) η (X j) ∧ 2 * η < α j ∧ t * 𝒮.k (l j).coord η ≤ (r + 1) * Real.exp (l j).scale ∧
      ∀ v ∈ c, v * (l j).isogeny.1.1 ∈ 𝒮.V (l j).coord η + 𝒞.periods (l j).coord) (d : Pairwise fun i j => Disjoint (S i) (S j))
    {g : Fin m → Equiv.Perm Site} (D : Pairwise fun p q => Disjoint (g p '' ⋃ j ∈ F, S j) (g q '' ⋃ j ∈ F, S j)) :
    ∃ T, 𝒮.Carries y T c t (∑ j ∈ F, m * (𝒮.k (l j).coord η * (l j).degree / t)) ((∏ j ∈ F, (α j - 2 * η)) ^ m) u
      fun i => atLeast univ (fun p => perm (g p) (F.inf (X · (u i)))) (m - #F * r) := by
  have A {i j p q} (a : i ∈ F) (b : j ∈ F) (n : p = q → i ≠ j) : Disjoint (g p '' S i) (g q '' S j) := by
    obtain rfl | k := eq_or_ne p q
    · exact (Set.disjoint_image_iff (g p).injective).2 (d (n rfl))
    · exact (D k).mono (Set.image_mono (subset_set_biUnion_of_mem a)) (Set.image_mono (subset_set_biUnion_of_mem b))
  have o {j} (m : j ∈ F) p u := On.image ((h j m).1.isMean.on_sites u) (g p)
  have := Carries.prod (F := F) (fun j i => (h j i).1.carries (u := u) (c := c) e (h j i).2.1 g (fun _ _ n => A i i (absurd · n)) (h j i).2.2.1
    (O := fun i => atLeast univ (fun p => perm (g p) (X j (u i))) (m - r)) fun _ v m => ⟨0, by simpa using (h j i).2.2.2 v m⟩)
    fun i a j b n => Set.disjoint_iUnion_left.2 fun _ => Set.disjoint_iUnion_right.2 fun _ => A a b fun _ => n
  rw [prod_pow] at this
  refine ⟨_, this.cover le_rfl fun i v k => ⟨i, v, k, rfl, ?_⟩⟩
  simpa using inf_atLeast_le (s := univ) (F := F) (r := r) (X := fun j p => perm (g p) (X j (u i)))
    (fun p _ q _ n _ a _ b => On.indep (o a ..) (o b ..) (A a b (absurd · n))) fun p _ _ a _ b n => On.indep (o a ..) (o b ..) (A a b fun _ => n)

theorem exists_sharp [Finite J] (x : J → 𝒞.A) {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) : ∃ η > 0, ∃ C > 0, ∃ g > 0, ∃ V ∈ 𝓝 (0 : Addr),
    ∀ {P y c κ M} {Γ : 𝒞.Gauge ι J} {N : Type} [Finite N] {u : N → ι → Addr} {G a b}, Γ.Sampled P y η u G a b δ → 0 ≤ a → 0 ≤ b → 0 ≤ κ → 0 < M →
      (∀ j, (Γ.letter j).coord = x j ∧ ∀ v ∈ c, v * (Γ.letter j).isogeny.1.1 ∈ V + 𝒞.periods (x j)) →
      (∀ j, 1 ≤ M * Real.exp (Γ.letter j).scale ∧ M * (Γ.letter j).degree ≤ κ) → 𝒮.Sharp P y c (C * κ) (C * M * a) (M * b) (ε * (g * M)) (g * M) u G := by
  cases nonempty_fintype J
  obtain ⟨n, n₁, few⟩ : ∃ n : ℝ, 1 ≤ n ∧ ∀ F : Finset J, #F ≤ n := ⟨Fintype.card J + 1, by simp, fun F => by grw [card_le_univ]; simp⟩
  obtain ⟨d, d₀, seed⟩ := 𝒮.exists_seeded J d
  obtain ⟨σ, σ₀, amp⟩ := exists_amplify d₀
  obtain ⟨τ, τ₀, dev⟩ := exists_deviations (δ := min (d / 2) 1 ^ Fintype.card J) (ε := ε * σ / 2) (by positivity) (by positivity)
  obtain ⟨ρ, ρ₀, ρ₁, ρ₂⟩ : ∃ ρ > 0, ρ ≤ σ ∧ ρ ≤ τ := ⟨_, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨η, η₀, η₁, η₂⟩ : ∃ η > 0, η ≤ d / 4 ∧ η ≤ ρ / (3 * n) := ⟨_, by positivity, min_le_left _ _, min_le_right _ _⟩
  rw [le_div_iff₀ (by positivity)] at η₂
  obtain ⟨q, hq⟩ := exists_nat_ge (n / ρ)
  have q₀ : (0 : ℝ) < q := hq.trans_lt' (by positivity)
  rw [div_le_iff₀ ρ₀] at hq
  obtain ⟨k, k₁, hk⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun j => eventually_ge_atTop (𝒮.k (x j) η))).exists
  refine ⟨η, η₀, 2 * (q * k) * (n * k), by positivity, σ * (q * k), by positivity, ⋂ j, 𝒮.V (x j) η,
    iInter_mem.2 fun j => (𝒮.cell _ η η₀).2.1.mem_nhds (𝒮.cell _ η η₀).2.2, fun {P y c κ M Γ N _ u G a b} h a₀ b₀ κ₀ M₀ cell cost => ?_⟩
  obtain ⟨F, X, S, α, f, D, test⟩ := seed η (by linarith) h a₀ b₀
  have near (j) (m : j ∈ F) u : d / 2 ≤ α j - 2 * η ∧ α j - 2 * η ≤ rk (X j u) ∧ rk (X j u) ≤ 1 ∧ rk (X j u) ≤ α j - 2 * η + 3 * η := by
    have := abs_le.1 ((f j m).2.near u); refine ⟨?_, ?_, rk_le_one _, ?_⟩ <;> linarith [(f j m).1]
  have pos (j) (m : j ∈ F) := (half_pos d₀).trans_le (near j m 0).1
  have ranks u : ∏ j ∈ F, (α j - 2 * η) ≤ rk (F.inf (X · u)) ∧ rk (F.inf (X · u)) ≤ ∏ j ∈ F, (α j - 2 * η) + ρ := by
    rw [rk_finsetInf_indep fun i a j b n => On.indep ((f i a).2.isMean.on_sites u) ((f j b).2.isMean.on_sites u) (D n)]
    exact ⟨prod_le_prod₀ (fun j m => (pos j m).le) fun j m => (near j m u).2.1,
      (prod_le_add F fun j m => ⟨(pos j m).le, (near j m u).2⟩).trans (by grw [few]; linarith)⟩
  have cS : (⋃ j ∈ F, S j).Countable := F.countable_toSet.biUnion fun j m => (f j m).2.countable
  have o u : On (⋃ j ∈ F, S j) (F.inf (X · u)) := Class.finsetInf _ fun j m => On.mono ((f j m).2.isMean.on_sites u) (subset_set_biUnion_of_mem m)
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (r := k * M) (by positivity)).eventually_ge_atTop 1] with t t₀ (t₁ : 1 ≤ k * M * t)
  obtain ⟨r, lo, hi⟩ : ∃ r : ℕ, k * M * t ≤ r ∧ r ≤ 2 * (k * M * t) := ⟨_, Nat.le_ceil _, Nat.ceil_le_two_mul (by linarith)⟩
  obtain ⟨g, ⟨-, -, E⟩, -⟩ := exists_copies (Fin (q * r)) Set.countable_empty cS cS (by simp)
  obtain ⟨T, car⟩ := 𝒮.carries_words (t := t) (r := r) (c := c) u η₀ (fun j m => ⟨(f j m).2, sub_pos.1 (pos j m), by
    grw [(cell j).1, hk, ← lo]; nlinarith [Real.exp_pos (Γ.letter j).scale, mul_le_mul_of_nonneg_left (cost j).1 (show 0 ≤ t * k by positivity)],
    fun v m => (cell j).1 ▸ Set.add_subset_add_right (Set.iInter_subset _ j) ((cell j).2 v m)⟩) D E
  have big {ρ'} (l : ρ ≤ ρ') : (1 - ρ') * (q * r : ℕ) ≤ (q * r - #F * r : ℕ) := by
    have : ((q * r : ℕ) : ℝ) ≤ (q * r - #F * r : ℕ) + #F * r := mod_cast le_tsub_add
    grw [few, hq, l] at this; rw [Nat.cast_mul] at this ⊢; linarith
  have β := car.pos.le
  refine ⟨T, _, _, car.cover ((sum_le_card_nsmul _ _ (2 * (q * k) * k * κ) fun j _ => ?_).trans ?_) fun i v m => ⟨i, v, m, rfl, le_rfl⟩, fun i => ?_, ?_⟩
  · have : 0 ≤ (Γ.letter j).degree := (div_pos (Real.exp_pos _) (modulus_pos _)).le
    have := (𝒮.cell (x j) η η₀).1
    grw [Nat.cast_mul, (cell j).1, hk, hi, ← (cost j).2]; exact le_of_eq (by field_simp)
  · grw [nsmul_eq_mul, few]; linarith
  · refine ((dev K _ _ _ (∏ j ∈ F, (α j - 2 * η)) ?_ ((ranks 0).1.trans (rk_le_one _)) (fun _ => by grw [Emb.rk_eq, (ranks _).2, ρ₂]) (big ρ₂)).1
      fun _ _ n => On.indep (On.image (o _) _) (On.image (o _) _) (E n)).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) β)
    · refine (pow_le_pow_of_le_one (by positivity) (min_le_right ..) F.card_le_univ).trans ?_
      rw [← prod_const]; exact prod_le_prod₀ (fun _ _ => by positivity) fun j m => min_le_of_left_le (near j m 0).1
    · grw [Nat.cast_mul, hi]; linarith
  refine ((amp test a₀ b₀ (∏ j ∈ F, (α j - 2 * η)) (fun i => by rw [Emb.rk_eq]; exact (ranks _).imp_right (by grw [·, ρ₁])) _ cS (fun _ => P.emb.on (o _)) _ _ g
    (mul_pos (Nat.cast_pos.1 q₀) (Nat.one_le_cast.1 (t₁.trans lo))) E (big ρ₁)).mono ?_ ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) β)).of_le (by simp)
  · grw [Nat.cast_mul, hi, ← one_le_mul_of_one_le_of_one_le n₁ k₁]; linarith
  · grw [Nat.cast_mul, ← lo, ← ρ₁]
    linarith [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (n₁.trans hq) k₁) (show 0 ≤ M * b * t by positivity)]
  · rw [Nat.cast_mul]; linarith [mul_le_mul_of_nonneg_left lo (mul_pos σ₀ q₀).le]

end SteinbergRankThree.Separation.Coords.BezoutWitnessCost
