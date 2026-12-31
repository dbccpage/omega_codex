import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.MultiplicitySpread.Defs
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.MultiplicitySpread.EntropySums
import Gln.GaussianModel.RankTwo.Congruence.Counting.Yomdin
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.FlatLattices

noncomputable section
namespace RankTwoForms.Congruence.Spread
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter RankTwoForms.Congruence.Count
variable {k : ℕ} {b : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} [w.IsMean] {M J : K.Mod Unit} {A : P → K.Sub Unit} {r κ θ d x : ℝ}
  (bd : M ≲ ball 0) (r0 : 0 < r) (κ0 : 0 < κ) (θ0 : 0 < θ) (rank : w.share A (span M) ≤ r)
include bd r0 κ0 θ0 rank

theorem isHull : IsHull (unitHull w r κ M A θ) where
  nonneg _ := unitHull_nonneg
  le _ := by grw [unitHull, w.hullAt_le_hull θ _ M A, Weight.hull_le_mul, rank]; apply le_of_eq; field_simp
  mono l _ := unitHull_mono bd le_rfl l
  anti {x y} l p := by
    have q := p.trans_le l
    have := w.mul_lenHull_le (y * κ) M (vanish M A fun _ => θ) (div_le_one_of_le₀ l q.le)
    rw [show x / y * (y * κ) = x * κ by field_simp] at this
    grw [unitHull, unitHull, Weight.hullAt, Weight.hullAt, ← this]; apply le_of_eq; field_simp

theorem unitHull_le_add (d0 : 0 ≤ d) (x0 : 0 < x) (le : J ≤ M) (ge : twist d M ≤ J) : unitHull w r κ J A θ x ≤ unitHull w r κ M A (θ + d) x + x * (d / θ) := by
  have : w.lenHull (x * κ) J (vanish J A fun _ => θ) ≤ w.lenHull (x * κ) M (vanish M A fun _ => θ + d) :=
    w.lenHull_mono le_rfl le fun z => sup_le_sup_right ((twist_twist θ d M).ge.trans ((twist θ).mono ge)) _
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right ((isHull (θ := θ + d) bd r0 κ0 (by positivity) rank).le x0) (by positivity)))
  grw [unitHull, unitHull, Weight.hullAt, Weight.hullAt, this]; apply le_of_eq; field_simp

end

theorem exists_depth (p : 0 < k) (b0 : 0 < b) (N : ℕ) : ∃ N' ≥ N, ∃ Θ ≥ 1, ∀ᶠ Λ in atTop, ∀ {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P}
    [w.IsMean] {M : K.Mod Unit} {A I r κ D α e} {S : Set Site}, M ≲ ball 0 → 0 < r → 0 < κ → (sampledSystem₂ (span M) A).RankLE w r →
    w.share (fun z => A z ⊔ I z) (span M) ≤ r * α → S.Countable → Lies S M → (∀ z, On S (A z)) → (∀ J ≤ M, M ≲ J → Lies S J → Nonempty (Cuts w J A I r D α Λ e)) →
      ∃ θ ∈ Set.Icc 1 Θ, entropy k b N (unitHull w r κ M A θ) ≤
        entropy k (b * step k ^ (2 * k)) N' (unitHull w (r * α) (κ * D) M (fun z => A z ⊔ I z) θ) + (k + 1) * (2 + e) + 7 := by
  have cut {b : ℝ} (b0 : 0 < b) (N) := yomdin N (x := (b / step k * step k ^ ·)) (t := (b * step k ^ ·)) (ε := 1 / (k + 1))
    ((pow_right_strictMono₀ (a := step k) (by simpa)).const_mul (by positivity)) (by positivity) (fun _ _ => by positivity) (by positivity)
  have b1 : 0 < b * step k ^ k := by positivity
  obtain ⟨N₁, s₁⟩ := (entropy_le_yield p b0 N).exists
  obtain ⟨N', long, s₂⟩ := ((eventually_ge_atTop N).and (entropy_le_yield p b1 N₁)).exists
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = N' * N + 1 + N := ⟨_, rfl⟩
  have L1 : 1 ≤ L := by rw [hL, ← sub_nonneg]; ring_nf; positivity
  refine ⟨N', long, L ^ (N + 1), one_le_pow₀ L1, ?_⟩
  filter_upwards [cut b0 N, cut b1 N₁] with Λ y₁ y₂ K _ _ P w _ M A I r κ D α e S bd r0 κ0 rank rank' c om oa cuts
  have := HasLim.of_on c oa
  have hull (j : ℕ) := isHull (w := w) (A := A) (θ := L ^ j) bd r0 κ0 (by positivity) (by simpa [Samp.mean_rank_sampled] using rank.mean_le)
  let E (j : ℕ) := entropy k b N (unitHull w r κ M A (L ^ j))
  obtain ⟨j, mem, slow⟩ := exists_lt_of_sum_lt (s := range (N + 1)) (f := fun j => E (j + 1) - E j) (g := fun _ => 1) (by
    rw [sum_range_sub]; simp only [E]; grw [(hull _).entropy_le_card b0, ← (hull 0).entropy_nonneg b0]; simp)
  refine ⟨L ^ (j + 1), ⟨one_le_pow₀ L1, pow_le_pow_right₀ L1 (mem_range.1 mem)⟩, ?_⟩
  obtain ⟨J, le, ge, flat, -, oj⟩ := w.exists_flat_finset (range N) (fun _ => L ^ j) (b * step k ^ · * κ) M A (fun _ _ => by positivity) fun _ _ => by positivity
  rw [sum_const, card_range, nsmul_eq_mul] at ge
  obtain ⟨V, C, ⟨f₁, o₁⟩, ⟨f₂, o₂⟩, ⟨d₁, d₂⟩, rfl, rfl, box, gains⟩ := cuts J le ⟨_, ge⟩ (oj S c om oa)
  obtain ⟨⟨_, _, -, e₁, -⟩, _, _, -, e₂, -⟩ := And.intro f₁ f₂
  have bj : J ≲ ball 0 := by within
  have c₁ : Cuttable w V Λ r κ J A := ⟨f₁, o₁, bj, r0, κ0, rank.sub (Samp.isSub_sampled_of_le (span.mono le))⟩
  have c₂ : Cuttable w C Λ (r * V.rank) (κ * V.degree) J _ := ⟨f₂, o₂, bj, by positivity, by positivity, c₁.rankLE_mul⟩
  obtain ⟨⟨θ₁, ⟨l₁, u₁⟩, a₁, g₁, y₁⟩, θ₂, ⟨l₂, u₂⟩, a₂, g₂, y₂⟩ := And.intro (y₁ c₁ (by simp)) (y₂ c₂ (by simp))
  replace e₁ := e₁.trans_le l₁; replace e₂ := e₂.trans_le l₂
  replace s₁ := s₁ (unitHull w r κ J A θ₁) _ (isHull (w := w) (A := fun z => A z ⊔ V.kernel z) bj c₂.r_pos c₂.κ_pos e₁
    (by simpa [Samp.mean_rank_sampled] using c₁.rankLE_mul.mean_le))
  replace s₂ := s₂ (unitHull w (r * V.rank) (κ * V.degree) J (fun z => A z ⊔ V.kernel z) θ₂) _ (isHull (w := w) (A := fun z => A z ⊔ V.kernel z ⊔ C.kernel z)
    (r := r * V.rank * C.rank) (κ := κ * V.degree * C.degree) bj (by positivity) (by positivity) e₂ (by simpa [Samp.mean_rank_sampled] using c₂.rankLE_mul.mean_le))
  have first : E j ≤ entropy k b N (unitHull w r κ J A θ₁) + N * 0 :=
    entropy_le_add b0 fun i m => by grw [unitHull, flat i (mem_range.2 m) θ₁ e₁]; simp [unitHull]
  have middle := entropy_le_add (k := k) (N := N₁) (c := 0) (h := unitHull w (r * V.rank) (κ * V.degree) J (fun z => A z ⊔ V.kernel z) θ₁) b1
    fun i _ => le_add_of_le_of_nonneg (unitHull_mono (θ' := θ₂) bj (by linarith) le_rfl) (by simp)
  have last := entropy_le_add (k := k) (N := N') (b := b * step k ^ (2 * k)) (c := N / (N' * N + 1))
    (h := unitHull w (r * V.rank * C.rank) (κ * V.degree * C.degree) J (fun z => A z ⊔ V.kernel z ⊔ C.kernel z) θ₂)
    (h' := unitHull w (r * (V.rank * C.rank)) (κ * (V.degree * C.degree)) M (fun z => A z ⊔ I z) (L ^ (j + 1))) (by positivity) fun i _ => by
      grw [unitHull_mono (θ' := (N' * N + 1) * L ^ j) bj ((u₂.trans d₂).trans (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) (one_le_pow₀ L1))) le_rfl,
        unitHull, box, mul_assoc κ, mul_assoc r]
      refine (unitHull_le_add bd (by positivity) (by positivity) (by positivity) rank' (by positivity) (by positivity) le ge).trans_eq ?_
      rw [← add_mul, ← hL, ← pow_succ', mul_div_mul_right _ _ (by positivity)]
  grw [← mul_div_assoc, div_le_one_of_le₀ (a := (N' * N : ℝ)) (by simp) (by positivity)] at last
  rw [mul_assoc b, ← pow_add, ← two_mul] at s₂
  rw [Weight.IsMean.mass_eq, mul_one, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at y₁ y₂
  change E (j + 1) ≤ _
  linear_combination slow.le + first + s₁ + middle + s₂ + last + y₁ + y₂ + (k + 1) * gains g₁ g₂

end RankTwoForms.Congruence.Spread
