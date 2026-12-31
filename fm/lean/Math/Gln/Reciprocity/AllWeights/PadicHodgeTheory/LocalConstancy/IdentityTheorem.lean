import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.BinomialLogarithm

noncomputable section

open DeRhamLocal Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

namespace SeriesAux

open Finset

theorem coeff_eq_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℚ_[p] W] [CompleteSpace W] {c : ℕ → W}
    {B C η : ℝ} (hC : 0 < C) (pos : 0 < η) (le : ∀ n, ‖c n‖ ≤ B * C ^ n)
    (h : ∀ z : ℤ_[p], ‖z‖ ≤ η → HasSum (fun n => (z : ℚ_[p]) ^ n • c n) 0) (n : ℕ) : c n = 0 := by
  refine AnalyticAux.mem_all (S := ⊥) (X := {x | x ≠ 0 ∧ ∃ z : ℤ_[p], ‖z‖ ≤ η ∧ (z : ℚ_[p]) = x}) (fun ε hε => ?_)
    (fun _ hx => hx.1) (by simp) hC n le ?_
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min pos hε) (AnalyticAux.q_lt (p := p))
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    refine ⟨(p : ℚ_[p]) ^ k, ⟨pow_ne_zero _ hp, (p : ℤ_[p]) ^ k, ?_, by simp⟩, ?_⟩
    · rw [norm_pow, PadicInt.norm_p]
      exact hk.le.trans (min_le_left _ _)
    · rw [norm_pow, Padic.norm_p]
      exact hk.le.trans (min_le_right _ _)
  · rintro _ ⟨-, z, hz, rfl⟩
    exact ⟨0, Submodule.zero_mem _, h z hz⟩

variable {K W : Type} [NormedField K] [NormedRing W] [NormedAlgebra K W]

theorem nonneg {c : ℕ → W} {M C : ℝ} (le : ∀ n, ‖c n‖ ≤ M * C ^ n) : 0 ≤ M := by
  simpa using (norm_nonneg _).trans (le 0)

theorem mono {c : ℕ → W} {M C D : ℝ} (le : ∀ n, ‖c n‖ ≤ M * C ^ n) (h : |C| ≤ D) (n : ℕ) : ‖c n‖ ≤ M * D ^ n :=
  (le n).trans (mul_le_mul_of_nonneg_left
    (((le_abs_self _).trans_eq (abs_pow C n)).trans (pow_le_pow_left₀ (abs_nonneg C) h n)) (nonneg le))

theorem summable_norm {c : ℕ → W} {M C δ : ℝ} (pos : 0 < C) (lt : C * δ < 1) (le : ∀ n, ‖c n‖ ≤ M * C ^ n) {z : K}
    (hz : ‖z‖ ≤ δ) : Summable fun n => ‖z ^ n • c n‖ := by
  have hδ := (norm_nonneg z).trans hz
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (by positivity) lt).mul_left M)
  rw [norm_smul, norm_pow]
  calc _ ≤ δ ^ n * (M * C ^ n) := by gcongr; exact le n
    _ = _ := by ring

theorem hasSum_mul [CompleteSpace W] {a b : ℕ → W} {z : K} {x y : W} (sa : Summable fun n => ‖z ^ n • a n‖)
    (sb : Summable fun n => ‖z ^ n • b n‖) (hx : HasSum (fun n => z ^ n • a n) x)
    (hy : HasSum (fun n => z ^ n • b n) y) :
    HasSum (fun n => z ^ n • ∑ ij ∈ HasAntidiagonal.antidiagonal n, a ij.1 * b ij.2) (x * y) := by
  have := (summable_norm_sum_mul_antidiagonal_of_summable_norm sa sb).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sa sb, hx.tsum_eq, hy.tsum_eq] at this
  refine (congrArg (HasSum · (x * y)) (funext fun n => ?_)).mpr this
  rw [smul_sum]
  refine sum_congr rfl fun ij h => ?_
  have e : ij.1 + ij.2 = n := by simpa using h
  rw [smul_mul_smul_comm, ← pow_add, e]

theorem norm_term_le {a b : ℕ → W} {M M' C : ℝ} (ha : ∀ n, ‖a n‖ ≤ M * C ^ n) (hb : ∀ n, ‖b n‖ ≤ M' * C ^ n) {n : ℕ}
    {ij : ℕ × ℕ} (h : ij ∈ HasAntidiagonal.antidiagonal n) : ‖a ij.1 * b ij.2‖ ≤ M * M' * C ^ n := by
  have e : ij.1 + ij.2 = n := by simpa using h
  refine ((norm_mul_le _ _).trans
    (mul_le_mul (ha _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha _)))).trans_eq ?_
  rw [← e]; ring

theorem norm_shift_le [IsUltrametricDist W] {c : ℕ → W} {M C : ℝ} (le : ∀ n, ‖c n‖ ≤ M * C ^ n) (y : K) (j m : ℕ) :
    ‖(j + m).choose j • y ^ m • c (j + m)‖ ≤ M * C ^ j * (C * ‖y‖) ^ m := by
  refine (IsUltrametricDist.norm_nsmul_le _ _).trans ?_
  rw [norm_smul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (le _) (by positivity)).trans_eq (by ring)

theorem hasSum_shift [IsUltrametricDist W] [CompleteSpace W] {c : ℕ → W} {M C : ℝ} (pos : 0 < C)
    (le : ∀ n, ‖c n‖ ≤ M * C ^ n) {s y : K} (hs : C * ‖s‖ < 1) (hy : C * ‖y‖ < 1) {w : W}
    (h : HasSum (fun n => (s + y) ^ n • c n) w) :
    HasSum (fun j => s ^ j • ∑' m, (j + m).choose j • y ^ m • c (j + m)) w := by
  let T : ℕ × ℕ → W := fun z => s ^ z.1 • (z.1 + z.2).choose z.1 • y ^ z.2 • c (z.1 + z.2)
  have gy := summable_geometric_of_lt_one (by positivity) hy
  have hT : Summable T := by
    have g := ((summable_geometric_of_lt_one (by positivity) hs).mul_of_nonneg gy (fun _ => by positivity)
      (fun _ => by positivity)).mul_left M
    refine Summable.of_norm_bounded g fun z => ?_
    rw [norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (norm_shift_le le y _ _) (by positivity)).trans_eq (by ring)
  have e : ∑' z, T z = w := by
    refine HasSum.unique ?_ h
    refine (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 hT.hasSum).sigma fun n => ?_
    convert hasSum_fintype _ using 1
    rw [(Commute.all s y).add_pow', sum_smul, ← sum_coe_sort]
    refine sum_congr rfl fun ⟨⟨j, m⟩, hz⟩ _ => ?_
    have hz' : j + m = n := by simpa using hz
    subst hz'
    simp only [T, Function.comp, HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [smul_assoc, mul_smul, smul_comm]
  rw [← e]
  exact hT.hasSum.prod_fiberwise fun j =>
    (Summable.of_norm_bounded (gy.mul_left _) (norm_shift_le le y j)).hasSum.const_smul _

end SeriesAux

section
variable {W : Type} [NormedRing W] [NormedAlgebra ℚ_[p] W] [CompleteSpace W]

theorem coeff_mul_eq {a b c : ℕ → W} {M C δ : ℝ} (pos : 0 < δ) (ha : ∀ n, ‖a n‖ ≤ M * C ^ n) (hb : ∀ n, ‖b n‖ ≤ M * C ^ n)
    (hc : ∀ n, ‖c n‖ ≤ M * C ^ n) (h : ∀ z : ℤ_[p], ‖z‖ ≤ δ → ∃ x y, HasSum (fun n => (z : ℚ_[p]) ^ n • a n) x ∧
      HasSum (fun n => (z : ℚ_[p]) ^ n • b n) y ∧ HasSum (fun n => (z : ℚ_[p]) ^ n • c n) (x * y)) (n : ℕ) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, a ij.1 * b ij.2 = c n := by
  obtain ⟨D, hD⟩ := exists_gt |C|
  have D0 : 0 < D := (abs_nonneg C).trans_lt hD
  have M0 := SeriesAux.nonneg ha
  have ha' := SeriesAux.mono ha hD.le
  have hb' := SeriesAux.mono hb hD.le
  have lt : D * (2 * D)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
  refine sub_eq_zero.1 (SeriesAux.coeff_eq_zero (p := p)
    (c := fun n => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, a ij.1 * b ij.2 - c n) (B := M * M + M) (C := 2 * D)
    (η := min δ (2 * D)⁻¹) (by positivity) (by positivity) (fun n => ?_) (fun z hz => ?_) n)
  · rw [add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (SeriesAux.mono hc (by linarith) n))
    refine (norm_sum_le_of_le _ fun ij hij => SeriesAux.norm_term_le ha' hb' hij).trans ?_
    have two : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right two (by positivity)).trans_eq (by ring)
  · obtain ⟨x, y, hx, hy, hxy⟩ := h z (hz.trans (min_le_left _ _))
    have hz' : ‖(z : ℚ_[p])‖ ≤ (2 * D)⁻¹ := hz.trans (min_le_right _ _)
    have := (SeriesAux.hasSum_mul (SeriesAux.summable_norm D0 lt ha' hz') (SeriesAux.summable_norm D0 lt hb' hz')
      hx hy).sub hxy
    simpa only [sub_self, smul_sub] using this

end

variable {K W : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [NormedRing W] [IsUltrametricDist W] [CompleteSpace W]
  [NormedAlgebra K W] {δ : ℝ} {f g : K → W}

def IsOverconvergentPowerSeries (δ : ℝ) (f : K → W) : Prop :=
  ∃ (c : ℕ → W) (M C : ℝ), 0 < C ∧ C * δ < 1 ∧ (∀ n, ‖c n‖ ≤ M * C ^ n) ∧ ∀ z, ‖z‖ ≤ δ → HasSum (fun n => z ^ n • c n) (f z)

omit [IsUltrametricDist K] [IsUltrametricDist W] in
theorem isOverconvergentPowerSeries_tsum {c : ℕ → W} {M C : ℝ} (pos : 0 < C) (lt : C * δ < 1) (le : ∀ n, ‖c n‖ ≤ M * C ^ n) :
    IsOverconvergentPowerSeries δ fun z : K => ∑' n, z ^ n • c n :=
  ⟨c, M, C, pos, lt, le, fun _ hz => (SeriesAux.summable_norm pos lt le hz).of_norm.hasSum⟩

omit [IsUltrametricDist K] [IsUltrametricDist W] [CompleteSpace W] in
theorem isOverconvergentPowerSeries_const (pos : 0 < δ) (w : W) : IsOverconvergentPowerSeries δ fun _ : K => w := by
  refine ⟨fun n => if n = 0 then w else 0, ‖w‖, (2 * δ)⁻¹, by positivity, ?_, fun n => ?_, fun z _ => ?_⟩
  · rw [← div_eq_inv_mul, div_lt_one (by positivity)]; linarith
  · dsimp only
    split_ifs with h
    · simp [h]
    · rw [norm_zero]; positivity
  · have : HasSum (fun n : ℕ => z ^ n • if n = 0 then w else 0) _ := hasSum_single 0 fun n hn => by simp [hn]
    rwa [pow_zero, one_smul, if_pos rfl] at this

omit [IsUltrametricDist K] in
theorem IsOverconvergentPowerSeries.mul (hf : IsOverconvergentPowerSeries δ f) (hg : IsOverconvergentPowerSeries δ g) : IsOverconvergentPowerSeries δ fun z => f z * g z := by
  obtain ⟨a, M, C, pos, lt, ha, sa⟩ := hf
  obtain ⟨b, M', C', pos', lt', hb, sb⟩ := hg
  have M0 := SeriesAux.nonneg ha
  have M0' := SeriesAux.nonneg hb
  refine ⟨_, M * M', max C C', by positivity, ?_, fun n => ?_, fun z hz => SeriesAux.hasSum_mul
    (SeriesAux.summable_norm pos lt ha hz) (SeriesAux.summable_norm pos' lt' hb hz) (sa z hz) (sb z hz)⟩
  · rcases max_choice C C' with e | e <;> rwa [e]
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ij h => SeriesAux.norm_term_le
      (SeriesAux.mono ha ((abs_of_pos pos).trans_le (le_max_left _ _)))
      (SeriesAux.mono hb ((abs_of_pos pos').trans_le (le_max_right _ _))) h

theorem IsOverconvergentPowerSeries.affine (hf : IsOverconvergentPowerSeries δ f) {κ u : K} (hκ : ‖κ‖ ≤ δ) (hu : ‖u‖ ≤ 1) : IsOverconvergentPowerSeries δ fun z => f (u * (z + κ)) := by
  obtain ⟨c, M, C, pos, lt, le, sc⟩ := hf
  have small : ∀ z : K, ‖z‖ ≤ δ → ‖u * z‖ ≤ δ := fun z hz => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hz
  have small' : ∀ z : K, ‖z‖ ≤ δ → C * ‖u * z‖ < 1 := fun z hz =>
    (mul_le_mul_of_nonneg_left (small z hz) pos.le).trans_lt lt
  have M0 := SeriesAux.nonneg le
  refine ⟨fun j => u ^ j • ∑' m, (j + m).choose j • (u * κ) ^ m • c (j + m), M, C, pos, lt, fun j => ?_,
    fun z hz => ?_⟩
  · rw [norm_smul, norm_pow]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans ?_
    exact IsUltrametricDist.norm_tsum_le_of_forall_le fun m => (SeriesAux.norm_shift_le le _ j m).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (small' κ hκ).le))
  · have h := sc _ (small _ ((IsUltrametricDist.norm_add_le_max z κ).trans (max_le hz hκ)))
    have := SeriesAux.hasSum_shift pos le (small' z hz) (small' κ hκ) (w := f (u * (z + κ))) (by rwa [← mul_add])
    convert this using 2 with j
    rw [smul_smul, mul_pow, mul_comm]

omit [IsUltrametricDist K] [IsUltrametricDist W] in
theorem IsOverconvergentPowerSeries.eq [NormedAlgebra ℚ_[p] K] (hf : IsOverconvergentPowerSeries δ f) (hg : IsOverconvergentPowerSeries δ g) {η : ℝ} (pos : 0 < η)
    (h : ∀ c : ℤ_[p], ‖c‖ ≤ η → ‖c‖ ≤ δ → f (algebraMap ℚ_[p] K c) = g (algebraMap ℚ_[p] K c)) {z : K} (hz : ‖z‖ ≤ δ) : f z = g z := by
  rcases ((norm_nonneg z).trans hz).eq_or_lt with rfl | hδ
  · rw [norm_le_zero_iff.1 hz]
    simpa using h 0 (by simpa using pos.le) (by simp)
  obtain ⟨a, M, C, hC, -, ha, sa⟩ := hf
  obtain ⟨b, M', C', hC', -, hb, sb⟩ := hg
  have e : a = b := by
    letI := NormedSpace.restrictScalars ℚ_[p] K W
    refine funext fun n => sub_eq_zero.1 (SeriesAux.coeff_eq_zero (p := p) (c := fun n => a n - b n) (B := M + M')
      (C := max C C') (by positivity) (lt_min pos hδ) (fun n => ?_) (fun c hc => ?_) n)
    · rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (SeriesAux.mono ha ((abs_of_pos hC).trans_le (le_max_left _ _)) n)
        (SeriesAux.mono hb ((abs_of_pos hC').trans_le (le_max_right _ _)) n))
    · obtain ⟨h₁, h₂⟩ := le_min_iff.1 hc
      have h₃ : ‖algebraMap ℚ_[p] K c‖ ≤ δ := by rwa [norm_algebraMap']
      have := (sa _ h₃).sub (sb _ h₃)
      simp only [h c h₁ h₂, sub_self, ← smul_sub, ← map_pow] at this
      exact this
  exact (sa z hz).unique (e ▸ sb z hz)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
