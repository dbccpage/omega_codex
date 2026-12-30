import Gln.GaussianModel.MaassForms.Variety.Hull.Mixture
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {k k' F : SubField Ω} {ι : Type} {X : ι → Sys Ω} {Y : Sys Ω}

def HasSubexponentialMultiplicity₂ (k : SubField Ω) (X : ι → Sys Ω) : Prop :=
  ∀ q > (1 : ℝ), ∃ C, ∀ (w : List ι), ∀ Λ ≥ 0, (w.map X).prod.hull k Λ ≤ C * q ^ w.length

theorem HasSubexponentialMultiplicity₂.mono (f : HasSubexponentialMultiplicity₂ k X) (l : k ≤ k') : HasSubexponentialMultiplicity₂ k' X := fun q p => (f q p).imp fun _ h w Λ n =>
  (div_le_div_of_nonneg_right (unnormalisedHull_anti_const n l) (Sys.rank_nonneg _)).trans (h w Λ n)

theorem HasSubexponentialMultiplicity₂.prod_pow [Fintype ι] (f : HasSubexponentialMultiplicity₂ k X) {q : ℝ} (p : 1 < q) : ∃ C, ∀ (m : ℕ), ∀ Λ ≥ 0, ((∏ i, X i) ^ m).hull k Λ ≤ C * q ^ m := by
  have t : Tendsto (fun r : ℝ => r ^ Fintype.card ι) (𝓝[>] 1) (𝓝 1) :=
    ((continuous_pow _).tendsto' 1 1 (one_pow _)).mono_left nhdsWithin_le_nhds
  obtain ⟨r, a, (b : 1 < r)⟩ := ((t.eventually (ge_mem_nhds p)).and self_mem_nhdsWithin).exists
  obtain ⟨C, h⟩ := f r b
  have c : 0 ≤ C := by simpa using h [] 0 le_rfl
  refine ⟨C, fun m Λ n => le_trans (b := C * (r ^ Fintype.card ι) ^ m) ?_ (by gcongr)⟩
  simpa [List.prod_flatten, pow_mul'] using h (List.replicate m univ.toList).flatten Λ n

variable [Complete Ω]

theorem HasSubexponentialMultiplicity₂.mix_pow [Fintype ι] (f : HasSubexponentialMultiplicity₂ k X) (r : k.Rich) (o : ∀ i, (X i).Over k F) {s : ι → ℝ} (y : Y.IsMix k s X) {q : ℝ} (p : 1 < q) :
    ∃ C, ∀ (m : ℕ), ∀ Λ ≥ 0, (Y ^ m).hull k Λ ≤ C * q ^ m := by
  obtain ⟨C, h⟩ := f q p
  have z := y.over le_top fun i => (o i).top
  refine ⟨C, fun m Λ n => ?_⟩
  suffices ∀ w : List ι, (Y ^ m * (w.map X).prod).hull k Λ ≤ C * q ^ (m + w.length) by simpa using this []
  induction m with
  | zero => exact fun w => by simpa using h w Λ n
  | succ m i =>
    intro w
    have a : (w.map X).prod.Over k ⊤ := by induction w <;> simp [Sys.Over.mul (o _).top, *]
    rw [pow_succ', mul_assoc, y.hull_mul r o ((z.pow m).mul a) n, ← one_mul (C * _), ← y.sum_eq z.pos, sum_mul]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (y.nonneg z.pos j)
    simpa [mul_left_comm, add_assoc, add_comm 1] using i (j :: w)

theorem exists_relations [Finite ι] {N A : Ω.Sub ι} {c : ℝ} (n : k N) (h : ∀ Λ ≥ 0, rawHull k Λ N A ≤ c) :
    ∃ R, k R ∧ R ≤ N ⊓ A ∧ exc N R ≤ c ∧ ∀ S, On S N → On S A → On S R := by
  have m (j : ℕ) := isMinimiser n j.cast_nonneg A
  refine ⟨⨅ j : ℕ, minimiser k j N A, k.closed.iInf_mem fun j => (m j).mem, le_inf (iInf_le_of_le 0 (m 0).le) ?_,
    excess_iInf_le₂ (Antitone.directed_ge fun i j l => minimiser_mono n n i.cast_nonneg (mod_cast l) le_rfl le_rfl)
      fun j => (m j).corank_le_unnormalisedHull.trans (h _ j.cast_nonneg), fun S a b => (On.closed S).iInf_mem fun j => on_minimiser j.cast_nonneg a b⟩
  refine excess_eq_zero₂.1 ((ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat c) ((eventually_gt_atTop 0).mono fun j p => ?_)).antisymm (exc_nonneg ..))
  exact (excess_mono₃ (iInf_le _ j) le_rfl).trans ((le_div_iff₀' (mod_cast p)).2 ((m j).mul_share_le.trans (h _ j.cast_nonneg)))

end SteinbergRankThree
