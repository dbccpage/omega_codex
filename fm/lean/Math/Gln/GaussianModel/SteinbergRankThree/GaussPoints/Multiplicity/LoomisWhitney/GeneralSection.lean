import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.LoomisWhitney.TensorPower

noncomputable section
namespace SteinbergRankThree.Gauss.LoomisWhitneyProductFibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

theorem exists_section {ε : ℝ} (p : 0 < ε) : ∃ σ > (0 : ℝ), ∀ {L : Lin} [Tensor L] [Complete L] [IsRich L] {n : ℕ} {S : Fin n → Set Site}
    {U : Set Site} {K K₀ : L.Sub Unit} {J : Fin n → L.Sub Unit} {r u : ℝ}, 0 < n → U.Countable → (∀ i, S i ⊆ U) →
    (Pairwise fun i j => Disjoint (S i) (S j)) → r ∈ Set.Ioc 0 1 → 0 < u → |1 - rk K - u * r| ≤ σ * (u * r) →
    (∀ i, On (S i)ᶜ (J i) ∧ J i ≤ K ∧ |1 - rk (J i) - u| ≤ σ * u) → On (⋃ i, S i) K₀ → K₀ ≤ K → 1 - rk K₀ ≤ ((1 + σ) * r) ^ n →
      ∃ i G, On (S i ∪ Uᶜ) G ∧ rk G = r ∧ 1 - rk (G ⊔ K) ≤ ε * (u * r) := by
  obtain ⟨c, e⟩ : ∃ c, Real.exp (-2 * (ε / 16) ^ 2) = c := ⟨_, rfl⟩
  have c0 : 0 < c := e ▸ Real.exp_pos _
  have c1 : c < 1 := by rw [← e]; simp; positivity
  obtain ⟨σ, ⟨σε, σ1, σc⟩, σ0⟩ := ((((eventually_lt_nhds (by positivity : 0 < ε / 8)).and <| (eventually_lt_nhds one_pos).and <|
    ContinuousAt.eventually_lt (f := fun σ : ℝ => (1 + σ) ^ 2 * c) (g := (1 - ·)) (by fun_prop) (by fun_prop) (by simpa)).filter_mono
      nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  change 0 < σ at σ0
  refine ⟨σ, σ0, fun {L _ _ _ n S U K K₀ J r u} n0 cU sub d ⟨r0, r1⟩ u0 q j o₀ l₀ y₀ => ?_⟩
  have ur := mul_pos u0 r0
  rw [abs_le] at q
  have q0 : 0 < 1 - rk K := by nlinarith
  suffices ∃ i, 1 - rk K - ε / 2 * (u * r) ≤ hallRank (S i) ⊤ r ⊤ K by
    obtain ⟨i, h⟩ := this
    obtain ⟨Q, G, P, -, rG, dQ, hall, near⟩ := exists_isHall (k := ⊤) (J := fun _ : Unit => K) (N := ⊤) (ε := ε / 4 * (u * r)) rich_top
      (cU.mono (sub i)) cU trivial (by simp) r0.le (by simpa) (by positivity) fun _ => Nullstellensatz.Constants.le_baseConstantPart trivial
    obtain ⟨-, K', m, near⟩ := near ()
    have := hall.near (X := ⊤) (by simp) m K
    simp [rG, exc] at this
    exact ⟨i, G, On.mono hall.on_sites (by grind), rG, by linarith⟩
  by_contra! h
  obtain ⟨T, cT, s, oK, oJ⟩ := Site.exists_large ((Site.eventually_subset cU).and ((eventually_on K).and (eventually_all.2 fun i => eventually_on (J i))))
  obtain ⟨g, cg, -⟩ := exists_copies ℕ Set.countable_empty cT cT (by simp)
  have all : ⋃ i, S i ⊆ T := (Set.iUnion_subset sub).trans s
  have := prod_div_le (α := Option (Fin n)) (S := (·.elim (T \ ⋃ i, S i) S)) (y := (·.elim (((1 + σ) * r) ^ n) fun _ => c * ((1 + σ) * u))) cg cT
    (by rw [Set.iUnion_option]; exact Set.sdiff_union_of_subset all)
    (by
      rintro (_ | i) (_ | j) n
      exacts [(n rfl).elim, Set.disjoint_sdiff_left.mono_right (Set.subset_iUnion S j), Set.disjoint_sdiff_right.mono_left (Set.subset_iUnion S i),
        d (by simpa using n)])
    oK (sub_pos.1 q0) (by rintro (_ | i) <;> dsimp <;> positivity) <| by
      rintro (_ | i)
      · exact .of_le cg Set.sdiff_subset (by rwa [Option.elim_none, Set.sdiff_sdiff_cancel_left all]) l₀ y₀
      obtain ⟨o, l, y⟩ := j i
      rw [abs_le] at y
      refine e ▸ .of_share (Z := hallSub (S i) ⊤ r ⊤ K) cg Set.sdiff_subset oK (On.inter (oJ i) o)
        (On.inter (hallSub_on (by simp) (by simp) (On.inr oK)) (hallSub_off (by simp))) l (sub_pos.1 q0) (by linarith) (by positivity) ?_
      replace h := h i
      rw [hallRank] at h; generalize hallSub (S i) ⊤ r ⊤ K = Z at h
      have y0 : 0 < 1 - rk (J i) := by linarith [rk_mono l]
      have b1 : exc Z (J i) / (1 - rk (J i)) ≤ 1 := (div_le_one y0).2 (sub_le_sub_right (rk_le_one _) _)
      have b0 := div_nonneg (exc_nonneg Z (J i)) y0.le
      have eb := div_mul_cancel₀ (exc Z (J i)) y0.ne'
      have ea := div_mul_cancel₀ (exc Z K) q0.ne'
      generalize exc Z (J i) / _ = b at *; generalize exc Z K / _ = a at *
      simp at h; rw [exc] at eb
      have k : ε / 4 * (u * r) ≤ (b - a) * (1 - rk K) := by
        linear_combination h - r * eb + ea + r * rk_mono (le_sup_left : Z ≤ Z ⊔ J i) + 2 * (u * r) * σε + 2 * σ * (u * r) * b0 +
          mul_le_mul_of_nonneg_left (show 1 - rk K - 2 * σ * (u * r) ≤ r * (1 - rk (J i)) by linear_combination q.2 + r * y.1) (sub_nonneg.2 b1)
      exact le_of_mul_le_mul_right (by linear_combination k + ε / 8 * q.2 + ε / 8 * (u * r) * σ1) q0
  simp only [Fintype.prod_option, Option.elim, prod_const, card_univ, Fintype.card_fin] at this
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_le_mul_iff_right₀ q0, pow_le_pow_iff_left₀ (by positivity) (by positivity) n0.ne',
    div_le_iff₀ (by positivity)] at this
  nlinarith

end SteinbergRankThree.Gauss.LoomisWhitneyProductFibre
