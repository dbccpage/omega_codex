import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Basic

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve

open NumberField Finset ComplexConjugate
open FractionalIdeal (spanSingleton)
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F] {𝔮 𝔪 𝔫 𝔡 𝔞 : Ideal (𝓞 F)} {γ : F} {k : (InfinitePlace F → ℝ) → ℂ}

theorem scale_le : spanSingleton (𝓞 F)⁰ γ * 𝔫 ≤ 𝔮 ↔ ∀ b ∈ 𝔫, ∃ a ∈ 𝔮, a = γ * b := by
  simp [FractionalIdeal.spanSingleton_mul_le_iff, FractionalIdeal.mem_coeIdeal]

theorem absNorm_scale (h : spanSingleton (𝓞 F)⁰ γ * 𝔫 = 𝔪) : 𝔪.absNorm = (∏ w : InfinitePlace F, w γ ^ w.mult) * 𝔫.absNorm := by
  simpa [InfinitePlace.prod_eq_abs_norm, FractionalIdeal.coeIdeal_absNorm] using congr((FractionalIdeal.absNorm $h : ℝ)).symm

theorem Links.ne_zero (h : Links 𝔮 𝔪 𝔫 γ) (m : 𝔪 ≠ ⊥) : γ ≠ 0 := by rintro rfl; simpa [m] using h.1.symm

@[simp] theorem links_one : Links 𝔮 𝔪 𝔫 1 ↔ 𝔪 = 𝔫 := by simp [Links, FractionalIdeal.coeIdeal_inj, FractionalIdeal.zero_le, eq_comm]

theorem links_bot (n : 𝔫 ≠ ⊥) : Links ⊥ 𝔪 𝔫 γ ↔ γ = 1 ∧ 𝔪 = 𝔫 := by
  by_cases h : γ = 1; simp [h]
  simp [Links, h, n, FractionalIdeal.le_zero_iff, FractionalIdeal.spanSingleton_eq_zero_iff, sub_eq_zero]

theorem links_mul (h : 𝔡 ≠ ⊥) : Links (𝔡 * 𝔮) (𝔡 * 𝔪) (𝔡 * 𝔫) γ ↔ Links 𝔮 𝔪 𝔫 γ := by
  have := (FractionalIdeal.zero_le _).lt_of_ne' ((FractionalIdeal.coeIdeal_ne_zero (K := F)).2 h)
  simp [Links, mul_left_comm (spanSingleton ..), h, this]

theorem Links.exists_ideal (h : Links 𝔮 𝔪 𝔫 γ) : ∃ 𝔨 : Ideal (𝓞 F), spanSingleton (𝓞 F)⁰ (γ - 1) * 𝔫 = 𝔨 ∧ ∀ 𝔯, Links 𝔯 𝔪 𝔫 γ ↔ 𝔯 ∣ 𝔨 := by
  obtain ⟨𝔨, e⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 (h.2.trans FractionalIdeal.coeIdeal_le_one)
  exact ⟨𝔨, e.symm, by simp [Links, h.1, ← e, Ideal.dvd_iff_le]⟩

theorem Links.sub_mem (h : Links 𝔮 𝔪 𝔫 γ) {x y : 𝓞 F} (i : x ∈ 𝔫) (e : y = γ * x) : y - x ∈ 𝔮 := by
  obtain ⟨u, m, k⟩ := scale_le.1 h.2 x i
  convert m; ext; push_cast [e, k]; ring

theorem Links.sup_eq (h : Links 𝔮 𝔪 𝔫 γ) : 𝔪 ⊔ 𝔮 = 𝔫 ⊔ 𝔮 := by
  refine le_antisymm (sup_le (fun y j => ?_) le_sup_right) (sup_le (fun x i => ?_) le_sup_right)
  · obtain ⟨_, ⟨x, i, rfl⟩, e⟩ := FractionalIdeal.mem_singleton_mul.1 (h.1.ge (FractionalIdeal.mem_coeIdeal_of_mem _ j))
    simpa using Submodule.add_mem_sup i (h.sub_mem i e)
  obtain ⟨y, j, e⟩ := scale_le.1 h.1.le x i
  simpa using Submodule.sub_mem_sup j (h.sub_mem i e)

theorem finite_links (n : 𝔫 ≠ ⊥) (R : ℝ) : {γ | Links 𝔮 𝔪 𝔫 γ ∧ ∀ w : InfinitePlace F, w γ ≤ R}.Finite := by
  obtain ⟨ν, i, z⟩ := 𝔫.ne_bot_iff.1 n
  obtain ⟨C, c⟩ := Finite.exists_le fun w : InfinitePlace F => R * w ν
  refine ((Automorphic.Family.ball F C).finite_toSet.image fun μ : 𝓞 F => (μ / ν : F)).subset fun γ ⟨l, b⟩ => ?_
  obtain ⟨μ, -, e⟩ := scale_le.1 l.1.le ν i
  exact ⟨μ, Automorphic.Family.mem_ball.2 fun w => by grw [e, map_mul, b w, c], by simp [e, z]⟩

theorem exists_bound_of_compact (h : HasCompactSupport k) : ∃ R, ∀ γ : F, (k fun w => Real.log (w γ)) ≠ 0 → ∀ w : InfinitePlace F, w γ ≤ R :=
  have ⟨R, le⟩ := h.isBounded.exists_norm_le
  ⟨Real.exp R, fun γ z w => Real.le_exp_of_log_le ((Real.le_norm_self _).trans
    ((norm_le_pi_norm (fun w : InfinitePlace F => Real.log (w γ)) w).trans (le _ (subset_tsupport _ z))))⟩

theorem links_iff {ν : 𝓞 F} (z : ν ≠ 0) (o : ν - 1 ∈ 𝔮) (e : 𝔫 * 𝔞 = .span {ν}) :
    Links 𝔮 𝔪 𝔫 γ ↔ ∃ μ : 𝓞 F, μ = γ * ν ∧ 𝔪 * 𝔞 = .span {μ} ∧ μ - 1 ∈ 𝔮 := by
  have i : ν ∈ 𝔫 := Ideal.dvd_span_singleton.1 ⟨_, e.symm⟩
  have key {μ : 𝓞 F} (h : μ = γ * ν) : spanSingleton (𝓞 F)⁰ γ * 𝔫 = 𝔪 ↔ 𝔪 * 𝔞 = .span {μ} := by
    rw [← mul_left_inj' ((FractionalIdeal.coeIdeal_ne_zero (K := F)).2 (GaussianFoundations.Statement.Hecke.ne_bot_of_mul e z).2), mul_assoc,
      ← FractionalIdeal.coeIdeal_mul, e, ← FractionalIdeal.coeIdeal_inj (K := F), eq_comm]
    simp [FractionalIdeal.spanSingleton_mul_spanSingleton, ← h]
  refine ⟨fun l => ?_, fun ⟨μ, h, s, m⟩ => ⟨(key h).2 s, scale_le.2 fun x i => ?_⟩⟩
  · obtain ⟨μ, -, h⟩ := scale_le.1 l.1.le ν i
    exact ⟨μ, h, (key h).1 l.1, by simpa using add_mem (l.sub_mem i h) o⟩
  obtain ⟨y, -, k⟩ := scale_le.1 ((key h).2 s).le x i
  exact ⟨(μ - 1) * x - (ν - 1) * y, sub_mem (𝔮.mul_mem_right _ m) (𝔮.mul_mem_right _ o), by push_cast [k, h]; ring⟩

theorem link_diagonal (h : ∀ γ ≠ 1, Links 𝔮 𝔪 𝔫 γ → (k fun w => Real.log (w γ)) = 0) : link k 𝔮 𝔪 𝔫 = if 𝔪 = 𝔫 then k 0 else 0 := by
  rw [link, tsum_eq_single 1 (by simpa using h)]; simp [Pi.zero_def]

theorem link_short (h : IsTest k) :
    ∃ C : ℝ, ∀ 𝔮 𝔪 𝔫 : Ideal (𝓞 F), 𝔪 ≠ ⊥ → C * 𝔫.absNorm < 𝔮.absNorm → link k 𝔮 𝔪 𝔫 = if 𝔪 = 𝔫 then k 0 else 0 := by
  obtain ⟨R, le⟩ := exists_bound_of_compact h.compact
  refine ⟨∏ w : InfinitePlace F, (R + 1) ^ w.mult, fun 𝔮 𝔪 𝔫 m lt => link_diagonal fun γ o l => not_not.1 fun z => lt.not_ge ?_⟩
  have n : 𝔫 ≠ ⊥ := by rintro rfl; simpa [m] using l.1.symm
  obtain ⟨𝔨, e, d⟩ := l.exists_ideal
  have : 𝔨 ≠ ⊥ := by rintro rfl; simp [n, FractionalIdeal.spanSingleton_eq_zero_iff, sub_eq_zero, o] at e
  grw [Automorphic.absNorm_le_of_dvd this ((d 𝔮).1 l), absNorm_scale e]
  gcongr with w
  grw [← le γ z w, ← w.norm_embedding_eq, map_sub, norm_sub_le]; simp [w.norm_embedding_eq]

theorem pair_bot (k X) (a b : Ideal (𝓞 F) → ℂ) : pair k X a b ⊥ = k 0 * ∑ 𝔫 ∈ ideals F X, a 𝔫 * conj (b 𝔫) / 𝔫.absNorm := by
  rw [pair, sum_comm, mul_sum]
  refine sum_congr rfl fun 𝔫 m => ?_
  have (𝔪 : Ideal (𝓞 F)) : link k ⊥ 𝔪 𝔫 = _ := link_diagonal (by simp +contextual [links_bot (mem_ideals.1 m).1])
  simp [this, m, div_mul_div_comm, ← Complex.ofReal_mul, mul_comm]

end SteinbergRankThree.Analysis.Sieve
