import Gln.GaussianModel.MaassForms.Variety.StableHull.CorankInOneField
import Gln.GaussianModel.MaassForms.Variety.Hull.Family

noncomputable section
namespace RankTwoForms.Change
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Petridis Filter Topology

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {P V J : Sys Ω} {L : ℝ}

private theorem exists_tames (r : k.Rich) (o : P.Over k ⊤) (v : V.Over k ⊤) (h : J.IsSub k (P * V)) : ∃ (K : ℝ → Sys Ω) (ρ : ℝ → ℝ), ∀ t,
    (K t).IsSub k P ∧ Petridis.Tame k V J.rank t (K t) ∧ 0 ≤ ρ t ∧ ρ t + t * (P.size - (K t).size) ≤ (P * V).size - J.size ∧
      (∀ s, ρ t - t * (K t).size ≤ ρ s - t * (K s).size) ∧ ∀ M : Sys Ω, M.Over k ⊤ → ∀ Λ, 0 ≤ Λ →
        (P * V * M).raw k Λ ≤ (K t * V * M).raw k Λ + Λ * (J.rank * M.rank) + ((P * V).size - J.size - ρ t) * M.size := by
  obtain ⟨Q, B, N, A, U, u, q, b, n, a, rfl, rfl⟩ := Sys.exists_pair V P
  rw [sys_mul_of_disjoint disjoint_compl_left n a q b] at h ⊢
  obtain ⟨J, kj, le, rfl⟩ := Sys.isSub_sys_iff.1 h
  obtain ⟨W, w, n₁, a₁, j₁⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on J)))
  have s : (W ∩ Uᶜ).Countable := w.mono Set.inter_subset_left
  have j : On (W ∩ Uᶜ ∪ U) J := On.mono j₁ (by grind)
  choose X x m using exists_best k s u (On.inter n₁ n) q j
  refine ⟨fun t => Maass.sys (X t) A, fun t => exc (X t ⊓ Q) J, fun t => ⟨Sys.isSub_sys (m t).mem.1 (m t).mem.2.2 _, ?_, exc_nonneg .., ?_, fun t' => ?_, fun M o Λ l => ?_⟩⟩
  · simpa using tame_of_best r s u (disjoint_compl_left.mono_left Set.inter_subset_right) (On.inter a₁ a) q b j (Sys.over_sys.1 v).1 kj (x t) (m t)
  · have := (m t).le (Y := N) ⟨(Sys.over_sys.1 o).1, n, le_rfl⟩
    simp only [scaledRankSubExcess, Sys.size_sys, excess_of_ge₂ le] at this ⊢; linarith
  · have := (m t).le (m t').mem
    simp only [scaledRankSubExcess, Sys.size_sys] at this ⊢; linarith
  rw [sys_mul_of_disjoint disjoint_compl_left (m t).mem.2.1 a q b]
  refine (Sys.raw_mul_le_add_excess l _ (J ⊔ X t ⊓ Q) _ M).trans (add_le_add ?_ ?_)
  · obtain ⟨C, D, R, h₁, h₂, h₃, -, c, d, rfl⟩ := M.exists_apart₄ J (X t ⊓ Q) (A ⊔ B) ⊥
    rw [sys_mul (Class.sup _ h₁ h₂) h₃ c d, sys_mul h₂ h₃ c d, (On.indep_compl h₁ c).sup_inf (On.indep_compl h₂ c), Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull,
      Sys.rank_sys, Sys.rank_sys, ← excess_inf_sup_of_on_compl₂ h₁ h₃ c d, add_comm]
    exact (unnormalisedHull_sup_le l ..).trans (add_le_add (unnormalisedHull_le_mul (Class.inf _ kj (Sys.over_sys.1 o).1) l) le_rfl)
  · simp [Hulls.exc_sup_eq_sub_of_le (inf_le_inf_right Q (m t).mem.2.2), excess_of_ge₂ le]

structure IsFlag (k : SubField Ω) (P V : Sys Ω) (c z : ℝ) (σ d ρ : ℝ → ℝ) (θ : ℝ) : Prop where
  share : σ θ ∈ Set.Icc 0 1
  corank : 0 ≤ d θ
  nonneg : 0 ≤ ρ θ
  total : ρ θ + θ * d θ ≤ c
  min (s) : ρ θ + θ * d θ ≤ ρ s + θ * d s
  hull {Λ} : 0 ≤ Λ → P.hull k Λ ≤ d θ + Λ * σ θ
  lower {M : Sys Ω} {μ Λ} : M.Over k ⊤ → 0 ≤ μ → μ ≤ Λ → σ θ * ((M * V).hull k (θ * Λ) - θ * μ) ≤ θ * ((P * M).hull k Λ - (P * M).hull k μ + z * Λ)
  upper {M : Sys Ω} {C Λ} : M.Over k ⊤ → M.size ≤ C * M.rank → 0 ≤ Λ → (P * M * V).hull k (θ * Λ) ≤ θ * ((P * M).hull k Λ + 2 * z * Λ) + (c - ρ θ) * C

theorem exists_isFlag (r : k.Rich) (o : P.Over k ⊤) (v : V.Over k ⊤) (l : 0 < L) :
    ∃ σ d ρ, ∀ θ > 0, IsFlag k P V ((P * V).hull k L) ((P * V).hull k L / L) σ d ρ θ := by
  obtain ⟨J, j, e, -⟩ := Sys.exists_minimiser (o.mul v).source l.le
  obtain ⟨K, ρ, h⟩ := exists_tames r o v j
  have p := o.pos
  have q := v.pos
  rw [(o.mul v).raw_eq_rank_mul_hull, Sys.rank_mul] at e
  generalize (P * V).hull k L = c at e
  have jc : (P * V).size - J.size ≤ P.rank * V.rank * c := by linarith [mul_nonneg l.le J.rank_nonneg]
  have jz : J.rank ≤ P.rank * V.rank * (c / L) := by rw [← mul_div_assoc, le_div_iff₀ l]; linarith [j.size_le]
  generalize c / L = z at jz
  refine ⟨fun θ => (K (θ * V.rank)).rank / P.rank, fun θ => (P.size - (K (θ * V.rank)).size) / P.rank, fun θ => ρ (θ * V.rank) / (P.rank * V.rank), fun θ t => ?_⟩
  obtain ⟨s, tame, r0, total, min, ext⟩ := h (θ * V.rank)
  have key {M : Sys Ω} {Λ} (m : M.Over k ⊤) (l : 0 ≤ Λ) :
      (K (θ * V.rank) * M * V).raw k (θ * Λ) ≤ θ * V.rank * ((K (θ * V.rank) * M).raw k Λ + P.rank * M.rank * z * Λ) := by
    have km := Sys.source_mem_mul s.source m.source
    obtain ⟨Y, y, e, -⟩ := Sys.exists_minimiser km l
    have l' := mul_nonneg t.le l
    have a := tame M Y m y _ l'
    have b := Sys.raw_le_mul_rank (Sys.source_mem_mul y.source v.source) l'
    rw [Sys.rank_mul_hull (Sys.source_mem_mul km v.source) l', Sys.rank_mul_hull (Sys.source_mem_mul y.source v.source) l'] at a
    rw [Sys.rank_mul] at b
    rw [e]; linarith [mul_le_mul_of_nonneg_left jz (mul_nonneg l' m.pos.le)]
  refine ⟨⟨div_nonneg (Sys.rank_nonneg _) p.le, (div_le_one p).2 s.rank_le⟩, div_nonneg (sub_nonneg.2 s.size_le) p.le, by positivity, ?_, fun u => ?_, fun l => ?_,
    fun {M μ Λ} m l l' => ?_, fun {M C Λ} m b l => ?_⟩
  · generalize K (θ * V.rank) = X, ρ (θ * V.rank) = x at total; field_simp; linarith
  · have := min (u * V.rank)
    generalize K (θ * V.rank) = X, ρ (θ * V.rank) = x, K (u * V.rank) = Y, ρ (u * V.rank) = y at this; field_simp; linarith
  · have := o.raw_eq_rank_mul_hull _ ▸ s.cost_raw_le_size_sub_add_mul_rank l
    generalize K (θ * V.rank) = X at this; field_simp; linarith
  · have l₁ := mul_nonneg t.le (l.trans l')
    have a := key m (l.trans l')
    have b := Sys.unnormalizedHull_le_mul r (m.mul v).source s.source l₁
    have d := (s.mul_right m.source).unnormalisedHull_sub_le (o.mul m).source l l'
    have f := Sys.raw_le_mul_rank (Sys.source_mem_mul s.source m.source) l
    rw [mul_comm (M * V), ← mul_assoc] at b
    simp only [(m.mul v).raw_eq_rank_mul_hull, (o.mul m).raw_eq_rank_mul_hull, Sys.rank_mul] at b d f
    rw [div_mul_eq_mul_div, div_le_iff₀ p, ← mul_le_mul_iff_right₀ (mul_pos m.pos q)]
    linarith [mul_le_mul_of_nonneg_left (add_le_add d f) (mul_pos t q).le]
  · have a := key m l
    have d := ext M m _ (mul_nonneg t.le l)
    have f := (s.mul_right m.source).raw_le_raw l
    rw [mul_right_comm P, mul_right_comm _ V M] at d
    simp only [((o.mul m).mul v).raw_eq_rank_mul_hull, (o.mul m).raw_eq_rank_mul_hull, Sys.rank_mul] at d f
    have g : ((P * V).size - J.size - ρ (θ * V.rank)) * M.size ≤ (P.rank * V.rank * c - ρ (θ * V.rank)) * (C * M.rank) :=
      mul_le_mul (by linarith) b (m.pos.le.trans M.rank_le_size) (by linarith [mul_nonneg (mul_pos t q).le (sub_nonneg.2 s.size_le)])
    rw [← sub_le_iff_le_add', sub_div' (mul_pos p q).ne', div_mul_eq_mul_div, le_div_iff₀ (mul_pos p q), ← mul_le_mul_iff_right₀ m.pos]
    linarith [mul_le_mul_of_nonneg_left f (mul_pos t q).le, mul_le_mul_of_nonneg_left jz (mul_nonneg (mul_nonneg t.le l) m.pos.le)]

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {P V : ∀ n, Sys (Ω n)} {κ r : I → ℝ} {L : ℝ}

variable (𝓕) in
structure IsFlags (P V : ∀ n, Sys (Ω n)) (κ r : I → ℝ) (c z : ℝ) (σ d ρ : ℝ → ℝ) (θ : ℝ) : Prop where
  corank : 0 ≤ d θ
  nonneg : 0 ≤ ρ θ
  total : ρ θ + θ * d θ ≤ c
  min {s} : 0 < s → ρ θ + θ * d θ ≤ ρ s + θ * d s
  hull {Λ} : 0 ≤ Λ → 𝓕.hullIn P κ Λ ≤ d θ + Λ * σ θ
  lower {M} {u : I → ℝ} {μ Λ} : 𝓕.Over M → (∀ n, 0 < u n) → 0 ≤ μ → μ ≤ Λ →
    σ θ * (𝓕.hullIn (M * V) (fun n => u n * r n) (θ * Λ) - θ * μ) ≤ θ * (𝓕.hullIn (P * M) u Λ - 𝓕.hullIn (P * M) u μ + z * Λ)
  upper {M C Λ} : 𝓕.Over M → (∀ᶠ n in 𝓕.𝒰, (M n).size ≤ C * (M n).rank) → 0 ≤ Λ →
    𝓕.hullIn (P * M * V) (fun n => κ n * r n) (θ * Λ) ≤ θ * (𝓕.hullIn (P * M) κ Λ + 2 * z * Λ) + (c - ρ θ) * C

open Varieties in
theorem exists_isFlags (o : 𝓕.Over P) (v : 𝓕.Over V) (p : ∀ n, 0 < κ n) (q : ∀ n, 0 < r n) (l : 0 < L) : letI c := 𝓕.hullIn (P * V) (fun n => κ n * r n) L
    ∃ σ d ρ, ∀ θ > 0, IsFlags 𝓕 P V κ r c (c / L) σ d ρ θ := by
  have pq n := mul_pos (p n) (q n)
  have tc := tendsto_hullIn (o.mul v) pq l.le
  obtain ⟨σ, h⟩ := ((o.and v).mono fun n h => exists_isFlag (𝓕.term n).rich h.1.top h.2.top (mul_pos l (pq n))).choice
  obtain ⟨d, h⟩ := h.choice
  obtain ⟨ρ, h⟩ := h.choice
  replace h {θ : ℝ} (t : 0 < θ) := h.mono fun n h => h _ (mul_pos t (q n))
  have total {θ : ℝ} (t : 0 < θ) : ∀ᶠ n in 𝓕.𝒰, ρ n (θ * r n) / (κ n * r n) + θ * (d n (θ * r n) / κ n) ≤
      ((P * V) n).hull (𝓕.const n) (L * (κ n * r n)) / (κ n * r n) := (h t).mono fun n h => by
    convert div_le_div_of_nonneg_right h.total (pq n).le using 1
    have := q n; field_simp
  have mem {θ : ℝ} (t : 0 < θ) : ∀ᶠ n in 𝓕.𝒰, ρ n (θ * r n) / (κ n * r n) ∈ Set.Icc 0 L ∧ d n (θ * r n) / κ n ∈ Set.Icc 0 (L / θ) := by
    filter_upwards [h t, total t, (o.mul v).hull_mem pq l.le] with n h a b
    have x := div_nonneg h.nonneg (pq n).le
    have y := div_nonneg h.corank (p n).le
    exact ⟨⟨x, by linarith [b.2, mul_nonneg t.le y]⟩, y, (le_div_iff₀ t).2 (by linarith [b.2])⟩
  have ts {θ : ℝ} (t : 0 < θ) := 𝓕.tendsto_lim ((h t).mono fun _ h => h.share)
  have tr {θ : ℝ} (t : 0 < θ) := 𝓕.tendsto_lim ((mem t).mono fun _ h => h.1)
  have td {θ : ℝ} (t : 0 < θ) := 𝓕.tendsto_lim ((mem t).mono fun _ h => h.2)
  refine ⟨fun θ => 𝓕.lim fun n => σ n (θ * r n), fun θ => 𝓕.lim fun n => d n (θ * r n) / κ n, fun θ => 𝓕.lim fun n => ρ n (θ * r n) / (κ n * r n), fun θ t =>
    ⟨ge_of_tendsto (td t) ((mem t).mono fun _ h => h.2.1), ge_of_tendsto (tr t) ((mem t).mono fun _ h => h.1.1),
      le_of_tendsto_of_tendsto ((tr t).add ((td t).const_mul θ)) tc (total t), fun {s} z => ?_, fun {Λ} z => ?_, fun {M u μ Λ} m w z le => ?_, fun {M C Λ} m b z => ?_⟩⟩
  · refine le_of_tendsto_of_tendsto ((tr t).add ((td t).const_mul θ)) ((tr z).add ((td z).const_mul θ)) ((h t).mono fun n h => ?_)
    have := q n
    convert div_le_div_of_nonneg_right (h.min (s * r n)) (pq n).le using 1 <;> field_simp
  · refine le_of_tendsto_of_tendsto (tendsto_hullIn o p z) ((td t).add ((ts t).const_mul Λ)) ((h t).mono fun n h => ?_)
    have := p n
    refine (div_le_div_of_nonneg_right (h.hull (mul_nonneg z (p n).le)) (p n).le).trans_eq (by field_simp)
  · refine le_of_tendsto_of_tendsto ((ts t).mul ((tendsto_hullIn (m.mul v) (fun n => mul_pos (w n) (q n)) (mul_nonneg t.le (z.trans le))).sub_const _))
      ((((tendsto_hullIn (o.mul m) w (z.trans le)).sub (tendsto_hullIn (o.mul m) w z)).add ((tc.div_const L).mul_const Λ)).const_mul θ) ?_
    filter_upwards [h t, m] with n h m
    have := p n; have := q n; have := w n
    have := div_le_div_of_nonneg_right (h.lower m.top (mul_nonneg z (w n).le) (mul_le_mul_of_nonneg_right le (w n).le)) (mul_pos (w n) (q n)).le
    rw [show θ * r n * (Λ * u n) = θ * Λ * (u n * r n) by ring] at this
    convert this using 1 <;> simp only [Pi.mul_apply, Varieties.const] <;> field_simp
  · refine le_of_tendsto_of_tendsto (tendsto_hullIn ((o.mul m).mul v) pq (mul_nonneg t.le z))
      ((((tendsto_hullIn (o.mul m) p z).add (((tc.div_const L).const_mul 2).mul_const Λ)).const_mul θ).add ((tc.sub (tr t)).mul_const C)) ?_
    filter_upwards [h t, m, b] with n h m b
    have := p n; have := q n
    have := div_le_div_of_nonneg_right (h.upper m.top b (mul_nonneg z (p n).le)) (pq n).le
    rw [show θ * r n * (Λ * κ n) = θ * Λ * (κ n * r n) by ring] at this
    exact this.trans_eq (by simp only [Pi.mul_apply, Varieties.const]; field_simp)

end RankTwoForms.Change
