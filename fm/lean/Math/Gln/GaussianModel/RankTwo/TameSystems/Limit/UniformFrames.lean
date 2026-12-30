import Gln.GaussianModel.MaassForms.Variety.StableHull.Main

namespace Maass.Varieties.Limit
open GaussianFoundations GaussianFoundations.Galois Filter Topology Yomdin
open Stable hiding exists_hullIn_lt_one_add_mul_prod exists_corankDominated

variable {ε : ℝ}

theorem exists_hullIn_mul_lt (ι : Type) [Fintype ι] {L : ℝ} (l : 0 < L) (e : 0 < ε) : ∃ δ > 0, ∀ {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω ι)
    {X Z κ a} {b : ι → ℝ}, 𝓕.Absorbed (X * Z) κ → (∀ n, 0 < κ n) →
    𝓕.Even X a → 𝓕.Rational Z → (∀ i, 0 < b i ∧ a i ≤ (1 + δ) * b i ∧ 𝓕.deg Z i ≤ δ * b i) →
      𝓕.hullIn (X * Z) κ (L * ∏ i, b i) < (1 + ε) * ∏ i, b i := by
  obtain ⟨σ, s0, s⟩ := exists_pos_mul_lt e L
  obtain ⟨δ, d0, d⟩ := Degree.exists_small (fun δ => (1 + δ + δ / σ) ^ Fintype.card ι + L * σ) (b := 1 + ε) (by simpa)
  refine ⟨δ, d0, fun {I Ω _ _} 𝓕 {X Z κ a b} h p x z le => ?_⟩
  have b0 := Finset.prod_pos (s := .univ) fun i _ => (le i).1
  have o := x.over.mul z.over
  have q : ∏ i, (a i + 𝓕.deg Z i / σ) ≤ (1 + δ + δ / σ) ^ Fintype.card ι * ∏ i, b i := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    gcongr with i
    · exact fun i _ => add_nonneg (x.nonneg i) (div_nonneg (deg_nonneg ..) s0.le)
    · linear_combination (le i).2.1 + (le i).2.2 / σ
  have q0 : 0 ≤ (1 + δ + δ / σ) ^ Fintype.card ι * ∏ i, b i := by positivity
  linear_combination h.even_mul p x z s0 q (le_add_of_nonneg_right (mul_pos l b0).le) +
    hullIn_mono o p (mul_pos l b0).le (le_add_of_nonneg_left q0) + Varieties.hullIn_le o p q0 + d * ∏ i, b i

theorem exists_uniform_frame_bound (ι : Type) [Fintype ι] [DecidableEq ι] (e : 0 < ε) : ∃ δ > 0, ∀ {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω ι)
    (s : Finset ι) {T κ a S κ' b Z}, 𝓕.IsPad T κ a → 𝓕.IsPad S κ' b → 𝓕.Rational Z →
    𝓕.Absorbed (S * T * Z) κ' → (∀ i ∈ s, b i ≤ δ * a i ∧ 𝓕.deg Z i ≤ δ * a i) → (∀ i ∉ s, a i ≤ δ * b i ∧ 𝓕.deg Z i ≤ δ * b i) →
      CorankDominated 𝓕 T (fun n => κ n * ∏ i ∈ sᶜ, a i) (S * Z) (fun n => κ' n * ∏ i ∈ sᶜ, b i) ε := by
  obtain ⟨η, e0, e1, e2⟩ : ∃ η > 0, η ≤ (1 / 2 : ℝ) ∧ η ≤ ε / 9 := ⟨_, by positivity, min_le_left _ (ε / 9), min_le_right ..⟩
  have p1 : (1 : ℝ) ≤ Fintype.card ι + 1 := by simp
  generalize eP : (Fintype.card ι + 1 : ℝ) = P at p1
  obtain ⟨L, l, big⟩ : ∃ L > 0, 2 * P = (η ^ 2) ^ 2 * L := ⟨2 * P / (η ^ 2) ^ 2, by positivity, by field⟩
  obtain ⟨δ, d0, few⟩ := exists_hullIn_mul_lt ι l (pow_pos e0 2)
  refine ⟨δ, d0, fun {I Ω _ _} 𝓕 s T κ a S κ' b Z t t' z ab free frozen => ?_⟩
  have a0 (s) := Finset.prod_pos (s := s) fun i _ => t.pos i
  have b0 (s) := Finset.prod_pos (s := s) fun i _ => t'.pos i
  have ot := t.box.even.over
  have os := t'.box.even.over
  refine ⟨ot, os.mul z.over, fun n => mul_pos (t.unit_pos n) (a0 _), fun n => mul_pos (t'.unit_pos n) (b0 _), ?_⟩
  have few := few 𝓕 (b := s.piecewise a b) ab t'.unit_pos (t'.box.mul t.box).even z fun i => by
    by_cases m : i ∈ s <;> simp only [Finset.piecewise, m, ↓reduceIte, Pi.add_apply]
    exacts [⟨t.pos i, by linarith [(free i m).1], (free i m).2⟩, ⟨t'.pos i, by linarith [(frozen i m).1], (frozen i m).2⟩]
  rw [Finset.prod_piecewise, Finset.univ_inter, ← Finset.compl_eq_univ_sdiff] at few
  obtain ⟨M, m, om, m0, hi, lo⟩ := exists_free t s
  rw [eP] at lo
  have lt : 1 - η ^ 2 < 1 := sub_lt_self _ (by positivity)
  have := a0 s; have := a0 sᶜ; have := b0 s; have := b0 sᶜ; have := b0 .univ
  have tm {Λ} (l : 0 ≤ Λ) := tendsto_hullIn (ot.mul om) (fun n => mul_pos (t.unit_pos n) (m0 n)) l
  have inc := (tm (Λ := 2 * P * ∏ i ∈ sᶜ, a i) (by positivity)).sub (tm (a0 sᶜ).le)
  rw [hi _ (le_mul_of_one_le_left (a0 _).le (by linarith)), sub_self] at inc
  filter_upwards [ot, os, z.over, om, eventually_le_hull ot t.unit_pos (a0 _).le ((mul_lt_of_lt_one_left (a0 _) lt).trans_eq t.full.symm),
    eventually_hull_le ((os.mul ot).mul z.over) t'.unit_pos (by positivity) few, inc.eventually_le_const (show 0 < (η ^ 2) ^ 2 * ∏ i ∈ sᶜ, a i by positivity),
    eventually_le_hull (os.mul om) (fun n => mul_pos (t'.unit_pos n) (div_pos (m0 n) (b0 s))) (by positivity)
      ((mul_lt_of_lt_one_left (b0 _) lt).trans_le (lo t'))] with n ot os oz om full few hi lo N K o k Λ l
  have r := (𝓕.term n).rich
  have ov := (os.mul oz).top
  have := t.unit_pos n; have := t'.unit_pos n; have := m0 n
  rw [← sub_div, div_le_iff₀ (by positivity), sub_le_iff_le_add'] at hi
  simp only [Pi.mul_apply, ← Finset.prod_mul_prod_compl s] at full few hi lo ⊢
  obtain ⟨X, ζ, x, z, large, h⟩ := Petridis.exists_large_tame (ρ := (κ' n * ∏ i ∈ sᶜ, b i) / (κ n * ∏ i ∈ sᶜ, a i))
    (u := (∏ i ∈ s, a i) * (∏ i ∈ sᶜ, a i) * κ n) (v := (∏ i ∈ sᶜ, a i) * (κ n * m n)) r ot.top ov om.top e0 e1
    (by positivity) (by positivity) (by positivity) p1 big.le (by linear_combination full)
    (by rw [mul_left_comm (T n), ← mul_assoc (S n)]; convert few using 1; (congr 1); all_goals field)
    (by rw [mul_left_comm (M n), ← mul_assoc (S n)]
        convert lo.trans (Sys.hull_le_mul r (os.mul om).source oz (by positivity)) using 1; field; congr 1; field)
    (by simpa only [mul_assoc] using hi)
  have key := h.hull_le r x ot.top ov (by positivity) (by positivity) large o k l
  rw [mul_comm N, mul_comm K] at key
  obtain c | c := le_total ((κ' n * ∏ i ∈ sᶜ, b i) / (κ n * ∏ i ∈ sᶜ, a i) * (((T n * N).size - K.size) / (T n * N).rank)) Λ
  · linear_combination key + η * c + Λ * z + 9 * Λ * e2
  · linear_combination c + (ov.mul o).hull_le l + Λ * e.le +
      mul_nonneg (div_nonneg K.rank_nonneg (T n * N).rank_nonneg) (Sys.hull_nonneg (X := S n * Z n * K) (k := 𝓕.const n) l)

theorem exists_widths {ε : ℝ} (e : 0 < ε) : ∃ δ > 0, ∀ {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω (Fin 2)) {X V} {a b Λ : ℝ},
    𝓕.Over X → (𝓕.Box V fun _ => b) → 0 < a → 0 ≤ Λ → (a ≤ δ * b → 𝓕.hullAt X (fun _ => a) Λ ≤ 𝓕.hull (V * X) Λ + ε * Λ) ∧
      (b ≤ δ * a → 𝓕.hull (V * X) Λ ≤ 𝓕.hullAt X (fun _ => a) Λ + ε * Λ) := by
  refine (exists_uniform_frame_bound (Fin 2) e).imp fun δ ⟨d, h⟩ => ⟨d, fun {I Ω _ _} 𝓕 {X V a b Λ} x v p l => ?_⟩
  have o := v.even.over.mul x
  rw [← hullOver_univ o l]
  refine ⟨fun le => ge_of_tendsto ((tendsto_hullOver .univ o l).add_const _) ((eventually_absorbed_sys_mul _ v.even.over).mono fun T ab => ?_), fun le => ?_⟩
  · have t := T.isPad_mul v ab
    obtain ⟨S, κ, s, k⟩ := exists_isPad (X := fun j : Bool => cond j X (T.sys * V)) (Bool.rec t.box.even.over x) fun _ : Fin 2 => p
    rw [← show _ = 𝓕.hullAt X _ Λ from (k true).2 Λ l, ← mul_assoc]
    simpa using (h 𝓕 .univ t s .one (by simpa using (k false).1) (fun i _ => ⟨le.trans (by gcongr; exact le_add_of_nonneg_left (T.width_pos i).le),
      (deg_one i).trans_le (mul_pos d (t.pos i)).le⟩) (by simp)).hullIn_le x l
  obtain ⟨S, κ, s, k⟩ := exists_isPad (fun _ : Unit => x) fun _ : Fin 2 => p
  refine le_of_tendsto (tendsto_hullOver .univ o l) ?_
  filter_upwards [eventually_absorbed_sys_mul _ (s.box.even.over.mul v.even.over), eventually_width_le_of_mem _ (mul_pos d p)] with T ab w
  simpa [mul_assoc, (k ()).2 Λ l] using (h 𝓕 .univ s T.isPad v.even.rational (by rwa [mul_assoc]) (fun i m => ⟨w i m, by rwa [v.even.deg_eq]⟩) (by simp)).hullIn_le x l

end Maass.Varieties.Limit
