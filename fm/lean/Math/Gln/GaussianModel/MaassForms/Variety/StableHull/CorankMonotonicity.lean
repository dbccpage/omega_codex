import Gln.GaussianModel.MaassForms.Variety.StableHull.CorankInOneField
import Gln.GaussianModel.MaassForms.Variety.Yomdin.Main
import Gln.GaussianModel.MaassForms.Variety.Yomdin.Castelnuovo

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X K S T Z : ∀ n, Sys (Ω n)} {a b : ι → ℝ} {κ u v w : I → ℝ} {c ε σ Λ : ℝ}

namespace Stable
open Yomdin

theorem eventually_hull_le (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) (h : 𝓕.hullIn X κ Λ < c) :
    ∀ᶠ n in 𝓕.𝒰, (X n).hull (𝓕.const n) (Λ * κ n) ≤ c * κ n :=
  ((tendsto_hullIn x p l).eventually_le_const h).mono fun n => (div_le_iff₀ (p n)).1

theorem eventually_le_hull (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) (h : c < 𝓕.hullIn X κ Λ) :
    ∀ᶠ n in 𝓕.𝒰, c * κ n ≤ (X n).hull (𝓕.const n) (Λ * κ n) :=
  ((tendsto_hullIn x p l).eventually_const_le h).mono fun n => (le_div_iff₀ (p n)).1

variable (𝓕) in
structure Piece (K : ∀ n, Sys (Ω n)) (w : I → ℝ) (σ : ℝ) : Prop where
  share : Tendsto w 𝓕.𝒰 (𝓝 σ)
  alt : ∀ᶠ n in 𝓕.𝒰, w n = 0 ∨ (K n).Over (𝓕.const n) (𝓕.field n)

omit [∀ n, Complete (Ω n)] in
theorem piece_of_sub (x : 𝓕.Over X) (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n))
    (share : Tendsto (fun n => (K n).rank / (X n).rank) 𝓕.𝒰 (𝓝 σ)) : Piece 𝓕 K (fun n => (K n).rank / (X n).rank) σ :=
  ⟨share, by filter_upwards [x, k] with n x k using (K n).rank_nonneg.eq_or_lt'.imp (by simp [·]) (k.over x)⟩

theorem Piece.tendsto (k : Piece 𝓕 K w σ) (o : 𝓕.Over S) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) :
    Tendsto (fun n => w n * ((S n * K n).hull (𝓕.const n) (Λ * κ n) / κ n)) 𝓕.𝒰 (𝓝 (σ * 𝓕.hullIn (S * K) κ Λ)) := by
  obtain z | x := Ultrafilter.eventually_or.1 k.alt
  · obtain rfl := tendsto_nhds_unique (k.share.congr' z) tendsto_const_nhds
    exact tendsto_const_nhds.congr' (z.mono fun _ z => by simp [z])
  · exact k.share.mul (tendsto_hullIn (o.mul x) p l)

variable (𝓕) in
structure CorankDominated (T : ∀ n, Sys (Ω n)) (u : I → ℝ) (S : ∀ n, Sys (Ω n)) (v : I → ℝ) (ε : ℝ) : Prop where
  first : 𝓕.Over T
  second : 𝓕.Over S
  pos (n) : 0 < u n
  pos' (n) : 0 < v n
  le : ∀ᶠ n in 𝓕.𝒰, ∀ N K : Sys (Ω n), N.Over (𝓕.const n) ⊤ → K.IsSub (𝓕.const n) (T n * N) → ∀ Λ, 0 ≤ Λ →
    (S n * N).hull (𝓕.const n) Λ ≤ K.rank / (T n * N).rank * (S n * K).hull (𝓕.const n) Λ +
      v n / u n * (((T n * N).size - K.size) / (T n * N).rank) + ε * Λ

theorem CorankDominated.hullIn_le (h : CorankDominated 𝓕 T u S v ε) (x : 𝓕.Over X) (l : 0 ≤ Λ) : 𝓕.hullIn (S * X) v Λ ≤ 𝓕.hullIn (T * X) u Λ + ε * Λ := by
  refine le_of_tendsto_of_tendsto (tendsto_hullIn (h.second.mul x) h.pos' l) ((tendsto_hullIn (h.first.mul x) h.pos l).add_const _) ?_
  filter_upwards [h.le, h.first, h.second, x] with n le t s x
  have := h.pos n
  have := h.pos' n
  have := (t.mul x).pos
  obtain ⟨K, k, e, -⟩ := Sys.exists_minimiser (t.mul x).source (Λ := Λ * u n) (by positivity)
  have := K.rank_nonneg
  rw [(t.mul x).raw_eq_rank_mul_hull] at e
  simp only [Pi.mul_apply]
  grw [le _ K x.top k _ (by positivity), Sys.hull_le (X := S n * K) (Sys.source_mem_mul s.source k.source) (by positivity), eq_sub_of_add_eq e.symm]
  exact le_of_eq (by field)

theorem CorankDominated.hullIn_le_sub (h : CorankDominated 𝓕 T u S v ε) (x : 𝓕.Over X) (l : 0 ≤ Λ)
    (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (T n * X n) ∧ (T n * X n).size - (K n).size ≤ c * u n * (T n * X n).rank)
    (share : Tendsto (fun n => (K n).rank / (T n * X n).rank) 𝓕.𝒰 (𝓝 σ)) :
    𝓕.hullIn (S * X) v Λ ≤ σ * 𝓕.hullIn (S * K) v Λ + c + ε * Λ := by
  refine le_of_tendsto_of_tendsto (tendsto_hullIn (h.second.mul x) h.pos' l)
    ((((piece_of_sub (h.first.mul x) (k.mono fun _ h => h.1) share).tendsto h.second h.pos' l).add_const _).add_const _) ?_
  filter_upwards [h.le, h.first, k, x] with n le t k x
  have := h.pos n
  have := h.pos' n
  have := (t.mul x).pos
  simp only [Pi.mul_apply]
  grw [le _ _ x.top k.1 _ (by positivity), k.2]
  exact le_of_eq (by field)

theorem exists_hullIn_lt_one_add_mul_prod (𝓕 : Varieties Ω ι) {L : ℝ} (l : 0 < L) (e : 0 < ε) : ∃ δ > 0, ∀ {X Z κ a} {b : ι → ℝ}, 𝓕.Absorbed (X * Z) κ → (∀ n, 0 < κ n) →
    𝓕.Even X a → 𝓕.Rational Z → (∀ i, 0 < b i ∧ a i ≤ (1 + δ) * b i ∧ 𝓕.deg Z i ≤ δ * b i) →
      𝓕.hullIn (X * Z) κ (L * ∏ i, b i) < (1 + ε) * ∏ i, b i := by
  obtain ⟨σ, s0, s⟩ := exists_pos_mul_lt e L
  obtain ⟨δ, d0, d⟩ := Degree.exists_small (fun δ => (1 + δ + δ / σ) ^ Fintype.card ι + L * σ) (b := 1 + ε) (by simpa)
  refine ⟨δ, d0, fun {X Z κ a b} h p x z le => ?_⟩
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

variable [DecidableEq ι]

theorem exists_free (t : 𝓕.IsPad T κ a) (s : Finset ι) : ∃ (M : _) (m : I → ℝ), 𝓕.Over M ∧ (∀ n, 0 < m n) ∧
    (∀ Λ, ∏ i ∈ sᶜ, a i ≤ Λ → 𝓕.hullIn (T * M) (fun n => κ n * m n) Λ = 𝓕.hullIn (T * M) (fun n => κ n * m n) (∏ i ∈ sᶜ, a i)) ∧
    ∀ {S u b}, 𝓕.IsPad S u b → ∏ i, b i ≤ 𝓕.hullIn (S * M) (fun n => u n * (m n / ∏ i ∈ s, b i)) ((Fintype.card ι + 1) * ∏ i, b i) := by
  have x := t.box.even
  obtain ⟨V, d, v, f⟩ := (absorbed_iff x.over t.unit_pos).1 t.absorbed
  have ax := v.axes s
  refine ⟨_, fun n => ∏ i ∈ s, d n i, ax.prod, fun n => Finset.prod_pos (ax.pos n), fun Λ l => ?_, fun {S u b} p => ?_⟩
  · have l0 := Finset.prod_nonneg (s := sᶜ) fun i _ => (t.pos i).le
    refine Yomdin.hullIn_eq (ax.mul x.over) (ax.unit t.unit_pos) l0 l fun σ s0 =>
      Flat.hullIn_le ?_ (v.axes sᶜ) (ax.mul x.over) (ax.unit t.unit_pos) s0 (fun K k i m => v.tilt_sub x (Finset.mem_compl.1 m) s0 k) l0 le_rfl l
    simpa only [Pi.mul_apply, mul_assoc, Finset.prod_mul_prod_compl] using f
  · have b0 := Finset.prod_pos (s := .univ) fun i _ => p.pos i
    have y := p.box.even
    have h := ax.yomdin y.over p.unit_pos b0 p.full (fun i _ => p.pos i) (fun i _ => y.tilt_le i) le_rfl
    simp only [← Finset.prod_div_distrib]
    refine le_trans ?_ (hullIn_mono (ax.mul y.over) (fun n => mul_pos (p.unit_pos n) (Finset.prod_pos fun i _ => div_pos (v.pos n i) (p.pos i)))
      (Λ := (s.card + 1) * ∏ i, b i) (by positivity) (by gcongr; exact s.card_le_univ))
    linear_combination h

theorem exists_corankDominated (𝓕 : Varieties Ω ι) (e : 0 < ε) : ∃ δ > 0, ∀ (s : Finset ι) {T κ a S κ' b Z}, 𝓕.IsPad T κ a → 𝓕.IsPad S κ' b → 𝓕.Rational Z →
    𝓕.Absorbed (S * T * Z) κ' → (∀ i ∈ s, b i ≤ δ * a i ∧ 𝓕.deg Z i ≤ δ * a i) → (∀ i ∉ s, a i ≤ δ * b i ∧ 𝓕.deg Z i ≤ δ * b i) →
      CorankDominated 𝓕 T (fun n => κ n * ∏ i ∈ sᶜ, a i) (S * Z) (fun n => κ' n * ∏ i ∈ sᶜ, b i) ε := by
  obtain ⟨η, e0, e1, e2⟩ : ∃ η > 0, η ≤ (1 / 2 : ℝ) ∧ η ≤ ε / 9 := ⟨_, by positivity, min_le_left _ (ε / 9), min_le_right ..⟩
  have p1 : (1 : ℝ) ≤ Fintype.card ι + 1 := by simp
  generalize eP : (Fintype.card ι + 1 : ℝ) = P at p1
  obtain ⟨L, l, big⟩ : ∃ L > 0, 2 * P = (η ^ 2) ^ 2 * L := ⟨2 * P / (η ^ 2) ^ 2, by positivity, by field⟩
  obtain ⟨δ, d0, few⟩ := exists_hullIn_lt_one_add_mul_prod 𝓕 l (pow_pos e0 2)
  refine ⟨δ, d0, fun s T κ a S κ' b Z t t' z ab free frozen => ?_⟩
  have a0 (s) := Finset.prod_pos (s := s) fun i _ => t.pos i
  have b0 (s) := Finset.prod_pos (s := s) fun i _ => t'.pos i
  have ot := t.box.even.over
  have os := t'.box.even.over
  refine ⟨ot, os.mul z.over, fun n => mul_pos (t.unit_pos n) (a0 _), fun n => mul_pos (t'.unit_pos n) (b0 _), ?_⟩
  have few := few (b := s.piecewise a b) ab t'.unit_pos (t'.box.mul t.box).even z fun i => by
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

end Stable

end
end Maass.Varieties
