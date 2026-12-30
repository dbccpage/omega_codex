import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace SteinbergRankThree.Entropy
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X Z M : Sys Ω} {S : Set Site} {L K A B Y : Ω.Sub Unit} {Λ ρ σ c ε η : ℝ}

def Grows (k : SubField Ω) (X : Sys Ω) (ρ : ℝ) : Prop := ∃ C ≥ 1, ∀ (m : ℕ), ∀ Λ ≥ 0, (X ^ m).raw k Λ ≤ C * ρ ^ m

structure Fills (k F : SubField Ω) (S : Set Site) (L K Y B : Ω.Sub Unit) (ε : ℝ) : Prop where
  on : S.Countable ∧ On S L ∧ On S K ∧ On Sᶜ B
  mem : k L ∧ F K ∧ k Y ∧ F B
  pos : 0 < exc L K
  growsOfExcessLt : ∀ ρ > exc L K, Grows k (sys L K) ρ
  le_source : Y ≤ L
  le : Y ≤ K ⊔ B
  full : exc L K * (rk B - ε) ≤ exc Y K

theorem Grows.pow (h : Grows k X ρ) (n : ℕ) : Grows k (X ^ n) (ρ ^ n) :=
  let ⟨C, p, h⟩ := h; ⟨C, p, fun m => by simpa only [pow_mul] using h (n * m)⟩

theorem Grows.of_covers (h : Grows k X ρ) (z : k Z.source) (p : 0 < c) (n : 0 ≤ ρ) (l : ρ ≤ c * σ)
    (s : ∀ M : Sys Ω, k M.source → ∀ Λ ≥ 0, c * (Z * M).raw k Λ ≤ (X * M).raw k Λ) (x : k X.source) : Grows k Z σ := by
  obtain ⟨C, one, h⟩ := h
  refine ⟨C, one, fun m Λ q => le_of_mul_le_mul_left ?_ (pow_pos p m)⟩
  have key (M : Sys Ω) (o : k M.source) : c ^ m * (Z ^ m * M).raw k Λ ≤ (X ^ m * M).raw k Λ := by
    induction m generalizing M with
    | zero => simp
    | succ m ih =>
      have := s (X ^ m * M) (Sys.source_mem_mul ((Sys.IsSub.refl x).pow x m).source o) Λ q
      rw [pow_succ' X, mul_assoc X, pow_succ Z, mul_assoc _ Z]
      rw [mul_left_comm Z] at this
      linear_combination this + c * ih _ (Sys.source_mem_mul z o)
  have := key 1 (Sys.Over.one (F := k)).source
  rw [mul_one, mul_one] at this
  grw [this, h m Λ q, l, mul_pow, mul_left_comm]

variable [Complete Ω]

theorem Fills.grows (h : Fills k F S L K Y B ε) (r : k.Rich) (e : 0 < ε) (l : exc ⊤ B + ε < ρ) : Grows k (sys ⊤ B) ρ := by
  obtain ⟨⟨-, oL, oK, oB⟩, ⟨kL, -, kY, -⟩, pos, few, yl, yb, full⟩ := h
  have x : k (sys L K).source := by simpa
  have z : k (sys ⊤ B).source := by simpa using k.top
  have pow (n : ℕ) := ((Sys.IsSub.refl x).pow x n).source
  obtain ⟨σ, s0, s1, s, big⟩ : ∃ σ, 0 ≤ σ ∧ σ < 1 ∧ exc L K * σ ≤ exc Y K ∧ 1 - σ < ρ :=
    ⟨max 0 (rk B - ε), le_max_left .., max_lt one_pos (by linarith [rk_le_one B]), by simp [mul_max_of_nonneg, full], by
      have : exc ⊤ B = 1 - rk B := by simp [exc]
      linarith [le_max_right 0 (rk B - ε)]⟩
  have p : 0 < ρ := by linarith
  have u := sub_pos.2 s1
  have one (M : Sys Ω) (m : k M.source) (Λ) (q : 0 ≤ Λ) : exc L K * ((sys ⊤ B * M).raw k Λ + σ * M.raw k Λ) ≤ (sys L K * M).raw k Λ := by
    have a := Sys.unnormalizedHull_le_mul r m (Y := sys Y K) (by simpa) q
    have b := Sys.unnormalizedHull_le_mul r (Sys.source_mem_mul z m) x q
    rw [mul_comm M, Sys.rank_sys] at a
    rw [mul_comm _ (sys L K), ← mul_assoc, sys_mul oL oK (Class.top _) oB, inf_top_eq, Sys.rank_sys] at b
    have := M.unnormalised_nonneg (k := k) q
    linear_combination a + b + Sys.mul_add_quot kY q yl K M + Sys.unnormalizedHull_mul_mono (k := k) q (le_refl L) (sup_le le_sup_left yb) M + M.raw k Λ * s
  have many (n : ℕ) (M : Sys Ω) (m : k M.source) (Λ) (q : 0 ≤ Λ) :
      exc L K ^ n * (1 - σ ^ n) * (sys ⊤ B * M).raw k Λ ≤ (sys L K ^ n * M).raw k Λ * (1 - σ) := by
    induction n with
    | zero => simpa using mul_nonneg (M.unnormalised_nonneg q) u.le
    | succ n ih =>
      have a := Sys.unnormalizedHull_le_mul r (Sys.source_mem_mul z m) (pow n) q
      rw [mul_assoc, mul_comm M, Sys.rank_pow, Sys.rank_sys] at a
      rw [pow_succ' (sys L K), mul_assoc (sys L K)]
      linear_combination (1 - σ) * (one _ (Sys.source_mem_mul (pow n) m) Λ q + exc L K * a) + exc L K * σ * ih
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.2 big) p) s1
  rw [lt_div_iff₀ p] at small
  have gap : exc L K ^ n < exc L K ^ n * (1 - σ ^ n) / (1 - σ) * ρ := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ u]; linear_combination exc L K ^ n * small
  obtain ⟨τ, t, t'⟩ := (((continuous_pow n).tendsto _).eventually_lt_const gap).exists_gt
  exact ((few τ t).pow n).of_covers z (pos_of_mul_pos_left ((pow_pos pos n).trans gap) p.le) (pow_pos (pos.trans t) n).le t'.le
    (fun M m Λ q => by rw [div_mul_eq_mul_div, div_le_iff₀ u]; exact many n M m Λ q) (pow n)

theorem rawHull_top_mul_le (m : k M.source) (p : 0 ≤ Λ) (e : exc B A ≤ ε) :
    (sys ⊤ A * M).raw k Λ ≤ (sys ⊤ B * M).raw k Λ + M.raw k (Λ * ε) := by
  obtain ⟨N, D, S, a, b, t, -, n, d, rfl⟩ := M.exists_apart₄ A B ⊤ ⊤
  have q := mul_nonneg p ((exc_nonneg ..).trans e)
  have i := isMinimiser (Sys.source_mem_sys.1 m) q D
  have o := on_minimiser (k := k) q n d
  generalize minimiser k (Λ * ε) N D = C at i o
  rw [sys_mul t a n d, sys_mul t b n d, top_inf_eq, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, i.eq, ← sub_le_iff_le_add]
  refine le_rawHull fun K c => ?_
  have : exc (K ⊓ C) (A ⊔ D) ≤ exc K (B ⊔ D) + ε * exc C D := by
    have := exc_nonneg C D
    grw [excess_le_add_inf₂ _ _ (B ⊔ D), ← e]
    refine add_le_add (excess_mono₃ inf_le_left le_rfl) ?_
    grw [le_top (a := K), excess_kernel_inf_sup t b a o d, top_inf_eq]
  linear_combination rawHull_le (N := N) (A := A ⊔ D) p (k.inf c i.mem) + excess_inf_le₂ N K C + Λ * this

theorem Grows.near (h : Grows k (sys ⊤ B) ρ) (l : exc ⊤ B ≤ ρ) (p : 0 ≤ η) (e : exc B A ≤ η ^ 2) :
    ∃ C, ∀ (m : ℕ), ∀ t ≥ 0, (sys ⊤ A ^ m).raw k (t ^ 2) ≤ C * t * (ρ + η) ^ m := by
  obtain ⟨C, one, h⟩ := h
  have z (A : Ω.Sub Unit) (n : ℕ) : k (sys ⊤ A ^ n).source :=
    have x : k (sys ⊤ A).source := by simpa using k.top
    ((Sys.IsSub.refl x).pow x n).source
  have b := exc_nonneg ⊤ B
  have := b.trans l
  suffices ∀ (m j : ℕ), ∀ t ≥ 0, (sys ⊤ A ^ m * sys ⊤ B ^ j).raw k (t ^ 2) ≤ C * t * (ρ + η) ^ m * ρ ^ j from ⟨C, fun m => by simpa using this m 0⟩
  intro m j t q
  induction m generalizing j t with
  | zero =>
    simp only [pow_zero, one_mul, mul_one]
    obtain s | s := le_total t 1
    · grw [Sys.raw_le_mul_rank (z B j) (sq_nonneg t), Sys.rank_pow, Sys.rank_sys, sq]; gcongr; linarith
    · grw [h j _ (sq_nonneg t), ← s, mul_one]
  | succ m ih =>
    grw [pow_succ' (sys ⊤ A), mul_assoc (sys ⊤ A), rawHull_top_mul_le (Sys.source_mem_mul (z A m) (z B j)) (sq_nonneg t) e, mul_left_comm (sys ⊤ B),
      ← pow_succ', ← mul_pow, ih _ t q, ih _ _ (mul_nonneg q p)]
    exact le_of_eq (by ring)

theorem direct_le (r : k.Rich) (h : ∀ ε > 0, ∃ S L K Y B, Fills k F S L K Y B ε ∧ On Sᶜ A ∧ dist A B ≤ ε) (l : exc ⊤ A < ρ) :
    ∃ C, ∀ (m : ℕ), ∀ t ≥ 0, (sys ⊤ A ^ m).raw k (t ^ 2) ≤ C * t * ρ ^ m := by
  obtain ⟨η, p, small⟩ := (ContinuousAt.eventually_lt (x₀ := 0) (f := fun η : ℝ => exc ⊤ A + 2 * η ^ 2 + η) (by fun_prop)
    (continuousAt_const (y := ρ)) (by simpa)).exists_gt
  obtain ⟨S, L, K, Y, B, f, -, d⟩ := h (η ^ 2) (by positivity)
  have b : exc ⊤ B + η ^ 2 < ρ - η := by linarith [excess_triangle₄ ⊤ A B, excess_le_dist₂ A B]
  simpa using (f.grows r (by positivity) b).near (A := A) (by linarith [sq_nonneg η]) p.le (by grw [excess_le_dist₂, dist_comm, d])

end SteinbergRankThree.Entropy
