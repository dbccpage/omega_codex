import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.MaassForms.Variety.Degree.SystemHeight
import Gln.GaussianModel.MaassForms.Variety.Yomdin.Potential

namespace Maass.Yomdin
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset
noncomputable section

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Height k F} {X Y V : Sys Ω} {S : Set Site} {D t η p p' E Λ ν γ σ : ℝ}

def In (k F : SubField Ω) (X : Sys Ω) : Prop := k X.source ∧ F X.kernel

@[simp] theorem in_sys {N A : Ω.Sub Unit} : In k F (sys N A) ↔ k N ∧ F A := by simp [In]

theorem in_of_over (x : X.Over k F) : In k F X := ⟨x.1, x.2⟩

theorem In.mul (x : In k F X) (y : In k F Y) : In k F (X * Y) := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
  rw [in_sys] at x y
  rw [sys_mul n a n' a', in_sys]
  exact ⟨k.inf x.1 y.1, Class.sup _ x.2 y.2⟩

theorem even_off (v : In k F V) (e : h.Even V D t η) (s : S.Countable) : ∃ M A J, sys M A = V ∧ On Sᶜ M ∧ On Sᶜ A ∧ On Sᶜ J ∧ Bdl J ∧ J ≤ h.emb M ∧
    dist J (h.emb M ⊓ h.emb A) ≤ η * V.rank ∧ SlopesGe 0 ⊥ J (-t) ∧ h0 J (h.emb M) (-D) + h1 J (h.emb M) (-D) ≤ t * V.rank := by
  obtain ⟨J, j, l, d, g, e⟩ := e
  obtain ⟨T, c, oM, oA, oJ⟩ := Site.exists_large ((eventually_on V.source).and ((eventually_on V.kernel).and (eventually_on J)))
  obtain ⟨u, f⟩ := Site.exists_disjoint c s
  have q : IsSubbundlePair J (h.emb V.source) := ⟨j, (h.neutral v.1).1, l⟩
  rw [h.emb.exc_apply_apply (h.le v.1) v.2] at d e
  refine ⟨perm u V.source, perm u V.kernel, perm u J, by simp, On.compl (On.image oM u) f, On.compl (On.image oA u) f, On.compl (On.image oJ u) f,
    by simpa, ?_⟩
  rw [h.emb.map_perm u (h.le v.1), h.emb.map_perm u v.2, h0_perm u q, h1_perm u q, ← Hom.map_inf, Emb.dist_eq]
  exact ⟨by simpa, d, by simpa using (alike_perm u ⟨Bdl.bot, j, bot_le⟩).ge g, e⟩

def Moved (h : Height k F) (D t η : ℝ) (Y : Sys Ω) (p E : ℝ) : Prop := ∃ C A B, sys C A = Y ∧ k C ∧ F A ∧ Bdl B ∧ B ≤ h.emb C ∧
  ht B + t * exc (h.emb C) B ≤ p ∧ D * exc B (h.emb A) + D * η * exc C A + t * exc (h.emb C) B ≤ E

theorem Moved.mem (y : Moved h D t η Y p E) : In k F Y := by
  obtain ⟨C, A, B, rfl, c, a, -⟩ := y; exact in_sys.2 ⟨c, a⟩

theorem Moved.nonneg (y : Moved h D t η Y p E) (t0 : 0 ≤ t) : 0 ≤ p := by
  obtain ⟨C, A, B, -, -, -, b, -, l, -⟩ := y; exact (add_nonneg (ht_nonneg b) (mul_nonneg t0 (exc_nonneg ..))).trans l

theorem Moved.mono (y : Moved h D t η Y p E) (le : p ≤ p') : Moved h D t η Y p' E := by
  obtain ⟨C, A, B, e, c, a, b, u, l, f⟩ := y; exact ⟨C, A, B, e, c, a, b, u, l.trans le, f⟩

variable [Complete Ω]

theorem Moved.cut (y : Moved h D t η Y p E) (r : k.Rich) (v : In k F V) (e : h.Even V D t η) (D0 : 0 ≤ D) (t0 : 0 ≤ t) (η0 : 0 ≤ η) (Λ0 : 0 ≤ Λ) :
    ∃ Y' r, Moved h D t η Y' (V.size * p - D * r + E * V.rank) (V.size * E) ∧ (∀ ν, 0 ≤ ν → V.size * Y.raw k ν ≤ Y'.raw k ν + Λ * r) ∧
      (∀ a b, 0 ≤ a → a ≤ b → (Y' * V).raw k b - (Y' * V).raw k a ≤ V.size * ((Y * V).raw k b - (Y * V).raw k a)) ∧
      ∀ a, 0 ≤ a → (Λ - a) * (Y.rank * V.rank - r) ≤ (Y * V).raw k Λ - (Y * V).raw k a := by
  have y' := y.mem
  obtain ⟨C, A, B, eY, c, a, b, lB, lp, lE⟩ := y
  obtain ⟨S, s, oC, oA, oB⟩ := Site.exists_large ((eventually_on C).and ((eventually_on A).and (eventually_on B)))
  obtain ⟨M, A', J, eV, oM, oA', oJ, j, lJ, d, g, e⟩ := even_off v e s
  obtain ⟨m, a'⟩ := in_sys.1 (eV ▸ v)
  obtain ⟨K, min⟩ : ∃ K, IsMinimiser k Λ (C ⊓ M) (A ⊔ A') K := ⟨_, isMinimiser (k.inf c m) Λ0 _⟩
  have kK := min.mem; have lK := min.le
  have eP : Y * V = sys (C ⊓ M) (A ⊔ A') := eY ▸ eV ▸ sys_mul oC oA oM oA'
  have eQ : Y * sys M ⊥ = sys (C ⊓ M) A := by rw [← eY, sys_mul oC oA oM (Class.bot _), sup_bot_eq]
  have size : V.size = rk M := by simp [← eV]
  have rank : V.rank = exc M A' := by simp [← eV]
  have eR : Y.rank * V.rank = exc (C ⊓ M) (A ⊔ A') := by rw [← Sys.rank_mul, eP, Sys.rank_sys]
  have const {X : Sys Ω} (x : In k F X) {a} (p : 0 ≤ a) : rk M * X.raw k a = (X * sys M ⊥).raw k a := by
    rw [Sys.unnormalizedHull_mul_const r x.1 (by simpa) (by simp) p]; simp [mul_comm]
  refine ⟨sys K A, exc (C ⊓ M) (A ⊔ A') - exc K (A ⊔ A'), ?_, fun ν ν0 => ?_, fun x y x0 l => ?_, fun x x0 => ?_⟩
  · have fC := h.le c; have fM := h.le m; have fK := h.le kK
    have pC : On S (h.emb C) := h.emb.toPPoint.on fC oC
    have pA : On S (h.emb A) := h.emb.toPPoint.on a oA
    have pM : On Sᶜ (h.emb M) := h.emb.toPPoint.on fM oM
    have pA' : On Sᶜ (h.emb A') := h.emb.toPPoint.on a' oA'
    have lK' : h.emb K ≤ h.emb C ⊓ h.emb M := (h.emb.mono fK (F.inf fC fM) lK).trans (h.emb.map_inf fC fM).le
    have x : exc (h.emb K) (h.emb K ⊓ B) = exc (h.emb K) B := by simp [excess_eq_rank_sub_rank_inf₂]
    refine ⟨K, A, h.emb K ⊓ B, rfl, kK, a, Bdl.inf (h.neutral kK).1 b, inf_le_left, ?_, ?_⟩
    · have u := potential_cut (h.neutral c) (h.neutral m) (h.neutral kK) b j lB lJ lK' pC oB pM oJ g t0 D
      have w := excess_triangle₄ (h.emb C ⊓ h.emb M) (h.emb K ⊔ (B ⊓ h.emb M ⊔ h.emb C ⊓ J)) (h.emb A ⊔ h.emb A')
      have w₁ := excess_sup_le₂ (h.emb K) (B ⊓ h.emb M ⊔ h.emb C ⊓ J) (h.emb A ⊔ h.emb A')
      have w₂ := excess_sup_le₂ (B ⊓ h.emb M) (h.emb C ⊓ J) (h.emb A ⊔ h.emb A')
      have w₃ : exc (h.emb K) (h.emb A ⊔ h.emb A') = exc K (A ⊔ A') := by rw [← h.emb.map_sup a a', h.emb.exc_apply_apply fK (Class.sup _ a a')]
      have w₄ : exc J (h.emb A') ≤ η * V.rank := (excess_mono₃ le_rfl inf_le_right).trans ((excess_le_dist₂ ..).trans d)
      have w₅ : h1 J (h.emb M) (-D) ≤ t * V.rank := by linarith [h0_nonneg ⟨j, (h.neutral m).1, lJ⟩ (-D)]
      rw [excess_inf_sup_of_on_compl₂ pC pA pM pA', h.emb.exc_apply_apply fC a, h.emb.exc_apply_apply fM a', ← rank] at w
      rw [excess_inf_sup_of_on_compl₂ oB pA pM pA', excess_inf_sup_of_on_compl₂ pC pA oJ pA', h.emb.exc_apply_apply fC a, h.emb.exc_apply_apply fM a', ← rank] at w₂
      rw [h.emb.rk_eq fM] at u
      rw [x, excess_inf_sup_of_on_compl₂ oC oA oM oA', ← rank, size]
      have := rk_nonneg M; have := V.rank_nonneg; have := exc_nonneg C A; have := exc_nonneg (h.emb C) B
      linear_combination u + D * (w + w₁ + w₂ + w₃ + exc C A * w₄) + exc (h.emb C) B * w₅ + rk M * lp + V.rank * lE
    · have w₁ : exc (h.emb K ⊓ B) (h.emb A) ≤ exc (B ⊓ h.emb M) (h.emb A ⊔ ⊥) := excess_mono₃ (by order) (by simp)
      have w₂ : exc K A ≤ exc (C ⊓ M) (A ⊔ ⊥) := excess_mono₃ lK (by simp)
      have w₃ : exc (h.emb K) B ≤ exc (h.emb C ⊓ h.emb M) (B ⊔ ⊥) := excess_mono₃ lK' (by simp)
      rw [excess_inf_sup_of_on_compl₂ (S := S) ‹_› ‹_› ‹_› (Class.bot _), excess_bot₂] at w₁ w₂ w₃
      rw [h.emb.rk_eq fM] at w₁ w₃
      have := rk_nonneg M
      rw [x, size]
      linear_combination D * w₁ + D * η * w₂ + t * w₃ + rk M * lE
  · rw [size, const y' ν0, eQ, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull]
    linarith [rawHull_le_add_excess (k := k) ν0 (C ⊓ M) K A, min.corank_le]
  · rw [size, mul_sub, const (y'.mul v) x0, const (y'.mul v) (x0.trans l), mul_right_comm, eQ]
    exact ((Sys.isSub_sys kK lK A).mul_right v.1).unnormalisedHull_sub_le (Sys.source_mem_mul (by simpa using k.inf c m) v.1) x0 l
  · rw [eR, eP, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull]
    linarith [min.tangent x0]

def share (k : SubField Ω) (Λ : ℝ) (Y : Sys Ω) (l : ℕ) : ℝ := (Y.raw k (Λ / (l + 1)) - Y.raw k (Λ / (l + 2))) / (Λ / (l + 1) - Λ / (l + 2))

theorem div_add_two_lt_div_add_one_for_price (p : 0 < Λ) (l : ℕ) : Λ / (l + 2) < Λ / (l + 1) := by gcongr; norm_num

theorem Moved.cuts (r : k.Rich) (v : V.Over k F) (e : h.Even V D t η) (D0 : 0 < D) (t0 : 0 ≤ t) (η0 : 0 ≤ η) (Λ0 : 0 < Λ) (ν0 : 0 ≤ ν)
    (γ0 : 0 ≤ γ) (γ1 : 0 < 1 - γ) (m : ℕ) (σ0 : 0 < σ) (y : Moved h D t η Y ((1 - γ) * D * p) (γ * D * σ)) :
    m * Y.raw k ν ≤ Λ * p + ν * ((∑ l ∈ range m, share k Λ (Y * V) l) / V.rank + m * σ) := by
  have v0 := v.pos
  have q0 := v0.trans_le V.rank_le_size
  have pos {Y p E} (y : Moved h D t η Y ((1 - γ) * D * p) E) : 0 ≤ p := nonneg_of_mul_nonneg_right (y.nonneg t0) (by positivity)
  induction m generalizing Y p σ with
  | zero => simpa using mul_nonneg Λ0.le (pos y)
  | succ m ih =>
  obtain ⟨j, hj⟩ := exists_nat_gt (p * V.size / (σ * V.rank))
  rw [div_lt_iff₀ (by positivity)] at hj
  induction j generalizing Y p σ with
  | zero => exact absurd (mul_nonneg (pos y) q0.le) (by simpa using hj)
  | succ j ih' =>
  obtain ⟨Y', x, y', l₁, l₂, l₃⟩ := y.cut (Λ := Λ / (m + 1)) r (in_of_over v) e D0.le t0 η0 (by positivity)
  push_cast at hj ih' ⊢
  obtain l | l := le_total x (σ * V.rank)
  · have a : Y.rank - σ ≤ share k Λ (Y * V) m / V.rank := by
      rw [le_div_iff₀ v0]
      exact le_trans (by linarith) ((le_div_iff₀' (sub_pos.2 (div_add_two_lt_div_add_one_for_price Λ0 m))).2 (l₃ _ (by positivity)))
    rw [sum_range_succ]
    linear_combination ih σ0 y + ν * a + Sys.raw_le_mul_rank y.mem.1 ν0
  · have a := ih' (Y := Y') (p := V.size * p - x) (mul_pos q0 σ0) (by
      rw [mul_left_comm _ V.size]; exact y'.mono (by linear_combination γ * D * l)) (by linear_combination V.size * (hj + l))
    have b : ∑ l ∈ range (m + 1), share k Λ (Y' * V) l ≤ V.size * ∑ l ∈ range (m + 1), share k Λ (Y * V) l := by
      rw [mul_sum]
      refine sum_le_sum fun l _ => ?_
      rw [share, share, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (l₂ _ _ (by positivity) (div_add_two_lt_div_add_one_for_price Λ0 l).le) (sub_pos.2 (div_add_two_lt_div_add_one_for_price Λ0 l)).le
    have c : Λ / (m + 1) * (m + 1) = Λ := by field_simp
    refine le_of_mul_le_mul_left ?_ q0
    linear_combination a + ν / V.rank * b + (m + 1) * l₁ ν ν0 + x * c

end
end Maass.Yomdin
