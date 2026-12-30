import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.PieceSections

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls RankTwoForms Pieces Filter

namespace Twist
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {j : SitedFieldEmbedding Ω Ω'} {k : SubField Ω} {S : Set Site} {t : ℝ}

theorem thick_inf [Complete Ω] {B N P C : Ω.Sub Unit} (h : ∀ Z, k Z → t * exc B Z ≤ exc N Z) (r : k.Rich) (cs : S.Countable) (b : On S B) (n : On S N)
    (p : k P) (o : On Sᶜ P) (c : k C) : t * exc (B ⊓ P) C ≤ exc (N ⊓ P) C := by
  obtain ⟨Z, z, -, eq⟩ := exists_spectator r cs p o c
  have key {X} (x : On S X) : exc (X ⊓ P) C = exc X Z * rk P := by
    rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, (On.indep_compl x o).rk_inf, sub_mul, inf_comm X Z, eq X x]; congr 2; ac_rfl
  rw [key b, key n, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h Z z) (rk_nonneg _)

theorem step {N B R J} (b : Cover.Casts j N B) (lo : j J ≤ N) (hi : N ≤ j R) (t0 : 0 < t) (t1 : t < 1) :
    J ≤ B t ∧ B t ≤ R ∧ exc N (j (B t)) ≤ t * (rk R - rk (B t)) ∧ ∀ Z, t * exc (B t) Z ≤ exc N (j Z) := by
  have thick Z : t * exc (B t) Z ≤ exc N (j Z) := by
    have h := b.max t (Z := B t ⊓ Z) trivial
    refine le_trans ?_ (excess_mono₃ (inf_le_left (b := j (B t))) le_rfl)
    simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, Hom.map_inf, ← inf_assoc] at h ⊢
    linarith
  have up Z : exc N (j (B t)) - exc N (j Z) ≤ t * (rk Z - rk (B t)) := by simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂]; linarith [b.max t (Z := Z) trivial]
  refine ⟨excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..)), excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..)), by linarith [up R, excess_eq_zero₂.2 hi], thick⟩
  · have h := up (B t ⊔ J)
    rw [Hom.map_sup, exc_sup_eq_sub_of_le lo, j.excess_hom_eq, sup_comm, ← exc] at h
    nlinarith
  · nlinarith [thick R, excess_eq_zero₂.2 hi]

end Twist

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {X : Sys (Fun F.k)} {P M : Sys (Fun K.k)} {s ε θ L Λ : ℝ}

theorem Lies.mul_left (h : Lies e X P s ε) (s0 : 0 ≤ s) (m : M.Over K.S.V.const K.S.V.field) :
    Lies e (e.change.toChange.sys M * X) (M * P) s (ε * M.rank) := by
  obtain ⟨N, R, A, n, r, a, le, rfl, rfl, h⟩ := h
  obtain ⟨S, cs, oN, oR, oA⟩ := Site.exists_large ((eventually_on N).and ((eventually_on R).and (eventually_on A)))
  obtain ⟨P, Q, U, -, d, oP, oQ, rfl⟩ := M.exists_off cs
  replace oP := On.compl oP d
  replace oQ := On.compl oQ d
  have ⟨p, q, _⟩ := Sys.over_sys.1 m
  let j := Fun.map e.emb
  have g := h.mul s0 ((K.S.rich.hasPackingsAndSwaps_of_le_of_le K.S.V.le (K.S.rich.swaps_iff_le_exchangeable.1 K.S.V.swaps)).image j)
    ⟨P, K.S.V.le p, rfl⟩ ⟨Q, q, rfl⟩ cs oN (j.on oA) (j.on oP) (j.on oQ)
  rw [← Hom.map_sup, j.excess_hom_eq] at g
  refine ⟨N ⊓ j P, R ⊓ P, A ⊔ Q, F.S.V.const.inf n (const_map e p), K.S.V.const.inf r p, K.S.V.field.sup a q, by rw [Hom.map_inf]; gcongr, ?_,
    by rw [mul_comm, sys_mul oR oA oP oQ], by rwa [Sys.rank_sys]⟩
  rw [sys_map, mul_comm, sys_mul oN (j.on oA) (j.on oP) (j.on oQ), ← Hom.map_sup]

theorem Lies.exists_thick (h : Lies e X P s ε) (s0 : 0 < s) (s1 : s ≤ 1) (t0 : 0 < θ) (t1 : θ < 1) (m : M.Over K.S.V.const K.S.V.field)
    (z : 0 < L) (l : 0 ≤ Λ) : ∃ Y : Sys (Fun K.k), Y.IsSub K.S.V.const P ∧
      θ * s * (P.size - Y.size) ≤ 2 * (s * P.raw K.S.V.const (2 * L) - X.raw F.S.V.const L) + 4 * ε * L ∧
      (1 - θ) * s * ((Y * M).raw K.S.V.const Λ - Λ * ((P * M).raw K.S.V.const (2 * L) / (2 * L))) ≤
        (X * e.change.toChange.sys M).raw F.S.V.const (2 * L) := by
  obtain ⟨N, R, A, n, r, a, le, rfl, rfl, h⟩ := h
  have z2 : 0 < 2 * L := by positivity
  have cover {C Λ} (c : K.S.V.const C) (l : 0 ≤ Λ) :
      rawHull F.S.V.const Λ (N ⊓ Fun.map e.emb C) (Fun.map e.emb A) ≤ s * rawHull K.S.V.const Λ C A + ε * Λ := by
    simpa only [Fun.sys, Sys.map_one, mul_one, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_one] using Sparse.rawHull_cover_le e (M := 1) (N := N ⊓ Fun.map e.emb C)
      (fun Y y u => (excess_sub_le_excess_sub inf_le_left u).trans (h Y y u)) s0.le (F.S.V.const.inf n (const_map e c)) c a inf_le_right .one l
  have const {Z} := const_map e (Z := Z)
  have same {R A : (Fun K.k).Sub Unit} (r) (a) := e.change.toChange.rawHull (N := R) (A := A) r a z2.le
  simp only [e.change.toChange_apply] at same
  obtain ⟨J, i⟩ : ∃ J, IsMinimiser K.S.V.const (2 * L) R A J := ⟨_, isMinimiser r z2.le _⟩
  obtain ⟨N₀, eq⟩ : ∃ N₀, Fun.const F.k N₀ = N ⊔ Fun.map e.emb J := by simpa [F.S.const_eq] using F.S.V.const.sup n (const i.mem)
  obtain ⟨B, b, k⟩ := Cover.exists_casts e.emb (hyperfilter ℕ) N₀
  replace k : K.S.V.const (B ((1 - θ) * s)) := K.S.const_eq ▸ k _
  have pos := mul_pos (sub_pos.2 t1) s0
  obtain ⟨lo, hi, rest, thick⟩ := Twist.step (j := Fun.map e.emb) (N := N ⊔ Fun.map e.emb J) (eq ▸ b) le_sup_right
    (sup_le le ((Fun.map e.emb).mono i.le)) pos (by nlinarith)
  generalize B ((1 - θ) * s) = Y at k lo hi rest thick
  obtain ⟨S, cs, oN, oR, oA, oJ, oY⟩ := Site.exists_large
    ((eventually_on N).and ((eventually_on R).and ((eventually_on A).and ((eventually_on J).and (eventually_on Y)))))
  obtain ⟨P, Q, U, -, d, oP, oQ, rfl⟩ := M.exists_off cs
  replace oP := On.compl oP d
  replace oQ := On.compl oQ d
  have ⟨p, q, _⟩ := Sys.over_sys.1 m
  rw [sys_map]
  clear b eq
  generalize Fun.map e.emb = j at *
  refine ⟨sys Y A, Sys.isSub_sys k hi A, ?_, ?_⟩
  · rw [Hulls.excess_sup_eq_add₅, excess_eq_zero₂.2 (j.mono lo), sup_eq_left.2 (j.mono lo), zero_add] at rest
    have h₁ := rawHull_le_add_excess (k := F.S.V.const) z.le N (N ⊓ j Y) (j A)
    have h₂ := rawHull_le (N := Y) (A := A) z.le i.mem
    have h₃ := i.eq
    have h₄ := cover r z.le
    have h₅ : rawHull K.S.V.const L R A ≤ rawHull K.S.V.const (2 * L) R A := unnormalisedHull_mono z.le (by linarith) le_rfl le_rfl
    have e0 : 0 ≤ ε := by simpa using h _ ⟨A, a, rfl⟩ le_rfl
    rw [excess_self_inf₃] at h₁
    rw [excess_of_ge₂ lo] at h₂
    rw [excess_of_ge₂ i.le] at h₃
    rw [inf_of_le_left le] at h₄
    simp only [Sys.size_sys, Sys.raw_sys_eq_unnormalisedHull]
    linear_combination h₁ + cover k z.le + s * (h₂ - h₃ + h₅) + rest + h₄ + s * L * exc_nonneg J A + 2 * L * e0
  rw [sys_mul oY oA oP oQ, sys_mul oR oA oP oQ, sys_mul oN (j.on oA) (j.on oP) (j.on oQ), ← Hom.map_sup]
  obtain ⟨C, c, sub⟩ : ∃ C, IsMinimiser K.S.V.const (2 * L) (R ⊓ P) (A ⊔ Q) C ∧ J ⊓ P ≤ C := by
    refine ⟨_, (isMinimiser (K.S.V.const.inf r p) z2.le _).sup (isMinimiser_self (A := A ⊔ Q) (K.S.V.const.inf i.mem p) z2.le ?_) le_rfl
      (inf_le_inf_right _ i.le) le_rfl, le_sup_left⟩
    rw [excess_inf_sup_of_on_compl₂ oJ oA oP oQ, ← mul_assoc, ← i.unnormalisedHull_self z2.le le_rfl le_rfl]
    exact le_unnormalisedHull_inf_sup K.S.rich z2.le i.mem p oJ oA oP oQ
  have c' : IsMinimiser F.S.V.const (2 * L) (j (R ⊓ P)) (j (A ⊔ Q)) (j C) :=
    ⟨z2.le, const c.source, const c.mem, j.mono c.le, by rw [j.excess_hom_eq, j.excess_hom_eq, ← c.eq, same c.source (K.S.V.field.sup a q)]⟩
  have h₁ := Twist.thick_inf (k := K.S.V.const.image j) (t := (1 - θ) * s) (by rintro _ ⟨Z, -, rfl⟩; rw [j.excess_hom_eq]; exact thick Z)
    (K.S.rich.image j) cs (j.on oY) (Class.sup _ oN (j.on oJ)) ⟨P, p, rfl⟩ (j.on oP) ⟨C, c.mem, rfl⟩
  have h₂ : exc ((N ⊔ j J) ⊓ j P) (j C) = exc (N ⊓ j P) (j C) := by
    rw [(On.indep_compl oN (j.on oP)).sup_inf (On.indep_compl (j.on oJ) (j.on oP)), ← Hom.map_inf, Hulls.excess_sup_eq_add₅, excess_eq_zero₂.2 (j.mono sub),
      sup_eq_left.2 (j.mono sub), zero_add]
  rw [h₂, ← Hom.map_inf, j.excess_hom_eq] at h₁
  simp only [Sys.raw_sys_eq_unnormalisedHull]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ pos.le) (h₁.trans (c'.excess_le_rawHull (F.S.V.const.inf n (const p)) (by rw [Hom.map_inf]; gcongr)))
  linear_combination rawHull_le (N := Y ⊓ P) (A := A ⊔ Q) l c.mem + Λ * (le_div_iff₀' z2).2 c.mul_share_le

end SteinbergRankThree.Descent
