import Gln.GaussianModel.MaassForms.RichFields.Hall
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Mixtures

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {R V : Set Site} {T K N A B Z Q J : Ω.Sub Unit} {r c Λ ε : ℝ} {M X Y : Sys Ω}

structure Petridis (R : Set Site) (r : ℝ) (B N Z : Ω.Sub Unit) : Prop where
  on : On R N
  off : On Rᶜ B
  le {Y : Ω.Sub Unit} : Y ≤ B → On Rᶜ Y → exc (B ⊓ N) (Y ⊓ N ⊔ Z) ≤ r * exc B Y

namespace Petridis

theorem exists_le (n : On R N) (t : On Rᶜ T) (a : k T) (b : k N) (z : k Z) (r) : ∃ B, k B ∧ B ≤ T ∧ Petridis R r B N Z ∧
    r * exc T B + exc (B ⊓ N) Z ≤ exc (T ⊓ N) Z ∧ ∀ V, On V T → On (R ∪ V) Z → On V B := by
  obtain l | l := le_total r (rk N)
  · have o := hallSub_off (N := N) (r := r) (J := Z) t
    refine ⟨_, hallSub_mem b a z, hallSub_le, ⟨n, o, fun {Y} y oY => ?_⟩, ?_, fun V => hallSub_on n⟩
    · have h := hallRank_le (J := Z) n t l oY (y.trans hallSub_le)
      simp only [hallRank, pow_unit] at h
      rw [sup_comm, Hulls.exc_sup_eq_sub_of_le (inf_le_inf_right _ y), excess_of_ge₂ y]; linarith
    · simpa [hallRank, excess_of_ge₂ (hallSub_le : hallSub R N r T Z ≤ T)] using hallRank_le (J := Z) n t l t le_rfl
  · refine ⟨T, a, le_rfl, ⟨n, t, fun {Y} y oY => ?_⟩, by simp, fun _ h _ => h⟩
    have h := excess_inf_pow₃ (On.indep_compl n t).symm (On.indep_compl n oY).symm
    simp only [pow_unit] at h
    grw [← le_sup_left, h, l, mul_comm]
    exact exc_nonneg ..

variable (h : Petridis R r B N Z) (rich : k.Rich)
include h rich

theorem inf (q : k Q) (v : V.Countable) (s : R ⊆ V) (b : On V B) (z : On V Z) (o : On Vᶜ Q) : Petridis R r (B ⊓ Q) N (Z ⊓ Q) := by
  obtain ⟨Q', -, o', i⟩ := rich.exists_isCompl_off (Nullstellensatz.Constants.le_baseConstantPart q) v o
  have ⟨n, off, le⟩ := h
  refine ⟨n, by sites, fun {Y} y oY => ?_⟩
  have split {X : Ω.Sub Unit} (x : On V X) : X ⊓ Q ⊔ X ⊓ Q' = X := by
    rw [← (On.indep_compl x o).inf_sup (On.indep_compl x o'), i.sup_eq_top, inf_top_eq]
  have oB : On Rᶜ (B ⊓ Q') := by sites
  have e : exc B (Y ⊔ B ⊓ Q') = exc (B ⊓ Q) Y := by
    have d {X} (x : X ≤ Q) : rk (X ⊔ B ⊓ Q') = rk X + rk (B ⊓ Q') := by
      rw [← rk_sup_add_inf, (i.disjoint.mono x inf_le_right).eq_bot]; simp
    have := d (inf_le_right (a := B))
    rw [split b] at this
    rw [excess_of_ge₂ y, excess_of_ge₂ (sup_le (y.trans inf_le_left) inf_le_left), d (y.trans inf_le_right)]; linarith
  refine le_trans ?_ (e ▸ le (sup_le (y.trans inf_le_left) inf_le_left) (Class.sup _ oY oB))
  have m : Y ⊓ N ⊔ Z ⊓ Q = Q ⊓ (Y ⊓ N ⊔ Z ⊓ Q ⊔ Q') := by
    rw [inf_comm Q, sup_inf_assoc_of_le _ (sup_le (inf_le_of_left_le (y.trans inf_le_right)) inf_le_right), i.symm.inf_eq_bot, sup_bot_eq]
  rw [m, Hulls.excess_inf_right_of_le₂ (inf_le_of_left_le inf_le_right), inf_comm (Y ⊔ _), (On.indep_compl n oY).inf_sup (On.indep_compl n oB)]
  have := split z
  exact excess_mono₃ (by order) (by order)

omit rich in
theorem rawHull_le (b : k B) (n : k N) (z : k Z) (oK : On Rᶜ K) (oA : On R A) (l : K ⊔ A ≤ J) (p : 0 ≤ c) (a : exc N A ≤ r * c) (q : 0 ≤ Λ) :
    rawHull k Λ (B ⊓ N) J ≤ r * rawHull k (c * Λ) B K + Λ * exc Z J := by
  have m := isMinimiser b (mul_nonneg p q) K
  have o := on_minimiser (k := k) (mul_nonneg p q) h.off oK
  generalize minimiser k _ B K = Y at *
  have e := excess_inf_sup_of_on_compl₂ h.on oA o oK
  rw [inf_comm, sup_comm] at e
  grw [Maass.rawHull_le q (k.sup (k.inf m.mem n) z), h.le m.le o, excess_sup_le₂, excess_mono₃ (le_refl (Y ⊓ N)) l, e, a, m.eq]
  · linarith
  · exact exc_nonneg ..

theorem rawHull_mul_le₂ (u : R.Countable) (b : k B) (n : k N) (z : k Z) (oK : On Rᶜ K) (oA : On R A) (l : K ⊔ A ≤ J) (p : 0 ≤ c) (a : exc N A ≤ r * c)
    (q : 0 ≤ Λ) (m : k M.source) : (sys (B ⊓ N) J * M).raw k Λ ≤ r * (sys B K * M).raw k (c * Λ) + Λ * (exc Z J * M.rank) := by
  obtain ⟨V, v, s, oB, oZ, vK, oJ⟩ := Site.exists_large ((Site.eventually_subset u).and <| (eventually_on B).and <| (eventually_on Z).and <|
    (eventually_on K).and (eventually_on J))
  obtain ⟨Q, C, U, -, d, oQ, oC, rfl⟩ := M.exists_off v
  have oN := h.on
  replace m := Sys.source_mem_sys.1 m
  have vQ : On Vᶜ Q := by sites
  have vC : On Vᶜ C := by sites
  rw [sys_mul (by sites) oJ vQ vC, sys_mul oB vK vQ vC, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, ← excess_inf_sup_of_on_compl₂ oZ oJ vQ vC, inf_right_comm]
  exact (h.inf rich m v s oB oZ vQ).rawHull_le (k.inf b m) n (k.inf z m) (by sites) oA (by order) p a q

end Petridis

theorem exists_petridis (rich : k.Rich) (t : k T) (n : k N) (oN : On R N) (oA : On R A) (oT : On Rᶜ T) (oK : On Rᶜ K) (l : 0 ≤ Λ) (e : 0 < ε)
    (p : 0 < exc N A) (lo : (1 - ε ^ 2) * rk T ≤ rawHull k Λ T K) (hi : (sys T K * sys N A).raw k (2 * Λ) ≤ (1 + ε ^ 2) * rk T * exc N A) :
    ∃ B Z, k B ∧ k Z ∧ B ≤ T ∧ Petridis R ((1 + ε) * exc N A) B N Z ∧ exc T B ≤ 2 * ε * rk T ∧
      Λ * exc Z (K ⊔ A) ≤ 2 * ε ^ 2 * rk T * exc N A ∧ ∀ V, On V T → On V K → On V B ∧ On (R ∪ V) Z := by
  have mul {B} (o : On Rᶜ B) : sys B K * sys N A = sys (B ⊓ N) (K ⊔ A) := sys_mul_of_disjoint disjoint_compl_left o oK oN oA
  have l₂ : 0 ≤ 2 * Λ := by positivity
  have m := isMinimiser (k.inf t n) l₂ (K ⊔ A)
  have oZ V (a : On V T) (b : On V K) := on_minimiser (k := k) (S := R ∪ V) (N := T ⊓ N) (A := K ⊔ A) l₂ (by sites) (by sites)
  generalize minimiser k (2 * Λ) (T ⊓ N) (K ⊔ A) = Z at m oZ
  rw [mul oT, Sys.raw_sys_eq_unnormalisedHull, m.eq] at hi
  obtain ⟨B, b, le, h, gain, oB⟩ := Petridis.exists_le oN oT t n m.mem ((1 + ε) * exc N A)
  have low := Sys.unnormalizedHull_le_mul (X := sys B K) (Y := sys N A) rich (by simpa) (by simpa) l
  rw [mul h.off, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys] at low
  replace low := low.trans (rawHull_le l m.mem)
  replace lo := mul_le_mul_of_nonneg_right (lo.trans (rawHull_le_add_excess l T B K)) p.le
  exact ⟨B, Z, b, m.mem, le, h, le_of_mul_le_mul_left (by linarith [mul_nonneg l (exc_nonneg Z (K ⊔ A))]) (mul_pos e p),
    by linarith [mul_nonneg (mul_pos e p).le (exc_nonneg T B)], fun V a c => ⟨oB V a (oZ V a c), oZ V a c⟩⟩

theorem covers_of_absorbs (rich : k.Rich) (x : X.Over k F) (y : Y.Over k F) (e : 0 < ε) (one : ε ≤ 1) (size : X.size = Λ * X.rank)
    (lo : (1 - ε ^ 2) * Λ ≤ X.hull k Λ) (hi : (X * Y).hull k (2 * Λ) ≤ (1 + ε ^ 2) * Λ) : Sys.Covers k (6 * ε) X Y := by
  have l : 0 < Λ := pos_of_mul_pos_left (size ▸ x.pos.trans_le X.rank_le_size) x.pos.le
  obtain ⟨N, A, T, K, R, u, oN, oA, oT, oK, rfl, rfl⟩ := Y.exists_pair X
  have ⟨t, f, pT⟩ := Sys.over_sys.1 x
  have ⟨n, _, pN⟩ := Sys.over_sys.1 y
  rw [Sys.size_sys, Sys.rank_sys] at size
  rw [Sys.hull_sys, le_div_iff₀ pT, mul_assoc, ← size] at lo
  rw [Sys.hull_eq_div, div_le_iff₀ (x.mul y).pos] at hi
  obtain ⟨B, Z, b, z, le, h, large, small, -⟩ := exists_petridis rich t n oN oA oT oK l.le e pN lo (hi.trans_eq (by simp [size]; ring))
  have share : (1 - 3 * ε) * exc T K ≤ exc B K := le_of_mul_le_mul_left (by
    rw [size] at lo large
    linarith [rawHull_le_add_excess (k := k) l.le T B K, unnormalisedHull_le_mul (A := K) b l.le,
      mul_le_mul_of_nonneg_left one (mul_pos e (mul_pos l pT)).le]) l
  replace small : exc Z (K ⊔ A) ≤ 2 * ε * exc T K * exc N A := le_of_mul_le_mul_left (by
    rw [size] at small
    linarith [mul_le_mul_of_nonneg_left one (mul_pos (mul_pos e (mul_pos l pT)) pN).le]) l
  intro M m L q
  have x' := x.top.mul m
  have y' := y.top.mul m
  have := m.pos
  have main := h.rawHull_mul_le₂ (c := 1) rich u b n z oK oA le_rfl zero_le_one (by nlinarith) q m.source
  rw [← sys_mul_of_disjoint disjoint_compl_left h.off oK oN oA, mul_assoc, mul_comm, one_mul] at main
  grw [← Sys.unnormalizedHull_le_mul rich y'.source (by simpa) q, Sys.unnormalizedHull_mul_mono q le le_rfl M, small, Sys.rank_sys, ← share, x'.raw_eq_rank_mul_hull, y'.raw_eq_rank_mul_hull] at main
  · simp only [Sys.rank_mul, Sys.rank_sys] at main
    have : (1 - 3 * ε) * (sys N A * M).hull k L ≤ (1 + ε) * (sys T K * M).hull k L + 2 * ε * L :=
      le_of_mul_le_mul_left (by linarith) (mul_pos (mul_pos pT pN) m.pos)
    nlinarith [x'.hull_le q, y'.hull_le q]
  · exact Sys.unnormalised_nonneg q

variable (k) in
def Bounds (c : ℝ) (X Y : Sys Ω) : Prop := ∀ M : Sys Ω, M.Over k ⊤ → ∀ b, (∀ Λ ≥ 0, (X * M).hull k Λ ≤ b) → ∀ Λ ≥ 0, (Y * M).hull k Λ ≤ c * b

omit [Complete Ω]

theorem Bounds.mul {X' Y' : Sys Ω} (h : Bounds k c X Y) (h' : Bounds k r X' Y') (x : X.Over k F) (y : Y'.Over k F) :
    Bounds k (c * r) (X * X') (Y * Y') := fun M m b l => by
  simp only [mul_assoc] at l ⊢
  exact h _ (y.top.mul m) _ (mul_left_comm Y' X M ▸ h' _ (x.top.mul m) b (mul_left_comm X X' M ▸ l))

theorem Bounds.pow (h : Bounds k c X Y) (x : X.Over k F) (y : Y.Over k F) (n : ℕ) : Bounds k (c ^ n) (X ^ n) (Y ^ n) := by
  induction n with
  | zero => simp [Bounds]
  | succ n i => exact i.mul h (x.pow n) y

end SteinbergForms
