import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.PaddingExtension
import Gln.GaussianModel.RankTwo.Descent.FatDiagonals
import Gln.GaussianModel.RankTwo.GenericSurface.Basic

noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Tails Descent

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {α : Type} {s : Finset α} {Y : α → Ω.Sub Unit} {N A K N' A' K' B B' C : Ω.Sub Unit} {J : Sys Ω} {T T₀ T₁ : Set Site}
  {a a' c θ δ ε ζ ρ : ℝ}

structure Link (k : SubField Ω) (s : Finset α) (Y : α → Ω.Sub Unit) (c θ δ ζ ρ : ℝ) (T : Set Site) (N A K N' A' K' : Ω.Sub Unit) (J : Sys Ω) : Prop where
  le : exc (K ⊓ N') K' ≤ ζ * exc (N ⊓ N') K'
  rank : |exc (N ⊓ N') K' - exc N K * exc N' A' * ρ| ≤ ζ * exc (N ⊓ N') K'
  share : ∀ i ∈ s, ∀ C, k C → C ≤ N ⊓ N' → exc C (A ⊔ A' ⊔ Y i) ≤ c * (exc (N ⊓ N') (A ⊔ A') * exc ⊤ (Y i)) →
    exc C (K' ⊔ Y i) ≤ θ * (exc (N ⊓ N') K' * exc ⊤ (Y i))
  spans : ∀ C, k C → C ≤ N → On Tᶜ C → N ≤ A ⊔ C → exc (N ⊓ N') (K' ⊔ C ⊓ N') ≤ ζ * exc (N ⊓ N') K'
  covers : Sys.Covers k δ J (sys (N ⊓ N') K')

theorem Link.comap {k : SubField Ω} {k' : SubField Ω'} (σ : SitedFieldEmbedding Ω Ω') (onto : ∀ X : Ω'.Sub Unit, k' X ↔ ∃ C, k C ∧ σ C = X)
    (h : Link k' s (fun i => σ (Y i)) c θ δ ζ ρ T (σ N) (σ A) (σ K) (σ N') (σ A') (σ K') (σ.sysMap J)) : Link k s Y c θ δ ζ ρ T N A K N' A' K' J := by
  have m {C : Ω.Sub Unit} (c : k C) := (onto _).2 ⟨C, c, rfl⟩
  have top : (⊤ : Ω'.Sub Unit) = σ ⊤ := by simp
  refine ⟨?_, ?_, fun i x C c l => ?_, fun C c l o e => ?_, fun M o Λ l => ?_⟩
  · simpa only [← Hom.map_inf, Emb.excess_hom_eq] using h.le
  · simpa only [← Hom.map_inf, Emb.excess_hom_eq] using h.rank
  · simpa only [top, ← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq] using h.share i x _ (m c) (by simpa using l)
  · simpa only [← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq] using h.spans _ (m c) (σ.mono l) (σ.on o) (by simpa only [Hom.map_sup] using σ.mono e)
  · simpa only [← Hom.map_inf, ← σ.sysMap_sys, ← map_mul, σ.hull_sysMap onto] using
      h.covers (σ.sysMap M) ((σ.over_sysMap fun C => by simp [onto]).2 o) Λ l

def Shifts (ζ r : ℝ) (N B A : Ω.Sub Unit) : Prop := exc (N ⊓ B) A ≤ ζ * exc N A ∧ exc N B ≤ r * exc N A

theorem abs_excess_sub_le_dist₂ (N B A : Ω.Sub Unit) : |exc N B - exc N A| ≤ dist (N ⊓ B) (N ⊓ A) := by
  simpa [excess_eq_rank_sub_rank_inf₂, abs_sub_comm] using abs_rk_sub_le (N ⊓ B) (N ⊓ A)

theorem shifts_of_dist (h : dist (N ⊓ B) (N ⊓ A) ≤ ζ * exc N A) (l : ζ ≤ 1) : Shifts ζ 2 N B A :=
  ⟨(excess_mono₃ le_rfl inf_le_right).trans ((excess_le_dist₂ ..).trans h),
    by linarith [le_of_abs_le (abs_excess_sub_le_dist₂ N B A), mul_le_mul_of_nonneg_right l (exc_nonneg N A)]⟩

theorem Shifts.mul (h : Shifts ζ a N B A) (h' : Shifts ε a' N' B' A') (o : On T N ∧ On T B ∧ On T A ∧ On Tᶜ N' ∧ On Tᶜ B' ∧ On Tᶜ A') :
    Shifts (ζ + ε) (a * a') (N ⊓ N') (B ⊔ B') (A ⊔ A') := by
  obtain ⟨n, b, _, n', b', _⟩ := o
  have := exc_nonneg N A; have := exc_nonneg N' A'
  have := excess_sup_le₂ (N ⊓ B ⊓ N') (N ⊓ (N' ⊓ B')) (A ⊔ A')
  rw [Cut.excess_inf_sup_of_indep (by sites), Cut.excess_inf_sup_of_indep (by sites)] at this
  rw [Shifts, Degree.kernel_mul n b n' b', Cut.excess_inf_sup_of_indep (by sites), Cut.excess_inf_sup_of_indep (by sites)]
  exact ⟨by linear_combination this + exc N' A' * h.1 + exc N A * h'.1, by linarith [mul_le_mul h.2 h'.2 (exc_nonneg ..) ((exc_nonneg ..).trans h.2)]⟩

theorem Shifts.excess_le_add_of_shifts (h : Shifts ζ a N B A) (l : C ≤ N) : exc C A ≤ exc C B + ζ * exc N A := by
  linarith [excess_triangle₄ C (N ⊓ B) A, Hulls.excess_inf_right_of_le₂ l B, h.1]

variable [Complete Ω] {S : GenericSurface Ω} {t t' : Finset (Sys Ω)} {O : Base S T₀ t a ε} {O' : Base S T₁ t' a' ε} {𝒜 : Finset (Ω.Sub Unit)}

set_option maxHeartbeats 600000 in
theorem Link.extends (h : Link S.const s Y c θ δ ζ (O'.κ / O.κ) T O.N A K O'.N A' K' J) (ζ0 : 0 < ζ) (small : ζ ≤ 1 / 4 ∧ 6 * ζ ≤ c ∧ ζ ≤ θ ∧ 4 * ζ ≤ ε)
    (o : T ⊆ O'.T ∧ Disjoint O.T O'.T ∧ On O.T A ∧ On O.T K ∧ On O'.T A' ∧ On (O.T ∪ O'.T) K') (le : K ≤ O.N) (le' : K' ≤ O.N ⊓ O'.N)
    (pos : 0 < exc O.N K) (near : dist (O.N ⊓ O.A) (O.N ⊓ A) ≤ ζ * exc O.N A) (near' : dist (O'.N ⊓ O'.A) (O'.N ⊓ A') ≤ ζ * exc O'.N A')
    (bot : ∃ i ∈ s, Y i = ⊥) (dense : ∀ B ∈ 𝒜, B ≠ ⊤ → ∃ i ∈ s, On (O.T ∪ O'.T)ᶜ B ∧ On (O.T ∪ O'.T)ᶜ (Y i) ∧ dist B (Y i) ≤ ζ * exc ⊤ (Y i)) :
    O.Extends 𝒜 (c / 16) (4 * θ) K O' (K' ⊔ K) ∧ Sys.Covers S.const (δ + ζ) J (sys (O.N ⊓ O'.N) (K' ⊔ K)) := by
  obtain ⟨⟨ζ1, ζc, ζθ, ζε⟩, _, _, _, _, _, _⟩ := And.intro small o
  have := O.on_N; have := O.on_A; have := O'.on_N; have := O'.on_A
  have ⟨kN, _, r0⟩ := Sys.over_sys.1 O.over
  have ⟨kN', _, r0'⟩ := Sys.over_sys.1 O'.over
  have hi := excess_mono₃ (le_refl (O.N ⊓ O'.N)) (le_sup_left (a := K') (b := K))
  have lo : (1 - ζ) * exc (O.N ⊓ O'.N) K' ≤ exc (O.N ⊓ O'.N) (K' ⊔ K) := by
    rw [← Hulls.excess_inf_self₂ _ (K' ⊔ K), sup_inf_assoc_of_le _ le', ← inf_assoc, inf_of_le_left le]
    linarith [excess_le_excess_sup_add₂ (O.N ⊓ O'.N) (K ⊓ O'.N) K', h.le]
  have m0 := exc_nonneg (O.N ⊓ O'.N) K'
  have most : exc (O.N ⊓ O'.N) K' ≤ 4 / 3 * exc (O.N ⊓ O'.N) (K' ⊔ K) := by nlinarith
  have θ0 := ζ0.trans_le ζθ
  have c0 : 0 < c := by linarith
  have move := shifts_of_dist near (by linarith)
  have unit := mul_pos pos (div_pos O'.pos O.pos)
  have rank := abs_le.1 h.rank
  have r := abs_le.1 ((abs_excess_sub_le_dist₂ ..).trans near')
  have r₁ := mul_le_mul_of_nonneg_left r.1 unit.le
  have r₂ := mul_le_mul_of_nonneg_left r.2 unit.le
  have m1 : 0 < exc (O.N ⊓ O'.N) K' := m0.lt_of_ne' fun e => by rw [e] at rank; nlinarith [mul_pos unit r0']
  refine ⟨⟨by sites, le_sup_right, ?_, fun B m C k l small => ?_, fun C k l _ small => ?_⟩, fun M m Λ l => ?_⟩
  · have p : 0 < exc O.N K * exc O'.N O'.A * (O'.κ / O.κ) := by linarith [mul_pos unit r0']
    have : 0 ≤ 1 - ζ := by linarith
    have : 0 ≤ 1 - 4 * ζ := by linarith
    rw [Set.mem_Icc, le_div_iff₀ p, div_le_iff₀ p]
    constructor
    · grw [← ζε, ← lo, show exc O.N K * exc O'.N O'.A * (O'.κ / O.κ) ≤ (1 + ζ) ^ 2 * exc (O.N ⊓ O'.N) K' by linear_combination r₂ + (1 + ζ) * rank.1, ← mul_assoc]
      gcongr ?_ * _; nlinarith [pow_pos ζ0 3]
    · grw [← ζε, hi, ← show (1 - ζ) ^ 2 * exc (O.N ⊓ O'.N) K' ≤ exc O.N K * exc O'.N O'.A * (O'.κ / O.κ) by linear_combination r₁ + (1 - ζ) * rank.2, ← mul_assoc]
      exact le_mul_of_one_le_left m0 (by nlinarith [pow_pos ζ0 3])
  · obtain rfl | ne := eq_or_ne B ⊤
    · simp [exc]
    obtain ⟨i, m, _, _, d⟩ := dense B m ne
    have all := (move.mul (shifts_of_dist near' (by linarith)) (T := O.T) (by and_intros <;> sites)).mul
      (shifts_of_dist (N := ⊤) (B := B) (A := Y i) (ζ := ζ) (by simpa) (by linarith)) (T := O.T ∪ O'.T) (by and_intros <;> sites)
    rw [show 1 - rk B = exc ⊤ B by simp [exc]] at small ⊢
    rw [← Cut.excess_inf_sup_of_indep (by sites), ← Cut.excess_inf_sup_of_indep (by sites)] at small
    have y := exc_nonneg ⊤ (Y i)
    have share := h.share i m C k l <| by
      rw [← Cut.excess_inf_sup_of_indep (by sites)]
      have := exc_nonneg (O.N ⊓ O'.N ⊓ ⊤) (A ⊔ A' ⊔ Y i)
      linear_combination all.excess_le_add_of_shifts (le_inf l le_top) + small + c / 16 * all.2 + exc (O.N ⊓ O'.N ⊓ ⊤) (A ⊔ A' ⊔ Y i) / 2 * ζc
    have large : exc ⊤ (Y i) ≤ 4 / 3 * exc ⊤ B := by
      have := neg_le_of_abs_le (abs_excess_sub_le_dist₂ ⊤ B (Y i))
      rw [top_inf_eq, top_inf_eq] at this; nlinarith
    have back := (shifts_of_dist (N := O.N ⊓ O'.N) (B := K') (A := K') (ζ := 0) (by simp) (by simp)).mul (shifts_of_dist (N := ⊤) (B := Y i) (A := B) (ζ := 4 / 3 * ζ)
      (by rw [top_inf_eq, top_inf_eq, dist_comm]; linear_combination d + ζ * large) (by linarith)) (T := O.T ∪ O'.T) (by and_intros <;> sites)
    have := exc_nonneg ⊤ B
    refine (excess_mono₃ le_rfl (sup_le_sup_right le_sup_left _)).trans ?_
    grw [back.excess_le_add_of_shifts (le_inf l le_top), share, Cut.excess_inf_sup_of_indep (M := ⊤) (by sites), large, ζθ, most]
    linarith [mul_nonneg (mul_nonneg θ0.le (exc_nonneg (O.N ⊓ O'.N) (K' ⊔ K))) this]
  · obtain ⟨D, kD, lD, _, r, e⟩ := Frames.exists_section (B := A ⊔ C) S.rich kN (le_baseConstants_of_swaps S.swaps trivial) O'.countable (by sites) (by sites) (exc_nonneg ..) le_rfl
    obtain ⟨i, m, bot⟩ := bot
    have share := h.share i m _ (S.const.inf kD kN') (inf_le_inf_right _ lD)
    simp only [bot, sup_bot_eq, excess_bot₂, rk_top, Nat.card_unique, Nat.cast_one, mul_one] at share
    have spans := h.spans (C ⊔ D) (Class.sup _ k kD) (sup_le l lD) (by sites) (sup_assoc A .. ▸ Basis.span ⟨⟨kD, lD, e.trans r.symm⟩, r⟩)
    rw [Indep.sup_inf (by sites) (by sites)] at spans
    rw [Cut.excess_inf_sup_of_indep (by sites), Cut.excess_inf_sup_of_indep (by sites), ← mul_assoc] at share
    specialize share <| mul_le_mul_of_nonneg_right (by
      have := (excess_triangle₄ O.N (O.N ⊓ O.A ⊔ C) (A ⊔ C)).trans (add_le_add le_rfl ((excess_sup_right_le ..).trans move.1))
      rw [inf_sup_assoc_of_le _ l, Hulls.excess_self_inf₃] at this
      have := exc_nonneg O.N A
      nlinarith [excess_le_rk₂ D A, move.2]) (exc_nonneg ..)
    have a := excess_le_excess_sup_add₂ (O.N ⊓ O'.N) (C ⊓ O'.N ⊔ D ⊓ O'.N) (K' ⊔ K)
    grw [excess_sup_le₂, excess_mono₃ le_rfl (sup_le_sup_right (le_sup_left (a := K') (b := K)) _), excess_mono₃ (le_refl (D ⊓ _)) le_sup_left, spans, share, ζθ, most] at a
    linarith [mul_nonneg θ0.le (exc_nonneg (O.N ⊓ O'.N) (K' ⊔ K))]
  have src (A) : S.const (sys (O.N ⊓ O'.N) A * M).source := Sys.source_mem_mul (by simpa using S.const.inf kN kN') m.source
  have := Sys.unnormalizedHull_mul_mono (k := S.const) l (le_refl (O.N ⊓ O'.N)) (le_sup_left (a := K') (b := K)) M
  simp only [← Sys.rank_mul_hull (src _) l, Sys.rank_mul, Sys.rank_sys] at this
  have p := m.pos
  have := Sys.hull_nonneg (k := S.const) (X := sys (O.N ⊓ O'.N) (K' ⊔ K) * M) l
  refine le_of_mul_le_mul_left ?_ (mul_pos m1 p)
  linear_combination ‹_ * M.rank * _ ≤ _› + M.rank * (sys (O.N ⊓ O'.N) (K' ⊔ K) * M).hull S.const Λ * lo +
    exc (O.N ⊓ O'.N) K' * M.rank * (h.covers M m Λ l + ζ * Sys.hull_le (src (K' ⊔ K)) l)

end RankTwoForms.Diagonals
