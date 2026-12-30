import Gln.GaussianModel.MaassForms.Descent.Vanishing
import Gln.GaussianModel.MaassForms.RichFields.Complement

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places MeasureTheory Filter Topology Finset

variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {J J' : Ω.Place → ℝ} {N A K K' X : Ω.Sub Unit} {w ε δ : ℝ}

theorem corank_pos {L : Lin} [Ranked L] {A : L.Sub Unit} (h : A ≠ ⊤) : 0 < 1 - rk A := by
  have := rk_strictMono h.lt_top; simp at this; linarith

theorem subquotient_top_of_bundle (b : Bdl A) : IsSubbundlePair A ⊤ := by constructor <;> first | assumption | exact Bdl.top | exact le_top

namespace IsComplete
variable (h : IsComplete w ε N A)
include h

theorem rk_pos : 0 < rk N := (rk_nonneg N).lt_of_ne' (by simpa using h.ne_bot)

theorem nonneg : 0 ≤ ε := by simpa [exc] using h.rk_le (Class.bot _) bot_le

theorem mono (p : 0 ≤ w) (l : ε ≤ δ) : IsComplete w δ N A :=
  have := corank_pos h.ne_top
  ⟨h.neutral, h.ne_bot, h.bdl, h.ne_top, fun n k => by linarith [h.rk_le n k], h.h0_le.trans (by gcongr)⟩

theorem ht_le : ht A ≤ (1 + ε) * w * (1 - rk A) := by
  have := le_h0 (subquotient_top_of_bundle h.bdl) Bdl.top le_top le_rfl (-w)
  simp at this; linarith [h.h0_le]

theorem rk_le_van (i : IsIdeal J) (n : Neutral X) (l : X ≤ N) {γ : ℝ} (p : 0 < γ) (m : w + γ ≤ ∫ v, J v) :
    rk X / rk N ≤ (van J X A / (1 - rk A) + ε * w) / γ + ε := by
  have a := corank_pos h.ne_top
  refine (h.rk_le n l).trans (add_le_add_left ?_ _)
  rw [div_add' _ _ _ a.ne', div_right_comm]
  gcongr
  rw [le_div_iff₀ p]
  nlinarith [zero_estimate i n h.bdl w, h.h0_le, exc_nonneg X A]
end IsComplete

theorem IsKernel.mono (h : IsKernel w ε N A J K) (p : 0 ≤ w) (l : ε ≤ δ) : IsKernel w δ N A J K :=
  have : 0 ≤ 1 - rk A := sub_nonneg.2 (rk_le_one A)
  ⟨h.neutral, h.le, by linarith [h.le_rk], h.van_le.trans (by gcongr)⟩

theorem IsKernel.congr (h : IsKernel w ε N A J K) (e : J =ᵐ[volume] J') : IsKernel w ε N A J' K :=
  ⟨h.neutral, h.le, integral_congr_ae e ▸ h.le_rk, van_congr e K A ▸ h.van_le⟩

theorem IsComplete.le_share {γ η : ℝ} {n : ℕ} {I : ℕ → Ω.Place → ℝ} {L : ℕ → Ω.Sub Unit} (h : IsComplete w (γ ^ 2) N A) (pw : 0 < w)
    (pγ : 0 < γ) (pη : 0 < η) (η1 : η ≤ 1) (hn : 6 ≤ n * η ^ 2) (hγ : 16 * n * γ ≤ η) (i : IsIdeal J) (m : ∫ v, J v = (1 - η) * w)
    (k : IsKernel w (γ ^ 2) N A J K) (i' : ∀ a, IsIdeal (I a)) (m' : ∀ a, ∫ v, I a v = (η + γ) * w)
    (k' : ∀ a < n, IsKernel w (γ ^ 2) N A (I a) (L a)) (d : ∀ a, ∀ᵐ v, J v = 0 ∨ I a v = 0)
    (d' : Pairwise fun a b => ∀ᵐ v, I a v = 0 ∨ I b v = 0) : (1 - η) * (1 - rk A) ≤ exc K A := by
  have pa := corank_pos h.ne_top
  have pN := h.rk_pos
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; norm_num at hn)
  have γ1 : γ ≤ 1 := by nlinarith
  have γ2 : γ ^ 2 ≤ γ := by nlinarith
  have big (a) (l : a < n) : exc N (K ⊔ L a) ≤ 7 * γ * rk N := by
    have c := k' a l
    have v : van (J + I a) (K ⊓ L a) A / (1 - rk A) ≤ 2 * γ ^ 2 * w := by
      rw [div_le_iff₀ pa, van_add i (i' a) (d a)]
      linarith [van_mono i k.neutral.1 (inf_le_left (b := L a)) A, van_mono (i' a) c.neutral.1 (inf_le_right (a := K)) A, k.van_le, c.van_le]
    have := h.rk_le_van (i.add (i' a)) (Neutral.inf k.neutral c.neutral) (inf_le_left.trans k.le) (mul_pos pγ pw)
      (by rw [integral_add' i.1 (i' a).1, m, m']; linarith)
    have e : (van (J + I a) (K ⊓ L a) A / (1 - rk A) + γ ^ 2 * w) / (γ * w) ≤ 3 * γ := by rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [excess_of_ge₂ (sup_le k.le c.le), ← div_le_iff₀ pN, eq_sub_of_add_eq (rk_sup_add_inf K (L a)), sub_div, sub_div, add_div, div_self pN.ne']
    have r := k.le_rk; have r' := c.le_rk
    rw [m, mul_div_cancel_right₀ _ pw.ne'] at r
    rw [m', mul_div_cancel_right₀ _ pw.ne'] at r'
    linarith
  obtain ⟨X, nX, lX, eX, sX⟩ : ∃ X, Neutral X ∧ X ≤ N ∧ exc N X ≤ n * (7 * γ * rk N) ∧ ∀ a < n, X ≤ K ⊔ L a := by
    suffices ∀ j ≤ n, ∃ X, Neutral X ∧ X ≤ N ∧ exc N X ≤ j * (7 * γ * rk N) ∧ ∀ a < j, X ≤ K ⊔ L a from this n le_rfl
    intro j l
    induction j with
    | zero => exact ⟨N, h.neutral, le_rfl, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨X, a, b, c, e⟩ := ih (by omega)
      refine ⟨X ⊓ (K ⊔ L j), Neutral.inf a (Neutral.sup k.neutral (k' j l).neutral), inf_le_left.trans b, ?_, fun x o => ?_⟩
      · push_cast; linarith [excess_inf_le₂ N X (K ⊔ L j), big j l]
      · rcases (Nat.lt_succ_iff.1 o).lt_or_eq with o | rfl
        exacts [inf_le_left.trans (e x o), inf_le_right]
  have bB : Bdl (K ⊔ A) := Bdl.sup k.neutral.1 h.bdl
  have v : van (∑ a ∈ range n, I a) X (K ⊔ A) ≤ n * (γ ^ 2 * w * (1 - rk A)) := by
    rw [van_sum (fun a _ => i' a) fun a _ b _ e => d' e]
    refine (sum_le_card_nsmul _ _ (γ ^ 2 * w * (1 - rk A)) fun a l => ?_).trans (by simp)
    have c := k' a (mem_range.1 l)
    linarith [van_mono (i' a) (Bdl.sup k.neutral.1 c.neutral.1) (sX a (mem_range.1 l)) (K ⊔ A), van_sup_le (i' a) k.neutral c.neutral (K ⊔ A),
      van_of_le (J := I a) bB (le_sup_left (b := A)), van_anti (i' a) bB le_sup_right (L a), c.van_le]
  have z := excess_mul_integral_le (IsIdeal.sum (s := range n) fun a _ => i' a) nX bB
  simp only [Finset.sum_apply] at z
  rw [integral_finsetSum _ fun a _ => (i' a).1] at z
  simp only [m', sum_const, card_range, nsmul_eq_mul] at z
  have hB : ht (K ⊔ A) ≤ ht A := by rw [sup_comm]; exact ht_sup_neutral h.bdl k.neutral
  have nγ : n * γ ^ 2 ≤ 1 := by nlinarith
  have wa := mul_pos pw pa
  have e0 := exc_nonneg X (K ⊔ A)
  have z₁ : exc X (K ⊔ A) * (n * η) ≤ 3 * (1 - rk A) := by
    refine le_of_mul_le_mul_left ?_ pw
    have : 0 ≤ exc X (K ⊔ A) * (n * (γ * w)) := by positivity
    nlinarith [h.ht_le, mul_le_mul_of_nonneg_right nγ wa.le, mul_le_mul_of_nonneg_right (γ2.trans γ1) wa.le]
  have z₂ : exc X (K ⊔ A) ≤ η / 2 * (1 - rk A) := by nlinarith [mul_le_mul_of_nonneg_left hn e0, mul_le_mul_of_nonneg_left z₁ pη.le]
  have r : 1 - 7 * n * γ ≤ rk X / rk N := by rw [le_div_iff₀ pN]; rw [excess_of_ge₂ lX] at eX; linarith
  have s : 1 - η / 2 ≤ exc X A / (1 - rk A) := by nlinarith [h.rk_le nX lX]
  rw [le_div_iff₀ pa] at s
  have := excess_triangle₄ X (K ⊔ A) A
  rw [show exc (K ⊔ A) A = exc K A by simp [exc]] at this
  linarith

theorem h0_le_of_share {η : ℝ} (b : Bdl A) (n : Neutral K) (pw : 0 < w) (pη : 0 < η) (η1 : η ≤ 1) (i : IsIdeal J)
    (m : ∫ v, J v = (1 - η) * w) (s : (1 - η) * (1 - rk A) ≤ exc K A) (v : van J K A ≤ η * w * (1 - rk A))
    (d : ht A ≤ (1 + η) * w * (1 - rk A)) : h0 A ⊤ (-w) ≤ 4 * η * w * (1 - rk A) := by
  refine GaussianFoundations.h0_le (subquotient_top_of_bundle b) fun Y bY l _ => ?_
  have z := excess_mul_integral_le i n bY
  have e : 1 - rk Y - η * (1 - rk A) ≤ exc K Y := by
    have := rk_mono (sup_le_sup_left l K); rw [exc] at *; linarith
  have e' : exc K Y ≤ 1 - rk A := by rw [exc]; linarith [rk_le_one (K ⊔ Y), rk_mono l]
  rw [m] at z
  nlinarith [van_anti i bY l K, mul_le_mul_of_nonneg_left e pw.le, mul_le_mul_of_nonneg_left e' (mul_pos pη pw).le]

variable {Ω' k₀ R : Lin} [World Ω'] [Sheaves Ω'] [Places Ω'] [Tensor k₀] [Complete k₀] [IsRich k₀] [Tensor R] {c : SitedFieldEmbedding k₀ R}
  {ρ : SitedFieldEmbedding R Ω} {ρ' : SitedFieldEmbedding R Ω'}

theorem IsRealisation.rk_le (r : IsRealisation c ρ) {N : k₀.Sub Unit} {A : R.Sub Unit} {Λ e : ℝ} (p : 0 ≤ Λ)
    (h : ∀ X ≤ N, rk X ≤ Λ * exc (c X) A + e) (n : Neutral X) (l : X ≤ ρ (c N)) : rk X ≤ Λ * exc X (ρ A) + e := by
  obtain ⟨C, -, k⟩ := (IsRich.out (k := k₀)).exists_isCompl (X := N) (Nullstellensatz.Constants.le_baseConstantPart (by simp))
  have key {L : Lin} [Ranked L] {N C X : L.Sub Unit} (A : L.Sub Unit) (d : N ⊓ C = ⊥) (l : X ≤ N) :
      cost (N ⊓ A ⊔ C) Λ (X ⊔ C) = 1 - rk C - rk X + Λ * exc X A := by
    have f {Y} (l : Y ≤ N) : rk (Y ⊔ C) = rk Y + rk C := by
      rw [← rk_sup_add_inf, le_bot_iff.1 ((inf_le_inf_right C l).trans d.le), rk_bot, add_zero]
    have : exc (X ⊔ C) (N ⊓ A ⊔ C) = exc X (N ⊓ A) := by
      rw [exc, exc, ← sup_sup_distrib_right, f (sup_le l inf_le_left), f inf_le_left]; ring
    rw [cost, this, f l, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 l]; ring
  obtain ⟨K, m⟩ := r.minimiser (c N ⊓ A ⊔ c C) p
  have d : c N ⊓ c C = ⊥ := by rw [← Hom.map_inf, k.inf_eq_bot]; simp
  have h₁ : hull (ρ (c N ⊓ A ⊔ c C)) Λ ≤ cost (ρ (c N ⊓ A ⊔ c C)) Λ (X ⊔ ρ (c C)) :=
    ciInf_le (f := fun K : {K : Ω.Sub Unit // Neutral K} => cost _ Λ K.1)
      ⟨0, by rintro _ ⟨K, rfl⟩; exact add_nonneg (sub_nonneg.2 (rk_le_one _)) (mul_nonneg p (exc_nonneg ..))⟩ ⟨_, Neutral.sup n (r.neutral C)⟩
  rw [← m, Hom.map_sup, Hom.map_inf, key _ (by rw [← Hom.map_inf, d]; simp) l] at h₁
  have h₂ : cost (c N ⊓ A ⊔ c C) Λ (c (K ⊔ C)) ≤ cost (c N ⊓ A ⊔ c C) Λ (c K) := by
    have : c K ⊔ c C ⊔ (c N ⊓ A ⊔ c C) = c K ⊔ (c N ⊓ A ⊔ c C) := by ac_rfl
    simp only [cost, exc, Hom.map_sup, this]; linarith [rk_mono (le_sup_left : c K ≤ c K ⊔ c C)]
  have : K ⊔ C = (K ⊔ C) ⊓ N ⊔ C := by rw [inf_sup_assoc_of_le _ le_sup_right, k.sup_eq_top, inf_top_eq]
  rw [this, Hom.map_sup, key _ d (c.le_iff.2 inf_le_right)] at h₂
  simp only [Emb.rk_eq] at h₁ h₂
  linarith [h ((K ⊔ C) ⊓ N) inf_le_right]

def Matches (ρ : SitedFieldEmbedding R Ω) (ρ' : SitedFieldEmbedding R Ω') (l : ℝ) (J : Ω.Place → ℝ) (J' : Ω'.Place → ℝ) : Prop :=
  ∫ v, J' v = l * ∫ v, J v ∧ ∀ K A : R.Sub Unit, van J' (ρ' K) (ρ' A) = l * van J (ρ K) (ρ A)

variable {N K : k₀.Sub Unit} {A : R.Sub Unit} {J' : Ω'.Place → ℝ} {l : ℝ}

theorem IsKernel.transfer (k : IsKernel w ε (ρ (c N)) (ρ A) J (ρ (c K))) (r' : IsRealisation c ρ') (p : 0 < l) (m : Matches ρ ρ' l J J') :
    IsKernel (l * w) ε (ρ' (c N)) (ρ' A) J' (ρ' (c K)) where
  neutral := r'.neutral K
  le := by simpa using k.le
  le_rk := by simpa [m.1, mul_div_mul_left _ _ p.ne'] using k.le_rk
  van_le := by have := k.van_le; simp only [m.2, Emb.rk_eq] at this ⊢; nlinarith

theorem IsComplete.transfer (h : IsComplete w ε (ρ (c N)) (ρ A)) (r : IsRealisation c ρ) (r' : IsRealisation c ρ') (p : 0 < l) (pw : 0 < w)
    (pε : 0 < ε) (ε1 : ε ≤ 1) (e : ht (ρ' A) = l * ht (ρ A)) (k : IsKernel w ε (ρ (c N)) (ρ A) J (ρ (c K))) (i : IsIdeal J')
    (m : Matches ρ ρ' l J J') (d : ∫ v, J v = (1 - ε) * w) (s : (1 - ε) * (1 - rk A) ≤ exc (c K) A) :
    IsComplete (l * w) (4 * ε) (ρ' (c N)) (ρ' A) := by
  have pN : 0 < rk N := by simpa using h.rk_pos
  have pa : 0 < 1 - rk A := by simpa using corank_pos h.ne_top
  refine ⟨r'.neutral N, fun z => ?_, r'.bdl A, fun z => ?_, fun {X} n o => ?_, ?_⟩
  · have := congrArg rk z; simp only [Emb.rk_eq, rk_bot] at this; linarith
  · have := congrArg rk z; simp at this; linarith
  · have := r'.rk_le (N := N) (A := A) (Λ := rk N / (1 - rk A)) (e := ε * rk N) (by positivity) (fun X o => by
      have := h.rk_le (r.neutral X) (by simpa)
      simp only [Emb.rk_eq, Emb.excess_hom_eq] at this
      rw [div_le_iff₀ pN] at this; exact this.trans_eq (by ring)) n o
    simp only [Emb.rk_eq]
    rw [div_le_iff₀ pN]
    refine this.trans ?_
    rw [add_mul, div_mul_comm]; nlinarith
  · refine h0_le_of_share (r'.bdl A) (r'.neutral K) (mul_pos p pw) pε ε1 i (by rw [m.1, d]; ring) (by simpa using s) (k.transfer r' p m).van_le ?_
    have := h.ht_le; simp only [e, Emb.rk_eq] at this ⊢; nlinarith

end Maass.Descent
