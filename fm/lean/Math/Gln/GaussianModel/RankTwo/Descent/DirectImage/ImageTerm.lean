import Gln.GaussianModel.RankTwo.Descent.DirectImage.Basic
import Gln.GaussianModel.RankTwo.Descent.DirectImage.HallExact

noncomputable section
namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls
set_option linter.unusedSectionVars false
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {T₀ T₂ R : Set Site} {t : Finset (Sys Ω)}
  {τ a' ε θ γ η δ d z c : ℝ} (D : ThickenedDiagonal S T₀ t τ a' ε) (Y : Presented k S) (f : SitedFieldEmbedding S.const.lin k) (P : Set Site → k.Sub Unit → ℝ → k.Sub Unit → Prop) {N A A₀ : Ω.Sub Unit}

def ThickenedDiagonal.expect : ℝ := Y.unit * D.mass * exc D.N D.A

theorem ThickenedDiagonal.expect_pos : 0 < D.expect Y := mul_pos (mul_pos Y.pos D.mass_pos) D.rank_pos

structure Core (T₂ : Set Site) (A₀ : Ω.Sub Unit) (c γ θ : ℝ) where
  T : Set Site
  countable : T.Countable
  off : Disjoint (T₀ ∪ D.T ∪ D.T') T
  (U G L K : (Fun k).Sub Unit)
  const_U : consts k U
  mem_G : consts k G
  mem_L : consts k L
  const_K : consts k K
  good : ∃ R K₀ ε U₀, Y.linear f K₀ ∧ P R K₀ ε U₀ ∧ ε ≤ θ * (D.expect Y * (1 - rk A₀)) ∧ D.T ∪ T₂ ⊆ R ∧ Fun.const k U₀ = U ∧ Fun.const k (U₀ ⊓ K₀) = K
  on : On (Y.sites ∪ T) U ∧ On D.T G ∧ On (Y.sites ∪ T ∪ D.T) L ∧ On (Y.sites ∪ T ∪ D.T ∪ T₂) K
  on_A₀ : On T₂ A₀
  U_le : U ≤ Fun.const k Y.source
  rk_U : γ * rk U * exc D.N D.A ≤ θ * D.expect Y
  G_le : G ≤ up f D.N
  rk_G : rk D.N - rk G ≤ c * (D.κ * exc D.N D.A)
  miss : U ⊓ up f D.N ⊓ L = ⊥
  span : Fun.const k Y.source ⊓ G ≤ U ⊓ up f D.N ⊔ L
  rel_L : D.Rel Y f L ⊥ θ
  K_le : K ≤ U ⊓ up f D.N
  rel_K : D.Rel Y f K A₀ (θ * (1 - rk A₀))
  rank : exc (U ⊓ up f D.N) (up f (D.A ⊔ A₀) ⊔ K) ≤ (1 + 3 * θ) * (D.expect Y * (1 - rk A₀))

variable {D Y f P}

theorem ThickenedDiagonal.Relates.exists (h : D.Relates Y f d η δ) (c : R.Countable) (r : Disjoint R (Y.sites ∪ D.T))
    (n : On (R ∪ Y.sites ∪ D.T ∪ D.T')ᶜ N) (a : On (R ∪ Y.sites ∪ D.T ∪ D.T')ᶜ A) (z1 : 1 ≤ z) (e : IsEvenLe S z η (sys N A)) :
    ∃ K, (∃ X, Y.linear f X ∧ Fun.const k X = K) ∧ consts k K ∧ On (R ∪ D.T')ᶜ K ∧ K ≤ Fun.const k Y.source ⊓ up f (D.N ⊓ N) ∧
      exc (Fun.const k Y.source ⊓ up f (D.N ⊓ N)) K ≤ D.expect Y * D.κ * exc N A * ((z + d) ^ 2 + δ * z ^ 2) ∧ D.Rel Y f K A (δ * exc N A) := by
  obtain ⟨K, m, o, le, b, t⟩ := h R N A z c r n a z1 e
  rw [fn_eq] at le b
  exact ⟨_, ⟨K, m, rfl⟩, by simp, by simpa using o, le, b.trans_eq (by unfold expect; ring),
    fun l => ⟨_, by simp [up_const f (D.const' l)], fun M => M.mono_err (t M l) (mul_right_comm ..).le⟩⟩

theorem exists_core (h : D.Relates Y f d η θ) (supply : Y.Supplies P) (c₀ : T₀.Countable)
    (s : Y.sites ⊆ T₀) (s₂ : T₂ ⊆ T₀ \ Y.sites) (a : On T₂ A₀) (z1 : 1 ≤ z) (one : IsEvenLe S 1 η 1) (e : IsEvenLe S z η (sys ⊤ A₀))
    (large : (z + d) ^ 2 ≤ (1 + θ) * z ^ 2) (flat : (1 - γ) * (z ^ 2 * D.κ) ≤ (sys D.N D.A * sys ⊤ A₀).hull S.const (z ^ 2 * D.κ))
    (c0 : 0 < c) (θ0 : 0 < θ) (γ0 : 0 ≤ γ) (small : γ * (4 * ((1 + d) ^ 2 + θ) / c) ≤ θ) : Nonempty (Core D Y f P T₂ A₀ c γ θ) := by
  obtain ⟨_, _, _, _, -⟩ := D.facts ∅
  have ⟨a0, κ0, m0, u0⟩ := And.intro D.rank_pos (And.intro D.pos (And.intro D.mass_pos Y.pos))
  have rich := (Fun.const k).rich_range
  have kN := up_mem f D.const
  obtain ⟨_, ⟨J, -, rfl⟩, kJ, oJ, -, bJ, rJ⟩ := h.exists (R := T₀ \ Y.sites) (N := ⊤) (A := ⊥) (c₀.mono Set.sdiff_subset) (by placed) (by simp) (by simp) le_rfl one
  obtain ⟨K, ⟨K', lin, eK⟩, kK, oK, lK, bK, rK⟩ := h.exists (R := T₀ \ (Y.sites ∪ T₂)) (c₀.mono Set.sdiff_subset) (by placed) (by simp) (by placed) z1 e
  simp only [inf_top_eq, excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, rk_bot] at lK bJ bK rJ rK
  have oN : On D.T (f (S.const.toLin D.N)) := (Fun.const k).on_iff.1 (by rw [← up_const f D.const]; placed)
  have v0 : 0 < 1 - rk A₀ := by simpa [excess_of_ge₂] using e.over.pos
  have E0 := D.expect_pos Y
  set u := 2 * ((1 + d) ^ 2 + θ) / c * (Y.unit * D.mass) with eu
  have u1 : 0 < u := by positivity
  have c₁ : (T₀ \ Y.sites ∪ D.T').Countable := (c₀.mono Set.sdiff_subset).union D.countable'
  obtain ⟨G, U, lG, oG, lU', oU, rU, bG, span, good⟩ := supply _ D.T _ J K' u (min (min u (θ * (D.expect Y * (1 - rk A₀)))) (c * (D.κ * exc D.N D.A) / 2))
    (c₁.union D.countable) (by placed) (by placed) oN (by placed [(Fun.const k).on_iff.1 oJ]) u1 (by positivity)
  rw [← (Fun.const k).le_iff] at lG span lU'
  simp only [Hom.map_inf, Hom.map_sup, ← up_const f D.const] at lG span
  have kU := (Fun.const k).range_self U
  obtain ⟨L, kL, oL, compl⟩ := rich.exists_isCompl_off (le_baseConstantPart (Class.inf _ (Class.inf _ kU kN) kJ)) c₁ (by placed)
  obtain ⟨T, l₃, c₃, o⟩ := On.exists_countable_family (S := .univ) (X := ![Fun.const k U, L ⊓ Fun.const k J, K]) (by simp)
  have ⟨_, _, _⟩ : On T (Fun.const k U) ∧ On T (L ⊓ Fun.const k J) ∧ On T K := ⟨o 0, o 1, o 2⟩
  clear o l₃
  have rk : γ * rk U * exc D.N D.A ≤ θ * D.expect Y := calc
    _ ≤ γ * (u + u) * exc D.N D.A := by gcongr; exact rU.trans (by simp)
    _ = γ * (4 * ((1 + d) ^ 2 + θ) / c) * D.expect Y := by unfold ThickenedDiagonal.expect; rw [eu]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right small E0.le
  refine ⟨{
    T := T \ (T₀ ∪ D.T ∪ D.T'), countable := c₃.mono Set.sdiff_subset, off := Set.disjoint_sdiff_right
    U := Fun.const k U, G := Fun.const k G, L := L ⊓ Fun.const k J, K := Fun.const k U ⊓ up f D.N ⊓ K
    const_U := kU, mem_G := by simp, mem_L := Class.inf _ kL kJ, const_K := Class.inf _ (Class.inf _ kU kN) kK
    good := ⟨_, _, _, _, lin, good, by simp, by placed, rfl, by rw [Hom.map_inf, eK]; order⟩
    on := ⟨by placed, by placed, by placed, by placed⟩
    on_A₀ := a, U_le := lU', rk_U := by simpa using rk, G_le := lG, rk_G := ?_, miss := by rw [← compl.inf_eq_bot]; ac_rfl, span := ?_
    rel_L := rJ.mono (Class.inf _ kL kJ) inf_le_right (by simp)
    K_le := inf_le_left, rel_K := rK.mono (Class.inf _ (Class.inf _ kU kN) kK) inf_le_right le_rfl, rank := ?_ }⟩
  · rw [← (Fun.const k).excess_hom_eq, ← (Fun.const k).excess_hom_eq (f _ ⊓ _), Hom.map_inf, ← up_const f D.const, excess_of_ge₂ lG, inf_comm (up f D.N), Emb.rk_eq, Emb.rk_eq] at bG
    have : D.expect Y * D.κ * ((1 + d) ^ 2 + θ) = u * (c * (D.κ * exc D.N D.A) / 2) := by unfold ThickenedDiagonal.expect; rw [eu]; field_simp
    rw [Emb.rk_eq]
    exact le_of_mul_le_mul_left (by nlinarith [min_le_right (min u (θ * (D.expect Y * (1 - GaussianFoundations.rk A₀)))) (c * (D.κ * exc D.N D.A) / 2)]) u1
  · have := sup_inf_assoc_of_le L (inf_le_right : Fun.const k U ⊓ up f D.N ⊓ Fun.const k J ≤ _)
    rw [compl.sup_eq_top, top_inf_eq] at this
    order
  · have Λ0 : 0 < z ^ 2 * D.κ := by positivity
    have := mul_rank_le (R := D.T ∪ T₂) (A := up f (D.A ⊔ A₀)) rich Λ0.le kU kN (Class.inf _ (Class.inf _ kU kN) kK) (by placed) (by placed) (by placed)
    rw [sys_mul D.on_N D.on_A (by simp) (by placed), Sys.hull_sys, inf_top_eq, rankModulo_sup_eq_mul_corank (by placed) (by placed), le_div_iff₀ (by positivity)] at flat
    rw [excess_self_inf₃, rawHull_up f D.const Λ0.le, Emb.excess_hom_eq, rankModulo_sup_eq_mul_corank (B := A₀) (by placed) (by placed), Emb.rk_eq] at this
    have b := (excess_mono₃ (inf_le_inf_right (up f D.N) lU') (le_refl K)).trans bK
    refine le_of_mul_le_mul_left ?_ Λ0
    linarith [mul_le_mul_of_nonneg_left flat (rk_nonneg U), mul_le_mul_of_nonneg_left rk (mul_pos Λ0 v0).le,
      mul_le_mul_of_nonneg_left large (mul_pos (mul_pos (D.expect_pos Y) κ0) v0).le]

end RankTwoForms.Descent.Image
