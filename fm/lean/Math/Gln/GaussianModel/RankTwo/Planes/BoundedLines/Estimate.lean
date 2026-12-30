import Gln.GaussianModel.RankTwo.Planes.BoundedLines.BoxTests

noncomputable section
namespace RankTwoForms.Planes.Bounded
open GaussianFoundations Maass Lin.Sub Reduction Lattices Pascal Codes Shadow Filter Finset Matrix
open scoped BigOperators
variable {τ : Scale} {L K : Lin} [World L] [Ranked K] {W : AllFields τ L} {F : Frame W (area τ)} {φ : Spec L K} (Γ Γ₀ : Grid)
  {n : Ideal FldInt} [Letters.Clear n] (k : Letters.Level n) {k' : Letters.Level n} (P : Board) {r : Leg} {l h ε η δ c u : ℝ} {R : ℕ} {M : Window F φ}

def width : ℝ := Adele.cellSize * (4 * reach stableSide + 12)

theorem le_width : 20 ≤ width := by unfold width; nlinarith [two_le_reach (two_pos.trans_le two_le_stableSide), Adele.one_le_cellSize]

theorem stableSide_le : stableSide ≤ width := by
  have := two_le_stableSide; have := Adele.cellSize_pos
  unfold width reach; grw [← Adele.one_le_cellSize]; nlinarith [Adele.one_le_cellSize]

variable [Basics] [Heights]

variable (F) in
theorem excess_marked_le (fair : IsLiouvilleReduction φ) {E E' : Γ.Tile n → L.Sub Unit} (ne : ∀ t, Neutral (E t)) (o : ∀ t, On F.sitesᶜ (E t)) (o' : ∀ t, On F.sitesᶜ (E' t))
    (l : E' ≤ E) (e : ∀ t, rk (E t) - rk (E' t) ≤ c) :
    exc (φ (Γ.pascal F k P)) (φ (marked _ E')) ≤ exc (φ (Γ.pascal F k P)) (φ (marked _ E)) + c * Γ.unit P := by
  let A := F.sub (.pi (Γ.space τ k P))
  have a : φ (Γ.pascal F k P) ≤ φ A := φ.mono ((Γ.pascal_le F k P).trans (Acts.sub_pi ..).ge)
  have H {E : Γ.Tile n → L.Sub Unit} (o : ∀ t, On F.sitesᶜ (E t)) : rk (A ⊓ marked _ E) = ∑ t, Γ.unit P / Fintype.card (Γ.Tile n) * rk (E t) := by
    rw [show A ⊓ marked _ E = .pi fun t => F.sub (Γ.space τ k P t) ⊓ (E t).pow _ by ext; simp [A, marked, forall_and], rk_pi]
    refine sum_congr rfl fun t _ => ?_
    rw [rk_inf_pow ⟨_, F.on_sub _, o t⟩, F.rk_sub _ (by simpa only [Fintype.card_coe] using Γ.ratio_tile k P t)]
  refine (excess_triangle₄ _ (φ (A ⊓ marked _ E)) _).trans (add_le_add ?_ ?_)
  · grw [fair.inf_eq (F.neutral_sub _) (by unfold marked; in_class), excess_inf_le₂, excess_eq_zero₂.2 a, zero_add]
  grw [φ.excess_spec_le, ← inf_le_right (a := A) (b := marked _ E'), excess_of_ge₂ (inf_le_inf_left _ fun x => by simpa [marked, -Prod.forall] using fun h t k => l t (h t k)),
    H o, H o', ← sum_sub_distrib]
  have := Γ.unit_pos P
  calc _ ≤ ∑ t : Γ.Tile n, Γ.unit P / Fintype.card (Γ.Tile n) * c := sum_le_sum fun t _ => by grw [← mul_sub, e]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; field

variable {k P} in
theorem Window.Fits.estimate [Congruences] (f : M.Fits k P r h ε k') (Φ : Polys τ P Γ.side l) (side : Γ.side = width) (side₀ : Γ₀.side = stableSide)
    (hu : rk (Φ.low F Γ₀ k φ) = (1 / 2 - u) * (P.s * P.w)) (u0 : 0 ≤ u) (sq : ∀ a, ‖lat (r⁻¹.val.1 • axes P) a‖ ≤ reach Γ.side → a ∈ square R)
    (tiny : ε * reach Γ.side ∈ Set.Icc 0 1) (e : Adele.cellSize * Γ.mesh + ε * reach Γ.side ≤ η) (d0 : 0 ≤ δ) (d : (#(square R) + 1) * δ ≤ h)
    {Y : Letters.Place n → L.Sub Unit} (y : ∀ u, Neutral (Y u) ∧ On F.sitesᶜ (Y u)) (c0 : 0 ≤ c) :
    (c ≤ 2 → Thin Y (r⁻¹.val.1 • axes P) k' R c δ → (∀ u u', u.2 = u'.2 → dist u.1 u'.1 ≤ η → dist (Y u) (Y u') ≤ δ) →
      rk (φ (Γ.pascal F k P) ⊓ φ (marked _ (Y ∘ corner Γ))) ≤ c / 2 * (P.s * P.w) + (h + u) * Γ.unit P) ∧
    ((∀ u, rk (Y u) = c) → Letters.Steady Y (r⁻¹.val.1 • axes P) k' R η δ →
      c / 2 * (P.s * P.w) - (h + u) * Γ.unit P ≤ rk (φ (Γ.pascal F k P) ⊓ φ (marked _ (Y ∘ corner Γ)))) := by
  have h0 := f.h_pos; have cell := Adele.cellSize_pos
  let ν := nullity (r⁻¹.val.1 • axes P) (reach Γ₀.side) ((1 + 6 * h) * (P.s * r)) ((1 + 6 * h) * (P.w * r)) R F
  have ν0 : 0 ≤ ν := rk_nonneg _
  have s₀ : Γ₀.side ≤ Γ.side := by linarith [stableSide_le]
  have r₀ : reach Γ₀.side ≤ reach Γ.side := by unfold reach; gcongr
  have e0 := nonneg_of_mul_nonneg_left tiny.1 (two_pos.trans_le (two_le_reach Γ.side_pos))
  have card := f.card_le
  have small : h ≤ h * ((r / (1 + h)) ^ 2 * (P.s * P.w)) := le_mul_of_one_le_right h0.le <| by
    have : 1 ≤ P.w * (r / (1 + h)) := by
      have := f.one_le; grw [f.h_le] at this ⊢; norm_num; linarith
    grw [← f.w_le]; nlinarith
  have null : ν ≤ (11 * h + u) * ((r / (1 + h)) ^ 2 * (P.s * P.w)) := by
    have := (f.test Γ₀ Φ (fun a l => sq a (l.trans r₀)) (by grw [r₀, tiny.2]) le_rfl s₀ (Y := ⊥) (fun _ => Class.bot _) (fun _ => Class.bot _)
      (sub_nonneg.2 (show ν ≤ _ from rk_le_card _))).2 fun θ t => sub_le_sub (by simp) (t.nullity_le F fun a l => sq a (l.trans r₀))
    rw [show marked _ (⊥ : _ → L.Sub Unit) = ⊥ by ext; simp [marked, funext_iff], Lax.map_bot, excess_bot₂, le_div_iff₀ (by positivity), Nat.card_eq_finsetCard, hu] at this
    linarith
  have unit : 2 ^ (2 * fldDeg) * 10 ^ 2 * (P.s * P.w) ≤ Γ.unit P := by
    grw [Grid.unit, side, ← le_width, show (20 : ℝ) = 2 * 10 by norm_num, mul_pow]; gcongr; exacts [by simp, by linarith [fldDeg_pos]]
  have classes : (h + u) * (P.s * P.w) ≤ 2 ^ (2 * fldDeg) * ((h + u) * (P.s * P.w)) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have : 0 ≤ h * (P.s * P.w) ∧ 0 ≤ u * (P.s * P.w) ∧ 0 ≤ 2 ^ (2 * fldDeg) * u * (P.s * P.w) := by and_intros <;> positivity
  have big := Φ.rk_low_le k le_rfl M s₀
  have test {c} := f.test Γ Φ sq tiny.2 e le_rfl (Y := Y ∘ corner Γ) (c := c) (fun _ => (y _).1) fun _ => (y _).2
  refine ⟨fun c2 s l => ?_, fun s l => ?_⟩ <;> grw [← unit]
  · have b := (test (by positivity)).1 fun θ t => show _ ≤ _ + _ * ν + _ from
      t.rk_le F sq (by positivity) (by positivity) f.fine (by rw [side, side₀, width]; linarith) d0 s l
    replace b := b.trans (c := (c / 2 + 23 * h + 2 ^ (2 * fldDeg) * (11 * h + u)) * (P.s * P.w)) <| (div_le_iff₀ (by positivity)).2 <| by
      grw [card, null]; linarith [mul_le_mul_of_nonneg_right c2 (h0.le.trans small)]
    have a := excess_mono₃ (Φ.low_le F k le_rfl (φ := φ)) (le_refl (φ (marked _ (Y ∘ corner Γ))))
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, φ.rk_eq] at a
    linarith [Γ.rk_pascal_le F k P]
  · have c1 : 0 ≤ 1 - c := sub_nonneg.2 (s 0 ▸ rk_le_one _)
    have b := (test (c := ((1 - c) / 2 + 12 * h) * (P.s * P.w) * (r / (1 + h)) ^ 2) (by positivity)).2 fun θ t => by
      linarith [t.le_rk (S := (1 + 6 * h) * (P.s * r)) (W := (1 + 6 * h) * (P.w * r)) F sq d0 s (fun _ => (y _).2) l,
        mul_le_mul_of_nonneg_left card c1, mul_nonneg c0 (h0.le.trans small)]
    rw [mul_div_cancel_right₀ _ (by positivity), excess_eq_rank_sub_rank_inf₂] at b
    grw [← Φ.low_le F k le_rfl]; linarith

end RankTwoForms.Planes.Bounded
