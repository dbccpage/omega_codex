import Gln.GaussianModel.RankTwo.Planes.BoundedLines.Estimate
import Gln.GaussianModel.RankTwo.Planes.BoundedLines.Barycentre
import Gln.GaussianModel.RankTwo.Planes.BoundedLines.ColouredLatticeMarks
import Gln.GaussianModel.RankTwo.Planes.Codes.ColouredPlaneWords

noncomputable section
namespace RankTwoForms.Planes.Bounded
open GaussianFoundations Maass Lin.Sub Lattices Pascal Codes Finset Matrix
open Shadow (marked)
open scoped BigOperators
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Basics] [Heights] (F : Frame W (area τ)) {Γ Γ₀ : Grid} {n : Ideal FldInt} {R : ℕ} [Letters.Clear n]
  (k : Letters.Level n) {P : Board} {S : Set Site} {Y : Letters.Place n → L.Sub Unit} {A ϱ l h ε η δ κ p p' : ℝ} {I : Type} {Λ : I → Lin} [∀ j, Ranked (Λ j)]
  {T : Finset I} {Δ : I → ℝ} {φ : ∀ j, Spec L (Λ j)}

theorem liouville_rk_code_and_solutions (liou : Liouville T Δ φ) (Φ : Polys τ P ϱ l) (s : Γ.side ≤ ϱ) :
    HasTotalErrorLe T Δ (fun j => (rk (Γ.pascal F k P) - rk (Φ.low F Γ k (φ j))) / (P.s * P.w)) l ∧ ∀ X, Neutral X →
      HasTotalErrorLe T Δ (fun j => (rk (φ j (Γ.pascal F k P) ⊓ φ j X) - rk (Γ.pascal F k P ⊓ X)) / (P.s * P.w)) l := by
  obtain ⟨b, u⟩ := Φ.ht_eval_le F k s
  have q := mul_pos P.s.pos P.w.pos
  have a := liou.sum_le .snd b
  have b' := (Γ.on_pascal F k P).2
  have l0 j := sub_nonneg.2 ((rk_mono (Φ.low_le F k s (φ := φ j))).trans_eq (Spec.rk_eq ..))
  have := ht_nonneg (X := (Φ.eval F Γ k).graph ⊓ ker .snd) (by in_class)
  simp only [Φ.map_graph F k s, ← Polys.low.eq_1] at a
  refine ⟨⟨fun j => div_nonneg (l0 j) q.le, ?_⟩, fun X x => ⟨fun j => div_nonneg (sub_nonneg.2 (Shadow.rk_inf_le_spec ..)) q.le, ?_⟩⟩ <;>
    simp only [← mul_div_assoc, ← sum_div, div_le_iff₀ q]
  · linarith [ht_nonneg b']
  · linarith [Shadow.sum_inf_le liou b' x.1, x.2, ht_nonneg (Bdl.inf b' x.1), ht_nonneg (Bdl.sup b' x.1),
      sum_nonneg fun j m => mul_nonneg (liou.nonneg j m) (l0 j)]

variable {F} in
theorem exists_errors [Congruences] (X : Spelling F Γ Γ₀ S (Y ∘ corner Γ) A) (ρ : Letters.Reader W (Γ.Tile n) S X.J) (side : Γ.side = width) (side₀ : Γ₀.side = stableSide)
    (hκ : κ * Γ.side ^ (2 * fldDeg) = 1 / 10) (κ1 : κ ∈ Set.Icc 0 1) (y : ∀ u, Neutral (Y u) ∧ On S (Y u)) (fresh : Disjoint S F.sites)
    (tiny : ε * reach Γ.side ∈ Set.Icc 0 1) (mesh : Adele.cellSize * Γ.mesh + ε * reach Γ.side ≤ η) (d0 : 0 ≤ δ) (d : (#(square R) + 1) * (2 * δ) ≤ h)
    (liou : Liouville T Δ φ) (s : P.Bound l) (Φ : Polys τ P Γ.side l) :
    ∃ e, HasTotalErrorLe T Δ e ((100 * A + 2) * l) ∧ ∀ j ∈ T, ∀ {M : Window F (φ j)} {r k' E E'}, M.Fits k P r h ε k' →
      (∀ a, ‖lat (r⁻¹.val.1 • axes P) a‖ ≤ reach Γ.side → a ∈ square R) → Suits R S Y E E' (r⁻¹.val.1 • axes P) k' p p' (κ ^ 2 / 100) η δ →
        κ * p ≤ 𝔼 t, rk (φ j (ρ.cell (X.word P k) t) ⊓ φ j (E (corner Γ t))) + (h + X.unstable.count P k + e j) ∧
        𝔼 t, exc (φ j (ρ.cell (X.word P k) t)) (φ j (E' (corner Γ t))) ≤ κ ^ 2 / 100 * p + (h + X.unstable.count P k + e j) := by
  obtain ⟨e, e0, sum, slack⟩ := ρ.exists_slack (X.word P k) liou
  have c₁ : HasTotalErrorLe T Δ e (100 * (A * l)) := ⟨e0, by grw [sum, (div_le_iff₀' (by positivity)).2 (X.size k s).1]⟩
  have c₂ := (liouville_rk_code_and_solutions F k liou Φ (Γ := Γ₀) (by linarith [stableSide_le])).1
  have c₃ := (liouville_rk_code_and_solutions F k liou Φ le_rfl).2 (marked _ (Y ∘ corner Γ)) (by have n u := (y u).1; simp only [marked, Function.comp]; in_class)
  refine ⟨_, ((c₁.add c₂).add c₃).mono (by linarith), fun j m M r k' E E' f sq su => ?_⟩
  have q := mul_pos P.s.pos P.w.pos
  have big : P.s * P.w ≤ Γ.unit P := le_mul_of_one_le_left q.le (one_le_pow₀ (by linarith [le_width]))
  have vol : κ * p * Γ.unit P = p * (P.s * P.w) / 10 := by unfold Grid.unit; linear_combination p * (P.s * P.w) * hκ
  have p0 : p ∈ Set.Icc 0 1 := (su.e 0).2.2.1 ▸ ⟨rk_nonneg _, rk_le_one _⟩
  have p0' : p' ∈ Set.Icc 0 1 := (su.e' 0).2.2 ▸ ⟨rk_nonneg _, rk_le_one _⟩
  have κ0 : 0 ≤ κ ^ 2 * p := mul_nonneg (sq_nonneg _) p0.1
  have κ2 : κ ^ 2 * p ≤ κ * p := mul_le_mul_of_nonneg_right (sq_le κ1.1 κ1.2) p0.1
  have l0 := c₂.nonneg j
  have g0 := c₃.nonneg j
  generalize hl : (rk (Γ₀.pascal F k P) - _) / (P.s * P.w) = lo at l0 ⊢
  generalize hg : (rk (φ j (Γ.pascal F k P) ⊓ _) - _) / (P.s * P.w) = g at g0 ⊢
  rw [div_eq_iff q.ne'] at hg
  have off {X : L.Sub Unit} (o : On S X) : On F.sitesᶜ X := On.mono o fresh.subset_compl_right
  have u0 := add_nonneg (X.unstable_nonneg P k) l0
  have est {c Y} := f.estimate Γ Γ₀ Φ (c := c) (Y := Y) side side₀ (by rw [X.unstable_eq, ← hl]; field) u0 sq tiny mesh (by positivity) d
  have st {E : _ → L.Sub Unit} {Z} (s : Letters.Steady E Z k' R η δ) : Letters.Steady E Z k' R η (2 * δ) :=
    fun u u' a m e l => by linarith only [s u u' a m e l, d0]
  have one := (est (Y := Y ⊔ E') (c := p' + κ ^ 2 / 100 * p) (fun u => ⟨Class.sup _ (y u).1 (su.e' u).1, off (Class.sup _ (y u).2 (su.e' u).2.1)⟩)
    (by linarith only [κ0, p0'.1])).1 (by linarith only [κ2, p0'.2, mul_le_of_le_one_left p0.1 κ1.2, p0.2])
    (fun u X ι _ F o m ν H => by linarith only [su.thin u X ι F o m ν H, d0]) fun u u' e l => by
      have z {Z} : Letters.place Z k' 0 = 0 := by simp [Letters.place, ← Pi.zero_def]
      have := su.steady' u u' 0 (by simp)
      rw [z, add_zero] at this
      grw [Pi.sup_apply, Pi.sup_apply, dist_sup_sup, su.cont u u' e l, this e l, two_mul]
  have two := (est (fun u => ⟨(su.e u).1, off (su.e u).2.1⟩) p0.1).2 (fun u => (su.e u).2.2.1) (st su.steady)
  have two' := (est (fun u => ⟨(su.e' u).1, off (su.e' u).2.1⟩) p0'.1).2 (fun u => (su.e' u).2.2) (st su.steady')
  have cut := excess_marked_le F Γ k P M.modular.specialisationCondition (E := E ∘ corner Γ) (E' := (E ⊓ Y) ∘ corner Γ) (fun _ => (su.e _).1) (fun _ => off (su.e _).2.1)
    (fun _ => off (Class.inf _ (su.e _).2.1 (y _).2)) (fun _ => inf_le_left) fun t => (excess_eq_rank_sub_rank_inf₂ ..).ge.trans (su.e _).2.2.2
  have slack {E : Letters.Place n → L.Sub Unit} (o : ∀ u, On S (E u) ∧ Neutral (E u)) :=
    (X.sols_word P k (E ∘ corner Γ) M.modular.specialisationCondition fun _ => o _).ge.trans (slack j m _ fun _ => (o _).1)
  have mk (E : Γ.Tile n → L.Sub Unit) : marked (Γ.Block P) (φ j <| E ·) = φ j (marked _ E) := by simp only [marked, Lax.map_pi, Lax.map_pow]
  have rank := (ρ.rk_cell _).trans (X.rk_word P k)
  have u := mul_pos (Γ.unit_pos P) four_pos
  simp only [mk, div_div, div_le_iff₀ u, eq_div_iff u.ne'] at slack rank
  simp only [Letters.meet, excess_eq_rank_sub_rank_inf₂, Function.comp_apply] at slack rank cut
  have e₁ := mul_nonneg (add_nonneg f.h_pos.le u0) u.le
  have e₂ := mul_nonneg g0 u.le
  generalize Γ.pascal F k P = C at *
  have mono {E E' : Letters.Place n → L.Sub Unit} (l : E ≤ E') : φ j (marked (Γ.Block P) (E ∘ corner Γ)) ≤ φ j (marked _ (E' ∘ corner Γ)) :=
    (φ j).mono fun x => by simp only [marked, Lin.Sub.mem_pi, Lin.Sub.mem_pow]; exact fun h t k => l _ (h t k)
  have le := (φ j).inf_le C (marked _ (Y ∘ corner Γ))
  constructor <;> refine le_of_mul_le_mul_right ?_ u
  · have a := rk_le_rk_add_excess (φ j C ⊓ φ j (marked _ (Y ∘ corner Γ)) ⊓ φ j (marked _ (E ∘ corner Γ))) (φ j (C ⊓ marked _ (Y ∘ corner Γ)) ⊓ φ j (marked _ (E ∘ corner Γ)))
    grw [excess_inf_right_le, excess_of_ge₂ le, Spec.rk_eq, hg, inf_assoc, ← le_inf (mono (inf_le_right (a := E))) (mono (inf_le_left (b := Y)))] at a
    linarith only [slack fun u => ⟨(su.e u).2.1, (su.e u).1⟩, a, two, cut, vol, e₁, e₂, mul_le_mul_of_nonneg_left big g0, mul_le_mul_of_nonneg_right κ2 u.le, mul_nonneg κ0 u.le]
  · have a := excess_mono₃ (le.trans (inf_le_inf_left _ (mono (le_sup_left (b := E'))))) (inf_le_right (a := φ j C) (b := φ j (marked _ (E' ∘ corner Γ))))
    rw [excess_of_ge₂ (inf_le_inf_left _ (mono le_sup_right)), excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] at a
    simp only [excess_eq_rank_sub_rank_inf₂, expect_sub_distrib, Spec.rk_eq]
    linarith only [slack fun u => ⟨(su.e' u).2.1, (su.e' u).1⟩, a, one, two', rank, e₁, e₂, mul_nonneg l0 u.le, mul_le_mul_of_nonneg_left big κ0, mul_nonneg κ0 u.le]

end RankTwoForms.Planes.Bounded
