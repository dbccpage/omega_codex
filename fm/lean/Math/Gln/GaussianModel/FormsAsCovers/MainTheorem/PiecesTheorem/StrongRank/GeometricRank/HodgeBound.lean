import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.SmallEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.NormBounds

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Transport Robustness.Polytopes
open Grand.Limit (Divisors IsConvex majorant majorant_pos)

theorem negligible_of_le {P : Type} [Divisors P] {d} {X : Summit.Model P d} {Z v : P → ℝ} {c : ℝ} (pos : 0 ≤ Z) (le : v ≤ c • Z) : X.Negligible Z v := fun _ big =>
  (eventually_ge_atTop c).mono fun _ l => .of_nonneg (sub_nonneg.2 (le_add_of_nonneg_of_le big.nonneg (le.trans (smul_le_smul_of_nonneg_right l pos))))

theorem eventually_swap {ι α : Type} [Countable ι] {l : Filter α} [CountableInterFilter l] {p : ι → ℕ → α → Prop} (k : ∀ n, ∀ᶠ i in atTop, ∀ᶠ H in l, p n i H) :
    ∀ᶠ H in l, ∀ n, ∀ᶠ i in atTop, p n i H := eventually_countable_forall.2 fun n =>
  (eventually_countable_forall.2 fun i => eventually_imp_distrib_left.2 (@id (∀ᶠ H in l, p n i H))).mono fun _ => (k n).mono

variable {P : Type} {n d : ℕ} [Grand.HasField n] [NeZero n] [Graph.Meets d P] {X : Summit.Model P (d + 1)} {χ : P → Grand.Chain n} {U : P × ℝ → ℝ} {M a b : ℝ}

set_option maxHeartbeats 1600000 in
theorem exists_hodge (k : IsShtukas X χ) (Θ : Thetas n) (M0 : 0 < M) (low : ∀ c ≥ (0 : ℝ), Low χ (c * M) (c • majorant)) (cU : IsConvex U) (a0 : 0 < a) (b0 : 0 < b) (slack : ℝ) :
    ∃ A > 0, ∀ᶠ j in atTop, ∀ᶠ H in Fibres.polars (P × ℝ), X.line.IsBig H.1 → ∃ h : Deg H, (IsAmple (X.line.self.all.rich H) h ∧ 0 ≤ h.1 ∧ IsConvex (h.1 - U)) ∧ ∀ κ > (0 : ℝ),
      ∃ u : Deg H, (∀ x, u.1 x = b * Θ.Q χ j x.1 + κ * H.1 x) ∧ IsAmple (X.line.self.all.rich H) u ∧ ∀ ν > 0, ∀ᶠ Δ in 𝓝[>] 0, ∀ ⦃Z : Deg H⦄ ⦃N : ℕ → ℝ⦄ ⦃t⦄ ⦃𝒵 : ℕ → Set _⦄ ⦃c : ℝ⦄,
        Tendsto N atTop atTop → IsConvex Z.1 → 0 ≤ Z.1 → (∀ x, legs χ x.1 + |x.2| ≤ c * Z.1 x) →
        (∀ i, (𝒵 i).Finite ∧ AreSmall X.line.self (𝒵 i) ((Hecke.supportFrameCostConst (d + 1 + 1))⁻¹ • (u + N i • Z))) → Deep X.line atTop (H := fun _ => H) t 𝒵 (h + N · • Z) a →
        (∀ ⦃W⦄ ⦃v : Deg H⦄, IsConvex W → 0 ≤ W → IsConvex (v.1 - slack • W) → Deep X.line atTop (H := fun _ => H) t (insert W <| 𝒵 ·) (h + v + N · • Z) Δ) →
          Deep X.line atTop (H := fun _ => H) t 𝒵 (u + N · • Z) A ∧
            ∀ ⦃W : Deg H⦄, IsConvex W.1 → 0 ≤ W.1 → Deep X.line atTop (H := fun _ => H) t (insert W.1 <| 𝒵 ·) (u + A • W + N · • Z) ν := by
  obtain ⟨m, size⟩ := cU.exists_size
  have m0 := size.nonneg; have := cost_twist_constant_pos (d + 1 + 1) 1
  have cM {P : Type} [Divisors P] : IsConvex (majorant : P → ℝ) := Divisors.majorant_mem
  obtain ⟨B, B0, B', key⟩ := Robustness.Fine.exists_bounded k Θ X.toLine ⟨0, {W | IsConvex W ∧ 0 ≤ W}, ∅, ⊥, ∅, ∅, slack⟩ (M := (2 * m + 1) * M) (by positivity) b0
  obtain ⟨A, A0, A₁, A₂, A₃⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (B * (2 * (cost (d + 1 + 1) 1 * a) + 1))).and
    ((eventually_ge_atTop slack).and (eventually_ge_atTop (Hecke.supportFrameCostConst (d + 1 + 1)))))).exists
  refine ⟨A, A0, ?_⟩
  filter_upwards [key, k.div_nonneg Θ] with j key effective
  have hull (γ) := (isHull_hull k.units (Θ.finite j) (Θ.nonempty j) γ).convex
  have zeros (i) : IsConvex (Θ.div χ j i ∘ Prod.fst ⊔ 0 : P × ℝ → ℝ) := Divisors.sup_mem (convex_fst (hull _)) IsConvex.zero
  filter_upwards [eventually_deg (cU.add (cM.const_mul m0)), eventually_deg (convex_fst (u := Θ.Q χ j) (hull _)), eventually_countable_forall.2 (eventually_deg <| zeros ·)] with H mU mQ mW big
  obtain ⟨e, upper⟩ := IsConvex.exists_size H.2
  have e0 := upper.nonneg
  obtain ⟨h, eh⟩ : ∃ h : Deg H, ∀ x, h.1 x = U x + m * majorant x + (e + 1)⁻¹ * H.1 x := ⟨⟨_, mU⟩ + (e + 1)⁻¹ • (convex _).polar H, fun _ => rfl⟩
  have am : IsAmple (X.line.self.all.rich H) h := ample_above (δ := (e + 1)⁻¹) (by positivity) ((cU.add (cM.const_mul m0)).congr fun _ => by rw [eh]; ring)
  have h0 : 0 ≤ h.1 := fun x => (add_nonneg (neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (size x))) (mul_nonneg (by positivity) (big.nonneg x))).trans (eh x).ge
  refine ⟨h, ⟨am, h0, ((cM.const_mul m0).add (IsConvex.const_mul (c := (e + 1)⁻¹) H.2 (by positivity))).congr fun _ => by rw [Pi.sub_apply, eh]; ring⟩, fun κ κ0 => ?_⟩
  obtain ⟨u, eu⟩ : ∃ u : Deg H, ∀ x, u.1 x = b * Θ.Q χ j x.1 + κ * H.1 x := ⟨b • ⟨_, mQ⟩ + κ • (convex _).polar H, fun _ => rfl⟩
  have ample : IsAmple (X.line.self.all.rich H) u := ample_above κ0 (((convex_fst (u := Θ.Q χ j) (hull _)).const_mul b0.le).congr fun _ => by rw [eu]; dsimp; ring)
  obtain ⟨R, R0, -, (round : IsConvex (R • u.1 - h.1))⟩ := ((eventually_gt_atTop (0 : ℝ)).and (ample.eventually h)).exists
  refine ⟨u, eu, ample, fun ν ν0 => ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((eventually_mul_le (B' R⁻¹ * 2) one_pos).and (eventually_mul_le (B * (2 + B' R⁻¹ * 2)) ν0))]
    with Δ Δ0 tiny Z N t 𝒵 c top cZ Z0 above small deep edge
  have legs0 (p) : 0 ≤ legs χ p := legs_nonneg χ p
  have most : X.line.AtMost Z.1 h.1 (((2 * m + 1) • majorant) ∘ Prod.fst) := negligible_of_le (c := (2 * m + 1) * c) Z0 fun x => by
    have less : (e + 1)⁻¹ * H.1 x ≤ majorant x := (inv_mul_le_iff₀ (by positivity)).2 (by linarith only [le_of_abs_le (upper x), majorant_pos x])
    have more := le_of_abs_le (size x)
    change max (h.1 x - (2 * m + 1) * majorant x.1) 0 ≤ _ * Z.1 x
    grw [mul_assoc _ c, ← above, ← legs0, zero_add, eh]
    rw [show majorant x = majorant x.1 + |x.2| from rfl] at less more ⊢
    exact max_le (by linarith only [less, more]) (by positivity)
  have F0 := one_pos.trans_le (Hecke.one_le_supportFrameCostConst (d + 1 + 1))
  have main {v : Deg H} (cv : IsConvex v.1) (v0 : 0 ≤ v.1) := key (Z₀ := Z.1) Z0 (negligible_of_le (c := c) Z0 fun x => (le_add_of_nonneg_right (abs_nonneg _)).trans (above x))
    (Q' := Θ.Q χ j) (hull _) (fun i _ => by simpa using (effective i).smul (c := 1 / 2) (by simp)) (A := (2 * m + 1) • majorant) (cM.const_mul (by positivity))
    (fun p => mul_nonneg (by positivity) (majorant_pos p).le) (low _ (by positivity)) R⁻¹ (inv_pos.2 R0) (S := ⟨atTop, N, top, 𝒵, t⟩) (h := h) (Z := Z) (u := u + v)
    ⟨deep, fun W k y pos _ _ => edge (k.1.const_mul pos.le) (smul_nonneg pos.le k.2)⟩ a0 Δ0 (fun i => by
      rw [sub_self, add_zero]
      exact ⟨⟨zeros _, le_sup_right⟩, ((eventually_ge_atTop (0 : ℝ)).and ((ample.add cv).eventually ⟨_, mW (i + 1)⟩)).exists.imp fun _ => .imp_right And.right⟩) big
    ⟨am.nef, h0, most⟩ cZ (((round.const_mul (inv_pos.2 R0).le).add cv).congr fun _ => by dsimp; field_simp; ring)
    (((IsConvex.const_mul H.2 κ0.le).add cv).congr fun _ => by dsimp; rw [eu]; ring)
    ⟨(top.eventually_ge_atTop 0).mono fun _ z => (ample.add cv).add (Divisors.smul_mem z cZ), κ • H.1,
      ⟨Divisors.smul_mem κ0.le H.2, smul_nonneg κ0.le big.nonneg, by rw [X.line.vol_smul H.2 κ0.le]; exact mul_pos (by positivity) big.pos⟩, fun y => (top.eventually_ge_atTop y).mono fun _ l =>
        add_le_add (le_add_of_le_of_nonneg (fun x => (le_add_of_nonneg_left (mul_nonneg b0.le (Θ.Q_nonneg (c := χ) j x.1))).trans (eu x).ge) v0) (smul_le_smul_of_nonneg_right l Z0)⟩
    (.of_forall fun i => (small i).imp_right fun k z m => (k z m).imp_right (.imp fun _ => .imp_right (·.mono ((cv.const_mul (inv_pos.2 F0).le).congr fun _ => by dsimp; ring))))
  have first := (main (v := 0) .zero le_rfl).1
  rw [add_zero] at first
  refine ⟨deep_le first (A₁.trans' (by rw [← mul_assoc (B' _)]; gcongr; exact tiny.1)), fun W cv W0 => ?_⟩
  have := (main (v := A • W) (cv.const_mul A0.le) (smul_nonneg A0.le W0)).2 W.1 ⟨cv, W0⟩ 1 one_pos ((IsConvex.add (u := u.1) ample.nef (cv.const_mul (sub_nonneg.2 A₂))).congr fun _ => by dsimp; ring)
    ((top.eventually_ge_atTop 0).mono fun i z => forall_eq.2 ⟨smul_nonneg zero_le_one W0, W, (one_smul ..).symm, (Dom.refl cv).mono
      ((((IsConvex.add (u := u.1) ample.nef (cv.const_mul (sub_nonneg.2 A₃))).add (cZ.const_mul z)).const_mul (inv_pos.2 F0).le).congr fun _ => by dsimp; field_simp; ring)⟩)
  rw [one_smul] at this
  exact deep_le this (le_of_eq_of_le (by ring) tiny.2)

end FormsAsCovers.Summit.Prime.Strong
