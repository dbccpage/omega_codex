import Gln.GaussianModel.RankTwo.Descent.Frames.AuxiliarySystemProducts
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Rulings

noncomputable section
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Varieties

namespace Maass.Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) {X : Sys Ω} {B Y : ℕ → Sys Ω} {τ τ' z Λ μ c : ℝ}

theorem exists_pad_family {α : Type} [Countable α] {X : α → ℕ → Sys Ω} (x : ∀ j, V.family.Over (X j)) (p : 0 < z) : ∃ T κ, V.family.IsPad T κ (fun _ => z) ∧
    (∀ j, V.family.Absorbed (T * X j) κ) ∧ ∀ j, ∀ Λ ≥ 0, V.family.hullIn (T * X j) κ Λ = V.family.hullAt (X j) (fun _ => z) Λ := by
  obtain ⟨c, late, h⟩ := exists_auxiliarySystem_of_terms x p
  have := V.pads_neBot p
  choose q k using fun n => (show ∀ᶠ p in V.pads z, c n p by simpa using late n).exists
  exact ⟨_, _, h (fun n => (q n).1) (fun n => (q n).2) k⟩

theorem exists_cube (p : 0 < z) : ∃ B, V.family.Box B fun _ => z :=
  let ⟨T, _, h, _⟩ := V.exists_pad_family (X := Empty.elim) (·.elim) p; ⟨T, h.box⟩

variable {V}

theorem hullAt_mul_cube (x : X.Over V.const V.field) (v : V.family.Box B fun _ => τ) (p : 0 < z) (l : 0 ≤ Λ) :
    V.family.hullAt ((fun _ => X) * B) (fun _ => z) Λ = V.hull X (fun _ => z + τ) Λ := by
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨Y, y, h⟩ := V.exists_absorbed_pads ((V.tendsto_pads (z + τ) x l).eventually (Metric.closedBall_mem_nhds _ e))
  have o := v.even.over
  have t0 : 0 ≤ τ := v.even.nonneg 0
  have x : V.family.Over fun _ => X := .of_forall fun _ => x
  obtain ⟨T, κ, t, a, k⟩ := V.exists_pad_family (X := ![B, B * Y, (fun _ => X) * B]) (fun j => by fin_cases j; exacts [o, o.mul y, x.mul o]) p
  have full := (k 0 (∏ _ : Fin 2, (z + τ)) (by positivity)).trans (v.hullAt_eq p (by positivity))
  have h := h (T := T * B) ⟨fun _ => by positivity, t.unit_pos, t.box.mul v, by simpa using full, a 0⟩ (mul_assoc T .. ▸ a 1)
  refine (congrArg (dist · _) (k 2 Λ l)).ge.trans (Metric.isClosed_closedBall.mem_of_tendsto (tendsto_hullIn (t.box.even.over.mul (x.mul o)) t.unit_pos l) ?_)
  simpa [mul_assoc, mul_comm X, Varieties.const] using h

theorem hull_mono_width (x : X.Over V.const V.field) (p : 0 < τ) (lt : τ < τ') (l : 0 ≤ Λ) : V.hull X (fun _ => τ) Λ ≤ V.hull X (fun _ => τ') Λ := by
  obtain ⟨B, v⟩ := V.exists_cube (sub_pos.2 lt)
  have o : V.family.Over fun _ => X := .of_forall fun _ => x
  obtain ⟨T, κ, t, -, k⟩ := V.exists_pad_family (X := ![fun _ => X, (fun _ => X) * B]) (Fin.forall_fin_two.2 ⟨o, o.mul v.even.over⟩) p
  have := hullIn_le_mul (t.box.even.over.mul o) v.even.over t.unit_pos l
  rw [mul_assoc] at this
  simpa [hullAt_mul_cube x v p l, hullAt_family] using (k 0 Λ l).ge.trans (this.trans (k 1 Λ l).le)

theorem hull_le_cube (x : X.Over V.const V.field) (v : V.family.Box B fun _ => τ) (p : 0 < τ) (l : 0 ≤ Λ) :
    V.hull X (fun _ => τ) Λ ≤ V.family.hull ((fun _ => X) * B) Λ := by
  have : Tendsto (fun (z : ℝ) (_ : Fin 2) => z) (𝓝[>] 0) (𝓝[{a | ∀ i, 0 < a i}] 0) :=
    (continuous_pi fun _ => continuous_id).continuousWithinAt.tendsto_nhdsWithin fun _ h _ => h
  refine ge_of_tendsto ((tendsto_hullAt (Over.mul (.of_forall fun _ => x) v.even.over) l).comp this) (eventually_nhdsWithin_of_forall fun z (h : 0 < z) => ?_)
  exact (hull_mono_width x p (by linarith) l).trans (hullAt_mul_cube x v h l).ge

theorem cube_le_hull (x : X.Over V.const V.field) (v : V.family.Box B fun _ => τ) (lt : τ < τ') (l : 0 ≤ Λ) :
    V.family.hull ((fun _ => X) * B) Λ ≤ V.hull X (fun _ => τ') Λ := by
  simpa using (hull_le_hullAt (Over.mul (.of_forall fun _ => x) v.even.over) (fun _ => sub_pos.2 lt) l).trans (hullAt_mul_cube x v (sub_pos.2 lt) l).le

theorem bogomolov_two (y : V.family.Rational Y) (m : 0 ≤ μ) (l : 1 ≤ c) :
    c * V.family.hull Y μ + V.family.hull Y (c ^ 2 * μ) ≤ (c + 1) * ((μ + V.family.vol (V.family.cls Y)) / 2) := by
  have v := volume_nonneg (Nef.cls (𝓕 := V.family) Y)
  rw [← volume_eq_vol (.cls _)]
  obtain rfl | p := m.eq_or_lt
  · rw [mul_zero]; nlinarith [price_hull_le_parameter₂ y.over le_rfl]
  obtain ⟨s, s0, rfl⟩ : ∃ s > 0, s ^ 2 = μ := ⟨√μ, by positivity, Real.sq_sqrt m⟩
  have b := bogomolov (s := .univ) (c := ![c / ((c + 1) * s), 1 / ((c + 1) * s)]) (Λ := ![s ^ 2, c ^ 2 * s ^ 2]) y
    (fun j _ => by fin_cases j <;> dsimp <;> constructor <;> positivity) fun r r0 => by
      simp only [Fin.sum_univ_two, Fintype.card_fin, Matrix.cons_val, div_mul_eq_mul_div, ← add_div, one_mul]
      rw [div_le_iff₀ (by positivity)]
      have c0 : 0 ≤ c := by positivity
      obtain h | h := le_total r s
      · grw [min_le_left, min_le_left]; nlinarith [mul_le_mul_of_nonneg_left h r0]
      obtain k | k := le_total r (c * s)
      · grw [min_le_right, min_le_left]; nlinarith
      · grw [min_le_right, min_le_right]; nlinarith [mul_le_mul_of_nonneg_left k s0.le]
  simp only [Fin.sum_univ_two, Fintype.card_fin, Matrix.cons_val, div_mul_eq_mul_div, ← add_div, one_mul] at b
  rw [div_pow, div_le_iff₀ (by positivity)] at b
  refine (abs_le_of_sq_le_sq' (b.trans ?_) (by positivity)).2
  nlinarith [sq_nonneg ((c + 1) * (s ^ 2 - V.family.volume (V.family.cls Y)))]

end Maass.Variety

namespace RankTwoForms.Surf
variable {k : Lin} [Tensor k] [Complete k] (S : Surf k) {X Y : Sys (Fun k)} {τ : ℝ}

def padVol (X : Sys (Fun k)) (τ : ℝ) : ℝ := (S.degrees X 0 + τ) * (S.degrees X 1 + τ) - ‖(S.cls X).2‖ ^ 2

theorem padVol_le (X τ) : S.padVol X τ ≤ (S.degrees X 0 + τ) * (S.degrees X 1 + τ) := sub_le_self _ (by positivity)

variable {S}

theorem Fixed.vol_mul_cube {B} (x : S.Fixed X) (v : S.V.family.Box B fun _ => τ) : S.V.family.vol (S.V.family.cls ((fun _ => X) * B)) = S.padVol X τ := by
  have a := S.dot_cls_proj X (S.V.family.cls B)
  have b : S.V.family.vol (S.V.family.cls B) = τ ^ 2 := by
    have r (i) := inter_ruling_sq (𝓕 := S.V.family) i 1
    have m := inter_prod_ruling S.V.family
    simp only [mul_one, Fin.prod_univ_two] at r m
    simp [v.cls_eq, Varieties.vol, add_sq, smul_pow, two_mul, add_mul, r, m]; ring
  have c := dot_cls (S := S) X X
  rw [show S.proj (S.V.family.cls B) = (fun _ => τ, 0) by ext i <;> simp [v.cls_eq]; fin_cases i <;> simp, dot_rulings_right] at a
  rw [dot_self] at c
  simp only [Varieties.cls_mul x v.even.rational, Varieties.vol, Fintype.card_fin, Cl.coe_add, sq, add_mul, mul_add, map_add, Nat.factorial_two,
    mul_comm (S.V.family.cls B : S.V.family.Chow) (S.V.family.cls fun _ => X), padVol] at b ⊢
  change _ = (S.cls X).1 0 * (S.cls X).1 1 + τ * (S.cls X).1 1 + ((S.cls X).1 0 * τ + _) - _
  linarith

end RankTwoForms.Surf
