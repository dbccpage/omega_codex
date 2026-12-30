import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.AlongLine
import Gln.GaussianModel.RankTwo.Planes.FarLineRegularity

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices Finset Filter Topology Real Function
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α ι : Type} [Fintype α] {H h : ℝ} {f : (α → Problem) → ℝ} {c : Rows ι} {n : ℕ}

theorem eventually_farLegs {P : Leg × Leg → Prop} : (∀ᶠ l in farLegs, P l) ↔ ∀ᶠ r in atTop.comap Leg.toReal, ∀ w, P (r * w, w) := by
  simp only [farLegs, eventually_comap, Prod.forall, ← Leg.coe_div]
  exact eventually_congr (.of_forall fun _ => ⟨fun h r e w => h _ _ (by rwa [mul_div_cancel_right]), fun h s w e => by simpa using h _ e w⟩)

instance farLegs_neBot : farLegs.NeBot := ⟨fun e => let ⟨_, h⟩ := (eventually_farLegs.1 (eventually_false_iff_eq_bot.2 e)).exists; h 1⟩

theorem farLegs_pos : ∀ᶠ l in farLegs, (0 : ℝ) < l.1 ∧ (0 : ℝ) < l.2 := .of_forall fun l => ⟨l.1.pos, l.2.pos⟩

theorem farLegs_ordered (m : Member) : ∀ᶠ l in farLegs, m.scale 1 * l.2 ≤ m.scale 0 * l.1 :=
  (tendsto_comap.eventually_ge_atTop (m.scale 1 / m.scale 0)).mono fun l h => ((div_le_div_iff₀ (m.pos 0) l.2.pos).1 h).trans_eq (mul_comm ..)

instance : (successive n).NeBot := by
  induction n with
  | zero => exact pure_neBot
  | succ n _ => simp [← frequently_true_iff_neBot, successive, -frequently_const, frequently_bind]; simpa [atTop_neBot]

theorem eventually_genericRows {B : Fin n → G} {P : Rows (Fin n) → Prop} :
    (∀ᶠ c in genericRows B, P c) ↔ ∀ᶠ l in farLegs, ∀ᶠ ζ in successive n, P ⟨fun i => B i * upper (ζ i : Adele), l.1, l.2⟩ := .rfl

instance (B : Fin n → G) : (genericRows B).NeBot :=
  ⟨fun e => (eventually_genericRows.1 (eventually_false_iff_eq_bot.2 e)).exists.elim fun _ h => h.exists.elim fun _ => id⟩

namespace IsCongruenceLipschitz
variable (W)

theorem exists_ordered [Finite ι] (k : 0 < h) (c : Rows ι) (x : α → Entry ι) (e) (κ : Cls) : ∃ d : Rows ι, (d.s / d.w).cls = κ ∧
    (∀ a, (x a).2.scale 1 * d.w ≤ (x a).2.scale 0 * d.s) ∧ ∀ ⦃f⦄, IsCongruenceLipschitz W h 0 f → f (d.array x) ≤ f (fun a => c.on e (x a)) + (Fintype.card α + 1) := by
  obtain ⟨q, ⟨t, cls, pos, norm, H⟩, a, b⟩ := ((frequently_shift W e (κ - (c.s / c.w).cls)).and_eventually <|
    (prime W 0 k (fun a => c.on e (x a)) fun a => mul_pos (half_pos k) (lt_min ((x a).2.leg 0 * c.s).pos ((x a).2.leg 1 * c.w).pos)).and (eventually_all.2 fun a =>
    ((tendsto_prime.atTop_mul_const c.s.pos).const_mul_atTop ((x a).2.pos 0)).eventually_ge_atTop ((x a).2.scale 1 * c.w))).exists
  rw [← norm, ← Leg.coe_mul] at b
  obtain ⟨r, le⟩ := Finite.exists_le fun a => ⌊((t * ((x a).2.leg 0 * c.s) : Leg) : ℝ) / ((x a).2.leg 1 * c.w : Leg)⌋₊
  choose A H using (H · r)
  refine ⟨⟨fun i => c.B i * A i, t * c.s, c.w⟩, mul_div_assoc t _ _ ▸ add_eq_of_eq_sub cls, b, fun _ s => a s _ fun a => ?_⟩
  specialize le a; specialize b a
  unfold Rows.array
  generalize x a = y at le b
  obtain ⟨g | i, m⟩ := y
  · have := (c.frobenius_on (W := W) q 1 0 (.inl g, m) (half_pos k).le (fun _ => le_rfl) nofun e).congr .refl (.stretch (a := t) (b := 1) (by rwa [pow_one]) (by rw [pow_zero]))
    rw [Rows.stretch_on, Rows.stretch, one_mul] at this
    exact (this.mono (half_le_self k.le)).of_le (by gcongr; exact (min_le_left ..).trans (Leg.coe_mul ..).le)
  · simpa only [add_halves, mul_left_comm t, mul_assoc] using! H i (m.g * c.B i) _ _ _ (half_pos k).le (mul_left_comm _ t _ ▸ Member.leg_le b) le

theorem far_on [Finite ι] (k : 0 < h) (c : Rows ι) (x : α → Entry ι) (B : ι → G) (e) :
    ∀ᶠ l in farLegs, ∃ γ : ι → IntMat, ∀ ⦃f⦄, IsCongruenceLipschitz W h 0 f →
      f (Rows.array ⟨fun i => B i * ofInt (γ i), l.1, l.2⟩ x) ≤ f (fun a => c.on e (x a)) + 7 * (Fintype.card α + 1) := by
  refine eventually_farLegs.2 (eventually_of_classes fun κ => ?_)
  obtain ⟨d, rfl, ord, A⟩ := exists_ordered W k c x e κ
  obtain ⟨δ, pos, le⟩ := exists_pos_le fun a => div_pos k (pow_pos (size_pos (x a).2.g) 2)
  obtain ⟨ε, e, leg⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (eventually_all.2 fun a => Rows.near_leg k (x a))
  have : ∀ᶠ q : RayPrime in cofinite, q.Principal → ∃ γ : ι → IntMat,
      ∀ ⦃f⦄, IsCongruenceLipschitz W h 0 f → f (Rows.array ⟨fun i => B i * ofInt (γ i), q.leg ^ 6 * d.s, d.w⟩ x) ≤ f (d.array x) + (Fintype.card α + 1) := by
    filter_upwards [prime W 0 k (d.array x) fun a => mul_pos (half_pos k) (mul_pos ((x a).2.pos 0) d.s.pos), eventually_all.2 fun i =>
      eventually_shape (O := {A | move (B i * A * (d.B i)⁻¹) < δ / 2}) (isOpen_lt (continuous_move.comp ((continuous_const_mul _).mul_const _)) continuous_const) ⟨(B i)⁻¹ * d.B i, by simpa⟩] with q ample m o
    choose γ j _ m using (m · o)
    refine ⟨γ, fun f score => ample score _ fun a => ?_⟩
    have move := (d.near_of_move (half_pos pos).le (fun i => le_of_lt (m i)) (x a)).mono (h' := h / 2)
      (by linarith [(le_div_iff₀' (pow_pos (size_pos _) 2)).1 (le a)])
    have frob := Rows.frobenius (W := W) ⟨fun i => B i * ofInt (γ i) * dil (q.leg ^ 6), d.s, d.w⟩ q 6 0 (x a) (half_pos k).le (fun _ => le_rfl) (by simp)
    simp only [Rows.stretch, pow_zero, one_div, one_mul, dil_inv, mul_inv_cancel_right] at frob
    refine ((Congruent.near move).trans (frob.congr ?_ .refl)).mono (add_halves h).le
    have ord := ord a
    generalize x a = y at ord
    obtain ⟨g | i, m⟩ := y
    · exact .refl
    · simpa [mul_assoc] using Near.lower (B := m.g * (B i * ofInt (γ i) * dil (q.leg ^ 6))) (Member.leg_le ord) (j i)
  filter_upwards [eventually_near_sixth this e (d.s / d.w)] with r H o w
  obtain ⟨q, u, t, ⟨γ, C⟩, near, eq⟩ := H o
  refine ⟨γ, fun f score => ?_⟩
  have D := score.near k fun a => add_zero h ▸ (leg (mem_closedBall_one_iff.2 near) a ⟨fun i => B i * ofInt (γ i), q.leg ^ 6 * d.s, d.w⟩).trans (Rows.near_unit _ u _).symm
  have E := score.scale (P := fun a => Rows.problem ⟨fun i => B i * ofInt (γ i), r * d.w, d.w⟩ (x a)) k (by simp) (w / d.w)
  simp only [show Leg.unit u ^ 2 * (t * (q.leg ^ 6 * d.s)) = r * d.w by simp [eq, mul_assoc]] at D
  simp only [← Rows.problem_scale, mul_left_comm _ r, div_mul_cancel] at E
  unfold Rows.array at A C ⊢
  linarith [A score, C score]

theorem far [Finite ι] (k : 0 < h) (c : Rows ι) (x : α → Entry ι) (B : ι → G) : ∀ᶠ l in farLegs, ∃ γ : ι → IntMat, ∀ ⦃f⦄, IsCongruenceLipschitz W h 0 f →
    f (Rows.array ⟨fun i => B i * ofInt (γ i), l.1, l.2⟩ x) ≤ f (c.array x) + 7 * (Fintype.card α + 1) := far_on W k c x B 0

theorem generic (k : 0 < h) (c : Rows (Fin n)) (x : α → Entry (Fin n)) (B) (e : Fin n → Cls := 0) :
    ∀ᶠ d in genericRows B, ∀ ⦃f⦄, IsCongruenceLipschitz W h 0 f → f (d.array x) ≤ f (fun a => c.on e (x a)) + (2 * n + 7) * (Fintype.card α + 1) := by
  rw [eventually_genericRows]
  filter_upwards [far_on W k c x B e, eventually_all.2 fun a => farLegs_ordered (x a).2] with l ⟨γ, A⟩ ord
  let d {m} (ζ : Fin m → ℕ) : Rows (Fin n) := ⟨fun i => B i * if h : i.1 < m then upper (ζ ⟨i, h⟩ : Adele) else ofInt (γ i), l.1, l.2⟩
  suffices ∀ m ≤ n, ∀ᶠ ζ in successive m, ∀ ⦃f⦄, IsCongruenceLipschitz W h 0 f → f ((d ζ).array x) ≤ f (fun a => c.on e (x a)) + (2 * m + 7) * (Fintype.card α + 1) by simpa [d] using this n le_rfl
  intro m le
  induction m with
  | zero => exact .of_forall fun _ => by simpa [d] using A
  | succ m i =>
    rw [successive, eventually_bind]
    filter_upwards [i (by omega)] with ζ a
    refine (to_generic (c := d ζ) W 0 k ord ⟨m, le⟩ (B ⟨m, le⟩) (γ ⟨m, le⟩)).mono fun z b f score => ?_
    specialize b score
    have old : (d ζ).set ⟨m, le⟩ (B ⟨m, le⟩ * ofInt (γ ⟨m, le⟩)) = d ζ := by simp [d]
    have new : (d ζ).set ⟨m, le⟩ (B ⟨m, le⟩ * upper (z : Adele)) = d (Fin.snoc ζ z) := by
      simp only [d, Rows.mk.injEq, and_true, funext_iff, Fin.snoc, cast_eq, Fin.castLT]; grind
    grw [old, new, card_le_univ] at b
    exact b.trans (by push_cast; linarith [a score])

end IsCongruenceLipschitz
end RankTwoForms.Planes
