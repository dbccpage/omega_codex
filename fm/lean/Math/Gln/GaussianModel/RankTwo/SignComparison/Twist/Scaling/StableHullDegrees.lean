import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.LegChange
import Gln.GaussianModel.RankTwo.Descent.Frames.HullBase
import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.Basic

namespace RankTwoForms.Same.Twist.Scale
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Bases Points Heights.ExactFrameFilter

variable {Ω K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f f' : SitedFieldEmbedding S.const.lin K} {a : Fin 2 → ℝ} {Λ : ℝ}
  {X : ℕ → Sys Ω} {Z Z' : Sys (Fun K)} {m : Member}

variable (S f) in
noncomputable abbrev var : Variety (Fun K) (Fin 2) := (S.surf.map f).V

variable (S f) in
noncomputable def up : (ℕ → Sys Ω) →* ℕ → Sys (Fun K) where
  toFun X n := sysOver S f (X n)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

theorem up_eq : up S f X = (S.toMap f).family.sys X := funext fun _ => (toMap_eq_sysOver ..).symm

theorem over_up (x : S.variety.family.Over X) : (var S f).family.Over (up S f X) := up_eq (f := f) ▸ (S.toMap f).family.over x

theorem box_up (x : S.variety.family.Box X a) : (var S f).family.Box (up S f X) a := up_eq (f := f) ▸ (S.toMap f).family.box x

theorem hullIn_up {κ} (x : S.variety.family.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : (var S f).family.hullIn (up S f X) κ Λ = S.variety.family.hullIn X κ Λ :=
  up_eq (f := f) ▸ (S.toMap f).family.hullIn x p l

variable (S f f') in
structure Takes (m : Member) (Z Z' : Sys (Fun K)) : Prop where
  fst : Z.Over (var S f).const (var S f).field
  snd : Z'.Over (var S f').const (var S f').field
  hull {X : Sys Ω} {Λ} : X.Over S.const ⊤ → 0 ≤ Λ → (sysOver S f' ((S.act m).sysMap X) * Z').hull (var S f').const Λ = (sysOver S f X * Z).hull (var S f).const Λ

theorem Takes.one : Takes S f f' m 1 1 := ⟨.one, .one, fun x l => by
  simp only [mul_one, Surf.const_eq, hull_sysOver _ _ x l, hull_sysOver _ _ (S.over_act.2 x) l, S.hull_act]⟩

theorem Takes.symm (h : Takes S f f' m Z Z') : Takes S f' f m⁻¹ Z' Z := ⟨h.snd, h.fst, fun {X Λ} x l => by
  rw [← h.hull (S.over_act.2 x) l]; simp⟩

theorem Takes.hullIn {κ : ℕ → ℝ} {σ : ℝ} (h : Takes S f f' m Z Z') (x : S.variety.family.Over X) (p : ∀ n, 0 < κ n) (s : 0 < σ) (l : 0 ≤ Λ) :
    (var S f').family.hullIn (up S f' ((S.act m).sysMap.compLeft ℕ X) * fun _ => Z') (κ · * σ⁻¹) Λ =
      σ * (var S f).family.hullIn (up S f X * fun _ => Z) κ (Λ / σ) := by
  rw [hullIn_unit ((over_up (X := (S.act m).sysMap.compLeft ℕ X) (x.mono fun _ => S.over_act.2)).mul (over_family h.snd)) p (inv_pos.2 s) l, div_inv_eq_mul, mul_comm]
  refine congrArg (σ * Filter.lim ·) (Filter.map_congr (x.mono fun n x => ?_))
  exact congrArg (· / _) (h.hull x (by have := p n; positivity))

theorem Takes.hull_le (h : Takes S f f' m Z Z') (a0 : ∀ i, 0 < a i) (l : 0 ≤ Λ) {η : ℝ} (η0 : 0 < η) :
    (var S f').hull Z' (fun i => m.scale i * a i) (m.scale 0 * m.scale 1 * Λ) ≤ m.scale 0 * m.scale 1 * (var S f).hull Z (a · + η) Λ := by
  let φ := (up S f').comp ((S.act m).sysMap.compLeft ℕ)
  have box {a : Fin 2 → ℝ} (a0 : ∀ i, 0 < a i) : ∃ V, S.variety.family.Box V a ∧ (var S f').family.Box (φ V) fun i => m.scale i * a i :=
    have ⟨s, _, box⟩ := exists_boxes S fun i => (a0 i).le
    ⟨fun n => S.prod (s n), by simpa using box 1 id Nat.hyperfilter_le_atTop, box_up (box m id Nat.hyperfilter_le_atTop)⟩
  obtain ⟨⟨U, u, u'⟩, V, v, v'⟩ := And.intro (box a0) (box fun _ => η0)
  obtain ⟨B, b⟩ := (var S f).family.exists_box (a := 1) (by simp)
  have y := (var S f).modest h.fst; have w := v.even.over; have s0 := mul_pos (m.pos 0) (m.pos 1); have pos (i) := mul_pos (m.pos i) η0
  obtain ⟨_, o, all⟩ := exists_absorbed_all fun j : ℕ => y.over.mul (b.even.over.pow j)
  obtain ⟨Y, o, ab⟩ := (S.toMap f).exists_absorbed o
  obtain ⟨L⟩ := S.nonempty_layerBase (𝓕 := S.variety.family) (fun _ => rfl) (X := Sum.elim (V ^ · : ℕ → _) fun j : Bool => cond j (U * V * Y) (U * V))
    (Sum.rec w.pow (Bool.rec (u.mul v).even.over ((u.mul v).even.over.mul o)))
  have t (j : ℕ) : S.variety.family.IsPad (L.O * V ^ (j + 1)) L.κ _ := L.isPad (j := .inl _) (Stable.box_pow v _) fun i => mul_pos (by positivity) η0
  obtain ⟨t', ab⟩ := ab (L.isPad (j := .inr false) (u.mul v) fun i => add_pos (a0 i) η0) (by rw [mul_assoc L.O]; exact L.absorbed (.inr true))
  have o {Z} (z : S.variety.family.Over Z) : S.variety.family.Over ((S.act m).sysMap.compLeft ℕ Z) := z.mono fun _ => S.over_act.2
  have base := L.box.even.over
  generalize hσ : m.scale 0 * m.scale 1 = σ at s0 ⊢
  have r := (o base).rational (a := 0) fun i Λ => le_of_forall_gt_imp_ge_of_dense fun ε e =>
    (o base).tilt_le Λ.cast_nonneg <| ((L.small _ (div_pos e (m.pos i))).and base).mono fun n ⟨h, z⟩ => by
      have k := Diagonals.Scale.tilt_layer S (m := m) (Λ := Λ * 1) (L.s n) (L.prices n).1.le ((L.prices n).1.trans (L.prices n).2).le (by positivity) i
      rw [← show L.O n = layerOf S.const _ _ _ from L.eq n] at k
      exact k.trans (by rw [← le_div_iff₀' (m.pos i), div_le_iff₀ z.pos]; simpa using h.2)
  have flat (j : ℕ) (Λ) (l : 0 ≤ Λ) : (var S f').family.hullIn (φ (L.O * V) * φ V ^ j) (L.κ · * σ⁻¹) Λ =
      min ((j + 1) ^ 2 * (m.scale 0 * η * (m.scale 1 * η))) Λ := by
    have e := (Takes.one (f := f) (f' := f') (m := m)).hullIn (base.mul (w.pow (j + 1))) L.pos s0 l
    simp only [← Pi.one_def, mul_one] at e
    rw [← map_pow, ← map_mul, mul_assoc L.O, ← pow_succ']
    refine e.trans ?_
    rw [hullIn_up (base.mul (w.pow _)) L.pos (by positivity), (t j).hullIn_eq (by positivity), mul_min_of_nonneg _ _ s0.le, mul_div_cancel₀ _ s0.ne',
      Fin.prod_univ_two, ← hσ]
    congr 1; push_cast; ring
  have κ0 (n) := mul_pos (L.pos n) (inv_pos.2 s0)
  have pad : (var S f').family.IsPad (φ (L.O * V)) (L.κ · * σ⁻¹) fun i => m.scale i * η := ⟨pos, κ0,
    by simpa [φ] using (box_up (f := f') ((r.1.even_zero fun i => (r.2 i).antisymm (Varieties.deg_nonneg ..)).box (i := 0) (by simp))).mul v',
    by simpa using flat 0 _ (mul_pos (pos 0) (pos 1)).le, absorbed_of_pows v' pos (over_up (o (base.mul w))) κ0 flat⟩
  have q := mul_nonneg s0.le l
  refine (hull_eq_family h.snd u' (fun i => mul_pos (m.pos i) (a0 i)) q).trans_le ((pad.hull_le (u'.even.over.mul (over_family h.snd)) q).trans_eq ?_)
  rw [← mul_assoc, ← map_mul, mul_assoc L.O, mul_comm V]
  refine (h.hullIn (base.mul (u.mul v).even.over) L.pos s0 q).trans (congrArg _ ?_)
  rw [mul_div_cancel_left₀ _ s0.ne', up_eq]
  exact (t'.hullIn_eq_hullAt b (y.fits t' b (all t' ab)) y l).trans (Variety.hullAt_family ..)

theorem Takes.hull_eq (h : Takes S f f' m Z Z') (a0 : ∀ i, 0 < a i) (l : 0 ≤ Λ) :
    (var S f').hull Z' (fun i => m.scale i * a i) (m.scale 0 * m.scale 1 * Λ) = m.scale 0 * m.scale 1 * (var S f).hull Z a Λ := by
  have le {f f' : SitedFieldEmbedding S.const.lin K} {m Z Z' a Λ} (h : Takes S f f' m Z Z') (a0 : ∀ i, 0 < a i) (l : 0 ≤ Λ) :
      (var S f').hull Z' (fun i => m.scale i * a i) (m.scale 0 * m.scale 1 * Λ) ≤ m.scale 0 * m.scale 1 * (var S f).hull Z a Λ := by
    have s0 := mul_pos (m.pos 0) (m.pos 1)
    refine (div_le_iff₀' s0).1 (le_of_forall_pos_le_add fun ε e => ?_)
    obtain ⟨η, k, p⟩ := ((eventually_hull_le h.fst a0 l e).and self_mem_nhdsWithin).exists
    exact ((div_le_iff₀' s0).2 (h.hull_le a0 l p)).trans k
  have p := m.pos 0; have q := m.pos 1
  have k := le h.symm (fun i => mul_pos (m.pos i) (a0 i)) (show 0 ≤ m.scale 0 * m.scale 1 * Λ by positivity)
  have e (i) : m⁻¹.scale i = (m.scale i)⁻¹ := by simp
  simp only [e, inv_mul_cancel_left₀ (m.pos _).ne', ← mul_inv, inv_mul_cancel_left₀ (mul_pos p q).ne'] at k
  exact (le h a0 l).antisymm ((le_inv_mul_iff₀ (mul_pos p q)).1 k)

end RankTwoForms.Same.Twist.Scale
