import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.SmallBaseBoxes
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.BoxCovers

namespace RankTwoForms.Heights.Complete.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Bases Cuts ExactFrameFilter

variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {X : Sys Ω} {a : Fin 2 → ℝ} {z Λ : ℝ} {T : ℕ → Sys Ω} {u : Member}

theorem box_of_small (h : ∀ y > 0, ∀ᶠ n in hyperfilter ℕ, Near.Small S y (T n)) (u) : S.variety.family.Box (fun n => (S.act u).sysMap (T n)) 0 := by
  have o : S.variety.family.Over fun n => (S.act u).sysMap (T n) := (h 1 one_pos).mono fun _ h => S.over_act.2 h.over
  have r := o.rational (a := 0) fun i Λ => le_of_forall_gt_imp_ge_of_dense fun ε e => o.tilt_le Λ.cast_nonneg <|
    (h _ (div_pos e (u.pos i))).mono fun n h => (h.tilt u i _ (by simp)).trans (by simp [mul_div_cancel₀ _ (u.pos i).ne'])
  exact (r.1.even_zero fun i => (r.2 i).antisymm (Varieties.deg_nonneg ..)).box (i := 0) (by simp)

variable (one : ∀ i, u.scale i = 1)
include one

theorem hull_turn (x : X.Over S.const ⊤) (a0 : ∀ i, 0 < a i) (l : 0 ≤ Λ) : S.hull ((S.act u).sysMap X) a Λ = S.hull X a Λ := by
  let φ := (S.act u).sysMap.compLeft ℕ
  have box {a : Fin 2 → ℝ} (p : ∀ i, 0 < a i) : ∃ V, S.variety.family.Box V a ∧ S.variety.family.Box (φ V) a :=
    have ⟨s, _, box⟩ := exists_boxes S fun i => (p i).le
    ⟨fun n => S.prod (s n), by simpa using box 1 id Nat.hyperfilter_le_atTop, by simpa only [one, one_mul] using! box u id Nat.hyperfilter_le_atTop⟩
  obtain ⟨⟨V, v, v'⟩, B, b, b'⟩ := And.intro (box a0) (@box 1 fun _ => one_pos)
  have y := S.variety.modest x; have w := v.even.over
  obtain ⟨L⟩ := S.nonempty_layerBase (𝓕 := S.variety.family) (fun _ => rfl) (X := Sum.elim (V ^ · : ℕ → _) fun j : ℕ => V * ((fun _ => X) * B ^ j))
    (Sum.rec w.pow fun j => w.mul (y.over.mul (b.even.over.pow j)))
  have t (j : ℕ) : S.variety.family.IsPad (L.O * V ^ (j + 1)) L.κ _ := L.isPad (j := .inl _) (Stable.box_pow v _) fun i => mul_pos (by positivity) (a0 i)
  have e Z Λ : S.variety.family.hullIn (φ Z) L.κ Λ = S.variety.family.hullIn Z L.κ Λ := congrArg (limUnder _ ·) (funext fun _ => congrArg (· / _) S.hull_act)
  have flat (j : ℕ) (Λ) (l : 0 ≤ Λ) : S.variety.family.hullIn (φ (L.O * V) * φ V ^ j) L.κ Λ = min ((j + 1) ^ 2 * (a 0 * a 1)) Λ := by
    rw [← map_pow, ← map_mul, mul_assoc L.O, ← pow_succ', e, (t j).hullIn_eq l, Fin.prod_univ_two]
    congr 1; push_cast; ring
  have whole : S.variety.family.Box (φ (L.O * V)) a := by
    simpa only [map_mul, zero_add] using! (box_of_small (T := L.O) (fun y q => ((L.small y q).and L.box.even.over).mono fun n ⟨s, o⟩ =>
      L.eq n ▸ small_layer (L.prices n).1.le ((L.prices n).1.trans (L.prices n).2).le (L.eq n ▸ o) (by simpa [L.eq] using! s.2)) u).mul v'
  have pad : S.variety.family.IsPad (L.O * V) L.κ a := by simpa using t 0
  have pad' : S.variety.family.IsPad (φ (L.O * V)) L.κ a :=
    ⟨a0, L.pos, whole, by simpa using flat 0 _ (mul_pos (a0 0) (a0 1)).le, absorbed_of_pows v' a0 whole.even.over L.pos flat⟩
  have fits := y.fits pad b fun j => by rw [mul_assoc L.O]; exact L.absorbed (.inr j)
  have := pad'.hullIn_eq_hullAt (X := φ fun _ => X) b' (fun ε p => by simpa only [← map_pow, ← map_mul, e] using fits ε p) (S.variety.modest (S.over_act.2 x)) l
  rw [← map_mul, e, pad.hullIn_eq_hullAt b fits y l] at this
  exact ((S.variety.hullAt_family ..).symm.trans (this.trans (S.variety.hullAt_family ..))).symm

theorem tendsto_pads_turn {κ : ℕ → ℝ} (p : 0 < z) (h : Tendsto (fun n => (T n, κ n)) (hyperfilter ℕ) (S.variety.pads z))
    (b : S.variety.family.Box (fun n => (S.act u).sysMap (T n)) fun _ => z) :
    Tendsto (fun n => ((S.act u).sysMap (T n), κ n)) (hyperfilter ℕ) (S.variety.pads z) := fun _ k => by
  classical
  obtain ⟨t, ε, e, k⟩ := S.variety.eventually_pads.1 k
  refine mem_map.2 ?_
  filter_upwards [h.eventually (S.variety.pads_isPad (t.image (Prod.map (S.act u⁻¹).sysMap id)) z e), b ε e] with n pad box
  refine k _ _ ⟨by simpa using! box, pad.pos, fun X m x l => ?_⟩
  have := pad.hull _ (Finset.mem_image_of_mem _ m) (S.over_act.2 x) l
  simp only [GenericSurface.variety_hull, GenericSurface.variety_const, Prod.map_fst, Prod.map_snd, id] at this ⊢
  rw [hull_turn (by simp [one]) x (fun _ => p) l, ← S.hull_act (m := u), map_mul, S.act_act_sys] at this
  simpa using this

end RankTwoForms.Heights.Complete.Pads
