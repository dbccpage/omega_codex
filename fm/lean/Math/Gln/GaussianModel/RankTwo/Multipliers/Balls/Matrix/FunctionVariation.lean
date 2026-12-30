import Gln.GaussianModel.RankTwo.Multipliers.Balls.Matrix.Layers

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Filter Topology

variable {Ω₀ : Lin} [Tensor Ω₀] {k₀ F₀ : SubField Ω₀} {ι κ : Type} [Finite ι] [Finite κ] {Y Y' : Ω₀.Sub ι} {A A' : Ω₀.Sub Unit}

variable (k₀ F₀) in
structure Layered where
  {Ω L : Lin}
  [tensor : Tensor Ω]
  [tensor' : Tensor L]
  {k F : SubField Ω}
  {ψ : Spot k F L}
  layers : ψ.Layers
  centre : PartialFieldEmb F₀ Ω
  moving : PartialFieldEmb F₀ Ω
  const {ι : Type} [Finite ι] {Y : Ω₀.Sub ι} : F₀ Y → k (centre Y)
  field {ι : Type} [Finite ι] {Y : Ω₀.Sub ι} : F₀ Y → F (moving Y)
  eq {ι : Type} [Finite ι] {Y : Ω₀.Sub ι} : k₀ Y → centre Y = moving Y

attribute [instance] Layered.tensor Layered.tensor'

namespace Layered
variable (p : Layered k₀ F₀)

def layerVariation (Y : Ω₀.Sub ι) : ℝ := p.layers.layerExcess (p.ψ (p.centre Y)) (p.ψ (p.moving Y))

@[irreducible] def motion (Y : Ω₀.Sub ι) : ℝ := p.layerVariation (perm (exists_on_compl p.layers.countable Y).choose Y)

theorem motion_nonneg (Y : Ω₀.Sub ι) : 0 ≤ p.motion Y := by unfold motion; exact p.layers.layerExcess_nonneg

theorem motion_eq {g} (y : F₀ Y) (o : On p.layers.sitesᶜ (perm g Y)) : p.motion Y = p.layerVariation (perm g Y) := by
  unfold motion
  have o' := (exists_on_compl p.layers.countable Y).choose_spec
  generalize (exists_on_compl p.layers.countable Y).choose = h at o'
  obtain ⟨T, l, c, t⟩ := On.exists_countable (On.inter o (on_perm.1 (show On p.layers.sitesᶜ (perm (h * g⁻¹) (perm g Y)) by simpa [perm_mul] using o')))
  obtain ⟨f, a, b⟩ := Site.exists_glue₂ p.layers.countable c 1 (h * g⁻¹) (by grind) (by simp only [Perm.coe_one, Set.image_id]; grind)
  have y := F₀.perm_mem g y
  have s := p.layers.subset
  have q : On p.ψ.sitesᶜ (perm g Y) := On.mono o (by grind)
  rw [show perm h Y = perm f (perm g Y) by simp [On.congr t b, perm_mul], layerVariation, p.centre.map_perm f y, p.moving.map_perm f y,
    p.ψ.map_perm (fun _ m => a _ (s m)) (p.ψ.le (p.const y)) (p.centre.toPPoint.on y q), p.ψ.map_perm (fun _ m => a _ (s m)) (p.field y) (p.moving.toPPoint.on y q)]
  exact p.layers.layerExcess_perm a

theorem motion_of_off (y : F₀ Y) (o : On p.layers.sitesᶜ Y) : p.motion Y = p.layerVariation Y := by simpa using p.motion_eq (g := 1) y (by simpa)

theorem motion_perm (y : F₀ Y) (g) : p.motion (perm g Y) = p.motion Y := by
  obtain ⟨h, o⟩ := exists_on_compl p.layers.countable (perm g Y)
  rw [p.motion_eq (F₀.perm_mem g y) o, p.motion_eq y (perm_mul h g Y ▸ o), perm_mul]

theorem exists_off (Y Y' : Ω₀.Sub ι) : ∃ g, On p.layers.sitesᶜ (perm g Y) ∧ On p.layers.sitesᶜ (perm g Y') := by
  obtain ⟨T, t, a, b⟩ := Site.exists_large ((eventually_on Y).and (eventually_on Y'))
  obtain ⟨g, d⟩ := Site.exists_disjoint t p.layers.countable
  exact ⟨g, On.compl (On.image a g) d, On.compl (On.image b g) d⟩

section
variable (y : F₀ Y) (o : On p.layers.sitesᶜ Y)
include y o

theorem mem_moving : (p.F.toClass ⊓ On p.ψ.sitesᶜ) (p.moving Y) := ⟨p.field y, p.moving.toPPoint.on y (On.mono o (by simpa using p.layers.subset))⟩

theorem value_centre : p.ψ (p.centre Y) = p.ψ.base (p.centre Y) := p.ψ.const (p.const y) (p.centre.toPPoint.on y (On.mono o (by simpa using p.layers.subset)))

theorem indep_centre (j) : Indep (p.ψ.base (p.centre Y)) (p.layers.step j) :=
  (On.indep_compl (p.layers.on_step j) (p.ψ.base.toPPoint.on (p.const y) (p.centre.toPPoint.on y o))).symm

theorem layerVariation_eq : p.layerVariation Y = p.layers.layerExcess (p.ψ (p.moving Y)) (p.ψ.base (p.centre Y)) := by
  rw [layerVariation, p.layers.layerExcess_swap (p.ψ.le (p.const y)) (p.field y) (p.centre.toPPoint.on y o) (p.moving.toPPoint.on y o), p.centre.rk_eq y, p.moving.rk_eq y, p.value_centre y o]
  simp

end

theorem motion_inf (y : F₀ Y) (y' : F₀ Y') : p.motion (Y ⊓ Y') ≤ p.motion Y + p.motion Y' := by
  obtain ⟨g, o, o'⟩ := p.exists_off Y Y'
  rw [p.motion_eq y o, p.motion_eq y' o', p.motion_eq (g := g) (F₀.inf y y') (by simpa using Class.inf _ o o'), Hom.map_inf]
  replace y := F₀.perm_mem g y; replace y' := F₀.perm_mem g y'
  rw [p.layerVariation_eq y o, p.layerVariation_eq y' o', p.layerVariation_eq (F₀.inf y y') (Class.inf _ o o'), p.moving.map_inf y y', p.centre.map_inf y y',
    p.ψ.base.map_inf (p.const y) (p.const y')]
  refine p.layers.layerExcess_le_add fun j => (excess_mono₃ ?_ ?_).trans (excess_inf_inf ..)
  · have := le_inf_iff.1 (p.ψ.spec.inf_le (p.mem_moving y o) (p.mem_moving y' o'))
    exact le_inf (p.layers.layer_mono j this.1) (p.layers.layer_mono j this.2)
  · exact (layer_pow_inf (p.indep_centre y o _) (p.indep_centre y o _) (p.indep_centre y' o' _) (p.indep_centre y' o' _) (p.layers.anti j.le_succ)).ge

theorem motion_map (y : F₀ Y) (f : Mat ι κ) : p.motion (Y.map f) ≤ p.motion Y := by
  obtain ⟨g, o, -⟩ := p.exists_off Y Y
  rw [p.motion_eq y o, p.motion_eq (g := g) (F₀.map y) (by simpa using Class.map _ o), Hom.map_map]
  replace y := F₀.perm_mem g y
  rw [layerVariation, layerVariation, p.value_centre y o, p.value_centre (F₀.map y) (Class.map _ o), p.centre.map_map f y, p.ψ.base.map_map f (p.const y), p.moving.map_map f y]
  have pow (Q : p.L.Sub Unit) : (Q.pow ι).map f ≤ Q.pow κ := by simpa using (map_inf_pow (X := ⊤) (Q := Q) (by simp) f).trans_le inf_le_right
  refine p.layers.layerExcess_le fun j => ((excess_mono₃ ?_ ?_).trans (excess_sup_right_le _ _ ((p.layers.step (j + 1)).pow κ))).trans (excess_map_le₃ f ..)
  · exact ((sup_comm ..).trans (layer_pow_map (p.indep_centre y o _) f)).ge
  · refine sup_le (map_le_iff.2 (sup_le (map_le_iff.1 (le_sup_of_le_left (pow _))) (map_le_iff.1 (le_sup_of_le_right (le_inf ?_ ?_))))) le_sup_left
    exacts [le_trans (by gcongr; simp) (p.ψ.spec.map_le f (p.mem_moving y o)), le_trans (by gcongr; simp) (pow _)]

theorem motion_comap (y : F₀ Y) (f : Mat κ ι) : p.motion (Y.comap f) ≤ p.motion Y := by
  obtain ⟨g, o, -⟩ := p.exists_off Y Y
  rw [p.motion_eq y o, p.motion_eq (g := g) (F₀.comap y) (by simpa using Class.comap _ o), Hom.map_comap]
  replace y := F₀.perm_mem g y
  rw [p.layerVariation_eq y o, p.layerVariation_eq (F₀.comap y) (Class.comap _ o), p.centre.map_comap f y, p.ψ.base.map_comap f (p.const y), p.moving.map_comap f y]
  have pow (Q : p.L.Sub Unit) : Q.pow κ ≤ (Q.pow ι).comap f := map_le_iff.1 <| by simpa using (map_inf_pow (X := ⊤) (Q := Q) (by simp) f).trans_le inf_le_right
  refine p.layers.layerExcess_le fun j => ((excess_mono₃ (le_inf (sup_le ?_ ?_) ?_) ?_).trans (excess_inf_right_le _ _ ((p.layers.step j).pow κ))).trans (excess_comap_le₄ f ..)
  · exact (pow _).trans (by gcongr; exact le_sup_left)
  · exact fun x m => le_sup_right (α := p.L.Sub ι) ⟨p.ψ.spec.comap_le f (p.mem_moving y o) m.1, pow _ m.2⟩
  · exact sup_le (by gcongr; exact p.layers.anti j.le_succ) inf_le_right
  · exact (layer_pow_comap (p.indep_centre y o _) (p.layers.anti j.le_succ) f).le

theorem motion_le (y : F₀ Y) (y' : F₀ Y') : p.motion Y ≤ p.motion Y' + dist Y Y' := by
  obtain ⟨g, o, o'⟩ := p.exists_off Y Y'
  rw [p.motion_eq y o, p.motion_eq y' o', show dist Y Y' = dist (perm g Y) (perm g Y') by simp, dist_eq_excess_add_excess]
  replace y := F₀.perm_mem g y; replace y' := F₀.perm_mem g y'
  have a := (p.layers.layerExcess_le_excess (p.ψ.le (p.const y)) (p.ψ.le (p.const y')) (p.centre.toPPoint.on y o) (p.centre.toPPoint.on y' o')).trans (p.centre.toPPoint.exc_value_le₂ y y')
  have b := (p.layers.layerExcess_le_excess (p.field y') (p.field y) (p.moving.toPPoint.on y' o') (p.moving.toPPoint.on y o)).trans (p.moving.toPPoint.exc_value_le₂ y' y)
  exact ((p.layers.layerExcess_triangle ..).trans (add_le_add a ((p.layers.layerExcess_triangle ..).trans (add_le_add le_rfl b)))).trans_eq (add_left_comm ..)

theorem motion_factor (a : F₀ A) (a' : F₀ A') (i : Indep A A') : p.motion A * (1 - rk A') ≤ p.motion (A ⊔ A') := by
  obtain ⟨g, o, o'⟩ := p.exists_off A A'
  rw [p.motion_eq a o, p.motion_eq (g := g) (Class.sup _ a a') (by simpa using Class.sup _ o o'), Hom.map_sup, show rk A' = rk (perm g A') by simp]
  replace a := F₀.perm_mem g a; replace a' := F₀.perm_mem g a'
  obtain ⟨U, u, u'⟩ := i.perm g
  rw [layerVariation, layerVariation, p.moving.map_sup a a', ← p.moving.rk_eq a']
  refine p.layers.layerExcess_factor (p.ψ.le (p.const a)) (p.field a) (p.field a') (p.centre.toPPoint.on a (On.inter u o)) (p.moving.toPPoint.on a (On.inter u o)) (by grind)
    (p.moving.toPPoint.on a' (On.mono (On.inter u' o') (by grind))) ?_
  rw [p.value_centre a o, p.value_centre (Class.sup _ a a') (Class.sup _ o o'), p.centre.map_sup a a', p.ψ.base.map_sup (p.const a) (p.const a')]
  exact le_sup_left

variable (l : Filter (Layered k₀ F₀))

def vanishingVariationField : SubField Ω₀ where
  Mem Y := F₀ Y ∧ Tendsto (motion · Y) l (𝓝 0)
  top := ⟨F₀.top, tendsto_const_nhds.congr fun p => by rw [p.motion_of_off F₀.top (by simp), layerVariation, p.layers.layerExcess_eq_zero_of_le (by simp)]⟩
  inf a b := ⟨F₀.inf a.1 b.1, squeeze_zero (motion_nonneg · _) (motion_inf · a.1 b.1) (by simpa using a.2.add b.2)⟩
  map a := ⟨F₀.map a.1, squeeze_zero (motion_nonneg · _) (motion_map · a.1 _) a.2⟩
  comap a := ⟨F₀.comap a.1, squeeze_zero (motion_nonneg · _) (motion_comap · a.1 _) a.2⟩
  perm_mem g _ a := ⟨F₀.perm_mem g a.1, by simpa only [motion_perm _ a.1] using a.2⟩
  closed ι _ := isClosed_of_closure_subset fun Y h => by
    have y : F₀ Y := closure_minimal (fun _ h => h.1) (F₀.closed ι) h
    refine ⟨y, tendsto_order.2 ⟨fun _ n => .of_forall fun p => n.trans_le (p.motion_nonneg Y), fun ε e => ?_⟩⟩
    obtain ⟨Y', m, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos e)
    filter_upwards [m.2.eventually_lt_const (half_pos e)] with p _ using by linarith [p.motion_le y m.1]

theorem le_slowVariation_class (h : k₀ ≤ F₀) : k₀ ≤ vanishingVariationField l := fun _ _ Y y => ⟨h y, tendsto_const_nhds.congr fun p => by
  unfold motion; rw [layerVariation, p.eq (k₀.perm_mem _ y), p.layers.layerExcess_eq_zero_of_le le_rfl]⟩

end Layered
end RankTwoForms
