import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Twist

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {S T : E.Sub} {X Y Z Y' Z' : E.Lat} {δ η Δ : Λ}

namespace Sub

def window (Δ : Λ) (S : E.Sub) : E.Lat := S.cut (Δ +ᵥ E.o) (-Δ +ᵥ E.o)

theorem window_mono (h : S ≤ T) (Δ : Λ) : S.window Δ ≤ T.window Δ := cut_mono_left h _ _

theorem cut_eq_window (S : E.Sub) (hY : Y.BoundedBy Δ) (hZ : Z.BoundedBy Δ) :
    S.cut Y Z = S.window Δ ⊓ Y ⊔ Z := S.cut_eq hY.ge hY.le hZ.ge

theorem eventually_cut_eq (Y Z : E.Lat) : ∀ᶠ Δ in atTop, ∀ S : E.Sub, S.cut Y Z = S.window Δ ⊓ Y ⊔ Z := by
  filter_upwards [Y.eventually_boundedBy, Z.eventually_boundedBy] with Δ hY hZ S using S.cut_eq_window hY hZ

theorem le_cut (S : E.Sub) (Y Z : E.Lat) : Z ≤ S.cut Y Z := by
  obtain ⟨Δ, h⟩ := (eventually_cut_eq Y Z).exists
  rw [h]; exact le_sup_right

theorem cut_le_sup (S : E.Sub) (Y Z : E.Lat) : S.cut Y Z ≤ Y ⊔ Z := by
  obtain ⟨Δ, h⟩ := (eventually_cut_eq Y Z).exists
  rw [h]; exact sup_le_sup_right inf_le_right _

theorem cut_le (S : E.Sub) (h : Z ≤ Y) : S.cut Y Z ≤ Y := (S.cut_le_sup Y Z).trans (sup_le le_rfl h)

theorem cut_of_le (S : E.Sub) (h : Y ≤ Z) : S.cut Y Z = Z :=
  le_antisymm ((S.cut_le_sup Y Z).trans (sup_le h le_rfl)) (S.le_cut Y Z)

@[simp] theorem cut_self (S : E.Sub) (Y : E.Lat) : S.cut Y Y = Y := S.cut_of_le le_rfl

@[gcongr] theorem cut_mono (h : S ≤ T) (hY : Y ≤ Y') (hZ : Z ≤ Z') : S.cut Y Z ≤ T.cut Y' Z' := by
  obtain ⟨Δ, e, e'⟩ := ((eventually_cut_eq Y Z).and (eventually_cut_eq Y' Z')).exists
  rw [e, e']; exact sup_le_sup (inf_le_inf (window_mono h Δ) hY) hZ

theorem cut_sup (S : E.Sub) (Y Z X : E.Lat) : S.cut Y Z ⊔ X = S.cut Y (Z ⊔ X) := by
  obtain ⟨Δ, e, e'⟩ := ((eventually_cut_eq Y Z).and (eventually_cut_eq Y (Z ⊔ X))).exists
  rw [e, e', sup_assoc]

theorem cut_inf (S : E.Sub) (Y : E.Lat) (h : Z ≤ X) : S.cut Y Z ⊓ X = S.cut (Y ⊓ X) Z := by
  obtain ⟨Δ, e, e'⟩ := ((eventually_cut_eq Y Z).and (eventually_cut_eq (Y ⊓ X) Z)).exists
  rw [e, e', sup_comm, sup_inf_assoc_of_le _ h, sup_comm, inf_assoc]

theorem cut_le_iff : S.cut Y Z ≤ X ↔ Z ≤ X ∧ S.cut Y X ≤ X := by
  obtain ⟨Δ, e, e'⟩ := ((eventually_cut_eq Y Z).and (eventually_cut_eq Y X)).exists
  simp [e, e', and_comm]

theorem boundedBy_cut (S : E.Sub) (hY : Y.BoundedBy δ) (hZ : Z.BoundedBy δ) : (S.cut Y Z).BoundedBy δ :=
  ⟨hY.1, hZ.2.trans (S.le_cut Y Z), (S.cut_le_sup Y Z).trans (hY.sup hZ).3⟩

theorem relVal_cut_cut_le (S : E.Sub) (Y Z Y' Z' : E.Lat) :
    relVal (S.cut Y Z) (S.cut Y' Z') ≤ relVal Y Y' + relVal Z Z' := by
  obtain ⟨Δ, e, e'⟩ := ((eventually_cut_eq Y Z).and (eventually_cut_eq Y' Z')).exists
  rw [e, e']
  generalize S.window Δ = w
  linarith [relVal_inf_add_relVal_sup_le (w ⊓ Y) (w ⊓ Y') Z Z', relVal_inf_add_relVal_sup_le w w Y Y',
    relVal_nonneg (w ⊓ Y ⊓ Z) (w ⊓ Y' ⊓ Z'), relVal_nonneg (w ⊔ Y) (w ⊔ Y'), relVal_eq_zero_iff.2 (le_refl w)]

theorem dist_cut_cut_le (S : E.Sub) (Y Z Y' Z' : E.Lat) :
    dist (S.cut Y Z) (S.cut Y' Z') ≤ dist Y Y' + dist Z Z' := by
  simp only [dist_eq_relVal_add_relVal]
  linarith [S.relVal_cut_cut_le Y Z Y' Z', S.relVal_cut_cut_le Y' Z' Y Z]

end Sub

namespace Lat

theorem vol_eq_window (h : Y.BoundedBy Δ) (S : E.Sub) :
    Y.vol S = val (S.window Δ ⊓ Y) - val (S.window Δ ⊓ E.o) := by
  rw [vol, S.cut_eq_window h (boundedBy_o h.1), S.cut_eq_window (boundedBy_o h.1) h]
  have := val_sup_add_val_inf (S.window Δ ⊓ Y) E.o
  rw [inf_right_comm, E.val_o] at this
  linarith [val_sup_add_val_inf (S.window Δ ⊓ E.o) Y]

theorem eventually_vol_eq (Y : E.Lat) :
    ∀ᶠ Δ in atTop, ∀ S : E.Sub, Y.vol S = val (S.window Δ ⊓ Y) - val (S.window Δ ⊓ E.o) :=
  Y.eventually_boundedBy.mono fun _ => vol_eq_window

@[simp] theorem o_vol (S : E.Sub) : E.o.vol S = 0 := by simp [vol]

theorem _root_.FontaineMazurTheory.Bundle.Sub.val_cut (S : E.Sub) (Y Z : E.Lat) :
    val (S.cut Y Z) = val Z + Y.vol S - (Y ⊓ Z).vol S := by
  obtain ⟨Δ, hY, hZ, -⟩ := exists_boundedBy₄ Y Z Y Z
  rw [S.cut_eq_window hY hZ, vol_eq_window hY, vol_eq_window (hY.inf hZ), ← inf_assoc]
  linarith [val_sup_add_val_inf (S.window Δ ⊓ Y) Z]

theorem vol_sub_vol (h : Z ≤ Y) (S : E.Sub) : Y.vol S - Z.vol S = val (S.cut Y Z) - val Z := by
  rw [S.val_cut, inf_eq_right.2 h]; ring

@[simp] theorem vadd_vol (δ : Λ) (Y : E.Lat) (S : E.Sub) : (δ +ᵥ Y).vol S = Y.vol S + size δ * val S := by
  have key (δ : Λ) (h : 0 ≤ δ) (Y : E.Lat) : (δ +ᵥ Y).vol S = Y.vol S + size δ * val S := by
    have k (Y Z : E.Lat) := congrArg val (S.vadd_cut δ Y Z)
    simp only [val_vadd, Sub.val_cut, ← vadd_inf] at k
    have k₁ := k Y E.o
    rw [inf_comm] at k₁
    linarith [k E.o Y, vol_sub_vol (le_vadd h E.o) S, S.val_cut_o h, o_vol S, E.val_o]
  have := key (|δ| + δ) (neg_le_iff_add_nonneg.1 (neg_le_abs δ)) Y
  rw [add_vadd, key _ (abs_nonneg δ), size_add] at this
  linarith

@[gcongr] theorem vol_mono (h : Y ≤ Z) (S : E.Sub) : Y.vol S ≤ Z.vol S := by
  linarith [vol_sub_vol h S, val_mono (S.le_cut Z Y)]

theorem vol_sub_vol_mono (h : Z ≤ Y) (le : S ≤ T) : Y.vol S - Z.vol S ≤ Y.vol T - Z.vol T := by
  linarith [vol_sub_vol h S, vol_sub_vol h T, val_mono (Sub.cut_mono_left le Y Z)]

theorem vol_add_vol_le (Y Z : E.Lat) (S : E.Sub) : Y.vol S + Z.vol S ≤ (Y ⊔ Z).vol S + (Y ⊓ Z).vol S := by
  linarith [vol_sub_vol (le_sup_right : Z ≤ Y ⊔ Z) S, S.val_cut Y Z,
    val_mono (Sub.cut_mono (le_refl S) (le_sup_left : Y ≤ Y ⊔ Z) (le_refl Z))]

theorem vol_sub_vol_le (Y Z : E.Lat) (S : E.Sub) : Y.vol S - Z.vol S ≤ relVal Y Z := by
  linarith [S.val_cut Y Z, val_mono (S.cut_le_sup Y Z), relVal_eq_val_sup_sub Y Z,
    vol_mono (inf_le_right : Y ⊓ Z ≤ Z) S]

theorem abs_vol_sub_vol_le (Y Z : E.Lat) (S : E.Sub) : |Y.vol S - Z.vol S| ≤ dist Y Z := by
  rw [dist_eq_relVal_add_relVal, abs_sub_le_iff]
  constructor <;> linarith [vol_sub_vol_le Y Z S, vol_sub_vol_le Z Y S, relVal_nonneg Y Z, relVal_nonneg Z Y]

theorem vol_sub_le_of_le_vadd (h : Y ≤ δ +ᵥ E.o) (le : S ≤ T) :
    Y.vol T - Y.vol S ≤ size δ * (val T - val S) := by
  have := vol_sub_vol_mono h le
  simp only [vadd_vol, o_vol] at this; linarith

theorem le_vol_sub_of_vadd_le (h : δ +ᵥ E.o ≤ Y) (le : S ≤ T) :
    size δ * (val T - val S) ≤ Y.vol T - Y.vol S := by
  have := vol_sub_vol_mono h le
  simp only [vadd_vol, o_vol] at this; linarith

theorem BoundedBy.abs_vol_le (h : Y.BoundedBy δ) (S : E.Sub) : |Y.vol S| ≤ size δ * val S :=
  abs_le.2 ⟨by simpa using vol_mono h.2 S, by simpa using vol_mono h.3 S⟩

theorem BoundedBy.abs_vol_sub_le (h : Y.BoundedBy δ) (S T : E.Sub) :
    |Y.vol S - Y.vol T| ≤ size δ * dist S T := by
  have l : S ⊓ T ≤ S := inf_le_left
  have r : S ⊓ T ≤ T := inf_le_right
  have l' := le_vol_sub_of_vadd_le h.2 l
  have r' := le_vol_sub_of_vadd_le h.2 r
  rw [size_neg] at l' r'
  rw [dist_eq_val_add_sub, abs_sub_le_iff]
  constructor <;> linarith [vol_sub_le_of_le_vadd h.3 l, vol_sub_le_of_le_vadd h.3 r]

@[simp] theorem vol_bot (Y : E.Lat) : Y.vol ⊥ = 0 := by
  obtain ⟨δ, h⟩ := Y.exists_boundedBy
  simpa using h.abs_vol_le ⊥

@[simp] theorem vol_top (Y : E.Lat) : Y.vol ⊤ = val Y := by
  obtain ⟨δ, h⟩ := Y.exists_boundedBy
  have h₁ := (vol_sub_vol_le _ _ ⊤).trans_eq (relVal_of_ge h.2)
  have h₂ := (vol_sub_vol_le _ _ ⊤).trans_eq (relVal_of_ge h.3)
  simp only [vadd_vol, o_vol, val_vadd, val_o, Bundle.val_top] at h₁ h₂
  linarith

theorem exists_lipschitzWith_vol (Y : E.Lat) : ∃ C, LipschitzWith C Y.vol :=
  let ⟨_, h⟩ := Y.exists_boundedBy
  ⟨_, .of_dist_le' h.abs_vol_sub_le⟩

theorem continuous_vol : Continuous fun p : E.Lat × E.Sub => p.1.vol p.2 :=
  continuous_prod_of_continuous_lipschitzWith _ 1 (fun Y : E.Lat => Y.exists_lipschitzWith_vol.choose_spec.continuous)
    fun S => .mk_one fun Y Z => abs_vol_sub_vol_le Y Z S

@[fun_prop] theorem _root_.Continuous.latVol {α : Type*} [TopologicalSpace α] {Y : α → E.Lat} {S : α → E.Sub}
    (hY : Continuous Y) (hS : Continuous S) : Continuous fun a => (Y a).vol (S a) :=
  continuous_vol.comp₂ hY hS

theorem _root_.Filter.Tendsto.latVol {α : Type*} {l : Filter α} {u : α → E.Lat} {v : α → E.Sub}
    (hY : Tendsto u l (𝓝 Y)) (hS : Tendsto v l (𝓝 S)) : Tendsto (fun a => (u a).vol (v a)) l (𝓝 (Y.vol S)) :=
  ((continuous_vol.tendsto (Y, S)).comp (hY.prodMk_nhds hS) :)

end Lat

namespace Sub

@[simp] theorem bot_cut (Y Z : E.Lat) : (⊥ : E.Sub).cut Y Z = Z :=
  (eq_of_le_of_val_le (le_cut ..) (by simp [val_cut])).symm

@[simp] theorem top_cut (Y Z : E.Lat) : (⊤ : E.Sub).cut Y Z = Y ⊔ Z :=
  eq_of_le_of_val_le (cut_le_sup ..) (by simp only [val_cut, Lat.vol_top]; linarith [val_sup_add_val_inf Y Z])

theorem val_cut_vadd (S : E.Sub) (h : 0 ≤ δ) (Y : E.Lat) : val (S.cut (δ +ᵥ Y) Y) = val Y + size δ * val S := by
  linarith [Lat.vol_sub_vol (Lat.le_vadd h Y) S, Lat.vadd_vol δ Y S]

theorem relVal_cut_le (hδ : 0 ≤ δ) (h : Y ≤ δ +ᵥ Z) (S T : E.Sub) :
    relVal (S.cut Y Z) (T.cut Y Z) ≤ size δ * relVal S T := by
  refine relVal_map_le_mul (f := fun S : E.Sub => S.cut Y Z) (fun _ _ h => cut_mono_left h Y Z) (fun A B le => ?_) S T
  have := Lat.vol_sub_vol_mono ((le_inf (Lat.le_vadd hδ Y) h).trans (Lat.vadd_inf ..).ge) le
  simp only [val_cut, Lat.vadd_vol] at this ⊢
  linarith

theorem dist_cut_le (hδ : 0 ≤ δ) (h : Y ≤ δ +ᵥ Z) (S T : E.Sub) :
    dist (S.cut Y Z) (T.cut Y Z) ≤ size δ * dist S T := by
  simp only [dist_eq_relVal_add_relVal]
  linarith [relVal_cut_le hδ h S T, relVal_cut_le hδ h T S]

theorem _root_.Filter.Tendsto.subCut {α : Type*} {l : Filter α} {s : α → E.Sub} {u v : α → E.Lat}
    (hS : Tendsto s l (𝓝 S)) (hY : Tendsto u l (𝓝 Y)) (hZ : Tendsto v l (𝓝 Z)) :
    Tendsto (fun a => (s a).cut (u a) (v a)) l (𝓝 (S.cut Y Z)) := by
  obtain ⟨δ, hδ, h⟩ := Y.exists_le_vadd Z
  rw [tendsto_iff_dist_tendsto_zero] at *
  refine squeeze_zero (fun _ => dist_nonneg) (fun a => (dist_triangle _ ((s a).cut Y Z) _).trans
    (add_le_add (dist_cut_cut_le ..) (dist_cut_le hδ h _ _))) ?_
  simpa using (hY.add hZ).add (hS.const_mul (size δ))

@[fun_prop] theorem _root_.Continuous.subCut {α : Type*} [TopologicalSpace α] {S : α → E.Sub} {Y Z : α → E.Lat}
    (hS : Continuous S) (hY : Continuous Y) (hZ : Continuous Z) : Continuous fun a => (S a).cut (Y a) (Z a) :=
  continuous_iff_continuousAt.2 fun a => (hS.tendsto a).subCut (hY.tendsto a) (hZ.tendsto a)

theorem cut_vol_of_le (le : T ≤ S) (h : Z ≤ Y) : (S.cut Y Z).vol T = Y.vol T := by
  linarith [Lat.vol_sub_vol (S.cut_le h) T, Lat.vol_mono (S.cut_le h) T,
    val_mono (cut_le_iff.1 (cut_mono_left le Y Z)).2]

theorem cut_vol_of_ge (le : S ≤ T) (Y Z : E.Lat) :
    (S.cut Y Z).vol T = Z.vol T + Y.vol S - (Y ⊓ Z).vol S := by
  have e := T.cut_inf (Y ⊔ Z) (S.le_cut Y Z)
  rw [inf_eq_right.2 (cut_mono le le_sup_left le_rfl), inf_eq_right.2 (S.cut_le_sup Y Z)] at e
  linarith [Lat.vol_sub_vol (S.le_cut Y Z) T, congrArg val e, S.val_cut Y Z]

theorem cut_vol (h : Z ≤ Y) (S T : E.Sub) : (S.cut Y Z).vol T = Y.vol T - relVal (T.cut Y Z) (S.cut Y Z) := by
  rw [relVal_eq_val_sup_sub, cut_sup, sup_eq_right.2 (S.le_cut Y Z)]
  linarith [Lat.vol_sub_vol (S.cut_le h) T]

end Sub

end FontaineMazurTheory.Bundle
