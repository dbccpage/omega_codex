import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree

noncomputable section

open Set Filter MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {lo hi S T : E.Sub} {X Y Z Y₀ Z₀ : E.Lat}

namespace Induced

abbrev Germs (E : Bundle Λ) := Germ (atTop : Filter Λ) E.Lat

instance : IsModularLattice (Germs E) := ⟨fun {x} y {z} => Germ.inductionOn₃ x y z fun _ _ _ h =>
  Germ.coe_le.2 ((Germ.coe_le.1 h).mono fun _ h => (sup_inf_assoc_of_le _ h).le)⟩

def subGerm (S : E.Sub) : Germs E := .ofFun fun Δ => S.window Δ

theorem subGerm_mono (h : S ≤ T) : subGerm S ≤ subGerm T := Germ.coe_le.2 (.of_forall (Sub.window_mono h))

theorem const_cut (S : E.Sub) (Y Z : E.Lat) : Germ.const (S.cut Y Z) = subGerm S ⊓ .const Y ⊔ .const Z :=
  Germ.coe_eq.2 ((Sub.eventually_cut_eq Y Z).mono fun _ h => h S)

def inWindow (lo hi : E.Sub) (Y : E.Lat) (Δ : Λ) : E.Lat := hi.window Δ ⊓ Y ⊔ lo.window Δ

def germ (lo hi : E.Sub) (Y : E.Lat) : Germs E := .ofFun (inWindow lo hi Y)

theorem germ_eq (lo hi : E.Sub) (Y : E.Lat) : germ lo hi Y = subGerm hi ⊓ .const Y ⊔ subGerm lo := rfl

theorem germ_cut (h : lo ≤ S) (h' : S ≤ hi) (Y Z : E.Lat) :
    germ lo hi (S.cut Y Z) = subGerm S ⊓ germ lo hi Y ⊔ germ lo hi Z := by
  simp only [germ_eq, const_cut]
  rw [← inf_sup_assoc_of_le _ (subGerm_mono h), ← inf_assoc, inf_of_le_left (subGerm_mono h'),
    ← sup_sup_distrib_right, inf_comm, sup_inf_assoc_of_le _ (inf_le_of_left_le (subGerm_mono h')),
    inf_comm (subGerm hi)]

section

variable (le : lo ≤ hi)

include le

theorem germ_sup (Y Z : E.Lat) : germ lo hi (hi.cut Y Z) = germ lo hi Y ⊔ germ lo hi Z := by
  rw [germ_cut le le_rfl, inf_of_le_right]
  exact (germ_eq ..).trans_le (sup_le inf_le_left (subGerm_mono le))

theorem germ_inf (Y Z : E.Lat) : germ lo hi (lo.cut (Y ⊔ Z) Z ⊓ Y) = germ lo hi Y ⊓ germ lo hi Z := by
  simp only [germ_eq, Germ.const_inf, const_cut, Germ.const_sup]
  rw [inf_comm (subGerm lo), inf_sup_assoc_of_le (subGerm lo) le_sup_right, inf_right_comm,
    inf_of_le_right (le_sup_left : (.const Y : Germs E) ≤ .const Y ⊔ .const Z), inf_inf_distrib_left,
    sup_comm (subGerm lo), ← inf_sup_assoc_of_le _ (subGerm_mono le), inf_comm,
    inf_sup_assoc_of_le _ le_sup_right, inf_comm]

theorem germ_inf_vadd (δ η : Λ) (Y : E.Lat) :
    germ lo hi ((δ ⊓ η) +ᵥ Y) = germ lo hi (δ +ᵥ Y) ⊓ germ lo hi (η +ᵥ Y) :=
  congrArg Germ.ofFun <| funext fun Δ => by
    simp only [inWindow, inf_sup_assoc_of_le _ (Sub.window_mono le Δ)]
    simp only [sup_comm _ (lo.window Δ), Lat.sup_inf_vadd, ← inf_inf_distrib_left]

theorem eventually_relVal (Y Z : E.Lat) :
    ∀ᶠ Δ in atTop, relVal (inWindow lo hi Y Δ) (inWindow lo hi Z Δ) = mapLength hi Y lo Z :=
  (eventually_mapLength_eq Y Z).mono fun Δ h => by
    rw [h, inWindow, inWindow, relVal_sup_eq_of_le le_sup_right, inf_sup_assoc_of_le _ (Sub.window_mono le Δ),
      inf_comm _ (Z ⊔ _), relVal_inf_eq_of_le inf_le_left, sup_comm]

theorem eventually_val (Y : E.Lat) :
    ∀ᶠ Δ in atTop, val (inWindow lo hi Y Δ) - val (inWindow lo hi E.o Δ) = Y.vol hi - Y.vol lo :=
  Y.eventually_vol_eq.mono fun Δ h => by
    have key (Y : E.Lat) := val_sup_add_val_inf (hi.window Δ ⊓ Y) (lo.window Δ)
    simp only [inf_right_comm _ _ (lo.window Δ), inf_of_le_right (Sub.window_mono le Δ)] at key
    rw [h, h, inWindow, inWindow]
    linarith [key Y, key E.o]

theorem germ_le_iff : germ lo hi Y ≤ germ lo hi Z ↔ mapLength hi Y lo Z = 0 :=
  Germ.coe_le.trans <| (eventually_congr <| (eventually_relVal le Y Z).mono fun _ h => by
    rw [← h, relVal_eq_zero_iff]).trans eventually_const

theorem vol_of_germ_eq_inf (h : germ lo hi X = germ lo hi Y ⊓ germ lo hi Z) :
    X.vol hi - X.vol lo = Y.vol hi - Y.vol lo - mapLength hi Y lo Z := by
  obtain ⟨Δ, h, h₁, h₂, h₃⟩ := ((Germ.coe_eq.1 h).and <| (eventually_relVal le Y Z).and <|
    (eventually_val le X).and (eventually_val le Y)).exists
  rw [← h₁, ← h₂, ← h₃, h, relVal]; ring

theorem vol_of_germ_eq_sup (h : germ lo hi X = germ lo hi Y ⊔ germ lo hi Z) :
    X.vol hi - X.vol lo = Z.vol hi - Z.vol lo + mapLength hi Y lo Z := by
  obtain ⟨Δ, h, h₁, h₂, h₃⟩ := ((Germ.coe_eq.1 h).and <| (eventually_relVal le Y Z).and <|
    (eventually_val le X).and (eventually_val le Z)).exists
  rw [← h₁, ← h₂, ← h₃, h, relVal_eq_val_sup_sub]; ring

end

theorem eq_o_of_forall_le {α : Type*} (f : E.Lat → α) (h : ∀ Y Z, Z ≤ Y → f Y = f Z) (Y : E.Lat) : f Y = f E.o :=
  (h Y (Y ⊓ E.o) inf_le_left).trans (h _ _ inf_le_right).symm

theorem isUniformInducing_of_dist {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] {f : α → β} {c : ℝ}
    (pos : 0 < c) (h : ∀ x y, dist (f x) (f y) = c * dist x y) : IsUniformInducing f :=
  Dilation.isUniformInducing (Dilation.mkOfDistEq f ⟨⟨c, pos.le⟩, fun e => pos.ne' (congrArg NNReal.toReal e), h⟩)

end Induced

variable {L : Type*} [Lattice L] [MetricLattice L] {q : E.Lat → L} {r : ℝ}

structure Induced (lo hi : E.Sub) (r : ℝ) (q : E.Lat → L) : Prop where
  le : lo ≤ hi
  pos : 0 < r
  surj : Function.Surjective q
  relVal_eq : ∀ Y Z, r * relVal (q Y) (q Z) = mapLength hi Y lo Z

namespace Induced

variable (h : Induced lo hi r q)

include h

theorem le_iff_mapsInto : q Y ≤ q Z ↔ MapsInto hi Y lo Z := by
  rw [← mapLength_eq_zero_iff, ← h.relVal_eq, mul_eq_zero_iff_left h.pos.ne', relVal_eq_zero_iff]

theorem le_iff : q Y ≤ q Z ↔ germ lo hi Y ≤ germ lo hi Z := by
  rw [h.le_iff_mapsInto, germ_le_iff h.le, mapLength_eq_zero_iff]

theorem eq_iff : q Y = q Z ↔ germ lo hi Y = germ lo hi Z := by simp only [le_antisymm_iff, h.le_iff]

theorem mono : Monotone q := fun _ _ le => h.le_iff_mapsInto.2 (mapsInto_of_lat_le le _ _)

theorem sup_eq (Y Z : E.Lat) : q Y ⊔ q Z = q (hi.cut Y Z) :=
  eq_of_forall_ge_iff <| h.surj.forall.2 fun _ => by simp only [sup_le_iff, h.le_iff, germ_sup h.le]

theorem inf_eq (Y Z : E.Lat) : q Y ⊓ q Z = q (lo.cut (Y ⊔ Z) Z ⊓ Y) :=
  eq_of_forall_le_iff <| h.surj.forall.2 fun _ => by simp only [le_inf_iff, h.le_iff, germ_inf h.le]

theorem cut_lo (Y Z : E.Lat) : q (lo.cut Y Z) = q Z := by
  rw [h.eq_iff, germ_cut le_rfl h.le, sup_eq_right, germ_eq _ _ Z]
  exact inf_le_of_left_le le_sup_right

theorem relVal_window (hY : Y ∈ Icc Z₀ (hi.cut Y₀ Z₀)) (hZ : Z ∈ Icc (lo.cut Y₀ Z₀) Y₀) :
    r * relVal (q Y) (q Z) = relVal Y Z := by
  have h₁ := (lo.le_cut _ _).trans hZ.1
  have h₂ := hY.2.trans (hi.cut_le (h₁.trans hZ.2))
  rw [h.relVal_eq, mapLength_eq h₁ h₂ hZ.2, hi.cut_eq hY.1 h₂ le_rfl, inf_of_le_right hY.2, sup_of_le_left hY.1]
  conv_lhs => rw [← sup_of_le_right h₁, ← lo.cut_sup, sup_of_le_right hZ.1]

theorem relVal_of_mem (le : Z₀ ≤ Y₀) (hY : Y ∈ Icc (lo.cut Y₀ Z₀) (hi.cut Y₀ Z₀))
    (hZ : Z ∈ Icc (lo.cut Y₀ Z₀) (hi.cut Y₀ Z₀)) : r * relVal (q Y) (q Z) = relVal Y Z :=
  h.relVal_window ⟨(lo.le_cut _ _).trans hY.1, hY.2⟩ ⟨hZ.1, hZ.2.trans (hi.cut_le le)⟩

theorem relVal_cut (hS : S ≤ hi) (hT : lo ≤ T) (hY : Y ≤ Y₀) (hZ : Z ≤ Y₀) :
    r * relVal (q (S.cut Y Z)) (q (T.cut Y₀ Z)) = relVal (S.cut Y Z) (T.cut Y₀ Z) :=
  h.relVal_window ⟨S.le_cut _ _, Sub.cut_mono hS hY le_rfl⟩ ⟨Sub.cut_mono_left hT _ _, T.cut_le hZ⟩

theorem val_cut (h₁ : lo ≤ S) (h₂ : S ≤ hi) (le : Z ≤ Y) :
    r * (val (q (S.cut Y Z)) - val (q Z)) = val (S.cut Y Z) - val (lo.cut Y Z) := by
  have := h.relVal_cut h₂ le_rfl le_rfl le
  rwa [h.cut_lo, relVal_of_ge (h.mono (S.le_cut _ _)), relVal_of_ge (Sub.cut_mono_left h₁ _ _)] at this

theorem exists_window {a : L} (ha : a ∈ Icc (q Z₀) (q Y₀)) : ∃ Y ∈ Icc (lo.cut Y₀ Z₀) (hi.cut Y₀ Z₀), q Y = a := by
  obtain ⟨Y, rfl⟩ := h.surj a
  refine ⟨lo.cut Y₀ Z₀ ⊔ hi.cut (lo.cut (Y₀ ⊔ Y) Y ⊓ Y₀) Z₀,
    ⟨le_sup_left, sup_le (Sub.cut_mono_left h.le _ _) (Sub.cut_mono le_rfl inf_le_right le_rfl)⟩, ?_⟩
  rw [lo.cut_sup, h.cut_lo, sup_of_le_right (hi.le_cut _ _), ← h.sup_eq, ← h.inf_eq, inf_of_le_right ha.2,
    sup_of_le_left ha.1]

theorem isComplete_Icc (a b : L) : IsComplete (Icc a b) := by
  obtain ⟨Z, rfl⟩ := h.surj a
  obtain ⟨Y, rfl⟩ := h.surj b
  have := (Lat.isComplete_Icc (lo.cut (Y ⊔ Z) Z) (hi.cut (Y ⊔ Z) Z)).completeSpace_coe
  have complete := (isUniformInducing_of_dist (f := fun X : Icc (lo.cut (Y ⊔ Z) Z) (hi.cut (Y ⊔ Z) Z) => q X)
    (inv_pos.2 h.pos) fun X X' => by
      rw [eq_inv_mul_iff_mul_eq₀ h.pos.ne', Subtype.dist_eq, dist_eq_relVal_add_relVal, dist_eq_relVal_add_relVal,
        mul_add, h.relVal_of_mem le_sup_right X.2 X'.2, h.relVal_of_mem le_sup_right X'.2 X.2]).isComplete_range
  intro l cauchy le
  obtain ⟨x, -, lim⟩ := complete l cauchy <| le.trans <| principal_mono.2 fun a ha => by
    obtain ⟨X, hX, e⟩ := h.exists_window ⟨ha.1, ha.2.trans (h.mono (le_sup_left : Y ≤ Y ⊔ Z))⟩
    exact ⟨⟨X, hX⟩, e⟩
  have := cauchy.1
  exact ⟨x, isClosed_Icc.mem_of_tendsto (tendsto_id'.2 lim) (le_principal_iff.1 le), lim⟩

end Induced

end FontaineMazurTheory
