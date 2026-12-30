import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree

noncomputable section

open Set MetricLattice

namespace FontaineMazurTheory.Tensor

open Bundle

variable {Λ : DepthSpace} {E F P : Bundle Λ} (t : Tensor E F P)

section

variable (S S' : E.Sub) (T T' : F.Sub) (Y Y' : E.Lat) (Z Z' : F.Lat) (δ : Λ)

variable {Y Y' Z Z'} in
@[gcongr] theorem lat_mono (hY : Y ≤ Y') (hZ : Z ≤ Z') : t.lat Y Z ≤ t.lat Y' Z' :=
  (Monotone.of_map_inf (f := (t.lat · Z)) (t.inf_lat · · Z) hY).trans (Monotone.of_map_inf (t.lat_inf Y') hZ)

theorem sup_lat : t.lat (Y ⊔ Y') Z = t.lat Y Z ⊔ t.lat Y' Z := by simpa using (t.cut_left ⊤ Y Y' Z).symm

theorem lat_sup : t.lat Y (Z ⊔ Z') = t.lat Y Z ⊔ t.lat Y Z' := t.swap.sup_lat Z Z' Y

@[simp] theorem relVal_lat_left : relVal (t.lat Y Z) (t.lat Y' Z) = F.dim * relVal Y Y' := by
  simp only [relVal, ← inf_lat, val_lat]; ring

@[simp] theorem relVal_lat_right : relVal (t.lat Y Z) (t.lat Y Z') = E.dim * relVal Z Z' :=
  t.swap.relVal_lat_left Z Z' Y

@[simp] theorem dist_lat_left : dist (t.lat Y Z) (t.lat Y' Z) = F.dim * dist Y Y' := by
  simp [dist_eq_relVal_add_relVal, mul_add]

@[simp] theorem dist_lat_right : dist (t.lat Y Z) (t.lat Y Z') = E.dim * dist Z Z' := t.swap.dist_lat_left Z Z' Y

theorem relVal_lat_le : relVal (t.lat Y Z) (t.lat Y' Z') ≤ F.dim * relVal Y Y' + E.dim * relVal Z Z' :=
  (relVal_triangle _ (t.lat Y' Z) _).trans_eq (by simp)

theorem dist_lat_le : dist (t.lat Y Z) (t.lat Y' Z') ≤ F.dim * dist Y Y' + E.dim * dist Z Z' :=
  (dist_triangle _ (t.lat Y' Z) _).trans_eq (by simp)

@[fun_prop] theorem continuous_lat {α : Type*} [TopologicalSpace α] {Y : α → E.Lat} {Z : α → F.Lat}
    (hY : Continuous Y) (hZ : Continuous Z) : Continuous fun a => t.lat (Y a) (Z a) :=
  continuous_iff_continuousAt.2 fun a => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => t.dist_lat_le ..) (Continuous.tendsto' (by fun_prop) _ _ (by simp))

variable {Y Z δ} in
theorem boundedBy_lat {η : Λ} (hY : Y.BoundedBy δ) (hZ : Z.BoundedBy η) : (t.lat Y Z).BoundedBy (δ + η) :=
  ⟨add_nonneg hY.1 hZ.1, by simpa [vadd_vadd, add_comm] using t.lat_mono hY.2 hZ.2,
    by simpa [vadd_vadd, add_comm] using t.lat_mono hY.3 hZ.3⟩

theorem red_left : (t.left S).red δ = t.lat (S.red δ) F.o := by simp [Sub.red, ← cut_left]

theorem red_right : (t.right T).red δ = t.lat E.o (T.red δ) := t.swap.red_left T δ

theorem window_left : (t.left S).window δ = t.lat (S.window δ) F.o := by simp [Sub.window, ← cut_left]

theorem window_right : (t.right T).window δ = t.lat E.o (T.window δ) := t.swap.window_left T δ

@[simp] theorem lengthMod_left : lengthMod δ (t.left S) (t.left S') = F.dim * lengthMod δ S S' := by
  simp [lengthMod, red_left]

@[simp] theorem lengthMod_right : lengthMod δ (t.right T) (t.right T') = E.dim * lengthMod δ T T' :=
  t.swap.lengthMod_left T T' δ

@[simp] theorem contact_left : contact δ (t.left S) (t.left S') = F.dim * contact δ S S' := by
  simp [contact]; ring

@[simp] theorem contact_right : contact δ (t.right T) (t.right T') = E.dim * contact δ T T' :=
  t.swap.contact_left T T' δ

variable {S S' δ} in
theorem red_left_le (h : S.red δ ≤ S'.red δ) : (t.left S).red δ ≤ (t.left S').red δ := by
  rw [red_left, red_left]; exact t.lat_mono h le_rfl

variable {T T' δ} in
theorem red_right_le (h : T.red δ ≤ T'.red δ) : (t.right T).red δ ≤ (t.right T').red δ := t.swap.red_left_le h

theorem mapLength_left : mapLength (t.left S) (t.lat Y Z) (t.left S') (t.lat Y' Z) = F.dim * mapLength S Y S' Y' := by
  rw [mapLength, ← sup_lat, cut_left, cut_left, relVal_lat_left, mapLength]

theorem mapLength_right :
    mapLength (t.right T) (t.lat Y Z) (t.right T') (t.lat Y Z') = E.dim * mapLength T Z T' Z' :=
  t.swap.mapLength_left T T' Z Z' Y

theorem eq_of_finDeg {f g : E.Sub → F.Sub → ℝ} (hf : Continuous fun p : E.Sub × F.Sub => f p.1 p.2)
    (hg : Continuous fun p : E.Sub × F.Sub => g p.1 p.2) (h : ∀ S T, S.FinDeg → T.FinDeg → f S T = g S T) :
    ∀ S T, f S T = g S T := fun S T =>
  congrFun (hf.ext_on (E.dense_finDeg.prod F.dense_finDeg) hg fun _ hp => h _ _ hp.1 hp.2) (S, T)

theorem vol_inf : (t.lat Y Z).vol (t.left S ⊓ t.right T) = val T * Y.vol S + val S * Z.vol T := by
  revert S T
  refine eq_of_finDeg (by fun_prop) (by fun_prop) fun S T hS hT => ?_
  have h := t.lat_deg_inf Y Z hS hT
  have h' := t.lat_deg_inf E.o F.o hS hT
  simp only [Lat.deg, lat_o, Lat.o_vol] at h h'; linarith

@[simp] theorem vol_left : (t.lat Y Z).vol (t.left S) = F.dim * Y.vol S + val S * val Z := by
  simpa using t.vol_inf S ⊤ Y Z

@[simp] theorem vol_right : (t.lat Y Z).vol (t.right T) = val T * val Y + E.dim * Z.vol T := by
  simpa using t.vol_inf ⊤ T Y Z

theorem vol_sup_add_vol_inf : (t.lat Y Z).vol (t.left S ⊔ t.right T) + (t.lat Y Z).vol (t.left S ⊓ t.right T) =
    (t.lat Y Z).vol (t.left S) + (t.lat Y Z).vol (t.right T) := by
  revert S T
  refine eq_of_finDeg (by fun_prop) (by fun_prop) fun S T hS hT => ?_
  have h := t.lat_deg_sup Y Z hS hT
  have h' := t.lat_deg_sup E.o F.o hS hT
  simp only [Lat.deg, lat_o, Lat.o_vol] at h h'; linarith

theorem vol_sup : (t.lat Y Z).vol (t.left S ⊔ t.right T) =
    (F.dim - val T) * Y.vol S + (E.dim - val S) * Z.vol T + val S * val Z + val T * val Y := by
  have := t.vol_sup_add_vol_inf S T Y Z
  rw [vol_inf, vol_left, vol_right] at this; linarith

theorem val_cut_left : val ((t.left S).cut (t.lat Y Z) (t.lat Y Z')) = val (t.lat Y Z') + val S * relVal Z Z' := by
  rw [Sub.val_cut, ← lat_inf, vol_left, vol_left, relVal]; ring

end

section Between

variable {X₀ X₁ : P.Lat} {Y : E.Lat} {Z Z' : F.Lat} (hZ : t.lat Y Z ∈ Icc X₀ X₁) (hZ' : t.lat Y Z' ∈ Icc X₀ X₁)
include hZ

theorem val_cut_inf_lat (S : E.Sub) : val ((t.left S).cut X₁ X₀ ⊓ t.lat Y Z) =
    val X₀ - X₀.vol (t.left S) + F.dim * Y.vol S + val S * val Z := by
  rw [Sub.cut_inf _ _ hZ.1, inf_of_le_right hZ.2, Sub.val_cut, inf_of_le_right hZ.1, vol_left]; ring

include hZ'

theorem lat_inf_mem : t.lat Y (Z ⊓ Z') ∈ Icc X₀ X₁ := by
  rw [lat_inf]; exact ⟨le_inf hZ.1 hZ'.1, inf_le_of_left_le hZ.2⟩

theorem lat_sup_mem : t.lat Y (Z ⊔ Z') ∈ Icc X₀ X₁ := by
  rw [lat_sup]; exact ⟨le_sup_of_le_left hZ.1, sup_le hZ.2 hZ'.2⟩

theorem distributes_cut (S : E.Sub) : Distributes ((t.left S).cut X₁ X₀) (t.lat Y Z) (t.lat Y Z') := by
  rw [distributes_iff_val, ← lat_sup, ← lat_inf, t.val_cut_inf_lat hZ, t.val_cut_inf_lat hZ',
    t.val_cut_inf_lat (t.lat_inf_mem hZ hZ'), t.val_cut_inf_lat (t.lat_sup_mem hZ hZ')]
  linear_combination val S * val_sup_add_val_inf Z Z'

theorem relVal_cut_inf_lat {S S' : E.Sub} (le : S' ≤ S) :
    relVal ((t.left S).cut X₁ X₀ ⊓ t.lat Y Z) ((t.left S').cut X₁ X₀ ⊔ t.lat Y Z') =
      (val S - val S') * relVal Z Z' := by
  rw [(t.distributes_cut hZ hZ' S').relVal_inf_sup (Sub.cut_mono_left (t.left_mono le) ..), ← lat_inf]
  simp only [t.val_cut_inf_lat hZ, t.val_cut_inf_lat (t.lat_inf_mem hZ hZ'), relVal]; ring

end Between

section

variable (S : E.Sub) (Y : E.Lat) (Z Z' : F.Lat)

theorem eventually_distributes_window :
    ∀ᶠ Δ in Filter.atTop, Distributes ((t.left S).window Δ) (t.lat Y Z) (t.lat Y Z') := by
  filter_upwards [(t.lat Y Z).eventually_boundedBy, (t.lat Y Z').eventually_boundedBy] with Δ h h'
  exact t.distributes_cut ⟨h.2, h.3⟩ ⟨h'.2, h'.3⟩ S

theorem mapLength_subquotientTensor {S S' : E.Sub} (le : S' ≤ S) (Y : E.Lat) (Z Z' : F.Lat) :
    mapLength (t.left S) (t.lat Y Z) (t.left S') (t.lat Y Z') = (val S - val S') * relVal Z Z' := by
  obtain ⟨Δ, h, h'⟩ := ((t.lat Y Z).eventually_boundedBy.and (t.lat Y Z').eventually_boundedBy).exists
  exact (mapLength_eq_window h h' ..).trans (t.relVal_cut_inf_lat ⟨h.2, h.3⟩ ⟨h'.2, h'.3⟩ le)

theorem cut_lat_sup (X : P.Lat) :
    (t.left S).cut (t.lat Y (Z ⊔ Z')) X = (t.left S).cut (t.lat Y Z) X ⊔ (t.left S).cut (t.lat Y Z') X := by
  obtain ⟨Δ, d, a, b, c⟩ := ((t.eventually_distributes_window S Y Z Z').and <|
    (Sub.eventually_cut_eq (t.lat Y (Z ⊔ Z')) X).and <| (Sub.eventually_cut_eq (t.lat Y Z) X).and
    (Sub.eventually_cut_eq (t.lat Y Z') X)).exists
  rw [a, b, c, lat_sup, d.inf_sup, ← sup_sup_distrib_right]

variable {Y Z Z'} in
theorem cut_lat_inf {X : P.Lat} (h : t.lat Y Z ≤ X) (h' : t.lat Y Z' ≤ X) :
    (t.left S).cut X (t.lat Y (Z ⊓ Z')) = (t.left S).cut X (t.lat Y Z) ⊓ (t.left S).cut X (t.lat Y Z') := by
  simpa [Sub.cut_sup, lat_inf] using
    (t.distributes_cut (X₀ := t.lat Y Z ⊓ t.lat Y Z') ⟨inf_le_left, h⟩ ⟨inf_le_right, h'⟩ S).sup_inf

theorem mapLength_lat_inf_le (V : P.Sub) (X : P.Lat) : mapLength V X (t.left S) (t.lat Y (Z ⊓ Z')) ≤
    mapLength V X (t.left S) (t.lat Y Z) + mapLength V X (t.left S) (t.lat Y Z') := by
  obtain ⟨Δ, d, a, b, c⟩ := ((t.eventually_distributes_window S Y Z Z').and <|
    (eventually_mapLength_eq X (t.lat Y (Z ⊓ Z'))).and <| (eventually_mapLength_eq X (t.lat Y Z)).and
    (eventually_mapLength_eq X (t.lat Y Z'))).exists
  rw [a, b, c, lat_inf, d.sup_inf]; exact relVal_inf_le ..

variable {S Y Z Z'} in
theorem mapsInto_lat_inf {V : P.Sub} {X : P.Lat} (h : MapsInto V X (t.left S) (t.lat Y Z))
    (h' : MapsInto V X (t.left S) (t.lat Y Z')) : MapsInto V X (t.left S) (t.lat Y (Z ⊓ Z')) := by
  rw [← mapLength_nonpos_iff] at *
  linarith [t.mapLength_lat_inf_le S Y Z Z' V X]

end

section Red

variable {δ : Λ} {Z Z' : F.Lat} (hZ : Z ∈ Icc (-δ +ᵥ F.o) F.o) (hZ' : Z' ∈ Icc (-δ +ᵥ F.o) F.o)
include hZ

theorem o_lat_mem : t.lat E.o Z ∈ Icc (-δ +ᵥ P.o) P.o :=
  ⟨by simpa using t.lat_mono (le_refl E.o) hZ.1, by simpa using t.lat_mono (le_refl E.o) hZ.2⟩

theorem val_red_inf_lat (S : E.Sub) :
    val ((t.left S).red δ ⊓ t.lat E.o Z) = val S * (val Z + size δ * F.dim) - size δ * P.dim := by
  rw [Sub.red, t.val_cut_inf_lat (t.o_lat_mem hZ)]; simp; ring

include hZ'

theorem distributes_red (S : E.Sub) : Distributes ((t.left S).red δ) (t.lat E.o Z) (t.lat E.o Z') :=
  t.distributes_cut (t.o_lat_mem hZ) (t.o_lat_mem hZ') S

theorem relVal_red_inf_lat {S S' : E.Sub} (le : S' ≤ S) :
    relVal ((t.left S).red δ ⊓ t.lat E.o Z) ((t.left S').red δ ⊔ t.lat E.o Z') = (val S - val S') * relVal Z Z' :=
  t.relVal_cut_inf_lat (t.o_lat_mem hZ) (t.o_lat_mem hZ') le

end Red

section

variable {δ : Λ} (hδ : 0 ≤ δ) (S S' : E.Sub) (T T' : F.Sub)
include hδ

theorem _root_.FontaineMazurTheory.Bundle.Sub.red_mem_Icc : S.red δ ∈ Icc (-δ +ᵥ E.o) E.o := ⟨S.le_red δ, S.red_le_o hδ⟩

theorem contact_left_right : contact δ (t.left S) (t.right T) = 0 := by
  rw [contact_eq_inf hδ, red_right, t.val_red_inf_lat (T.red_mem_Icc hδ), Sub.val_red hδ, Sub.val_red hδ, val_inf]
  ring

theorem red_inf : (t.left S ⊓ t.right T).red δ = (t.left S).red δ ⊓ (t.right T).red δ :=
  (contact_eq_zero_iff_inf hδ).1 (t.contact_left_right hδ S T)

theorem red_sup : (t.left S ⊔ t.right T).red δ = (t.left S).red δ ⊔ (t.right T).red δ :=
  (contact_eq_zero_iff_sup hδ).1 (t.contact_left_right hδ S T)

variable {S S'} in
theorem lengthMod_inf_sup_of_le (le : S' ≤ S) (T T' : F.Sub) :
    lengthMod δ (t.left S ⊓ t.right T) (t.left S' ⊔ t.right T') = (val S - val S') * lengthMod δ T T' := by
  rw [lengthMod, t.red_inf hδ, t.red_sup hδ, red_right, red_right]
  exact t.relVal_red_inf_lat (T.red_mem_Icc hδ) (T'.red_mem_Icc hδ) le

theorem lengthMod_inf_sup_le :
    lengthMod δ (t.left S ⊓ t.right T) (t.left S' ⊔ t.right T') ≤ relVal S S' * lengthMod δ T T' :=
  (lengthMod_mono le_rfl le_rfl (sup_le_sup_right (t.left_mono inf_le_right) _)).trans_eq
    (t.lengthMod_inf_sup_of_le hδ inf_le_left T T')

theorem lengthMod_inf_sup_le' :
    lengthMod δ (t.left S ⊓ t.right T) (t.left S' ⊔ t.right T') ≤ lengthMod δ S S' * relVal T T' := by
  rw [inf_comm, sup_comm, mul_comm]; exact t.swap.lengthMod_inf_sup_le hδ T T' S S'

variable {S S'} in
theorem distributes_red_red (zero : contact δ S S' = 0) {Z : F.Lat} (hZ : Z ∈ Icc (-δ +ᵥ F.o) F.o) :
    Distributes (t.lat E.o Z) ((t.left S).red δ) ((t.left S').red δ) := by
  have z : contact δ (t.left S) (t.left S') = 0 := by simp [zero]
  rw [distributes_iff_val, ← (contact_eq_zero_iff_sup hδ).1 z, ← (contact_eq_zero_iff_inf hδ).1 z, ← map_sup,
    ← map_inf]
  simp only [inf_comm (t.lat E.o Z), t.val_red_inf_lat hZ]
  linear_combination (val Z + size δ * F.dim) * val_sup_add_val_inf S S'

variable {S S'} in
theorem lengthMod_inf_sup (zero : contact δ S S' = 0) (T T' : F.Sub) :
    lengthMod δ (t.left S ⊓ t.right T) (t.left S' ⊔ t.right T') = relVal S S' * lengthMod δ T T' := by
  refine (t.lengthMod_inf_sup_le hδ ..).antisymm ((t.lengthMod_inf_sup_of_le hδ inf_le_left T T').ge.trans ?_)
  have z : contact δ (t.left S) (t.left S') = 0 := by simp [zero]
  rw [lengthMod, lengthMod, t.red_inf hδ, t.red_sup hδ, t.red_sup hδ, map_inf, (contact_eq_zero_iff_inf hδ).1 z,
    t.red_right T', sup_comm, (t.distributes_red_red hδ zero (T'.red_mem_Icc hδ)).sup_inf, inf_comm (_ ⊔ _),
    relVal_inf_eq_of_le (inf_le_left.trans le_sup_right), sup_comm]

variable {S S'} in
theorem contact_inf_sup (zero : contact δ S S' = 0) (T T' : F.Sub) :
    contact δ (t.left S ⊓ t.right T) (t.left S' ⊔ t.right T') = relVal S S' * contact δ T T' := by
  rw [contact, contact, t.lengthMod_inf_sup hδ zero, relVal_inf_sup]; ring

theorem lengthMod_inf_right : lengthMod δ (t.left S ⊓ t.right T) (t.right T') = val S * lengthMod δ T T' := by
  simpa using t.lengthMod_inf_sup_of_le hδ (bot_le (a := S)) T T'

theorem lengthMod_inf_left : lengthMod δ (t.left S ⊓ t.right T) (t.left S') = val T * lengthMod δ S S' := by
  rw [inf_comm]; exact t.swap.lengthMod_inf_right hδ T S S'

theorem lengthMod_right_sup :
    lengthMod δ (t.right T) (t.left S ⊔ t.right T') = (E.dim - val S) * lengthMod δ T T' := by
  simpa using t.lengthMod_inf_sup_of_le hδ (le_top (a := S)) T T'

theorem lengthMod_left_sup :
    lengthMod δ (t.left S) (t.left S' ⊔ t.right T) = (F.dim - val T) * lengthMod δ S S' := by
  rw [sup_comm]; exact t.swap.lengthMod_right_sup hδ T S S'

theorem lengthMod_inf_inf_le : lengthMod δ (t.left S ⊓ t.right T) (t.left S' ⊓ t.right T') ≤
    val T * lengthMod δ S S' + val S * lengthMod δ T T' :=
  (lengthMod_inf_le hδ ..).trans_eq
    (by rw [t.lengthMod_inf_left hδ, t.lengthMod_inf_right hδ, t.contact_left_right hδ, add_zero])

theorem lengthMod_sup_sup_le : lengthMod δ (t.left S ⊔ t.right T) (t.left S' ⊔ t.right T') ≤
    (F.dim - val T') * lengthMod δ S S' + (E.dim - val S') * lengthMod δ T T' :=
  (lengthMod_sup_le hδ ..).trans_eq
    (by rw [t.lengthMod_left_sup hδ, t.lengthMod_right_sup hδ, t.contact_left_right hδ, add_zero])

variable {S S' T T'}

theorem red_inf_le (hS : S.red δ ≤ S'.red δ) (hT : T.red δ ≤ T'.red δ) :
    (t.left S ⊓ t.right T).red δ ≤ (t.left S' ⊓ t.right T').red δ := by
  rw [t.red_inf hδ, t.red_inf hδ]; exact inf_le_inf (t.red_left_le hS) (t.red_right_le hT)

theorem red_sup_le (hS : S.red δ ≤ S'.red δ) (hT : T.red δ ≤ T'.red δ) :
    (t.left S ⊔ t.right T).red δ ≤ (t.left S' ⊔ t.right T').red δ := by
  rw [t.red_sup hδ, t.red_sup hδ]; exact sup_le_sup (t.red_left_le hS) (t.red_right_le hT)

theorem red_subquotientTensor (le : S' ≤ S) (T : F.Sub) :
    (t.left S' ⊔ t.left S ⊓ t.right T).red δ = (t.left S').red δ ⊔ (t.left S).red δ ⊓ (t.right T).red δ := by
  rw [← t.red_inf hδ, ← contact_eq_zero_iff_sup hδ, contact_comm hδ, contact, relVal_inf_left,
    t.lengthMod_inf_left hδ, lengthMod_of_ge hδ le, relVal_of_ge le]
  ring

theorem lengthMod_left_sup_left_inf_right (le : S' ≤ S) (T T' : F.Sub) :
    lengthMod δ (t.left S' ⊔ t.left S ⊓ t.right T) (t.left S' ⊔ t.left S ⊓ t.right T') =
      (val S - val S') * lengthMod δ T T' := by
  rw [← t.lengthMod_inf_sup_of_le hδ le, lengthMod, lengthMod, t.red_subquotientTensor hδ le, t.red_subquotientTensor hδ le, t.red_inf hδ,
    t.red_sup hδ, sup_comm, relVal_sup_eq_of_le le_sup_left, inf_comm _ ((t.right T').red δ),
    ← sup_inf_assoc_of_le _ (Sub.red_mono (t.left_mono le) δ), relVal_inf_eq_of_le inf_le_left]

theorem contact_subquotientTensor (le : S' ≤ S) (T T' : F.Sub) :
    contact δ (t.left S' ⊔ t.left S ⊓ t.right T) (t.left S' ⊔ t.left S ⊓ t.right T') =
      (val S - val S') * contact δ T T' := by
  rw [contact, contact, t.lengthMod_left_sup_left_inf_right hδ le, relVal_subquotientTensor, relVal_of_ge le]; ring

variable (S T T')

theorem lengthMod_inf_inf :
    lengthMod δ (t.left S ⊓ t.right T) (t.left S ⊓ t.right T') = val S * lengthMod δ T T' := by
  simpa using t.lengthMod_left_sup_left_inf_right hδ (bot_le (a := S)) T T'

theorem lengthMod_sup_sup :
    lengthMod δ (t.left S ⊔ t.right T) (t.left S ⊔ t.right T') = (E.dim - val S) * lengthMod δ T T' := by
  simpa using t.lengthMod_left_sup_left_inf_right hδ (le_top (a := S)) T T'

theorem window_inf : (t.left S ⊓ t.right T).window δ = (t.left S).window δ ⊓ (t.right T).window δ := by
  simpa [Sub.red, Sub.window, Lat.vadd_inf, Sub.vadd_cut, vadd_vadd] using
    congrArg (δ +ᵥ ·) (t.red_inf (add_nonneg hδ hδ) S T)

theorem window_sup : (t.left S ⊔ t.right T).window δ = (t.left S).window δ ⊔ (t.right T).window δ := by
  simpa [Sub.red, Sub.window, Lat.vadd_sup, Sub.vadd_cut, vadd_vadd] using
    congrArg (δ +ᵥ ·) (t.red_sup (add_nonneg hδ hδ) S T)

end

section

variable (S : E.Sub) (T : F.Sub) {Y : E.Lat} {Z : F.Lat} {Δ : Λ}

theorem distributes_window_window (h : (t.lat Y Z).BoundedBy Δ) :
    Distributes (t.lat Y Z) ((t.left S).window Δ) ((t.right T).window Δ) := by
  have o (V : P.Sub) : val (V.window Δ ⊓ P.o) = size Δ * (val V - P.dim) := by
    rw [Sub.window, Sub.cut_inf _ _ (Lat.neg_vadd_le h.1 _), inf_of_le_right (Lat.le_vadd h.1 _)]
    exact V.val_red h.1
  have := t.vol_sup_add_vol_inf S T Y Z
  simp only [Lat.vol_eq_window h, o] at this
  simp only [distributes_iff_val, ← t.window_sup h.1, ← t.window_inf h.1, inf_comm (t.lat Y Z)]
  linear_combination this + size Δ * val_sup_add_val_inf (t.left S) (t.right T)

variable (Y Z) in
theorem cut_sup (X : P.Lat) :
    (t.left S ⊔ t.right T).cut (t.lat Y Z) X = (t.left S).cut (t.lat Y Z) X ⊔ (t.right T).cut (t.lat Y Z) X := by
  obtain ⟨Δ, h, h'⟩ := ((t.lat Y Z).eventually_boundedBy.and X.eventually_boundedBy).exists
  simp only [Sub.cut_eq_window _ h h', t.window_sup h.1, inf_comm _ (t.lat Y Z)]
  rw [(t.distributes_window_window S T h).inf_sup, ← sup_sup_distrib_right]

theorem cut_inf {X : P.Lat} (le : t.lat Y Z ≤ X) :
    (t.left S ⊓ t.right T).cut X (t.lat Y Z) = (t.left S).cut X (t.lat Y Z) ⊓ (t.right T).cut X (t.lat Y Z) := by
  obtain ⟨Δ, h, h'⟩ := ((t.lat Y Z).eventually_boundedBy.and X.eventually_boundedBy).exists
  simp only [Sub.cut_eq_window _ h' h, sup_comm _ (t.lat Y Z), ← sup_inf_assoc_of_le _ le]
  rw [t.window_inf h.1, (t.distributes_window_window S T h).sup_inf, ← inf_inf_distrib_right]

end

@[simps sub] def leftEmbedding [F.IsNeutral] (one : F.dim = 1) : Embedding E P where
  sub := t.left
  lat := ⟨⟨(t.lat · F.o), (t.sup_lat · · _)⟩, (t.inf_lat · · _)⟩
  val_sub := by simp [one]
  val_lat Y := (t.val_lat Y F.o).trans (by simp [one])
  lat_o := t.lat_o
  lat_vadd _ _ := t.vadd_lat ..
  lat_cut _ _ _ := (t.cut_left ..).symm
  finDeg_sub := t.finDeg_left
  deg_sub h := by simpa [one] using t.lat_deg_inf E.o F.o h .top
  lat_slopesLE {Y S' S a} h := show SlopesLE (t.lat Y F.o).deg _ _ _ by
    simpa using t.lat_slopesLE h (Z := F.o) (b := 0) ⟨le_top, .bot, .top, fun h _ _ => by
      simpa using IsNeutral.deg_nonpos h⟩

def rightEmbedding [E.IsNeutral] (one : E.dim = 1) : Embedding F P := t.swap.leftEmbedding one

@[simp] theorem leftEmbedding_lat [F.IsNeutral] (one : F.dim = 1) (Y) : (t.leftEmbedding one).lat Y = t.lat Y F.o := rfl

@[simp] theorem leftEmbedding_filt [F.IsNeutral] (one : F.dim = 1) (x) : (t.leftEmbedding one).filt x = t.inl x := rfl

@[simp] theorem rightEmbedding_sub [E.IsNeutral] (one : E.dim = 1) : (t.rightEmbedding one).sub = t.right := rfl

@[simp] theorem rightEmbedding_lat [E.IsNeutral] (one : E.dim = 1) (Z) : (t.rightEmbedding one).lat Z = t.lat E.o Z := rfl

@[simp] theorem rightEmbedding_filt [E.IsNeutral] (one : E.dim = 1) (y) : (t.rightEmbedding one).filt y = t.inr y := rfl

end FontaineMazurTheory.Tensor
