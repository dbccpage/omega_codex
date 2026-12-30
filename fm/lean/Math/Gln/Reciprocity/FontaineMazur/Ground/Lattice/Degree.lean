import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {S T U S' T' : E.Sub} {X Y Z Y' Z' : E.Lat} {δ η Δ : Λ} {a b ε : ℝ}
  {ι : Type*} {s : Finset ι}

def mapLength (S : E.Sub) (Y : E.Lat) (T : E.Sub) (Z : E.Lat) : ℝ := relVal (S.cut Y Z) (T.cut (Y ⊔ Z) Z)

def MapsInto (S : E.Sub) (Y : E.Lat) (T : E.Sub) (Z : E.Lat) : Prop := S.cut Y Z ≤ T.cut (Y ⊔ Z) Z

theorem mapLength_nonneg (S : E.Sub) (Y T Z) : 0 ≤ mapLength S Y T Z := relVal_nonneg _ _

theorem mapLength_eq_zero_iff : mapLength S Y T Z = 0 ↔ MapsInto S Y T Z := relVal_eq_zero_iff

theorem mapLength_nonpos_iff : mapLength S Y T Z ≤ 0 ↔ MapsInto S Y T Z := relVal_nonpos_iff

private theorem relVal_ends (hZ : Z' ≤ Z) (hY : Y ≤ Y') (le : Z ≤ Y') (A B : E.Lat) :
    relVal (A ⊓ Y ⊔ Z') (B ⊓ Y' ⊔ Z) = relVal (A ⊓ Y) (B ⊔ Z) := by
  rw [relVal_sup_eq_of_le (le_sup_of_le_right hZ), sup_comm, ← sup_inf_assoc_of_le _ le,
    relVal_inf_eq_of_le (inf_le_of_right_le hY), sup_comm]

theorem mapLength_eq_window (hY : Y.BoundedBy Δ) (hZ : Z.BoundedBy Δ) (S T : E.Sub) :
    mapLength S Y T Z = relVal (S.window Δ ⊓ Y) (T.window Δ ⊔ Z) := by
  rw [mapLength, S.cut_eq_window hY hZ, T.cut_eq_window (hY.sup hZ) hZ, relVal_ends le_rfl le_sup_left le_sup_right]

theorem eventually_mapLength_eq (Y Z : E.Lat) :
    ∀ᶠ Δ in atTop, ∀ S T : E.Sub, mapLength S Y T Z = relVal (S.window Δ ⊓ Y) (T.window Δ ⊔ Z) := by
  filter_upwards [Y.eventually_boundedBy, Z.eventually_boundedBy] with Δ using mapLength_eq_window

theorem mapLength_eq (hZ : Z' ≤ Z) (hY : Y ≤ Y') (le : Z ≤ Y') (S T : E.Sub) :
    mapLength S Y T Z = relVal (S.cut Y Z') (T.cut Y' Z) := by
  obtain ⟨Δ, y, z, y', z'⟩ := Lat.exists_boundedBy₄ Y Z Y' Z'
  rw [mapLength_eq_window y z, S.cut_eq_window y z', T.cut_eq_window y' z, relVal_ends hZ hY le]

theorem mapsInto_iff (hZ : Z' ≤ Z) (hY : Y ≤ Y') (le : Z ≤ Y') : MapsInto S Y T Z ↔ S.cut Y Z' ≤ T.cut Y' Z := by
  rw [← mapLength_eq_zero_iff, mapLength_eq hZ hY le, relVal_eq_zero_iff]

theorem mapLength_o (h : 0 ≤ δ) (S T : E.Sub) : mapLength S E.o T (-δ +ᵥ E.o) = lengthMod δ S T :=
  mapLength_eq le_rfl le_rfl (Lat.neg_vadd_le h _) S T

theorem mapsInto_o (h : 0 ≤ δ) : MapsInto S E.o T (-δ +ᵥ E.o) ↔ S.red δ ≤ T.red δ :=
  mapsInto_iff le_rfl le_rfl (Lat.neg_vadd_le h _)

@[simp] theorem mapLength_vadd (δ : Λ) (S : E.Sub) (Y T Z) : mapLength S (δ +ᵥ Y) T (δ +ᵥ Z) = mapLength S Y T Z := by
  simp only [mapLength, ← Lat.vadd_sup, ← Sub.vadd_cut, Lat.relVal_vadd]

@[simp] theorem mapsInto_vadd : MapsInto S (δ +ᵥ Y) T (δ +ᵥ Z) ↔ MapsInto S Y T Z := by
  simp only [← mapLength_eq_zero_iff, mapLength_vadd]

@[gcongr] theorem mapLength_mono (hS : S ≤ S') (hY : Y ≤ Y') (hT : T' ≤ T) (hZ : Z' ≤ Z) :
    mapLength S Y T Z ≤ mapLength S' Y' T' Z' := by
  obtain ⟨Δ, y, z, y', z'⟩ := Lat.exists_boundedBy₄ Y Z Y' Z'
  rw [mapLength_eq_window y z, mapLength_eq_window y' z']
  exact relVal_mono (inf_le_inf (Sub.window_mono hS Δ) hY) (sup_le_sup (Sub.window_mono hT Δ) hZ)

theorem MapsInto.mono (h : MapsInto S' Y' T' Z') (hS : S ≤ S') (hY : Y ≤ Y') (hT : T' ≤ T) (hZ : Z' ≤ Z) :
    MapsInto S Y T Z :=
  mapLength_nonpos_iff.1 ((mapLength_mono hS hY hT hZ).trans (mapLength_nonpos_iff.2 h))

theorem mapsInto_of_lat_le (h : Y ≤ Z) (S T : E.Sub) : MapsInto S Y T Z :=
  (S.cut_of_le h).trans_le (T.le_cut ..)

theorem mapsInto_of_le (h : S ≤ T) (Y Z : E.Lat) : MapsInto S Y T Z := Sub.cut_mono h le_sup_left le_rfl

theorem mapLength_le_add (S T : E.Sub) (Y Z Y' Z' : E.Lat) :
    mapLength S Y T Z ≤ mapLength S Y' T Z' + relVal Y Y' + relVal Z' Z := by
  obtain ⟨Δ, y, z, y', z'⟩ := Lat.exists_boundedBy₄ Y Z Y' Z'
  rw [mapLength_eq z.2 y.3 z.3, mapLength_eq z'.2 y'.3 z'.3]
  generalize -Δ +ᵥ E.o = A, Δ +ᵥ E.o = B
  linarith [relVal_triangle (S.cut Y A) (S.cut Y' A) (T.cut B Z), relVal_triangle (S.cut Y' A) (T.cut B Z') (T.cut B Z),
    S.relVal_cut_cut_le Y A Y' A, T.relVal_cut_cut_le B Z' B Z, relVal_eq_zero_iff.2 (le_refl A),
    relVal_eq_zero_iff.2 (le_refl B)]

theorem mapLength_le (hδ : 0 ≤ δ) (h : Y ≤ δ +ᵥ Z) (S T : E.Sub) : mapLength S Y T Z ≤ size δ * relVal S T :=
  (relVal_mono le_rfl (Sub.cut_mono le_rfl le_sup_left le_rfl)).trans (Sub.relVal_cut_le hδ h S T)

@[fun_prop] theorem _root_.Continuous.mapLength {α : Type*} [TopologicalSpace α] {S T : α → E.Sub} {Y Z : α → E.Lat}
    (hS : Continuous S) (hY : Continuous Y) (hT : Continuous T) (hZ : Continuous Z) :
    Continuous fun a => mapLength (S a) (Y a) (T a) (Z a) :=
  continuous_relVal.comp₂ (hS.subCut hY hZ) (hT.subCut (hY.sup hZ) hZ)

theorem mapLength_sub_le_left (h : Y ≤ Y') (S T : E.Sub) (Z : E.Lat) :
    mapLength S Y' T Z - mapLength S Y T Z ≤ Y'.vol S - Y'.vol (S ⊓ T) - (Y.vol S - Y.vol (S ⊓ T)) := by
  obtain ⟨Δ, y, z, y', -⟩ := Lat.exists_boundedBy₄ Y Z Y' Z
  simp only [mapLength_eq_window y z, mapLength_eq_window y' z, Lat.vol_eq_window y, Lat.vol_eq_window y', relVal]
  have l := Sub.window_mono (inf_le_left : S ⊓ T ≤ S) Δ
  have r := Sub.window_mono (inf_le_right : S ⊓ T ≤ T) Δ
  generalize S.window Δ = A, T.window Δ = B, (S ⊓ T).window Δ = K at *
  have h₁ : A ⊓ Y ⊓ (B ⊔ Z) ⊔ K ⊓ Y' ≤ A ⊓ Y' ⊓ (B ⊔ Z) := by order
  have h₂ : A ⊓ Y ⊓ (B ⊔ Z) ⊓ (K ⊓ Y') ≤ K ⊓ Y := by order
  linarith [val_mono h₁, val_mono h₂, val_sup_add_val_inf (A ⊓ Y ⊓ (B ⊔ Z)) (K ⊓ Y')]

theorem mapLength_sub_le_right (h : Z' ≤ Z) (S T : E.Sub) (Y : E.Lat) :
    mapLength S Y T Z' - mapLength S Y T Z ≤ Z.vol (S ⊔ T) - Z.vol T - (Z'.vol (S ⊔ T) - Z'.vol T) := by
  obtain ⟨Δ, y, z, z', -⟩ := Lat.exists_boundedBy₄ Y Z Z' Z
  simp only [mapLength_eq_window y z, mapLength_eq_window y z', Lat.vol_eq_window z, Lat.vol_eq_window z',
    relVal_eq_val_sup_sub]
  have l := Sub.window_mono (le_sup_left : S ≤ S ⊔ T) Δ
  have r := Sub.window_mono (le_sup_right : T ≤ S ⊔ T) Δ
  generalize S.window Δ = A, T.window Δ = B, (S ⊔ T).window Δ = K at *
  have h₁ : K ⊔ Z ≤ A ⊓ Y ⊔ (B ⊔ Z) ⊔ (K ⊔ Z') := by order
  have h₂ : A ⊓ Y ⊔ (B ⊔ Z') ≤ (A ⊓ Y ⊔ (B ⊔ Z)) ⊓ (K ⊔ Z') := by order
  linarith [val_mono h₁, val_mono h₂, val_sup_add_val_inf (A ⊓ Y ⊔ (B ⊔ Z)) (K ⊔ Z'), val_sup_add_val_inf K Z,
    val_sup_add_val_inf K Z', val_sup_add_val_inf B Z, val_sup_add_val_inf B Z']

theorem vol_add_vol_le_mapLength (hY : Y ≤ δ +ᵥ E.o) (hZ : -η +ᵥ E.o ≤ Z) (h : 0 ≤ δ + η) (S T : E.Sub) :
    Y.vol S + Z.vol T ≤ Y.vol (S ⊓ T) + Z.vol (S ⊔ T) + mapLength S Y T Z + contact (δ + η) S T := by
  have base := mapLength_o h S T
  rw [← mapLength_vadd δ, vadd_vadd, show δ + -(δ + η) = -η by abel, lengthMod_eq, size_add, relVal] at base
  have h₁ := mapLength_sub_le_left hY S T (-η +ᵥ E.o)
  have h₂ := mapLength_sub_le_right hZ S T Y
  simp only [Lat.vadd_vol, Lat.o_vol, size_neg] at h₁ h₂
  linear_combination h₁ + h₂ - base + size η * val_sup_add_val_inf S T

namespace Bundle.Lat

@[simp] theorem o_deg : E.o.deg = Sub.deg := by ext; simp [deg]

@[simp] theorem deg_bot (Y : E.Lat) : Y.deg ⊥ = 0 := by simp [deg]

theorem deg_top (Y : E.Lat) : Y.deg ⊤ = (⊤ : E.Sub).deg + val Y := by simp [deg]

@[simp] theorem vadd_deg (δ : Λ) (Y : E.Lat) (S : E.Sub) : (δ +ᵥ Y).deg S = Y.deg S + size δ * val S := by
  simp [deg, add_assoc]

@[gcongr] theorem deg_mono (h : Y ≤ Z) (S : E.Sub) : Y.deg S ≤ Z.deg S := add_le_add le_rfl (vol_mono h S)

theorem deg_add_deg_le_mapLength (Y Z : E.Lat) (hS : S.FinDeg) (hT : T.FinDeg) :
    Y.deg S + Z.deg T ≤ Y.deg (S ⊓ T) + Z.deg (S ⊔ T) + mapLength S Y T Z := by
  obtain ⟨δ, y⟩ := Y.exists_boundedBy
  obtain ⟨η, z⟩ := Z.exists_boundedBy
  have h := add_nonneg y.1 z.1
  simp only [deg]
  linarith [vol_add_vol_le_mapLength y.3 z.2 h S T, liouville hS hT h]

theorem _root_.FontaineMazurTheory.MapsInto.deg_add_deg_le (h : MapsInto S Y T Z) (hS : S.FinDeg) (hT : T.FinDeg) :
    Y.deg S + Z.deg T ≤ Y.deg (S ⊓ T) + Z.deg (S ⊔ T) := by
  simpa only [mapLength_eq_zero_iff.2 h, add_zero] using deg_add_deg_le_mapLength Y Z hS hT

theorem deg_supermodular (Y : E.Lat) (hS : S.FinDeg) (hT : T.FinDeg) :
    Y.deg S + Y.deg T ≤ Y.deg (S ⊔ T) + Y.deg (S ⊓ T) :=
  ((mapsInto_of_lat_le le_rfl S T).deg_add_deg_le hS hT).trans (add_comm ..).le

theorem deg_add_deg_le (Y Z : E.Lat) (hS : S.FinDeg) (hT : T.FinDeg) :
    Y.deg S + Z.deg T ≤ (Y ⊔ Z).deg (S ⊔ T) + (Y ⊓ Z).deg (S ⊓ T) := by
  have := (mapsInto_of_lat_le (le_sup_left : Y ≤ Y ⊔ Z) S T).deg_add_deg_le hS hT
  simp only [deg] at this ⊢
  linarith [vol_sub_vol_mono (le_sup_right : Z ≤ Y ⊔ Z) (inf_le_right : S ⊓ T ≤ T), vol_add_vol_le Y Z (S ⊓ T)]

theorem isClosed_le_deg (Y : E.Lat) (a : ℝ) : IsClosed {S : E.Sub | S.FinDeg ∧ a ≤ Y.deg S} := by
  refine IsSeqClosed.isClosed fun u S hu lim => ?_
  have k (b : ℝ) (lt : b < a - Y.vol S) : S.DegGE b :=
    (E.isClosed_degGE b).mem_of_tendsto lim <|
      (((tendsto_const_nhds.latVol lim).const_sub a).eventually_const_lt lt).mono fun n h =>
        ⟨(hu n).1, h.le.trans (sub_le_iff_le_add.2 (hu n).2)⟩
  exact ⟨(k _ (sub_one_lt _)).1, sub_le_iff_le_add.1 (le_of_forall_lt_imp_le_of_dense fun b lt => (k b lt).2)⟩

theorem exists_deg_le (Y : E.Lat) : ∃ C, ∀ S : E.Sub, S.FinDeg → Y.deg S ≤ C := by
  obtain ⟨C, h⟩ := E.exists_deg_le
  exact ⟨C + relVal Y E.o, fun S hS => add_le_add (h S hS) (by simpa using vol_sub_vol_le Y E.o S)⟩

end Bundle.Lat

theorem exists_contact_le (S T : E.Sub) (pos : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ δ : Λ, 0 ≤ δ → contact δ S T ≤ C + ε * size δ := by
  obtain ⟨C, h⟩ := E.exists_deg_le
  obtain ⟨S', hS, dS⟩ := E.dense_finDeg.exists_dist_lt S (half_pos pos)
  obtain ⟨T', hT, dT⟩ := E.dense_finDeg.exists_dist_lt T (half_pos pos)
  refine ⟨2 * C - S'.deg - T'.deg, by linarith [h _ hS, h _ hT], fun δ hδ => ?_⟩
  linarith [liouville hS hT hδ, h _ (Sub.FinDeg.sup hS hT), h _ (Sub.FinDeg.inf hS hT),
    le_of_abs_le (abs_contact_sub_le hδ S T S' T'), mul_le_mul_of_nonneg_left (add_lt_add dS dT).le (size_nonneg hδ)]

theorem tendsto_contact_div {l : Filter ι} {d : ι → Λ} (nonneg : ∀ᶠ i in l, 0 ≤ d i)
    (h : Tendsto (fun i => size (d i)) l atTop) (S T : E.Sub) :
    Tendsto (fun i => contact (d i) S T / size (d i)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a lt => nonneg.mono fun i hi =>
    lt.trans_le (div_nonneg (contact_nonneg hi S T) (size_nonneg hi)), fun ε pos => ?_⟩
  obtain ⟨C, -, hC⟩ := exists_contact_le S T (half_pos pos)
  filter_upwards [nonneg, h.eventually_gt_atTop 0, (h.const_mul_atTop (half_pos pos)).eventually_gt_atTop C]
    with i hi p lt
  rw [div_lt_iff₀ p]; linarith [hC _ hi]

theorem tendsto_lengthMod_div {l : Filter ι} {d : ι → Λ} (nonneg : ∀ᶠ i in l, 0 ≤ d i)
    (h : Tendsto (fun i => size (d i)) l atTop) (S T : E.Sub) :
    Tendsto (fun i => lengthMod (d i) S T / size (d i)) l (𝓝 (relVal S T)) := by
  have := (tendsto_contact_div nonneg h S T).const_sub (relVal S T)
  rw [sub_zero] at this
  refine this.congr' ((h.eventually_gt_atTop 0).mono fun i p => ?_)
  simp only [lengthMod_eq]; field_simp

theorem le_of_forall_red_le (h : ∀ δ : Λ, 0 ≤ δ → S.red δ ≤ T.red δ) : S ≤ T := by
  choose d nonneg eq using fun n : ℕ => exists_size_eq Λ n.cast_nonneg
  have := tendsto_lengthMod_div (l := atTop) (.of_forall nonneg)
    (by simpa only [eq] using tendsto_natCast_atTop_atTop) S T
  simp only [lengthMod_eq_zero_iff.2 (h _ (nonneg _)), zero_div, tendsto_const_nhds_iff] at this
  exact relVal_eq_zero_iff.1 this.symm

variable [E.IsNeutral]

theorem contact_le_of_degGE (h : 0 ≤ δ) (hS : S.DegGE a) (hT : T.DegGE b) : contact δ S T ≤ -(a + b) := by
  linarith [liouville hS.1 hT.1 h, hS.2, hT.2, IsNeutral.deg_nonpos (hS.1.sup hT.1),
    IsNeutral.deg_nonpos (hS.1.inf hT.1)]

theorem contact_eq_zero_of_degGE (h : 0 ≤ δ) (hS : S.DegGE 0) (hT : T.DegGE 0) : contact δ S T = 0 :=
  le_antisymm (by simpa using contact_le_of_degGE h hS hT) (contact_nonneg h S T)

theorem lengthMod_eq_of_degGE (h : 0 ≤ δ) (hS : S.DegGE 0) (hT : T.DegGE 0) :
    lengthMod δ S T = size δ * relVal S T := by
  rw [lengthMod_eq, contact_eq_zero_of_degGE h hS hT, sub_zero]

theorem relVal_red_finsetSup_le {V : ι → E.Sub} {h : ι → ℝ} (hδ : 0 ≤ δ) (hV : ∀ i ∈ s, (V i).DegGE (-h i))
    (hY : -δ +ᵥ E.o ≤ Y) : relVal ((s.sup V).red δ) Y ≤ ∑ i ∈ s, (relVal ((V i).red δ) Y + h i) := by
  suffices k : (s.sup V).DegGE (relVal ((s.sup V).red δ) Y - ∑ i ∈ s, (relVal ((V i).red δ) Y + h i)) by
    linarith [k.2, IsNeutral.deg_nonpos k.1]
  induction s using Finset.cons_induction with
  | empty => exact ⟨.bot, by simpa [relVal_nonpos_iff]⟩
  | cons i s hi ih =>
    obtain ⟨f, le⟩ := ih fun j hj => hV j (by simp [hj])
    obtain ⟨f', le'⟩ := hV i (by simp)
    rw [Finset.sup_cons, Finset.sum_cons]
    refine ⟨f'.sup f, ?_⟩
    linarith [liouville f' f hδ, IsNeutral.deg_nonpos (f'.inf f), relVal_red_sup_le hδ (V i) (s.sup V) Y]

theorem relVal_red_finsetInf_le {V : ι → E.Sub} {h : ι → ℝ} (hδ : 0 ≤ δ) (hV : ∀ i ∈ s, (V i).DegGE (-h i))
    (hY : Y ≤ E.o) : relVal Y ((s.inf V).red δ) ≤ ∑ i ∈ s, (relVal Y ((V i).red δ) + h i) := by
  suffices k : (s.inf V).DegGE (relVal Y ((s.inf V).red δ) - ∑ i ∈ s, (relVal Y ((V i).red δ) + h i)) by
    linarith [k.2, IsNeutral.deg_nonpos k.1]
  induction s using Finset.cons_induction with
  | empty => exact ⟨.top, by simpa [relVal_nonpos_iff, Sub.red_top hδ]⟩
  | cons i s hi ih =>
    obtain ⟨f, le⟩ := ih fun j hj => hV j (by simp [hj])
    obtain ⟨f', le'⟩ := hV i (by simp)
    rw [Finset.inf_cons, Finset.sum_cons]
    refine ⟨f'.inf f, ?_⟩
    linarith [liouville f' f hδ, IsNeutral.deg_nonpos (f'.sup f), relVal_red_inf_le hδ Y (V i) (s.inf V)]

end FontaineMazurTheory
