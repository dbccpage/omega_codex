import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.InducedLattices

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

variable {Λ : DepthSpace}

structure Subquotient (A E : Bundle Λ) where
  ratio : ℝ
  shift : ℝ
  ratio_pos : 0 < ratio
  sub : LatticeHom A.Sub E.Sub
  res : E.Sub → A.Sub
  lat : E.Lat → A.Lat
  sub_res : ∀ S, sub (res S) = S ⊓ sub ⊤ ⊔ sub ⊥
  val_sub : ∀ X, val (sub X) = val (sub ⊥) + ratio * val X
  finDeg_sub : ∀ {X}, (sub X).FinDeg ↔ X.FinDeg
  deg_sub : ∀ {X}, X.FinDeg → (sub X).deg = (sub ⊥).deg + ratio * (X.deg + shift * val X)
  lat_surjective : Function.Surjective lat
  lat_o : lat E.o = A.o
  lat_vadd : ∀ (δ : Λ) Y, lat (δ +ᵥ Y) = δ +ᵥ lat Y
  lat_cut : ∀ (X : A.Sub) Y Z, lat ((sub X).cut Y Z) = X.cut (lat Y) (lat Z)
  relVal_lat : ∀ Y Z, ratio * relVal (lat Y) (lat Z) = relVal ((sub ⊤).cut Y Z) ((sub ⊥).cut (Y ⊔ Z) Z)

namespace Subquotient

attribute [simp] finDeg_sub lat_o lat_vadd

variable {A B E : Bundle Λ} (e : Subquotient A E) {δ : Λ} {a : ℝ} {X X' : A.Sub} {S T : E.Sub}

theorem relVal_sub (X X' : A.Sub) : relVal (e.sub X) (e.sub X') = e.ratio * relVal X X' := by
  rw [relVal, relVal, ← map_inf, e.val_sub X, e.val_sub (X ⊓ X')]; ring

theorem dist_sub (X X' : A.Sub) : dist (e.sub X) (e.sub X') = e.ratio * dist X X' := by
  simp only [dist_eq_relVal_add_relVal, relVal_sub, mul_add]

@[simp] theorem sub_le_sub : e.sub X ≤ e.sub X' ↔ X ≤ X' := by
  rw [← relVal_eq_zero_iff, relVal_sub, mul_eq_zero_iff_left e.ratio_pos.ne', relVal_eq_zero_iff]

theorem bot_le_sub (X : A.Sub) : e.sub ⊥ ≤ e.sub X := e.sub_le_sub.2 bot_le

theorem sub_le_top (X : A.Sub) : e.sub X ≤ e.sub ⊤ := e.sub_le_sub.2 le_top

theorem sub_injective : Function.Injective e.sub := fun _ _ h => (e.sub_le_sub.1 h.le).antisymm (e.sub_le_sub.1 h.ge)

@[fun_prop] theorem continuous_sub : Continuous e.sub :=
  (Induced.isUniformInducing_of_dist e.ratio_pos e.dist_sub).uniformContinuous.continuous

theorem dim_eq : A.dim = (val (e.sub ⊤) - val (e.sub ⊥)) / e.ratio := by
  rw [e.val_sub ⊤]; simp [e.ratio_pos.ne']

theorem sub_res_of_mem (h : e.sub ⊥ ≤ S) (h' : S ≤ e.sub ⊤) : e.sub (e.res S) = S := by
  rw [e.sub_res, inf_of_le_left h', sup_of_le_left h]

@[simp] theorem res_sub (X : A.Sub) : e.res (e.sub X) = X :=
  e.sub_injective (e.sub_res_of_mem (e.bot_le_sub X) (e.sub_le_top X))

theorem exists_sub_eq (h : e.sub X' ≤ S) (h' : S ≤ e.sub X) : ∃ U, e.sub U = S :=
  ⟨_, e.sub_res_of_mem ((e.bot_le_sub _).trans h) (h'.trans (e.sub_le_top _))⟩

theorem res_mono : Monotone e.res := fun S T h => by
  rw [← e.sub_le_sub, e.sub_res, e.sub_res]; gcongr

@[simp] theorem res_top : e.res ⊤ = ⊤ := e.sub_injective (by simp [sub_res])

@[simp] theorem res_bot : e.res ⊥ = ⊥ := e.sub_injective (by simp [sub_res])

theorem res_sup (h : S ≤ e.sub ⊤) (T : E.Sub) : e.res (S ⊔ T) = e.res S ⊔ e.res T := e.sub_injective <| by
  simp only [map_sup, sub_res, sup_inf_assoc_of_le _ h, inf_of_le_left h, ← sup_sup_distrib_right]

theorem res_inf (h : e.sub ⊥ ≤ S) (T : E.Sub) : e.res (S ⊓ T) = e.res S ⊓ e.res T := e.sub_injective <| by
  have le := le_inf h (e.bot_le_sub ⊤)
  simp only [map_inf, sub_res]
  rw [sup_of_le_left le, ← inf_sup_assoc_of_le _ le, inf_inf_distrib_right]

theorem relVal_res_le (S T : E.Sub) : e.ratio * relVal (e.res S) (e.res T) ≤ relVal S T := by
  rw [← relVal_sub, sub_res, sub_res]
  exact (relVal_sup_sup_le ..).trans ((relVal_inf_eq_of_le inf_le_right _).trans_le (relVal_mono inf_le_left le_rfl))

theorem finDeg_res (h : S.FinDeg) : (e.res S).FinDeg := by
  rw [← e.finDeg_sub, sub_res]; exact (h.inf (by simp)).sup (by simp)

theorem degGE_iff : X.DegGE a ↔ (e.sub X).DegGE ((e.sub ⊥).deg + e.ratio * (a + e.shift * val X)) :=
  ⟨fun h => ⟨e.finDeg_sub.2 h.1, by rw [e.deg_sub h.1]; simpa [e.ratio_pos] using h.2⟩, fun ⟨h, le⟩ =>
    ⟨e.finDeg_sub.1 h, by rw [e.deg_sub (e.finDeg_sub.1 h)] at le; simpa [e.ratio_pos] using le⟩⟩

theorem induced : Induced (e.sub ⊥) (e.sub ⊤) e.ratio e.lat :=
  ⟨e.bot_le_sub ⊤, e.ratio_pos, e.lat_surjective, e.relVal_lat⟩

theorem lat_mono : Monotone e.lat := e.induced.mono

theorem lat_red (δ : Λ) (X : A.Sub) : e.lat ((e.sub X).red δ) = X.red δ := by simp [Bundle.Sub.red, lat_cut]

theorem relVal_lat_of_window {Y₀ Z₀ Y Z : E.Lat} (h : Z₀ ≤ Y₀)
    (hY : Y ∈ Set.Icc ((e.sub ⊥).cut Y₀ Z₀) ((e.sub ⊤).cut Y₀ Z₀))
    (hZ : Z ∈ Set.Icc ((e.sub ⊥).cut Y₀ Z₀) ((e.sub ⊤).cut Y₀ Z₀)) :
    e.ratio * relVal (e.lat Y) (e.lat Z) = relVal Y Z := e.induced.relVal_of_mem h hY hZ

theorem exists_lat_window {Y₀ Z₀ : E.Lat} (_ : Z₀ ≤ Y₀) {Y : A.Lat} (hY : Y ∈ Set.Icc (e.lat Z₀) (e.lat Y₀)) :
    ∃ Y' ∈ Set.Icc ((e.sub ⊥).cut Y₀ Z₀) ((e.sub ⊤).cut Y₀ Z₀), e.lat Y' = Y := e.induced.exists_window hY

theorem mapLength_sub (X X' : A.Sub) (Y Z : E.Lat) :
    mapLength (e.sub X) Y (e.sub X') Z = e.ratio * mapLength X (e.lat Y) X' (e.lat Z) := by
  rw [mapLength_eq le_rfl (e.lat_mono (le_sup_left : Y ≤ Y ⊔ Z)) (e.lat_mono le_sup_right), ← lat_cut, ← lat_cut,
    e.induced.relVal_cut (e.sub_le_top _) (e.bot_le_sub _) le_sup_left le_sup_right, mapLength]

theorem lengthMod_sub (h : 0 ≤ δ) (X X' : A.Sub) :
    lengthMod δ (e.sub X) (e.sub X') = e.ratio * lengthMod δ X X' := by
  simp only [← mapLength_o h, mapLength_sub, lat_vadd, lat_o]

theorem contact_sub (h : 0 ≤ δ) (X X' : A.Sub) :
    contact δ (e.sub X) (e.sub X') = e.ratio * contact δ X X' := by
  rw [contact, contact, e.lengthMod_sub h, relVal_sub]; ring

theorem red_le_red (h : 0 ≤ δ) : (e.sub X).red δ ≤ (e.sub X').red δ ↔ X.red δ ≤ X'.red δ := by
  simp only [← lengthMod_eq_zero_iff, e.lengthMod_sub h, mul_eq_zero_iff_left e.ratio_pos.ne']

theorem vol_sub (Y : E.Lat) (X : A.Sub) : Y.vol (e.sub X) = Y.vol (e.sub ⊥) + e.ratio * (e.lat Y).vol X := by
  have := Induced.eq_o_of_forall_le (fun Y => Y.vol (e.sub X) - Y.vol (e.sub ⊥) - e.ratio * (e.lat Y).vol X)
    (fun Y Z le => by
      have := e.induced.val_cut (e.bot_le_sub X) (e.sub_le_top X) le
      rw [lat_cut, ← Bundle.Lat.vol_sub_vol (e.lat_mono le)] at this
      linarith [Bundle.Lat.vol_sub_vol le (e.sub X), Bundle.Lat.vol_sub_vol le (e.sub ⊥)]) Y
  simp only [lat_o, Bundle.Lat.o_vol] at this
  linarith

theorem val_lat (Y : E.Lat) : e.ratio * val (e.lat Y) = Y.vol (e.sub ⊤) - Y.vol (e.sub ⊥) := by
  rw [e.vol_sub Y ⊤]; simp

theorem lat_deg_sub (Y : E.Lat) (h : X.FinDeg) :
    Y.deg (e.sub X) = Y.deg (e.sub ⊥) + e.ratio * ((e.lat Y).deg X + e.shift * val X) := by
  simp only [Bundle.Lat.deg]; rw [e.deg_sub h, e.vol_sub Y X]; ring

private theorem gap (Y : E.Lat) (a : ℝ) (h : X.FinDeg) (h' : X'.FinDeg) :
    Y.deg (e.sub X) - Y.deg (e.sub X') - (a + e.shift) * (val (e.sub X) - val (e.sub X')) =
      e.ratio * ((e.lat Y).deg X - (e.lat Y).deg X' - a * (val X - val X')) := by
  rw [e.lat_deg_sub Y h, e.lat_deg_sub Y h', e.val_sub X, e.val_sub X']; ring

theorem lat_slopesLE_iff {Y : E.Lat} :
    SlopesLE (e.lat Y).deg X' X a ↔ SlopesLE Y.deg (e.sub X') (e.sub X) (a + e.shift) := by
  constructor <;> rintro ⟨le, h', h, bound⟩ <;>
    refine ⟨by simpa using le, by simpa using h', by simpa using h, fun {U} hU h₁ h₂ => ?_⟩
  · obtain ⟨U, rfl⟩ := e.exists_sub_eq h₁ h₂
    simp only [finDeg_sub, sub_le_sub] at hU h₁ h₂
    nlinarith [bound hU h₁ h₂, e.gap Y a hU h', e.ratio_pos]
  · nlinarith [bound (e.finDeg_sub.2 hU) (by simpa) (by simpa), e.gap Y a hU (e.finDeg_sub.1 h'), e.ratio_pos]

theorem lat_slopesGE_iff {Y : E.Lat} :
    SlopesGE (e.lat Y).deg X' X a ↔ SlopesGE Y.deg (e.sub X') (e.sub X) (a + e.shift) := by
  constructor <;> rintro ⟨le, h', h, bound⟩ <;>
    refine ⟨by simpa using le, by simpa using h', by simpa using h, fun {U} hU h₁ h₂ => ?_⟩
  · obtain ⟨U, rfl⟩ := e.exists_sub_eq h₁ h₂
    simp only [finDeg_sub, sub_le_sub] at hU h₁ h₂
    nlinarith [bound hU h₁ h₂, e.gap Y a h hU, e.ratio_pos]
  · nlinarith [bound (e.finDeg_sub.2 hU) (by simpa) (by simpa), e.gap Y a (e.finDeg_sub.1 h) hU, e.ratio_pos]

theorem slopesLE_iff :
    SlopesLE Bundle.Sub.deg X' X a ↔ SlopesLE Bundle.Sub.deg (e.sub X') (e.sub X) (a + e.shift) := by
  simpa using e.lat_slopesLE_iff (Y := E.o)

theorem slopesGE_iff :
    SlopesGE Bundle.Sub.deg X' X a ↔ SlopesGE Bundle.Sub.deg (e.sub X') (e.sub X) (a + e.shift) := by
  simpa using e.lat_slopesGE_iff (Y := E.o)

theorem isNeutral (le : SlopesLE Bundle.Sub.deg (e.sub ⊥) (e.sub ⊤) e.shift)
    (ge : e.shift * (val (e.sub ⊤) - val (e.sub ⊥)) ≤ (e.sub ⊤).deg - (e.sub ⊥).deg) : A.IsNeutral := by
  rw [← zero_add e.shift, ← slopesLE_iff] at le
  have nonpos {X : A.Sub} (h : X.FinDeg) : X.deg ≤ 0 := by simpa using le.bound h bot_le le_top
  rw [e.deg_sub .top, e.val_sub ⊤] at ge
  exact ⟨(nonpos .top).antisymm (by nlinarith [e.ratio_pos]), nonpos⟩

theorem isNeutral_of_degGE [E.IsNeutral] (h : e.shift = 0) (bot : (e.sub ⊥).DegGE 0)
    (top : (e.sub ⊤).DegGE 0) : A.IsNeutral := by
  refine e.isNeutral ⟨e.bot_le_sub _, bot.1, top.1, fun hX _ _ => ?_⟩ ?_ <;> rw [h]
  · linarith [bot.2, Bundle.IsNeutral.deg_nonpos hX]
  · linarith [top.2, Bundle.IsNeutral.deg_nonpos bot.1]

@[simps] def refl (E : Bundle Λ) : Subquotient E E where
  ratio := 1
  shift := 0
  ratio_pos := one_pos
  sub := .id _
  res S := S
  lat Y := Y
  sub_res := by simp
  val_sub := by simp
  finDeg_sub := .rfl
  deg_sub := by simp
  lat_surjective := Function.surjective_id
  lat_o := rfl
  lat_vadd _ _ := rfl
  lat_cut _ _ _ := rfl
  relVal_lat := by simp [relVal_sup_eq_of_le]

@[simps] def trans (f : Subquotient B A) (e : Subquotient A E) : Subquotient B E where
  ratio := f.ratio * e.ratio
  shift := f.shift + e.shift
  ratio_pos := mul_pos f.ratio_pos e.ratio_pos
  sub := e.sub.comp f.sub
  res S := f.res (e.res S)
  lat Y := f.lat (e.lat Y)
  sub_res S := by
    simp only [LatticeHom.comp_apply, sub_res, map_sup, map_inf]
    rw [inf_comm, ← inf_sup_assoc_of_le _ (e.bot_le_sub _), sup_assoc, sup_of_le_right (e.bot_le_sub _), inf_comm,
      inf_assoc, inf_of_le_right (e.sub_le_top _)]
  val_sub X := by
    simp only [LatticeHom.comp_apply]; rw [e.val_sub (f.sub X), e.val_sub (f.sub ⊥), f.val_sub X]; ring
  finDeg_sub := by simp
  deg_sub {X} h := by
    simp only [LatticeHom.comp_apply]
    rw [e.deg_sub (f.finDeg_sub.2 h), e.deg_sub (f.finDeg_sub.2 .bot), f.deg_sub h, f.val_sub X]; ring
  lat_surjective := f.lat_surjective.comp e.lat_surjective
  lat_o := by simp
  lat_vadd := by simp
  lat_cut := by simp [lat_cut]
  relVal_lat Y Z := by
    rw [mul_comm f.ratio, mul_assoc, f.induced.relVal_eq, ← mapLength_sub]; rfl

end Subquotient

end FontaineMazurTheory
