import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {δ η : Λ}

@[ext] structure Red (E : Bundle Λ) {δ : Λ} (_ : 0 < δ) where
  lat : E.Lat
  ge : -δ +ᵥ E.o ≤ lat
  le : lat ≤ E.o

namespace Red

variable {h : 0 < δ}

theorem lat_injective : Function.Injective (lat : E.Red h → E.Lat) := fun _ _ => Red.ext

@[reducible] def lattice : Lattice (E.Red h) where
  le A B := A.lat ≤ B.lat
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ a b := Red.ext (le_antisymm a b)
  sup A B := ⟨A.lat ⊔ B.lat, le_sup_of_le_left A.ge, sup_le A.le B.le⟩
  inf A B := ⟨A.lat ⊓ B.lat, le_inf A.ge B.ge, inf_le_of_left_le A.le⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

section

attribute [local instance] lattice

@[reducible] def boundedOrder : BoundedOrder (E.Red h) where
  top := ⟨E.o, Lat.neg_vadd_le h.le _, le_rfl⟩
  bot := ⟨-δ +ᵥ E.o, le_rfl, Lat.neg_vadd_le h.le _⟩
  le_top A := A.le
  bot_le A := A.ge

@[reducible] def metricSpace : MetricSpace (E.Red h) where
  dist A B := dist A.lat B.lat / size δ
  dist_self _ := by simp
  dist_comm _ _ := by rw [dist_comm]
  dist_triangle _ _ _ := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (dist_triangle ..) (size_pos h).le
  eq_of_dist_eq_zero e := Red.ext (by simpa [(size_pos h).ne'] using e)

@[reducible] def metricLattice : MetricLattice (E.Red h) where
  toMetricSpace := metricSpace
  val A := E.dim + val A.lat / size δ
  val_sup_add_val_inf A B := by
    change E.dim + val (A.lat ⊔ B.lat) / _ + (E.dim + val (A.lat ⊓ B.lat) / _) = _
    linear_combination val_sup_add_val_inf A.lat B.lat / size δ
  val_strictMono A B lt := by
    have := div_lt_div_of_pos_right (val_strictMono (lt_of_le_not_ge lt.1 lt.2 : A.lat < B.lat)) (size_pos h)
    dsimp only; linarith
  dist_eq A B := by
    change dist A.lat B.lat / _ = E.dim + val (A.lat ⊔ B.lat) / _ - (E.dim + val (A.lat ⊓ B.lat) / _)
    rw [MetricLattice.dist_eq]; ring

attribute [local instance] boundedOrder metricLattice

private theorem isUniformEmbedding : IsUniformEmbedding (lat : E.Red h → E.Lat) := by
  have pos := size_pos h
  have eq (A B : E.Red h) : dist A B = dist A.lat B.lat / size δ := rfl
  refine Metric.isUniformEmbedding_iff'.2 ⟨fun ε hε => ⟨ε / size δ, by positivity, fun {A B} lt => ?_⟩,
    fun ε hε => ⟨ε * size δ, by positivity, fun {A B} lt => ?_⟩⟩
  · rwa [eq, div_lt_div_iff_of_pos_right pos] at lt
  · rwa [eq, div_lt_iff₀ pos]

private theorem completeSpace : CompleteSpace (E.Red h) := by
  refine isUniformEmbedding.isUniformInducing.completeSpace ?_
  convert Lat.isComplete_Icc (-δ +ᵥ E.o) E.o
  exact Set.ext fun Y => ⟨by rintro ⟨A, rfl⟩; exact ⟨A.ge, A.le⟩, fun hY => ⟨⟨Y, hY.1, hY.2⟩, rfl⟩⟩

instance : CompleteMetricLattice (E.Red h) :=
  .ofBounded (c := completeSpace) _ <| by
    change E.dim + val (-δ +ᵥ E.o) / size δ = 0
    have := (size_pos h).ne'
    simp only [Lat.val_vadd, val_o, size_neg]; field_simp; ring

end

variable (A B : E.Red h)

theorem le_def {A B : E.Red h} : A ≤ B ↔ A.lat ≤ B.lat := .rfl

@[gcongr] theorem lat_mono {A B : E.Red h} (le : A ≤ B) : A.lat ≤ B.lat := le

@[simp] theorem lat_sup : (A ⊔ B).lat = A.lat ⊔ B.lat := rfl

@[simp] theorem lat_inf : (A ⊓ B).lat = A.lat ⊓ B.lat := rfl

@[simp] theorem lat_top : (⊤ : E.Red h).lat = E.o := rfl

@[simp] theorem lat_bot : (⊥ : E.Red h).lat = -δ +ᵥ E.o := rfl

theorem boundedBy : A.lat.BoundedBy δ := ⟨h.le, A.ge, A.le.trans (Lat.le_vadd h.le _)⟩

theorem val_eq : val A = E.dim + val A.lat / size δ := rfl

theorem val_lat : val A.lat = size δ * (val A - E.dim) := by
  have := (size_pos h).ne'
  rw [val_eq]; field_simp; ring

theorem dist_eq : dist A B = dist A.lat B.lat / size δ := rfl

theorem relVal_eq : relVal A B = relVal A.lat B.lat / size δ := by simp only [relVal, val_eq, lat_inf]; ring

theorem dist_lat : dist A.lat B.lat = size δ * dist A B := by rw [dist_eq, mul_div_cancel₀ _ (size_pos h).ne']

theorem relVal_lat : relVal A.lat B.lat = size δ * relVal A B := by
  rw [relVal_eq, mul_div_cancel₀ _ (size_pos h).ne']

@[simp] theorem val_top : val (⊤ : E.Red h) = E.dim := by simp [val_eq]

@[simp] theorem val_bot : val (⊥ : E.Red h) = 0 := CompleteMetricLattice.val_bot

@[simp] theorem mass_eq : CompleteMetricLattice.mass (E.Red h) = E.dim := val_top

theorem isUniformEmbedding_lat : IsUniformEmbedding (lat : E.Red h → E.Lat) := isUniformEmbedding

@[fun_prop] theorem continuous_lat : Continuous (lat : E.Red h → E.Lat) :=
  isUniformEmbedding_lat.uniformContinuous.continuous

theorem continuous_iff {α : Type*} [TopologicalSpace α] {f : α → E.Red h} :
    Continuous f ↔ Continuous fun a => (f a).lat := isUniformEmbedding_lat.isEmbedding.continuous_iff

theorem tendsto_iff {α : Type*} {l : Filter α} {f : α → E.Red h} {A : E.Red h} :
    Tendsto f l (𝓝 A) ↔ Tendsto (fun a => (f a).lat) l (𝓝 A.lat) :=
  isUniformEmbedding_lat.isEmbedding.tendsto_nhds_iff

theorem lat_iSup_le_iff {ι : Sort*} {f : ι → E.Red h} {Y : E.Lat} (ge : -δ +ᵥ E.o ≤ Y) :
    (⨆ i, f i).lat ≤ Y ↔ ∀ i, (f i).lat ≤ Y :=
  ⟨fun le i => (lat_mono (le_iSup f i)).trans le, fun le =>
    (lat_mono (iSup_le (a := ⟨Y ⊓ E.o, le_inf ge (Lat.neg_vadd_le h.le _), inf_le_right⟩) fun i =>
      le_def.2 (le_inf (le i) (f i).le))).trans inf_le_left⟩

theorem le_lat_iInf_iff {ι : Sort*} {f : ι → E.Red h} {Y : E.Lat} (le : Y ≤ E.o) :
    Y ≤ (⨅ i, f i).lat ↔ ∀ i, Y ≤ (f i).lat :=
  ⟨fun le i => le.trans (lat_mono (iInf_le f i)), fun ge => le_sup_left.trans
    (lat_mono (le_iInf (a := ⟨Y ⊔ (-δ +ᵥ E.o), le_sup_right, sup_le le (Lat.neg_vadd_le h.le _)⟩) fun i =>
      le_def.2 (sup_le (ge i) (f i).ge)))⟩

variable (h) in
@[simps] def ofLat (Y : E.Lat) : E.Red h :=
  ⟨Y ⊓ E.o ⊔ (-δ +ᵥ E.o), le_sup_right, sup_le inf_le_right (Lat.neg_vadd_le h.le _)⟩

@[gcongr] theorem ofLat_mono {Y Z : E.Lat} (le : Y ≤ Z) : ofLat h Y ≤ ofLat h Z :=
  le_def.2 (sup_le_sup_right (inf_le_inf_right _ le) _)

@[simp] theorem ofLat_lat_self : ofLat h A.lat = A := by ext; simp [A.le, A.ge]

@[fun_prop] theorem continuous_ofLat : Continuous (ofLat h : E.Lat → E.Red h) :=
  continuous_iff.2 (by simp only [ofLat_lat]; fun_prop)

theorem relVal_ofLat_le (Y Z : E.Lat) : relVal (ofLat h Y) (ofLat h Z) ≤ relVal Y Z / size δ := by
  rw [relVal_eq]
  refine div_le_div_of_nonneg_right ((relVal_sup_sup_le ..).trans ?_) (size_pos h).le
  rw [relVal_inf_eq_of_le inf_le_right]
  exact relVal_mono inf_le_left le_rfl

end Red

variable (h : 0 < δ) (S T : E.Sub)

variable (E) in
def reduce : MetricLatticeHom E.Sub (E.Red h) where
  toFun S := ⟨S.red δ, S.le_red δ, S.red_le_o h.le⟩
  monotone' _ _ le := Sub.red_mono le δ
  val_map S := by simp [Red.val_eq, Sub.val_red h.le, (size_pos h).ne']
  map_top := Red.ext (Sub.red_top h.le)

theorem lat_reduce : (E.reduce h S).lat = S.red δ := rfl

theorem val_reduce : val (E.reduce h S) = val S := (E.reduce h).val_map S

theorem reduce_top : E.reduce h ⊤ = ⊤ := (E.reduce h).map_top

theorem reduce_bot : E.reduce h ⊥ = ⊥ := (E.reduce h).map_bot

@[simp] theorem lat_reduce' : ((E.reduce h).toOrderHom S).lat = S.red δ := rfl

@[simp] theorem val_reduce' : val ((E.reduce h).toOrderHom S) = val S := val_reduce h S

@[simp] theorem reduce_top' : (E.reduce h).toOrderHom ⊤ = ⊤ := reduce_top h

@[simp] theorem reduce_bot' : (E.reduce h).toOrderHom ⊥ = ⊥ := reduce_bot h

theorem reduce_le_reduce {h : 0 < δ} {S T : E.Sub} : E.reduce h S ≤ E.reduce h T ↔ S.red δ ≤ T.red δ := .rfl

theorem reduce_mono {S T : E.Sub} (le : S ≤ T) : E.reduce h S ≤ E.reduce h T := Sub.red_mono le δ

theorem relVal_reduce : relVal (E.reduce h S) (E.reduce h T) = lengthMod δ S T / size δ := Red.relVal_eq _ _

theorem relVal_reduce_le : relVal (E.reduce h S) (E.reduce h T) ≤ relVal S T :=
  relVal_map_le (E.reduce h).monotone' (E.reduce h).val_map S T

theorem dist_reduce_le : dist (E.reduce h S) (E.reduce h T) ≤ dist S T := by
  rw [dist_eq_relVal_add_relVal, dist_eq_relVal_add_relVal]
  exact add_le_add (relVal_reduce_le ..) (relVal_reduce_le ..)

theorem val_reduce_inf_reduce : val (E.reduce h S ⊓ E.reduce h T) = val (S ⊓ T) + contact δ S T / size δ := by
  rw [← val_reduce h (S ⊓ T), contact_eq_inf h.le]
  simp only [Red.val_eq, Red.lat_inf, lat_reduce]; ring

theorem val_reduce_sup_reduce : val (E.reduce h S ⊔ E.reduce h T) = val (S ⊔ T) - contact δ S T / size δ := by
  rw [← val_reduce h (S ⊔ T), contact_eq_sup h.le]
  simp only [Red.val_eq, Red.lat_sup, lat_reduce]; ring

theorem reduce_sup {S T : E.Sub} (zero : contact δ S T = 0) : E.reduce h (S ⊔ T) = E.reduce h S ⊔ E.reduce h T :=
  Red.ext ((contact_eq_zero_iff_sup h.le).1 zero)

theorem reduce_inf {S T : E.Sub} (zero : contact δ S T = 0) : E.reduce h (S ⊓ T) = E.reduce h S ⊓ E.reduce h T :=
  Red.ext ((contact_eq_zero_iff_inf h.le).1 zero)

theorem val_reduce_inf (A : E.Red h) : val (E.reduce h S ⊓ A) = val S + A.lat.vol S / size δ := by
  have := Red.relVal_eq (E.reduce h S) A
  rw [lat_reduce, Sub.relVal_red_lat A.ge A.le, relVal, val_reduce] at this
  linear_combination -this

end FontaineMazurTheory.Bundle
