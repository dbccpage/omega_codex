import Gln.Reciprocity.FontaineMazur.Ground.Lattice.BoundedLatticeVolumes

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {S T U S' T' : E.Sub} {Y : E.Lat} {δ η : Λ} {a ε : ℝ}
  {ι : Type*} {s : Finset ι} {d : ι → Λ}

namespace Bundle.Sub

theorem le_red (δ : Λ) (S : E.Sub) : -δ +ᵥ E.o ≤ S.red δ := S.le_cut _ _

theorem red_le_o (h : 0 ≤ δ) (S : E.Sub) : S.red δ ≤ E.o := S.cut_le (Lat.neg_vadd_le h _)

theorem boundedBy_red (h : 0 ≤ δ) (S : E.Sub) : (S.red δ).BoundedBy δ :=
  ⟨h, S.le_red δ, (S.red_le_o h).trans (Lat.le_vadd h _)⟩

@[gcongr] theorem red_mono (h : S ≤ T) (δ : Λ) : S.red δ ≤ T.red δ := cut_mono_left h _ _

theorem red_sup_red_le (δ : Λ) (S T : E.Sub) : S.red δ ⊔ T.red δ ≤ (S ⊔ T).red δ :=
  sup_le (red_mono le_sup_left δ) (red_mono le_sup_right δ)

theorem le_red_inf_red (δ : Λ) (S T : E.Sub) : (S ⊓ T).red δ ≤ S.red δ ⊓ T.red δ :=
  le_inf (red_mono inf_le_left δ) (red_mono inf_le_right δ)

theorem red_anti (h : δ ≤ η) (S : E.Sub) : S.red η ≤ S.red δ :=
  cut_mono le_rfl le_rfl (Lat.vadd_le_vadd (neg_le_neg h) le_rfl)

@[simp] theorem red_zero (S : E.Sub) : S.red 0 = E.o := by simp [red]

@[simp] theorem red_bot (δ : Λ) : (⊥ : E.Sub).red δ = -δ +ᵥ E.o := by simp [red]

theorem red_top (h : 0 ≤ δ) : (⊤ : E.Sub).red δ = E.o := by simp [red, Lat.neg_vadd_le h]

theorem val_red (h : 0 ≤ δ) (S : E.Sub) : val (S.red δ) = size δ * (val S - E.dim) := by
  rw [red, val_cut, inf_eq_right.2 (Lat.neg_vadd_le h _)]
  simp; ring

theorem red_sup_vadd (h : δ ≤ η) (S : E.Sub) : S.red η ⊔ (-δ +ᵥ E.o) = S.red δ := by
  rw [red, cut_sup, sup_eq_right.2 (Lat.vadd_le_vadd (neg_le_neg h) le_rfl), red]

theorem red_add_inf_vadd (hδ : 0 ≤ δ) (hη : 0 ≤ η) (S : E.Sub) :
    S.red (δ + η) ⊓ (-δ +ᵥ E.o) = -δ +ᵥ S.red η := by
  rw [red, cut_inf _ _ (Lat.vadd_le_vadd (neg_le_neg (le_add_of_nonneg_right hη)) le_rfl),
    inf_eq_right.2 (Lat.neg_vadd_le hδ _), red, vadd_cut, neg_add, add_vadd]

theorem red_depth_inf (δ η : Λ) (S : E.Sub) : S.red (δ ⊓ η) = S.red δ ⊔ S.red η := by
  rw [← red_sup_vadd (inf_le_sup : δ ⊓ η ≤ δ ⊔ η), neg_inf, Lat.sup_vadd, sup_sup_distrib_left,
    red_sup_vadd le_sup_left, red_sup_vadd le_sup_right]

theorem red_depth_sup (δ η : Λ) (S : E.Sub) : S.red (δ ⊔ η) = S.red δ ⊓ S.red η := by
  rw [← red_sup_vadd (le_refl (δ ⊔ η)), neg_sup, Lat.sup_inf_vadd, red_sup_vadd le_sup_left,
    red_sup_vadd le_sup_right]

theorem dist_red_le (h : 0 ≤ δ) (S T : E.Sub) : dist (S.red δ) (T.red δ) ≤ size δ * dist S T :=
  dist_cut_le h (by simp) S T

@[fun_prop] theorem _root_.Continuous.subRed {α : Type*} [TopologicalSpace α] {δ : α → Λ} {S : α → E.Sub}
    (hδ : Continuous δ) (hS : Continuous S) : Continuous fun a => (S a).red (δ a) := by unfold red; fun_prop

theorem _root_.Filter.Tendsto.subRed {l : Filter ι} {u : ι → E.Sub} (hδ : Tendsto d l (𝓝 δ))
    (hS : Tendsto u l (𝓝 S)) : Tendsto (fun i => (u i).red (d i)) l (𝓝 (S.red δ)) :=
  hS.subCut tendsto_const_nhds (hδ.neg.vadd tendsto_const_nhds)

theorem relVal_red_lat (ge : -δ +ᵥ E.o ≤ Y) (le : Y ≤ E.o) (S : E.Sub) : relVal (S.red δ) Y = -Y.vol S := by
  rw [relVal_eq_val_sup_sub, red, cut_sup, sup_eq_right.2 ge, ← Lat.vol_sub_vol le]; simp

theorem red_vol (h : 0 ≤ δ) (S T : E.Sub) : (T.red δ).vol S = -lengthMod δ S T := by
  rw [lengthMod, relVal_red_lat (T.le_red δ) (T.red_le_o h), neg_neg]

theorem red_le_of_depth_le (h : S.red η ≤ T.red η) (le : δ ≤ η) : S.red δ ≤ T.red δ := by
  rw [← S.red_sup_vadd le, ← T.red_sup_vadd le]; exact sup_le_sup_right h _

theorem red_le_depth_sup (h : S.red δ ≤ T.red δ) (h' : S.red η ≤ T.red η) : S.red (δ ⊔ η) ≤ T.red (δ ⊔ η) := by
  rw [red_depth_sup, red_depth_sup]; exact inf_le_inf h h'

theorem red_le_depth_sum (apart : Depth.Apart s d) (h : ∀ i ∈ s, S.red (d i) ≤ T.red (d i)) :
    S.red (∑ i ∈ s, d i) ≤ T.red (∑ i ∈ s, d i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, ← Depth.sup_eq_add (apart.inf_sum (by simp) (Finset.subset_cons hi) hi)]
    exact red_le_depth_sup (h i (by simp))
      (ih (apart.subset (Finset.subset_cons hi)) fun j hj => h j (by simp [hj]))

end Bundle.Sub

theorem lengthMod_nonneg (δ : Λ) (S T : E.Sub) : 0 ≤ lengthMod δ S T := relVal_nonneg _ _

theorem lengthMod_eq_zero_iff : lengthMod δ S T = 0 ↔ S.red δ ≤ T.red δ := relVal_eq_zero_iff

theorem lengthMod_nonpos_iff : lengthMod δ S T ≤ 0 ↔ S.red δ ≤ T.red δ := relVal_nonpos_iff

theorem lengthMod_of_le (h : S ≤ T) (δ : Λ) : lengthMod δ S T = 0 := relVal_eq_zero_iff.2 (Sub.red_mono h δ)

@[simp] theorem lengthMod_self (δ : Λ) (S : E.Sub) : lengthMod δ S S = 0 := lengthMod_of_le le_rfl δ

@[simp] theorem lengthMod_zero (S T : E.Sub) : lengthMod 0 S T = 0 := by simp [lengthMod_eq_zero_iff]

theorem lengthMod_le (h : 0 ≤ δ) (S T : E.Sub) : lengthMod δ S T ≤ size δ * relVal S T :=
  Sub.relVal_cut_le h (by simp) S T

theorem lengthMod_sub_lengthMod (h : 0 ≤ δ) (S T : E.Sub) :
    lengthMod δ S T - lengthMod δ T S = size δ * (val S - val T) := by
  rw [lengthMod, lengthMod, ← val_sub_val, Sub.val_red h, Sub.val_red h]; ring

theorem lengthMod_of_ge (hδ : 0 ≤ δ) (h : T ≤ S) : lengthMod δ S T = size δ * (val S - val T) := by
  rw [← lengthMod_sub_lengthMod hδ, lengthMod_of_le h, sub_zero]

theorem le_lengthMod (h : 0 ≤ δ) (S T : E.Sub) : size δ * (val S - val T) ≤ lengthMod δ S T := by
  linarith [lengthMod_sub_lengthMod h S T, lengthMod_nonneg δ T S]

theorem dist_red (δ : Λ) (S T : E.Sub) : dist (S.red δ) (T.red δ) = lengthMod δ S T + lengthMod δ T S :=
  dist_eq_relVal_add_relVal _ _

theorem lengthMod_triangle (δ : Λ) (S T U : E.Sub) : lengthMod δ S U ≤ lengthMod δ S T + lengthMod δ T U :=
  relVal_triangle _ _ _

@[gcongr] theorem lengthMod_mono (h : δ ≤ η) (hS : S ≤ S') (hT : T' ≤ T) : lengthMod δ S T ≤ lengthMod η S' T' := by
  rw [lengthMod, ← S.red_sup_vadd h, ← T.red_sup_vadd h]
  exact (relVal_sup_sup_le ..).trans (relVal_mono (Sub.red_mono hS η) (Sub.red_mono hT η))

theorem lengthMod_le_add (h : 0 ≤ δ) (S T S' T' : E.Sub) :
    lengthMod δ S T ≤ lengthMod δ S' T' + size δ * (relVal S S' + relVal T' T) := by
  linarith [lengthMod_triangle δ S S' T, lengthMod_triangle δ S' T' T, lengthMod_le h S S', lengthMod_le h T' T]

theorem abs_lengthMod_sub_le (h : 0 ≤ δ) (S T S' T' : E.Sub) :
    |lengthMod δ S T - lengthMod δ S' T'| ≤ size δ * (dist S S' + dist T T') := by
  have k (A B : E.Sub) := mul_nonneg (size_nonneg h) (relVal_nonneg A B)
  simp only [dist_eq_relVal_add_relVal, abs_sub_le_iff]
  constructor <;> linarith [lengthMod_le_add h S T S' T', lengthMod_le_add h S' T' S T, k S S', k S' S, k T T', k T' T]

@[fun_prop] theorem _root_.Continuous.lengthMod {α : Type*} [TopologicalSpace α] {δ : α → Λ} {S T : α → E.Sub}
    (hδ : Continuous δ) (hS : Continuous S) (hT : Continuous T) :
    Continuous fun a => lengthMod (δ a) (S a) (T a) :=
  continuous_relVal.comp₂ (hδ.subRed hS) (hδ.subRed hT)

theorem _root_.Filter.Tendsto.lengthMod {l : Filter ι} {u v : ι → E.Sub} (hδ : Tendsto d l (𝓝 δ))
    (hS : Tendsto u l (𝓝 S)) (hT : Tendsto v l (𝓝 T)) :
    Tendsto (fun i => lengthMod (d i) (u i) (v i)) l (𝓝 (lengthMod δ S T)) :=
  (hδ.subRed hS).relVal (hδ.subRed hT)

theorem lengthMod_eq_of_depth_le (h : δ ≤ η) (S T : E.Sub) :
    lengthMod δ S T = val (S.red η ⊔ T.red η ⊔ (-δ +ᵥ E.o)) - val (T.red δ) := by
  rw [sup_sup_distrib_right, S.red_sup_vadd h, T.red_sup_vadd h, lengthMod, relVal_eq_val_sup_sub]

theorem lengthMod_modular (δ η : Λ) (S T : E.Sub) :
    lengthMod (δ ⊔ η) S T + lengthMod (δ ⊓ η) S T = lengthMod δ S T + lengthMod η S T := by
  have k {α : Λ} (h : α ≤ δ ⊔ η) := lengthMod_eq_of_depth_le h S T
  have m (Y : E.Lat) := Lat.val_sup_vadd_modular Y E.o (-δ) (-η)
  simp only [← neg_inf, ← neg_sup] at m
  have t := m (T.red (δ ⊔ η))
  simp only [Sub.red_sup_vadd, le_refl, le_sup_left, le_sup_right, inf_le_sup] at t
  linarith [k le_rfl, k inf_le_sup, k le_sup_left, k le_sup_right, m (S.red (δ ⊔ η) ⊔ T.red (δ ⊔ η))]

theorem lengthMod_add (h : δ ⊓ η = 0) (S T : E.Sub) :
    lengthMod (δ + η) S T = lengthMod δ S T + lengthMod η S T := by
  rw [← lengthMod_modular, h, Depth.sup_eq_add h, lengthMod_zero, add_zero]

theorem lengthMod_sum (h : Depth.Apart s d) (S T : E.Sub) :
    lengthMod (∑ i ∈ s, d i) S T = ∑ i ∈ s, lengthMod (d i) S T :=
  h.map_sum (F := (lengthMod · S T)) fun _ _ h => lengthMod_add h S T

theorem add_le_lengthMod_add (hδ : 0 ≤ δ) (hη : 0 ≤ η) (S T : E.Sub) :
    lengthMod δ S T + lengthMod η S T ≤ lengthMod (δ + η) S T := by
  have k {α : Λ} (h : α ≤ δ + η) := lengthMod_eq_of_depth_le h S T
  have m := Lat.val_sup_vadd_add_le (S.red (δ + η) ⊔ T.red (δ + η)) E.o (-(δ + η)) hδ hη
  rw [show -(δ + η) + δ + η = -0 by abel, show -(δ + η) + δ = -η by abel, show -(δ + η) + η = -δ by abel] at m
  have t : val (T.red (δ + η)) + val (T.red 0) = val (T.red δ) + val (T.red η) := by
    simp [Sub.val_red, hδ, hη, add_nonneg, add_mul]
  linarith [k le_rfl, k (add_nonneg hδ hη), k (le_add_of_nonneg_right hη), k (le_add_of_nonneg_left hδ),
    lengthMod_zero S T]

theorem convexOn_lengthMod (S T : E.Sub) : ConvexOn ℝ (Ici 0) fun δ : Λ => lengthMod δ S T := by
  refine ⟨convex_Ici 0, fun δ hδ η hη a b ha hb hab => ?_⟩
  obtain ⟨Δ, h₁, h₂, h₃⟩ := directed_of₃ (· ≤ ·) δ η (a • δ + b • η)
  have c := (Lat.convexOn_val_sup_vadd (S.red Δ ⊔ T.red Δ) E.o).2 (mem_univ (-δ)) (mem_univ (-η)) ha hb hab
  simp only [smul_neg, ← neg_add, smul_eq_mul] at c ⊢
  rw [lengthMod_eq_of_depth_le h₁, lengthMod_eq_of_depth_le h₂, lengthMod_eq_of_depth_le h₃, T.val_red hδ,
    T.val_red hη, T.val_red (convex_Ici (0 : Λ) hδ hη ha hb hab), size_add, size_smul, size_smul]
  linarith

theorem lengthMod_smul_le (h : 0 ≤ δ) (nonneg : 0 ≤ a) (le : a ≤ 1) (S T : E.Sub) :
    lengthMod (a • δ) S T ≤ a * lengthMod δ S T := by
  simpa using (convexOn_lengthMod S T).2 (mem_Ici.2 h) (mem_Ici.2 le_rfl) nonneg (sub_nonneg.2 le) (by ring)

theorem mul_lengthMod_smul_le {b : ℝ} (h : 0 ≤ δ) (nonneg : 0 ≤ a) (le : a ≤ b) (S T : E.Sub) :
    b * lengthMod (a • δ) S T ≤ a * lengthMod (b • δ) S T := by
  rcases nonneg.eq_or_lt with rfl | pos
  · simp
  have hb := pos.trans_le le
  have := lengthMod_smul_le (smul_nonneg hb.le h) (div_pos pos hb).le ((div_le_one hb).2 le) S T
  rwa [smul_smul, div_mul_cancel₀ _ hb.ne', div_mul_eq_mul_div, le_div_iff₀' hb] at this

theorem lengthMod_eq (δ : Λ) (S T : E.Sub) : lengthMod δ S T = size δ * relVal S T - contact δ S T := by
  simp [contact]

theorem contact_nonneg (h : 0 ≤ δ) (S T : E.Sub) : 0 ≤ contact δ S T := sub_nonneg.2 (lengthMod_le h S T)

theorem contact_le (δ : Λ) (S T : E.Sub) : contact δ S T ≤ size δ * relVal S T :=
  sub_le_self _ (lengthMod_nonneg ..)

@[simp] theorem contact_zero (S T : E.Sub) : contact 0 S T = 0 := by simp [contact]

theorem contact_of_red_le (h : S.red δ ≤ T.red δ) : contact δ S T = size δ * relVal S T := by
  rw [contact, lengthMod_eq_zero_iff.2 h, sub_zero]

theorem contact_of_le (h : S ≤ T) (δ : Λ) : contact δ S T = 0 := by
  rw [contact_of_red_le (Sub.red_mono h δ), relVal_eq_zero_iff.2 h, mul_zero]

theorem contact_eq_sup (h : 0 ≤ δ) (S T : E.Sub) :
    contact δ S T = val ((S ⊔ T).red δ) - val (S.red δ ⊔ T.red δ) := by
  simp only [contact, lengthMod, relVal_eq_val_sup_sub, Sub.val_red h]; ring

theorem contact_eq_inf (h : 0 ≤ δ) (S T : E.Sub) :
    contact δ S T = val (S.red δ ⊓ T.red δ) - val ((S ⊓ T).red δ) := by
  simp only [contact, lengthMod, relVal, Sub.val_red h]; ring

theorem contact_comm (h : 0 ≤ δ) (S T : E.Sub) : contact δ S T = contact δ T S := by
  simp only [contact_eq_sup h, sup_comm]

theorem relVal_red_sup (h : 0 ≤ δ) (S T : E.Sub) : relVal ((S ⊔ T).red δ) (S.red δ ⊔ T.red δ) = contact δ S T := by
  rw [contact_eq_sup h, relVal_of_ge (Sub.red_sup_red_le ..)]

theorem relVal_red_inf (h : 0 ≤ δ) (S T : E.Sub) : relVal (S.red δ ⊓ T.red δ) ((S ⊓ T).red δ) = contact δ S T := by
  rw [contact_eq_inf h, relVal_of_ge (Sub.le_red_inf_red ..)]

theorem contact_eq_zero_iff_sup (h : 0 ≤ δ) : contact δ S T = 0 ↔ (S ⊔ T).red δ = S.red δ ⊔ T.red δ := by
  rw [← relVal_red_sup h, relVal_eq_zero_iff]
  exact ⟨fun h => h.antisymm (Sub.red_sup_red_le ..), Eq.le⟩

theorem contact_eq_zero_iff_inf (h : 0 ≤ δ) : contact δ S T = 0 ↔ (S ⊓ T).red δ = S.red δ ⊓ T.red δ := by
  rw [← relVal_red_inf h, relVal_eq_zero_iff]
  exact ⟨(Sub.le_red_inf_red ..).antisymm, Eq.ge⟩

theorem contact_mono (h : 0 ≤ δ) (le : δ ≤ η) (S T : E.Sub) : contact δ S T ≤ contact η S T := by
  rw [← relVal_red_sup h, ← relVal_red_sup (h.trans le)]
  simp only [← Sub.red_sup_vadd le, ← sup_sup_distrib_right]
  exact relVal_sup_sup_le ..

theorem lengthMod_le_of_depth_le (h : 0 ≤ δ) (le : δ ≤ η) (S T : E.Sub) :
    lengthMod η S T ≤ lengthMod δ S T + (size η - size δ) * relVal S T := by
  simp only [lengthMod_eq]; linarith [contact_mono h le S T]

theorem abs_lengthMod_depth_sub_le (hδ : 0 ≤ δ) (hη : 0 ≤ η) (S T : E.Sub) :
    |lengthMod δ S T - lengthMod η S T| ≤ ‖δ - η‖ * relVal S T := by
  have k {α β : Λ} (h : α ≤ β) := lengthMod_mono h (le_refl S) (le_refl T)
  have := lengthMod_le_of_depth_le (le_inf hδ hη) inf_le_sup S T
  rw [norm_sub_rev, norm_eq_size_abs, ← sup_sub_inf_eq_abs_sub δ η, size_sub, abs_sub_le_iff]
  constructor <;> linarith [k (inf_le_left : δ ⊓ η ≤ _), k (inf_le_right : δ ⊓ η ≤ _),
    k (le_sup_left : _ ≤ δ ⊔ η), k (le_sup_right : _ ≤ δ ⊔ η)]

theorem contact_add (h : δ ⊓ η = 0) (S T : E.Sub) : contact (δ + η) S T = contact δ S T + contact η S T := by
  simp only [contact, lengthMod_add h, size_add]; ring

theorem contact_sum (h : Depth.Apart s d) (S T : E.Sub) :
    contact (∑ i ∈ s, d i) S T = ∑ i ∈ s, contact (d i) S T :=
  h.map_sum (F := (contact · S T)) fun _ _ h => contact_add h S T

theorem contact_add_le (hδ : 0 ≤ δ) (hη : 0 ≤ η) (S T : E.Sub) :
    contact (δ + η) S T ≤ contact δ S T + contact η S T := by
  simp only [contact, size_add]; linarith [add_le_lengthMod_add hδ hη S T]

theorem concaveOn_contact (S T : E.Sub) : ConcaveOn ℝ (Ici 0) fun δ : Λ => contact δ S T := by
  refine ⟨convex_Ici 0, fun δ hδ η hη a b ha hb hab => ?_⟩
  have := (convexOn_lengthMod S T).2 hδ hη ha hb hab
  simp only [contact, size_add, size_smul, smul_eq_mul] at this ⊢
  linarith

theorem contact_smul_le (h : 0 ≤ δ) (le : 1 ≤ a) (S T : E.Sub) : contact (a • δ) S T ≤ a * contact δ S T := by
  have := mul_lengthMod_smul_le h zero_le_one le S T
  simp only [contact, size_smul, one_smul] at this ⊢
  linarith

theorem contact_eq_zero_of_le_smul (hδ : 0 ≤ δ) (hη : 0 ≤ η) (le : η ≤ a • δ) (h : contact δ S T = 0) :
    contact η S T = 0 := by
  refine le_antisymm ?_ (contact_nonneg hη S T)
  simpa [h] using (contact_mono hη (le.trans (smul_le_smul_of_nonneg_right (le_max_left a 1) hδ)) S T).trans
    (contact_smul_le hδ (le_max_right a 1) S T)

theorem abs_contact_sub_le (h : 0 ≤ δ) (S T S' T' : E.Sub) :
    |contact δ S T - contact δ S' T'| ≤ size δ * (dist S S' + dist T T') := by
  have k (A B C : E.Sub) := mul_le_mul_of_nonneg_left (relVal_triangle A B C) (size_nonneg h)
  simp only [dist_eq_relVal_add_relVal, abs_sub_le_iff, contact]
  constructor
  · linarith [lengthMod_le_add h S' T' S T, k S S' T, k S' T' T]
  · linarith [lengthMod_le_add h S T S' T', k S' S T', k S T T']

@[fun_prop] theorem _root_.Continuous.contact {α : Type*} [TopologicalSpace α] {δ : α → Λ} {S T : α → E.Sub}
    (hδ : Continuous δ) (hS : Continuous S) (hT : Continuous T) :
    Continuous fun a => contact (δ a) (S a) (T a) :=
  ((continuous_size.comp hδ).mul (continuous_relVal.comp₂ hS hT)).sub (hδ.lengthMod hS hT)

theorem _root_.Filter.Tendsto.contact {l : Filter ι} {u v : ι → E.Sub} (hδ : Tendsto d l (𝓝 δ))
    (hS : Tendsto u l (𝓝 S)) (hT : Tendsto v l (𝓝 T)) :
    Tendsto (fun i => contact (d i) (u i) (v i)) l (𝓝 (contact δ S T)) :=
  (((continuous_size.tendsto δ).comp hδ).mul (hS.relVal hT)).sub (hδ.lengthMod hS hT)

theorem contact_le_of_le (h : 0 ≤ δ) (hS : S' ≤ S) (hT : T' ≤ T) :
    contact δ S' T' ≤ contact δ S T + size δ * (val (S ⊓ T) - val (S' ⊓ T')) := by
  simp only [contact_eq_inf h, Sub.val_red h]
  linarith [val_mono (inf_le_inf (Sub.red_mono hS δ) (Sub.red_mono hT δ))]

theorem contact_le_of_ge (h : 0 ≤ δ) (hS : S ≤ S') (hT : T ≤ T') :
    contact δ S' T' ≤ contact δ S T + size δ * (val (S' ⊔ T') - val (S ⊔ T)) := by
  simp only [contact_eq_sup h, Sub.val_red h]
  linarith [val_mono (sup_le_sup (Sub.red_mono hS δ) (Sub.red_mono hT δ))]

theorem contact_le_add_sup (h : 0 ≤ δ) (le : S' ≤ S) (T : E.Sub) :
    contact δ S T ≤ contact δ S' T + contact δ S (S' ⊔ T) := by
  have k := relVal_mono (le_refl (S.red δ)) (Sub.red_sup_red_le δ S' T)
  simp only [contact_eq_sup h, relVal_eq_val_sup_sub, ← sup_assoc, sup_eq_left.2 le,
    sup_eq_left.2 (Sub.red_mono le δ)] at k ⊢
  linarith

theorem contact_le_add_inf (h : 0 ≤ δ) (le : S ≤ S') (T : E.Sub) :
    contact δ S T ≤ contact δ S' T + contact δ S (S' ⊓ T) := by
  have k := relVal_mono (Sub.le_red_inf_red δ S' T) (le_refl (S.red δ))
  rw [relVal, relVal, inf_comm _ (S.red δ), inf_comm _ (S.red δ)] at k
  simp only [contact_eq_inf h, ← inf_assoc, inf_eq_left.2 le, inf_eq_left.2 (Sub.red_mono le δ)] at k ⊢
  linarith

theorem relVal_red_sup_le (h : 0 ≤ δ) (S T : E.Sub) (Y : E.Lat) :
    relVal ((S ⊔ T).red δ) Y ≤ relVal (S.red δ) Y + relVal (T.red δ) Y + contact δ S T := by
  have := relVal_inf_add_relVal_sup_le (S.red δ) Y (T.red δ) Y
  rw [sup_idem] at this
  linarith [relVal_triangle ((S ⊔ T).red δ) (S.red δ ⊔ T.red δ) Y, relVal_red_sup h S T,
    relVal_nonneg (S.red δ ⊓ T.red δ) (Y ⊓ Y)]

theorem relVal_red_inf_le (h : 0 ≤ δ) (Y : E.Lat) (S T : E.Sub) :
    relVal Y ((S ⊓ T).red δ) ≤ relVal Y (S.red δ) + relVal Y (T.red δ) + contact δ S T := by
  linarith [relVal_triangle Y (S.red δ ⊓ T.red δ) ((S ⊓ T).red δ), relVal_red_inf h S T,
    relVal_inf_le Y (S.red δ) (T.red δ)]

theorem lengthMod_sup_le (h : 0 ≤ δ) (S S' T : E.Sub) :
    lengthMod δ (S ⊔ S') T ≤ lengthMod δ S T + lengthMod δ S' T + contact δ S S' := relVal_red_sup_le h S S' _

theorem lengthMod_inf_le (h : 0 ≤ δ) (S T T' : E.Sub) :
    lengthMod δ S (T ⊓ T') ≤ lengthMod δ S T + lengthMod δ S T' + contact δ T T' := relVal_red_inf_le h _ T T'

theorem Bundle.Sub.red_le_add_of_sup (hδ : 0 ≤ δ) (hη : 0 ≤ η) (le : T ≤ T') (h : S.red δ ≤ T.red δ)
    (h' : (S ⊔ T).red η ≤ T'.red η) : S.red (δ + η) ≤ T'.red (δ + η) := by
  have l : δ ≤ δ + η := le_add_of_nonneg_right hη
  have k := le_inf ((S.red_anti l).trans h) (red_mono (le_sup_left : S ≤ S ⊔ T) (δ + η))
  rw [← T.red_sup_vadd l, sup_inf_assoc_of_le _ (red_mono le_sup_right _), inf_comm, red_add_inf_vadd hδ hη] at k
  refine k.trans (sup_le (red_mono le _) ((Lat.vadd_le_vadd le_rfl h').trans ?_))
  rw [← red_add_inf_vadd hδ hη]; exact inf_le_left

theorem Bundle.Sub.red_le_add_of_inf (hδ : 0 ≤ δ) (hη : 0 ≤ η) (le : S' ≤ S) (h : S.red δ ≤ T.red δ)
    (h' : S'.red η ≤ (S ⊓ T).red η) : S'.red (δ + η) ≤ T.red (δ + η) := by
  rw [add_comm]
  exact red_le_add_of_sup hη hδ inf_le_right h' ((red_mono (sup_le le inf_le_left) δ).trans h)

end FontaineMazurTheory
