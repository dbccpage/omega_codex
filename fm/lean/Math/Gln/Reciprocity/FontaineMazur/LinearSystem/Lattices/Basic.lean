import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.Defs

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.PreBundle

variable {Λ : DepthSpace} {C : PreBundle Λ} {S T : C.Sub} {P Q : C.Loc} {δ δ' : Λ}

theorem val_nonneg (T : C.Sub) : 0 ≤ val T := C.val_bot ▸ val_mono bot_le

theorem val_le_one (T : C.Sub) : val T ≤ 1 := C.val_top ▸ val_mono le_top

theorem span_mono (h : P ≤ Q) : C.span P ≤ C.span Q := OrderHomClass.mono C.span h

theorem deg_le (h : P ≤ Q) (eq : C.span P = C.span Q) : C.deg P ≤ C.deg Q :=
  h.eq_or_lt.elim (· ▸ le_rfl) fun lt => (C.deg_lt lt eq).le

theorem eq_of_deg_le (h : P ≤ Q) (eq : C.span P = C.span Q) (le : C.deg Q ≤ C.deg P) : P = Q :=
  h.eq_of_not_lt fun lt => (C.deg_lt lt eq).not_ge le

instance : IsModularLattice C.Loc where
  sup_inf_le_assoc_of_le {P} Q {R} h := by
    refine (eq_of_deg_le (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right))
      (by simp only [map_sup, map_inf, sup_inf_assoc_of_le _ (span_mono h)]) ?_).ge
    have h₁ := C.deg_modular P (Q ⊓ R)
    have h₂ := C.deg_modular (P ⊔ Q) R
    rw [← inf_assoc, inf_of_le_left (inf_le_of_left_le h)] at h₁
    rw [sup_assoc, sup_of_le_right (le_sup_of_le_right h)] at h₂
    linarith [C.deg_modular P Q, C.deg_modular Q R]

theorem deg_sup_sub_le (h : P ≤ Q) (eq : C.span P = C.span Q) (R : C.Loc) :
    C.deg (Q ⊔ R) - C.deg (P ⊔ R) ≤ C.deg Q - C.deg P := by
  linarith [C.deg_modular P R, C.deg_modular Q R, deg_le (inf_le_inf_right R h) (by simp [eq])]

theorem deg_inf_sub_le (h : P ≤ Q) (eq : C.span P = C.span Q) (R : C.Loc) :
    C.deg (Q ⊓ R) - C.deg (P ⊓ R) ≤ C.deg Q - C.deg P := by
  linarith [C.deg_modular P R, C.deg_modular Q R, deg_le (sup_le_sup_right h R) (by simp [eq])]

theorem restrict_le (T : C.Sub) (P : C.Loc) : C.restrict T P ≤ P := (C.le_restrict_iff.1 le_rfl).1

@[gcongr] theorem restrict_mono (h : S ≤ T) (le : P ≤ Q) : C.restrict S P ≤ C.restrict T Q :=
  C.le_restrict_iff.2 ⟨(restrict_le ..).trans le, by simpa using inf_le_of_left_le h⟩

theorem restrict_eq_self (h : C.span P ≤ T) : C.restrict T P = P :=
  (restrict_le ..).antisymm (C.le_restrict_iff.2 ⟨le_rfl, h⟩)

@[simp] theorem restrict_top (P : C.Loc) : C.restrict ⊤ P = P := restrict_eq_self le_top

@[simp] theorem deg_restrict_bot (P : C.Loc) : C.deg (C.restrict ⊥ P) = 0 := C.deg_eq_zero (by simp)

theorem restrict_restrict (S T : C.Sub) (P : C.Loc) : C.restrict S (C.restrict T P) = C.restrict (S ⊓ T) P :=
  eq_of_forall_le_iff fun _ => by simp only [C.le_restrict_iff, le_inf_iff]; tauto

theorem restrict_inf_span (T : C.Sub) (P : C.Loc) : C.restrict (T ⊓ C.span P) P = C.restrict T P := by
  rw [← restrict_restrict, restrict_eq_self (le_refl (C.span P))]

theorem restrict_inf_restrict (S T : C.Sub) (P Q : C.Loc) :
    C.restrict S P ⊓ C.restrict T Q = C.restrict (S ⊓ T) (P ⊓ Q) :=
  eq_of_forall_le_iff fun _ => by simp only [C.le_restrict_iff, le_inf_iff]; tauto

theorem restrict_inf (T : C.Sub) (P Q : C.Loc) : C.restrict T P ⊓ Q = C.restrict T (P ⊓ Q) := by
  simpa using restrict_inf_restrict T ⊤ P Q

theorem deg_restrict_mono (h : P ≤ Q) (eq : C.span P = C.span Q) (T : C.Sub) :
    C.deg (C.restrict T P) ≤ C.deg (C.restrict T Q) := deg_le (restrict_mono le_rfl h) (by simp [eq])

theorem deg_restrict_sub_mono (h : P ≤ Q) (eq : C.span P = C.span Q) (le : S ≤ T) :
    C.deg (C.restrict S Q) - C.deg (C.restrict S P) ≤ C.deg (C.restrict T Q) - C.deg (C.restrict T P) := by
  simpa [restrict_inf_restrict, h, le] using
    deg_inf_sub_le (restrict_mono (le_refl T) h) (by simp [eq]) (C.restrict S Q)

theorem deg_restrict_sub_le (h : P ≤ Q) (eq : C.span P = C.span Q) (T : C.Sub) :
    C.deg (C.restrict T Q) - C.deg (C.restrict T P) ≤ C.deg Q - C.deg P := by
  simpa using deg_restrict_sub_mono h eq (le_top (a := T))

@[simp] theorem vadd_le_vadd_iff : δ +ᵥ P ≤ δ +ᵥ Q ↔ P ≤ Q :=
  ⟨fun h => by simpa using C.vadd_mono (-δ) h, (C.vadd_mono δ ·)⟩

theorem vadd_le_vadd (h : δ ≤ δ') (le : P ≤ Q) : δ +ᵥ P ≤ δ' +ᵥ Q :=
  (C.vadd_mono δ le).trans (inf_eq_left.1 (by rw [← C.inf_vadd, inf_of_le_left h]))

theorem le_vadd (h : 0 ≤ δ) (P : C.Loc) : P ≤ δ +ᵥ P := by simpa using vadd_le_vadd h (le_refl P)

theorem vadd_inf (δ : Λ) (P Q : C.Loc) : δ +ᵥ (P ⊓ Q) = (δ +ᵥ P) ⊓ (δ +ᵥ Q) :=
  OrderIso.map_inf ⟨AddAction.toPerm δ, vadd_le_vadd_iff⟩ P Q

theorem vadd_sup (δ : Λ) (P Q : C.Loc) : δ +ᵥ (P ⊔ Q) = (δ +ᵥ P) ⊔ (δ +ᵥ Q) :=
  OrderIso.map_sup ⟨AddAction.toPerm δ, vadd_le_vadd_iff⟩ P Q

theorem vadd_restrict (δ : Λ) (T : C.Sub) (P : C.Loc) : δ +ᵥ C.restrict T P = C.restrict T (δ +ᵥ P) :=
  eq_of_forall_le_iff <| (AddAction.surjective δ).forall.2 fun Q => by simp [C.le_restrict_iff]

theorem deg_restrict_vadd (δ : Λ) (T : C.Sub) (P : C.Loc) :
    C.deg (C.restrict T (δ +ᵥ P)) = C.deg (C.restrict T P) + size δ * val (T ⊓ C.span P) := by
  simp [← vadd_restrict]

variable {Y Y' Z Z' : C.Lat}

@[simp] theorem span_coe (Y : C.Lat) : C.span Y = ⊤ :=
  let ⟨_, h⟩ := Y.2
  by simpa using span_mono h

instance : MetricLattice C.Lat :=
  letI : ValuedLattice C.Lat := ⟨(C.deg ·), (C.deg_modular · ·), fun _ _ lt => C.deg_lt lt (by simp)⟩
  { dist Y Z := relVal Y Z + relVal Z Y
    dist_self _ := by simp [relVal]
    dist_comm _ _ := add_comm ..
    dist_triangle X Y Z := by linarith [relVal_triangle X Y Z, relVal_triangle Z Y X]
    eq_of_dist_eq_zero {Y Z} h := le_antisymm (relVal_nonpos_iff.1 (by linarith [relVal_nonneg Z Y]))
      (relVal_nonpos_iff.1 (by linarith [relVal_nonneg Y Z]))
    dist_eq Y Z := by rw [relVal_eq_val_sup_sub, relVal, inf_comm]; ring }

theorem val_eq (Y : C.Lat) : val Y = C.deg Y := rfl

@[simp] theorem val_unit : val C.unit = 0 := C.deg_o

@[simp] theorem val_vadd (δ : Λ) (Y : C.Lat) : val (δ +ᵥ Y) = val Y + size δ := by simp [val_eq]

theorem lat_vadd_inf (δ : Λ) (Y Z : C.Lat) : δ +ᵥ (Y ⊓ Z) = (δ +ᵥ Y) ⊓ (δ +ᵥ Z) := Subtype.ext (vadd_inf ..)

theorem lat_inf_vadd (δ δ' : Λ) (Y : C.Lat) : (δ ⊓ δ') +ᵥ Y = (δ +ᵥ Y) ⊓ (δ' +ᵥ Y) :=
  Subtype.ext (C.inf_vadd ..)

theorem isometry_vadd (δ : Λ) : Isometry fun Y : C.Lat => δ +ᵥ Y := .of_dist_eq fun Y Z => by
  simp only [dist_eq_val_add_sub, ← lat_vadd_inf, val_vadd]; ring

theorem exists_bounded (Y : C.Lat) : ∃ δ : Λ, 0 ≤ δ ∧ -δ +ᵥ C.unit ≤ Y ∧ Y ≤ δ +ᵥ C.unit := by
  obtain ⟨a, ha⟩ := Y.2
  obtain ⟨b, hb⟩ := C.exists_le Y
  exact ⟨-a ⊔ b ⊔ 0, le_sup_right, (vadd_le_vadd (neg_le.2 (le_sup_of_le_left le_sup_left)) le_rfl).trans ha,
    hb.trans (vadd_le_vadd (le_sup_of_le_left le_sup_right) le_rfl)⟩

theorem exists_le_vadd (Y Z : C.Lat) : ∃ δ : Λ, 0 ≤ δ ∧ Y ≤ δ +ᵥ Z := by
  obtain ⟨a, ha, -, le⟩ := exists_bounded Y
  obtain ⟨b, hb, ge, -⟩ := exists_bounded Z
  refine ⟨a + b, add_nonneg ha hb, le.trans ?_⟩
  simpa [vadd_vadd, ← Subtype.coe_le_coe] using C.vadd_mono (a + b) ge

theorem val_cut (T : C.Sub) (Y Z : C.Lat) :
    val (C.cut T Y Z) = C.deg (C.restrict T Y) + val Z - C.deg (C.restrict T (Y.1 ⊓ Z.1)) := by
  rw [← restrict_inf]
  exact eq_sub_of_add_eq (C.deg_modular ..)

@[gcongr] theorem cut_mono (h : S ≤ T) (hY : Y ≤ Y') (hZ : Z ≤ Z') : C.cut S Y Z ≤ C.cut T Y' Z' :=
  sup_le_sup (α := C.Loc) (restrict_mono h hY) hZ

theorem le_cut (T : C.Sub) (Y Z : C.Lat) : Z ≤ C.cut T Y Z := le_sup_right (α := C.Loc)

theorem cut_le (T : C.Sub) (Y Z : C.Lat) : C.cut T Y Z ≤ Y ⊔ Z :=
  sup_le_sup_right (α := C.Loc) (restrict_le ..) _

theorem cut_eq (T : C.Sub) {Y₀ Z₀ : C.Lat} (h₁ : Z₀ ≤ Y) (h₂ : Y ≤ Y₀) (h₃ : Z₀ ≤ Z) :
    C.cut T Y Z = C.cut T Y₀ Z₀ ⊓ Y ⊔ Z := by
  rw [← Subtype.coe_le_coe] at h₁ h₂ h₃
  ext
  change C.restrict T Y ⊔ Z.1 = (C.restrict T Y₀ ⊔ Z₀.1) ⊓ Y.1 ⊔ Z.1
  rw [sup_comm _ Z₀.1, sup_inf_assoc_of_le _ h₁, restrict_inf, inf_of_le_right h₂, sup_assoc,
    sup_of_le_right (le_sup_of_le_right h₃)]

theorem vadd_cut (δ : Λ) (T : C.Sub) (Y Z : C.Lat) : δ +ᵥ C.cut T Y Z = C.cut T (δ +ᵥ Y) (δ +ᵥ Z) := by
  ext; simp [vadd_sup, vadd_restrict]

theorem val_cut_vadd (T : C.Sub) (h : 0 ≤ δ) (Z : C.Lat) : val (C.cut T (δ +ᵥ Z) Z) = val Z + size δ * val T := by
  simp [val_cut, le_vadd h, deg_restrict_vadd]; ring

theorem deg_restrict_eq (T : C.Sub) (Y : C.Lat) : C.deg (C.restrict T Y) =
    C.deg (C.restrict T C.o) + (val (C.cut T Y C.unit) - val (C.cut T C.unit Y) + val Y) := by
  simp [val_cut, inf_comm]; ring

theorem dist_cut_le (T : C.Sub) (Y Y' Z Z' : C.Lat) :
    dist (C.cut T Y Z) (C.cut T Y' Z') ≤ dist Y Y' + dist Z Z' := by
  rw [cut_eq T (Y := Y) (Y₀ := Y ⊔ Y') (Z₀ := Y ⊓ Y' ⊓ Z ⊓ Z') (by order) (by order) (by order),
    cut_eq T (Y := Y') (Y₀ := Y ⊔ Y') (Z₀ := Y ⊓ Y' ⊓ Z ⊓ Z') (by order) (by order) (by order)]
  grw [dist_sup_sup_le_add, dist_inf_inf_le_add, dist_self, zero_add]

theorem exists_lipschitzWith_cut (Y Z : C.Lat) : ∃ K, LipschitzWith K (C.cut · Y Z) := by
  obtain ⟨δ, nonneg, le⟩ := exists_le_vadd Y (Y ⊓ Z)
  have h := lipschitzWith_of_val_sub_le (f := (C.cut · (δ +ᵥ (Y ⊓ Z)) (Y ⊓ Z))) (C := size δ)
    (fun _ _ h => cut_mono h le_rfl le_rfl) fun S T _ => by simp only [val_cut_vadd _ nonneg]; linarith
  refine ⟨_, .of_dist_le_mul fun S T => le_trans ?_ (h.dist_le_mul S T)⟩
  rw [cut_eq S inf_le_left le inf_le_right, cut_eq T inf_le_left le inf_le_right]
  grw [dist_sup_sup_le_add, dist_inf_inf_le_add]
  simp

theorem liouville (S T : C.Sub) (h : 0 ≤ δ) :
    C.deg (C.restrict S C.o) + C.deg (C.restrict T C.o) +
      (size δ * relVal S T - relVal (C.cut S C.unit (-δ +ᵥ C.unit)) (C.cut T C.unit (-δ +ᵥ C.unit))) ≤
      C.deg (C.restrict (S ⊔ T) C.o) + C.deg (C.restrict (S ⊓ T) C.o) := by
  have red (U) : C.deg (C.restrict U C.o ⊔ (-δ +ᵥ C.o)) = -size δ + size δ * val U := by
    simpa [val_eq] using val_cut_vadd U h (-δ +ᵥ C.unit)
  have le := deg_sup_sub_le (P := C.restrict S C.o ⊔ C.restrict T C.o) (Q := C.restrict (S ⊔ T) C.o)
    (sup_le (restrict_mono le_sup_left le_rfl) (restrict_mono le_sup_right le_rfl)) (by simp) (-δ +ᵥ C.o)
  have eq := C.deg_modular (C.restrict S C.o) (C.restrict T C.o)
  rw [restrict_inf_restrict, inf_idem] at eq
  simp only [relVal_eq_val_sup_sub, val_eq, Sublattice.coe_sup, cut_coe, unit_coe, coe_vadd,
    ← sup_sup_distrib_right, red] at le ⊢
  linarith

end FontaineMazurTheory.PreBundle
