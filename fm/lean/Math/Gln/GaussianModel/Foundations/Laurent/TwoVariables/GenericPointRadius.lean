import Gln.GaussianModel.Foundations.Laurent.TwoVariables.Taylor

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function
variable {F : Type} [OpField F] {X : Ser (Ser F)} {x : Ser F} {p q : ℕ} {r a b : ℝ}

def radius (p q : ℕ) : Ser F →ₒ Ser (Ser F) := (subst (t _ ^ q * (1 + C.scalar (t F) * t _ ^ p))).comp (map C)

def zoom (p q : ℕ) : Ser (Ser F) →ₒ Ser (Ser F) := (dilate (t F ^ p)).comp (map (expand q))

def atRadius (p q : ℕ) : PartialHom (Ser (Ser F)) (Ser (Ser F)) := Ser.swap.comp (zoom p q)

def slide (p : ℕ) : Ser (Ser F) →ₒ Ser (Ser (Ser F)) := (dilate ((1 + C.scalar (t F) * t _ ^ p) * (t _ ^ p)⁻¹)).comp (under shift)

theorem radius_unit (hp : p ≠ 0) : 1 + C.scalar (t F) * t _ ^ p ≠ 0 ∧ ord (1 + C.scalar (t F) * t _ ^ p) = 0 := one_add_of_ord (by simp; omega)
theorem ord_radius (hp : p ≠ 0) : ord (t _ ^ q * (1 + C.scalar (t F) * t _ ^ p)) = q := by simp [radius_unit hp]

theorem scales_radius (hp : p ≠ 0) (hq : q ≠ 0) : Scales (radius (F := F) p q) q := by
  have o := ord_radius (F := F) (q := q) hp
  simpa [radius, o] using (scales_subst (lt_of_lt_of_eq (by omega) o.symm)).comp (scales_map C)

instance : Adic (radius (F := F) p q) := by unfold radius; infer_instance
instance {N : Null F} : Weak (radius p q) N.ser.ser N.ser := by unfold radius; infer_instance
instance {N : Null F} : Weak (slide p) N.ser.ser.ser N.ser.ser := by unfold slide; infer_instance
@[simp] theorem radius_C (x : F) : radius p q (C x) = C (C x) := by simp [radius]

@[simp] theorem radius_t (hp : p ≠ 0) (hq : q ≠ 0) : (radius p q).scalar (t F) = t _ ^ q * (1 + C.scalar (t F) * t _ ^ p) := by
  rw [radius, comp_scalar_apply, map_t, subst_t (by rw [ord_radius hp]; omega)]

theorem exists_radius (h : 0 ≤ a) (l : a < b) : ∃ p q : ℕ, p ≠ 0 ∧ q ≠ 0 ∧ a < p / q ∧ p / q < b := by
  obtain ⟨r, x, y⟩ := exists_rat_btwn l
  have : 0 < r.num := Rat.num_pos.2 (mod_cast h.trans_lt x)
  obtain ⟨p, e⟩ := Int.eq_ofNat_of_zero_le this.le
  rw [Rat.cast_def, e] at x y
  exact ⟨p, r.den, by omega, r.den_nz, x, y⟩

theorem zoom_mem_iff (hq : q ≠ 0) : zoom p q X ∈ Val₂ (q * a) 0 ↔ X ∈ ValAt (p / q) a := by
  simp [← valAt_zero, zoom, rotate_mem_valAt_iff, (scales_expand hq).mem_valAt_iff, hq, -map_pow]

protected theorem ValAt.zoom (h : X ∈ ValAt r a) (hq : q ≠ 0) (l : r ≤ p / q) : zoom p q X ∈ Val₂ (q * a) 0 := (zoom_mem_iff hq).2 (ValAt.mono_radius h l)
protected theorem ValAt.atRadius (h : X ∈ ValAt r a) (hq : q ≠ 0) (l : r ≤ p / q) : atRadius p q X ∈ Val₂ 0 (q * a) := Val₂.swap (ValAt.zoom h hq l)

theorem valAt_le_dom (hq : q ≠ 0) (l : r ≤ p / q) (a) : ValAt (F := F) r a ≤ (atRadius p q).dom ⌈-(q * a)⌉₊ := fun _ h =>
  Val₂.mono (ValAt.zoom h hq l) (neg_le.1 (Nat.le_ceil _)) (by simp)

theorem contracts_atRadius : (atRadius (F := F) p q).Contracts := contracts_swap.comp _

theorem ValAt.atRadius_mem_iff (h : X ∈ ValAt r b) (hq : q ≠ 0) (l : r ≤ p / q) : atRadius p q X ∈ Val (q * a) ↔ X ∈ ValAt (p / q) a := by
  have v := ValAt.zoom h hq l
  rw [← zoom_mem_iff hq, mem_val₂_iff_swap (Val₂.plane v), and_iff_left v.1]; rfl

@[simp] theorem atRadius_C (h : x ∈ series F) : atRadius p q (C x) = expand q (map C x) := by simp [atRadius, zoom, h]

@[simp] theorem atRadius_taylor (hp : p ≠ 0) (hq : q ≠ 0) (h : x ∈ series F) : atRadius p q (taylor x) = radius p q x := by
  have l : (0 : ℝ) ≤ p / q := by positivity
  have e {x} (h : x ∈ series F) : swapped ((zoom p q).comp taylor) x = atRadius p q (taylor x) :=
    swapped_apply (fun _ _ v => Val₂.plane (ValAt.zoom (ValAt.taylor v) hq l)) h
  have := Scales.adic (φ := swapped ((zoom p q).comp taylor)) (r := q) ⟨by positivity, fun v => e (Val.series v) ▸ (ValAt.atRadius (ValAt.taylor v) hq l).1⟩
  rw [← e h]; congr 1
  refine hom_ext (by simp [e]) ?_
  have : zoom p q (taylor (algebraMap _ (Ser F) (t F))) = monomial₂ q 0 1 + monomial₂ (q + p : ℕ) 1 1 := by
    simp only [← OpHom.algebraMap_scalar, monomial₂_eq, map_one, ← Algebra.algebraMap_eq_smul_one, ← map_add, zpow_natCast]; congr 1
    simp [zoom, hq]; ring
  rw [scalar_eq_iff, e (by simp), atRadius, PartialHom.comp_apply, this, map_add, swap_monomial₂, swap_monomial₂, radius_t hp hq]
  simp only [monomial₂_eq, map_one, ← Algebra.algebraMap_eq_smul_one, ← map_add, zpow_natCast]; congr 1
  simp; ring

theorem deforms_slide : Deforms (slide (F := F) p) (.id _) := map_id (F := Ser F) ▸ deforms_shift.under.subst _

protected theorem ValAt.slide (hp : p ≠ 0) (h : X ∈ Val a) : slide p X ∈ ValAt p a :=
  (rotate_mem_valAt_iff (by simp [radius_unit hp])).2 (by simpa [radius_unit hp, valAt_zero] using deforms_shift.under_mem h)

@[simp] theorem slide_C_C (x : F) : slide p (C (C x)) = C (C (C x)) := by simp [slide, deforms_shift.under_C]
@[simp] theorem slide_t : (slide p).scalar (t (Ser F)) = C.scalar (t _) := by simp [slide, deforms_shift.under_t]
theorem slide_comp_map : (slide p).comp (map C) = C.comp (map (C (F := F))) := weak_ext (Null.discrete F).ser.ser.ser (by simp) (by simp)

theorem slide_comp_radius (hp : p ≠ 0) (hq : q ≠ 0) : (slide p).comp (radius p q) = (map (radius p q)).comp (taylor (F := F)) := by
  have : (slide p).scalar (C.scalar (t F)) = C.scalar (C.scalar (t F)) + C.scalar ((1 + C.scalar (t F) * t _ ^ p) * (t _ ^ p)⁻¹) * t _ := by
    rw [slide, comp_scalar_apply, deforms_shift.under_C_scalar, shift_t, map_add, map_add, map_t, map_C_scalar, subst_C_scalar, subst_t]
    rw [ord_mul ((map_ne_zero _).2 (by simp [radius_unit hp])) t_ne_zero, ord_C]; simp
  exact weak_ext (Null.discrete F).ser.ser.ser (by simp) (by simp [hp, hq, this]; have := t_ne_zero (F := Ser F); field_simp; ring)

end GaussianFoundations.Laurent.Ser
