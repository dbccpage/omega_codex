import Gln.GaussianModel.Foundations.Laurent.TwoVariables.Taylor

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology

namespace PartialHom
variable {R R' : Type} [OpField R] [OpField R'] {φ ψ : PartialHom R R'} {d : Scalar R} {d' : Scalar R'} {x : R} {n : ℕ}

structure IsLocalizationExtension (ψ φ : PartialHom R R') (d : Scalar R) (d' : Scalar R') : Prop where
  mem {n : ℕ} {x : R} : x ∈ ψ.dom n ↔ d ^ n • x ∈ φ.dom n
  eq_iff {m n : ℕ} {x : R} {y : R'} : d ^ m • x ∈ φ.dom n → (ψ x = y ↔ φ (d ^ m • x) = d' ^ m • y)
  contracts : ψ.Contracts

theorem IsLocalizationExtension.eq (h : IsLocalizationExtension ψ φ d d') (m : x ∈ ψ.dom n) : φ (d ^ n • x) = d' ^ n • ψ x := (h.eq_iff (h.mem.1 m)).1 rfl
theorem IsLocalizationExtension.extend (h : IsLocalizationExtension ψ φ d d') (m : x ∈ φ.dom n) : ψ x = φ x := (h.eq_iff (m := 0) (n := n) (by simpa)).2 (by simp)

theorem IsLocalizationExtension.inverse {φ' ψ'} (h : IsLocalizationExtension ψ φ d d') (k : IsLocalizationExtension ψ' φ' d' d) (i : ∀ x ∈ φ.dom n, φ x ∈ φ'.dom n ∧ φ' (φ x) = x)
    (m : x ∈ ψ.dom n) : ψ x ∈ ψ'.dom n ∧ ψ' (ψ x) = x := by
  have := h.eq m ▸ i _ (h.mem.1 m)
  exact ⟨k.mem.2 this.1, (k.eq_iff this.1).2 this.2⟩

theorem Contracts.exists_isLocalizationExtension (c : φ.Contracts) {k : Type} [Field k] (i : k →+* R) (hi : ∀ c, i c ∈ φ.dom 0) (m : algebraMap _ R d ∈ φ.dom 0)
    (e : φ (algebraMap _ R d) = algebraMap _ R' d') (z : d' ≠ 0) : ∃ ψ, IsLocalizationExtension ψ φ d d' := by
  have P (k : ℕ) {n x} (h : x ∈ φ.dom n) : d ^ k • x ∈ φ.dom n ∧ φ (d ^ k • x) = d' ^ k • φ x := by
    induction k with
    | zero => simpa
    | succ k q =>
      rw [pow_succ', pow_succ', mul_smul, mul_smul, Algebra.smul_def d, Algebra.smul_def d', φ.map_mul m q.1, e, q.2]
      exact ⟨by simpa only [zero_add] using φ.mul_mem m q.1, rfl⟩
  have M (j k : ℕ) (x y : R) : d ^ (j + k) • (x * y) = d ^ j • x * d ^ k • y := by rw [smul_mul_smul, pow_add]
  let D (n : ℕ) := (φ.dom n).comap (DistribSMul.toAddMonoidHom R (d ^ n))
  have one (n) : 1 ∈ D n := (P n (φ.one_mem n)).1
  have mul {j k x y} (a : x ∈ D j) (b : y ∈ D k) : x * y ∈ D (j + k) := show _ • _ ∈ φ.dom _ from M .. ▸ φ.mul_mem a b
  have both {j k x y} (a : x ∈ D j) (b : y ∈ D k) : x ∈ D (j + k) ∧ y ∈ D (j + k) := ⟨by simpa using mul a (one k), by simpa using mul (one j) b⟩
  let A : Subring R := ⟨⟨⟨⟨{x | ∃ n, x ∈ D n}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, mul a b⟩⟩, 0, one 0⟩, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, (both a b).elim add_mem⟩, 0, zero_mem _⟩,
    fun ⟨_, a⟩ => ⟨_, neg_mem a⟩⟩
  have (x : R) : ∃ y, ∀ j n : ℕ, d ^ j • x ∈ φ.dom n → y = (d' ^ j)⁻¹ • φ (d ^ j • x) := by
    by_cases! h : ∀ j n : ℕ, d ^ j • x ∉ φ.dom n
    · exact ⟨0, by simp [h]⟩
    obtain ⟨k, n, h⟩ := h
    refine ⟨(d' ^ k)⁻¹ • φ (d ^ k • x), fun j n l => ?_⟩
    rw [eq_inv_smul_iff₀ (pow_ne_zero _ z), smul_comm, inv_smul_eq_iff₀ (pow_ne_zero _ z), ← (P j h).2, ← (P k l).2, smul_comm]
  choose f v using this
  obtain ⟨g, q⟩ := exists_additive A i (fun c => ⟨0, by simpa [D] using hi c⟩) f fun x ⟨j, a⟩ y ⟨k, b⟩ => by
    rw [v x _ _ (both a b).1, v y _ _ (both a b).2, v (x + y) _ _ ((both a b).elim (D _).add_mem)]; simp
  have w {n x} (h : x ∈ D n) := (q x ⟨n, h⟩).trans (v x n n h)
  have s (σ : Sym) {n x} (h : x ∈ D n) : σ • x ∈ D n := show _ • _ ∈ φ.dom _ from smul_comm σ (d ^ n) x ▸ φ.copy_mem σ h
  have r {n x} (h : x ∈ D n) : ‖g x‖ ≤ ‖x‖ := by grw [w h, Algebra.smul_def, rank_mul_le_right, c (x := d ^ n • x) h, Algebra.smul_def, rank_mul_le_right]
  refine ⟨⟨g, D, fun n => (φ.closed n).preimage ((continuous_const_mul _).congr fun _ => (Algebra.smul_def ..).symm), one, mul, s, by simp [w (one 0), φ.map_one'],
    fun {j k x y} a b => ?_, fun σ n x h => ?_, fun _ ε p => ⟨ε, p, fun _ h _ => (r h).trans_lt⟩⟩, .rfl, fun {j n x y} h => ?_, fun _ _ => r⟩
  · rw [w a, w b, w (mul a b), M, φ.map_mul (x := d ^ j • x) (y := d ^ k • y) a b, smul_mul_smul, pow_add, mul_inv]
  · rw [w h, w (s σ h), ← smul_comm σ, φ.map_smul (x := d ^ n • x) σ h, smul_comm σ]
  · have : d ^ (n + j) • x ∈ φ.dom (n + j) := by rw [pow_add, mul_smul]; exact φ.mono (P n h).1 (by omega)
    rw [← inv_smul_eq_iff₀ (pow_ne_zero _ z), ← v x j n h, ← q x ⟨_, this⟩]

end PartialHom

namespace Ser
variable {F F' : Type} [OpField F] [OpField F'] {X : Ser (Ser F)} {Z : Ser F} {a b : ℝ} {n : ℕ} {c : ℤˣ} {φ : F →ₒ F'}

theorem coeff_shift (h : Z ∈ series F) (i : ℤ) (j : ℕ) : coeff i (coeff j (shift Z)) = Ring.choose (i + j) j • coeff (i + j) Z := by
  rw [shift, OpHom.comp_apply, coeff_rotate (by simp) (Val.series (deforms_taylor.val _))]; simp [coeff_taylor h]

protected theorem Val₂.shift (h : Z ∈ Val 0) : shift Z ∈ Val₂ 0 0 := ⟨deforms_shift.val Z, fun j => by
  obtain l | l := lt_or_ge j 0
  · simp [Val.coeff_eq_zero (n := j) (deforms_shift.val Z) (by simpa)]
  lift j to ℕ using l
  refine mem_val.2 ⟨Val.series ((ValAt.shift h).2 j), fun i l => ?_⟩
  rw [coeff_shift (Val.series h)]
  obtain k | k := lt_or_ge (i + j) 0
  · rw [Val.coeff_eq_zero h (mod_cast k), smul_zero]
  · rw [← Int.toNat_of_nonneg k, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by norm_cast at l; omega)]; simp⟩

theorem swap_shift (h : Z ∈ Val 0) : Ser.swap (shift Z) = shift Z := by
  have v := Val₂.shift h
  refine swap_eq (by in_plane) (by in_plane) fun i j => ?_
  by_cases! l : (i : ℝ) < 0 ∨ (j : ℝ) < 0
  · rw [Val₂.coeff_eq_zero v l, Val₂.coeff_eq_zero v l.symm]
  lift i to ℕ using mod_cast l.1
  lift j to ℕ using mod_cast l.2
  simp only [coeff_shift (Val.series h), ← Nat.cast_add, Ring.choose_natCast, add_comm j]; rw [Nat.choose_symm_add]

namespace Shear

variable (c) in
def point : Ser F →ₒ Ser (Ser F) := (dilate ((c : ℤ) : Scalar (Ser F))).comp shift

@[simp] theorem sign_ne_zero : ((c : ℤ) : Scalar F) ≠ 0 := by obtain rfl | rfl := Int.units_eq_one_or c <;> simp
@[simp] theorem ord_sign : ord ((c : ℤ) : Scalar (Ser F)) = 0 := by rw [← map_intCast C.scalar, ord_C]
theorem point_val : point c Z ∈ Val 0 := (deforms_shift.subst _).val Z

theorem point_coeff {j} (h : coeff j (shift Z) ∈ Val a) : coeff j (point c Z) ∈ Val a := by
  rw [point, OpHom.comp_apply, coeff_rotate sign_ne_zero (Val.series (deforms_shift.val _))]; val

variable (F c) in
theorem exists_slide : ∃ ψ : Ser (Ser F) →ₒ Ser (Ser F), ∀ X ∈ series _, ψ X = ∑ₜ n : ℤ, t (Ser F) ^ n • point c (coeff n X) := by
  have e : IsSubstitutable (point (F := F) c).toRingHom fun n => algebraMap _ _ (t (Ser F) ^ n) :=
    { evaluable (s := t (Ser F)) (by simp) with bounded := ⟨0, fun _ => point_val⟩, commute := fun _ _ => Algebra.commutes .. }
  have k (P) : e.hom P = ∑ₜ n : ℤ, t (Ser F) ^ n • point c (P.coeff n) := by simp only [e.hom_apply, Algebra.smul_def, Algebra.commutes, OpHom.coe_toRingHom]
  obtain ⟨ψ, h⟩ := exists_hom e.hom (fun g P => by simp [k, smul_comm g]) (by simp)
  exact ⟨ψ, by rintro _ ⟨P, rfl⟩; simp [h, k]⟩

variable (c) in
def slide : Ser (Ser F) →ₒ Ser (Ser F) := (exists_slide F c).choose

theorem slide_eq (h : X ∈ series _) : slide c X = ∑ₜ n : ℤ, t (Ser F) ^ n • point c (coeff n X) := (exists_slide F c).choose_spec X h

theorem slide_monomial (n : ℤ) (Z : Ser F) : slide c (t (Ser F) ^ n • C Z) = t (Ser F) ^ n • point c Z := by
  rw [slide_eq (by is_series), adicSum_eq_single n (smul_mem_series (Val.series point_val))] <;> simp +contextual [sub_eq_zero]

@[simp] theorem slide_C : slide c (C Z) = point c Z := by simpa using slide_monomial 0 Z
@[simp] theorem slide_t : (slide c).scalar (t (Ser F)) = t (Ser F) := by simpa [scalar_eq_iff, Algebra.smul_def] using slide_monomial (c := c) (F := F) 1 1

theorem slide_val (h : X ∈ Val b) : slide c X ∈ Val b := slide_eq (c := c) (Val.series h) ▸ Val.adicSum fun n => by
  by_cases! l : n < b
  exacts [by simp [Val.coeff_eq_zero h l], Val.mono (Val.zpow_smul point_val) (by simpa)]

instance : Adic (slide (F := F) c) := ⟨fun a => ⟨a, fun _ => slide_val⟩⟩

theorem slide_mem (h : X ∈ Val₂ 0 b) : slide c X ∈ Val₂ 0 b := ⟨slide_val h.1, (slide_eq (c := c) (Val.series h.1) ▸ Val₂.adicSum (a := 0) (b := b) fun n => by
  by_cases! l : n < b
  exacts [by simp [Val.coeff_eq_zero h.1 l], Val₂.mono (Val₂.zpow_smul ⟨point_val, fun j => point_coeff ((Val₂.shift (h.2 n)).2 j)⟩)] : slide c X ∈ Val₂ 0 b).2⟩

@[simp] theorem point_C {x : F} : point c (C x) = C (C x) := by simp [point]
@[simp] theorem point_t : (point c).scalar (t F) = C.scalar (t F) + (c : ℤ) * t (Ser F) := by simp [point]
@[simp] theorem slide_C_scalar (s : Scalar (Ser F)) : (slide c).scalar (C.scalar s) = (point c).scalar s := by simp [scalar_eq_iff]

theorem slide_slide : slide (-c) (slide c X) = X := by
  have v {c a} {Z : Ser F} (h : Z ∈ Val a) : point c Z ∈ ValAt 1 a := ⟨point_val, fun j => point_coeff ((ValAt.shift h).2 j)⟩
  have w {a} {Z : Ser F} (h : Z ∈ Val a) (j : ℤ) : coeff j (slide (-c) (point c Z)) ∈ Val (a - j) := by
    rw [slide_eq (Val.series point_val)]
    by_cases k : Converges fun n : ℤ => t (Ser F) ^ n • point (-c) (coeff n (point c Z))
    · exact coeff_adicSum k j ▸ finsum_induction (· ∈ Val _) (zero_mem _) (fun _ _ => add_mem) fun n => by
        rw [coeff_zpow_smul]; exact Val.mono ((v ((v h).2 n)).2 _) (by simp)
    · simp [adicSum_of_not_converges k]
  have : (slide (-c)).comp (point c) = C (F := Ser F) := ext_series fun Z h => ext (Val.series (slide_val point_val)) (by simp) fun j => eq_of_val fun n => by
    obtain ⟨m, h⟩ := exists_val h
    have s := Val.sub_sum h (n + j)
    have : coeff j (C (Z - ∑ i ∈ .Ico m (n + j), t F ^ i • C (coeff i Z))) ∈ Val ((n + j : ℤ) - j) := by rw [coeff_C]; split_ifs <;> simp_all
    simpa using sub_mem (w s j) this
  exact DFunLike.congr_fun (hom_ext (φ := (slide (-c)).comp (slide c)) (ψ := .id _) (by simpa using DFunLike.congr_fun this) (by simp)) X

theorem slide_map : slide c (map (map φ) X) = map (map φ) (slide c X) :=
  DFunLike.congr_fun (hom_ext (φ := (slide c).comp (map (map φ))) (ψ := (map (map φ)).comp (slide c))
    (fun Z => by simpa [point, dilate, map_subst] using congrArg (fun ψ : Ser F →ₒ _ => dilate ((c : ℤ) : Scalar (Ser F')) (ψ Z)) (shift_comp_map φ)) (by simp)) X

theorem rank_shear (h : X ∈ Val₂ a 0) : ‖Ser.swap (slide c (Ser.swap X))‖ = ‖X‖ := by
  rw [rank_swap (Val₂.plane (slide_mem (Val₂.swap h))), OpHom.rank_map, rank_swap (Val₂.plane h)]

variable (c) in
def shear : PartialHom (Ser (Ser F)) (Ser (Ser F)) where
  toAddMonoidHom := .mk' (fun X => Ser.swap (slide c (Ser.swap X))) (by simp)
  dom n := Val₂ (-n) 0
  closed _ := isClosed_val₂ ..
  one_mem _ := Val₂.mono Val₂.one (by simp)
  mul_mem h k := by simpa [add_comm] using Val₂.mul h k
  copy_mem _ _ _ := Val₂.copy
  map_one' := by simp [PartialHom.map_one']
  map_mul' h k := by simp [swap_mul, Val₂.plane h, Val₂.plane k, Val₂.plane (slide_mem (Val₂.swap h)), Val₂.plane (slide_mem (Val₂.swap k))]
  map_smul' g _ _ h := by
    simp [Ser.swap.map_smul g (Val₂.plane h).choose_spec, Ser.swap.map_smul g (Val₂.plane (slide_mem (c := c) (Val₂.swap h))).choose_spec]
  small _ ε p := ⟨ε, p, fun _ h _ => (rank_shear h).trans_lt⟩

theorem shear_apply : shear c X = Ser.swap (slide c (Ser.swap X)) := rfl
@[simp] theorem dom_shear : (shear (F := F) c).dom n = Val₂ (-n) 0 := rfl

theorem shear_shear (c) (X : Ser (Ser F)) (h : X ∈ (shear c).dom n) : shear c X ∈ (shear (-c)).dom n ∧ shear (-c) (shear c X) = X :=
  have v := slide_mem (c := c) (Val₂.swap h); ⟨Val₂.swap v, by simp [shear_apply, Val₂.plane v, slide_slide, Val₂.plane h]⟩

theorem shear_C (h : Z ∈ series F) : shear c (C Z) = C Z := by
  have : slide c (map C Z) = map C Z := DFunLike.congr_fun (hom_ext (φ := (slide c).comp (map C)) (ψ := map C) (by simp) (by simp)) Z
  simp [shear_apply, h, this]

theorem shear_map_C (h : Z ∈ Val 0) : shear 1 (map C Z) = shift Z := by simp [shear_apply, Val.series h, point, dilate, swap_shift h]

theorem shear_map (h : X ∈ Val₂ a 0) : shear c (map (map φ) X) = map (map φ) (shear c X) := by
  rw [shear_apply, swap_map (Val₂.plane h), slide_map, swap_map (Val₂.plane (slide_mem (Val₂.swap h))), shear_apply]

variable (F) in
theorem exists_both : (∃ ψ, PartialHom.IsLocalizationExtension ψ (shear 1) (t (Ser F)) (C.scalar (t F) + t (Ser F))) ∧
    ∃ ψ, PartialHom.IsLocalizationExtension ψ (shear (-1)) (C.scalar (t F) + t (Ser F)) (t (Ser F)) := by
  have E (c) {d d'} := PartialHom.Contracts.exists_isLocalizationExtension (φ := shear (F := F) c) (d := d) (d' := d') (fun _ _ h => (rank_shear h).le)
    ((C.comp C).toRingHom.comp (algebraMap (Scalar F) F)) fun _ => by simpa using Val₂.C Val.C
  have v : algebraMap _ (Ser F) (t F) ∈ Val 0 := by val
  have m : algebraMap _ _ (t (Ser F)) ∈ (shear (F := F) 1).dom 0 := by simpa using Val₂.map_C v
  have e := shear_map_C v
  rw [map_t', ← OpHom.algebraMap_scalar, shift_t] at e
  have i := e ▸ shear_shear 1 _ m
  exact ⟨E 1 m e (by rw [← shift_t]; exact (map_ne_zero _).2 t_ne_zero), E (-1) i.1 i.2 t_ne_zero⟩

end Shear

open Shear

def toShift : PartialHom (Ser (Ser F)) (Ser (Ser F)) := (exists_both F).1.choose

def ofShift : PartialHom (Ser (Ser F)) (Ser (Ser F)) := (exists_both F).2.choose

theorem isLocalizationExtension_toShift : toShift.IsLocalizationExtension (shear 1) (t (Ser F)) (C.scalar (t F) + t (Ser F)) := (exists_both F).1.choose_spec
theorem isLocalizationExtension_ofShift : ofShift.IsLocalizationExtension (shear (-1)) (C.scalar (t F) + t (Ser F)) (t (Ser F)) := (exists_both F).2.choose_spec
theorem contracts_toShift : (toShift (F := F)).Contracts := isLocalizationExtension_toShift.contracts
theorem contracts_ofShift : (ofShift (F := F)).Contracts := isLocalizationExtension_ofShift.contracts

@[simp] theorem dom_toShift : (toShift (F := F)).dom n = Val₂ (-n) (-n) := AddSubgroup.ext fun _ => isLocalizationExtension_toShift.mem.trans
  ⟨fun h => by simpa using Val₂.zpow_smul (n := -n) h, fun h => by simpa using Val₂.zpow_smul (n := n) h⟩

theorem mem_dom_ofShift : X ∈ ofShift.dom n ↔ (C.scalar (t F) + t (Ser F)) ^ n • X ∈ Val₂ (-n) 0 := isLocalizationExtension_ofShift.mem

theorem toShift_mem (h : X ∈ Val₂ (-n) (-n)) : toShift X ∈ ofShift.dom n := (isLocalizationExtension_toShift.inverse isLocalizationExtension_ofShift (shear_shear 1) (by simpa)).1
theorem ofShift_mem (h : X ∈ ofShift.dom n) : ofShift X ∈ Val₂ (-n) (-n) := by simpa using (isLocalizationExtension_ofShift.inverse isLocalizationExtension_toShift (shear_shear (-1)) h).1
theorem toShift_ofShift (h : X ∈ ofShift.dom n) : toShift (ofShift X) = X := (isLocalizationExtension_ofShift.inverse isLocalizationExtension_toShift (shear_shear (-1)) h).2

@[simp] theorem ofShift_toShift (h : X ∈ plane F) : ofShift (toShift X) = X :=
  let ⟨n, k⟩ := h; (isLocalizationExtension_toShift.inverse (n := n) isLocalizationExtension_ofShift (shear_shear 1) (by simpa)).2

@[simp] theorem toShift_C (h : Z ∈ series F) : toShift (C Z) = C Z :=
  let ⟨n, k⟩ := C_mem_plane h; (isLocalizationExtension_toShift.extend (n := n) ⟨Val.C, k.2⟩).trans (shear_C h)

@[simp] theorem toShift_map_C (h : Z ∈ series F) : toShift (map C Z) = shift Z := by
  obtain ⟨n, k, -⟩ := map_C_mem_plane h
  have v : t F ^ n • Z ∈ Val 0 := by simpa using k
  exact (isLocalizationExtension_toShift.eq_iff (m := n) (n := 0) (by simpa using Val₂.map_C v)).2 (by simpa using shear_map_C v)

theorem C_mem_dom_ofShift (h : Z ∈ Val (-n)) : C Z ∈ ofShift.dom n := toShift_C (Val.series h) ▸ toShift_mem (Val₂.mono (Val₂.C h) le_rfl (by simp))
theorem shift_mem_dom_ofShift (h : Z ∈ Val (-n)) : shift Z ∈ ofShift.dom n := toShift_map_C (Val.series h) ▸ toShift_mem (Val₂.mono (Val₂.map_C h) (by simp))
@[simp] theorem ofShift_C (h : Z ∈ series F) : ofShift (C Z) = C Z := by simpa only [toShift_C h] using ofShift_toShift (C_mem_plane h)
@[simp] theorem ofShift_shift (h : Z ∈ series F) : ofShift (shift Z) = map C Z := by simpa only [toShift_map_C h] using ofShift_toShift (map_C_mem_plane h)

@[simp] theorem map_mem_dom_ofShift : map (map φ) X ∈ ofShift.dom n ↔ X ∈ ofShift.dom n := by
  rw [mem_dom_ofShift, mem_dom_ofShift, ← map_mem_val₂_iff (φ := φ), hom_smul]; simp

theorem ofShift_map (h : X ∈ ofShift.dom n) : ofShift (map (map φ) X) = map (map φ) (ofShift X) :=
  (isLocalizationExtension_ofShift.eq_iff (isLocalizationExtension_ofShift.mem.1 (map_mem_dom_ofShift.2 h))).2 <| by
    simpa [isLocalizationExtension_ofShift.eq h] using shear_map (c := -1) (φ := φ) (mem_dom_ofShift.1 h)

end Ser
end GaussianFoundations.Laurent
