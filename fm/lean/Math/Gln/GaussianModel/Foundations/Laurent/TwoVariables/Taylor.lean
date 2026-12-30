import Gln.GaussianModel.Foundations.Laurent.TwoVariables.Norm
import Gln.GaussianModel.Foundations.Laurent.TwoVariables.VariableExchange
import Gln.GaussianModel.Foundations.Laurent.TwoVariables.IteratedEmbeddings

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter Topology
variable {F F' K K' K'' : Type} [OpField F] [OpField F'] [OpField K] [OpField K'] [OpField K''] {X : Ser F} {x : F} {a : ℝ} {i j : ℤ}

structure Deforms (φ : K →ₒ Ser K') (ρ : K →ₒ K') : Prop where
  val (x : K) : φ x ∈ Val 0
  coeff (x : K) : coeff 0 (φ x) = ρ x

theorem deforms_C : Deforms C (.id K) := ⟨by simp, by simp⟩

namespace Deforms
variable {φ : K →ₒ Ser K'} {ρ : K →ₒ K'}

theorem comp (h : Deforms φ ρ) (χ : K'' →ₒ K) : Deforms (φ.comp χ) (ρ.comp χ) := ⟨fun _ => h.val _, fun _ => h.coeff _⟩
protected theorem map (h : Deforms φ ρ) (χ : K' →ₒ K'') : Deforms ((map χ).comp φ) (χ.comp ρ) := ⟨by simp [h.val], by simp [Val.series (h.val _), h.coeff]⟩

protected theorem subst (h : Deforms φ ρ) (s) : Deforms ((subst s).comp φ) ρ := by
  by_cases p : 0 < ord s
  exacts [⟨by simp [p, h.val], by simp [coeff_zero_subst p (h.val _), h.coeff]⟩, subst_of_not_ord_pos p ▸ h]

theorem of_series {φ : Ser F →ₒ Ser K} {ρ : Ser F →ₒ K} (v : ∀ X ∈ series F, φ X ∈ Val 0) (e : ∀ X ∈ series F, Ser.coeff 0 (φ X) = ρ X) : Deforms φ ρ :=
  have k := dense_series.induction v ((isClosed_val 0).preimage φ.continuous)
  ⟨k, dense_series.induction e (isClosed_eq ((continuousOn_coeff 0 0).comp_continuous φ.continuous k) ρ.continuous)⟩

end Deforms

abbrev dilate (c : Scalar F) : Ser F →ₒ Ser F := subst (C.scalar c * t F)

@[simp] theorem dilate_t {c : Scalar F} (z : c ≠ 0) : (dilate c).scalar (t F) = C.scalar c * t F := by simp [z]
@[simp] theorem dilate_t' {c : Scalar F} (z : c ≠ 0) : dilate c (algebraMap _ _ (t F)) = algebraMap _ _ (C.scalar c * t F) := by simp [z]
@[simp] theorem dilate_mem_val_iff {c : Scalar F} (z : c ≠ 0) : dilate c X ∈ Val a ↔ X ∈ Val a := by simp [z]

theorem one_add_of_ord {s : Scalar (Ser F)} (p : 0 < ord s) : 1 + s ≠ 0 ∧ ord (1 + s) = 0 := by
  simpa using ord_eq_of_sub (s := 1 + s) (a := ord s) one_ne_zero (by simpa using Val.scalar) (by simpa)

@[simp] theorem one_add_t_ne_zero : 1 + t F ≠ 0 := (one_add_of_ord (by simp)).1
@[simp] theorem ord_one_add_t : ord (1 + t F) = 0 := (one_add_of_ord (by simp)).2

theorem coeff_binomial (n : ℤ) (j : ℕ) (x : F) : coeff j ((1 + t F) ^ n • C x) = Ring.choose n j • x := by
  have s (n j : ℤ) : coeff j ((1 + t F) ^ (n + 1) • C x) = coeff j ((1 + t F) ^ n • C x) + coeff (j - 1) ((1 + t F) ^ n • C x) := by
    rw [zpow_add_one₀ (by simp), mul_comm, mul_smul]; simp [add_smul]
  have k {P : ℤ → Prop} (z : P 0) (h : ∀ n, P (n + 1) ↔ P n) (n) : P n := n.induction_on z (fun _ => (h _).2) fun _ p => (h _).1 (by simpa)
  induction j generalizing n with
  | zero => revert n; exact k (by simp) fun n => by simp [s, Val.coeff_eq_zero (n := -1) (Val.smul (s := (1 + t F) ^ n) (Val.C (x := x))) (by simp)]
  | succ j q => revert n; exact k (by simp; omega) fun n => by rw [s, Ring.choose_succ_succ, add_smul, add_comm]; simp [q]

open Classical in
def swapped (χ : Ser F →ₒ Ser (Ser F')) : Ser F →ₒ Ser (Ser F') := if h : ∃ ψ : Ser F →ₒ Ser (Ser F'), ∀ X ∈ series F, ψ X = Ser.swap (χ X) then h.choose else χ

theorem swapped_apply {χ : Ser F →ₒ Ser (Ser F')} (k : ∀ a, ∀ X ∈ Val a, χ X ∈ plane F') (h : X ∈ series F) : swapped χ X = Ser.swap (χ X) := by
  have m P : χ (of P) ∈ plane F' := let ⟨_, v⟩ := exists_val (of_mem_series P); k _ _ v
  obtain ⟨ψ, e⟩ := exists_hom (Ser.swap.hom.comp ((χ.toRingHom.comp of).codRestrict Ser.swap.ring m))
    (fun g P => (congrArg Ser.swap (by simp : χ (of (g • P)) = g • χ (of P))).trans (Ser.swap.map_smul g (m P).choose_spec))
    fun x => (rank_swap (m _)).trans (by simp [← C_def])
  have : ∃ ψ : Ser F →ₒ Ser (Ser F'), ∀ X ∈ series F, ψ X = Ser.swap (χ X) := ⟨ψ, fun _ ⟨P, p⟩ => p ▸ e P⟩
  rw [swapped, dite_eq_left this]; exact this.choose_spec X h

def taylor : Ser F →ₒ Ser (Ser F) := swapped ((dilate (1 + t F)).comp (map C))

def shift : Ser F →ₒ Ser (Ser F) := (dilate (t F)⁻¹).comp taylor

def under (φ : F →ₒ Ser F') : Ser F →ₒ Ser (Ser F') := swapped (map φ)

def groupLaw : Ser F →ₒ Ser (Ser F) := (dilate (1 + t F)).comp shift

private theorem coeff_dilate (h : X ∈ series F) : coeff i (dilate (1 + t F) (map C X)) = (1 + t F) ^ i • C (coeff i X) := by simp [coeff_rotate, h]

private theorem dilate_mem (a) (X : Ser F) (h : X ∈ Val a) : (dilate (1 + t F)).comp (map C) X ∈ Val₂ 0 a :=
  ⟨by simpa, by simp [coeff_dilate (Val.series h), zpow_ne_zero]⟩

theorem taylor_eq_swap (h : X ∈ series F) : taylor X = Ser.swap (dilate (1 + t F) (map C X)) := swapped_apply (Val₂.plane <| dilate_mem · · ·) h

theorem swap_taylor (h : X ∈ series F) : Ser.swap (taylor X) = dilate (1 + t F) (map C X) :=
  let ⟨_, v⟩ := exists_val h; taylor_eq_swap h ▸ swap_swap (Val₂.plane (dilate_mem _ X v))

protected theorem Val₂.taylor (h : X ∈ Val a) : taylor X ∈ Val₂ a 0 := taylor_eq_swap (Val.series h) ▸ Val₂.swap (dilate_mem a X h)
@[simp] theorem taylor_mem_plane (h : X ∈ series F) : taylor X ∈ plane F := let ⟨_, v⟩ := exists_val h; Val₂.plane (Val₂.taylor v)
theorem valAt_zero : ValAt (F := F) 0 a = Val₂ a 0 := by ext; simp [mem_valAt, mem_val₂]
protected theorem ValAt.taylor (h : X ∈ Val a) : taylor X ∈ ValAt 0 a := valAt_zero (F := F) ▸ Val₂.taylor h

theorem coeff_taylor' (h : X ∈ series F) : coeff i (coeff j (taylor X)) = coeff j ((1 + t F) ^ i • C (coeff i X)) := by
  obtain ⟨_, v⟩ := exists_val h
  rw [taylor_eq_swap h, coeff_swap (by exact Val₂.plane (dilate_mem _ X v)), coeff_dilate h]

theorem coeff_taylor (h : X ∈ series F) (i) (j : ℕ) : coeff i (coeff j (taylor X)) = Ring.choose i j • coeff i X := by rw [coeff_taylor' h, coeff_binomial]

theorem coeff_one_taylor (h : X ∈ series F) : coeff i (coeff 1 (taylor X)) = i • coeff i X := by simpa using coeff_taylor h i 1

theorem deforms_taylor : Deforms taylor (.id (Ser F)) := .of_series (fun _ h => let ⟨_, v⟩ := exists_val h; (Val₂.taylor v).1)
  fun _ h => ext (plane_coeff (taylor_mem_plane h)) h fun i => by simpa using coeff_taylor h i 0

@[simp] theorem taylor_C : taylor (C x) = C (C x) := by simp [taylor_eq_swap]
@[simp] theorem taylor_C_scalar (c : Scalar F) : taylor.scalar (C.scalar c) = C.scalar (C.scalar c) := by simp [scalar_eq_iff]

@[simp] theorem taylor_t : taylor.scalar (t F) = C.scalar (t F) * (1 + t (Ser F)) := by
  have : dilate (1 + t F) (map C (algebraMap _ _ (t F))) = monomial₂ 0 1 1 + monomial₂ 1 1 1 := by simp [monomial₂_eq, Algebra.smul_def, add_mul]
  rw [scalar_eq_iff, taylor_eq_swap (by simp), this, map_add, swap_monomial₂, swap_monomial₂]; simp [monomial₂_eq, Algebra.smul_def, mul_add]

instance {N : Null F} : Weak taylor N.ser.ser N.ser := ⟨fun ⟨⟨a, h⟩, k⟩ => ⟨⟨0, by simp [deforms_taylor.val]⟩, fun j =>
  ⟨⟨a, h.mono fun _ v => (Val₂.taylor v).2 j⟩, fun i => N.of_sum {i} (fun i => (scalarEquiv ((1 + t F) ^ i)).coeff j) k <| h.mono fun _ v => by
    simp only [coeff_taylor' (Val.series v), Finset.sum_singleton, Algebra.smul_def, coeff_mul_C scalar_mem_series, coeff_scalar]⟩⟩⟩

theorem taylor_comp_map (φ : F →ₒ F') : taylor.comp (map φ) = (map (map φ)).comp taylor := weak_ext (Null.discrete F').ser.ser (by simp) (by simp)

theorem taylor_comp_subst {s : Scalar (Ser F)} {u} (p : 0 < ord s) (q : 0 < ord u) (e : taylor.scalar s = C.scalar s * (1 + u)) :
    taylor.comp (subst s) = (subst u).comp ((map (subst s)).comp taylor) := weak_ext (Null.discrete F).ser.ser (by simp) (by simp [*])

theorem deforms_shift : Deforms shift (.id (Ser F)) := deforms_taylor.subst _
instance {N : Null F} : Weak shift N.ser.ser N.ser := by unfold shift; infer_instance
@[simp] theorem shift_C : shift (C x) = C (C x) := by simp [shift]
@[simp] theorem shift_C_scalar (c : Scalar F) : shift.scalar (C.scalar c) = C.scalar (C.scalar c) := by simp [shift]
@[simp] theorem shift_t : shift.scalar (t F) = C.scalar (t F) + t (Ser F) := by simp [shift, mul_add]
theorem dilate_comp_shift : (dilate (t F)).comp shift = taylor := weak_ext (Null.discrete F).ser.ser (by simp) (by simp [mul_add])
theorem shift_comp_map (φ : F →ₒ F') : shift.comp (map φ) = (map (map φ)).comp shift := weak_ext (Null.discrete F').ser.ser (by simp) (by simp)
protected theorem ValAt.shift (h : X ∈ Val a) : shift X ∈ ValAt 1 a := (rotate_mem_valAt_iff (by simp)).2 (by simpa using ValAt.taylor h)

theorem deforms_groupLaw : Deforms groupLaw (.id (Ser F)) := deforms_shift.subst _
instance {N : Null F} : Weak groupLaw N.ser.ser N.ser := by unfold groupLaw; infer_instance
@[simp] theorem groupLaw_C : groupLaw (C x) = C (C x) := by simp [groupLaw]
@[simp] theorem groupLaw_C_scalar (c : Scalar F) : groupLaw.scalar (C.scalar c) = C.scalar (C.scalar c) := by simp [groupLaw]

@[simp] theorem groupLaw_t : groupLaw.scalar (t F) = (1 + C.scalar (t F)) * (1 + t (Ser F)) - 1 := by simp [groupLaw]; ring

namespace Deforms
variable {φ : F →ₒ Ser F'} {ρ : F →ₒ F'} (d : Deforms φ ρ)
include d

theorem map_mem (a) (X : Ser F) (h : X ∈ Val a) : map φ X ∈ Val₂ 0 a := ⟨Val.map h, by simp [Val.series h, d.val]⟩
theorem under_eq_swap (h : X ∈ series F) : under φ X = Ser.swap (map φ X) := swapped_apply (Val₂.plane <| d.map_mem · · ·) h
theorem under_mem (h : X ∈ Val a) : under φ X ∈ Val₂ a 0 := d.under_eq_swap (Val.series h) ▸ Val₂.swap (d.map_mem a X h)

theorem coeff_under (h : X ∈ series F) : Ser.coeff i (Ser.coeff j (under φ X)) = Ser.coeff j (φ (Ser.coeff i X)) := by
  obtain ⟨_, v⟩ := exists_val h
  rw [d.under_eq_swap h, coeff_swap (Val₂.plane (d.map_mem _ X v)), coeff_map φ h]

theorem under_C : under φ (C x) = map C (φ x) := by simp [d.under_eq_swap, Val.series (d.val x)]
theorem under_C_scalar (c) : (under φ).scalar (C.scalar c) = (map C).scalar (φ.scalar c) := by simp [scalar_eq_iff, d.under_C]

theorem under_t : (under φ).scalar (t F) = C.scalar (t F') := by
  simpa [scalar_eq_iff, d.under_eq_swap] using swap_map_C (scalar_mem_series (s := t F'))

protected theorem under : Deforms (under φ) (map ρ) := .of_series (fun _ h => let ⟨_, v⟩ := exists_val h; (d.under_mem v).1)
  fun _ h => let ⟨_, v⟩ := exists_val h; ext (Val.series ((d.under_mem v).2 0)) (by simpa) (by simp [d.coeff_under, d.coeff, h])

theorem weak_under {N N'} [p : Weak φ (Null.ser N') N] : Weak (under φ) N'.ser.ser N.ser := ⟨fun ⟨⟨a, h⟩, k⟩ => ⟨⟨0, by simp [d.under.val]⟩, fun j =>
  ⟨⟨a, h.mono fun _ v => (d.under_mem v).2 j⟩, fun i => N'.of_sum {i} 1 (fun i => (p.maps (k i)).2 j) <| h.mono fun _ v => by
    simp [d.coeff_under (Val.series v)]⟩⟩⟩

end Deforms

instance {N : Null F} : Weak (under taylor) N.ser.ser.ser N.ser.ser := deforms_taylor.weak_under
instance {N : Null F} : Weak (under shift) N.ser.ser.ser N.ser.ser := deforms_shift.weak_under

theorem ValAt.coeff_under_taylor {X : Ser (Ser F)} {r} (h : X ∈ ValAt r a) : coeff j (under taylor X) ∈ ValAt r a :=
  ⟨(deforms_taylor.under_mem h.1).2 j, fun i => by rw [deforms_taylor.coeff_under (Val.series h.1)]; exact (Val₂.taylor (h.2 i)).2 j⟩

theorem under_comp_taylor : (under taylor).comp taylor = (map taylor).comp (taylor (F := F)) := weak_ext (Null.discrete F).ser.ser.ser
  (by simp [deforms_taylor.under_C]) (by simp [deforms_taylor.under_C_scalar, deforms_taylor.under_t, mul_right_comm])

theorem groupLaw_comp_taylor : groupLaw.comp taylor = (map taylor).comp (taylor (F := F)) :=
  weak_ext (Null.discrete F).ser.ser.ser (by simp) (by simp [mul_assoc])

end GaussianFoundations.Laurent.Ser
