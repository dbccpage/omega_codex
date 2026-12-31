import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.Independence

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology

class OpField (R : Type) extends Norm R, Ring R, MetricSpace R, MulSemiringAction Sym R where
  dist_eq (x y : R) : dist x y = ‖-x + y‖
  norm_one : ‖(1 : R)‖ = 1
  rank_mul_le_left (x y : R) : ‖x * y‖ ≤ ‖x‖
  rank_mul_le_right (x y : R) : ‖x * y‖ ≤ ‖y‖
  rank_add {e f : R} : e * e = e → f * f = f → e * f = 0 → f * e = 0 → ‖e + f‖ = ‖e‖ + ‖f‖
  regular (x : R) : ∃ y, x * y * x = x
  complete : CompleteSpace R
  lies (x : R) : Lies univ x
  tensor {x y : R} : x ⫫ y → x * y = y * x ∧ ‖x * y‖ = ‖x‖ * ‖y‖
  exists_fraction : ∃ x : R, 0 < ‖x‖ ∧ ‖x‖ < 1
  swaps (g : Sym) (T : Set Site) (x : ℕ → R) : T.Countable → (∀ s ∈ T, g s = s) → ∃ θ : R, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, θ * x n = g • x n * θ

export OpField (rank_mul_le_left rank_mul_le_right rank_add)

variable {R R' R'' : Type} [OpField R] [OpField R'] [OpField R''] {γ ι : Type*} [MulAction Sym γ] {z : γ} {x y e : R} {S : Set Site} {g : Sym}

instance (priority := 90) OpField.toNormed {E : Type} [h : OpField E] : NormedAddCommGroup E := { h with }
instance (priority := 90) instCompleteSpace_gaussianModel : CompleteSpace R := OpField.complete
instance (priority := 90) instNormOneClass_gaussianModel : NormOneClass R := ⟨OpField.norm_one⟩
instance (priority := 90) instNontrivial_gaussianModel : Nontrivial R := NormOneClass.nontrivial
instance : Nominal R := ⟨OpField.lies⟩

theorem rank_le_one (x : R) : ‖x‖ ≤ 1 := by simpa using rank_mul_le_left 1 x
theorem rank_mul_le_mid (a x b : R) : ‖a * x * b‖ ≤ ‖x‖ := (rank_mul_le_left ..).trans (rank_mul_le_right ..)

theorem rank_mul_sub_le (x y x' y' : R) : ‖x * y - x' * y'‖ ≤ ‖x - x'‖ + ‖y - y'‖ := by
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by noncomm_ring]
  exact norm_add_le_of_le (rank_mul_le_left ..) (rank_mul_le_right ..)

instance (priority := 90) instIsTopologicalRing_gaussianModel : IsTopologicalRing R where
  continuous_mul := LipschitzWith.continuous (K := 2) <| .of_dist_le_mul fun p q => by
    simp only [Prod.dist_eq]; simp only [dist_eq_norm]; have := rank_mul_sub_le p.1 p.2 q.1 q.2; push_cast; grind

theorem rank_unit_mul (h : IsUnit x) (y : R) : ‖x * y‖ = ‖y‖ :=
  (rank_mul_le_right ..).antisymm (by obtain ⟨u, rfl⟩ := h; simpa using rank_mul_le_right (u⁻¹).1 (u * y))

theorem rank_mul_unit (h : IsUnit x) (y : R) : ‖y * x‖ = ‖y‖ :=
  (rank_mul_le_left ..).antisymm (by obtain ⟨u, rfl⟩ := h; simpa using rank_mul_le_left (y * u) (u⁻¹).1)

theorem rank_one_sub (h : e * e = e) : ‖1 - e‖ = 1 - ‖e‖ := by
  have := rank_add (f := 1 - e) h (by simp [mul_sub, sub_mul, h]) (by simp [mul_sub, h]) (by simp [sub_mul, h])
  simp at this; linarith

theorem isUnit_iff_rank : IsUnit x ↔ ‖x‖ = 1 := by
  refine ⟨fun h => by simpa using rank_unit_mul h 1, fun h => ?_⟩
  obtain ⟨y, r⟩ := OpField.regular x
  have one {e : R} (i : e * e = e) (l : ‖x‖ ≤ ‖e‖) : e = 1 := (sub_eq_zero.1 (norm_le_zero_iff.1 (by rw [rank_one_sub i]; linarith))).symm
  exact ⟨⟨x, y, one (by rw [← mul_assoc, r]) (by simpa [r] using rank_mul_le_left (x * y) x),
    one (by rw [mul_assoc, ← mul_assoc x, r]) (by simpa [← mul_assoc, r] using rank_mul_le_right x (y * x))⟩, rfl⟩

@[simp] theorem rank_smul (g : Sym) (x : R) : ‖g • x‖ = ‖x‖ := by
  obtain ⟨θ, u, -, e⟩ := OpField.swaps g ∅ (fun _ => x) countable_empty (by simp)
  rw [← rank_mul_unit u, ← e 0, rank_unit_mul u]

instance : IsIsometricSMul Sym R := ⟨fun g => .of_dist_eq fun x y => by simp [dist_eq_norm, ← smul_sub]⟩

variable (R) in
def lying (S : Set Site) : Subring R where
  carrier := {x | Lies S x}
  zero_mem' := .of_fixed smul_zero
  one_mem' := .of_fixed smul_one
  add_mem' h k := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual)
  mul_mem' h k := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual)
  neg_mem' h := Lies.of h (by simp)

@[simp] theorem mem_lying : x ∈ lying R S ↔ Lies S x := .rfl

theorem isClosed_lying (S : Set Site) : IsClosed (lying R S : Set R) := IsSeqClosed.isClosed fun x _ h l =>
  (lies_pi.2 h).of fun g e => tendsto_nhds_unique (l.const_smul g) (l.congr fun n => (congrFun e n).symm)

namespace Apart

theorem commute (h : x ⫫ y) : Commute x y := (OpField.tensor h).1
theorem rank_mul (h : x ⫫ y) : ‖x * y‖ = ‖x‖ * ‖y‖ := (OpField.tensor h).2
theorem mul (h : x ⫫ z) (k : y ⫫ z) : x * y ⫫ z := h.of₂ k (by simp +contextual)
theorem add (h : x ⫫ z) (k : y ⫫ z) : x + y ⫫ z := h.of₂ k (by simp +contextual)
theorem sub (h : x ⫫ z) (k : y ⫫ z) : x - y ⫫ z := h.of₂ k (by simp +contextual [smul_sub])
theorem neg (h : x ⫫ z) : -x ⫫ z := h.of (by simp)
theorem pow {n : ℕ} (h : x ⫫ z) : x ^ n ⫫ z := h.of (by simp +contextual)
@[simp] theorem one [Nominal γ] : (1 : R) ⫫ z := .of_fixed smul_one
@[simp] theorem zero [Nominal γ] : (0 : R) ⫫ z := .of_fixed smul_zero

theorem sum [Nominal γ] {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, f i ⫫ z) : ∑ i ∈ s, f i ⫫ z :=
  Finset.sum_induction f (· ⫫ z) (fun _ _ => add) zero h

end Apart

variable (R) in
def Scalar : Type := lying R ∅

instance : Ring (Scalar R) := inferInstanceAs (Ring (lying R ∅))

instance : CommRing (Scalar R) where
  mul_comm a b := Subtype.ext (Lies.apart a.2 b.2 (by simp)).commute

instance : Algebra (Scalar R) R := RingHom.toAlgebra' (lying R ∅).subtype fun a x => (Lies.apart a.2 (Nominal.lies x) (by simp)).commute

@[simp] theorem smul_scalar (g : Sym) (a : Scalar R) : g • algebraMap (Scalar R) R a = algebraMap _ R a := Lies.fixed a.2 (by simp)
theorem exists_scalar (h : ∀ g : Sym, g • x = x) : ∃ a, algebraMap (Scalar R) R a = x := ⟨⟨x, .of_fixed h⟩, rfl⟩
@[simp] theorem Apart.scalar [Nominal γ] {a : Scalar R} : algebraMap _ R a ⫫ z := .of_fixed (by simp)

theorem rank_scalar {a : Scalar R} (h : a ≠ 0) : ‖algebraMap _ R a‖ = 1 := by
  obtain ⟨y, r⟩ := OpField.regular (algebraMap _ R a)
  have p : 0 < ‖algebraMap _ R a‖ := norm_pos_iff.2 fun e => h (Subtype.ext e)
  have := rank_mul_le_right y (algebraMap _ R a * algebraMap _ R a)
  rw [Apart.scalar.rank_mul, ← mul_assoc, ← Algebra.commutes a y, r] at this
  exact (rank_le_one _).antisymm (by nlinarith)

theorem Scalar.isField : IsField (Scalar R) := {
  exists_pair_ne := ⟨0, 1, fun e => zero_ne_one (α := R) (congrArg Subtype.val e)⟩
  mul_comm := mul_comm
  mul_inv_cancel := fun {a} h => by
    obtain ⟨u, e⟩ := isUnit_iff_rank.2 (rank_scalar h)
    have k : algebraMap _ R a * (u⁻¹).1 = 1 := by simp [← e]
    refine ⟨⟨(u⁻¹).1, .of_fixed fun g => (Units.inv_eq_of_mul_eq_one_right ?_).symm⟩, Subtype.ext k⟩
    simpa [e] using congrArg (g • ·) k }

open Classical in
instance : Field (Scalar R) where
  inv a := if h : a = 0 then 0 else (Scalar.isField.mul_inv_cancel h).choose
  exists_pair_ne := Scalar.isField.exists_pair_ne
  mul_inv_cancel _ h := by simpa [h] using (Scalar.isField.mul_inv_cancel h).choose_spec
  inv_zero := by simp
  nnqsmul := _
  qsmul := _

instance : SMulCommClass Sym (Scalar R) R := ⟨fun g a x => by simp [Algebra.smul_def]⟩

structure OpHom (R R' : Type) [OpField R] [OpField R'] extends R →+* R' where
  map_smul' (g : Sym) (x : R) : toRingHom (g • x) = g • toRingHom x
  norm_map' (x : R) : ‖toRingHom x‖ = ‖x‖

@[inherit_doc] scoped infixr:25 " →ₒ " => OpHom

namespace OpHom

instance instFunLike : FunLike (R →ₒ R') R R' := ⟨fun φ => φ.toRingHom, fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by congr; exact DFunLike.coe_injective h⟩

instance : RingHomClass (R →ₒ R') R R' where
  map_add φ := map_add φ.toRingHom
  map_zero φ := map_zero φ.toRingHom
  map_mul φ := map_mul φ.toRingHom
  map_one φ := map_one φ.toRingHom

instance : MulActionHomClass (R →ₒ R') Sym R R' := ⟨map_smul'⟩
instance : IsometryClass (R →ₒ R') R R' := ⟨fun φ => AddMonoidHomClass.isometry_of_norm φ φ.norm_map'⟩

variable (φ : R →ₒ R') (ψ : R' →ₒ R'')

@[ext] theorem ext {φ ψ : R →ₒ R'} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext _ _ h
@[simp] theorem coe_mk (f : R →+* R') (h k) : ⇑(mk f h k) = f := rfl
@[simp] theorem coe_toRingHom : ⇑φ.toRingHom = φ := rfl
@[simp] theorem rank_map (x : R) : ‖φ x‖ = ‖x‖ := φ.norm_map' x
theorem isometry : Isometry φ := IsometryClass.isometry φ
theorem injective : Injective φ := φ.isometry.injective
@[fun_prop] theorem continuous : Continuous φ := φ.isometry.continuous
theorem smul_eq_iff : g • φ x = φ x ↔ g • x = x := by rw [← map_smul, φ.injective.eq_iff]
@[simp] theorem lies_iff : Lies S (φ x) ↔ Lies S x := by simp only [Lies, smul_eq_iff]
@[simp] theorem apart_iff : φ x ⫫ z ↔ x ⫫ z := by simp [Apart]
theorem apart (h : x ⫫ z) : φ x ⫫ z := φ.apart_iff.2 h

protected def id (R : Type) [OpField R] : R →ₒ R := ⟨.id R, fun _ _ => rfl, fun _ => rfl⟩
def comp (ψ : R' →ₒ R'') (φ : R →ₒ R') : R →ₒ R'' := ⟨ψ.toRingHom.comp φ.toRingHom, by simp, by simp⟩

@[simp] theorem id_apply : OpHom.id R x = x := rfl
@[simp] theorem comp_apply : ψ.comp φ x = ψ (φ x) := rfl
@[simp] theorem id_comp : (OpHom.id R').comp φ = φ := rfl
@[simp] theorem comp_id : φ.comp (.id R) = φ := rfl
theorem comp_assoc {E : Type} [OpField E] (χ : R'' →ₒ E) : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

def scalar : Scalar R →+* Scalar R' := φ.toRingHom.restrict (lying R ∅) (lying R' ∅) fun _ => φ.lies_iff.2

@[simp] theorem algebraMap_scalar (a : Scalar R) : algebraMap _ R' (φ.scalar a) = φ (algebraMap _ R a) := rfl

end OpHom

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first
  | exact Apart.one | exact Apart.zero | exact Apart.scalar | apply Apart.mul | apply Apart.add | apply Apart.sub | apply Apart.neg
  | apply Apart.pow | apply OpHom.apart | (apply Apart.sum; intro _ _))

end GaussianFoundations.Laurent
