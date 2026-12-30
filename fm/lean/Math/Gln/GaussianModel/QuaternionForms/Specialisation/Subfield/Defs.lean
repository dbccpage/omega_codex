import Gln.GaussianModel.QuaternionForms.Foundations.ValuedField

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function

structure CSubring (L : Type) [CField L] extends Subring L where
  const_le : consts L ≤ toSubring
  smul_mem' (g : 𝔖) {a : L} : a ∈ toSubring → g • a ∈ toSubring

structure ConstSubfield (L : Type) [CField L] extends CSubring L where
  isClosed' : IsClosed (toSubring : Set L)
  inverse_mem' {a : L} : a ∈ toSubring → Ring.inverse a ∈ toSubring

variable {L : Type} [CField L] {a : L} {γ : Type*} [MulAction 𝔖 γ] {z : γ}

namespace CSubring

instance : SetLike (CSubring L) L := ⟨fun R => R.toSubring, fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by congr; exact SetLike.coe_injective h⟩
instance : PartialOrder (CSubring L) := .ofSetLike _ L

instance : SubringClass (CSubring L) L where
  mul_mem {R} := R.toSubring.mul_mem
  one_mem R := R.toSubring.one_mem
  add_mem {R} := R.toSubring.add_mem
  zero_mem R := R.toSubring.zero_mem
  neg_mem {R} := R.toSubring.neg_mem

variable (R : CSubring L)

@[ext] theorem ext {R S : CSubring L} (h : ∀ a, a ∈ R ↔ a ∈ S) : R = S := SetLike.ext h
@[simp] theorem mem_toSubring : a ∈ R.toSubring ↔ a ∈ R := .rfl
@[simp] theorem mem_mk {S : Subring L} {h k} : a ∈ mk S h k ↔ a ∈ S := .rfl
theorem const_mem (h : a ∈ consts L) : a ∈ R := R.const_le h
@[simp] theorem coe_const_mem (c : Const L) : (c : L) ∈ R := R.const_le c.mem
theorem smul_mem (g : 𝔖) (h : a ∈ R) : g • a ∈ R := R.smul_mem' g h
@[simp] theorem smul_mem_iff (g : 𝔖) : g • a ∈ R ↔ a ∈ R := ⟨fun h => by simpa using R.smul_mem g⁻¹ h, R.smul_mem g⟩

def Ty : Type := R.toSubring

variable {R}

namespace Ty

instance instRing : Ring R.Ty := inferInstanceAs (Ring R.toSubring)
@[coe] def val (c : R.Ty) : L := c.1
instance : CoeOut R.Ty L := ⟨val⟩
def mk (a : L) (h : a ∈ R) : R.Ty := ⟨a, h⟩

variable (c d : R.Ty)

@[simp] theorem mem : (c : L) ∈ R := c.2
@[ext] theorem ext {c d : R.Ty} (h : (c : L) = d) : c = d := Subtype.ext h
@[simp, norm_cast] theorem coe_inj {c d : R.Ty} : (c : L) = d ↔ c = d := Ty.ext_iff.symm
@[simp] theorem coe_mk (h : a ∈ R) : (mk a h : L) = a := rfl
@[simp, norm_cast] theorem coe_zero : ((0 : R.Ty) : L) = 0 := rfl
@[simp, norm_cast] theorem coe_one : ((1 : R.Ty) : L) = 1 := rfl
@[simp, norm_cast] theorem coe_add : ((c + d : R.Ty) : L) = c + d := rfl
@[simp, norm_cast] theorem coe_sub : ((c - d : R.Ty) : L) = c - d := rfl
@[simp, norm_cast] theorem coe_neg : ((-c : R.Ty) : L) = -c := rfl
@[simp, norm_cast] theorem coe_mul : ((c * d : R.Ty) : L) = c * d := rfl
@[simp, norm_cast] theorem coe_pow (n : ℕ) : ((c ^ n : R.Ty) : L) = (c : L) ^ n := rfl
instance : CanLift L R.Ty val (· ∈ R) := ⟨fun a h => ⟨mk a h, rfl⟩⟩
instance : SMul 𝔖 R.Ty := ⟨fun g c => mk (g • (c : L)) (by simp)⟩
@[simp, norm_cast] theorem coe_smul (g : 𝔖) : ((g • c : R.Ty) : L) = g • (c : L) := rfl

instance : MulSemiringAction 𝔖 R.Ty where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  smul_one _ := by ext; simp
  smul_mul _ _ _ := by ext; simp

variable {c}

@[simp] theorem lies_coe {S} : Lies S (c : L) ↔ Lies S c := by simp only [Lies, Ty.ext_iff, coe_smul]
@[simp] theorem coe_apart_iff : (c : L) ⫫ z ↔ c ⫫ z := by simp only [Apart, lies_coe]
theorem coe_apart (h : c ⫫ z) : (c : L) ⫫ z := coe_apart_iff.2 h

instance : NRing R.Ty where
  lies _ := lies_coe.1 (Nominal.lies _)
  commute h := ext (coe_apart (coe_apart h).symm).symm.commute

end Ty

variable (R)

def incl : R.Ty →ᵣ L := ⟨R.toSubring.subtype, fun _ _ => rfl⟩
def ofConst : Const L →ᵣ R.Ty := ⟨Subring.inclusion R.const_le, fun _ _ => rfl⟩

def lift {A : Type} [Ring A] [MulSemiringAction 𝔖 A] (φ : A →ᵣ L) (h : ∀ a, φ a ∈ R) : A →ᵣ R.Ty :=
  ⟨φ.toRingHom.codRestrict R.toSubring h, fun g a => Ty.ext (map_smul φ g a)⟩

@[simp] theorem incl_apply (c : R.Ty) : R.incl c = c := rfl
@[simp] theorem coe_ofConst (c : Const L) : (R.ofConst c : L) = c := rfl
@[simp] theorem coe_lift {A : Type} [Ring A] [MulSemiringAction 𝔖 A] (φ : A →ᵣ L) (h a) : (R.lift φ h a : L) = φ a := rfl

theorem serves : R.ofConst.Serves := fun g T x c f =>
  let ⟨θ, m, u, l, e⟩ := CField.swaps_const g T (fun n => (x n : L)) c f
  ⟨.mk θ m, Const.isUnit_coe.1 u, Const.lies_coe.1 l, fun n => Ty.ext (e n)⟩

end CSubring

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply CSubring.Ty.coe_apart)

namespace ConstSubfield

instance : SetLike (ConstSubfield L) L := ⟨fun K => K.toCSubring, fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by congr; exact SetLike.coe_injective h⟩
instance : PartialOrder (ConstSubfield L) := .ofSetLike _ L

instance : SubringClass (ConstSubfield L) L where
  mul_mem {K} := K.toSubring.mul_mem
  one_mem K := K.toSubring.one_mem
  add_mem {K} := K.toSubring.add_mem
  zero_mem K := K.toSubring.zero_mem
  neg_mem {K} := K.toSubring.neg_mem

variable (K : ConstSubfield L) {s : Set L}

@[ext] theorem ext {K K' : ConstSubfield L} (h : ∀ a, a ∈ K ↔ a ∈ K') : K = K' := SetLike.ext h
@[simp] theorem mem_toCSubring : a ∈ K.toCSubring ↔ a ∈ K := .rfl
@[simp] theorem mem_mk {R : CSubring L} {h k} : a ∈ mk R h k ↔ a ∈ R := .rfl
theorem const_mem (h : a ∈ consts L) : a ∈ K := K.const_le h
@[simp] theorem coe_const_mem (c : Const L) : (c : L) ∈ K := K.const_le c.mem
theorem smul_mem (g : 𝔖) (h : a ∈ K) : g • a ∈ K := K.smul_mem' g h
@[simp] theorem smul_mem_iff (g : 𝔖) : g • a ∈ K ↔ a ∈ K := K.toCSubring.smul_mem_iff g
theorem inverse_mem (h : a ∈ K) : Ring.inverse a ∈ K := K.inverse_mem' h
theorem isClosed : IsClosed (K : Set L) := K.isClosed'

def adjoin (s : Set L) : ConstSubfield L where
  carrier := {a | ∀ K : ConstSubfield L, s ⊆ K → a ∈ K}
  mul_mem' h k K l := mul_mem (h K l) (k K l)
  one_mem' K _ := one_mem K
  add_mem' h k K l := add_mem (h K l) (k K l)
  zero_mem' K _ := zero_mem K
  neg_mem' h K l := neg_mem (h K l)
  const_le _ h K _ := K.const_mem h
  smul_mem' g _ h K l := K.smul_mem g (h K l)
  isClosed' := show IsClosed {a | ∀ K : ConstSubfield L, s ⊆ K → a ∈ K} by
    simp only [ofPred_forall]; exact isClosed_iInter fun K => isClosed_iInter fun _ => K.isClosed
  inverse_mem' h K l := K.inverse_mem (h K l)

theorem subset_adjoin : s ⊆ adjoin s := fun _ h _ l => l h
@[simp] theorem adjoin_le {K : ConstSubfield L} : adjoin s ≤ K ↔ s ⊆ K := ⟨subset_adjoin.trans, fun l _ h => h K l⟩

variable (L) in
def gi : GaloisInsertion (adjoin (L := L)) (↑) := GaloisConnection.toGaloisInsertion (fun _ _ => adjoin_le) fun _ => subset_adjoin

instance instCompleteLattice : CompleteLattice (ConstSubfield L) := (gi L).liftCompleteLattice

@[simp] theorem mem_top : a ∈ (⊤ : ConstSubfield L) := (le_top : adjoin {a} ≤ ⊤) (subset_adjoin rfl)
@[simp] theorem mem_inf {K K' : ConstSubfield L} : a ∈ K ⊓ K' ↔ a ∈ K ∧ a ∈ K' := Set.ext_iff.1 (gi L).gc.u_inf a
@[simp] theorem mem_iInf {I : Sort*} {K : I → ConstSubfield L} : a ∈ ⨅ i, K i ↔ ∀ i, a ∈ K i := (Set.ext_iff.1 (gi L).gc.u_iInf a).trans mem_iInter
theorem adjoin_mono : Monotone (adjoin (L := L)) := (gi L).gc.monotone_l

end ConstSubfield

end QuaternionForms
