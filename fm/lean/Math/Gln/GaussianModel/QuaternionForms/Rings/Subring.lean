import Gln.GaussianModel.QuaternionForms.Rings.IndependentCopies

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function

variable {A B C : Type} [Ring A] [Ring B] [Ring C] [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 B] [MulSemiringAction 𝔖 C]
  {γ : Type*} [MulAction 𝔖 γ] {z : γ} {a : A} {g : 𝔖}

variable (A) in
structure NSubring extends Subring A where
  smul_mem' (g : 𝔖) {a : A} : a ∈ toSubring → g • a ∈ toSubring

namespace NSubring

instance : SetLike (NSubring A) A := ⟨fun P => P.toSubring, fun ⟨_, _⟩ ⟨_, _⟩ h => by congr; exact SetLike.coe_injective h⟩
instance : PartialOrder (NSubring A) := .ofSetLike (NSubring A) A

instance : SubringClass (NSubring A) A where
  mul_mem {P} := P.toSubring.mul_mem
  one_mem P := P.toSubring.one_mem
  add_mem {P} := P.toSubring.add_mem
  zero_mem P := P.toSubring.zero_mem
  neg_mem {P} := P.toSubring.neg_mem

variable {P Q : NSubring A} {s : Set A}

@[ext] theorem ext (h : ∀ a, a ∈ P ↔ a ∈ Q) : P = Q := SetLike.ext h
@[simp] theorem mem_mk {P : Subring A} {h} : a ∈ mk P h ↔ a ∈ P := .rfl
@[simp] theorem mem_toSubring : a ∈ P.toSubring ↔ a ∈ P := .rfl
@[simp] theorem smul_mem_iff : g • a ∈ P ↔ a ∈ P := ⟨fun h => by simpa using P.smul_mem' g⁻¹ h, P.smul_mem' g⟩

instance : InfSet (NSubring A) := ⟨fun s => ⟨⨅ P ∈ s, P.toSubring, by simp [Subring.mem_iInf]⟩⟩

@[simp] theorem mem_sInf {s : Set (NSubring A)} : a ∈ sInf s ↔ ∀ P ∈ s, a ∈ P := mem_mk.trans (by simp [Subring.mem_iInf])

instance instCompleteLattice : CompleteLattice (NSubring A) where
  __ := completeLatticeOfInf (NSubring A) fun _ => ⟨fun P m _ h => mem_sInf.1 h P m, fun _ h _ x => mem_sInf.2 fun _ m => h m x⟩
  top := ⟨⊤, by simp⟩
  le_top _ _ _ := trivial

@[simp] theorem mem_top : a ∈ (⊤ : NSubring A) := trivial

def closure (s : Set A) : NSubring A := sInf {P | s ⊆ P}

theorem subset_closure : s ⊆ closure s := fun _ h => mem_sInf.2 fun _ m => m h
@[simp] theorem closure_le : closure s ≤ P ↔ s ⊆ P := ⟨subset_closure.trans, fun h => sInf_le h⟩

theorem toSubring_closure (h : ∀ g : 𝔖, ∀ a ∈ s, g • a ∈ s) : (closure s).toSubring = .closure s :=
  le_antisymm (closure_le (P := ⟨.closure s, fun g _ m => (Subring.closure_le (t := .comap (MulSemiringAction.toRingHom 𝔖 A g) (.closure s))).2
    (fun a m => Subring.subset_closure (h g a m)) m⟩).2 Subring.subset_closure) (Subring.closure_le.2 subset_closure)

instance : SMul 𝔖 P := ⟨fun g a => ⟨g • a.1, by simp⟩⟩

@[simp, norm_cast] theorem coe_smul (a : P) : ((g • a : P) : A) = g • (a : A) := rfl

instance : MulSemiringAction 𝔖 P where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  smul_one _ := by ext; simp
  smul_mul _ _ _ := by ext; simp

def incl (P : NSubring A) : P →ᵣ A := ⟨SubringClass.subtype P, fun _ _ => rfl⟩

@[simp] theorem incl_apply (a : P) : P.incl a = a := rfl
@[simp] theorem lies_coe {S} {a : P} : Lies S (a : A) ↔ Lies S a := P.incl.lies_iff Subtype.val_injective
@[simp] theorem coe_apart_iff {a : P} : (a : A) ⫫ z ↔ a ⫫ z := P.incl.apart_iff Subtype.val_injective

instance [Nominal A] : Nominal P := ⟨fun _ => lies_coe.1 (Nominal.lies _)⟩

instance {R : Type} [NRing R] (P : NSubring R) : NRing P where
  lies _ := lies_coe.1 (Nominal.lies _)
  commute h := Subtype.ext (coe_apart_iff.2 (coe_apart_iff.2 h).symm).symm.comm

end NSubring

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply NSubring.coe_apart_iff.2)

namespace NHom
variable (φ : A →ᵣ B)

def range : NSubring B := ⟨φ.toRingHom.range, fun g _ ⟨a, e⟩ => ⟨g • a, by simp [← e]⟩⟩
def preimage (P : NSubring B) : NSubring A := ⟨P.toSubring.comap φ.toRingHom, by simp⟩
def eqLocus (ψ : A →ᵣ B) : NSubring A := ⟨φ.toRingHom.eqLocus ψ.toRingHom, by simp⟩
def codRestrict (P : NSubring B) (h : ∀ a, φ a ∈ P) : A →ᵣ P := ⟨φ.toRingHom.codRestrict P h, fun g a => Subtype.ext (map_smul φ g a)⟩

@[simp] theorem mem_range {b} : b ∈ φ.range ↔ ∃ a, φ a = b := .rfl
@[simp] theorem mem_preimage {P} : a ∈ φ.preimage P ↔ φ a ∈ P := .rfl
@[simp] theorem mem_eqLocus {ψ} : a ∈ φ.eqLocus ψ ↔ φ a = ψ a := .rfl
@[simp] theorem coe_codRestrict (P h) : (φ.codRestrict P h a : B) = φ a := rfl

theorem exists_descend (s : Surjective φ) (ψ : A →ᵣ C) (h : ∀ a, φ a = 0 → ψ a = 0) : ∃ χ : B →ᵣ C, ∀ a, χ (φ a) = ψ a := by
  obtain ⟨χ, e⟩ : ∃ χ : B →+* C, ∀ a, χ (φ a) = ψ a :=
    ⟨φ.toRingHom.liftOfSurjective s ⟨ψ.toRingHom, h⟩, φ.toRingHom.liftOfRightInverse_comp_apply _ _ _⟩
  exact ⟨⟨χ, fun g => s.forall.2 fun a => by rw [← map_smul, e, e, map_smul]⟩, e⟩

end NHom

class HasConst (R : Type) [NRing R] : Prop where
  out : ∃ (k : Type) (_ : OpField k) (c : k →ᵣ R), c.Serves

theorem serves_id (E : Type) [OpField E] : (NHom.id E).Serves := OpField.swaps

instance (priority := 90) {E : Type} [OpField E] : HasConst E := ⟨E, _, _, serves_id E⟩

theorem NHom.Serves.of_comp {φ : A →ᵣ B} {ψ : B →ᵣ C} (h : (ψ.comp φ).Serves) : ψ.Serves := fun g T x c f =>
  let ⟨θ, u, l, e⟩ := h g T x c f; ⟨φ θ, u.map φ, φ.lies l, e⟩

theorem NHom.Serves.comp_surjective {φ : A →ᵣ B} {ψ : B →ᵣ C} (h : φ.Serves) (s : Surjective ψ) : (ψ.comp φ).Serves := fun g T x c f => by
  obtain ⟨x, rfl⟩ := s.comp_left x
  obtain ⟨θ, u, l, e⟩ := h g T x c f
  exact ⟨θ, u, l, fun n => by simpa using congrArg ψ (e n)⟩

theorem HasConst.serves (R : Type) [NRing R] [h : HasConst R] : (NHom.id R).Serves := let ⟨_, _, c, s⟩ := h.out; .of_comp (φ := c) s

end QuaternionForms
