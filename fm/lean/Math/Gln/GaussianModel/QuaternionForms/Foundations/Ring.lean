import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.RankComparison

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function
export GaussianFoundations (Site)

scoped notation "𝔖" => GaussianFoundations.Laurent.Sym

class NRing (R : Type) extends Ring R, MulSemiringAction 𝔖 R where
  lies (a : R) : Lies univ a
  commute {a b : R} : a ⫫ b → Commute a b

attribute [instance 80] NRing.toRing NRing.toMulSemiringAction

instance (priority := 90) {E : Type} [h : OpField E] : NRing E :=
  { toRing := h.toRing, toMulSemiringAction := h.toMulSemiringAction, lies := h.lies, commute := Apart.commute }

instance (priority := 80) instNominal_gaussianModel {R : Type} [NRing R] : Nominal R := ⟨NRing.lies⟩

variable {A B C : Type} [Ring A] [Ring B] [Ring C] [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 B] [MulSemiringAction 𝔖 C]
  {γ ι : Type*} [MulAction 𝔖 γ] {z : γ} {a b : A} {g : 𝔖}

theorem mul_apart (h : a ⫫ z) (k : b ⫫ z) : a * b ⫫ z := h.of₂ k (by simp +contextual)
theorem add_apart (h : a ⫫ z) (k : b ⫫ z) : a + b ⫫ z := h.of₂ k (by simp +contextual)
theorem sub_apart (h : a ⫫ z) (k : b ⫫ z) : a - b ⫫ z := h.of₂ k (by simp +contextual [smul_sub])
theorem neg_apart (h : a ⫫ z) : -a ⫫ z := h.of (by simp +contextual)
theorem pow_apart {n : ℕ} (h : a ⫫ z) : a ^ n ⫫ z := h.of (by simp +contextual [smul_pow'])
@[simp] theorem one_apart [Nominal γ] : (1 : A) ⫫ z := .of_fixed smul_one
@[simp] theorem zero_apart [Nominal γ] : (0 : A) ⫫ z := .of_fixed smul_zero

theorem sum_apart [Nominal γ] {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, f i ⫫ z) : ∑ i ∈ s, f i ⫫ z :=
  Finset.sum_induction f (· ⫫ z) (fun _ _ => add_apart) zero_apart h

structure NHom (A B : Type) [Ring A] [Ring B] [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 B] extends A →+* B where
  map_smul' (g : 𝔖) (a : A) : toRingHom (g • a) = g • toRingHom a

@[inherit_doc] scoped infixr:25 " →ᵣ " => NHom

namespace NHom

instance instFunLike : FunLike (A →ᵣ B) A B := ⟨fun φ => φ.toRingHom, fun ⟨_, _⟩ ⟨_, _⟩ h => by congr; exact DFunLike.coe_injective h⟩

instance : RingHomClass (A →ᵣ B) A B where
  map_add φ := map_add φ.toRingHom
  map_zero φ := map_zero φ.toRingHom
  map_mul φ := map_mul φ.toRingHom
  map_one φ := map_one φ.toRingHom

instance : MulActionHomClass (A →ᵣ B) 𝔖 A B := ⟨map_smul'⟩

variable (φ : A →ᵣ B) (ψ : B →ᵣ C)

@[ext] theorem ext {φ ψ : A →ᵣ B} (h : ∀ a, φ a = ψ a) : φ = ψ := DFunLike.ext _ _ h
@[simp] theorem coe_mk (f : A →+* B) (h) : ⇑(mk f h) = f := rfl
@[simp] theorem coe_toRingHom : ⇑φ.toRingHom = φ := rfl
theorem apart (h : a ⫫ z) : φ a ⫫ z := h.of fun g e => by rw [← map_smul, e]
theorem lies {S} (h : Lies S a) : Lies S (φ a) := h.of fun g e => by rw [← map_smul, e]

variable (A) in
protected def id : A →ᵣ A := ⟨.id A, fun _ _ => rfl⟩

def comp (ψ : B →ᵣ C) (φ : A →ᵣ B) : A →ᵣ C := ⟨ψ.toRingHom.comp φ.toRingHom, by simp⟩

@[simp] theorem id_apply : NHom.id A a = a := rfl
@[simp] theorem comp_apply : ψ.comp φ a = ψ (φ a) := rfl
@[simp] theorem id_comp : (NHom.id B).comp φ = φ := rfl
@[simp] theorem comp_id : φ.comp (.id A) = φ := rfl
theorem comp_assoc {D : Type} [Ring D] [MulSemiringAction 𝔖 D] (χ : C →ᵣ D) : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

def Serves : Prop := ∀ (g : 𝔖) (T : Set Site) (x : ℕ → B), T.Countable → (∀ s ∈ T, g s = s) →
  ∃ θ : A, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, φ θ * x n = g • x n * φ θ

end NHom

def _root_.GaussianFoundations.Laurent.OpHom.toNHom {E F : Type} [OpField E] [OpField F] (φ : E →ₒ F) : E →ᵣ F := ⟨φ.toRingHom, φ.map_smul'⟩

@[simp] theorem coe_toNHom {E F : Type} [OpField E] [OpField F] (φ : E →ₒ F) : ⇑φ.toNHom = φ := rfl

structure Act (A B : Type) [Ring A] [Ring B] [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 B] extends A →ₙ+* B where
  exists_sites : ∃ S : Set Site, S.Countable ∧ ∀ g : 𝔖, (∀ s ∈ S, g s = s) → ∀ a, toNonUnitalRingHom (g • a) = g • toNonUnitalRingHom a

namespace Act

instance instFunLike : FunLike (Act A B) A B := ⟨fun ρ => ρ.toNonUnitalRingHom, fun ⟨_, _⟩ ⟨_, _⟩ h => by congr; exact DFunLike.coe_injective h⟩

instance : NonUnitalRingHomClass (Act A B) A B where
  map_add ρ := map_add ρ.toNonUnitalRingHom
  map_zero ρ := map_zero ρ.toNonUnitalRingHom
  map_mul ρ := map_mul ρ.toNonUnitalRingHom

variable {ρ : Act A B} {τ : Act B C}

@[ext] theorem ext {ρ τ : Act A B} (h : ∀ a, ρ a = τ a) : ρ = τ := DFunLike.ext _ _ h
@[simp] theorem coe_mk (f : A →ₙ+* B) (h) : ⇑(mk f h) = f := rfl
@[simp] theorem coe_toNonUnitalRingHom : ⇑ρ.toNonUnitalRingHom = ρ := rfl

instance : SMul 𝔖 (Act A B) where
  smul g ρ := ⟨⟨⟨fun a => g • ρ (g⁻¹ • a), by simp⟩, by simp, by simp⟩, by
    obtain ⟨S, c, e⟩ := ρ.exists_sites
    refine ⟨g '' S, c.image _, fun h f a => ?_⟩
    have := e (g⁻¹ * h * g) (fun s m => by simp [f _ (mem_image_of_mem g m)]) (g⁻¹ • a)
    change g • ρ (g⁻¹ • h • a) = h • g • ρ (g⁻¹ • a)
    simpa [mul_smul] using congrArg (g • ·) this⟩

theorem smul_apply : (g • ρ) a = g • ρ (g⁻¹ • a) := rfl
@[simp] theorem smul_apply_smul : (g • ρ) (g • a) = g • ρ a := by simp [smul_apply]

instance : MulAction 𝔖 (Act A B) where
  one_smul _ := by ext; simp [smul_apply]
  mul_smul _ _ _ := by ext; simp [smul_apply, mul_smul]

theorem smul_eq_iff : g • ρ = ρ ↔ ∀ a, ρ (g • a) = g • ρ a :=
  ⟨fun e a => by rw [← smul_apply_smul, e], fun e => ext fun a => by rw [smul_apply, ← e, smul_inv_smul]⟩

instance : Nominal (Act A B) := ⟨fun ρ => let ⟨S, c, e⟩ := ρ.exists_sites; ⟨S, subset_univ _, c, fun g f => smul_eq_iff.2 (e g f)⟩⟩

theorem apply_apart (h : ρ ⫫ z) (k : a ⫫ z) : ρ a ⫫ z := h.of₂ k fun g e f => by rw [← smul_apply_smul, e, f]

def comp (τ : Act B C) (ρ : Act A B) : Act A C := ⟨τ.toNonUnitalRingHom.comp ρ.toNonUnitalRingHom, by
  obtain ⟨S, c, l⟩ := exists_lies (τ, ρ)
  refine ⟨S, c, fun g f a => ?_⟩
  simp [smul_eq_iff.1 ((lies_prod.1 l).1.fixed f), smul_eq_iff.1 ((lies_prod.1 l).2.fixed f)]⟩

@[simp] theorem comp_apply : τ.comp ρ a = τ (ρ a) := rfl
@[simp] theorem smul_comp : g • τ.comp ρ = (g • τ).comp (g • ρ) := by ext; simp [smul_apply]
theorem comp_apart (h : τ ⫫ z) (k : ρ ⫫ z) : τ.comp ρ ⫫ z := h.of₂ k (by simp +contextual)

class Unital (ρ : Act A B) : Prop where
  one : ρ 1 = 1

@[simp] theorem map_one (ρ : Act A B) [h : ρ.Unital] : ρ 1 = 1 := h.one
instance [τ.Unital] [ρ.Unital] : (τ.comp ρ).Unital := ⟨by simp⟩
def toRingHom (ρ : Act A B) [ρ.Unital] : A →+* B := { ρ.toNonUnitalRingHom with map_one' := ρ.map_one }
@[simp] theorem coe_toRingHom [ρ.Unital] : ⇑ρ.toRingHom = ρ := rfl

end Act

def NHom.toAct (φ : A →ᵣ B) : Act A B := ⟨φ.toRingHom, ∅, countable_empty, fun g _ => φ.map_smul' g⟩

@[simp] theorem NHom.coe_toAct (φ : A →ᵣ B) : ⇑φ.toAct = φ := rfl
instance (φ : A →ᵣ B) : φ.toAct.Unital := ⟨map_one φ⟩
@[simp] theorem NHom.smul_toAct (φ : A →ᵣ B) : g • φ.toAct = φ.toAct := Act.smul_eq_iff.2 (φ.map_smul' g)
@[simp] theorem NHom.toAct_apart [Nominal γ] {φ : A →ᵣ B} : φ.toAct ⫫ z := .of_fixed fun _ => φ.smul_toAct

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first
  | exact one_apart | exact zero_apart | exact NHom.toAct_apart | apply mul_apart | apply add_apart | apply sub_apart | apply neg_apart
  | apply pow_apart | apply NHom.apart | apply Act.apply_apart | apply Act.comp_apart | (apply sum_apart; intro _ _))

inductive IsPow (a : A) : ℕ → A → Prop
  | zero : IsPow a 0 1
  | succ {n b} (g : 𝔖) : IsPow a n b → b ⫫ g • a → IsPow a (n + 1) (b * g • a)

end QuaternionForms
