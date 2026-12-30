import Gln.GaussianModel.QuaternionForms.Rings.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function

variable {X Y : Type} [MulAction 𝔖 X] [MulAction 𝔖 Y]

instance nominal_sum [Nominal X] [Nominal Y] : Nominal (X ⊕ Y) := ⟨by rintro (x | x) <;> exact (Nominal.lies x).of (by simp)⟩

instance nominal_sigma {ι : Type} {X : ι → Type} [∀ i, MulAction 𝔖 (X i)] [∀ i, Nominal (X i)] : Nominal (Σ i, X i) :=
  ⟨fun ⟨_, x⟩ => (Nominal.lies x).of (by simp)⟩

namespace Presented

variable {A B : Type} [Ring A] [MulSemiringAction 𝔖 A] [NRing B] (P : ∀ (B : Type) [NRing B], (X →[𝔖] B) → Prop)

theorem lift_map (f : X →[𝔖] B) (g : 𝔖) (a : FreeRing X) : FreeRing.lift f (.map (g • ·) a) = g • FreeRing.lift f a := by
  induction a using FreeRing.induction_on <;> simp [*]

def con : RingCon (FreeRing X) where
  r a b := ∀ (B : Type) [NRing B] (f : X →[𝔖] B), P B f → FreeRing.lift f a = FreeRing.lift f b
  iseqv := ⟨fun _ _ _ _ _ => rfl, fun h B _ f p => (h B f p).symm, fun h k B _ f p => (h B f p).trans (k B f p)⟩
  add' h k B _ f p := by simp [h B f p, k B f p]
  mul' h k B _ f p := by simp [h B f p, k B f p]

def _root_.QuaternionForms.Presented : Type := (con P).Quotient

instance instRing : Ring (Presented P) := inferInstanceAs (Ring (con P).Quotient)
def mk : FreeRing X →+* Presented P := (con P).mk'
theorem mk_surjective : Surjective (mk P) := Quotient.mk_surjective

instance : SMul 𝔖 (Presented P) :=
  ⟨fun g => Quotient.map' (FreeRing.map (g • ·)) fun _ _ h B _ f p => by rw [lift_map, lift_map, h B f p]⟩

def gen (x : X) : Presented P := mk P (.of x)

variable {P}

def liftRing (f : X →[𝔖] B) (p : P B f) : Presented P →+* B := (con P).lift (FreeRing.lift f) fun _ _ h => h B f p

theorem ext_lift {a b : Presented P} (h : ∀ (B : Type) [NRing B] (f p), liftRing (B := B) f p a = liftRing f p b) : a = b := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := mk_surjective P a, mk_surjective P b; exact Quotient.sound h

@[simp] theorem liftRing_smul (f : X →[𝔖] B) (p : P B f) (g : 𝔖) (a) : liftRing f p (g • a) = g • liftRing f p a := by
  obtain ⟨a, rfl⟩ := mk_surjective P a; exact lift_map f g a

@[simp] theorem liftRing_gen (f : X →[𝔖] B) (p : P B f) (x) : liftRing f p (gen P x) = f x := FreeRing.lift_of ..

instance : MulSemiringAction 𝔖 (Presented P) where
  one_smul _ := ext_lift (by simp)
  mul_smul _ _ _ := ext_lift (by simp [mul_smul])
  smul_zero _ := ext_lift (by simp)
  smul_add _ _ _ := ext_lift (by simp)
  smul_one _ := ext_lift (by simp)
  smul_mul _ _ _ := ext_lift (by simp)

@[simp] theorem smul_gen (g : 𝔖) (x) : g • gen P x = gen P (g • x) := ext_lift (by simp)

theorem mem_of_gen {Q : Subring (Presented P)} (h : ∀ x, gen P x ∈ Q) (a) : a ∈ Q := by
  obtain ⟨a, rfl⟩ := mk_surjective P a
  induction a using FreeRing.induction_on <;> first | exact h _ | simp [*, add_mem, mul_mem]

def lift (f : X →[𝔖] B) (p : P B f) : Presented P →ᵣ B := ⟨liftRing f p, liftRing_smul f p⟩

instance [Nominal X] : NRing (Presented P) where
  lies := mem_of_gen (Q := onSites _ univ) fun x => (Nominal.lies x).of (by simp +contextual)
  commute h := ext_lift fun _ _ f p => by rw [map_mul, map_mul]; exact ((lift f p).apart ((lift f p).apart h.symm).symm).comm

def hom (u : A → X) (h : ∀ (B : Type) [NRing B] (f), P B f → ∃ φ : A →ᵣ B, ∀ a, f (u a) = φ a) : A →ᵣ Presented P where
  toFun a := gen P (u a)
  map_one' := ext_lift fun B _ f p => let ⟨φ, e⟩ := h B f p; by simp [e]
  map_zero' := ext_lift fun B _ f p => let ⟨φ, e⟩ := h B f p; by simp [e]
  map_mul' _ _ := ext_lift fun B _ f p => let ⟨φ, e⟩ := h B f p; by simp [e]
  map_add' _ _ := ext_lift fun B _ f p => let ⟨φ, e⟩ := h B f p; by simp [e]
  map_smul' _ _ := ext_lift fun B _ f p => let ⟨φ, e⟩ := h B f p; by simp [e]

end Presented
end QuaternionForms
