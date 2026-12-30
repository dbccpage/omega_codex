import Gln.GaussianModel.QuaternionForms.Rings.Tensor.Presentation

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function

variable {ι σ A B R₁ R₂ : Type} {R : ι → Type} [NRing A] [NRing B] [NRing R₁] [NRing R₂] [∀ i, NRing (R i)]
  {D : Type} [Ring D] [MulSemiringAction 𝔖 D]

def RTensor.Rel (c : ∀ i, A →ᵣ R i) (B : Type) [NRing B] (f : (A ⊕ Σ i, R i) →[𝔖] B) : Prop :=
  ∃ (β : A →ᵣ B) (φ : ∀ i, R i →ᵣ B), (∀ i a, φ i (c i a) = β a) ∧ (∀ a, f (.inl a) = β a) ∧ ∀ i r, f (.inr ⟨i, r⟩) = φ i r

def RTensor (c : ∀ i, A →ᵣ R i) : Type := Presented (RTensor.Rel c)

namespace RTensor
variable (c : ∀ i, A →ᵣ R i)

instance : NRing (RTensor c) := inferInstanceAs (NRing (Presented (Rel c)))
def base : A →ᵣ RTensor c := Presented.hom (P := Rel c) .inl fun _ _ _ ⟨β, _, _, e, _⟩ => ⟨β, e⟩
def inj (i) : R i →ᵣ RTensor c := Presented.hom (P := Rel c) (.inr ⟨i, ·⟩) fun _ _ _ ⟨_, φ, _, _, e⟩ => ⟨φ i, e i⟩

@[simp] theorem inj_base (i a) : inj c i (c i a) = base c a := Presented.ext_lift fun _ _ f p =>
  (Presented.liftRing_gen f p _).trans (.trans (by obtain ⟨β, φ, h, e, k⟩ := p; rw [e, k, h]) (Presented.liftRing_gen f p _).symm)

@[simp] theorem inj_comp (i) : (inj c i).comp (c i) = base c := NHom.ext (inj_base c i)

variable {c}

def lift (β : A →ᵣ B) (φ : ∀ i, R i →ᵣ B) (h : ∀ i a, φ i (c i a) = β a) : RTensor c →ᵣ B :=
  Presented.lift (P := Rel c) ⟨Sum.elim β fun r => φ r.1 r.2, fun g => Sum.rec (map_smul β g) fun r => map_smul (φ r.1) g r.2⟩ ⟨β, φ, h, fun _ => rfl, fun _ _ => rfl⟩

variable (β : A →ᵣ B) (φ : ∀ i, R i →ᵣ B) (h : ∀ i a, φ i (c i a) = β a)

@[simp] theorem lift_base (a) : lift β φ h (base c a) = β a := FreeRing.lift_of _ _
@[simp] theorem lift_inj (i r) : lift β φ h (inj c i r) = φ i r := FreeRing.lift_of _ _
@[simp] theorem lift_comp_base : (lift β φ h).comp (base c) = β := NHom.ext (by simp)
@[simp] theorem lift_comp_inj (i) : (lift β φ h).comp (inj c i) = φ i := NHom.ext (by simp)

theorem mem {Q : Subring (RTensor c)} (b : ∀ a, base c a ∈ Q) (j : ∀ i r, inj c i r ∈ Q) (x) : x ∈ Q :=
  Presented.mem_of_gen (P := Rel c) (Q := Q) (Sum.rec b fun r => j r.1 r.2) x

@[ext high] theorem hom_ext {ψ χ : RTensor c →ᵣ D} (b : ∀ a, ψ (base c a) = χ (base c a)) (j : ∀ i r, ψ (inj c i r) = χ (inj c i r)) : ψ = χ :=
  NHom.ext (mem (Q := (ψ.eqLocus χ).toSubring) b j)

attribute [irreducible] base inj lift

end RTensor

def RTensor₂.Rel (c : A →ᵣ R₁) (d : A →ᵣ R₂) (B : Type) [NRing B] (f : R₁ ⊕ R₂ →[𝔖] B) : Prop :=
  ∃ (φ : R₁ →ᵣ B) (ψ : R₂ →ᵣ B), (∀ a, φ (c a) = ψ (d a)) ∧ (∀ r, f (.inl r) = φ r) ∧ ∀ r, f (.inr r) = ψ r

def RTensor₂ (c : A →ᵣ R₁) (d : A →ᵣ R₂) : Type := Presented (RTensor₂.Rel c d)

namespace RTensor₂
variable (c : A →ᵣ R₁) (d : A →ᵣ R₂)

instance : NRing (RTensor₂ c d) := inferInstanceAs (NRing (Presented (Rel c d)))
def inl : R₁ →ᵣ RTensor₂ c d := Presented.hom (P := Rel c d) .inl fun _ _ _ ⟨φ, _, _, e, _⟩ => ⟨φ, e⟩
def inr : R₂ →ᵣ RTensor₂ c d := Presented.hom (P := Rel c d) .inr fun _ _ _ ⟨_, ψ, _, _, e⟩ => ⟨ψ, e⟩

theorem inl_eq_inr (a) : inl c d (c a) = inr c d (d a) := Presented.ext_lift fun _ _ f p =>
  (Presented.liftRing_gen f p _).trans (.trans (by obtain ⟨φ, ψ, h, e, k⟩ := p; rw [e, k, h]) (Presented.liftRing_gen f p _).symm)

@[simp] theorem inr_base (a) : inr c d (d a) = inl c d (c a) := (inl_eq_inr c d a).symm

variable {c d}

def lift (φ : R₁ →ᵣ B) (ψ : R₂ →ᵣ B) (h : ∀ a, φ (c a) = ψ (d a)) : RTensor₂ c d →ᵣ B :=
  Presented.lift (P := Rel c d) ⟨Sum.elim φ ψ, by simp⟩ ⟨φ, ψ, h, fun _ => rfl, fun _ => rfl⟩

variable (φ : R₁ →ᵣ B) (ψ : R₂ →ᵣ B) (h : ∀ a, φ (c a) = ψ (d a))

@[simp] theorem lift_inl (r) : lift φ ψ h (inl c d r) = φ r := FreeRing.lift_of _ _
@[simp] theorem lift_inr (r) : lift φ ψ h (inr c d r) = ψ r := FreeRing.lift_of _ _
@[simp] theorem lift_comp_inl : (lift φ ψ h).comp (inl c d) = φ := NHom.ext (by simp)
@[simp] theorem lift_comp_inr : (lift φ ψ h).comp (inr c d) = ψ := NHom.ext (by simp)

theorem mem {Q : Subring (RTensor₂ c d)} (l : ∀ r, inl c d r ∈ Q) (r : ∀ r, inr c d r ∈ Q) (x) : x ∈ Q :=
  Presented.mem_of_gen (P := Rel c d) (Q := Q) (Sum.rec l r) x

@[ext high] theorem hom_ext {ψ χ : RTensor₂ c d →ᵣ D} (l : ∀ r, ψ (inl c d r) = χ (inl c d r)) (r : ∀ r, ψ (inr c d r) = χ (inr c d r)) : ψ = χ :=
  NHom.ext (mem (Q := (ψ.eqLocus χ).toSubring) l r)

attribute [irreducible] inl inr lift

end RTensor₂

variable (σ A) in
def ScalarPolynomialRing.Rel (B : Type) [NRing B] (f : (A ⊕ Σ _ : σ, Unit) →[𝔖] B) : Prop := ∃ β : A →ᵣ B, ∀ a, f (.inl a) = β a

variable (σ A) in
def ScalarPolynomialRing : Type := Presented (ScalarPolynomialRing.Rel σ A)

namespace ScalarPolynomialRing

instance : NRing (ScalarPolynomialRing σ A) := inferInstanceAs (NRing (Presented (Rel σ A)))
def C : A →ᵣ ScalarPolynomialRing σ A := Presented.hom (P := Rel σ A) .inl fun _ _ _ => id
def X (i : σ) : ScalarPolynomialRing σ A := Presented.gen (Rel σ A) (.inr ⟨i, ()⟩)

@[simp] theorem smul_X (g : 𝔖) (i : σ) : g • (X i : ScalarPolynomialRing σ A) = X i := Presented.smul_gen (P := Rel σ A) g _
@[simp] theorem X_apart {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ} {i : σ} : (X i : ScalarPolynomialRing σ A) ⫫ z := .of_fixed (by simp)

def lift (β : A →ᵣ B) (x : σ → B) (h : ∀ (g : 𝔖) i, g • x i = x i) : ScalarPolynomialRing σ A →ᵣ B :=
  Presented.lift (P := Rel σ A) ⟨Sum.elim β fun i => x i.1, fun g => Sum.rec (map_smul β g) fun i => (h g i.1).symm⟩ ⟨β, fun _ => rfl⟩

variable (β : A →ᵣ B) (x : σ → B) (h : ∀ (g : 𝔖) i, g • x i = x i)

@[simp] theorem lift_C (a) : lift β x h (C a) = β a := FreeRing.lift_of _ _
@[simp] theorem lift_X (i) : lift β x h (X i) = x i := FreeRing.lift_of _ _
@[simp] theorem lift_comp_C : (lift β x h).comp C = β := NHom.ext (by simp)

theorem mem {Q : Subring (ScalarPolynomialRing σ A)} (c : ∀ a, C a ∈ Q) (x : ∀ i, X i ∈ Q) (p) : p ∈ Q :=
  Presented.mem_of_gen (P := Rel σ A) (Q := Q) (Sum.rec c fun i => x i.1) p

@[ext high] theorem hom_ext {ψ χ : ScalarPolynomialRing σ A →ᵣ D} (c : ∀ a, ψ (C a) = χ (C a)) (x : ∀ i, ψ (X i) = χ (X i)) : ψ = χ :=
  NHom.ext (mem (Q := (ψ.eqLocus χ).toSubring) c x)

attribute [irreducible] C X lift

end ScalarPolynomialRing

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible exact ScalarPolynomialRing.X_apart)

end QuaternionForms
