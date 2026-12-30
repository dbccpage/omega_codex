import Gln.Reciprocity.FontaineMazur.Boxes.FrobeniusModel

noncomputable section

open Real NumberField FontaineMazurTheory.Traces
open scoped NNReal

namespace FontaineMazurTheory.Boxes

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ}

variable (B Γ) in
structure AdicRep where
  M : Type
  [addCommGroup : AddCommGroup M]
  [module : Module B.Adic M]
  [free : Module.Free B.Adic M]
  [finite : Module.Finite B.Adic M]
  ρ : Representation B.Adic Γ M
  coarse : Subgroup Γ
  [normal : coarse.Normal]
  [finiteIndex : coarse.FiniteIndex]
  coarse_fixes : ∀ k ∈ coarse, ∀ f, ∃ f', ρ k f = f + B.gen • f'

namespace AdicRep

attribute [instance] addCommGroup module free finite normal finiteIndex

variable (L : AdicRep Γ B)

def rank : ℕ := Module.finrank B.Adic L.M

abbrev Reg (n : ℕ) := B.Level L.M n

def rep (n : ℕ) : Representation B.Adic Γ (L.Reg n) where
  toFun g := QuotSMulTop.map _ (L.ρ g)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp] theorem rep_mk (n : ℕ) (g : Γ) (f : L.M) :
    L.rep n g (Submodule.Quotient.mk f) = Submodule.Quotient.mk (L.ρ g f) := rfl

def act (n : ℕ) : Γ →* Equiv.Perm (L.Reg n) where
  toFun g := ⟨L.rep n g, L.rep n g⁻¹, fun _ => by simp, fun _ => by simp⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp] theorem act_apply (n : ℕ) (g : Γ) (f : L.Reg n) : L.act n g f = L.rep n g f := rfl

@[simp] theorem act_symm_apply (n : ℕ) (g : Γ) (f : L.Reg n) : (L.act n g).symm f = L.rep n g⁻¹ f := rfl

def kernel (n : ℕ) : Subgroup Γ := L.coarse ⊓ (L.act n).ker

instance (n : ℕ) : (L.kernel n).Normal := inferInstanceAs (L.coarse ⊓ _).Normal

instance (n : ℕ) : (L.kernel n).FiniteIndex := inferInstanceAs (L.coarse ⊓ _).FiniteIndex

def low (P : Points) (k n : ℕ) : P.Point (L.Reg n) := P.noise fun f : L.Reg n => B.gen ^ k • f

def high (P : Points) (k n : ℕ) : P.Point (L.Reg n) := P.info fun f : L.Reg n => B.gen ^ k • f

structure Reader where
  form : Γ → L.M →ₗ[B.Adic] B.Adic
  form_mul : ∀ k ∈ L.coarse, ∀ g f, form (k * g) (L.ρ k f) = form g f
  surjective : ∀ g, Function.Surjective (form g)
  weight : Γ → ℝ≥0
  weight_mul : ∀ k ∈ L.coarse, ∀ g, weight (k * g) = weight g

namespace Reader

variable {L} (R : L.Reader)

def total : ℝ := (∑ᶠ c : Γ ⧸ L.coarse, (R.weight c.out : ℝ)) / L.coarse.index

variable (W) in
def IsIntegralVector (e : L.M) : Prop :=
  ∃ C : ℕ, ∀ {p φ}, W.IsFrob p φ → ∀ γ, ∃ a : 𝓞 B.E,
    algebraMap _ _ a = R.form (γ * φ) (L.ρ γ e) ∧ ‖B.emb a‖ ≤ (p : ℝ) ^ C

variable (W) in
def IsIntegral : Prop := Submodule.span B.Adic {f | ∃ g e, R.IsIntegralVector W e ∧ L.ρ g e = f} = ⊤

open Classical in
structure IsBasis (g : Fin L.rank → Γ) : Prop where
  independent : LinearIndependent B.Adic fun i => R.form (g i)
  near : ∀ i, ∀ k ∈ L.coarse, ∃ μ : Fin L.rank → B.Adic,
    R.form (k * g i) = R.form (g i) + B.gen • ∑ j, μ j • R.form (g j)
  weight_eq : ∀ x, R.weight x = if ∃ i, (g i)⁻¹ * x ∈ L.coarse then (L.coarse.index : ℝ≥0) else 0

def IsBalanced : Prop := ∃ g, R.IsBasis g

def mark (P : Points) (t n : ℕ) (g : Γ) : P.Point (L.Reg n) :=
  R.weight g • P.reading t (B.read n (R.form g))

def displaced (P : Points) (t n : ℕ) (g : Γ) {𝒮 : Type} [Finite 𝒮] [Nonempty 𝒮] (h : 𝒮 → B.Torus) :
    P.Point (L.Reg n × 𝒮) :=
  R.weight g • P.reading t fun x => B.read n (R.form g) x.1 - h x.2

def box (S : W.Stage) (t n : ℕ) (b X : ℝ) (γ : Γ) : S.Point (L.Reg n) :=
  S.centre (fun _ => R.mark S.toPoints t n) b X γ

end Reader

end AdicRep

end FontaineMazurTheory.Boxes
