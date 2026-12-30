import Gln.GaussianModel.MaassForms.AnchoredMultipliers.QuadraticForms
import Gln.GaussianModel.MaassForms.RichFields.Mixture

noncomputable section
namespace Maass.Anchored
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Equiv Filter

variable {Ω : Lin} {V ι κ : Type} [Finite ι] [Finite κ] {kind : V → Bool}

def Renamings (kind : V → Bool) : Subgroup (Perm V) where
  carrier := {σ | ∀ v, kind (σ v) = kind v}
  one_mem' _ := rfl
  mul_mem' h h' v := (h _).trans (h' v)
  inv_mem' {σ} h v := by simpa using (h (σ⁻¹ v)).symm

structure Geometry (Ω : Lin) [Tensor Ω] (kind : V → Bool) where
  Dep : Set V → SubField Ω
  dep_mono : Monotone Dep
  dep_univ : Dep .univ = ⊤
  rich (A) : (Dep A).Rich
  small : SubField Ω
  Bdl : V → Class Ω
  form {ι : Type} [Finite ι] : Ω.Sub ι → Form V
  finiteHeight_of_dependsOn {ι : Type} [Finite ι] {X : Ω.Sub ι} {v} : Dep {v}ᶜ X → Bdl v X
  form_of_dep {ι : Type} [Finite ι] {X : Ω.Sub ι} {ζ} : Short ζ → Dep {v | ζ v = 0} X → form X ζ = 0
  form_nonneg {ι : Type} [Finite ι] {X : Ω.Sub ι} {ζ} : Short ζ → (∀ v, ζ v ≠ 0 → Bdl v X) → 0 ≤ form X ζ
  form_prod {ι κ : Type} [Finite ι] [Finite κ] {X : Ω.Sub ι} {Y : Ω.Sub κ} {ζ} : Short ζ → (∀ v, ζ v ≠ 0 → Bdl v X ∧ Bdl v Y) →
    form (X.prod Y) ζ = form X ζ + form Y ζ
  form_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : Ω.Sub ι} {ζ} : Short ζ → (∀ v, ζ v ≠ 0 → Bdl v X) →
    form (X ⊓ ker f) ζ + form (X.map f) ζ ≤ form X ζ
  form_tens {ι κ : Type} [Finite ι] [Finite κ] {S} {X : Ω.Sub ι} {Y : Ω.Sub κ} {ζ} : Short ζ → On S X → On Sᶜ Y →
    (∀ v, ζ v ≠ 0 → Bdl v X ∧ Bdl v Y) → form (X.tens Y) ζ = rk Y * form X ζ + rk X * form Y ζ
  form_sup_tens {ι κ : Type} [Finite ι] [Finite κ] {S} {X' X : Ω.Sub ι} {Y' Y : Ω.Sub κ} {ζ} : Short ζ → On S X' → On S X → On Sᶜ Y' → On Sᶜ Y →
    X' ≤ X → Y' ≤ Y → (∀ v, ζ v ≠ 0 → Bdl v X' ∧ Bdl v X ∧ Bdl v Y' ∧ Bdl v Y) →
    form (X'.tens Y ⊔ X.tens Y') ζ + form (X'.tens Y') ζ = form (X'.tens Y) ζ + form (X.tens Y') ζ
  bdl_perm {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} {v} : Bdl v X → Bdl v (perm g X)
  form_perm {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} {ζ} : Short ζ → (∀ v, ζ v ≠ 0 → Bdl v X) → form (perm g X) ζ = form X ζ
  rename : Renamings kind → SitedFieldEmbedding Ω Ω
  rename_mul {ι : Type} [Finite ι] (σ τ) (X : Ω.Sub ι) : rename (σ * τ) X = rename σ (rename τ X)
  rename_fix {ι : Type} [Finite ι] {σ : Renamings kind} {A} {X : Ω.Sub ι} : Dep A X → (∀ v ∈ A, σ.1 v = v) → rename σ X = X
  dep_rename {ι : Type} [Finite ι] (σ : Renamings kind) {A} {X : Ω.Sub ι} : Dep A X → Dep (σ.1 '' A) (rename σ X)
  small_rename {ι : Type} [Finite ι] (σ) {X : Ω.Sub ι} : small X → small (rename σ X)
  bundle_rename {ι : Type} [Finite ι] (σ : Renamings kind) {X : Ω.Sub ι} {v} : Bdl v X → Bdl (σ.1 v) (rename σ X)
  form_rename {ι : Type} [Finite ι] (σ : Renamings kind) {X : Ω.Sub ι} {ζ} : Short ζ → (∀ v, ζ (σ.1 v) ≠ 0 → Bdl v X) →
    form (rename σ X) ζ = form X (ζ ∘ σ.1)

structure IsChart (Φ : Ω.Sub (Unit ⊕ ι)) : Prop where
  total : Φ.map .fst = ⊤
  injective : Φ.comap .inl = ⊥

def meet (Φ : Ω.Sub (Unit ⊕ ι)) (Φ' : Ω.Sub (Unit ⊕ κ)) : Ω.Sub (Unit ⊕ (ι ⊕ κ)) := Φ.comap (.prod 1 .fst) ⊓ Φ'.comap (.prod 1 .snd)

abbrev SubspaceOperator (Ω : Lin) := ∀ (ι : Type) [Finite ι], Ω.Sub ι → Ω.Sub ι

variable [Tensor Ω]

structure Degeneration (P : Class Ω) (l : Filter (SubspaceOperator Ω)) : Prop where
  neBot : l.NeBot
  rk_eq {ι : Type} [Finite ι] {X : Ω.Sub ι} : P X → ∀ᶠ φ in l, rk (φ ι X) = rk X
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : Ω.Sub ι} {Y : Ω.Sub κ} : P X → P Y → X ≤ Y.comap f →
    ∀ᶠ φ in l, φ ι X ≤ (φ κ Y).comap f
  off {ι : Type} [Finite ι] {X : Ω.Sub ι} {T : Set Site} : P X → T.Countable → On Tᶜ X → ∀ᶠ φ in l, On Tᶜ (φ ι X)

namespace Geometry
variable (𝔊 : Geometry Ω kind)

def Rational : Class Ω where
  Mem X := ∀ v, 𝔊.Bdl v X
  top _ := Class.top _
  inf h h' v := Class.inf _ (h v) (h' v)
  map h v := Class.map _ (h v)
  comap h v := Class.comap _ (h v)

def height (Φ : Ω.Sub (Unit ⊕ ι)) (X : Ω.Sub Unit) : Form V := 𝔊.form (Φ.relImage X) - 𝔊.form (Φ.relImage ⊥)

def cost (Φ : Ω.Sub (Unit ⊕ ι)) (Φ' : Ω.Sub (Unit ⊕ κ)) : Form V := 𝔊.height (meet Φ Φ') ⊤ - 𝔊.height Φ ⊤

variable [Fintype V] [DecidableEq V]

structure SizeLe (A : Set V) (H : ℝ) (X : Ω.Sub ι) : Prop where
  dep : 𝔊.Dep A X
  rational : 𝔊.Rational X
  card_le : Nat.card ι ≤ H
  form_le (v) : 𝔊.form X (axis v) ≤ H

end Geometry

variable [Fintype V] [DecidableEq V]

structure Request (V α β : Type) where
  Λ : α → Form V
  vars : α → Set V
  uses (a) : Uses (Λ a) (vars a)
  (src dst : β → α)
  P : β → Form V
  joint : β → Set V
  uses_P (b) : Uses (P b) (joint b)
  src_subset (b) : vars (src b) ⊆ joint b
  target_vars_subset (b) : vars (dst b) ⊆ joint b
  P_nonneg (b ζ) : 0 ≤ P b ζ
  le_add (b ζ) : Λ (src b) ζ ≤ P b ζ + Λ (dst b) ζ

variable {α β : Type}

structure Request.Within (r : Request V α β) (A : Set V) (H : ℝ) : Prop where
  vars (a) : r.vars a ⊆ A
  joint (b) : r.joint b ⊆ A
  coeff_Λ (a v w) : |coeff (r.Λ a) v w| ≤ H
  coeff_P (b v w) : |coeff (r.P b) v w| ≤ H

namespace Geometry
variable (𝔊 : Geometry Ω kind)

structure Sheaves (r : Request V α β) (H ε : ℝ) where
  ι : Type
  [finite : Finite ι]
  Φ : α → Ω.Sub (Unit ⊕ ι)
  chart (a) : IsChart (Φ a)
  size (a) : 𝔊.SizeLe (r.vars a) H (Φ a)
  small (a) : Unmixed kind (r.Λ a) → 𝔊.small (Φ a)
  slope (a) {v w s X} : v ≠ w → |s| ≤ 1 / 2 → 𝔊.Bdl v X → 𝔊.Bdl w X → -pairing (𝔊.height (Φ a) X) v w s ≤ rk X * pairing (r.Λ a) v w s + ε
  G : β → Ω.Sub (Unit ⊕ Unit)
  chart_G (b) : IsChart (G b)
  size_G (b) : 𝔊.SizeLe (r.joint b) H (G b)
  cost (b) {ζ} : Short ζ → 𝔊.cost (Φ (r.src b)) ((Φ (r.dst b)).relComp (G b)) ζ ≤ r.P b ζ + ε * ‖ζ‖ ^ 2

attribute [instance] Sheaves.finite

structure Substitution (z w w' : V) (a b : ℝ) (l : Filter (SubspaceOperator Ω)) : Prop extends Degeneration 𝔊.Rational l where
  fix {ι : Type} [Finite ι] {X : Ω.Sub ι} : 𝔊.Rational X → 𝔊.Dep {z}ᶜ X → ∀ᶠ φ in l, φ ι X = X
  dep {ι : Type} [Finite ι] {X : Ω.Sub ι} {A} : 𝔊.Rational X → 𝔊.Dep A X → ∀ᶠ φ in l, 𝔊.Dep (A \ {z} ∪ {w, w'}) (φ ι X)
  rational {ι : Type} [Finite ι] {X : Ω.Sub ι} : 𝔊.Rational X → ∀ᶠ φ in l, 𝔊.Rational (φ ι X)
  far {ι : Type} [Finite ι] {X : Ω.Sub ι} {ζ} : 𝔊.Rational X → Short ζ → ζ z = 0 → ζ w = 0 → ζ w' = 0 → ∀ᶠ φ in l, 𝔊.form (φ ι X) ζ ≤ 𝔊.form X ζ
  near {ι : Type} [Finite ι] {X : Ω.Sub ι} (s t : ℝ) : 𝔊.Rational X →
    ∀ᶠ φ in l, 𝔊.form (φ ι X) (s • axis w + t • axis w') ≤ 𝔊.form X (s • axis w + t • axis w' + (a * s + b * t) • axis z)

def HasSubstitutions : Prop := ∀ z w w' a b, z ≠ w → z ≠ w' → w ≠ w' → ∃ l, 𝔊.Substitution z w w' a b l

structure Descent (t : ℝ) (l : Filter (SubspaceOperator Ω)) : Prop extends Degeneration 𝔊.Rational l where
  unmixed {ι : Type} [Finite ι] {X : Ω.Sub ι} : 𝔊.small X → 𝔊.Rational X → Unmixed kind (𝔊.form X)
  fix {ι : Type} [Finite ι] {X : Ω.Sub ι} : 𝔊.small X → ∀ᶠ φ in l, φ ι X = X
  small {ι : Type} [Finite ι] (X : Ω.Sub ι) : ∀ᶠ φ in l, 𝔊.small (φ ι X)
  dep {ι : Type} [Finite ι] {X : Ω.Sub ι} {A} : 𝔊.Dep A X → ∀ᶠ φ in l, 𝔊.Dep A (φ ι X)
  rational {ι : Type} [Finite ι] {X : Ω.Sub ι} : 𝔊.Rational X → ∀ᶠ φ in l, 𝔊.Rational (φ ι X)
  gain {ι : Type} [Finite ι] {X : Ω.Sub ι} {v w} : 𝔊.Rational X → kind v ≠ kind w →
    ∀ᶠ φ in l, pairing (𝔊.form (φ ι X)) v w 0 ≤ pairing (𝔊.form X) v w t

end Geometry

section Rows
variable {J A : Type} [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] {kind : A → Bool}

def toRows (kind : A → Bool) (j : J) (ρ : A → J) : Renamings fun v : J × A => kind v.2 := ⟨prodCongrLeft fun a => swap j (ρ a), fun _ => rfl⟩

@[simp] theorem toRows_apply (j : J) (ρ : A → J) (v) : (toRows kind j ρ).1 v = (swap j (ρ v.2) v.1, v.2) := rfl

namespace Geometry
variable (𝔊 : Geometry Ω fun v : J × A => kind v.2)

def table (j : J) {m : ℕ} (Q : Partition Ω (A → Fin m)) (e : Fin m → J) (X : Ω.Sub ι) : Ω.Sub ι :=
  Q.mix fun c => 𝔊.rename (toRows kind j (e ∘ c)) X

def FewPoints (j : J) (G : β → Ω.Sub (Unit ⊕ Unit)) (m : ℕ) (δ : ℝ) : Prop :=
  ∀ e e' : Fin m → J, (Sum.elim e e').Injective → (∀ c, e c ≠ j ∧ e' c ≠ j) → ∀ S : Set Site, S.Countable → (∀ b, On S (G b)) →
    ∃ (Q : Partition Ω (A → Fin m)) (Θ : Ω.Sub (Unit ⊕ Unit)), (∀ c c', rk (Q c) = rk (Q c')) ∧ Q.In (On Sᶜ) ∧ IsPacking Θ ∧ On Sᶜ Θ ∧
      ∀ b, dist (turn Θ (𝔊.table j Q e (G b))) (𝔊.table j Q e' (G b)) ≤ δ

def HasSmoothing (C : ℕ) : Prop := ∀ (H : ℝ), 2 ≤ H → Fintype.card A ≤ H → ∀ (j : J) (α β : Type) [Finite α] [Finite β] (r : Request (J × A) α β),
  r.Within {v | v.1 = j} H → ∀ ε ∈ Set.Icc (0 : ℝ) 1, 𝔊.Sheaves r H ε →
    ∃ (𝒮 : 𝔊.Sheaves r (H ^ C) (ε + H⁻¹)) (n : ℕ), 2 ^ n ≤ H ^ C ∧ 𝔊.FewPoints j 𝒮.G (2 ^ n) H⁻¹

end Geometry
end Rows

end Maass.Anchored
