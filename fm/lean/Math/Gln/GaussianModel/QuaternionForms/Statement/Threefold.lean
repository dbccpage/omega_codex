import Gln.GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Defs
import Gln.GaussianModel.QuaternionForms.Threefold.MooreDeterminant

noncomputable section
namespace QuaternionForms.Threefold
open Walls Variety Set MeasureTheory
open scoped ContDiff Quaternion

section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] (H : Set (X → ENNReal)) (U : Set X) (Γ : (φ f g : X → ℝ) → ℝ) (Δ : (φ f : X → ℝ) → ℝ)
  (Ω : (φ f g : X → ℝ) → ℍ)

def Test (φ : X → ℝ) : Prop := IsTest φ ∧ tsupport φ ⊆ U

def Smooth (φ f : X → ℝ) : Prop := SmoothOn H f (tsupport φ)

structure IsHermitian : Prop where
  measure (f g) : IsMeasureOn (Ω · f g) {x ∈ U | SmoothAt H f x ∧ SmoothAt H g x}
  laplacian (f) : IsMeasureOn (Δ · f) {x ∈ U | SmoothAt H f x}
  re {φ f g} : Test U φ → Smooth H φ f → Smooth H φ g → (Ω φ f g).re = Γ φ f g
  conj {φ f g} : Test U φ → Smooth H φ f → Smooth H φ g → star (Ω φ f g) = Ω φ g f
  linear {n : ℕ} {φ f g} {h : Fin n → X → ℝ} {Φ : (Fin n → ℝ) → ℝ} : Test U φ → (∀ a, Smooth H φ (h a)) → Smooth H φ g → ContDiff ℝ ∞ Φ →
    (∀ x ∈ tsupport φ, f =ᶠ[boxes H x] fun y => Φ (h · y)) → Ω φ f g = ∑ a, Ω (fun x => φ x * pd a Φ (h · x)) (h a) g
  nonneg {n : ℕ} {φ} {f : Fin n → X → ℝ} (c : Fin n → ℍ) : Test U φ → 0 ≤ φ → (∀ a, Smooth H φ (f a)) →
    0 ≤ (∑ a, ∑ b, star (c a) * Ω φ (f a) (f b) * c b).re
  green {φ f g} : Test U φ → Carries H φ f → Smooth H φ g → Ω φ f g = (-Δ f g : ℝ)
  exists_carries {f} : HasCompactSupport f → tsupport f ⊆ U → Smooth H f f → ∀ g, Smooth H f g → ∃ φ, Test U φ ∧ Carries H φ f ∧ Smooth H φ g

def curveSupport : Set X := {x ∈ U | ∀ V ∈ nhds x, ∃ φ f g, Test (U ∩ V) φ ∧ Smooth H φ f ∧ Smooth H φ g ∧ (Ω φ f g ≠ 0 ∨ Δ φ g ≠ 0)}

end

variable (E : Type) [VField E]

structure Curve where
  {R ι : Type}
  [ring : NRing R]
  [lines : Fintype ι]
  Z : Variety (𝒪 E) R ι
  U : Set (Z.space (.ground E))
  c : Multiset (Form (Z.space (.ground E)))
  w : Z.space (.ground E) → ℝ
  isRegion : IsRegion (Z.coords _) U
  card : c.card + 1 = Fintype.card ι
  positive : IsCut (Z.coords _) c U
  hessians : AreHessians (Z.coords _) c U
  smooth_weight : SmoothOn (Z.coords _) w U
  weight_nonneg : ∀ x ∈ U, 0 ≤ w x
  energy_weight (φ) : IsTest φ → tsupport φ ⊆ U → Z.inter _ φ (.sq w ::ₘ c) = 0

attribute [instance] Curve.ring Curve.lines

namespace Curve
variable {E} (Y : Curve E)

abbrev Fn : Type := Y.Z.space (.ground E) → ℝ

def Test (φ : Y.Fn) : Prop := IsTest φ ∧ tsupport φ ⊆ Y.U

def Smooth (φ f : Y.Fn) : Prop := SmoothOn (Y.Z.coords _) f (tsupport φ)

def Γ (φ f g : Y.Fn) : ℝ := Y.Z.inter _ (φ * Y.w) (.mul f g ::ₘ Y.c)

def Δ (φ f : Y.Fn) : ℝ := Y.Z.inter _ (φ * Y.w) (.hess f ::ₘ Y.c)

abbrev IsHermitian (Ω : (φ f g : Y.Fn) → ℍ) : Prop := Threefold.IsHermitian (Y.Z.coords _) Y.U Y.Γ Y.Δ Ω

structure Extends {E' : Type} [VField E'] (j : E →ᵥ E') (Y' : Curve E') (p : Y'.Z.space (.ground E') → Y.Z.space (.ground E)) : Prop where
  hom : ∃ π : Y.Z.Hom Y'.Z, π.base = j.int ∧ Function.Surjective π.line ∧ ∀ x, (p x).1 = x.1.comap π.ring
  U : Y'.U = p ⁻¹' Y.U
  c : Y'.c = Y.c.map (.comap p)
  w : Y'.w = Y.w ∘ p

end Curve

variable {E} in
structure Product {n : ℕ} (Y : Fin n → Curve E) where
  {R ι : Type}
  [ring : NRing R]
  [lines : Fintype ι]
  Z : Variety (𝒪 E) R ι
  π (j) : (Y j).Z.Hom Z
  isProduct : IsProduct π
  base (j) : (π j).base = .id _
  map (j) : Z.space (.ground E) → (Y j).Z.space (.ground E)
  coe_map (j x) : (map j x).1 = x.1.comap (π j).ring

attribute [instance] Product.ring Product.lines

variable {E} in
def Product.inter {n : ℕ} {Y : Fin n → Curve E} (P : Product Y) (φ : ∀ j, (Y j).Fn) (q : Fin n → Form (P.Z.space (.ground E))) : ℝ :=
  P.Z.inter _ (∏ j, (φ j * (Y j).w) ∘ P.map j) (Finset.univ.val.map q + ∑ j, (Y j).c.map (.comap (P.map j)))

variable {E} in
def Product.integral {n : ℕ} {Y : Fin n → Curve E} (P : Product Y) (q : Fin n → Form (P.Z.space (.ground E)))
    (Φ : (∀ j, (Y j).Z.space (.ground E)) → ℝ) : ℝ :=
  P.Z.inter _ (fun x => Φ (P.map · x) * ∏ j, (Y j).w (P.map j x)) (Finset.univ.val.map q + ∑ j, (Y j).c.map (.comap (P.map j)))

structure Forms where
  D : Subalgebra ℝ ℍ
  Ω (Y : Curve E) (φ f g : Y.Fn) : ℍ
  threefold : Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨ Nonempty (D ≃ₐ[ℝ] ℍ)
  isHermitian (Y : Curve E) : Y.IsHermitian (Ω Y)
  span : Submodule.span ℝ {a | ∃ (Y : Curve E) (φ f g : Y.Fn), Y.Test φ ∧ Y.Smooth φ f ∧ Y.Smooth φ g ∧ Ω Y φ f g = a} = D.toSubmodule
  moore {n : ℕ} {Y : Fin n → Curve E} (P : Product Y) {φ : ∀ j, (Y j).Fn} {f : Fin n → ∀ j, (Y j).Fn} : (∀ j, (Y j).Test (φ j)) →
    (∀ i j, (Y j).Smooth (φ j) (f i j)) → P.inter φ (fun i => .sq (∑ j, f i j ∘ P.map j)) = moore fun j i k => Ω (Y j) (φ j) (f i j) (f k j)
  circle {n : ℕ} {Y : Fin (n + 1) → Curve E} (P : Product Y) {φ f g : ∀ j, (Y j).Fn} :
    (∀ j, (Y j).Test (φ j) ∧ (Y j).Smooth (φ j) (f j) ∧ (Y j).Smooth (φ j) (g j)) →
      (List.ofFn fun j => Ω (Y j) (φ j) (f j) (g j)).prod.re = (-2) ^ n * P.inter φ fun j => .mul (g j ∘ P.map j) (f (j + 1) ∘ P.map (j + 1))

variable {E} in
def Forms.mixed (A : Forms E) {n : ℕ} {Y : Fin n → Curve E} (φ : ∀ j, (Y j).Fn) (f g : Fin n → ∀ j, (Y j).Fn) : ℝ :=
  ∑ s : Fin n → ℤˣ, (∏ i, (s i / 4 : ℝ)) * Walls.moore fun j i k => A.Ω (Y j) (φ j) (f i j + (s i : ℝ) • g i j) (f k j + (s k : ℝ) • g k j)

variable {E} in
def Forms.Induces {E' : Type} [VField E'] (A : Forms E) (A' : Forms E') (j : E →ᵥ E') (θ : A.D →ₐ[ℝ] A'.D) : Prop :=
  ∀ (Y : Curve E) (Y' p φ f g) (a : A.D), Y.Extends j Y' p → Y.Test φ → Y.Smooth φ f → Y.Smooth φ g → a = A.Ω Y φ f g →
    θ a = A'.Ω Y' (φ ∘ p) (f ∘ p) (g ∘ p)

structure ThreefoldWayTheorem : Prop where
  exists_forms (E : Type) [VField E] : Nonempty (Forms E)
  exists_product {E : Type} [VField E] {n : ℕ} (Y : Fin n → Curve E) : Nonempty (Product Y)
  unique {E : Type} [VField E] (A A' : Forms E) : ∃ θ : ℍ ≃ₐ[ℝ] ℍ, A.D.map θ = A'.D ∧
    ∀ (Y : Curve E) (φ f g), Y.Test φ → Y.Smooth φ f → Y.Smooth φ g → θ (A.Ω Y φ f g) = A'.Ω Y φ f g
  extension {E E' : Type} [VField E] [VField E'] (A : Forms E) (A' : Forms E') : (E →ᵥ E') → Nonempty (A.D →ₐ[ℝ] A'.D)
  ordinary {E : Type} [VField E] (A : Forms E) : Submodule.span ℝ {a | ∃ (Y : Curve E) (φ f g : Y.Fn), (∀ i, IsOrdinary Y.Z i) ∧ Y.w = 1 ∧ Y.Test φ ∧
    (∀ x, SmoothAt (Y.Z.coords _) φ x) ∧ (∀ x ∈ Y.U, AffineAt (Y.Z.coords _) f x ∧ AffineAt (Y.Z.coords _) g x) ∧ A.Ω Y φ f g = a} = A.D.toSubmodule
  determine {E : Type} [VField E] (A : Forms E) {n : ℕ} {Y : Fin n → Curve E} (P : Product Y) {f g : Fin n → ∀ j, (Y j).Fn} :
    (∀ i j, SmoothOn ((Y j).Z.coords _) (f i j) (Y j).U ∧ SmoothOn ((Y j).Z.coords _) (g i j) (Y j).U) →
    letI := borel (∀ j, (Y j).Z.space (.ground E))
    let U := univ.pi fun j => (Y j).U
    let I := P.integral fun i => .mul (∑ j, f i j ∘ P.map j) (∑ j, g i j ∘ P.map j)
    IsMeasureOn I U ∧ ∀ L, IsMeasureOn L U →
      ((∀ Φ, Test U Φ → L Φ = I Φ) ↔ ∀ φ : ∀ j, (Y j).Fn, (∀ j, (Y j).Test (φ j)) → L (fun x => ∏ j, φ j (x j)) = A.mixed φ f g)
  support {E R ι : Type} [VField E] [NRing R] [Fintype ι] (Z : Variety (𝒪 E) R ι) {U Γ Δ Ω φ f g} : IsRegion (Z.coords (.ground E)) U →
    IsHermitian (Z.coords _) U Γ Δ Ω → Test U φ → SmoothOn (Z.coords _) f U → SmoothOn (Z.coords _) g U →
    (∀ x ∈ curveSupport (Z.coords _) U Δ Ω, φ x ≠ 1 → f =ᶠ[boxes (Z.coords _) x] 0) → Ω φ f g = (-Δ (φ * f) g : ℝ)
  exists_extends {E E' : Type} [VField E] [VField E'] (j : E →ᵥ E') (Y : Curve E) : ∃ Y' p, Y.Extends j Y' p
  induces {E E' : Type} [VField E] [VField E'] (A : Forms E) (A' : Forms E') (j : E →ᵥ E') : ∃! θ, A.Induces A' j θ
  induces_id {E : Type} [VField E] (A : Forms E) : A.Induces A (.id E) (.id ℝ _)
  induces_comp {E E' E'' : Type} [VField E] [VField E'] [VField E''] {A : Forms E} {A' : Forms E'} {A'' : Forms E''} {j j' θ θ'} :
    A.Induces A' j θ → A'.Induces A'' j' θ' → A.Induces A'' (j'.comp j) (θ'.comp θ)

structure Theorem52 : Prop where
  isInter {E R ι : Type} [VField E] [NRing R] [Fintype ι] (Z : Variety (𝒪 E) R ι) : Z.IsInter (.ground E) (Z.inter _)
  unique {E R ι : Type} [VField E] [NRing R] [Fintype ι] (Z : Variety (𝒪 E) R ι) {I φ c} :
    Z.IsInter (.ground E) I → Tests (Z.coords _) φ c → I φ c = Z.inter _ φ c
  rules {E R ι : Type} [VField E] [NRing R] [Fintype ι] (Z : Variety (𝒪 E) R ι) : Rules (Z.coords (.ground E)) (Z.inter _)
  depths {E R ι : Type} [VField E] [NRing R] [Fintype ι] (Z : Variety (𝒪 E) R ι) {φ : Z.space (.ground E) → ℝ} :
    Continuous φ → HasCompactSupport φ → (∀ x ∈ tsupport φ, ∀ i, Z.depth i x ≠ ⊤) → Z.inter _ φ (Finset.univ.val.map fun i => .sq (Z.realDepth _ i)) =
      ∫ s : ι → ℝ in univ.pi fun _ => Ioi 0, ∫ x, φ x ∂(Z.gauss (.ground E) fun i => (s i).toNNReal).comap Subtype.val
  enlarge {E E' R R' ι ι' : Type} [VField E] [VField E'] [NRing R] [NRing R'] [Fintype ι] [Fintype ι'] {Z : Variety (𝒪 E) R ι}
    {P : Variety (𝒪 E') R' ι'} (π : Z.Hom P) (j : E →ᵥ E') (p : P.space (.ground E') → Z.space (.ground E)) {φ c} : π.base = j.int →
    (∀ x, (p x).1 = x.1.comap π.ring) → Function.Surjective π.line → Tests (Z.coords _) φ c → P.inter _ (φ ∘ p) (c.map (.comap p)) = Z.inter _ φ c
  product {E R ι J : Type} [VField E] [NRing R] [Fintype ι] [Fintype J] {S I : J → Type} [∀ j, NRing (S j)] [∀ j, Fintype (I j)]
    {Z : ∀ j, Variety (𝒪 E) (S j) (I j)} {P : Variety (𝒪 E) R ι} (π : ∀ j, (Z j).Hom P) (p : ∀ j, P.space (.ground E) → (Z j).space (.ground E))
    {φ : ∀ j, (Z j).space (.ground E) → ℝ} {c : ∀ j, Multiset (Form ((Z j).space (.ground E)))} : IsProduct π → (∀ j, (π j).base = .id _) →
    (∀ j x, (p j x).1 = x.1.comap (π j).ring) → (∀ j, Tests ((Z j).coords _) (φ j) (c j)) →
      P.inter _ (∏ j, φ j ∘ p j) (∑ j, (c j).map (.comap (p j))) = ∏ j, (Z j).inter _ (φ j) (c j)
  legs {E R R' ι ι' : Type} [VField E] [NRing R] [NRing R'] [Fintype ι] [Fintype ι'] {Z : Variety (𝒪 E) R ι} {P : Variety (𝒪 E) R' ι'} (π : Z.Hom P)
    (p : P.space (.ground E) → Z.space (.ground E)) {φ q} (c : Multiset (Form (Z.space (.ground E))))
    (l : Multiset ((Z.space (.ground E) → ℝ) × (P.space (.ground E) → ℝ))) : π.base = .id _ → (∀ x, (p x).1 = x.1.comap π.ring) →
    Tests (P.coords _) φ q → c.map (.comap p) + l.map (fun f => .mul (f.1 ∘ p) f.2) ≤ q →
    (∀ x ∈ tsupport φ, (∀ q ∈ c, q.SmoothAt (Z.coords _) (p x)) ∧ ∀ f ∈ l, SmoothAt (Z.coords _) f.1 (p x)) →
      2 * Fintype.card ι < 2 * c.card + l.card → P.inter _ φ q = 0

end QuaternionForms.Threefold
