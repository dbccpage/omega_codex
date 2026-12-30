import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TateCurve
import Gln.GaussianModel.SteinbergRankThree.Lamination.Space
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Product

noncomputable section
namespace SteinbergRankThree.Bundles
open Half Lam MeasureTheory

variable [Datum] {A B A' B' : Type}

@[reducible] def LeafOf : A ⊕ B → Type
  | .inl _ => Hs
  | .inr _ => Clˣ

@[reducible] def GroupOf : A ⊕ B → Type
  | .inl _ => Γ
  | .inr _ => Period

@[reducible] def BaseOf : A ⊕ B → Type
  | .inl _ => G
  | .inr _ => Odometer

@[reducible] instance : ∀ c : A ⊕ B, Leaf (LeafOf c) | .inl _ => (inferInstance : Leaf Hs) | .inr _ => (inferInstance : Leaf Clˣ)
@[reducible] instance : ∀ c : A ⊕ B, Group (GroupOf c) | .inl _ => (inferInstance : Group Γ) | .inr _ => (inferInstance : Group Period)
@[reducible] instance : ∀ c : A ⊕ B, TopologicalSpace (BaseOf c)
  | .inl _ => (inferInstance : TopologicalSpace G) | .inr _ => (inferInstance : TopologicalSpace Odometer)
@[reducible] instance : ∀ c : A ⊕ B, MeasureSpace (BaseOf c) | .inl _ => (inferInstance : MeasureSpace G) | .inr _ => (inferInstance : MeasureSpace Odometer)
@[reducible] instance : ∀ c : A ⊕ B, MulAction (GroupOf c) (BaseOf c)
  | .inl _ => (inferInstance : MulAction Γ G) | .inr _ => (inferInstance : MulAction Period Odometer)
@[reducible] instance [TatePeriod] : ∀ c : A ⊕ B, MulAction (GroupOf c) (LeafOf c)
  | .inl _ => (inferInstance : MulAction Γ Hs) | .inr _ => (inferInstance : MulAction Period Clˣ)

instance [TatePeriod] : ∀ c : A ⊕ B, IsLamination (LeafOf c) (GroupOf c) (BaseOf c)
  | .inl _ => (inferInstance : IsLamination Hs Γ G) | .inr _ => (inferInstance : IsLamination Clˣ Period Odometer)
instance : ∀ c : A ⊕ B, Transversal (GroupOf c) (BaseOf c)
  | .inl _ => (inferInstance : Transversal Γ G) | .inr _ => (inferInstance : Transversal Period Odometer)
instance [TatePeriod] (c : A ⊕ B) : LeafAction (LeafOf c) (GroupOf c) := IsLamination.leafAction (H := BaseOf c)

variable (A B)

abbrev Pt : Type := ∀ c : A ⊕ B, LeafOf c
abbrev ProductGroup : Type := ∀ c : A ⊕ B, GroupOf c
abbrev Tr : Type := ∀ c : A ⊕ B, BaseOf c

variable {A B}

def Pt.x (z : Pt A B) (a : A) : Hs := z (.inl a)
def Pt.y (z : Pt A B) (b : B) : Clˣ := z (.inr b)
def ProductGroup.x (γ : ProductGroup A B) (a : A) : Γ := γ (.inl a)
def ProductGroup.y (γ : ProductGroup A B) (b : B) : Period := γ (.inr b)
def Tr.x (g : Tr A B) (a : A) : G := g (.inl a)
def Tr.y (g : Tr A B) (b : B) : Odometer := g (.inr b)

def Pt.mk (x : A → Hs) (y : B → Clˣ) : Pt A B | .inl a => x a | .inr b => y b
def ProductGroup.mk (x : A → Γ) (y : B → Period) : ProductGroup A B | .inl a => x a | .inr b => y b
def Tr.mk (x : A → G) (y : B → Odometer) : Tr A B | .inl a => x a | .inr b => y b

@[simp] theorem Pt.x_mk (x y) : (Pt.mk x y : Pt A B).x = x := rfl
@[simp] theorem Pt.y_mk (x y) : (Pt.mk x y : Pt A B).y = y := rfl
@[simp] theorem ProductGroup.x_mk (x y) : (ProductGroup.mk x y : ProductGroup A B).x = x := rfl
@[simp] theorem ProductGroup.y_mk (x y) : (ProductGroup.mk x y : ProductGroup A B).y = y := rfl
@[simp] theorem Tr.x_mk (x y) : (Tr.mk x y : Tr A B).x = x := rfl
@[simp] theorem Tr.y_mk (x y) : (Tr.mk x y : Tr A B).y = y := rfl

theorem Pt.ext {z w : Pt A B} (x : ∀ a, z.x a = w.x a) (y : ∀ b, z.y b = w.y b) : z = w := funext fun | .inl a => x a | .inr b => y b
theorem ProductGroup.ext {z w : ProductGroup A B} (x : ∀ a, z.x a = w.x a) (y : ∀ b, z.y b = w.y b) : z = w := funext fun | .inl a => x a | .inr b => y b
theorem Tr.ext {z w : Tr A B} (x : ∀ a, z.x a = w.x a) (y : ∀ b, z.y b = w.y b) : z = w := funext fun | .inl a => x a | .inr b => y b

variable (γ δ : ProductGroup A B) (g : Tr A B) (z : Pt A B) (a : A) (b : B)

@[simp] theorem ProductGroup.x_one : ProductGroup.x (1 : ProductGroup A B) a = 1 := rfl
@[simp] theorem ProductGroup.y_one : ProductGroup.y (1 : ProductGroup A B) b = 1 := rfl
@[simp] theorem ProductGroup.x_mul : ProductGroup.x (γ * δ) a = γ.x a * δ.x a := rfl
@[simp] theorem ProductGroup.y_mul : ProductGroup.y (γ * δ) b = γ.y b * δ.y b := rfl
@[simp] theorem ProductGroup.x_inv : ProductGroup.x γ⁻¹ a = (γ.x a)⁻¹ := rfl
@[simp] theorem ProductGroup.y_inv : ProductGroup.y γ⁻¹ b = (γ.y b)⁻¹ := rfl
@[simp] theorem Tr.x_smul : Tr.x (γ • g) a = γ.x a • g.x a := rfl
@[simp] theorem Tr.y_smul : Tr.y (γ • g) b = γ.y b • g.y b := rfl
@[simp] theorem Pt.x_smul [TatePeriod] : Pt.x (γ • z) a = γ.x a • z.x a := rfl
@[simp] theorem Pt.y_smul [TatePeriod] : Pt.y (γ • z) b = γ.y b • z.y b := rfl

@[fun_prop] theorem Tr.continuous_x : Continuous fun g : Tr A B => g.x a := continuous_apply (A := BaseOf) (Sum.inl a)
@[fun_prop] theorem Tr.continuous_y : Continuous fun g : Tr A B => g.y b := continuous_apply (A := BaseOf) (Sum.inr b)
@[fun_prop] theorem Tr.measurable_x : Measurable fun g : Tr A B => g.x a := measurable_pi_apply (X := BaseOf) (Sum.inl a)
@[fun_prop] theorem Tr.measurable_y : Measurable fun g : Tr A B => g.y b := measurable_pi_apply (X := BaseOf) (Sum.inr b)

variable [Fintype A] [Fintype B] {P : Type} [Leaf P] {𝕜 : Coef}

@[fun_prop] theorem Pt.isFn_x : IsFn 𝕜 fun z : Pt A B => z.x a := isFn_apply (A := LeafOf) (Sum.inl a)
@[fun_prop] theorem Pt.isFn_y : IsFn 𝕜 fun z : Pt A B => z.y b := isFn_apply (A := LeafOf) (Sum.inr b)

theorem Pt.isFn_mk {x : P → A → Hs} {y : P → B → Clˣ} (h : ∀ a, IsFn 𝕜 (x · a)) (k : ∀ b, IsFn 𝕜 (y · b)) : IsFn 𝕜 fun z => Pt.mk (x z) (y z) :=
  isFn_pi fun | .inl a => h a | .inr b => k b

theorem Pt.mem_region {z : Pt A B} {R} : z ∈ region _ R ↔ (∀ a, z.x a ∈ region Hs R) ∧ ∀ b, z.y b ∈ region Clˣ R := mem_region_pi.trans Sum.forall

def polarOf [TatePeriod] : ∀ c : A ⊕ B, Polarisation (LeafOf c) (GroupOf c) | .inl _ => Lam.polarisation | .inr _ => Torus.polarisation

variable (A B) in
abbrev polar [TatePeriod] : Polarisation (Pt A B) (ProductGroup A B) := .pi polarOf

theorem polar_ω [TatePeriod] : (polar A B).ω z = (∏ a, canon (z.x a) ^ 2) * ∏ b, Torus.theta (z.y b) := Fintype.prod_sum_type _

instance [TatePeriod] : IsLamination (Pt A B) (ProductGroup A B) (Tr A B) := inferInstance

end SteinbergRankThree.Bundles
