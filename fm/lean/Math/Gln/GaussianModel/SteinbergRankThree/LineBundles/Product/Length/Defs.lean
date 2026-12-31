import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Integers
import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Metric
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.AlmostInclusion

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms ValuedField Lam MulOpposite
open scoped ENNReal

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {ι α β : Type}

section
variable {M M' : Type*} [AddCommGroup M] [AddCommGroup M']

instance UnitBallSubring₆.ring : Ring (UnitBallSubring₆ K) := inferInstance
instance UnitBallSubring₆.semiring : Semiring (UnitBallSubring₆ K) := inferInstance
instance UnitBallSubring₆.monoid : Monoid (UnitBallSubring₆ K) := inferInstance
instance UnitBallSubring₆.module [Module (Bop K)ᵐᵒᵖ M] : Module (UnitBallSubring₆ K) M := inferInstance
instance UnitBallSubring₆.pi [Module (UnitBallSubring₆ K) M] : Module (UnitBallSubring₆ K) (α → M) := Pi.Function.module ..
instance UnitBallSubring₆.self : Module (UnitBallSubring₆ K) (UnitBallSubring₆ K) := Semiring.toModule
instance UnitBallSubring₆.smul [Module (Bop K)ᵐᵒᵖ M] : SMul (UnitBallSubring₆ K) M := inferInstance
instance UnitBallSubring₆.compatible [Module (Bop K)ᵐᵒᵖ M] [Module (Bop K)ᵐᵒᵖ M'] : LinearMap.CompatibleSMul M M' (UnitBallSubring₆ K) (Bop K)ᵐᵒᵖ := inferInstance

end

def cols [Finite ι] (Y : K.Mod ι) : Submodule (UnitBallSubring₆ K) (ι → Bop K) where
  carrier := {v | (column v).act (ball 0) ≤ Y}
  zero_mem' := by simp
  add_mem' {v w} a b := by simp only [Set.mem_ofPred_eq, column_add]; exact (act_add_le ..).trans (sup_le a b)
  smul_mem' c v a := by
    change (column (c.1 • v)).act _ ≤ _
    rw [column_smul, act_comp]; exact (act_mono _ (Bop.norm_le_one_iff.1 c.2)).trans a

variable (K ι) in
def intCols : (ι → UnitBallSubring₆ K) →ₗ[UnitBallSubring₆ K] ι → Bop K := ⟨⟨fun c i => (c i).1.unop, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def colength [Finite ι] (Y : K.Mod ι) (A : Submodule (UnitBallSubring₆ K) (ι → Bop K)) : ℝ≥0∞ := ⨅ Z : {Z : K.Mod ι // Z ≲ ball 0 ∧ cols Z ≤ A}, extendedLength Y Z.1

section
variable {M : Type*} [AddCommGroup M] [Module (UnitBallSubring₆ K) M]

@[irreducible] def length (A : Submodule (UnitBallSubring₆ K) M) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (π : (Fin n → UnitBallSubring₆ K) →ₗ[UnitBallSubring₆ K] M) (_ : LinearMap.range π ≤ A), colength (ball 0) ((LinearMap.ker π).map (intCols K (Fin n)))

def relLength (A B : Submodule (UnitBallSubring₆ K) M) : ℝ≥0∞ := length (A.map B.mkQ)

def rlen (A B : Submodule (UnitBallSubring₆ K) M) : ℝ := (relLength A B).toReal

end

variable {M : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M]

variable (K M) in
def mulPower (t : ℝ) : M →ₗ[UnitBallSubring₆ K] M where
  toFun x := op (Bop.power K t).1 • x
  map_add' := smul_add _
  map_smul' c x := by
    change op (Bop.power K t).1 • c.1 • x = c.1 • op (Bop.power K t).1 • x
    rw [← mul_smul, ← mul_smul, ← op_unop c.1, ((Bop.on_power ∅ t).central _).op.eq]

def deep (t : ℝ) (A : Submodule (UnitBallSubring₆ K) M) : Submodule (UnitBallSubring₆ K) M := A.map (mulPower K M t)

def opn (A : Submodule (UnitBallSubring₆ K) M) : Submodule (UnitBallSubring₆ K) M := ⨆ t : {t : ℝ // 0 < t}, deep t A

variable (K) in
def openLat (x : ι → M) : Submodule (UnitBallSubring₆ K) M := opn (.span _ (.range x))

def IsLat (N : Submodule (UnitBallSubring₆ K) M) : Prop := ∃ A : Submodule (UnitBallSubring₆ K) M, A.FG ∧ opn A = N

def Shallow (A B : Submodule (UnitBallSubring₆ K) M) : Prop := ∃ t, deep t A ≤ B

variable (K M) in
class Nonsingular : Prop where
  full : Full (⊥ : Submodule (Bop K)ᵐᵒᵖ M)

variable (K M) in
class LeftOps where
  left : Bop K → M →ₗ[(Bop K)ᵐᵒᵖ] M

instance : LeftOps K (Bop K) := ⟨fun a => ⟨⟨(a * ·), mul_add a⟩, fun _ _ => (mul_assoc ..).symm⟩⟩

instance {M : α → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module (Bop K)ᵐᵒᵖ (M a)] [∀ a, LeftOps K (M a)] : LeftOps K (∀ a, M a) :=
  ⟨fun c => .pi fun a => LeftOps.left c ∘ₗ .proj a⟩

def IsOff (S : Set Site) (t : α → Bop K) : Prop := ∀ a, (t a).On Sᶜ

def OffLat (S : Set Site) (N : Submodule (UnitBallSubring₆ K) (α → Bop K)) : Prop := ∃ (n : ℕ) (t : Fin n → α → Bop K), (∀ k, IsOff S (t k)) ∧ openLat K t = N

def GenOff (S : Set Site) (N : Submodule (UnitBallSubring₆ K) (α → Bop K)) : Prop := N ≤ .span _ {t | t ∈ N ∧ IsOff S t}

structure OffPair (S : Set Site) (N₀ N₁ : Submodule (UnitBallSubring₆ K) (α → Bop K)) : Prop where
  top : OffLat S N₀
  bot : OffLat S N₁
  le : N₁ ≤ N₀
  shallow : Shallow N₀ N₁

abbrev colMap [Fintype ι] (t : ι → α → Bop K) : (ι → Bop K) →ₗ[UnitBallSubring₆ K] α → Bop K := (combine K t).restrictScalars _

structure IsAdditive (S : Set Site) (μ : ∀ {α : Type}, Submodule (UnitBallSubring₆ K) (α → Bop K) → Submodule (UnitBallSubring₆ K) (α → Bop K) → ℝ) : Prop where
  countable : S.Countable
  nonneg {ι : Type} [Fintype ι] {N₀ N₁ : Submodule (UnitBallSubring₆ K) (ι → Bop K)} : OffPair S N₀ N₁ → 0 ≤ μ N₀ N₁
  add {ι : Type} [Fintype ι] {N₀ N₁ N₂ : Submodule (UnitBallSubring₆ K) (ι → Bop K)} : OffPair S N₀ N₁ → OffPair S N₁ N₂ → μ N₀ N₁ + μ N₁ N₂ = μ N₀ N₂
  iso {ι κ : Type} [Fintype ι] [Fintype κ] {N₀ N₁ P₀ P₁} {t : ι → κ → Bop K} : OffPair S N₀ N₁ → OffPair S P₀ P₁ → (∀ k, IsOff S (t k)) →
    N₀.map (colMap t) ⊔ P₁ = P₀ → N₀ ⊓ P₁.comap (colMap t) = N₁ → μ N₀ N₁ = μ P₀ P₁

variable (K) in
def unitLat : Submodule (UnitBallSubring₆ K) (Unit → Bop K) := openLat K fun _ : Unit => 1

variable [LeftOps K M]

variable (K M) in
structure ActsOff (S : Set Site) : Prop where
  countable : S.Countable
  forms {m : M} : m ≠ 0 → ∃ f : M →ₗ[(Bop K)ᵐᵒᵖ] Bop K, f m ≠ 0 ∧ ∀ a : Bop K, a.On Sᶜ → ∀ x, f (LeftOps.left a x) = a * f x

def StableOff (S : Set Site) (Λ : Submodule (UnitBallSubring₆ K) M) : Prop := ∀ a : Bop K, a.On Sᶜ → ‖a‖ ≤ 1 → ∀ m ∈ Λ, LeftOps.left a m ∈ Λ

def outer (t : α → Bop K) : M →ₗ[UnitBallSubring₆ K] α → M := .pi fun a => (LeftOps.left (t a)).restrictScalars _

def tensorOff (S : Set Site) (N : Submodule (UnitBallSubring₆ K) (α → Bop K)) (Λ : Submodule (UnitBallSubring₆ K) M) : Submodule (UnitBallSubring₆ K) (α → M) :=
  ⨆ t : {t // t ∈ N ∧ IsOff S t}, Λ.map (outer t.1)

def Extends (S : Set Site) (N : Submodule (UnitBallSubring₆ K) (α → Bop K)) (f : (α → Bop K) →ₗ[UnitBallSubring₆ K] β → Bop K) (F : (α → M) →ₗ[UnitBallSubring₆ K] β → M) : Prop :=
  ∀ t ∈ N, IsOff S t → IsOff S (f t) ∧ ∀ m, F (outer t m) = outer (f t) m

variable (M) in
def colMapOn [Fintype ι] (t : ι → α → Bop K) : (ι → M) →ₗ[UnitBallSubring₆ K] α → M := ∑ k, outer (t k) ∘ₗ .proj k

end SteinbergRankThree.Bundles
