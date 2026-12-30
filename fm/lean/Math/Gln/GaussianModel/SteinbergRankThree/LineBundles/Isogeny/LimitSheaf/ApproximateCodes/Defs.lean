import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Realisation
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open Function
open LinearMap (funLeft)
open scoped UpperHalfPlane
variable {R N ι α β : Type} [Ring R] [AddCommGroup N] [Module R N] [Module ℂ N] {τ : Bool → ℍ}

variable (R N τ ι) in
structure Invariant where
  Γ : (f : Bool) → (s : ι → ℤ) → (d : ℤ) → (c : ℂ) → Submodule R (ℂ → N)
  automorphic {f s d c φ} : φ ∈ Γ f s d c → Automorphic (τ f) d c φ
  shift {f s d c φ} (a : ℂ) : φ ∈ Γ f s d c → (fun y => φ (y + a)) ∈ Γ f s d (c + d * a)
  scale {f s d c φ} {n : ℤ} : n ≠ 0 → φ ∈ Γ f s d c → (fun y => φ (n * y)) ∈ Γ f (n • s) (n ^ 2 * d) (n * c)
  mul {f s d c d' c' φ g} : g ∈ Sec (τ f) d' c' → φ ∈ Γ f s d c → (fun y => g y • φ y) ∈ Γ f s (d + d') (c + c')

namespace Invariant
variable (F : Invariant R N ι τ) (M : Submodule R N)

def code (f : Bool) (s : ι → ℤ) (d : ℤ) (c : ℂ) (y : α → ℂ) : Submodule R (α → M) :=
  ((F.Γ f s d c).map (funLeft R N y)).comap (M.subtype.compLeft α)

theorem mem_code {f s d c} {y : α → ℂ} {w} : w ∈ F.code M f s d c y ↔ ∃ φ ∈ F.Γ f s d c, ∀ j, φ (y j) = w j := by simp [code, funext_iff]

def grid (q : Pair ι) (d : ℤ) (y : α → ℂ) : Submodule R (α × α → M) :=
  (⨅ b, (F.code M q.f q.s d 0 y).comap (funLeft R M (·, b))) ⊓ (⨅ a, (F.code M q.f' q.t d 0 y).comap (funLeft R M (a, ·))) ⊓
    ⨅ (_ : q.f = q.f') (b), (F.code M q.f (q.s + q.t) (d + d) (d * y b) fun p : {p : α × α // y p.1 = y p.2 + y b} => y p.1.2).comap (funLeft R M Subtype.val)

def axis [DecidableEq ι] (T : Test τ) (e : Bool ↪ ι) (f i : Bool) : Submodule R ((Bool × Bool → Fin T.side) → M) :=
  ⨅ p, (F.code M f (Pi.single (e i) 1) (T.degree f i) (2 * T.b f * T.grid f (p (f, !i))) (T.grid f)).comap (funLeft R M (update p (f, i)))

variable [HasDim R]

def deficit (q : Pair ι) {d : ℕ} (y : α → ℂ) (k l : Fin d → α) : ℝ := excess ⊤ ((F.grid M q d y).map (funLeft R M (Prod.map k l)))

def value [DecidableEq ι] (T : Test τ) (e : Bool ↪ ι) : ℝ :=
  excess (F.axis M T e true false ⊔ F.axis M T e false true) (F.axis M T e true true ⊓ F.axis M T e false false)

end Invariant
variable [Algebra ℂ R] [HasDim R]

variable (R ι τ) in
structure Near where
  N : Type
  [group : AddCommGroup N]
  [module : Module R N]
  [complex : Module ℂ N]
  [tower : IsScalarTower ℂ R N]
  F : Invariant R N ι τ
  M : Submodule R N
  [subfree : EmbedsInFiniteFree R M]
  pos : 0 < realDim M
attribute [instance] Near.group Near.module Near.complex Near.tower Near.subfree

structure Converges [Fintype ι] [DecidableEq ι] {I : Type} (𝒰 : Filter I) (a : I → Near R ι τ) (e : Bool ↪ ι) : Prop where
  line (f) {s} (c) {d : ℕ} {α : Type} [Finite α] (y : α → ℂ) (k : Fin d → α) : s ≠ 0 → Apart (τ f) (y ∘ k) → ∀ ε > 0, ∀ᶠ i in 𝒰,
    realDim ((a i).F.code (a i).M f s d c y ⊓ LinearMap.ker (funLeft R (a i).M k)) ≤ ε * realDim (a i).M ∧
      excess ⊤ (((a i).F.code (a i).M f s d c y).map (funLeft R (a i).M k)) ≤ ε * realDim (a i).M
  plane (q : Pair ι) {α : Type} [Finite α] (y : α → ℂ) (k : Fin 1 → α) : Compatible q.f q.s q.f' q.t → y ∘ k = 0 → ∀ ε > 0, ∀ᶠ i in 𝒰,
    (a i).F.deficit (a i).M q y k k ≤ ε * realDim (a i).M
  height : ∀ ε > 0, ∃ d > 0, ∃ u : Bool → Fin d → ℂ, (∀ f, Apart (τ f) (u f)) ∧ ∀ (α : Type) [Finite α] (y : α → ℂ) (k l : Fin d → α),
    y ∘ k = u true → y ∘ l = u false → ∀ᶠ i in 𝒰,
      (a i).F.deficit (a i).M ⟨true, false, Pi.single (e true) 1, Pi.single (e true) 1⟩ y k l ≤ ε * d ^ 2 * realDim (a i).M
  bell : ∃ T : Test τ, ∃ b < T.bound, ∀ᶠ i in 𝒰, (a i).F.value (a i).M T e ≤ b * realDim (a i).M
