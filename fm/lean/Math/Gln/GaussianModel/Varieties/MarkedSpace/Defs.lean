import Gln.GaussianModel.Varieties.Defs
import Gln.GaussianModel.Cohomology.GenericBundles.CorankLimits.Pencil

noncomputable section
namespace GaussianVarieties
open Filter GaussianCohomology GaussianFoundations.Laurent TensorProduct MulOpposite
open GaussianFoundations (Site)

structure Marked (Λ C J V : Type) [Ring Λ] [Ring C] [AddCommGroup V] [Module Λ V] where
  act : Cᵐᵒᵖ →+* Module.End Λ V
  top : Submodule Λ V
  mark : J → Submodule Λ V
  act_top (c) {v} : v ∈ top → act c v ∈ top
  act_mark (c) {j v} : v ∈ mark j → act c v ∈ mark j

namespace Marked
variable {Λ C C' J J' V V' α β κ F : Type} [Ring Λ] [Ring C] [Ring C'] [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [Fintype α] [Fintype β]

abbrev Conds (J C α : Type) := Set (Option J × (α → C))

structure Conds.Uses (W : Conds J C α) (s : Finset J) : Prop where
  finite : W.Finite
  mem {j f} : (some j, f) ∈ W → j ∈ s

structure Formula (J C α : Type) where
  {β : Type}
  [fintype : Fintype β]
  conds : Conds J C β
  finite : conds.Finite
  out : Matrix β α C

attribute [instance] Formula.fintype

variable (x : Marked Λ C J V) (y : Marked Λ C J V')

def Stable (A : Submodule Λ V) : Prop := ∀ c, ∀ v ∈ A, x.act c v ∈ A

def form (f : α → C) : (α → V) →ₗ[Λ] V := ∑ a, x.act (op (f a)) ∘ₗ .proj a

def mat (g : Matrix α κ C) : (α → V) →ₗ[Λ] κ → V := .pi fun b => x.form (g · b)

def cond (j : Option J) : Submodule Λ V := j.elim ⊥ x.mark

def part (j : Option J) : Submodule Λ V := j.elim x.top (x.top ⊓ x.mark ·)

def solve (s : Finset J) (w : Option J → C) : Submodule Λ V := x.top ⊓ ⨅ j ∈ s.insertNone, (x.cond j).comap (x.act (op (w j)))

def sol (W : Conds J C α) : Submodule Λ (α → V) := .pi .univ (fun _ => x.top) ⊓ ⨅ c ∈ W, (x.cond c.1).comap (x.form c.2)

def val (T : Formula J C κ) : Submodule Λ (κ → V) := (x.sol T.conds).map (x.mat T.out)

@[simps] def restrict (A : Submodule Λ V) (h : x.Stable A) : Marked Λ C J V := { x with top := A, act_top := fun c => h c _ }

@[simps] def reindex (m : J' → J) : Marked Λ C J' V := ⟨x.act, x.top, (x.mark <| m ·), x.act_top, (x.act_mark ·)⟩

@[simps] def along (ρ : C' →+* C) : Marked Λ C' J V := ⟨x.act.comp ρ.op, x.top, x.mark, fun _ => x.act_top _, fun _ => x.act_mark _⟩

variable (κ) in
@[simps top mark] def pi : Marked Λ C J (κ → V) where
  act :=
    { toFun c := (x.act c).compLeft κ
      map_one' := by rw [map_one]; rfl
      map_mul' _ _ := by rw [map_mul]; rfl
      map_zero' := by rw [map_zero]; rfl
      map_add' _ _ := by rw [map_add]; rfl }
  top := .pi .univ fun _ => x.top
  mark j := .pi .univ fun _ => x.mark j
  act_top c _ h k m := x.act_top c (h k m)
  act_mark c _ _ h k m := x.act_mark c (h k m)

def Linear (g : V →ₗ[Λ] V') : Prop := ∀ c v, g (x.act c v) = y.act c (g v)

section
variable [Norm Λ] [Neumann Λ]

def exc (A B : Submodule Λ V) : ℝ := rdim Λ A - rdim Λ ↥(A ⊓ B)

def dim (W : Conds J C α) : ℝ := rdim Λ (x.sol W)

def loss (s : Finset J) (g : V →ₗ[Λ] V') : ℝ := ∑ j ∈ s.insertNone, exc ((x.part j).map g) (y.part j)

end

variable [OpField F]

export GaussianCohomology.Angles.Exact (odds evens)

theorem commute_copies {e e' : Site ↪ Site} (d : Disjoint (Set.range e) (.range e')) (a b : F) : Commute (RamanujanBound.copyAlong e a) (RamanujanBound.copyAlong e' b) :=
  ((RamanujanBound.lies_copyAlong e a).apart (RamanujanBound.lies_copyAlong e' b) d).commute

theorem commute_halves (a b : F) : Commute (odds a) (evens b) := (Angles.Exact.commute b a).symm

def ofKernels (c : C →+* Λ) (f : Option J → Λ) (h : ∀ a j, Commute (c a) (f j)) : Marked Λ C J Λ where
  act := (Module.toModuleEnd Λ Λ).comp c.op
  top := (LinearMap.mulRight Λ (f none)).ker
  mark j := (LinearMap.mulRight Λ (f j)).ker
  act_top _ v (e : v * _ = 0) := show v * c _ * _ = 0 by rw [(h ..).right_comm, e, zero_mul]
  act_mark _ _ v (e : v * _ = 0) := show v * c _ * _ = 0 by rw [(h ..).right_comm, e, zero_mul]

abbrev ofTuple (f : Option J → F) : Marked F F J F := ofKernels odds (evens <| f ·) fun _ _ => commute_halves ..

end Marked

def Factor.Coords (X : Factor) := {p : X.Var → Qbar // p ≠ 0 ∧ ∀ f ∈ X.eqs, MvPolynomial.aeval p f = 0}

namespace Blocks
variable (S : Blocks) (Λ : Type) [_root_.Ring Λ] [Algebra Qbar Λ]

def pointMark (p : ∀ i, (S.factor i).Coords) (c : S.ι → ℝ) : S.Mark := fun i => [({f | MvPolynomial.eval (p i).1 f = 0}, c i)]

abbrev Spot := (∀ i, (S.factor i).Coords) × (S.ι → Set.Iic (1 : ℚ))

variable {S} in
def Spot.mark (p : S.Spot) : S.Mark := S.pointMark p.1 fun i => (p.2 i).1

variable {S} in
def Spot.dual (δ : ℝ) (p : S.Spot) : S.Mark := S.pointMark p.1 fun i => δ - (p.2 i).1

theorem mul_mem_baseChange {S : Blocks} {Λ : Type} [_root_.Ring Λ] [Algebra Qbar Λ] {A : Submodule Qbar S.Ring} (c : Λ) {v} (h : v ∈ A.baseChange Λ) :
    v * c ⊗ₜ 1 ∈ A.baseChange Λ := by
  obtain ⟨v, rfl⟩ := h
  induction v with
  | tmul a f => simpa using Submodule.tmul_mem_baseChange_of_mem _ f.2
  | add _ _ a b => simpa [add_mul] using add_mem a b

@[simps top mark] def marked (u : S.ι → ℕ) : Marked Λ Λ S.Mark (Λ ⊗[Qbar] S.Ring) where
  act :=
    { toFun c := .mulRight Λ (c.unop ⊗ₜ 1)
      map_one' := LinearMap.ext mul_one
      map_mul' _ _ := by ext; simp
      map_zero' := by simp
      map_add' _ _ := by ext; simp [add_tmul, mul_add] }
  top := ⊤
  mark m := (((m.ideal u).map S.reduce).restrictScalars Qbar).baseChange Λ
  act_top _ _ := id
  act_mark _ _ _ := mul_mem_baseChange _

def lineSpace (u : S.ι → ℕ) (g : S.ι → ℤ) : Marked Λ Λ S.Mark (Λ ⊗[Qbar] S.Ring) :=
  (S.marked Λ u).restrict (((S.forms Qbar g).map S.reduce.toLinearMap).baseChange Λ) fun _ _ => mul_mem_baseChange _

end Blocks

def Problem.ofTuple {S : Blocks} {F : Type} (δ : ℝ) (f : Option S.Spot → F) : Problem S F Unit := .range fun p => (p.elim .zero (·.dual δ), fun _ => f p)

def Problem.conds {S : Blocks} {F α : Type} (W : Problem S F α) : Marked.Conds S.Mark F α := Prod.map some id '' W

namespace Germs
open Marked
variable {F R J : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] (γ : Germs F R) {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  (w : ℕ → ℝ) (x : ∀ i, Marked R R J (V i))

def IsNear (c : ℝ) (f : Option J → F) (s : Finset J) (ε : ℝ) : Prop := ∀ᶠ i in γ.filter, ∀ (α : Type) [Fintype α] (W : Conds J R α), W.Uses s →
  |(x i).dim W / w i - c * (ofTuple fun j => γ.lift (f j) i).dim W| ≤ ε * Fintype.card α

def IsModel (c : ℝ) (f : Option J → F) : Prop := 0 < c ∧ ∀ s, ∀ ε > 0, γ.IsNear w x c f s ε

def IsRational : Prop := ∀ s, ∀ ε > 0, ∃ c > 0, ∃ f, γ.IsNear w x c f s ε

end Germs
end GaussianVarieties
