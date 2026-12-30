import Gln.GaussianModel.QuaternionForms.Foundations.ValuedField
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {ι : Type} {E : ι → Type} [∀ i, VField (E i)] {F : Type} [VField F]

structure Tight (l : Filter ι) (a : ∀ i, E i) : Prop where
  lies : Lies univ a
  small : ∀ ε > 0, ∃ s, ∀ᶠ i in l, rks s (a i) < ε

structure LawTo (l : Filter ι) (a : ∀ i, E i) (x : F) : Prop where
  lt {s r : ℝ} : rks s x < r → ∀ᶠ i in l, rks s (a i) < r
  gt {s s' r : ℝ} : s < s' → r < rks s x → ∀ᶠ i in l, r < rks s' (a i)

structure Lim (U : Ultrafilter ι) (E : ι → Type) [∀ i, VField (E i)] (F : Type) [VField F] where
  toFun : (∀ i, E i) → F
  map_one : toFun (fun _ => 1) = 1
  map_add {a b : ∀ i, E i} : Tight U a → Tight U b → toFun (fun i => a i + b i) = toFun a + toFun b
  map_mul {a b : ∀ i, E i} : Tight U a → Tight U b → toFun (fun i => a i * b i) = toFun a * toFun b
  map_smul (g : 𝔖) (a : ∀ i, E i) : toFun (fun i => g • a i) = g • toFun a
  lawTo {a : ∀ i, E i} : Tight U a → LawTo U a (toFun a)
  junk {a : ∀ i, E i} : ¬Tight U a → toFun a = 0

instance {U : Ultrafilter ι} : CoeFun (Lim U E F) fun _ => (∀ i, E i) → F := ⟨Lim.toFun⟩

attribute [simp] Lim.map_one Lim.map_smul

structure Ultraproduct (U : Ultrafilter ι) (E : ι → Type) [∀ i, VField (E i)] where
  carrier : Type
  [field : VField carrier]
  lim : Lim U E carrier
  onto (x : carrier) : ∃ a, Tight U a ∧ lim a = x
  mem_consts {x : carrier} : x ∈ consts carrier ↔ ∃ c : ∀ i, Const (E i), Lies univ c ∧ lim (fun i => c i) = x

variable (F) in
class HasPure : Prop where
  out (s : ℝ) : ∃ a : F, Within s s a

namespace Family

variable {κ : Type*} {α : κ → Type*} [∀ i, MulAction 𝔖 (α i)] {x : ∀ i, α i} {S : Set Site} {γ : Type*} [MulAction 𝔖 γ] {z : γ}

theorem lies_apply (l : Lies S x) (i) : Lies S (x i) := l.of fun _ e => congrFun e i
theorem apply_apart (h : x ⫫ z) (i) : x i ⫫ z := h.of fun _ e => congrFun e i

theorem lies_of_countable (c : S.Countable) (l : ∀ i, Lies S (x i)) : Lies S x :=
  ⟨S, subset_rfl, c, fun _ f => funext fun i => (l i).fixed f⟩

theorem lies_iff [Countable κ] : Lies S x ↔ ∀ i, Lies S (x i) := by
  refine ⟨lies_apply, fun l => ?_⟩
  choose T s c k using fun i => (l i).exists_countable
  exact (lies_of_countable (countable_iUnion c) fun i => (k i).mono (subset_iUnion T i)).mono (iUnion_subset s)

instance (priority := 90) nominal [Countable κ] [∀ i, Nominal (α i)] : Nominal (∀ i, α i) := ⟨fun _ => lies_iff.2 fun _ => Nominal.lies _⟩

end Family

end QuaternionForms
