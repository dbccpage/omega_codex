import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter

open Classical in
def radix (E : Type) [Ring E] : ℕ := if (2 : E) = 0 then 3 else 2

class HasScalars (E : Type) [VField E] where
  ϖ (s : ℝ) : Scalar E
  ϖ_add (s s' : ℝ) : ϖ (s + s') = ϖ s * ϖ s'
  v_ϖ (s : ℝ) : v (algebraMap _ E (ϖ s)) = s
  roots (n : ℕ) : ∃ ζ : Scalar E, IsPrimitiveRoot ζ (radix E ^ n)

@[inherit_doc HasScalars.ϖ] def ϖ (E : Type) [VField E] [HasScalars E] (s : ℝ) : Scalar E := HasScalars.ϖ s

abbrev Stage : Type := (Ordinal.omega 1).ToType

structure Chain (E : Type) [VField E] where
  ultra : Ultrafilter ℕ
  ultra_le : (ultra : Filter ℕ) ≤ atTop
  term : Stage → Type
  [field : ∀ L, VField (term L)]
  incl (L : Stage) : term L →ᵥ E
  union (a : E) : ∃ L, a ∈ range (incl L)
  lim (L : Stage) : Lim ultra (fun _ => term L) E
  lim_const (L : Stage) (a : term L) : lim L (fun _ => a) = incl L a
  lim_mem {L L' : Stage} (a : ℕ → term L) : L < L' → lim L a ∈ range (incl L')
  lim_consts (L : Stage) (a : ℕ → term L) : (∀ n, a n ∈ consts (term L)) → lim L a ∈ consts E

attribute [instance] Chain.field

class HasLimits (E : Type) [VField E] extends HasScalars E where
  chain : Chain E
  ϖ_mem (L : Stage) (s : ℝ) : algebraMap _ E (ϖ s) ∈ range (chain.incl L)
  root_mem (L : Stage) {ζ : Scalar E} {n : ℕ} : ζ ^ radix E ^ n = 1 → algebraMap _ E ζ ∈ range (chain.incl L)

@[ext] structure Spot (E : Type) [VField E] where
  root : Scalar E
  depth : ℝ
  isRoot : ∃ n, root ^ radix E ^ n = 1

namespace Spot
variable {E : Type} [VField E]

def val [HasScalars E] (x : Spot E) : Scalar E := x.root * ϖ E x.depth

@[simp] theorem root_ne_zero (x : Spot E) : x.root ≠ 0 := fun h => by
  obtain ⟨n, e⟩ := x.isRoot
  rw [h, zero_pow (by unfold radix; split_ifs <;> simp)] at e; exact zero_ne_one e

instance instMul : Mul (Spot E) := ⟨fun x y => ⟨x.root * y.root, x.depth + y.depth, by
  obtain ⟨m, e⟩ := x.isRoot; obtain ⟨n, f⟩ := y.isRoot
  exact ⟨m + n, by rw [mul_pow, pow_add, pow_mul, e, pow_mul', f]; simp⟩⟩⟩

instance instOne : One (Spot E) := ⟨1, 0, 0, by simp⟩
instance instInv : Inv (Spot E) := ⟨fun x => ⟨x.root⁻¹, -x.depth, x.isRoot.imp fun _ e => by simp [e]⟩⟩

instance : CommGroup (Spot E) where
  mul_assoc _ _ _ := Spot.ext (mul_assoc ..) (add_assoc ..)
  mul_comm _ _ := Spot.ext (mul_comm ..) (add_comm ..)
  one_mul _ := Spot.ext (one_mul _) (zero_add _)
  mul_one _ := Spot.ext (mul_one _) (add_zero _)
  inv_mul_cancel x := Spot.ext (inv_mul_cancel₀ x.root_ne_zero) (neg_add_cancel _)

end Spot

open HasLimits in
structure IsAutomorphism {E : Type} [VField E] [HasLimits E] (σ : E →ᵥ E) : Prop where
  const {c : E} : c ∈ consts E → σ c = c
  spot (x : Spot E) : σ (algebraMap _ E x.val) = algebraMap _ E x.val
  term (L : Stage) : σ '' range (chain.incl L) = range (chain.incl L)
  lim (L : Stage) (a b : ℕ → (chain (E := E)).term L) : (∀ n, σ (chain.incl L (a n)) = chain.incl L (b n)) → σ (chain.lim L a) = chain.lim L b

end QuaternionForms
