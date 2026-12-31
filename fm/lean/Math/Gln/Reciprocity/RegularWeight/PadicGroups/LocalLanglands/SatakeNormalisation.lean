import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace WeilDeligneDictionary
variable {x : LF} {n : ℕ}
def Spherical (σ : Irr x n) (a : Multiset ℂ) : Prop := a.card = n ∧ ∃ y : σ.V, y ≠ 0 ∧ (∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k y = y) ∧
  ∀ ϖ, RamanujanSelberg.Unif x.v ϖ → ∀ i ≤ n, ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO x.v n) ((RamanujanSelberg.blockScalarDiagonal i ϖ : x.G n) : _ ⧸ RamanujanSelberg.KO x.v n), σ.π h.out y =
    ((√(RamanujanSelberg.q x.v) : ℂ) ^ (i * (n - i)) * a.esymm i) • y
def Regular (V : WD x n) : Prop :=
  ∀ Z : Mat n, (∀ w, V.ρ w * Z = nrm (-1) w • (Z * V.ρ w)) → Z * V.N = V.N * Z → Z = 0
def Satake (r : Rec) : Prop := ∀ x n (σ : Irr x n),
  ((∃ y : σ.V, y ≠ 0 ∧ ∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k y = y) ↔ (r x n σ).Unr) ∧
  ((r x n σ).Unr → ∃ a, Spherical σ a) ∧
  ∀ a, Spherical σ a → ∀ Φ, deg Φ = -1 → ((r x n σ).ρ Φ).charpoly.roots = a
def GenIff (r : Rec) : Prop := ∀ x n (σ : Irr x n), σ.Generic ↔ Regular (r x n σ)
def Checks : Prop := ∀ a ε r, IsLocalLanglandsData a ε r → Satake r ∧ GenIff r
end WeilDeligneDictionary
