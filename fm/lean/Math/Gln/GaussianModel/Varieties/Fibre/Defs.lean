import Gln.GaussianModel.Varieties.WeilCohomology.BlockMaps
import Gln.GaussianModel.Varieties.Fibre.ReductionModPrime

noncomputable section
namespace GaussianVarieties
open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Fibre
open Weil

variable (X : Factor) (m : ℕ)

abbrev base : Obj := ⟨X.blocks.var Qbar⟩

abbrev power : Obj := ⟨(X.power m).var Qbar⟩

variable {m}

theorem exists_proj (k : Fin m) : ∃ f : power X m ⟶ base X, IsBlock f fun _ => k := exists_block _ (fun _ => rfl) fun _ => rfl

def proj (k : Fin m) : power X m ⟶ base X := (exists_proj X k).choose

theorem isBlock_proj (k : Fin m) : IsBlock (proj X k) fun _ => k := (exists_proj X k).choose_spec

variable {X} in
def perms (T : Theory ℝ Obj) (φ : T.A (base X ⊗ base X)) (c : Equiv.Perm (Fin m) → ℝ) : T.A (power X m ⊗ power X m) :=
  ∑ σ, c σ • ∏ k, T.pull (lift (fst .. ≫ proj X k) (snd .. ≫ proj X (σ k))) φ

end Fibre
end GaussianVarieties
