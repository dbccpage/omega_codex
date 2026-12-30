import Gln.GaussianModel.RankTwo.Multipliers.CentresAndBalls
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {q : ℕ}

def tower : ∀ q : ℕ, Ultrafilter (Fin q → ℕ)
  | 0 => pure Fin.elim0
  | q + 1 => (uiter (hyperfilter ℕ) fun _ => tower q).map fun p => Fin.snoc (α := fun _ => ℕ) p.2 p.1

theorem eventually_tower {P : (Fin (q + 1) → ℕ) → Prop} :
    (∀ᶠ x in tower (q + 1), P x) ↔ ∀ᶠ n in hyperfilter ℕ, ∀ᶠ x in tower q, P (Fin.snoc (α := fun _ => ℕ) x n) := eventually_uiter

theorem tendsto_tower (i : Fin q) : Tendsto (· i) (tower q : Filter (Fin q → ℕ)) (hyperfilter ℕ : Filter ℕ) := by
  induction q with
  | zero => exact i.elim0
  | succ q h =>
    refine tendsto_iff_eventually.2 fun P m => eventually_tower.2 ?_
    induction i using Fin.lastCases with
    | last => simpa
    | cast i => simpa using (h i).eventually m

theorem tendsto_split : Tendsto (fun x => (x (.last q), Fin.init x)) (tower (q + 1) : Filter (Fin (q + 1) → ℕ)) (uiter (hyperfilter ℕ) fun _ => tower q : Filter _) :=
  tendsto_iff_eventually.2 fun P m => eventually_tower.2 (by simpa using m)

namespace Ground
variable (K : Ground)

def centres (q) (i : Fin q) : Centre K (K.upow (tower q)) where
  toHom := K.diag _
  value := (FieldUltraproduct.reindex (fun _ => K.k) (tendsto_tower i)).toPartialFieldEmb _
  value_const _ := FieldUltraproduct.reindex_ultrapowerDiagonal ..

end Ground
end RankTwoForms
