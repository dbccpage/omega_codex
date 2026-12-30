import Gln.GaussianModel.Varieties.BlockProducts
import Gln.GaussianModel.Cohomology.Motive.Main

noncomputable section

namespace GaussianVarieties
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety

variable {F F' R : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] {X : Variety Qbar} {S : Blocks}

def Blocks.volAt (S : Blocks) (n : ℕ) : ℝ := S.vol (S.units n)

theorem Blocks.volAt_pos (S : Blocks) {n : ℕ} (h : 0 < n) : 0 < S.volAt n := Blocks.vol_pos _ (Blocks.units_pos _ (Nat.cast_pos.2 h))

@[simp] theorem Blocks.volAt_prod (S T : Blocks) (n : ℕ) : (S.prod T).volAt n = S.volAt n * T.volAt n := Blocks.vol_prod ..

theorem Germs.volAt_pos (γ : Germs F R) (S : Blocks) (i : ℕ) : 0 < S.volAt (γ.n i) := S.volAt_pos (γ.pos i)

@[simp] theorem Germs.volAt_ne (γ : Germs F R) (S : Blocks) (i : ℕ) : S.volAt (γ.n i) ≠ 0 := (γ.volAt_pos S i).ne'

def Embedded.Positive (e : Embedded X S) (E : X.Rep R) : Prop := ∀ v, E.Fine (e.unit v)

variable (R) in
def Embedded.norm (e : Embedded X S) (u : S.ι → ℕ) : Seminorm ℝ (ClassSpace X R) :=
  sSup {p | ∀ E : X.Rep R, e.Positive E → p E.cl ≤ E.dimH 0 ((S.width + 1) • e.unit u)}

set_option linter.unusedVariables false in
def Λ (X : Variety Qbar) [Embedded X S] (γ : Germs F R) : Type := Fin (Module.finrank ℝ (ClassSpace X R)) → ℝ

variable [e : Embedded X S] (γ : Germs F R)

instance : NormedAddCommGroup (Λ X γ) := inferInstanceAs (NormedAddCommGroup (Fin _ → ℝ))
instance : NormedSpace ℝ (Λ X γ) := inferInstanceAs (NormedSpace ℝ (Fin _ → ℝ))
instance : FiniteDimensional ℝ (Λ X γ) := inferInstanceAs (FiniteDimensional ℝ (Fin _ → ℝ))

theorem Λ.finrank_eq : Module.finrank ℝ (Λ X γ) = Module.finrank ℝ (ClassSpace X R) := Module.finrank_fin_fun ℝ

def Λ.cast (γ' : Germs F' R) : Λ X γ ≃L[ℝ] Λ X γ' := .refl ℝ (Λ X γ)

def Germs.BoundedCl (x : ℕ → ClassSpace X R) : Prop := ∃ C, ∀ᶠ i in γ.filter, e.norm R (S.units (γ.n i)) (x i) ≤ C * S.volAt (γ.n i)

class _root_.RamanujanBound.Variety.Map.Moderate {Y : Variety Qbar} {T : Blocks} [e' : Embedded Y T] (f : Map Y X) : Prop where
  out : ∃ C : ℕ, ∀ n > 0, Y.Generated (C • e'.unit (T.units n) - f.deg (e.unit (S.units n)))

end GaussianVarieties
