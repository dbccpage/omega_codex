import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.UniformGrowthBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.GenericAtlasGradingVariables
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.ProductWithLine

noncomputable section
namespace FormsAsCovers.Summit.Transport
open GaussianFoundations.Laurent Grand Grand.Variety Filter

def RaysOnLines (r m : ℕ) : ℕ → ∀ {k F E : Type} [OpField k] [Algebra ℚ k] [OpField F] [Consts k F] [HasPoints k F] [AddCommGroup E] [Module ℚ E] {d : ℕ}, Chart k F E d → ℕ → Prop
  | 0 => fun A => HasRays r m A.variety
  | j + 1 => fun A => beforeLine (fun B => RaysOnLines r m j B) A

theorem exists_raysOnLines (r m j : ℕ) : ∀ {k F E : Type} [OpField k] [Algebra ℚ k] [OpField F] [Consts k F] [HasPoints k F] [AddCommGroup E] [Module ℚ E] {d : ℕ}
    (A : Chart k F E d), Rate.IsUniform A.variety → ∃ e, RaysOnLines r m j A e := by
  induction j with
  | zero => exact fun _ u => exists_hasRays u r m
  | succ j ih => exact fun A => exists_beforeLine _ (fun B => ih B) A

variable {P : Type} {d : ℕ}

structure IsSpare [Limit.Divisors P] (X : Summit.Model P d) : Prop where
  hard : RamanujanBound.IsHard (lin X.k)
  spare (n r m j : ℕ) : HasCompanionCharts X n (RaysOnLines r m j)

theorem IsSpare.line [Limit.Divisors P] {X : Summit.Model P d} (h : IsSpare X) : IsSpare X.line := ⟨h.1, fun n r m j => .line (h.2 n r m (j + 1))⟩

theorem eventually_isSpare [Graph.Meets d P] (W : Counted P) : ∀ᶠ A in W.models, IsSpare A.model :=
  (eventually_hasCompanionCharts (p := fun (i : ℕ × ℕ × ℕ) _ A => RaysOnLines i.1 i.2.1 i.2.2 A) fun _ _ A => exists_raysOnLines _ _ _ A).mono fun _ h =>
    ⟨inferInstanceAs (RamanujanBound.IsHard (lin W.K)), fun n r m j => h n (r, m, j)⟩

end FormsAsCovers.Summit.Transport
