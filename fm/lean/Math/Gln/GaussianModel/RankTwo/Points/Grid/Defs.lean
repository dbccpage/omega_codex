import Gln.GaussianModel.RankTwo.Points.FarLegs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Defs

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter MeasureTheory ValuedField Finset Lin.Sub
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) (Λ : Levels W)

abbrev latticeMean : Weight (F.I → Lattices.Lat) := .ulim F.𝒰 fun _ => .ofMeasure volume

abbrev slopeMean : Weight (F.I → ℕ) := .ulim F.𝒰 fun i => slopes (F.p i)

abbrev cross (l : F.I → Lattices.Lat) (y x : F.I → ℕ) : F.Pt := fun i => crossing (F.p i) (l i) (y i) (x i)

def zeros (l : F.I → ℝ) (c : F.I → Qbar) (n : ℕ) : F.K.Sub Unit := F.limit.lim fun i => (Λ.frame (l i)).kernel Unit 1 (c i) (n : ℝ)⁻¹

def polys (l : F.I → ℝ) (v : ℝ) : F.K.Sub Unit := F.limit.lim fun i => (Λ.frame (l i)).polys Unit v

structure IsCopy (X : Samp F.K F.Pt) (N : F.K.Sub Unit) (A : F.Pt → F.K.Sub Unit) : Prop where
  hasLim : HasLim A
  source : On Λ.sitesᶜ N
  kernel (z) : On Λ.sitesᶜ (A z)
  le (z) : A z ≤ N
  eq : sampledSystem₂ N A = X

def rowLen (M : ℕ) {n} (A : F.Pt → F.K.Sub Unit) (Y : F.K.Mod Unit) (Θ : ℝ) (l : F.I → Lattices.Lat) (y : F.I → ℕ) (x : Fin n → F.I → ℕ) : ℝ :=
  M * len Y (univ.inf fun c => ball Θ ⊔ sub (zeros F Λ (fun _ => M) (fun i => (cross F l y (x c) i).2) n ⊔ A (cross F l y (x c))))

def RowRule (X : Samp F.K F.Pt) (b : ℝ) : Prop := ∀ ⦃N A⦄, IsCopy F Λ X N A → ∀ Θ ≥ 0, ∀ η > 0, ∀ᶠ M in atTop, ∀ᶠ n in atTop,
  (latticeMean F fun l => slopeMean F fun y => (slopeMean F).pow n (rowLen F Λ M A (lat N) Θ l y)) ≤ F.w X.rank * (Θ ^ 2 / 2 + b * Θ) + η

def columnLen (M : ℕ) {n} (A : F.Pt → F.K.Sub Unit) (N : F.K.Sub Unit) (Θ v : ℝ) (D : Finset ℝ) (l : F.I → Lattices.Lat) (y : Fin n → F.I → ℕ)
    (x : F.I → ℕ) : ℝ :=
  M * len ((D.sup fun t => twist t (lat (polys F Λ (fun i => F.p i * M) ((t + v) / M)))) ⊓ lat N) (univ.inf fun r =>
    ball Θ ⊔ sub (zeros F Λ (fun i => F.p i * M) (fun i => (intEmb auxMu * (x i - y r i : Qbar))⁻¹) n ⊔ A (cross F l (y r) x)))

def ColumnRule (X : Samp F.K F.Pt) (a : ℝ) : Prop :=
  ∀ ⦃N A⦄, IsCopy F Λ X N A → ∀ Θ ≥ 0, ∀ v > 0, ∀ η > 0, ∀ D, (∀ t ∈ D, 0 ≤ t) → ∀ᶠ M in atTop, ∀ᶠ n in atTop,
    (latticeMean F fun l => (slopeMean F).pow n fun y => slopeMean F (columnLen F Λ M A N Θ v D l y)) ≤ F.w X.rank * ((Θ + v) ^ 2 / 2 + a * (Θ + v)) + η

def fibreRank (M n : ℕ) (l : F.I → ℝ) (v : ℝ) (N : F.K.Sub Unit) {k} (c : Fin k → F.I → ℕ) (A : Fin k → F.K.Sub Unit) : ℝ :=
  M * exc (red (polys F Λ l (v / M)) ⊓ red N) (univ.inf fun j => red (zeros F Λ l (fun i => c j i) n) ⊔ red (A j))

def FillsRows (V : Samp F.K F.Pt) (a η : ℝ) : Prop := ∀ ⦃N A⦄, IsCopy F Λ V N A → ∀ᶠ M : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k * M ≤ a * n →
  (k * M / n - η) * F.w V.rank ≤ latticeMean F fun l => (slopeMean F).pow k fun y => slopeMean F fun x =>
    fibreRank F Λ M n (fun i => F.p i * M) η N y fun r => A (cross F l (y r) x)

def FillsColumns (V : Samp F.K F.Pt) (a η : ℝ) : Prop := ∀ ⦃N A⦄, IsCopy F Λ V N A → ∀ᶠ M : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k * M ≤ a * n →
  (k * M / n - η) * F.w V.rank ≤ latticeMean F fun l => slopeMean F fun y => (slopeMean F).pow k fun x =>
    fibreRank F Λ M n (fun _ => M) η N x fun c => A (cross F l y (x c))

end RankTwoForms.Points.Grid
