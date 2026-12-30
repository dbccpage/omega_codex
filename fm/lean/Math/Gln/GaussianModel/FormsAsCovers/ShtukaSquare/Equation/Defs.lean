import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Cells
import Gln.GaussianModel.AllRanks.Values.Frames
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.Defs
namespace FormsAsCovers.Blur.Equation
open Curves Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology MeasureTheory Diagonal Skoda
open QuaternionForms hiding red ulim Profile
open Maass (Profile)
open Grand.Variety (late)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Square L n) (𝓖 : Setting L n)

structure Chart (W t δ : ℝ) where
  T : Maass.Frame (Sht (matrices L) n) (FarGroup n) (V n)
  full : Value.Full (Sht.line _ n) W T
  α : Profile (FarGroup n)
  pos : 0 < α.mass
  wide : 2 * α.mass ≤ W
  ι : Type
  [finite : Finite ι]
  cell : V n → ι
  measurable (i : ι) : MeasurableSet (cell ⁻¹' {i})
  ψ : ι → Profile (FarGroup n)
  near (a : V n) : (ψ (cell a) - α.about (shift a) : Profile _).mass ≤ δ * α.mass
  p : ι → S.R₁
  mem (i : ι) : p i ∈ S.sec₁ t
  kills (i : ι) (e : S.F₁) : ran e ≤ S.emb (T.K ((ψ i).about 0)) → ‖p i * UltraPower.diag late e‖ ≤ δ * (α.mass / W)
  sites : Set Site
  countable : sites.Countable
  subset : T.sites ⊆ sites
  lies (i : ι) : Lies sites (p i)

attribute [instance] Chart.finite

variable {S 𝓖}

noncomputable def valueAt (P : Places S 𝓖) (x : P.Index) (j : S.F₁ →ₒ S.F) (t : ℝ) (s : S.R₁) : P.Field x := P.val x (UltraPower.map late j (S.Θ (-t) * s))

def Chart.IsSound {W t δ : ℝ} (C : Chart S W t δ) {E : Type} [VField E] (val : S.R₁ → E) (ν : Measure (V n)) (η : ℝ) : Prop :=
  ∃ k : ℕ, k * C.α.mass ≤ W ∧ Measure.pi (fun _ : Fin k => ν)
    {a | ∀ c : Fin k → E, (∀ i, 0 ≤ v (c i)) → rks η (∑ i, c i * val (C.p (C.cell (a i)))) ≤ 1 - δ} ≤ .ofReal δ

variable (S 𝓖) in
def HasFrames : Prop := ∃ α₀ U, IsCompact U ∧ ∃ᶠ W in atTop, ∀ δ > 0, ∃ t > 0, ∀ B, IsCompact B → ∀ R : Set Site, R.Countable →
  ∀ j ∈ [S.y, S.x], ∀ P : Places S 𝓖, ∀ η > 0, ∃ 𝓒 : Set (Chart S W t δ), 𝓒.Countable ∧ (∀ C ∈ 𝓒, IsThin α₀ U C.α ∧ Disjoint C.sites R) ∧
    ∀ᵐ x ∂P.μ, ∃ C ∈ 𝓒, ∃ ν, Curves.Far B δ ν ∧ C.IsSound (valueAt P x j t) ν η

end FormsAsCovers.Blur.Equation
