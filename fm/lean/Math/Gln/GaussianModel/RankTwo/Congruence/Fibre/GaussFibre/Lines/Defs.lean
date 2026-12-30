import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.RandomGrid

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Lines
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Points Points.Grid Component.JetRanks
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) [F.Principal] [Countable F.I]

structure Axes where
  P : F.Polys
  Λ : Levels W
  disjoint : Disjoint P.low.sites Λ.sites
  copy : ∃ g, Λ = (Grid.levels W).move g

variable {F}

def Axes.sites (x : Axes F) : Set Site := x.P.low.sites ∪ x.Λ.sites

abbrev Axes.mesh (x : Axes F) (r D q M u : ℕ) [NeZero M] (A : F.Pt → F.K.Sub Unit) (ω : Draw F) :=
  drawn M x.P x.disjoint (M * u) (q : ℝ)⁻¹ (fun i => -LocalRingAtPrime.dir (F.p i)) A (r * u) (D * q) ω

variable (F)

def axes : Filter (Axes F) := ⨅ T : {T : Set Site // T.Countable}, 𝓟 {x | Disjoint x.sites T.1}

def Shares : Prop := ∀ {A : F.Pt → F.K.Sub Unit} [HasLim A] {σ b : ℝ}, 0 < σ → 1 ≤ b → F.Algebraic F.typicalPt A (σ * b) →
  (∀ᶠ z in F.typicalPt, rk (A z) = 1 - σ) → ∀ Y : F.K.Res.Sub Unit, ∀ᶠ x in axes F, ∀ m i : ℕ, ∀ᶠ D in atTop, ∀ᶠ q in atTop,
    ∀ (r M u : ℕ) [NeZero M] y, |(drawMean F fun ω => exc (Y.pow (Fin m)) ((x.mesh r D q M u A ω).window (Fin (2 * D)) (Fin m) i y)) -
      m * F.gauss.share (fun z => red (A z)) Y| ≤ 100 * σ * b

def Fills (V : Samp F.K F.Pt) (v : ℝ) (r m : ℕ) (η : ℝ) : Prop := ∀ (B) [HasLim B], sampledSystem₂ ⊤ B = V →
  ∀ᶠ x in axes F, ∀ᶠ D in atTop, ∀ᶠ q in atTop, ∀ᶠ M : ℕ in atTop, ∀ [NeZero M], ∀ᶠ u in atTop, (1 - η) * (r * m * v) ≤ M * drawMean F fun ω =>
    (x.mesh r D q M u B ω).rank (Fin m) ((x.mesh r D q M u B ω).window (Fin (2 * D)) (Fin m) 0) (1 / M) univ

end RankTwoForms.Congruence.Fibre.Lines
