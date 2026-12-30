import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.TowerLevels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.TotalSpace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.ProfileTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Square
import Gln.GaussianModel.FormsAsCovers.Correspondence.GeometricHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.EnoughThetaFunctions

noncomputable section
namespace FormsAsCovers.Summit.Main
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Close Filter Topology NumberField
open GaussianFoundations.Ideles (Place DegOne)
open FormsAsCovers.Infinity.True (IsFamily IsSmoothCusp IsAllowed)

structure Given where
  n : ℕ
  [field : HasField n]
  [pos : NeZero n]
  [principal : IsPrincipalIdealRing (𝓞 (Fld n))]
  [gauss : IsGauss (Fld n)]
  rank : 3 ≤ frank n
  ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedEmbedding.mixedSpace (Fld n))
  coords : ∀ v g a b, (ι g a b).2 v = g a b
  bases : Total.Bases n
  suits : bases.Suits ι
  φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ
  ne : φ ≠ 0
  bad : Finset (Place (Fld n))
  α : Place (Fld n) → Fin (frank n) → ℂ
  form : Grand.Cusp.IsForm bad α φ
  ramanujan : ∀ 𝔭 ∉ bad, ∀ i, ‖α 𝔭 i‖ = 1
  level : ℕ+
  allowed : ∃ μ, IsSmoothCusp ι level μ φ ∧ IsAllowed ι μ φ

attribute [instance] Given.field Given.pos Given.principal Given.gauss

instance (G : Given) : NeZero (2 * frank G.n - 2) := ⟨by have := G.rank; omega⟩

variable (G : Given)

structure Universe where
  L : GaussianFoundations.Lin
  [world : GaussianFoundations.World L]
  [arith : Arith L]
  Z : GaussianFoundations.Flow
  W : GaussianFoundations.Integers.Cover (thetaCode L) Z
  Λ : LanglandsGroupTheory.Labels W (Fld G.n)
  Fr : DegOne (Fld G.n) → flow Λ
  abs : LanglandsGroupTheory.IsAbsolute W
  isTrue : Λ.IsTrue (Period.Fast.ordinary L G.n)
  frob : AreFrobenius Λ Fr
  recurrence : Recurrence (Fld G.n)
  solves (N : ℕ) [NeZero N] : Tests.Cusp.IsTame N G.φ → ∀ᶠ S in atTop, Fibres.Solves N Fr S G.φ recurrence
  recurrence_eq : recurrence = Fibres.recurrence (G.bad.eventually_cofinite_notMem.mono G.ramanujan) 2

attribute [instance] Universe.world Universe.arith

variable {G} in
def Universe.IsUncorrelated (U : Universe G) : Prop := ∀ C : LieCover U.Λ, C.IsStraight →
  Spreads (C.q ∘ U.Fr) (fun v => (∑ i, G.α v i).re) 0 ∧ Spreads (C.q ∘ U.Fr) (fun v => (∑ i, G.α v i).im) 0

structure Scene extends Universe G where
  hodge : Robustness.Polytopes.Ready L G.n
  exists_hodge_enlargement ⦃T : Set (Grand.Test (Fin G.n) ℝ)⦄ ⦃A : Set _⦄ : T.Countable → A.Countable → ∃ c : Robustness.Polytopes.Ready L G.n, c.𝔾 = hodge.𝔾 ∧ c.𝓖 = hodge.𝓖 ∧ T ⊆ c.V ∧ A ⊆ c.A
  𝓗 : Grand.Setting L (Graph.base G.n)
  surface : Total.Surface L G.n
  T : Total hodge.𝓖 𝓗 surface
  target : T.IsTarget
  bases : T.bases = G.bases
  regular : Total.Regular T.base
  receives : FormsAsCovers.Cover.ClassField.Receives G.n surface.F

variable {G} in
abbrev Scene.𝓖 (X : Scene G) := X.hodge.𝓖

variable {G} (X : Scene G)

abbrev Scene.pr (p : X.T.P) : Pair G.n := (X.T.place p).1

structure Tower (S : Finset (Place (Fld G.n))) where
  towerLevels : Fibres.TowerBands X.Fr S X.pr
  under (j) : ∃ F : Total.Surface X.L G.n, F.F = .of (towerLevels.C j).cover ∧ F.F.field ≤ X.surface.F.field
  nested (i) : ∀ᶠ j in atTop, towerLevels.C i ≤ towerLevels.C j
  agree (i j) : towerLevels.C i ≤ towerLevels.C j → ∀ p, LieCover.Agree (towerLevels.C i) (towerLevels.C j) ((towerLevels.X i).order p) ((towerLevels.X j).order p)
  solutions (D : LieCover X.Λ) : ∀ᶠ j in atTop, ∀ f, X.recurrence.Holds (D.q ∘ X.Fr) f → ∃ g, X.recurrence.Holds ((towerLevels.C j).q ∘ X.Fr) g ∧ f ∘ D.q = g ∘ (towerLevels.C j).q
  finer (C : LieCover X.Λ) (j : ℕ) : ∃ (D : LieCover X.Λ) (F : _) (T : Total X.𝓖 X.𝓗 F) (f : X.T.Hom T) (A : D.TotalSpaceBandData X.Fr S T), C ≤ D ∧ towerLevels.C j ≤ D ∧ D.IsStraight ∧
    T.bases = G.bases ∧ T.IsTarget ∧ ∀ i, towerLevels.C i ≤ D → ∀ p : T.Seen, LieCover.Agree (towerLevels.C i) D ((towerLevels.X i).order (f.below p)) (A.bands.order p.1)

structure Classes {k N : ℕ} [NeZero N] {ε : ℝ} (A : Exact.TubeFamily N (X.T.moved k) ε) (o : ℕ) (η : ℝ) (κ : Exact.TheoryConstantsCost) (S : Finset (Place (Fld G.n))) where
  family : IsFamily (X.T.moved k)
  level : G.level.1 ∣ N
  bad : G.bad ⊆ S
  good : ∀ 𝔭 ∉ S, ↑N ∉ 𝔭.asIdeal ∧ ↑A.d ∉ 𝔭.asIdeal
  solves : Fibres.Solves N X.Fr S G.φ X.recurrence
  small : η ∈ Set.Ioc 0 (1 / 30)
  (ψ ρ : ℝ → ℝ)
  bell : Near.IsBell η ψ
  cutoff : Near.IsBell (2 * η) ρ
  profiles : Infinity.True.AreBandCutoffProfiles η ψ ρ
  (V V' : Exact.Positions X.T.P k → ℝ)
  outer : A.IsBand o ψ V
  inner : A.IsBand o (ψ · / 2) V'
  far : Exact.Suite A V (fun a => Tests.Cusp.weight N (cond a G.φ (Complex.I • G.φ)) (ρ ·)) o κ
  graphs (a) : (far.ζ a).HasGraphs (X.T.moved k) (fun q => (X.T.moved k q).chain.z) V (fun q => Exact.graphOf X.T.bases.K' (X.T.moved k q).det) far.H far.Z κ (frank G.n - 1)
  calm (a) : (far.ζ a).HasSmallDefect (X.T.moved k) V far.H far.Z κ
  near : Exact.Suite A V' (fun a => Tests.Cusp.weight N (cond a G.φ (Complex.I • G.φ)) (ρ ·)) o κ
  kit : Fibres.FactorBandData N X.pr S G.φ κ
  class_params_eq : kit.ψ = (ψ · / 2 / 8) ∧ kit.η = η ∧ kit.ρ = ρ ∧ ∀ s, kit.B s = V ∘ Exact.place k (-s)
  rim (s) : letI B := V' ∘ Exact.place k (-s) ⊓ (2⁻¹ : ℝ) • V ∘ Exact.place k (-s) - Real.exp (s / 2) • fun p => (X.pr p).chain.z
    kit.V s = B ⊔ 0 ∧ Near.IsStrip X.pr S kit.ψ (-s) B
  areFar (B : X.T.counted.Atlas) : kit.AreFar B.model (fun p => (X.pr p).det.z) fun p => (X.pr p).det.mirror.z
  mix (z s) : ∃ x y : ℝ, max |x| |y| ≤ Real.exp ((frank G.n - 1) / 2 * -s) ∧ kit.ζ z s = x • (far.ζ true).pull (Exact.place k (-s)) + y • (far.ζ false).pull (Exact.place k (-s))

structure Atlases where
  one : X.T.counted.Atlas
  two : X.target.square.counted.Atlas
  above : X.target.square.Above one two
  spare : Transport.IsSpare one.model ∧ Transport.IsSpare two.model

variable (G) in
structure Choices extends Scene G where
  (k o N : ℕ)
  [pos : NeZero N]
  ε : ℝ
  tube_family : Exact.TubeFamily N (T.moved k) ε
  η : ℝ
  κ : Exact.TheoryConstantsCost
  S : Finset (Place (Fld G.n))
  classes : Classes toScene tube_family o η κ S
  tower : Tower toScene S
  atlases : Atlases toScene

attribute [instance] Choices.pos

variable (G) in
def choices : Filter (Choices G) := ⨆ X : Scene G, atTop.bind fun k => atTop.bind fun o => (⨅ M : ℕ+, 𝓟 {N : ℕ+ | M ∣ N}).bind fun N => (𝓝[>] 0).bind fun ε =>
  ⨆ A : Exact.TubeFamily N (X.T.moved k) ε, atTop.bind fun S => (𝓝[>] 0).bind fun η => atTop.bind fun κ => ⨆ (K : Classes X A o η κ S) (B : Tower X S),
    X.T.counted.aligned.bind fun one => X.target.square.counted.aligned.bind fun two => ⨆ (above) (spare), pure ⟨X, k, o, N, ε, A, η, κ, S, K, B, one, two, above, spare⟩

theorem eventually_choices {p : Choices G → Prop} : (∀ᶠ C in choices G, p C) ↔ ∀ X : Scene G, ∀ᶠ k in atTop, ∀ᶠ o in atTop, ∀ᶠ N : ℕ+ in ⨅ M : ℕ+, 𝓟 {N | M ∣ N},
    ∀ᶠ ε in 𝓝[>] 0, ∀ A : Exact.TubeFamily N (X.T.moved k) ε, ∀ᶠ S in atTop, ∀ᶠ η in 𝓝[>] 0, ∀ᶠ κ in atTop, ∀ (K : Classes X A o η κ S) B, ∀ᶠ one in X.T.counted.aligned,
      ∀ᶠ two in X.target.square.counted.aligned, ∀ above spare, p ⟨X, k, o, N, ε, A, η, κ, S, K, B, one, two, above, spare⟩ := by
  simp only [choices, eventually_iSup, eventually_bind, eventually_pure]

end FormsAsCovers.Summit.Main
