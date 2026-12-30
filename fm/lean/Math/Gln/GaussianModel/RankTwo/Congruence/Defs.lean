import Gln.GaussianModel.RankTwo.Points.Legs.CanonicalQuadrics
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearLegRotation
import Gln.GaussianModel.RankTwo.Descent.Modules.ValuedFields
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Defs
import Gln.GaussianModel.RankTwo.Lattices.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent Heights.Complete ValuedField Filter Topology MeasureTheory

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}

variable (L S) in
structure Huge where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  old : SitedFieldEmbedding L K
  f : SitedFieldEmbedding S.const.lin K
  Q : Sample S f
  surface : Component.Surface K Q.P
  frames : Frames surface
  generic : Q.IsGeneric surface.g

attribute [instance] Huge.tensor Huge.valued

structure Kinds (φ : Lattices.Lat → ℝ) where
  (r C n : ℕ → ℝ)
  level : ℕ → Component.Level
  one_le (k) : 1 ≤ r k
  tendsto_r : Tendsto r atTop atTop
  n_mem (k) : n k ∈ Set.Icc (1 / 2) 1
  le_C (k) : 4 ≤ C k
  near (k Λ) : |level k Λ - φ Λ| ≤ 1 / r k ^ 2

abbrev Kinds.kind {φ} (𝒦 : Kinds φ) (k : ℕ) : Kind := .far (𝒦.r k) (𝒦.C k) (𝒦.n k) (𝒦.level k)

structure Kinds.Slow {φ} (𝒦 : Kinds φ) (η : ℝ) (g : ℝ → ℝ) : Prop where
  le_n (k) : 1 - η ≤ 𝒦.n k
  C_le : ∀ᶠ k in atTop, 𝒦.C k ≤ g (𝒦.r k)

structure Presentation {K : Lin} [Tensor K] [ValuedField K] {P : Type} (γ : Weight P) (T : Set Site) (B : P → K.Sub Unit) (X : Frame K P)
    (Y : K.Mod Unit) (n : ℕ) (δ ε : ℝ) where
  map : K.Map Unit (Fin n)
  on_map : On T map.graph
  image_le (z) : map.image (B z) ≤ (X.kernel z).pow _
  act_le : map.act (ball 0) ≤ Y.pow _
  rel : K.Mod (Fin n)
  rel_le : rel ≤ Y.pow _
  share : (γ fun z => len rel ((twist δ Y ⊔ sub (X.kernel z)).pow _)) ≤ ε * δ * (n * X.rank)
  onto : len (Y.pow _) (map.act (ball 0) ⊔ rel ⊔ (twist δ Y).pow _) ≤ ε * δ

variable [Sheaves L] [Places L] {W : AllFields τ L} {Y : Coordinate W} (R : S.Realises Y) (Θ : Integers.Theta L)

structure FarLegs (H : ℝ → ℝ) extends Coeff S where
  I : Type
  𝒰 : Ultrafilter I
  σ : I → LogLeg
  tendsto : Tendsto (fun i => (σ i).1) 𝒰 atTop
  turn : ∃ C, ∀ᶠ i in 𝒰, ‖(σ i).2‖ ≤ C
  generic : Tendsto (fun i => ((1, .exp (σ i)) : Leg × Leg)) 𝒰 genericLegs
  incl : SitedFieldEmbedding k (FieldUltrapower 𝒰 L)
  comm {ι : Type} [Finite ι] (X : S.const.lin.Sub ι) : incl (f X) = R.atLegs generic (S.const.incl X)
  low {ι : Type} [Finite ι] (Z : I → L.Sub ι) [HasLim Z] : (∀ i, Θ.field (Z i) ∧ Bdl (Z i)) → (∀ᶠ i in 𝒰, ht (Z i) ≤ H (σ i).1) → ∃ X, incl X = ulim 𝒰 Z

instance {H} (F : FarLegs R Θ H) : Unbounded (F.𝒰 : Filter F.I) := .of_tendsto F.tendsto

namespace Huge
variable (ℋ : Huge L S)

variable {R Θ} in
structure Limit {H φ v} {F : FarLegs R Θ H} (𝒦 : Kinds φ) (y : ℕ → Frame ℋ.K ℋ.Q.P × ℋ.K.Mod Unit) (M : DegreeOneModuleWithFarModel F.toCoeff v) where
  (k n : F.I → ℕ)
  (s δ : F.I → ℝ)
  t : LegTurn
  tendsto_t : Tendsto (fun i => (F.σ i).2) F.𝒰 (𝓝 t)
  tendsto_s : Tendsto (fun i => s i / (F.σ i).1.exp) F.𝒰 (𝓝 1)
  tendsto_r : Tendsto (fun i => 𝒦.r (k i) ^ 2 / (F.σ i).1.exp) F.𝒰 (𝓝 1)
  depth : ∀ᶠ i in F.𝒰, δ i ∈ Set.Icc (1 / 𝒦.r (k i)) 1
  unit : Tendsto (fun i => n i * (𝒦.r (k i) ^ 2 * ((y (k i)).1.κ * (y (k i)).1.rank))) F.𝒰 (𝓝 M.Y.unit)
  unit_le : M.Y.unit * v ≤ 1
  source : M.Y.source = ⊤
  valued : Valued S M.K.f F.𝒰 (fun _ => ℋ.K) fun _ => ℋ.surface.g
  filter : valued.l = depths F.𝒰 (𝓝[>] 0) δ
  value (i) : valued.value i = ((ℋ.Q.turn t).near (s i)).value
  const {ι : Type} [Finite ι] (X : S.const.lin.Sub ι) : (valued.lim fun i => nearEmb S (turnEmb t S ℋ.f) (s i) X) = M.K.f X
  far {ι : Type} [Finite ι] (X : F.k.Sub ι) : valued.point (ℋ.old.upow F.𝒰 (F.incl X)) = M.far.emb X
  target : Target (fun _ : F.I => ℋ.K) (fun _ => ℋ.Q.P) M.Y.sites
  rank : ∀ᶠ i in F.𝒰, target.r i ≤ n i * (y (k i)).1.rank
  takes {J : M.K.k.Sub Unit} {A d} : M.M.Takes J A d → valued.stages.Takes target.reduce J A d
  presents : ∀ ε > 0, ∀ᶠ i in F.𝒰, Nonempty (Presentation ℋ.surface.g M.Y.sites (target.ker i) (y (k i)).1 (y (k i)).2 (n i) (δ i) ε)

def HasModules : Prop := ∀ φ, IsType φ → (∀ Λ, |φ Λ| ≤ 1 / 2) → ∀ η ∈ Set.Ioc 0 (1 / 8), ∀ g, Tendsto g atTop atTop →
  ∃ (𝒦 : Kinds φ) (H : ℝ → ℝ) (𝒴 : ℕ → Set _), 𝒦.Slow η g ∧ (∀ ε > 0, ∀ᶠ σ in atTop, H σ ≤ ((1 + ε) * σ).exp) ∧ (∀ k, 𝒴 k ∈ ℋ.frames.complete (𝒦.kind k)) ∧
    ∀ y : ℕ → _, (∀ k, y k ∈ 𝒴 k) → ∀ F : FarLegs R Θ H, ∃ M : DegreeOneModuleWithFarModel F.toCoeff (1 - 2 * η - ∫ Λ, φ Λ ^ 2), Nonempty (ℋ.Limit 𝒦 y M)

end Huge

def HasFarSide (Q : Square Θ) [Q.Crossings] (𝒦 : Classes S) (φ : Lattices.Form) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop → ∃ d, Arithmetic.Depths t d ∧ Nonempty (Arithmetic.FarSide R (Canonical R) Q 𝒦 φ.f φ.a t d)

end RankTwoForms.Congruence
