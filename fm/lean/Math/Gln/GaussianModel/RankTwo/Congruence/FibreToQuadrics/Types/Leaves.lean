import Gln.GaussianModel.RankTwo.Congruence.Counting.SequenceOfPrimes
import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.RandomPoints.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Statement
import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology Lattices Leaf Leaf.Column

variable {τ τ' : Scale} {L E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor E] {𝒜 : Leaf.Line τ' E}

structure Leaves (F : Far W) (Y : Rules W) (Φ : Frame W (.N τ)) (𝓛 : Leaf 𝒜) where
  K : F.I → Lin
  [tensor (i) : Tensor (K i)]
  [valued (i) : ValuedField (K i)]
  T (i) : Setting (K i) 𝓛
  prime : ∀ᶠ i in F.𝒰, (T i).V.p = F.p i
  linked (i) : (T i).O.Linked
  tendsto_κ : Tendsto (fun i => (T i).κ) F.𝒰 (𝓝 0)
  passes : Rows.Passes Y F fun i => (T i).𝒰
  world (i) : Galois.Point L (K i)
  test : ∀ᶠ i in F.𝒰, ∀ θ > 0, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (m : Mat ι κ) X, test θ m (world i X) = testAt (power W (F.p i) 1) (F.v i) θ m X
  sites : 𝒜.sites = Φ.sites
  polys (i s) : world i (Φ.polys Unit s) = (T i).V.polys.polys Unit s
  kernel (i ε) (x : ℕ) : world i (Φ.kernel Unit 1 x ε) = (T i).V.polys.kernel Unit 1 x ε
  member : F.I → Member → Marked 𝓛
  sites_member (i m) : (member i m).sites = Y.sites
  sized (i m) : (T i).Sized (member i m) (1 / 2) fun _ => m.scale 1
  honest (m) {θ} : 0 < θ → Tendsto (fun i => Rows.mean (T i).𝒰 fun g => ultrafilterLimitMean ((T i).S.point (T i).ρ) fun q =>
    distMod θ (world i (Y.member ⟨g, (F.p i).leg, 1, 0⟩ m)) ((T i).V.tube (member i m) (g, q))) F.𝒰 (𝓝 0)

attribute [instance] Leaves.tensor Leaves.valued

variable {F : Far W} {Y : Rules W} {Φ : Frame W (.N τ)} {𝓛 : Leaf 𝒜} (𝒯 : Leaves F Y Φ 𝓛)

abbrev Leaves.primes (n₁ n₂ : ℝ) : Count.Primes 𝒯.K (fun _ => 𝓛) (F.𝒰 : Filter F.I) n₁ n₂ :=
  ⟨𝒯.T, fun i => (𝒯.T i).V.factors, fun i => (𝒯.T i).V.polys.sites, fun i ϱ a => (𝒯.T i).V.polys.kernel Unit 1 (datum.emb a) ϱ,
    F.tendsto_cofinite.congr' (EventuallyEq.symm 𝒯.prime), 𝒯.tendsto_κ⟩

end RankTwoForms.Congruence
