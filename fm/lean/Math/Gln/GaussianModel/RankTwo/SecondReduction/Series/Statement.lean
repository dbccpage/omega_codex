import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.BoundOperators
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Defs

noncomputable section
namespace RankTwoForms.Integers.Series
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Topology MeasureTheory ValuedField
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) (W : AllFields τ L) {ι : Type} [Finite ι]

instance countable_slopes : Countable Fld := Finsupp.Countable.of_moduleFinite (R := ℚ)

structure FrameAndFunctionData where
  frame : Frame W (.N τ)
  old : SubField L
  part : IsPart old
  G : Type
  [countable : Countable G]
  index : G → Type
  [finite (g) : Finite (index g)]
  fn (g) : RayPrime → L.Sub (index g)
  isFn (g) : ∃ P A u, Q.IsFn P A ∧ ∀ p, fn g p = A (u + p.frob)
  sites (g) : ∃ S : Set Site, S.Finite ∧ ∀ p, On S (fn g p)
  shapes : Set (Shape W)
  countableShapes : shapes.Countable
  copy : ∀ D ∈ shapes, ∃ g, D.Y = frame.move g

attribute [instance] FrameAndFunctionData.countable FrameAndFunctionData.finite

variable {Q W} (N : FrameAndFunctionData Q W) (F : Far W)

def FrameAndFunctionData.field : SubField F.K :=
  sInf {B | (∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.old X → B (value F fun _ => X)) ∧ ∀ g, B (value F (N.fn g))}

theorem FrameAndFunctionData.field_value_const {X : L.Sub ι} (h : N.old X) : N.field F (value F fun _ => X) := SubField.sInf_apply.2 fun _ m => m.1 ι X h

theorem FrameAndFunctionData.fn_mem (g) : N.field F (value F (N.fn g)) := SubField.sInf_apply.2 fun _ m => m.2 g

variable {F} [Countable F.I] (P : F.Polys) (B : SubField F.K) (c : F.I → ℤ)

def ground : SubField F.K.Res := (Gauss.adjoin P.low.toActs B fun i => intEmb (F.p i.1).gen / c i.1).fibres

variable {P B c} in
structure Derivatives {K : Lin} [Tensor K] [ValuedField K] (emb : PartialFieldEmb (ground P B c) K) (world : Galois.Point L K) (p : RayPrime) (D : Shape W) (k : ℕ) where
  U : Fld → (K.Map Unit Unit)ˣ
  finitary (a) : finitary (U a).1.graph
  off (a) : On D.sourcesᶜ (U a).1.graph
  act_ball (a) : (U a).1.act (ball 0) = ball 0
  image_step (a) : (U a).1.image (world (D.step a)) = world (D.step a)
  image_polys (a) {s} : 0 ≤ s → (U a).1.image (world (D.C.polys Unit s)) = world (D.C.polys Unit s)
  bound (s : Finset Fld) {J J' : Fld → F.K.Res.Sub Unit} {v w : ℝ} :
    (∀ a ∈ s, p.abv a ≤ 1 ∧ On (D.C.sites ∪ D.sources) (J a) ∧ ground P B 1 (J a) ∧ ground P B c (J' a) ∧
      (ValuedField.red (F.limit.lim fun i => (D.scaling (c i)).graph)).relPreimage (J a) = J' a) → 0 ≤ v → v + D.m < w → w ≤ 1 / 2 →
    exc (world (D.P.polys Unit v)) (s.inf fun a => (U a).1.preimage (world (D.step a) ⊔ emb (J' a))) ≤
      D.cost (fibre F) s J w + D.ε * ∑ a ∈ s, dist ((fibre F fun _ => (D.stretch k).graph).relImage (J a)) (J a)

def collision (κ : Type) [Finite κ] (t : F.scale → Qbar) (A : ℕ → F.K.Sub Unit) (D : ℕ →₀ ℝ) : F.K.Sub κ :=
  D.support.inf fun k => Gauss.kernelAt κ P.low.toActs (fun i => k * t i) (D k) ⊔ (A k).pow κ

def Traceless : Prop := ∀ ⦃K : Lin⦄ [Tensor K] (emb : PartialFieldEmb (ground P B c) K) ⦃κ : Type⦄ [Finite κ] ⦃β : F.K.Map κ κ⦄ ⦃S A⦄ (D) ⦃Y : K.Sub Unit⦄,
  B β.graph → β.act (ball 0) = (Gauss.dilate κ P.low.toActs fun i => intEmb (F.p i.1).gen).act (ball 0) → On S β.graph → P.low.sites ⊆ S →
    (∀ k, B (A k) ∧ On Sᶜ (A k)) → On Sᶜ Y → exc (Y.pow κ) (emb (ValuedField.red (collision P κ (fun i => intEmb (F.p i.1).gen / c i.1) A D))) =
      exc (Y.pow κ) (emb (ValuedField.red (β.preimage (collision P κ 1 A D))))

variable [Q.Crossings]

structure Valuation (least : ℕ) (x : PrimePlace L) where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  emb : PartialFieldEmb (ground P B c) K
  world : Galois.Point L K
  test_eq_testAt {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) {θ} : 0 < θ → test θ f (world X) = testAt (power W x.1 1) x.2 θ f X
  emb_compatibility {ι : Type} [Finite ι] {X : L.Sub ι} : N.old X → emb (fibre F fun _ => X) = world X
  derivatives : least ≤ x.1 → 0 < Q.unit x → ∀ D ∈ N.shapes, ∀ k > 0, Nonempty (Derivatives emb world x.1 D k)

attribute [instance] Valuation.tensor Valuation.valued

structure Valued where
  part : IsPart (ground P B c)
  rich : (ground P B c).Rich
  traceless : Traceless P B c
  least : ℕ
  good : Set (PrimePlace L)
  ae_good (p) : ∀ᵐ v ∂placesOver W.primes p, (p, v) ∈ good
  point (x) : x ∈ good → Valuation N P B c least x
  liouville {ι κ : Type} [Finite ι] [Finite κ] {Y : F.K.Res.Sub ι} (f : Mat ι κ) {θ ε : ℝ} : ground P B c Y → 0 < θ → 0 < ε →
    Tendsto (fun p => placesOver W.primes p {v | ∃ h, test θ f ((point (p, v) h).emb Y) + ε < rk (Y.map f)}) cofinite (𝓝 0)

structure Answers : Prop where
  part : IsPart B
  rich : B.fibres.Rich
  le : N.field F ≤ B
  valued {Z : Set (F.I → ℤ)} : Z.Countable → ∃ c : F.I → ℤ, (∀ z ∈ Z, ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i - z i) ∧ Nonempty (Valued N P B c)

class Claim (Φ : HugePrime Q W) : Prop where
  neBot : (scenes Φ).NeBot
  out (N : FrameAndFunctionData Q W) {B₀ : SubField Φ.Star} : IsPart B₀ → B₀ ≤ Φ.bounded → ∀ᶠ x in scenes Φ, ∀ P : x.F.Polys, P.frame = N.frame →
    ∃ B, Answers N P B ∧ B ≤ x.σ.emb.range ∧ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Φ.Star.Sub ι⦄, B₀ X → B (x.σ.emb X)

end RankTwoForms.Integers.Series
