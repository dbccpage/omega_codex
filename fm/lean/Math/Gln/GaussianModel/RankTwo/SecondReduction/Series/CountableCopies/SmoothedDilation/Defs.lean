import Gln.GaussianModel.RankTwo.SecondReduction.Series.Statement
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.UnsmoothedDerivatives
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.LongVariable

noncomputable section
namespace RankTwoForms.Integers.Series
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter ValuedField

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  {Φ : HugePrime Q W} (x : Scene Φ) (P : x.F.Polys) (c : x.F.I → ℤ) {A : Frame W (.N τ)} (Λ : Gauss.Letter A) (R : Set Site)

abbrev Scene.gauss : SubField x.F.K := Gauss.adjoin P.low.toActs x.σ.emb.range fun i => intEmb (x.F.p i.1).gen / c i.1

structure Scene.Lift (p : RayPrime) (V : x.F.K.Map Unit Unit) : Prop where
  mem : x.gauss P c V.graph
  finitary : finitary V.graph
  «on» : On R V.graph
  integralOn {S S' β ϖ} {φ : Gauss.Shared Φ.Star S (x.gauss P c)} : S'.Countable → R ∪ S ⊆ S' → Disjoint R S →
    Gauss.Generators (fun t => Φ.diag (Φ.old (Gauss.flag (.N τ) Λ.long.toActs t))) Λ.long.sites S β ϖ →
    Gauss.IsCyclic x.σ.emb.symm (Gauss.ordinary Φ Λ.both).toActs β ϖ φ → Φ.Divisor S' p β → Φ.Divisor S' p ϖ → Φ.IntegralOn S' p (φ.onMap V)

structure Smoothed (D : Shape W) (k : ℕ) where
  U : Fld → (x.F.K.Res.Map Unit Unit)ˣ
  off (a) : On D.sourcesᶜ (U a).1.graph
  lifts {a : Fld} {p : RayPrime} : p.abv a ≤ 1 → 5 ≤ Real.log (p : ℕ) →
    ∀ u ∈ [U a, (U a)⁻¹], ∃ V, x.Lift P c Λ R p V ∧ ValuedField.red V.graph = u.1.graph
  image_step (a) : (U a).1.image (fibre x.F fun _ => D.step a) = fibre x.F fun _ => D.step a
  image_polys (a) {s} : 0 ≤ s → (U a).1.image (fibre x.F fun _ => D.C.polys Unit s) = fibre x.F fun _ => D.C.polys Unit s
  bound (s : Finset Fld) {J J' : Fld → x.F.K.Res.Sub Unit} {v w : ℝ} : (∀ a ∈ s, On (D.C.sites ∪ D.sources) (J a) ∧ x.σ.emb.range.fibres (J a) ∧
      (ValuedField.red (x.F.limit.lim fun i => (D.scaling (c i)).graph)).relPreimage (J a) = J' a) → 0 ≤ v → v + D.m < w → w ≤ 1 / 2 →
    exc (fibre x.F fun _ => D.P.polys Unit v) (s.inf fun a => (U a).1.preimage ((fibre x.F fun _ => D.step a) ⊔ J' a)) ≤
      D.cost (fibre x.F) s J w + D.ε * ∑ a ∈ s, dist ((fibre x.F fun _ => (D.stretch k).graph).relImage (J a)) (J a)

variable (Φ) in
class HasSmoothedDerivatives : Prop where
  smoothed {A : Frame W (.N τ)} (Λ : Gauss.Letter A) (D : Shape W) {k} : 0 < k → (∃ g, D.Y = A.move g) →
    Disjoint (D.P.sites ∪ D.C.sites ∪ D.Z.sites ∪ D.Y.sites ∪ D.line) Λ.long.sites → ∃ R : Set Site, R.Countable ∧ Disjoint R Λ.long.sites ∧
      ∀ᶠ x in scenes Φ, ∀ (P : x.F.Polys) (c : x.F.I → ℤ), P.frame = A → (∀ᶠ i in x.F.𝒰, ¬((x.F.q i : ℕ) : ℤ) ∣ c i) → Nonempty (Smoothed x P c Λ R D k)
  traceless (A : Frame W (.N τ)) : ∃ B₁, IsPart B₁ ∧ B₁ ≤ Φ.bounded ∧ ∀ᶠ x in scenes Φ, ∀ (P : x.F.Polys) (B : SubField x.F.K) (c : x.F.I → ℤ), P.frame = A →
    (∀ᶠ i in x.F.𝒰, ¬((x.F.q i : ℕ) : ℤ) ∣ c i) → (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Φ.Star.Sub ι⦄, B₁ X → B (x.σ.emb X)) → Traceless P B c

end RankTwoForms.Integers.Series
