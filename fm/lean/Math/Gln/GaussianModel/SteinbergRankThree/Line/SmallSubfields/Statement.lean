import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Defs
import Gln.GaussianModel.SteinbergRankThree.Line.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.DeepReduction

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Maass.Adic Half Filter

variable {L L' K : Lin} [World L] [World L'] [Tensor K] {Z : GaussianFoundations.Flow} {Θ : Integers.Theta L} {N : Cover Θ Z} {𝒯 : Ultrafilter ℕ} {e : ℕ → ℕ+}
  {F : Type} [Field F] [NumberField F] {v : Ideles.Place F}

def Stretches (N : Cover Θ Z) (Λ : ModelUltralimit 𝒯 (fun _ => L) (fun t => e t) L') (ψ : PartialFieldEmb N.field L') : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, N.field X → Λ.To (fun t => N.act (Z.real (Real.log (e t))) X) (ψ X)

namespace Line

def LawOver (C : Curve K (Shift v) (Away v)) (𝔽 : SmallField N) (emb : PartialFieldEmb 𝔽.field K) (A : Artin Z F) : Prop :=
  ∀ w > 0, ∀ R : Set Site, R.Countable → ∃ U : Maass.Frame L (Shift v) (Away v), U.width = w ∧ Disjoint U.sites R ∧ (∀ B, 𝔽.field (U.K B)) ∧
    ∀ z t, A.ActsAs z t → ∃ T ∈ C.frames, T.width = w ∧ T.sites = U.sites ∧ ∀ B, T.K (Z.exp z • pull t⁻¹ B) = emb (N.act z (U.K B))

class SmallLaws [Datum] : Prop where
  out {F : Type} [Field F] [NumberField F] (v : Ideles.Place F) (j : F →+* Qbar) {τ : Scale} {L L' : Lin} [World L] [Sheaves L] [Places L]
    [Integers.Large L] [HasReadings L] [World L'] (Θ : Integers.Theta L) (W : AllFields τ L) {𝒯 : Ultrafilter ℕ} {e : ℕ → ℕ+}
    (Λ : ModelUltralimit 𝒯 (fun _ => L) (fun t => e t) L') (𝒱 : Ultrafilter ℕ) :
    ∀ᶠ N in Legs.covers Θ, ∀ (A : Artin N.1 F) ψ, (A.IsTrue N.2 fun 𝔭 => (W.wide j).div (some 𝔭)) → IsInert N.2 A v → Stretches N.2 Λ ψ →
      ∃ s : Set (RankTest L'), s.Countable ∧ ∀ᶠ 𝔽 : SmallField N.2 in atTop,
        ∀ ⦃K : Lin⦄ [Tensor K] [Complete K] [IsRich K] [AdicAction ((τ.stretch 𝒯 e).outer 𝒱) K] (𝔇 : Deep (.stretch Λ fun _ => W) 𝒱 K)
          (emb : PartialFieldEmb 𝔽.field K) {𝕜 : Coef} {Q : Embedding v 𝕜.field} {C}, KeepsRanks (fun X => 𝔇.hat (udiag 𝒱 L' X)) s →
          (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, 𝔽.field X → emb X = 𝔇.hat (udiag 𝒱 L' (ψ X))) → (∀ a, 𝔇.num (j a) = Q.pos a) →
            IsLine Q (adic K 𝕜) (·.1) C → C.IsFull → LawOver C 𝔽 emb A

end Line
end SteinbergRankThree
