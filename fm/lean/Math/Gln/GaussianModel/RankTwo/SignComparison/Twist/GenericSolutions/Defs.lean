import Gln.GaussianModel.RankTwo.SignComparison.Defs
import Gln.GaussianModel.RankTwo.SignComparison.Twist.NearLegPoints
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Basic

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Points Descent Heights Heights.Complete Filter
variable {Ω K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f)
  (𝓢 : Component.Surface K Q.P)

def IsBoth (s : Leg) (Z : Sys (Fun K)) (M : Samp K Q.P) : Prop :=
  ∃ (N A B : _) (_ : HasLim B), (Q.leg s).Values 𝓢.w A B ∧ (Q.leg s).Values 𝓢.g A B ∧ sys (Fun.const K N) A = Z ∧ (sampledSystem₂ N B).Iso M

variable (S f) in
abbrev nearCoeff (s : Leg) : Coeff S := ⟨K, legEmb S f s⟩

def HasSolutions (𝓖 : ℝ → ℝ → Filter (Frame K Q.P × Frame K Q.P)) : Prop := ∀ ⦃s : Leg⦄ ⦃a b z : ℝ⦄ ⦃E : Coeff S⦄ (e : E.Hom (nearCoeff S f s)) ⦃ν⦄
  (k : Knife E (fun _ => z, ν)), (0 : ℝ) < s → 2 * z < a / s → 2 * z < b → letI V := (nearCoeff S f s).surf; letI d := ![b - 2 * z, a / s - 2 * z]
  ∃ X, V.V.family.Line X ∧ V.Approaches X (fun _ => z, -e.prim ν) ∧ ∀ ⦃T : Set Site⦄ ⦃B⦄ ⦃Λ ε : ℝ⦄ (t : Finset (Sys (Fun K))), T.Countable → k.sites ⊆ T →
    (∀ z, On T (B z)) → (Q.leg s).Values 𝓢.g (fnOver S (legEmb S f s) k.A) B → 0 < Λ → 0 < ε → (∀ Z ∈ t, V.Fixed Z) →
    ∀ᶠ n in hyperfilter ℕ, ∃ᶠ y in 𝓖 a b, Disjoint T y.1.sites ∧ ∃ J ≤ e.emb k.Γ ⊓ y.1.source,
      𝓢.g.share (fun z => B z ⊔ y.1.kernel z) J ≤ (k.η + ε) * y.1.rank ∧
      (k.σ * ((b - z) * (a / s - z) - ‖ν‖ ^ 2) - ε) * (s * y.1.κ * y.1.rank) ≤ 𝓢.w.hull (a * b * y.1.κ) J y.1.kernel ∧
      ∀ Z ∈ t, ∀ M, IsBoth Q 𝓢 s Z M → (sampledSystem₂ J y.1.kernel * (M * y.2.toSample₂)).hull (𝓢.w + 𝓢.g) (Λ * (s * y.2.κ)) ≤
        (k.σ * V.V.hull (X n * Z) d (2 * Λ) + ε) * (s * y.2.κ * (y.1.rank * (Z.rank * y.2.rank)))

end RankTwoForms.Same.Twist
