import Gln.GaussianModel.MaassForms.RemoteFields.Degeneration
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.Foundations.Integers.Interpolation.CrossingRuleLimit

noncomputable section
namespace Maass.Remote.DivisorConstruction
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Nullstellensatz Filter Topology MeasureTheory Set
variable {L Ω : Lin} [World L] [Tensor Ω] {α β : Type}

structure Windows (Θ : Theta L) where
  𝒰 : Ultrafilter ℕ
  L₁ : Lin
  [world : World L₁]
  [sheaves : Sheaves L₁]
  [places : Places L₁]
  Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁
  ext : GaussianFoundations.Ext L L₁
  diag {ι : Type} [Finite ι] (X : L.Sub ι) : Λ.To (fun _ => X) (ext X)
  t : ℕ → ℝ
  tendsto : Tendsto t atTop atTop
  J : L₁.Div
  term (n) : Λ.term n J = Interpolation.windowDiv Θ.primes 1 (t n)

attribute [instance] Windows.world Windows.sheaves Windows.places

namespace Windows
variable {Θ : Theta L} (W : Windows Θ)

abbrev k : Lin := (constants W.L₁).lin

def law : Measure W.L₁.Place := volume.withDensity fun v => .ofReal (order W.J v)

def typeAt (v : W.L₁.Place) : TermValueList (SumIndex (ElementIndices L) (ElementIndices W.k)) :=
  Family.type fun n a => val v ((Family.ofEmb W.ext.toEmb).join (.ofEmb (constants W.L₁).incl.toEmb) n a)

def support : Set (TermValueList (SumIndex (ElementIndices L) (ElementIndices W.k))) := {τ | ∀ U ∈ 𝓝 τ, ∃ᵐ v ∂W.law, W.typeAt v ∈ U}

def IsRemote (j : SitedFieldEmbedding L Ω) (c : SitedFieldEmbedding W.k Ω) : Prop := ((Family.ofEmb j.toEmb).join (.ofEmb c.toEmb)).type ∈ W.support

def meets (Y : α → W.k.Sub Unit) (Z : β → L.Sub Unit) (v : W.L₁.Place) (a : α) (b : β) : ℝ :=
  rk (val v ((constants W.L₁).incl (Y a)) ⊓ val v (W.ext (Z b)))

end Windows

class Basics : Prop where
  exists_windows {L : Lin} [World L] (Θ : Theta L) {t : ℕ → ℝ} {𝒰 : Ultrafilter ℕ} : ↑𝒰 ≤ (atTop : Filter ℕ) → Tendsto t atTop atTop →
    ∃ W : Windows Θ, W.𝒰 = 𝒰 ∧ W.t = t ∧ W.law ≠ 0
  exists_type {L : Lin} [World L] {Θ : Theta L} (W : Windows Θ) {A} : 0 < W.law A → (W.support ∩ closure (W.typeAt '' A)).Nonempty
  embeds {L : Lin} [World L] [Large L] {Θ : Theta L} (W : Windows Θ) {τ} : τ ∈ W.support → ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (_ : IsRich Ω)
    (j : SitedFieldEmbedding L Ω) (c : SitedFieldEmbedding W.k Ω), ((Family.ofEmb j.toEmb).join (.ofEmb c.toEmb)).type = τ
  offset {L Ω : Lin} [World L] [Large L] [Tensor Ω] [Complete Ω] {Θ : Theta L} {W : Windows Θ} {j : SitedFieldEmbedding L Ω} {c} {Z : GaussianFoundations.Flow} (N : Cover Θ Z) :
    W.IsRemote j c → ∃ σ : Z, ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, N.field B →
      ∃ Y, W.Λ.To (fun n => N.act (Z.real (-W.t n) * σ) B) ((constants W.L₁).incl Y) ∧ c Y = j B
  twist {L Ω : Lin} [World L] [Large L] [Tensor Ω] [Complete Ω] {Θ : Theta L} {W : Windows Θ} {j : SitedFieldEmbedding L Ω} {c} {E : SubField L} :
    W.IsRemote j c → IsGaloisExt Θ.field E → ∃ b : SitedFieldEmbedding E.lin W.k, HasNoNewConstants b ∧ c.comp b = j.comp E.incl

class Laws : Prop where
  out {L L₁ L' : Lin} [World L] [Sheaves L] [Places L] [World L₁] [World L'] [Sheaves L'] [Places L'] {𝒰 : Ultrafilter ℕ}
    (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁) (φ : GaussianFoundations.Ext L₁ L') {V : L₁.Div} {α ι : Type} [Finite α] [Finite ι] {X Y : α → ℕ → L.Sub ι}
    {X' Y' : α → L₁.Sub ι} {Φ : (α → ℝ) → ℝ} : 0 ≤ V → (∀ a, Λ.To (X a) (X' a) ∧ Λ.To (Y a) (Y' a)) → Continuous Φ →
      ∀ ε > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ n in 𝒰,
        |(∫ v, order (Λ.term n V) v * Φ fun a => locDist v (η * order (Λ.term n V) v) (X a n) (Y a n)) -
          ∫ v, order (φ.div V) v * Φ fun a => dist (val v (φ (X' a))) (val v (φ (Y' a)))| ≤ ε

class Eigenvalues : Prop where
  out {K L : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] (e : SitedFieldEmbedding K L) (P : Spins) {a a' : ℝ} (σ : ℕ → RankOneConstantFlag K) {𝒰 : Ultrafilter ℕ} :
    Rich K → Rich L → ↑𝒰 ≤ (atTop : Filter ℕ) → 0 < a → a < a' → (∀ m, IsState (P.sites (Iio m)) (σ m)) →
    (∀ m (π : Equiv.Perm (Fin m)), img (P.shuffle π) (σ m) = σ m) → (∀ m, a • σ m ≤ σ (m + 1) ∧ σ (m + 1) ≤ a' • σ m) →
      ∃ (T : Type) (_ : MeasurableSpace T) (μ : Measure T) (_ : IsProbabilityMeasure μ) (A : T → FlatPair e) (ρ : ∀ t, RankOneConstantFlag (A t).F.Ω),
        (∀ t, IsState (P.sites {0}) (ρ t) ∧ (ρ t).LawSupportedIn (Icc 0 a')) ∧ ∀ r Z, On (P.sites (Ici r))ᶜ Z →
          Integrable (fun t => (A t).test P (ρ t) r Z) μ ∧ limUnder 𝒰 (fun m => (img e.toEmb (σ m)).meanOn Z) ≤ ∫ t, (A t).test P (ρ t) r Z ∂μ

class Interpolates : Prop where
  out {L : Lin} [World L] [Large L] {Θ : Theta L} (W : Windows Θ) {α β : Type} [Countable α] [Countable β] (Y : α → W.k.Sub Unit) (Z : β → L.Sub Unit)
    {S : α → Set Site} {G : Set (Equiv.Perm Site)} {U : Set (α → β → ℝ)} : (∀ a, (S a).Countable ∧ On (S a) (Y a)) → (∀ b, Bdl (Z b)) → G.Countable →
    IsOpen U → (∃ᵐ v ∂W.law, W.meets Y Z v ∈ U) →
      ∃ (𝒰 : Ultrafilter ℕ) (u : α → RankOneConstantFlag (FieldUltrapower 𝒰 Θ.field.lin)) (ν : Measure (α → β → ℝ)) (_ : IsProbabilityMeasure ν),
        0 < ν (closure (U ∩ range (W.meets Y Z))) ∧ (∀ᵐ r ∂ν, ∀ a b, r a b ∈ Icc 0 1) ∧
        (∀ a, (u a).LawSupportedIn (Icc 0 1) ∧ (u a).mean = rk (Y a) ∧ ∀ t, On (S a) (u a t)) ∧
        (∀ a a', ∀ g ∈ G, perm g (Y a) ≤ Y a' → img (perm g) (u a) ≤ u a') ∧
        ∀ a b, ∫ r, r a b ∂ν ≤ (img (Θ.field.incl.upow 𝒰).toEmb (u a)).meanOn (udiag 𝒰 L (Z b))

end Maass.Remote.DivisorConstruction
