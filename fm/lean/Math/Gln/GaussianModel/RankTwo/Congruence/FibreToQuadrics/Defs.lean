import Gln.GaussianModel.RankTwo.Congruence.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.Retraction

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent Heights.Complete ValuedField Filter Topology

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} (ℋ : Huge L S) {φ : Lattices.Lat → ℝ} (𝒦 : Kinds φ)
  (y : ℕ → Frame ℋ.K ℋ.Q.P × ℋ.K.Mod Unit)

structure BoundedBasesWithSubsystem (v : ℝ) where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  emb : SitedFieldEmbedding ℋ.K K
  scales : IsScalingEmbedding emb 1
  basis : ℕ → K.Map Unit Unit
  Z : ℕ → K.Sub Unit
  range (k) : (basis k).range = emb (y k).1.source
  within (k) : scales.mod (y k).2 ≲ (basis k).act (ball 0)
  values : ∀ᶠ k in atTop, (ℋ.surface.g fun z => len (scales.mod (y k).2) ((basis k).act (ball 0) ⊔ sub (emb ((y k).1.kernel z)))) ≤ (y k).1.rank / 𝒦.r k ^ 2
  near : ∀ᶠ k in atTop, len ((basis k).act (lat (Z k))) (scales.mod (y k).2 ⊔ (basis k).act (ball 1)) ≤ (y k).1.κ * (y k).1.rank
  rk_le : ∀ᶠ k in atTop, rk (Z k) ≤ v * (𝒦.r k ^ 2 * ((y k).1.κ * (y k).1.rank))

attribute [instance] BoundedBasesWithSubsystem.tensor BoundedBasesWithSubsystem.valued

variable (S) in
structure Normal (T : Set Site) where
  {α : Type}
  [finite : Finite α]
  p : α → Equiv.Perm Site
  m : α → Member
  C : S.const.lin.Sub (Unit ⊕ Σ _ : α, Unit)
  off (a) : Disjoint T (p a '' S.sites)
  on_C : On Tᶜ C

attribute [instance] Normal.finite

def Normal.eval {T} (N : Normal S T) {K : Lin} [Tensor K] (f : SitedFieldEmbedding S.const.lin K) (value : Member → K.Sub Unit) : K.Sub Unit :=
  (f N.C).relPreimage (blockOf value N.p N.m)

abbrev Normal.fn {T} (N : Normal S T) : Ω.Sub Unit := N.eval S.const.incl S.member

variable [Sheaves L] [Places L] {W : AllFields τ L} {Y : Coordinate W} {R : S.Realises Y} {P : Arithmetic.Path W} (B : P.Chosen R (Canonical R))

structure Along where
  (k n : P.I → ℕ)
  s : P.I → ℝ
  t : LegTurn
  tendsto_t : Tendsto (fun i => (P.σ i).2) P.𝒰 (𝓝 t)
  unit : ℝ
  pos : 0 < unit
  tendsto_k : Tendsto k P.𝒰 atTop
  tendsto_s : Tendsto (fun i => s i / (P.σ i).1.exp) P.𝒰 (𝓝 1)
  tendsto_r : Tendsto (fun i => 𝒦.r (k i) ^ 2 / (P.σ i).1.exp) P.𝒰 (𝓝 1)
  tendsto_unit : Tendsto (fun i => n i * (𝒦.r (k i) ^ 2 * ((y (k i)).1.κ * (y (k i)).1.rank))) P.𝒰 (𝓝 unit)
  const {ι : Type} [Finite ι] (C : S.const.lin.Sub ι) : ∃ X, HasLim X ∧ P.limit.lim X = B.f C ∧
    Tendsto (fun i => dist (red (nearEmb S (turnEmb t S ℋ.f) (s i) C)) (red (ℋ.old (X i)))) P.𝒰 (𝓝 0)

namespace BoundedBasesWithSubsystem
variable {ℋ 𝒦 y B} {v : ℝ} (E : BoundedBasesWithSubsystem ℋ 𝒦 y v) (𝒜 : Along ℋ 𝒦 y B)

def kernel (k : ℕ) (z : ℋ.Q.P) : E.K.Sub Unit := (E.basis k).preimage (E.emb ((y k).1.kernel z))

def Takes (g : ∀ i, E.K.Res.Map Unit (Fin (𝒜.n i))) (J : P.I → E.K.Res.Sub Unit) {T} (N : Normal S T) (δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in P.𝒰, ∃ J', exc (J i) J' ≤ ε ∧ (ℋ.surface.g fun z => exc ((g i).image J')
    ((red (E.kernel (𝒜.k i) z) ⊔ red (E.emb (N.eval (nearEmb S (turnEmb 𝒜.t S ℋ.f) (𝒜.s i)) (((ℋ.Q.turn 𝒜.t).near (𝒜.s i)).value z)))).pow _)) ≤ (δ + ε) * (𝒜.n i * (y (𝒜.k i)).1.rank)

variable (P) in
structure Over where
  K : P.I → Lin
  [tensor (i) : Tensor (K i)]
  [valued (i) : ValuedField (K i)]
  field : SubField E.K.Res
  old_mem {ι : Type} [Finite ι] (X : L.Sub ι) : field (red (E.emb (ℋ.old X)))
  rich : field.Rich
  point (i) : Maass.PPoint field (K i)
  test : ∀ᶠ i in P.𝒰, ∀ θ > 0, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (m : Mat ι κ) X,
    test θ m (point i (red (E.emb (ℋ.old X)))) = testAt (power W (P.p i) 1) (P.v i) θ m X
  limit : ValuedProd P.𝒰 K fun _ => 1
  emb : SitedFieldEmbedding P.K limit.K
  scales : IsScalingEmbedding emb 1
  emb_lim {ι : Type} [Finite ι] (X : P.I → L.Sub ι) [HasLim X] : emb (P.limit.lim X) = limit.lim fun i => point i (red (E.emb (ℋ.old (X i))))

attribute [instance] Over.tensor Over.valued

structure HasType (g : ∀ i, E.K.Res.Map Unit (Fin (𝒜.n i))) (T : Set Site) (ψ : Lattices.Lat → ℝ) (θ : ℝ) extends E.Over P where
  basis (i) : (K i).Map Unit Unit
  bijective (i) : Function.Bijective (basis i)
  Y : Presented limit.K S
  sites : T ⊆ Y.sites
  on_basis (i) : On Y.sites (basis i).graph
  source : Y.source = ⊤
  unit : Y.unit = 𝒜.unit
  M : Y.Fibre (emb.comp B.f)
  takes {U} (s : Retraction field.incl U) (J : P.I → E.K.Res.Sub Unit) [HasLim J] {A δ} : Disjoint Y.sites U → (∀ i, On Uᶜ (J i)) → On (Y.sites ∪ U)ᶜ A →
    (∀ N : Normal S Y.sites, E.Takes 𝒜 g J N (δ + exc A N.fn)) → M.Takes (limit.lim fun i => (basis i).image ((point i).through s (J i))) A δ
  spread : M.HasSpread θ
  degrees : M.HasDegrees (B.Q.map scales) (fun Λ => 1 - ψ Λ) (fun Λ => 1 + ψ Λ) (θ ^ 2)

end BoundedBasesWithSubsystem

variable (R) in
def Huge.HasTypes (φ : Lattices.Form) : Prop := ∃ (c₀ : ℝ → ℝ → ℝ) (slow : ℝ → ℝ), (∀ ξ l, 0 < c₀ ξ l) ∧ Tendsto slow atTop atTop ∧
  ∀ᶠ c in 𝓝[>] 0, ∀ (𝒦 : Kinds fun Λ => -c * φ.f Λ) (𝒴 : ℕ → Set _), 𝒦.Slow (c ^ 3) slow →
    (∀ k, 𝒴 k ∈ ℋ.frames.complete (𝒦.kind k)) → ∃ y : ℕ → _, (∀ k, y k ∈ 𝒴 k) ∧ ∃ E : BoundedBasesWithSubsystem ℋ 𝒦 y (1 - 3 * c ^ 2),
    ∀ᶠ F in typicalFar W, ∀ (P : Arithmetic.Path W) (B : P.Chosen R (Canonical R)) (𝒜 : Along ℋ 𝒦 y B) (l : ℝ), P.toFar = F →
      Tendsto (fun i => φ.a (P.p i)) P.𝒰 (𝓝 l) → c ≤ c₀ P.ξ.1 l → 𝒜.unit * (1 - 2 * c ^ 2) ≤ 1 →
        ∃ g : ∀ i, E.K.Res.Map Unit (Fin (𝒜.n i)), (∃ T : Set Site, T.Countable ∧ ∀ i, On T (g i).graph) ∧
          (∀ᶠ i in P.𝒰, (g i).range ≤ (red (E.Z (𝒜.k i))).pow _) ∧
          ∀ T : Set Site, T.Countable → Nonempty (E.HasType 𝒜 g T (fun Λ => c * (l / (2 * Real.cosh (P.ξ.1 / 2)) * φ.f Λ)) (c ^ (3 / 5 : ℝ)))

end RankTwoForms.Congruence
