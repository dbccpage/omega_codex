import Gln.GaussianModel.RankTwo.Points.Defs
import Gln.GaussianModel.RankTwo.BaseChange.Existence
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Defs
import Gln.GaussianModel.RankTwo.Heights.LegCubes

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter ValuedField Points

def Member.sizeIn (m : Member) (i : Fin 2) : ℝ := m.scale i * (1 + m.skew)

namespace Heights
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E)

abbrev fn : SitedFieldEmbedding Ω (Fun E) := (Fun.map j).comp S.toFun

abbrev surface : Variety (Fun E) (Fin 2) := (S.surf.map j).V

def prod (s : Multiset Member) : Sys (Fun E) := (s.map fun m => sys ⊤ (fn S j (S.member m))).prod

structure Sizes where
  neutral : SubField E
  packings : neutral.HasPackings
  swaps : neutral.Swaps ⊤
  Sized (i : Fin 2) (H : ℝ) {ι : Type} [Finite ι] (X : (Fun E).Sub ι) : Prop
  field {ι : Type} [Finite ι] {i H} {X : (Fun E).Sub ι} : Sized i H X → (surface S j).field X
  nonneg {ι : Type} [Finite ι] {i H} {X : (Fun E).Sub ι} : Sized i H X → 0 ≤ H
  mono {ι : Type} [Finite ι] {i H H'} {X : (Fun E).Sub ι} : Sized i H X → H ≤ H' → Sized i H' X
  of_neutral {ι : Type} [Finite ι] {X : E.Sub ι} : neutral X → ∀ i, Sized i 0 (Fun.const E X)
  inf {ι : Type} [Finite ι] {i H H'} {X Y : (Fun E).Sub ι} : Sized i H X → Sized i H' Y → Sized i (H + H') (X ⊓ Y)
  map {ι κ : Type} [Finite ι] [Finite κ] {i H} {X : (Fun E).Sub ι} : Sized i H X → ∀ f : Mat ι κ, Sized i H (X.map f)
  comap {ι κ : Type} [Finite ι] [Finite κ] {i H} {X : (Fun E).Sub κ} : Sized i H X → ∀ f : Mat ι κ, Sized i H (X.comap f)
  perm {ι : Type} [Finite ι] {i H} {X : (Fun E).Sub ι} : Sized i H X → ∀ g, Sized i H (GaussianFoundations.perm g X)
  mul {ι κ : Type} [Finite ι] [Finite κ] {i H H' T} {N : E.Sub ι} {N' : E.Sub κ} {A A'} : neutral N → neutral N' → A ≤ Fun.const E N →
    A' ≤ Fun.const E N' → On T N → On T A → On Tᶜ N' → On Tᶜ A' → Sized i H A → Sized i H' A' →
    Sized i ((rk N' - rk A') * H + (rk N - rk A) * H') (A.tens (Fun.const E N') ⊔ (Fun.const E N).tens A')
  members : ∃ C ≥ 0, ∀ i (m : Member), Sized i (C * Lattices.size m.g * m.sizeIn i) (fn S j (S.member m))
  dense_formula {ι : Type} [Finite ι] (X : Ω.Sub ι) : ∀ ε > 0, ∃ X' C, S.Formula X' ∧ dist X' X ≤ ε ∧ (S.const X → S.const X') ∧
    ∀ i (m : Member), m.g = 1 → Sized i (C * m.sizeIn i) (fn S j (S.act m X'))
  minimiser_near {ι : Type} [Finite ι] {H : Fin 2 → ℝ} {N : E.Sub ι} {A Λ q} : neutral N → A ≤ Fun.const E N → (∀ i, Sized i (H i) A) → 0 < Λ → 0 < q → q ≤ 1 →
    ∃ Λ' ∈ Set.Icc Λ ((1 + q) * Λ), ∀ i, Sized i (9 * Λ * H i / q) (Maass.minimiser (surface S j).const Λ' (Fun.const E N) A)

def ratio (u : MainLog) : Member := .ofLegs (.exp (LogLeg.ofMain u)) 1

@[simp] theorem ratio_g (u) : (ratio u).g = 1 := rfl
@[simp] theorem ratio_scale_zero (u) : (ratio u).scale 0 = Real.exp u.1 := rfl
@[simp] theorem ratio_scale_one (u) : (ratio u).scale 1 = 1 := Leg.coe_one

structure Huge where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  emb : MainLog → SitedFieldEmbedding E K
  emb_act (u) {ι : Type} [Finite ι] {X : Ω.Sub ι} : S.const X → emb u (j (S.const.toLin X)) = emb 0 (j (S.const.toLin (S.act (ratio u) X)))
  Q : Quadrics S ((emb 0).comp j)
  γ : Weight Q.P
  generic : Q.IsGeneric γ

attribute [instance] Huge.tensor Huge.valued
variable {S j} {ι : Type} [Finite ι]

instance (ℋ : Huge S j) : ℋ.γ.IsMean := ℋ.generic.isMean

abbrev Huge.sample (ℋ : Huge S j) (u : MainLog) : Sample S ((ℋ.emb u).comp j) :=
  ⟨ℋ.Q.P, fun z m => ℋ.Q.value z (m * ratio u), fun _ _ => ℋ.Q.on_value .., fun _ _ => ℋ.Q.rk_value ..⟩

structure Huge.Values (ℋ : Huge S j) (u : MainLog) (A : (Fun E).Sub ι) (B : ℋ.Q.P → ℋ.K.Sub ι) : Prop where
  hasLim : HasLim B
  points : (ℋ.sample u).Values ℋ.Q.w (Fun.map (ℋ.emb u) A) B
  gauss : (ℋ.sample u).Values ℋ.γ (Fun.map (ℋ.emb u) A) B

structure IsUniform (a b : ℝ) (mean : Weight MainLog) : Prop where
  isMean : mean.IsMean
  ae : ∀ᶠ u in mean.ae, u ∈ legBox a b
  eq {f : MainLog → ℝ} : Continuous f → Bdd f → mean f = (∫ u in legBox a b, f u) / (b - a) ^ (datum.d + 1)

variable (S j) in
structure Legs extends Sizes S j, Huge S j where
  (lo hi : ℝ)
  lt : lo < hi
  continuous_emb {ι : Type} [Finite ι] (X : E.Sub ι) : Continuous fun u => emb u X
  emb_neutral (u) {ι : Type} [Finite ι] {X : E.Sub ι} : neutral X → emb u X = emb 0 X
  red_sup {ι : Type} [Finite ι] {X Y : E.Sub ι} : neutral X → neutral Y → red (emb 0 (X ⊔ Y)) = red (emb 0 X) ⊔ red (emb 0 Y)
  liouville : ∃ C > 0, ∀ mean, IsUniform lo hi mean → ∀ (ι : Type) [Finite ι] (i H H') (N Y : E.Sub ι) (A Λ θ) (B : MainLog → Q.P → K.Sub ι), neutral N → Y ≤ N →
    A ≤ Fun.const E N → Sized i H A → Sized i H' (Fun.const E Y) → 0 ≤ Λ → 0 < θ → (∀ u, toHuge.Values u A (B u)) →
    (mean fun u => rawHull (surface S j).const Λ (Fun.const E Y) A -
      Q.w.lenHull Λ (lat (emb u Y)) (vanish (lat (emb u N)) (B u) fun _ => θ) / θ) ≤ C * (H' + Λ * H) / θ

def Legs.vol (𝓛 : Legs S j) : ℝ := (𝓛.hi - 𝓛.lo) ^ (datum.d + 1)

theorem Legs.vol_pos (𝓛 : Legs S j) : 0 < 𝓛.vol := pow_pos (sub_pos.2 𝓛.lt) _

def Legs.Likely (𝓛 : Legs S j) (η : ℝ) (p : MainLog → Prop) : Prop := ∀ mean, IsUniform 𝓛.lo 𝓛.hi mean → mean.prob {u | ¬p u} ≤ η

namespace Sizes
variable (𝒮 : Sizes S j)

theorem member (g) : ∃ C, ∀ i (m : Member), m.g = g → 𝒮.Sized i (C * m.sizeIn i) (fn S j (S.member m)) :=
  let ⟨C, _, h⟩ := 𝒮.members; ⟨C * Lattices.size g, fun i m e => e ▸ h i m⟩

theorem dense (X : Ω.Sub ι) : ∀ ε > 0, ∃ X' C, dist X' X ≤ ε ∧ (S.const X → S.const X') ∧
    ∀ i (m : Member), m.g = 1 → 𝒮.Sized i (C * m.sizeIn i) (fn S j (S.act m X')) := fun ε e => let ⟨X', C, _, h⟩ := 𝒮.dense_formula X ε e; ⟨X', C, h⟩

def BothSizesLeCost (H : ℝ) (X : E.Sub ι) : Prop := ∀ i, 𝒮.Sized i H (Fun.const E X)

structure HasSize (i : Fin 2) (H : ℝ) (X : Sys (Fun E)) : Prop where
  «over» : X.Over (𝒮.neutral.image (Fun.const E)) (surface S j).field
  sized : 𝒮.Sized i (H * X.rank) (X.source ⊓ X.kernel)

def late (y z ε : ℝ) : Filter (Sys (Fun E) × ℝ) := ⨅ t, 𝓟 {p | (surface S j).IsBaseAt t y z ε p.1 p.2 ∧ ∀ i, 𝒮.HasSize i z p.1}

def HasBases : Prop := ∀ z > 0, ∀ ε > 0, ∃ y > 0, (𝒮.late y z ε).NeBot

end Sizes

def IsScalar (X : Sys (Fun E)) : Prop := ∃ N Z : E.Sub Unit, 0 < exc N Z ∧ sys (Fun.const E N) (Fun.const E Z) = X

end RankTwoForms.Heights
