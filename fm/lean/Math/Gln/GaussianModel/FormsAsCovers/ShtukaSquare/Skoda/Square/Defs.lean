import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.ModeratePlaces
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Defs

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology MeasureTheory Diagonal
open QuaternionForms hiding red ulim
open Grand.Variety (late Consts Serves)
open Grand.Place (InPower listed mapOf)
open scoped ENNReal

def HasStages (K : Type) (F : Type) {Λ V : Type} [OpField K] [OpField F] [Consts K F] [Ring Λ] [AddCommGroup V] [Module (UltraPower F late) V] [Module Λ V]
    [SMulCommClass (UltraPower F late) Λ V] (G : Gauge Λ) (Z : Submodule Λ V) : Prop :=
  ∀ (L : Type) [CField L] (j : InPower K F L late) (α : Type) [Countable α] (X : α → Submodule Λ V), (∀ P, X P ≤ Z) →
    (∀ P (c : ℕ → K), ∀ ξ ∈ X P, UltraPower.mk late (Place.coeff F c) • ξ ∈ X P) → ∃ W : Window L α, (∀ P, ‖W.Γ P‖ = (G (X P) ⊥ / G Z ⊥).toReal) ∧
      ∀ b P R, (X P).map (DistribSMul.toLinearMap Λ V (j.hom b)) ≤ Z → W.Excess b P R (G ((X P).map (DistribSMul.toLinearMap Λ V (j.hom b))) (X R) / G Z ⊥).toReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Square L n) (𝓖 : Setting L n)

structure Facts (K : Type) [OpField K] [Consts K S.F] : Prop where
  serves : Serves K S.F
  dim : S.d ≠ 0
  const_mem (c : ℕ → K) : UltraPower.mk late (Place.coeff S.F c) ∈ S.sec 0
  root_const {k : ℕ} : k ≠ 0 → ∀ c, ∃ c', Variety.emb K S.F c' = S.root k (Variety.emb K S.F c)
  root_theta {k : ℕ} : k ≠ 0 → ∀ D, UltraPower.map late (S.root k) (S.theta D) = S.theta ((k : ℝ)⁻¹ • D)
  stages {D : ℝ × ℝ} : 1 ≤ S.G (S.Γ D) ⊥ → HasStages K S.F S.G (S.Γ D)
  kernel {ι : Type} [Fintype ι] {g p : ι → S.R} {t : ℝ} {ξ : ι → S.Amb} : 0 < t → (∀ j, ξ j ∈ S.Γ (t, t)) → ∑ j, g j • ξ j = 0 → ∑ j, p j • ξ j ≠ 0 →
    ∃ b : ι → S.R, (∀ j, b j ∈ S.sec (t, t)) ∧ ∑ j, g j * b j = 0 ∧ ∑ j, p j * b j ≠ 0
  lim_len {ι : Type} [Fintype ι] {x : ι → ℕ → S.R} {D : ℝ × ℝ} {t : ℝ} : 0 < t → (∀ j n, x j n ∈ S.sec D) → ∀ᶠ k in Model.slow,
    Tendsto (fun n => (S.G (⨆ j, S.im (x j n) (t, t)) ⊥).toReal) late (𝓝 (S.G (⨆ j, S.im (Model.along k (x j)) (t, t)) ⊥).toReal)
  fixed_const {a : Op (Sht (matrices L) n)} : Sht.consts _ n a.graph → (∃ c, Variety.emb K S.F c = S.y (S.fixed a)) ∧ ∃ c, Variety.emb K S.F c = S.x (S.fixed a)
  polytope : ∃ Q, IsPolytope Q ∧ 0 ≤ Q ∧ 0 < Volume.vol 𝓖.numbers Q ∧ ∀ t : ℚ, 0 < t → ∀ c, (𝓖.isUnits.monos 𝓖.stable).Below (Volume.single c) (Toric.points ((t : ℝ) • Q)) →
    S.Θ t * UltraPower.mk late (S.fixed ∘ c) ∈ S.sec₁ t

def IsFunction (a : S.R) : Prop := ∀ ε > 0, ∃ t ≥ 0, ∃ β ∈ S.sec (t, t), ∃ σ ∈ S.sec (t, t), IsUnit σ ∧ ‖a * σ - β‖ ≤ ε

structure IsFactor (ι : Op (Sht (matrices L) n) →ₒ S.F) : Prop where
  const (a : Op (Sht (matrices L) n)) : Sht.consts _ n a.graph → ∃ a' : Op (Sht (matrices L) n), Sht.consts _ n a'.graph ∧ ∃ j ∈ [S.y, S.x], j (S.fixed a') = ι a
  polytope : ∃ Q, IsPolytope Q ∧ 0 ≤ Q ∧ 0 < Volume.vol 𝓖.numbers Q ∧ ∃ C > (0 : ℝ), ∀ t : ℚ, 0 < t → ∀ c,
    (𝓖.isUnits.monos 𝓖.stable).Below (Volume.single c) (Toric.points ((t : ℝ) • Q)) → S.theta (C * t, C * t) * UltraPower.mk late (ι ∘ c) ∈ S.sec (C * t, C * t)

structure Places where
  Index : Type
  [space : MeasurableSpace Index]
  μ : Measure Index
  [prob : IsProbabilityMeasure μ]
  Field : Index → Type
  [valued : ∀ x, VField (Field x)]
  val (x : Index) : S.R → Field x
  one (x : Index) : val x 1 = 1
  copy (x : Index) (g : 𝔖) (a : S.R) : val x (g • a) = g • val x a
  add {a b : S.R} : IsFunction S a → IsFunction S b → ∀ᵐ x ∂μ, val x (a + b) = val x a + val x b
  mul {a b : S.R} : IsFunction S a → IsFunction S b → ∀ᵐ x ∂μ, val x (a * b) = val x a * val x b
  rank_le {a : S.R} : IsFunction S a → ∀ᵐ x ∂μ, ‖val x a‖ ≤ ‖a‖
  measurable (a : S.R) : Place.LawMeasurable (val · a)
  moderate : ∃ C > (0 : ℝ), ∀ t ≥ 0, ∀ s ∈ S.sec (t, t), (∀ᵐ x ∂μ, (-(C * t) : ℝ) ≤ v (val x (S.theta (-(t, t)) * s))) ∧
    (IsUnit s → ∫⁻ x, len (val x (S.theta (-(t, t)) * s)) ∂μ ≤ .ofReal (C * t))
  marginal : ∀ ι, IsFactor S 𝓖 ι → ∃ p : ∀ x, Maass.PPoint (bounded (listed (FarHeightComposite.heights 𝓖.sights)) late) (lin (Field x)), IsModerate μ (fun x => ⟨_, p x⟩) ∧
    ∀ c, IsTight (listed (FarHeightComposite.heights 𝓖.sights)) late c → IsFunction S (.mk late (ι ∘ c)) ∧
      ∀ x, (ValuedPoint.mk _ (p x)).val (Maass.ultralimitMap late fun i => mapOf (c i)) = val x (.mk late (ι ∘ c))
  generic {a b : S.R} : IsFunction S a → IsFunction S b →
    ∃ γ ∈ S.sec 0, ∀ᵐ x ∂μ, ∃ γ' : 𝒪 (Field x), val x γ = γ' ∧ QuaternionForms.IsGeneric (𝒪.incl _) {val x a, val x b} γ'

attribute [instance] Places.space Places.prob Places.valued

structure IsFiltration (𝔞 : ℝ → ℝ × ℝ → Set S.R) : Prop where
  le (θ D) : 𝔞 θ D ⊆ S.sec D
  zero (D) : (S.sec D : Set S.R) ⊆ 𝔞 0 D
  anti {θ θ' : ℝ} (D) : θ' ≤ θ → 𝔞 θ D ⊆ 𝔞 θ' D
  mul {θ θ' D D' f f'} : f ∈ 𝔞 θ D → f' ∈ 𝔞 θ' D' → f * f' ∈ 𝔞 (θ + θ') (D + D')
  root {k : ℕ} {θ D f} : k ≠ 0 → f ∈ 𝔞 θ D → UltraPower.map late (S.root k) f ∈ 𝔞 ((k : ℝ)⁻¹ * θ) ((k : ℝ)⁻¹ • D)

variable {S 𝓖} in
def Places.Below (P : Places S 𝓖) (w : P.Index → ℝ) (𝔞 : ℝ → ℝ × ℝ → Set S.R) (D : ℝ × ℝ) : Prop :=
  ∀ θ ≥ (0 : ℝ), ∀ f ∈ 𝔞 θ (θ • D), ∀ᵐ x ∂P.μ, (θ * w x : ℝ) ≤ v (P.val x (S.theta (-(θ • D)) * f))

def Exceeds (𝔞 : ℝ → ℝ × ℝ → Set S.R) (D : ℝ × ℝ) (b : S.R) : Prop :=
  ∀ (P : Places S 𝓖) (w : P.Index → ℝ), Measurable w → P.Below w 𝔞 D → ∀ᵐ x ∂P.μ, w x ≤ QuaternionForms.mean (P.val x (S.theta (-D) * b))

def Decides : Prop := ∀ 𝔞, IsFiltration S 𝔞 → ∀ D : ℝ × ℝ, 0 < D.1 → 0 < D.2 → (∃ σ ∈ 𝔞 1 D, IsUnit σ) →
  ∀ b ∈ S.sec D, IsUnit b → Exceeds S 𝓖 𝔞 D b → ∀ ε > (0 : ℝ), ∀ D' fr,
  Tendsto (fun k => S.G (S.im (S.theta (ε • D) * S.term fr b 1 k) D') (⨆ f ∈ 𝔞 (1 - ε) ((1 + ε) • D), S.im f D')) atTop (𝓝 0)

def Converse : Prop := ∀ 𝔞, IsFiltration S 𝔞 → (∀ k : ℕ, k ≠ 0 → ∀ θ D, ∀ f ∈ 𝔞 θ D, ∃ f' ∈ 𝔞 (k * θ) ((k : ℝ) • D), UltraPower.map late (S.root k) f' = f) →
  ∀ D, ∀ b ∈ S.sec D, IsUnit b → ∀ fr, (∀ᶠ k in Model.slow, Model.along k (S.term fr b 1) ∈ 𝔞 1 D) → Exceeds S 𝓖 𝔞 D b

end FormsAsCovers.Blur.Skoda
