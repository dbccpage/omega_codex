import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Square
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.NearlyVanishing
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Operators
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Defs

noncomputable section

namespace FormsAsCovers.Blur.Thick
open Grand GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology
open GaussianFoundations hiding red
open QuaternionForms hiding red ulim
open Grand.Variety (excess)
open FormsAsCovers.Blur.Contact (red value)
open FormsAsCovers.Blur.True (ground Close)
open scoped BigOperators Pointwise Grand.Volume

variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n]

local notation "𝕊" => Sht (matrices L) n
local notation "𝔽" => Op (Sht (matrices L) n)

structure Touch where
  E : Type
  [field : VField E]
  (y x : SitedFieldEmbedding 𝕊 (lin E))
  label : Diagonal.Label n
  special : label.1 ∈ FormsAsCovers.Blur.True.special n
  same : Dense.SameFibre y x
  isContact : Contact.IsContact (y.comp (Sht.act _ label.1)) x

attribute [instance] Touch.field

structure Law where
  𝒰 : Ultrafilter ((k : ℕ) × (Fin (k + 1) → Touch L n))

variable {L n}

def Law.mean (μ : Law L n) (f : Touch L n → ℝ) : ℝ := limUnder μ.𝒰.toFilter fun s => 𝔼 i, f (s.2 i)

def Law.prob (μ : Law L n) (s : Set (Touch L n)) : ℝ := μ.mean (s.indicator 1)

def Law.Within (μ : Law L n) (β : Set (Diagonal.Label n)) : Prop := ∀ᶠ s in μ.𝒰.toFilter, ∀ i, (s.2 i).label ∈ β

def flow (t : ℝ) : 𝔽 →ₒ 𝔽 := OpHom.ofFEmb (Sht.flow _ n t.log)

def Sized (𝓖 : Setting L n) (η t : ℝ) (U : Set 𝔽) : Prop := ((ground 𝓖).fibre 𝓖).smallness.TinySet η (flow t⁻¹ '' U)

def Law.IsSharp (μ : Law L n) (𝓖 : Setting L n) : Prop := ∀ δ > 0, ∃ η > 0, ∀ θ > 0, ∀ (ι : Type) [Fintype ι] (a b : ι → 𝔽), Sized 𝓖 η θ (.range a) →
  1 - η ≤ ‖∑ i, OpHom.ofFEmb (Dense.SquareField.fst L n) (a i) * OpHom.ofFEmb (Dense.SquareField.snd L n) (b i)‖ → 1 - δ ≤ μ.mean fun z => rks θ (∑ i, value z.y (a i) * value z.x (b i))

structure Equation (F : Type) where
  (ι κ : Type)
  [finι : Fintype ι]
  [finκ : Fintype κ]
  a : ι → F
  b : κ → F
  m : κ → ι → F

attribute [instance] Equation.finι Equation.finκ

def Equation.single {F : Type} [One F] (a : F) : Equation F := ⟨Unit, Unit, fun _ => a, 1, fun _ _ => a⟩

def Equation.Holds (e : Equation 𝔽) (θ ε : ℝ) (z : Touch L n) : Prop :=
  Dense.Thin θ ε (.range fun i => value z.y (flow θ (e.a i)) - ∑ j, value z.y (flow θ (e.b j)) * value z.x (flow θ (e.m j i)))

def ball {F : Type} [OpField F] (t t' : F) : List 𝔖 → ℕ → Set F
  | [], _ => 1
  | g :: l, 0 => {g • t'} * ball t t' l 0
  | g :: l, r + 1 => {g • t'} * ball t t' l (r + 1) ∪ {g • t} * ball t t' l r

inductive NearlyBoundedDimension (K : Type) {F J : Type} [OpField K] [OpField F] [Variety.Consts K F] (a : J → F) (q : ℕ) (ε : ℝ) (e : Equation F) (U : Set F) : (k k' : ℕ) → (δ ρ : ℝ) → Set F → Prop
  | empty : NearlyBoundedDimension K a q ε e U 0 0 0 0 ∅
  | mono {k k' l l' δ ρ δ' ρ' N} : NearlyBoundedDimension K a q ε e U k k' δ ρ N → k ≤ l → k' ≤ l' → δ ≤ δ' → ρ ≤ ρ' → NearlyBoundedDimension K a q ε e U l l' δ' ρ' N
  | close {k k' δ ρ δ' ρ'} {N N' : Set F} : NearlyBoundedDimension K a q ε e U k k' δ ρ N' → N.Finite → N ⊆ Submodule.span Kᵐᵒᵖ U → Close K δ' ρ' N N' → NearlyBoundedDimension K a q ε e U k k' (δ + δ') (ρ + ρ') N
  | trade {k k' δ ρ X} (j : J) (t t' d : F) (l : List 𝔖) (r : ℕ) (C : Set F) : NearlyBoundedDimension K a q ε e U k k' δ ρ ({d} * ball t t' l r * C ∪ X) → ‖t - t' * a j‖ ≤ ε → l.length ≤ q * r → C.Finite →
      l.Pairwise (fun g h => g • (t, t', a j) ⫫ h • (t, t', a j)) → (∀ g ∈ l, ∀ c ∈ C, g • (t, t', a j) ⫫ c) → {d} * ball t t' l l.length * C ⊆ Submodule.span Kᵐᵒᵖ U →
      NearlyBoundedDimension K a q ε e U (k + l.length) k' (δ + 2⁻¹ ^ r) ρ ({d * (l.map (· • t)).prod} * C ∪ X)
  | equation {k k' δ ρ X} (g : 𝔖) (d : F) (C : Set F) : NearlyBoundedDimension K a q ε e U k k' δ ρ ({d} * Set.range (g • e.b) * C ∪ X) → C.Finite → (∀ c ∈ C, g • (e.a, e.b) ⫫ c) →
      {d} * Set.range (g • e.a) * C ⊆ Submodule.span Kᵐᵒᵖ U → NearlyBoundedDimension K a q ε e U k (k' + 1) (δ + 1 / 16) ρ ({d} * Set.range (g • e.a) * C ∪ X)

def Law.IsStout (μ : Law L n) (𝓖 : Setting L n) (q : ℕ) (ε : ℝ) : Prop := ∀ (J : Type) [Fintype J] (a : J → 𝔽), ∀ δ > 0, ∃ c > 0, ∀ θ > 0, ∀ e : Equation 𝔽,
  δ < μ.prob {z | e.Holds θ ε z ∧ ∀ j, (Equation.single (a j)).Holds θ ε z} → ∃ k₀, ∃ᶠ u in atTop, ∀ k ≥ k₀, ∀ U N ρ, ∀ Λ > 0, 1 ∈ U → Sized 𝓖 c u U →
    NearlyBoundedDimension (Op (ground 𝓖).k.lin) a q ε e U k 1 (1 / 4) ρ N → 1 - c ≤ excess (Op (ground 𝓖).k.lin) Λ N ∅ → c * Λ ≤ ρ * (k * u) ^ (frank n - 1)

variable (L n) in
structure Rule where
  ι : Type
  [fintype : Fintype ι]
  row : ι → 𝔽
  C : Lin.Sub 𝕊 ι
  p : Lin.Sub 𝕊 Unit
  const_C : Dense.legFunctions _ n C
  const_p : Dense.legFunctions _ n p
  sites : Set Site
  countable : sites.Countable
  lies : Lies sites row
  on_p : On sitesᶜ p

attribute [instance] Rule.fintype

def Rule.kernel (r : Rule L n) : Lin.Sub 𝕊 r.ι := Op.null fun _ : Unit => r.row

def Rule.Holds (r : Rule L n) {E : Type} [VField E] (θ : Far.Pos) (ε : ℝ) (y : Galois.Point 𝕊 (lin E)) (B : (lin E).Sub Unit) : Prop :=
  exc (red θ (y r.C)) (red θ (y r.kernel ⊔ B.pow r.ι)) + exc ⊤ (red θ (y r.p) ⊔ red θ B) < ε * exc ⊤ B

def Rule.Reduces (r : Rule L n) (c ratio : ℝ) : Prop := ∃ N N' : Lin.Sub 𝕊 r.ι, ∃ Λ > 0, Dense.legFunctions _ n N ∧ Dense.legFunctions _ n N' ∧ On r.sites N ∧ On r.sites N' ∧
  N ⊓ r.p.pow r.ι ≤ r.C ⊔ N' ∧ rk N' * ratio ≤ c * Λ ∧ ∀ X, Dense.legFunctions _ n X → exc N X ≤ Λ → 1 - c ≤ exc X r.kernel

def Resists (𝓖 : Setting L n) {J : Type} (r : Option J → Rule L n) (T : Set Site) (ε c u : ℝ) (k : ℕ) : Prop := ∀ (w : List (Option J × 𝔖)) (R : Rule L n),
  w.length ≤ k → w.countP (·.1.isNone) ≤ 1 → (R.sites :: w.map fun l => l.2 '' (T \ (r l.1).sites)).Pairwise Disjoint →
  1 ∈ Set.range R.row → Sized 𝓖 c u (.range R.row) → R.Reduces c ((k * u) ^ (frank n - 1)) →
    ∃ (E : Type) (_ : VField E) (θ : Far.Pos) (y : Galois.Point 𝕊 (lin E)) (B : Option J → (lin E).Sub Unit),
      (∀ (θ) {ι : Type} [Finite ι] (X Y : Lin.Sub 𝕊 ι), Dense.legFunctions _ n X → Dense.legFunctions _ n Y → exc (red θ (y X)) (red θ (y Y)) = exc X Y) ∧
      (∀ j, On (T \ (r j).sites) (B j) ∧ (r j).Holds θ ε y (B j) ∧ ∀ θ, exc ⊤ (red θ (y (r j).p) ⊔ red θ (B j)) ≤ ε * exc ⊤ (B j)) ∧
      ¬R.Holds ⟨_, half_pos θ.2⟩ (1 / 2) y (w.foldr (fun l => (perm l.2 (B l.1) ⊔ ·)) ⊥)

def Law.IsSpread (μ : Law L n) (𝓖 : Setting L n) : Prop := ∀ (J : Type) [Fintype J] (B : J → Lin.Sub 𝕊 Unit), ∀ ε > 0, ∀ δ > 0, ∃ c > 0, ∀ (θ : Far.Pos) (B₀) (r : Option J → Rule L n),
  (∀ j, On (r j).sitesᶜ (j.elim B₀ B)) → δ < μ.prob {z | ∀ j, (r j).Holds θ ε (z.y.comp (Sht.flow _ n θ.1.log)).toPoint (z.x (Sht.flow _ n θ.1.log (j.elim B₀ B)))} →
    ∃ T : Set Site, T.Countable ∧ ∃ k₀, ∃ᶠ u in atTop, ∀ k ≥ k₀, Resists 𝓖 r T (2 * ε) c u k

end FormsAsCovers.Blur.Thick
