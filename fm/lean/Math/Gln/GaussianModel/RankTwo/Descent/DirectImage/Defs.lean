import Gln.GaussianModel.RankTwo.Descent.DirectImageModel
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Defs

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω}

def Presented.linear (Y : Presented k S) (f : SitedFieldEmbedding S.const.lin k) : Class k :=
  (f.range.toClass ⊓ On Y.sitesᶜ).adjoin fun p : Option (ℕ × {g : Equiv.Perm Site // ∀ s ∈ Y.sites, g s = s}) => p.elim Y.source fun p => perm p.2.1 (Y.rel p.1)

def Presented.Supplies (Y : Presented k S) (Good : Set Site → k.Sub Unit → ℝ → k.Sub Unit → Prop) : Prop :=
  ∀ (R T : Set Site) (X J K : k.Sub Unit) (u ε : ℝ), R.Countable → Disjoint Y.sites R → T ⊆ R → On T X → On (R \ T)ᶜ J → 0 < u → 0 < ε →
    ∃ X' U, X' ≤ X ∧ On T X' ∧ U ≤ Y.source ∧ On Rᶜ U ∧ rk U ≤ u + ε ∧ u * exc X X' ≤ exc (X ⊓ Y.source) J + u * ε ∧
      X' ⊓ Y.source ≤ X ⊓ U ⊔ J ∧ Good R K ε U

namespace Image
variable (S)

def IsEvenLe (z η : ℝ) (V : Sys Ω) : Prop := ∃ a B, (∀ i, a i ∈ Set.Icc 0 z) ∧ Height.IsBox S.height B a (η * z) η ∧ ∏ i, B i = V

def IsRoughBox (z η : ℝ) (V : Sys Ω) : Prop := ∃ B, Height.IsBox S.height B (fun _ => z) (η * z) η ∧ ∏ i, B i = V

structure IsPadAt (t : Finset (Sys Ω)) (a ε : ℝ) (O : Sys Ω) (κ : ℝ) : Prop where
  pos : 0 < κ
  box : IsBox S a ε O
  tilt (i) : ∀ Λ ≥ 0, (S.height i).tilt O Λ ≤ a + ε
  hull : ∀ X ∈ t, X.Over S.const ⊤ → ∀ Λ ≥ 0, |(O * X).hull S.const (Λ * κ) / κ - S.hull X (fun _ => a) Λ| ≤ ε * (1 + Λ)

def Spectates (O X : Sys Ω) (r γ c : ℝ) : Prop := ∀ (T T' R : Set Site) (N A N' A' : Ω.Sub Unit), T.Countable → T'.Countable → R.Countable →
  Disjoint T T' → Disjoint R (T ∪ T') → On T N → On T A → On T' N' → On T' A' → sys N A = X → sys N' A' = O →
    ∃ J U, S.const J ∧ S.const U ∧ J ≤ N ⊓ N' ∧ U ≤ N' ∧ On Rᶜ J ∧ On (R ∪ T)ᶜ U ∧ rk U ≤ r * O.rank ∧
      exc J (A ⊔ A') ≤ γ * (X.rank * O.rank) ∧ exc (N ⊓ N') (N ⊓ U ⊔ J) ≤ c * (X.rank * O.rank)

def HasPads : Prop := ∀ (z₀ τ γ : ℝ) (as : Finset ℚ) (𝒳 : Finset (Sys Ω)) (𝒵 : ℝ → Sys Ω → Prop), 1 ≤ z₀ → τ ∈ Set.Ioc 0 1 → 0 < γ →
  (∀ a ∈ as, 0 < a ∧ a ≤ 1) → (∀ X ∈ 𝒳, X.Over S.const ⊤) → (∀ ε > 0, ∃ᶠ z in atTop, ∃ Z, IsBox S z ε Z ∧ 𝒵 z Z) →
  ∃ a' ∈ Set.Ioc 0 γ, ∃ (V₀ Z : Sys Ω) (V : ℚ → Sys Ω) (z : ℝ) (t : _), 1 ≤ z ∧ 𝒵 z Z ∧ Z.Over S.const ⊤ ∧ IsEvenLe S z₀ γ V₀ ∧ V₀.size = 1 ∧
    (∀ a ∈ as, (V a).size = 1 ∧ IsEvenLe S a γ (V a)) ∧
    ∀ᶠ ε in 𝓝[>] 0, ∀ O κ, IsPadAt S t τ ε O κ → ∀ t₁, ∃ t', ∀ O' κ', IsPadAt S t' a' ε O' κ' →
      (1 - γ) * (z₀ ^ 2 * κ) ≤ (O * V₀).hull S.const (z₀ ^ 2 * κ) ∧ (1 - γ) * (z ^ 2 * κ') ≤ (O' * Z).hull S.const (z ^ 2 * κ') ∧
      ∀ a ∈ as, IsPadAt S t₁ a γ (O' * V a) κ' ∧ Spectates S O' (O * V a) ((1 + γ) * κ' / κ) γ (γ * κ') ∧
        ∀ X ∈ 𝒳, (O * (V₀ * (V a * X)) * (O' * Z)).hull S.const (2 * (z ^ 2 * κ')) ≤ (1 + γ) * (z ^ 2 * κ')

def BoxesAreEven : Prop := ∀ η > 0, ∃ γ > 0, ∀ (z a : ℝ) (V W : Sys Ω), 1 ≤ z → IsRoughBox S z γ V → IsEvenLe S a γ W → IsEvenLe S (z + a) η (W * V)

def HasCostSectionBound (f : SitedFieldEmbedding S.const.lin k) (d : ℝ) (Q : ℕ → Sys (Fun k)) : Prop := ∀ ε > 0, ∃ η > 0, ∀ z ≥ 1, ∀ N A, IsRoughBox S z η (sys N A) → ∀ e > 0,
  ∀ᶠ n in hyperfilter ℕ, ∀ t, ∃ N' A' κ, IsPadAt S t 1 e (sys N' A') κ ∧ ∀ Λ ≥ 0,
    (Q n * sys (fn S f N') (fn S f A') * sys (fn S f N) (fn S f A)).hull (Fun.const k).range (Λ * κ) ≤ ((z + 1 + d) ^ 2 + ε * z ^ 2 + ε * Λ) * κ

def HeightCostBoundsDegree : Prop := ∀ (k : Lin) [Tensor k] [Complete k] [IsRich k] (f : SitedFieldEmbedding S.const.lin k) (d : ℝ) Q, 0 ≤ d → (family S f).Over Q →
  HasCostSectionBound S f d Q → (family S f).Rational Q ∧ ∑ i, (family S f).deg Q i ≤ 2 * d

structure ThickenedDiagonal (T₀ : Set Site) (t : Finset (Sys Ω)) (τ a' ε : ℝ) extends Base S T₀ t τ ε where
  T' : Set Site
  countable' : T'.Countable
  off' : Disjoint (T₀ ∪ T) T'
  (N' A' B : Finset (Sys Ω) → Ω.Sub Unit)
  κ' : Finset (Sys Ω) → ℝ
  on_N' (l) : On T' (N' l)
  on_A' (l) : On T' (A' l)
  on_B (l) : On (T ∪ T') (B l)
  later (l) : IsPadAt S l a' ε (sys (N' l) (A' l)) (κ' l)
  mass : ℝ
  mass_pos : 0 < mass
  unit (l) : exc (N ⊓ N' l) (B l) / (mass * κ' l * exc N A * exc (N' l) (A' l)) ∈ Set.Icc (1 - ε) (1 + ε)

variable {S} in
def ThickenedDiagonal.Pure {T₀ t τ a' ε} (D : ThickenedDiagonal S T₀ t τ a' ε) (V : Ω.Sub Unit) (c θ : ℝ) : Prop := ∀ l C, S.const C → C ≤ D.N ⊓ D.N' l →
  exc C (D.A ⊔ D.A' l ⊔ V) ≤ c * (exc D.N D.A * exc (D.N' l) (D.A' l) * (1 - rk V)) → exc C (D.B l ⊔ V) ≤ θ * (exc (D.N ⊓ D.N' l) (D.B l) * (1 - rk V))

variable {S} in
def ThickenedDiagonal.NearlyGeneratesRight {T₀ t τ a' ε} (D : ThickenedDiagonal S T₀ t τ a' ε) (c θ : ℝ) : Prop :=
  ∀ (l) {k : Lin} [Tensor k] [Complete k] [IsRich k] (f : SitedFieldEmbedding S.const.lin k) {C : k.Sub Unit}, On D.T'ᶜ C → Fun.const k C ≤ fn S f D.N →
    rk D.N - rk C ≤ c * (D.κ * exc D.N D.A) → (1 - θ) * exc (D.N ⊓ D.N' l) (D.B l) ≤ exc (Fun.const k C ⊓ fn S f (D.N' l)) (fn S f (D.B l))

variable {S} in
def ThickenedDiagonal.Relates {T₀ t τ a' ε} (D : ThickenedDiagonal S T₀ t τ a' ε) (Y : Presented k S) (f : SitedFieldEmbedding S.const.lin k) (d η δ : ℝ) : Prop :=
  ∀ (R : Set Site) (N A : Ω.Sub Unit) (z : ℝ), R.Countable → Disjoint R (Y.sites ∪ D.T) →
    On (R ∪ Y.sites ∪ D.T ∪ D.T')ᶜ N → On (R ∪ Y.sites ∪ D.T ∪ D.T')ᶜ A → 1 ≤ z → IsEvenLe S z η (sys N A) →
    ∃ K, Y.linear f K ∧ On (R ∪ D.T')ᶜ K ∧ Fun.const k K ≤ Fun.const k Y.source ⊓ fn S f (D.N ⊓ N) ∧
      exc (Fun.const k Y.source ⊓ fn S f (D.N ⊓ N)) (Fun.const k K) ≤ Y.unit * D.mass * D.κ * exc D.N D.A * exc N A * ((z + d) ^ 2 + δ * z ^ 2) ∧
      ∀ (M : Y.Meaning f) l, M.Takes (K ⊓ f (S.const.toLin (D.N' l))) (D.B l ⊔ A) (δ * exc (D.N ⊓ D.N' l) (D.B l) * exc N A)

def HasFats : Prop := ∀ d ≥ 0, ∃ η : ℝ → ℝ, (∀ δ > 0, 0 < η δ) ∧ ∀ θ > 0, ∃ τ ∈ Set.Ioc 0 1, ∃ c > 0, ∀ a' ∈ Set.Ioc 0 c,
  ∀ (T₀ : Set Site) (𝒜 : Finset (Ω.Sub Unit)) t, T₀.Countable → (∀ B ∈ 𝒜, On T₀ B) → ∀ ε > 0, ∃ D : ThickenedDiagonal S T₀ t τ a' ε, D.NearlyGeneratesRight c θ ∧ (∀ B ∈ 𝒜, D.Pure B c θ) ∧
    ∀ (k : Lin) [Tensor k] [Complete k] [IsRich k] (f : SitedFieldEmbedding S.const.lin k) (Y : Presented k S), Y.sites ⊆ T₀ → Y.HasDegree f d → ∀ δ ≥ θ, D.Relates Y f d (η δ) δ

end Image

def Presented.IsLinear (Y : Presented k S) (f : SitedFieldEmbedding S.const.lin k) (Good : Set Site → k.Sub Unit → ℝ → k.Sub Unit → Prop) (d : ℝ) (X : ℕ → Sys (Fun k)) : Prop :=
  ∃ Q, (family S f).Over Q ∧ Image.HasCostSectionBound S f d Q ∧ (family S f).Covers Q X ∧ ∀ n : ℕ, ∃ R K ε U N A, Y.linear f K ∧ Good R K ε U ∧ ε ≤ (Q n).rank / (n + 1) ∧
    S.const N ∧ On R N ∧ On R A ∧ Maass.sys (Fun.const k U ⊓ fn S f N) (fn S f A ⊔ Fun.const k (U ⊓ K)) = Q n

end RankTwoForms.Descent
