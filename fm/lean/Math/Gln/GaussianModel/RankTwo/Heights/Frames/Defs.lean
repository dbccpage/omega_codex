import Gln.GaussianModel.RankTwo.Heights.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.Space

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Set

def Moderate (p : ℝ → ℝ → Prop) : Prop := ∃ C : ℕ, ∀ η ∈ Ioc (0 : ℝ) (1 / 2), ∀ ζ ∈ Ioc 0 (η ^ C), p η ζ

structure Plain (ζ δ : ℝ) (a : Fin 2 → ℝ) (s : Multiset Member) : Prop where
  main : ∀ m ∈ s, m.g = 1
  scale_le : ∀ m ∈ s, ∀ i, m.scale i ≤ δ
  degree (i) : |(s.map (·.scale i)).sum - a i| ≤ ζ
  skew : (s.map fun m => min (m.sizeIn 0) (m.sizeIn 1)).sum ≤ ζ

def HasSeed (r σ : ℝ) (s : Multiset Member) : Prop := ∃ d > 0, ∃ n : ℕ, σ ≤ n * d ∧ blocks d r n n ≤ s

def along (i : Fin 2) (a b : ℝ) (k : Fin 2) : ℝ := if k = i then a else b

def _root_.RankTwoForms.Samp.BalancedAt {K : Lin} [Tensor K] [ValuedField K] {P : Type} (X : Samp K P) (v : Weight P) (θ η μ : ℝ) : Prop :=
  (1 - η) * (μ * v X.rank) ≤ X.hullAt v θ μ

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E)

structure Degrees (a : Fin 2 → ℝ) (X : Sys (Fun E)) : Prop where
  «over» : X.Over (surface S j).const (surface S j).field
  tilt (i) : ∀ Λ ≥ 0, ((surface S j).height i).tilt X Λ ≤ a i

def Under (δ : ℝ) (a : Fin 2 → ℝ) (X : Sys (Fun E)) : Prop := ∃ D s, Degrees S j (fun _ => δ) D ∧ (∀ m ∈ s, ∀ i, m.scale i ≤ δ) ∧
  (∀ i, (s.map (·.scale i)).sum ≤ a i) ∧ X.IsSub (surface S j).const (D * prod S j s) ∧ X.rank = (D * prod S j s).rank

structure IsUpperBaseAt (t : Finset (Sys (Fun E))) (z : ℝ) (O : Sys (Fun E)) (κ : ℝ) : Prop where
  pos : 0 < κ
  degrees : Degrees S j (fun _ => z) O
  upper : ∃ d ∈ Ico 0 z, ∃ D, Degrees S j (fun _ => d) D ∧ ∀ X ∈ t, X.Over (surface S j).const (surface S j).field → ∀ y ≥ z - d, ∀ Λ ≥ 0,
    (O * X).hull (surface S j).const (Λ * κ) / κ ≤ (surface S j).hull (D * X) (fun _ => y) Λ + z * Λ

def bases (z : ℝ) : Filter (Sys (Fun E) × ℝ) := ⨅ t, 𝓟 {p | IsUpperBaseAt S j t z p.1 p.2}

variable {S j}

structure Sizes.Thin (𝒮 : Sizes S j) (i : Fin 2) (ζ h y : ℝ) (a : Fin 2 → ℝ) (X : Sys (Fun E)) : Prop where
  degrees : Degrees S j (fun i => (1 + ζ) * a i) X
  along : ∃ H, 𝒮.HasSize i H X
  across : 𝒮.HasSize i.rev h X
  full : (1 - ζ) * (a 0 * a 1) ≤ (surface S j).hull X (fun _ => y) (a 0 * a 1)

namespace Huge
variable (ℋ : Huge S j) (u : MainLog)

def Reduces (X : Sys (Fun E)) (Y : Samp ℋ.K ℋ.Q.P) : Prop :=
  ∃ N A B, ℋ.Values u A B ∧ sys (Fun.const E N) A = X ∧ sampledSystem₂ (ℋ.emb u N) B = Y

def IsLattice (X : Sys (Fun E)) (M : Samp ℋ.K ℋ.Q.P) : Prop := ∃ Y, ℋ.Reduces u X Y ∧ Y.Iso M

abbrev plain (s : Multiset Member) : Samp ℋ.K ℋ.Q.P := (ℋ.sample u).plain s

structure Holds (X : Sys (Fun E)) (N : Space ℋ.K ℋ.Q.P) : Prop where
  valid : N.Valid
  lattice : ℋ.IsLattice u X N.toSample₂

def means : Set (Weight ℋ.Q.P) := {ℋ.Q.w, ℋ.γ}

structure Link (N N' : Space ℋ.K ℋ.Q.P) (A : ℋ.Q.P → ℋ.K.Sub Unit) (H η : ℝ) : Prop where
  valid : N.Valid
  valid' : N'.Valid
  sites : N.sites = N'.sites
  rank : N.rank = N'.rank
  kernel_on (z) : On N.sites (A z)
  le (z) : N.kernel z ⊔ N'.kernel z ≤ A z
  carries : ∀ v ∈ ℋ.means, N.Carries N' v A H η ∧ N'.Carries N v A H η

end Huge

namespace Legs
variable (𝓛 : Legs S j)

def HasBlocks : Prop := ∀ A > 0, ∀ ζ > 0, ∃ V : Fin 2 → Multiset Member, (∀ i, Plain ζ ζ (Pi.single i A) (V i)) ∧ ∃ᶠ p in bases S j ζ,
  ∀ u ∈ legBox 𝓛.lo 𝓛.hi, ∃ M, 𝓛.IsLattice u p.1 M ∧ (M * 𝓛.plain u (V 0 + V 1)).BalancedAt 𝓛.Q.w ζ ζ (A ^ 2 * p.2)

def SeesPoints : Prop := Moderate fun η ζ => ∀ u ∈ legBox 𝓛.lo 𝓛.hi, ∀ a X N, Degrees S j a X → 𝓛.Holds u X N → ∀ θ > 0, a 0 ≤ ζ * θ → ∀ Y ≤ N.lat,
  |N.share 𝓛.Q.w (fun _ => θ) Y - N.share 𝓛.γ (fun _ => θ) Y| ≤ η * θ

def Balances (y z θ η μ : ℝ) (X : Sys (Fun E)) : Prop :=
  ∀ᶠ p in 𝓛.late y z z, 𝓛.Likely η fun u => ∀ Y, 𝓛.Reduces u (p.1 * X) Y → Y.BalancedAt 𝓛.Q.w θ η (μ * p.2)

structure HasFrames : Prop where
  blocks : Moderate fun η ζ => ∀ H > 0, ∀ r ≥ ζ⁻¹, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ n n' : ℕ, n * δ ∈ Icc (η * H) H → n' * δ ∈ Icc (η * H) H →
    𝓛.Balances y z (η * H) η (n * δ * (n' * δ)) (prod S j (blocks δ r n n'))
  seeded : Moderate fun η ζ => ∀ H > 0, ∀ r ≥ ζ⁻¹, ∀ σ > 0, σ * Real.log r ≤ ζ * H → ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ a s,
    (∀ i, a i ∈ Icc (η * H) H) → Plain (ζ * σ) δ a s → HasSeed r σ s → 𝓛.Balances y z (η * H) η (a 0 * a 1) (prod S j s)
  coarse : Moderate fun η ζ => ∀ H > 0, ∀ r ≥ ζ⁻¹, ∀ σ > 0, σ * Real.log r ≤ ζ * H → ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ a s (n : ℕ),
    (∀ i, a i ∈ Icc (η * H) H) → Plain (ζ * σ) δ a s → σ ≤ n * d → Points.blocks d r n n ≤ s → 𝓛.Balances y z (η * H) η (a 0 * a 1) (prod S j s)
  thin : Moderate fun η ζ => ∀ H > 0, ∀ r ≥ ζ⁻¹, ∀ σ > 0, σ * Real.log r ≤ ζ * H → ∀ τ > 0, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ i,
    ∀ a ∈ Icc (η * H) H, ∀ b ∈ Icc (η * H) H, ∀ X D s s₀, 𝓛.Thin i ζ (ζ * H) δ (along i a τ) (X * D) → Under S j δ (fun k => (1 + ζ) * along i a τ k) (X * D) →
    (∃ c, Degrees S j c X) → Degrees S j (fun _ => ζ * σ) D → Plain (ζ * σ) δ (Pi.single i.rev b) s → HasSeed r σ s₀ → (∀ m ∈ s₀, ∀ k, m.scale k ≤ δ) →
    𝓛.Balances y z (η * H) η (a * b) (X * prod S j (s₀ + s))

def HasMultipliers : Prop := Moderate fun η ζ => ∀ H > 0, ∀ᶠ z in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0, ∀ (a) (s : Bool → _) (D : Bool → _) (t : Finset _),
  (∀ i, a i ∈ Icc 0 H) → (∀ k, Plain (ζ * H) δ a (s k)) → (∀ k, Degrees S j (fun _ => ζ * H) (D k)) → ∀ᶠ p in bases S j z, 𝓛.Likely η fun u =>
    ∀ X : Bool → Space 𝓛.K 𝓛.Q.P, (∀ k, (X k).Valid ∧ ∃ M, 𝓛.IsLattice u (D k) M ∧ (X k).toSample₂ = M * 𝓛.plain u (s k)) →
      Disjoint (X true).sites (X false).sites → ∀ T : Set Site, T.Countable → (∀ k, Disjoint T (X k).sites) →
      ∃ (G : Bool → Space 𝓛.K 𝓛.Q.P) (A : _), (∀ k, (G k).IsConst ∧ Disjoint (T ∪ (X k).sites) (G k).sites) ∧
        𝓛.Link (X true * G true) (X false * G false) A H η ∧
        ∀ Z ∈ t, ∀ b M, Degrees S j b Z → (∀ i, b i ≤ H) → 𝓛.Holds u (p.1 * Z) M → M.sites ⊆ T →
          (∀ k, (M * X k).toSample₂.BalancedAt 𝓛.Q.w H ζ ((a 0 + b 0) * (a 1 + b 1) * p.2)) →
          let N k := M * (X k * G k)
          ∃ R, On (N true).sites R ∧ (∀ v ∈ 𝓛.means, v.share (fun z => M.kernel z ⊔ A z) R ≤ η * (N true).rank) ∧
            ∀ k, (N k).Fills (N !k) R H (η * H ^ 3 * p.2)

structure IsBaseOn (u : MainLog) (σ ζ : ℝ) (s : Multiset Member) (p : Sys (Fun E) × ℝ) (M : Space 𝓛.K 𝓛.Q.P) : Prop extends 𝓛.Holds u p.1 M where
  balanced {n : ℕ} : 0 < n → n * σ ≤ 1 → (M.toSample₂ * 𝓛.plain u (n • s)).BalancedAt 𝓛.Q.w σ ζ ((n * σ) ^ 2 * p.2)

def Tests (u : MainLog) (t : Finset (Sys (Fun E))) (v : Weight 𝓛.Q.P) (m : 𝓛.Q.P → ℝ) (e : ℝ) : Prop :=
  v = 𝓛.γ ∧ (∃ θ, m = fun _ => θ) ∧ 0 ≤ e ∨ v = 𝓛.Q.w ∧ ∃ Z ∈ t, ∃ D, 𝓛.Holds u Z D ∧ D.HasExponent v m e

def _root_.RankTwoForms.Heights.Space.Descends {K : Lin} [Tensor K] [ValuedField K] {P : Type} (N M : Space K P) (Γ : K.Sub Unit) (v : Weight P) (m : P → ℝ)
    (J' : K.Mod Unit) (e c : ℝ) : Prop := ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ J ≤ N.lat, Lies N.sites J ∧ (∀ I ≤ N.lat, Lies N.sites I → I * M.lat ≤ J' → I ≤ J) ∧
  τ * N.share v m J ≤ (N * M).share v m J' + e ∧ len (N.lat * lat Γ ⊓ J') (J * lat Γ) ≤ rk Γ * (τ * len N.lat J + c * N.rank)

def HasSpectators : Prop := ∀ H > 0, ∀ ε > 0, ∀ᶠ σ in 𝓝[>] 0, ∀ᶠ ζ in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0, ∀ (s s') (t : Finset _),
  Plain ζ δ (fun _ => σ) s → Plain ζ δ (fun _ => σ) s' → (∀ Z ∈ t, Degrees S j (fun _ => H) Z) →
  ∀ᶠ p in bases S j ζ, ∀ᶠ p' in bases S j ζ, 𝓛.Likely ε fun u => ∀ M M', 𝓛.IsBaseOn u σ ζ s p M → 𝓛.IsBaseOn u σ ζ s' p' M' →
    ∀ T : Set Site, T.Countable → M.sites ⊆ T → Disjoint T M'.sites → ∀ (α : Type) [Finite α] (X : α → _) (J' : α → _),
      (∀ k, (∃ Z ∈ t, 𝓛.Holds u Z (X k)) ∧ (X k).sites ⊆ T \ M.sites) →
      (∀ k, J' k ∈ Icc (twist H (X k * M * M').lat) (X k * M * M').lat ∧ Lies (X k * M * M').sites (J' k)) →
      ∃ Γ ≤ M'.source, On Tᶜ Γ ∧ p.2 * rk Γ = p'.2 * M'.rank ∧
        ∀ k v m e, 𝓛.Tests u t v m e → (∀ z, m z ∈ Icc 0 H) → (X k * M).Descends M' Γ v m (J' k) (3 * e + ε) (ε * p.2)

end Legs
end RankTwoForms.Heights
