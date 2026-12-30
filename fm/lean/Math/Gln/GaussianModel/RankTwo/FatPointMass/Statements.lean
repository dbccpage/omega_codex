import Gln.GaussianModel.RankTwo.FatPointMass.Defs
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Products.Defs

noncomputable section
namespace RankTwoForms.Mass
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω)

structure IsCoarse (K b : ℝ) (s : Multiset Member) (A : Ω.Sub Unit) : Prop where
  eq : sys ⊤ A = S.prod s
  card : s.card ≤ K
  size : ∀ m ∈ s, Lattices.size m.g ≤ K
  scale : ∀ m ∈ s, ∀ i, b ≤ K * m.scale i

def IsIdeal (K : ℝ) (n : ℕ) (s : Multiset Member) (I B : Ω.Sub Unit) : Prop := ∃ (E E' A A' U T : _) (g : ℕ → _) (r : ℕ),
  IsCoarse S K 1 E A ∧ IsCoarse S K n E' A' ∧ n ≤ K * r ∧ Copies U T g ∧ On T A ∧ On U A' ∧
    n • E + E' = s ∧ atLeast (range n) (fun i => perm (g i) A) r ⊔ A' = I ∧ (range n).sup (fun i => perm (g i) A) ⊔ A' = B

def HasTower : Prop := ∀ j : ℕ, ∀ᶠ K : ℝ in atTop, ∀ (s : Multiset Member) (D t ν : ℝ), 0 < D → Member.degree s 1 ≤ D → t ∈ Set.Icc 1 (K ^ j) → 0 < ν →
  ∃ N : Multiset Member, N.card ≤ K ∧ (∀ m ∈ N, m.g = 1 ∧ m.scale 0 = D ∧ m.scale 1 ∈ Set.Icc (D / K) (D * t)) ∧
    (S.prod s).hull S.const ν / ν ≤ (S.prod (s + N)).hull S.const (ν * t / K) / (ν * t / K) + 1 / 10

def HasDrop : Prop := ∃ C : ℕ, ∀ j : ℕ, ∀ᶠ K : ℕ in atTop, ∀ (k : Lin) [Tensor k] [Complete k] (T : Surf k) (z : SitedFieldEmbedding Ω k),
  S.surf.IsChange T (z.comp S.const.incl) → ∀ (n : ℕ) (x s I B) (ν Λ : ℝ), 0 < n → IsIdeal S K n s I B → Member.weight (x + s) ≤ K ^ j * n →
  1 ≤ ν → Λ ∈ Set.Icc ν (K ^ j * ν) → 9 / 10 * ν ≤ (S.prod (x + s)).hull S.const ν → (S.prod (x + s)).hull S.const Λ ≤ Λ / 10 →
    letI Y := sys (Fun.const k (z I)) (S.moving z B)
    Y.rank / (1 - rk B) * ((S.moving z).sysMap (S.prod x) * Y).hull T.V.const Λ + ν / K ^ (2 * j + C) ≤ (S.prod (x + s)).hull S.const Λ

def HasColength : Prop := ∃ C : ℕ, ∀ j : ℕ, ∀ᶠ K : ℕ in atTop, ∀ (k : Lin) [Tensor k] [Complete k] (T : Surf k) (z : SitedFieldEmbedding Ω k),
  S.surf.IsChange T (z.comp S.const.incl) → ∀ (u : ℕ → ℕ) (s : ℕ → _) (I B : ℕ → _), Tendsto u (hyperfilter ℕ) atTop →
  (∀ᶠ n in hyperfilter ℕ, IsIdeal S K (u n) (s n) (I n) (B n) ∧ Member.weight (s n) ≤ K ^ j * u n) →
  Tendsto (fun n => exc (Fun.const k (z (I n))) (S.moving z (B n)) / (1 - rk (B n))) (hyperfilter ℕ) (𝓝 1) →
    letI H (Λ) (I : ℕ → _) := (T.V.family.scale u).hull (fun n => (S.moving z).sysMap (S.prod {.of 2 1, .of 1 2}) ^ (K ^ j * u n) * sys (I n) (S.moving z (B n))) Λ
    (∀ Λ ≥ 0, H Λ (fun _ => ⊤) ≤ H Λ (fun n => Fun.const k (z (I n))) + K) →
    H (K ^ (2 * j + C)) (fun n => Fun.const k (z (I n))) + 1 / K ^ C ≤ H (K ^ (2 * j + C)) fun _ => ⊤

end RankTwoForms.Mass
