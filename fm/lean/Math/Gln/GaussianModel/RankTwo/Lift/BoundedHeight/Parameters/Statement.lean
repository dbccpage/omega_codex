import Gln.GaussianModel.RankTwo.Lift.SmallCubes
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Parameters.Defs

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Heights MeasureTheory Set

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

def rodIndexOfDegree (ℓ : ℝ) (v : MainLog) (i : Bool) (a : ℝ) : ℕ := ⌈(a + 4 * ℓ) / (stretch v i * ℓ ^ 2)⌉₊

structure BoundedHeightData.IsAt (𝒮 : BoundedHeightData 𝓛) (H η ℓ r : ℝ) (m n : ℕ) (O : ℕ → Sys (Fun E) × ℝ) (v : MainLog) : Prop where
  H_eq : 𝒮.H = H
  ζ_eq : 𝒮.ζ = η
  κ_eq (g) : 𝒮.κ g = (O g).2
  base_eq (g) : 𝒮.base g = (O g).1 * prod S j (Lift.rod (ℓ ^ 2 / m) r n true 1)
  oneDirectional_eq (i a) : 𝒮.rod i a = (O 0).1 * prod S j (Lift.rod (ℓ ^ 2 / m) r n i (rodIndexOfDegree ℓ v i a * m + 1))
  size {g c X} : Made H 𝒮.base 𝒮.rod g c X → c ≤ 26 → (∀ i, 𝓛.HasSize i 𝒮.M X) ∧ Degrees S j (fun _ => H ^ 2) X
  form {g c X} : Made H 𝒮.base 𝒮.rod g c X → c ≤ 26 → ∃ (t : Multiset ℕ) (k k' : ℕ), (∀ i ∈ t, i < g) ∧ t.card < c ∧ 0 < k ∧ 0 < k' ∧
    (k + k') * (ℓ ^ 2 / m) ≤ H ^ 2 ∧ X = (O g).1 * ((t.map fun i => (O i).1).prod * prod S j (blocks (ℓ ^ 2 / m / n) r (k * n) (k' * n)))

variable (𝓛) in
def HasTwisted : Prop := ∃ C₀ : ℕ, ∀ d : ℕ, ∀ ⦃V ε G⦄, MeasurableSet V → 0 < ε → volume.real V ∈ Ioo (9 * ε) (1 - 9 * ε) → 𝓛.Seeded V ε G →
  ∃ C : ℕ, ∀ᶠ Θ : ℝ in atTop, ∃ (ν : Numbers) (H η ℓ r w : ℝ) (m : ℕ) (G' : Set MainLog),
    (ν.Θ = Θ ∧ ν.Ordered ∧ 99 * ν.A ≤ H ∧ η * H ^ d ≤ 1 ∧ ℓ ∈ Ioc 0 η ∧ w * H ^ 2 ≤ ℓ ∧ 1 ≤ w * Θ ^ C ∧ (m : ℝ) ∈ Icc ℓ⁻¹ (Θ ^ C) ∧
      r ∈ Icc ((m : ℝ) ^ d) (Θ ^ C)) ∧ 𝓛.Likely Θ⁻¹ (fun u => u ∈ G → u ∈ G') ∧
    ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ n in atTop, ∀ᶠ O in iteratedUpdateFilter (𝓛.late y z z) 10, ∀ v ∈ legBox 𝓛.lo 𝓛.hi,
      ∃ 𝒮 : BoundedHeightData 𝓛, (𝒮.IsAt H η ℓ r m n O v ∧ 𝒮.η * H ^ d ≤ 1 ∧ 𝒮.M ∈ Icc (Θ / third w) (Θ ^ C)) ∧ ∀ T : Set Site, T.Countable →
        ∃ (F : Form 𝓛) (c : Cheap 𝓛) (P : Set Site), Disjoint T (F.sites ∪ P) ∧ F.Valid ∧ c.Fits F P (Θ ^ C) ∧ c.N ⊓ c.Z = ⊥ ∧ Made H 𝒮.base 𝒮.rod 2 11 F.sys ∧
          𝓛.Likely (third w / Θ) fun u => |u.1 - v.1| ≤ w → u ∈ G' → ∃ (U : _) (𝒦 : Kit 𝓛.K 𝓛.Q.P), MeasurableSet U ∧ volume.real (symmDiff U V) ≤ 9 * ε ∧
            𝒮.Good u 𝒦 ∧ IsBoundedDegreeFamily 𝓛 H η ℓ r m n O u U 𝒦.toData ∧ (∀ i, Θ⁻¹ ≤ (𝒦.page i).mass) ∧ 𝒦.Late (F.amb u) ∧ F.gen = 2 ∧
            (F.amb u).tot + F.count ≤ H / 4 ∧ 𝒦.Twisted ν C₀ (F.amb u) (F.sites ∪ P) (c.at u)

end RankTwoForms.Lift
