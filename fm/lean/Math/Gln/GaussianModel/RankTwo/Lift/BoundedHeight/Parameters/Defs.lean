import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Defs

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights Set

abbrev Kit.Data.withError {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝒦 : Kit.Data K P) (η : ℝ) : Kit.Data K P := { 𝒦 with η := η }

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)

structure Budget where
  (H η ζ μ M : ℝ)
  Good : MainLog → Kit 𝓛.K 𝓛.Q.P → Prop
  large : 99 ≤ H
  le_μ : H ≤ μ
  ζ_pos : 0 < ζ
  ζ_le : μ ^ 20 * ζ ≤ η
  η_le : η ≤ 1
  le_M : 1 ≤ ζ * M
  sections : ∃ C ≤ M, 𝓛.Sections C
  parametersEq {u 𝒦} : Good u 𝒦 → 𝒦.w = 𝓛.Q.w ∧ 𝒦.γ = 𝓛.γ ∧ 𝒦.H = H ∧ 𝒦.η = ζ
  rank : ∃ ρ > 0, ∀ u 𝒦 N, Good u 𝒦 → 𝒦.Basic N → N.tot ≤ H → ρ ≤ N.rank

variable {𝓛} in
structure Budget.Relations (b : Budget 𝓛) (F : Form 𝓛) (κ : ℝ) (R : E.Sub Unit) : Prop where
  pos : 0 < κ
  sized : 𝓛.Sized 1 (b.M * F.rank) (Fun.const E F.N ⊓ F.A)
  le : R ≤ F.N
  on_sites : On F.sites R
  costs : 𝓛.BothSizesLeCost (b.M * (κ * F.rank)) R
  corank : exc F.N R ≤ b.M * (κ * F.rank)
  share : exc (Fun.const E R) F.A ≤ b.ζ * F.rank
  len_le {u 𝒦 θ X} : b.Good u 𝒦 → θ ∈ Icc 1 b.H → X ≤ F.L →
    len X (twist θ F.L ⊔ sub (𝓛.emb u R)) ≤ b.μ * (κ * F.rank) * ((F.amb u).share 𝓛.Q.w θ X + b.ζ)

inductive Made {α : Type*} [Mul α] (H : ℝ) (base : ℕ → α) (rod : Bool → ℝ → α) : (g n : ℕ) → α → Prop
  | rod {i a} : a ∈ Icc 0 H → Made H base rod 0 1 (rod i a)
  | late {g a b} : g ∈ Icc 1 9 → a ∈ Icc 0 H → b ∈ Icc 0 H → Made H base rod g 3 (base g * rod true a * rod false b)
  | mul {g g' n n' X Y} : Made H base rod g n X → Made H base rod g' n' Y → g' < g → Made H base rod g (n + n') (X * Y)

structure BoundedHeightData extends Budget 𝓛 where
  base : ℕ → Sys (Fun E)
  κ : ℕ → ℝ
  rod : Bool → ℝ → Sys (Fun E)
  σ : Bool → 𝓛.Section
  over_base {g} : g ∈ Icc 1 9 → (base g).Over (𝓛.neutral.image (Fun.const E)) (surface S j).field
  over_oneDirectional (i a) : (rod i a).Over (𝓛.neutral.image (Fun.const E)) (surface S j).field
  field (i) : (surface S j).field (σ i).A
  unit {u 𝒦 g} : Good u 𝒦 → g ∈ Icc 1 9 → κ g ≤ H * 𝒦.unit g
  basic_base {u 𝒦 g} {N : Space 𝓛.K 𝓛.Q.P} : Good u 𝒦 → g ∈ Icc 1 9 → N.Valid → 𝓛.Reduces u (base g) N.toSample₂ → 𝒦.Basic (factor N 0 g)
  basic_oneDirectional {u 𝒦 i a} {N : Space 𝓛.K 𝓛.Q.P} : Good u 𝒦 → a ∈ Icc 0 H → N.Valid → 𝓛.Reduces u (rod i a) N.toSample₂ → 𝒦.Basic (factor N (Pi.single i a) 0)
  separates {u 𝒦} (i) : Good u 𝒦 → ∃ U θ, H ≤ θ ∧ (∀ z, 𝒦.side z = i ↔ 𝓛.Q.plane z ∈ U) ∧ (σ i).Separates 𝓛.toHuge u U θ (η / 2) ζ
  relations {g n X} {F : Form 𝓛} : Made H base rod g n X → 0 < g → n ≤ 26 → F.Valid → (F.sys = X ∨ ∃ i, F.sys = X * (σ i).sys) →
    ∃ R, toBudget.Relations F (κ g) R

def HasUniformConstruction : Prop := ∃ C : ℕ, ∀ (𝒮 : BoundedHeightData 𝓛) (ν : Numbers), ν.Ordered → 99 * ν.A ≤ 𝒮.H → ∀ U : Set Site, U.Countable →
  ∃ (F : Form 𝓛) (c : Cheap 𝓛) (P : Set Site), Disjoint U (F.sites ∪ P) ∧ F.Valid ∧ c.Fits F P (𝒮.M ^ C) ∧ c.N ⊓ c.Z = ⊥ ∧
    Made 𝒮.H 𝒮.base 𝒮.rod 2 11 F.sys ∧ 𝓛.Likely (99 / 𝒮.M) fun u => ∀ 𝒦, 𝒮.Good u 𝒦 →
    (𝒦.Late (F.amb u) ∧ F.gen = 2 ∧ (F.amb u).tot + F.count ≤ 𝒮.H / 4) ∧
      ∃ r : (𝒦.withError 𝒮.η).TwistedBlockData ν, r.amb = F.amb u ∧ r.second.S ∪ r.T = F.sites ∪ P ∧ r.Γ = c.at u

end RankTwoForms.Lift
