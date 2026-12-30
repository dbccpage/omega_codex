import Gln.GaussianModel.RankTwo.Lift.TwistedBlockConstruction

noncomputable section

namespace RankTwoForms.Lift.Kit.Data

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝒦 : Kit.Data K P) (Θ e : ℝ) (ν : Numbers)

structure Divisor (M : Amb K P) (S : Set Site) (g : K.Mod Unit) : Prop where
  plain : 𝒦.Plain M
  countable : S.Countable
  subset : M.sites ⊆ S
  lies : Lies S g
  le : g ≤ M.source
  rank : rk (span g) = M.rank
  points : 𝒦.H ≤ M.share 𝒦.w 𝒦.H g + 𝒦.H ^ 9 * 𝒦.η
  gauss : 2 * Θ ≤ M.share 𝒦.γ (2 * Θ) g + e

structure Roomy : Prop extends ν.Ordered where
  e_mem : e ∈ Set.Icc 0 1
  le_d : ν.Θ ^ 30 ≤ e ^ 2 * ν.d
  le_A : ν.n ^ 2 ≤ ν.A
  le_H : 4 * ν.A ≤ 𝒦.H
  η_le : 𝒦.η * 𝒦.H ^ 30 ≤ 1
  mass (i) : ν.Θ⁻¹ ≤ (𝒦.page i).mass

variable {𝒦 ν} in
structure Pair.Matched (p : 𝒦.Pair ν) : Prop where
  divisor (i) : 𝒦.Divisor ν.Θ e ((p.u i).amb * p.G.Q) ((p.u i).S ∪ p.G.Q.sites ∪ (p.u i).T) (p.u i).g
  near {N} (i) : 𝒦.Late N → 1 < N.gen → N.tot + N.count ≤ 𝒦.H / 2 → Disjoint p.sites N.sites →
    𝒦.length (p.amb N) (p.multiples N !i) (p.multiples N i ⊔ 𝒦.jet (p.amb N) (2 * ν.Θ)) ≤
      3 * ν.Θ ^ 2 * ν.d + 4 * ν.Θ * e * (N.tot + ν.n + ν.d)

def HasMatched : Prop := ∀ {e ν}, 𝒦.Roomy e ν → ∀ p : 𝒦.Pair ν, p.Matched e

def HasDivision : Prop := ∀ {Θ e σ ζ : ℝ} {N M S g Z I} (i), 𝒦.Divisor Θ e M S g → 2 ≤ Θ → 𝒦.η * 𝒦.H ^ 30 ≤ 1 → 𝒦.Late N → M.gen < N.gen →
  Disjoint N.sites S → (∀ j, 4 * Θ ≤ N.deg j) → (N * M).tot + (N * M).count ≤ 𝒦.H / 2 → 0 ≤ σ → 0 ≤ ζ → σ + ζ ≤ Θ →
  Z ≤ (N * M).source → I ≤ (N * M).source → twist σ Z ≤ N.source * g ⊔ I →
  𝒦.length (N * M) Z (N.source * g ⊔ 𝒦.zero (N * M) ζ) ≤ 4 * Θ * e * N.tot + 2 * Θ ^ 2 * M.tot + 99 * Θ ^ 3 +
    𝒦.H ^ 9 * ((N * M).share (𝒦.page i) (σ + ζ) I + (N * M).share (𝒦.page !i) ζ Z)

end RankTwoForms.Lift.Kit.Data
