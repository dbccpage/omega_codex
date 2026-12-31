import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Comparison.FixedTwist

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Robustness Set
open Grand.Limit (Divisors)
open Products.Rough (HasLengths)
open Transport (IsAmple AreSmall)
open Transport.Frame (rowModuleFunctor)
open Robustness.Link (PolarisationComparisonData PolarisedCircleProduct ShiftRepresentation IsSubst)
open Robustness.Exact (plan)
open Robustness.Compare

variable {P J : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange X.self}

structure IsServed {V δ} (T : PolarisedCircleProduct 𝕋.base.flat H H') (A : PolarisationComparisonData X.line H' V δ) (φ : ℝ → J → X.line.F) (W : Bool → GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ))
    [∀ j, HasLengths (W j)] (N L M : ℕ) (σ C η ζ B ω θ κ : ℝ) : Prop where
  size : σ ≤ A.s
  modulus : ∀ θ ∈ Ioc 0 1, C * (κ * θ) ≤ A.ω θ
  ample : IsAmple (X.self.all.rich H) (T.mid A.p)
  placed : IsPlaced A L (ζ * T.L)
  existsOrderedData : ∃ (ψ O x₀ : _) (S : LatticeWithQuotients O 𝕋 W C η A.θ'), IsSubst ψ ∧ (∀ f, 𝕋.base.flat.change.hom (ψ f) = T.ψ (𝕋.base.flat.line.change.hom f)) ∧ Orders T A ψ O φ x₀ N M η ∧
    ∀ x ∈ Icc (1 / 2 : ℝ) 1, S.Γ.R.dim (x • O.k + O.k) ≤ B ∧ Values.Hall S.Γ.R (x • O.k + O.k) (θ • O.k) ω

set_option maxHeartbeats 1600000 in
variable (d) in
theorem exists_alike (n I : ℕ) : ∃ (o N L M K : ℕ) (c : ℝ), 0 < N ∧ ∀ σ > (0 : ℝ), ∀ᶠ C : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {τ ν : Type} [Fintype ν] [Nonempty ν]
    {V : τ → P × ℝ → ℝ} {chart : τ → ℕ} {v : ∀ l, ν → X.line.E (chart l)}, (∀ l, Exact.HasCorners (v l) (V l)) → ∃ (J : Type) (_ : Fintype J) (φ : τ → ℝ → J → X.line.F), Exact.AreWords v φ ∧
    (∀ l, ∀ t ∈ (plan (d + 1)).steps, ∀ j, φ l t j ∈ Robustness.Link.monomials X.line (t • V l)) ∧
    ∀ δ > 0, ∀ ε > 0, ∃ η > 0, ∃ ζ > 0, ∀ B, ∃ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ κ ≥ 0, ∀ᶠ θ' in 𝓝[>] 0,
    ∀ {ι : Type} {𝒰 : Ultrafilter ι} {H H' : ι → _} [∀ i, Fact (X.IsBig (H i).1)] [∀ i, Fact (X.line.IsBig (H' i).1)] {𝕋 : ι → Summit.Near.EvenSiteBaseChange X.self} {h : ∀ i, Deg (H i)} {p : ∀ i, Deg (H' i)}
      (s : ∀ i, SmallSlopeLinePolarisation (h i) (p i) (M + (N + 1)) ζ) (T : ∀ i, ShiftRepresentation (𝕋 i).base.flat) (am : ∀ i, IsAmple ((𝕋 i).base.flat.line.flat.all.rich (H' i)) (p i)) {D t ρ m α}
      (W : Bool → Values.Ground H 𝕋), letI R i := (s i).toCircleProduct (T i); Rays.IsMeter 𝒰 n I R (fun i => (R i).mid (p i)) p D t ρ →
      (∀ᶠ i in 𝒰, ∀ k ∈ Icc 1 K, AreSmall X.line.self (D i) ((k : ℝ)⁻¹ • p i) ∧ ∀ j, len ((W j i).obj (k • (R i).mid (p i))) ≤ m) →
      (∀ᶠ i in 𝒰, AreSmall X.line.self (D i) ((N : ℝ)⁻¹ • p i) ∧ ∃ (l : τ) (A : PolarisationComparisonData X.line (H' i) (V l) δ), (A.k = p i ∧ A.𝒵 = D i ∧ A.α = α ∧ A.θ' = θ') ∧
        (∀ χ, t i χ = A.τ (χ <| · + o • p i)) ∧ IsServed (R i) A (φ l) (fun j => ((rowModuleFunctor _ _).obj (W j i)).twist (d • (R i).mid (p i))) N L (M + (d + 1)) σ C η ζ B ω θ κ) →
      |ρ (W true) - ρ (W false)| ≤ (∑ t ∈ (plan (d + 1)).rows, |(plan (d + 1)).coef t|) * α + c * ε := by
  obtain ⟨K, c, read⟩ := exists_read d n I
  obtain ⟨o, N, L, M, pos, route⟩ := exists_complexes_on_line d K (ℓ := d + 1) (by omega) (Rays.delay d + 2 * (d + 1) + 1)
  refine ⟨o + 2, N, L, M, K, 2 * c, pos, fun σ σ0 => (route σ σ0).mono fun C main P _ X τ ν _ _ V chart v corners => ?_⟩
  obtain ⟨J, _, φ, words, mono, last⟩ := main corners
  refine ⟨J, ‹_›, φ, words, mono, fun δ δ0 ε ε0 => ?_⟩
  obtain ⟨η, ⟨η0, small⟩, η', tiny, ζ, ζ0, next⟩ := last δ δ0 ε ε0
  refine ⟨η, η0, ζ, ζ0, fun B => (next B).imp fun ω => .imp_right fun k => k.mono fun θ => .imp fun κ => .imp_right fun k => k.elim fun κ' k => k.mono fun θ' level => ?_⟩
  intro ι 𝒰 H H' _ _ 𝕋 h p s T am D t ρ m α W meter light served
  clear * - am read level meter light served η0 small tiny
  have all : ∀ᶠ i in 𝒰, ∃ Q : Bool → _, (∀ j, IsLineComplexOf ((s i).toCircleProduct (T i)) (p i) (D i) K (d + 1) (2 * η) η' ε κ' (((rowModuleFunctor _ _).obj (W j i)).twist (d • ((s i).toCircleProduct (T i)).mid (p i))) (Q j) ∧
      IsTestObjectAfterTwist (p i) (Rays.delay d + 2 * (d + 1) + 1) (Q j)) ∧
      |t i (fun a => (Q true).obj.chi (a - 2 • p i)) - t i fun a => (Q false).obj.chi (a - 2 • p i)| ≤ (∑ t ∈ (plan (d + 1)).rows, |(plan (d + 1)).coef t|) * α := served.mono fun i => by
    beta_reduce; generalize s i = s; revert s
    generalize p i = p, D i = D
    rintro s ⟨thin, l, A, ⟨rfl, rfl, rfl, width⟩, eq, size, modulus, ample, placed, ψ, O, x₀, S, sub, same, orders, hall⟩
    refine (level l A s (T i) S ⟨width, size, modulus, thin, ample⟩ sub same placed orders hall).imp fun Q => .imp_right (le_of_eq_of_le ?_)
    have key j : t i (fun a => (Q j).obj.chi (a - 2 • A.k)) = A.τ ((FormsAsCovers.Shear.tw _ _ (o • A.k)).obj (Q j)).obj.chi :=
      (eq _).trans (congrArg A.τ (funext fun a => by rw [Transport.Frame.chi_shift]; exact congrArg _ (by module)))
    rw [key, key]
  have _ i : Nonempty ((𝕋 i).base.flat.line.flat.Cx (H' i)) := ⟨(Summit.Free.sheaf _ one_pos _).cx⟩
  obtain ⟨Q, all⟩ := Filter.skolem (α := fun i => Bool → (𝕋 i).base.flat.line.flat.Cx (H' i)) |>.1 all
  have near j := read am (M := W j) (Q := (Q · j)) meter (η := 2 * η) ⟨by positivity, by linarith only [small]⟩ tiny (all.mono fun _ k => (k.1 j).2)
    ((all.and light).mono fun i k => ⟨(k.1.1 j).1, fun n l => (k.2 n l).imp_right (· j)⟩)
  obtain ⟨i, ⟨-, k⟩, a, b⟩ := (all.and ((near true).and (near false))).exists
  rw [abs_le] at k a b ⊢
  constructor <;> linarith only [k.1, k.2, a.1, a.2, b.1, b.2]

end FormsAsCovers.Summit.Prime.StrongRankDescent
