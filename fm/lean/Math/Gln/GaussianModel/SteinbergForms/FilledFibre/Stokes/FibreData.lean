import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.FrameValues

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} [m.AtLeastTwo]
  {X : Region L} {K' : Lin} [Tensor K'] [ValuedField K']
open ValuedField

structure FineListLimitData.Over {V d} (P : FineListLimitData X V d) (discs : ℕ → Finset Rim) (r : ℝ≥0) (W : Walls m) (D : Divisor (m + 1)) (x : ℝ) (N : P.pow.K.Mod Unit) : Prop where
  pole : D ∈ poles W
  full : P.unit * x * D.volume ≤ rk (fib N)
  move_eq {g : Equiv.Perm Site} : (∀ s ∈ L.sites ∪ X.sites, g s = s) → move g N = N
  out (Q : ℕ × ℕ → ℕ) : ∃ S : ℕ × ℕ → L.Fun, (limitBoundedOperator P.pow fun i => P.part (discs ·) i * P.read i (S i)).lattice = N ∧
    ∀ᶠ i in P.𝒰, L.left P.scale (S i) = S i ∧ ∀ c ∈ discs i.1,
      let Y := {z ∈ region X.A W (Q i) | ‖z.base - c.centre‖₊ ≤ r}
      (S i).IsSection Y (Q i) ∧ (S i).IsBoundedByPow univ Y fun z => pw (low z D - x / (discs i.1).card * (Potential.lg (c.size z.base) + c.depth))

variable (X) in
structure Region.Restriction (Y : Fibre (m + 1) K') where
  res : X.B → Y.Pt → Bop K'
  res_one : res 1 =ᶠ[Y.large] 1
  res_add (a b) : res (a + b) =ᶠ[Y.large] res a + res b
  res_mul (a b) : res (a * b) =ᶠ[Y.large] res a * res b
  res_power (t) : res (X.ring.pw t) =ᶠ[Y.large] fun _ => (Bop.power K' t).1
  res_mem {D a} : Divisor.Primitive D → a ∈ X.ring.sec D → Y.Integral D (res a)
  off_res (a) : Off Y.sites (res a)

abbrev Region.annulus {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre (m + 1) (K i)} (ρ : ∀ i, X.Restriction (Y i)) : Annulus Y :=
  ⟨X.ring, fun i => (ρ i).res, fun i => (ρ i).res_one, fun i => (ρ i).res_add, fun i => (ρ i).res_mul, fun i => (ρ i).res_power, fun i => (ρ i).res_mem, fun i => (ρ i).off_res⟩

def Region.Restriction.Alike {Y : Fibre (m + 1) K'} (ρ : X.Restriction Y) (𝒴 : ℕ → Filter (Roots ℂ_[ℓ])) : Prop :=
  ∀ ε > (0 : ℝ), ∃ E : ℝ, ∀ (a : X.ring.Matrix) (W : Walls m) [Fence W] (w t t' : ℝ), ∀ r > 0, ∀ B : Set (Pt (m + 1)), Interior X.A ∅ B →
    (∀ D ∈ a.divisors, D.Ample ∧ ∀ k, D.deg k < w) → 0 ≤ t → t < t' →
    ∃ (good : ℕ → Set (Roots ℂ_[ℓ])) (M : ℕ → ℕ), (∀ k, good k ∈ 𝒴 k) ∧ ∀ {V d} (discs : ℕ → Finset Rim) (P : FineListLimitData X V d), P.set ⊆ B →
      (∀ k, d k = Sum.elim (fun _ => w) fun _ => w / (discs k).card) →
        (∀ᶠ k in X.𝒦, discs k ⊆ V k ∧ M k ≤ (discs k).card ∧ ∀ c ∈ discs k, c.centre ∈ good k ∧ 2 * (discs k).card ≤ c.depth) →
          ∀ x ∈ Ioo 0 w, E * t' ≤ x → ∀ R : Divisor (m + 1) → _, (∀ D ∈ a.divisors, P.Over discs r W D x (R D)) →
            ∀ v : X.B →+* Bop P.pow.K, (∀ b, v (X.incl b) = P.values b) → (∀ p ∈ X.units ∅, (P.values p).lattice = ball 0) →
              let ours t := rk (lead t (a.image v R)) / (P.unit * x)
              let theirs t := rk (lead t ((Y.matrix a.source a.target (a.entry.map ρ.res)).act (ball 0))) / Y.unit
              ours t ≤ theirs t' + ε * a.size ∧ theirs t ≤ ours t' + ε * a.size

end SteinbergForms.Filling.Stokes
