import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.Cells
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Archimedean
import Gln.Reciprocity.FontaineMazur.Character.Defs

noncomputable section

open Real Filter MeasureTheory NumberField FontaineMazurTheory.Fine FontaineMazurTheory.Boxes FontaineMazurTheory.Local.Lattice
open FontaineMazurTheory.Character (IsGoodFrobenius)

namespace FontaineMazurTheory.Local.Infinity.Poles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] (V : Rep T B ι) (bad : Finset ℕ)

variable (T) in
structure IsBoundedBelowRealPlaces (𝒱 : Set T.Place) : Prop where
  measurable : MeasurableSet 𝒱
  pos : 0 < volume.real 𝒱
  real : ∃ m > 0, ∀ v ∈ 𝒱, T.IsRealPlace v ∧ m ≤ T.archMass v

structure IsTwist : Prop where
  complex : ∀ c ∈ V.sub, ∀ e : Ω →+* ℂ, ¬ComplexEmbedding.IsConj e c
  bad_subset : T.bad ⊆ bad
  ramified : ∀ n, Primes.ramified (V.level n).Fixed ⊆ bad
  discr : ∃ d : ℝ, ∀ n : ℕ, logRootDiscr (V.level n).Fixed ≤ d * (n + 1)
  cyclotomic : ∃ χ : Gal(Ω/ℚ) →* B.Adic, (∀ n, ∀ g ∈ V.level n, B.gen ^ n ∣ χ g - 1) ∧
    ∀ p φ, IsGoodFrobenius bad p φ → χ φ = p
  traces : ∃ C : ℝ, ∀ p φ (i : ℕ), IsGoodFrobenius bad p φ → φ ^ i ∈ V.sub → ∃ a : 𝓞 B.E,
    (V.adic (φ ^ i)).trace * p ^ i = algebraMap _ _ a ∧ ‖B.emb a‖ ≤ C * exp ((V.β + 1) * (i * log p))

def HasPole : Prop := ∃ (p : ℕ) (φ : Gal(Ω/ℚ)) (f : ℕ), IsGoodFrobenius bad p φ ∧ φ ^ f ∈ V.sub ∧ ¬IsIntegral ℤ (V.adic (φ ^ f))

def HasDenominator (γ : Gal(Ω/ℚ)) (ν : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ b : 𝓞 B.E, (V.adic γ).trace * d = algebraMap _ _ b → exp ν ≤ d

def reduced (n : ℕ) (γ : Gal(Ω/ℚ)) : Matrix ι ι (Res B n) := (V.adic γ).map (Ideal.Quotient.mk _)

def hyperplane (n seed R : ℕ) (r : ℝ) (v : T.Place) : Set (Matrix ι ι (Res B n) × Ball seed) :=
  {z | ∃ a b : 𝓞 B.E, (V.adic (T.gal (T.sheet v))).trace * T.prime v = algebraMap _ _ a ∧
    (reduced V n (T.gal (T.sheet v)) * z.1).trace = residue B n b ∧
    ‖B.emb b - (R * z.2.val / T.prime v : ℝ) • B.emb a‖ ≤ exp r}

structure IsNear {W : Type} [Fintype W] (C : Probe T.toSites W) (u t e : ℝ) : Prop where
  two_mul_le : 2 * e ≤ t
  total : exp (u + t - e) ≤ totalSize C.depth
  place : ∀ k v, C.fn k v ≠ 0 → (T.prime v).Prime ∧ T.prime v ∉ bad ∧ T.gal (T.sheet v) ∈ V.sub ∧
    |log (T.prime v) - t| ≤ e ∧ C.fn k v ≤ exp (u + e)

structure LargeKernel [Registers G] (δ : Λ) (A : ℝ) where
  (n seed R level : ℕ → ℕ)
  (u radius : ℕ → ℝ)
  top : Tendsto n atTop atTop
  le_radius : ∀ i, A * (n i + 1) ≤ radius i
  le_level : ∀ i, A * radius i ≤ level i
  bounded : ∃ c : ℕ, ∀ i, seed i ≤ c * n i ∧ level i ≤ c * n i
  small : ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, log (log (R i)) ≤ ε * n i
  Sample : ℕ → Type
  [finite : ∀ i, Finite (Sample i)]
  [nonempty : ∀ i, Nonempty (Sample i)]
  (test box : ∀ i, G.points.Point (Sample i))
  large : ∀ i, Fintype.card (ι × ι) * ∑ _ : InfinitePlace B.E, 2 * radius i + n i * log 2 / 4 ≤
    (G.pairingAt (exp (u i + n i * log 2 / 2) • δ)).pair (test i) (box i)
  le : ∀ {I : Type} {S : Scale I} (p : I → ℕ), (S.Bounded fun i => n (p i)) → (S.Small fun i => log (log (R (p i)))) →
    ∀ {W : I → Type} [∀ i, Fintype (W i)] {C : ∀ i, Probe T.toSites (W i)} {e : I → ℝ}, S.Small e →
    (∀ i, IsNear V bad (C i) (u (p i)) (n (p i) * log 2) (e i)) →
    ∀ {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Finite (M i)] [S.Moderate M]
      (f : ∀ i, Matrix ι ι (Res B (level (p i))) × Ball (seed (p i)) →+ M i) {z : ∀ i, W i → G.points.Point (M i)} {L : ∀ i, W i → Set (M i)},
    (S.comap Sigma.fst).Represents (P := fun _ => G.points) (fun j : Σ i, W i => z j.1 j.2) (fun j => L j.1 j.2) →
    (S.comap Sigma.fst).Maps (fun j : Σ i, {x : W i × T.Place // (C i).fn x.1 x.2 ≠ 0} => f j.1)
      (fun j => hyperplane V _ _ (R (p j.1)) (radius (p j.1)) j.2.1.2) (fun j => L j.1 j.2.1.1) →
    ∀ {s : ℕ}, 0 < s → (S.IsCrudeSubgroup₂ (P := fun _ => G.points) fun i => bary (C i).apart fun k => datum G.points s false (z i k)) →
    ∀ {β : I → G.points.Pairing} [∀ i, (β i).IsLocal] (E : Elements S (P := fun _ => G.points) β),
    (E.value fun i => (β i).pair (test (p i)) (box (p i))) ≤
      E.dim ((E.group fun i => bary (C i).apart fun k => datum G.points s false (z i k)).comap (E.map fun i => (f i).comp (.inl _ _)))

attribute [instance] LargeKernel.finite LargeKernel.nonempty

end FontaineMazurTheory.Local.Infinity.Poles
