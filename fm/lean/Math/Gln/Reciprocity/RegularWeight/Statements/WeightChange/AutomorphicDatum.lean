import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EulerLengths
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace ChangeOfWeight

def GalPtY {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} (D : FramedDeformation.GlobalLiftingData l E m) (U : Ultrafilter ℕ) {q k : ℕ}
    (ex : Fin k → ℕ) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q) (Dn : ℕ → Set G) (ε : ℝ) (η : Fin q → Fin k → Ql l)
    (x : (ℕ → G) → Ql l) (th : (ℕ → G) → ℕ → Ql l) (y : PolarisedDeformation.Pt D.R₀) : Prop :=
  ∃ (E' : Cf l) (hE : E ≤ E'), FiniteDimensional ℚ_[l] E' ∧ y ∈ PolarisedDeformation.V D.R₀ D.J ∧ ∀ K : ℕ,
    ∃ (r : ℕ → G → FramedDeformation.BlockMatrix₃ m (FramedDeformation.Trc E' K)) (η' : Fin q → Fin k → FramedDeformation.Trc E' K), (∀ i b, FramedDeformation.HasRepresentativeNear 0 (η' i b) (η i b)) ∧
      (∀ᶠ n in (U : Filter ℕ),
        FramedDeformation.IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => Ideal.Quotient.mk _ ⟨D.a g, hE (D.a g).2.1, (D.a g).2.2⟩) (r n) ∧
        Sm (Gal D.F) (r n) ∧ FramedDeformation.UnrO D.F D.T (Q n).P (r n) ∧ FramedDeformation.TaylorWilesRelation D.pol ex (Q n) (r n) η' ∧
        (∀ g ∈ Gal D.F, ∀ i j, FramedDeformation.HasRepresentativeNear ε (r n g i j) (D.R' g i j)) ∧
        ∀ v, ∀ g ∈ FramedDeformation.dgp D.F D.T D.c v, ∀ i j, FramedDeformation.HasRepresentativeNear 0 (r n g i j) (y (D.ρ v g i j))) ∧
      ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n) →
        ∀ᶠ n in (U : Filter ℕ), FramedDeformation.HasRepresentativeNear 0 (r n (γ n)).toBlocks₁₁.trace (x γ) ∧
          ∀ i, FramedDeformation.HasRepresentativeNear 0 ((r n (γ n)).toBlocks₁₁.charpoly.coeff i) (th γ i)

structure AutDat {l : ℕ} [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : FramedDeformation.GlobalLiftingData l E m) (U : Ultrafilter ℕ)
    (ex : Fin k → ℕ) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q) (Dn : ℕ → Set G) (A Δ Tp : Type) [CommRing A] [IsLocalRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp]
    (Wt : Type) (Vμ : Wt → ProfiniteCoefficientModule A Δ) (J : Wt → Ideal D.R₀.R)
    (Ref : Wt → PolarisedDeformation.Pt D.R₀ → (Tp → Ql l) → Prop) (x₀ : (ℕ → G) → Ql l) : Type 2 where
  𝔇 : PatchedFunctor A Δ Tp U
  t : Tp
  u : A
  𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule A Δ)
  η : Fin q → Fin k → A
  X : (ℕ → G) → 𝔇.Tr l
  g : 𝔇.Tr l
  Th : (ℕ → G) → ℕ → 𝔇.Tr l
  rk : ℕ
  gA : Fin rk → A
  hgen : ∀ (e : ℕ) (x : A), ∃ p ∈ Algebra.adjoin (OE E) (Set.range (fun ib : Fin q × Fin k => η ib.1 ib.2) ∪ Set.range gA),
    x - p ∈ IsLocalRing.maximalIdeal A ^ e
  anchor : ∀ (M : ProfiniteCoefficientModule A Δ) j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr l]
    LocalizedModule (Submonoid.powers ((l : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j))
  𝒦₀ : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule A Δ)
  anchor₀ : ∀ (M : ProfiniteCoefficientModule A Δ) j, Nonempty (𝒦₀.K j M ≃ₗ[𝔇.Tr l]
    LocalizedModule (Submonoid.powers ((l : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 M j))
  hTh : ∀ γ i, ∃ f : ∀ n, 𝔇.H n, (∀ n, f n ∈ 𝔇.H0 n) ∧ Th γ i = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) f
  rad : ℝ → ℝ
  rad_pos : ∀ ε > (0 : ℝ), 0 < rad ε
  th₀ : (ℕ → G) → ℕ → Ql l
  dlP : Wt → MvPolynomial Tp (OE E)
  Ig : Type
  gW : Ig → Wt → 𝔇.Tr l
  dL : ℕ
  cc : Fin dL → Fin dL
  γg : Ig → Fin dL → ℕ → G
  γg_mem : ∀ i c n, γg i c n ∈ Dn n
  qL : Ig → Ql l
  𝓔 : Wt → Finset ℤ
  𝓔_pure : ∀ μ, (m : ℤ) - 1 ∉ 𝓔 μ
  gnz : ∀ (i : Ig) (μ : Wt) (z : 𝔇.Tr l →+* Ql l) (α : Fin dL → Fin m → Ql l),
    (∃ (M : ProfiniteCoefficientModule A Δ) (j : ℕ), ∀ f : 𝔇.Tr l, (∀ v : 𝒦₀.K j M, f • v = 0) → z f = 0) →
    (∀ o : OE E, z (𝔇.alg l (algebraMap (OE E) A o)) = o) →
    (∀ c (e : ℕ), e ≤ m → z (Th (γg i c) e) = (∏ s, (Polynomial.X - Polynomial.C (α c s))).coeff e) →
    qL i ≠ 0 → (∀ e, 1 ≤ e → e ≤ 2 * m → qL i ^ e ≠ 1) → (∀ c s, α c s ≠ 0) →
    (∀ c s s', α c s ≠ qL i * α c s') → (∀ c s s', ∀ e ∈ 𝓔 μ, α c s * α (cc c) s' ≠ qL i ^ e) → z (gW i μ) ≠ 0
  galR₀ : ∀ ε > (0 : ℝ), ε < 1 → ∀ (μ : Wt) (z : 𝔇.Tr l →+* Ql l),
    (∃ j, ∀ f : 𝔇.Tr l, (∀ v : 𝒦₀.K j (Vμ μ), f • v = 0) → z f = 0) → (∃ i, z (gW i μ) ≠ 0) →
    MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) (fun s => z (𝔇.utT l s)) (dlP μ) ≠ 0 →
    (∀ o : OE E, z (𝔇.alg l (algebraMap (OE E) A o)) = o) →
    (∀ i b, ‖z (𝔇.alg l (η i b))‖ ≤ rad ε) →
    (∀ γ, (∀ n, γ n ∈ Dn n) → ∀ e, ‖z (Th γ e) - th₀ γ e‖ ≤ rad ε) →
    ∃ y : PolarisedDeformation.Pt D.R₀, GalPtY { D with J := J μ } U ex Q Dn ε (fun i b => z (𝔇.alg l (η i b)))
      (fun γ => z (X γ)) (fun γ i => z (Th γ i)) y

end ChangeOfWeight
