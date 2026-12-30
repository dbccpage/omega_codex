import Gln.GaussianModel.Foundations.Motives.PolynomialValues.VanishingDepth
import Gln.GaussianModel.Foundations.Motives.Averages.Defs
import Gln.GaussianModel.Foundations.Slopes.SubquotientSlopes

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Galois
open Integers (PrimePlace placesOver locDist Acts)
open Rules (IsOpenProfile mass comass)
open scoped ENNReal
variable {L : Lin} [World L]

structure Trimmed (H : ℝ) (X : L.Sub Unit) : Prop where
  bdl : Bdl X
  le {Y} : Bdl Y → Y ≤ X → ht X - ht Y ≤ H * (rk X - rk Y)

def trim (H : ℝ) (X : L.Sub Unit) : L.Sub Unit := step ⊥ X (-H)

section
variable {X Y : L.Sub Unit} {H H' : ℝ}

theorem Trimmed.mono (h : Trimmed H X) (l : H ≤ H') : Trimmed H' X :=
  ⟨h.1, fun b k => (h.2 b k).trans (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_mono k)))⟩

theorem Trimmed.ht_le (h : Trimmed H X) (p : 0 ≤ H) : ht X ≤ H :=
  (by simpa [rk_bot] using h.2 Bdl.bot bot_le : ht X ≤ H * rk X).trans (mul_le_of_le_one_right p (rk_le_one X))

theorem Trimmed.ht_sub_ht_inf_le_mul_exc (h : Trimmed H X) (b : Bdl Y) : ht X - ht (X ⊓ Y) ≤ H * exc X Y := excess_eq_rank_sub_rank_inf₂ X Y ▸ h.2 (Bdl.inf h.1 b) inf_le_left

theorem trimmed_trim (b : Bdl X) (H : ℝ) : Trimmed H (trim H X) :=
  ⟨bundle_step (isSubbundlePair_bot b) _, fun k l => by have := slopesGe_zero.1 (slopesGe_step (isSubbundlePair_bot b) (-H)) _ k bot_le l; unfold trim; linarith⟩

theorem trim_le (b : Bdl X) (H : ℝ) : trim H X ≤ X := step_le (isSubbundlePair_bot b) _
theorem trim_mono (b : Bdl X) (b' : Bdl Y) (l : X ≤ Y) (H : ℝ) : trim H X ≤ trim H Y := step_mono (isSubbundlePair_bot b) (isSubbundlePair_bot b') le_rfl l _
theorem on_trim {S} (b : Bdl X) (o : On S X) (H : ℝ) : On S (trim H X) := on_step (isSubbundlePair_bot b) (On S).bot o _

theorem rk_sub_trim_le (b : Bdl X) (H : ℝ) : H * (rk X - rk (trim H X)) ≤ ht X := mul_quot_step_le_ht (isSubbundlePair_bot b) H

end

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ι : Type} [Fintype ι]

structure Curve.Profiles (C : Curve D Z) (α : ι → Z → ℝ) : Prop where
  isOpen (g) : IsOpenProfile (α g)
  finite (g) : C.energy (α g) ≠ ∞
  disjoint {g g' z} : 0 < α g z → 0 < α g' z → g = g'

structure Curve.IsLocalizedTestProfile (C : Curve D Z) (ξ ε : ℝ) (α : ι → Z → ℝ) : Prop extends C.Profiles α where
  small : ε ≤ 1 / 4
  mass_pos : 0 < ∑ g, mass (α g)
  pos_mem {g z} : 0 < α g z → Z.pos z ∈ Icc ξ (ξ + ε)
  thin (g z) : α g z ≤ ε
  energy_le : ∑ g, (C.energy (α g)).toReal ≤ ε * (∑ g, mass (α g)) * Real.exp ξ

structure Curve.IsMark (C : Curve D Z) (B : ℝ) (m : L.SubspaceFlag) : Prop where
  markLawSupportedInIcc : m.LawSupportedIn (Icc (-B) B)
  mean : m.mean = 0
  on : m.In (On C.sitesᶜ ·)

structure Background (C : Curve D Z) (w : ℕ) where
  I : Type
  [fintype : Fintype I]
  bound : ℝ
  ψ : I → Z → ℝ
  mark : I → L.SubspaceFlag
  height : ℝ
  bound_pos : 0 < bound
  profiles : C.Profiles ψ
  isMark (i) : C.IsMark bound (mark i)
  ht_mark (i τ) : Bdl (mark i τ) ∧ ht (mark i τ) ≤ height
  wide : 2 * (bound * ∑ i, mass (ψ i)) < w

attribute [instance] Background.fintype

namespace Background
variable {C : Curve D Z} {w : ℕ} (S : Background C w)

def top : ℝ := S.bound * ∑ i, mass (S.ψ i)

def cost : ℝ := ∑ i, 2 * S.bound * (w * comass (S.ψ i) + 2 * S.bound * (C.energy (S.ψ i)).toReal + mass (S.ψ i) * S.height) / w

structure IsSections (X : L.Sub Unit) : Prop where
  bdl : Bdl X
  le_rk : w - S.top ≤ w * rk X
  ht_le : ht X ≤ S.cost
  le (i) : ∀ τ ∈ Icc (-S.bound) S.bound, X ≤ S.mark i τ ⊔ C.K w ((S.bound - τ) • S.ψ i)
  on {A} : (∀ i, (S.mark i).In (On A ·)) → On (C.sites ∪ A) X

def sections : L.Sub Unit := Classical.epsilon S.IsSections

def Free (φ : Z → ℝ) : Prop := ∀ i z z', 0 < S.ψ i z → 0 < φ z' → Z.pos z ≠ Z.pos z'

structure Sees (ξ δ : ℝ) (α : ι → Z → ℝ) (l : Nat.Primes →₀ ℝ) (m : ι → PrimePlace L → L.SubspaceFlag) : Prop where
  pos : 0 < δ
  probe : C.IsLocalizedTestProfile ξ (δ ^ 2) α
  avg (g) : Avg D l (Real.exp ξ) (m g)
  isMark (g ω) : C.IsMark S.bound (m g ω)
  load : |S.bound * l.degree - S.top| ≤ δ ^ 2 * w
  thin (g z) : α g z * ∑ p ∈ l.support, Real.log p / p ≤ δ ^ 2 * w
  crosses (g) : ∃ e : PrimePlace L → ℝ, Integrable e (loads D l) ∧ S.bound * ∫ ω, e ω ∂loads D l ≤ δ ^ 2 * w ∧ ∀ᵐ ω ∂loads D l, e ω < 1 →
    ω.1 ∈ C.good ∧ ∃ i, rampDist₁ ω.2 (markOrder D l (Real.exp ξ) ω) (S.mark i) (m g ω) ≤ S.bound * e ω ∧
      ∀ z, 0 < α g z → (1 - e ω) * l ω.1 ≤ Real.log ω.1 / ω.1 * S.ψ i (z * (C.frob ω)⁻¹)

def Deep (ξ δ : ℝ) (α : ι → Z → ℝ) (l : Nat.Primes →₀ ℝ) (τ : ℝ) (X : L.Sub Unit) : Prop :=
  ∀ g, Vanishes D {p | l p = 0} ((w - S.top + τ - δ ^ 2 * w) * Real.exp ξ) X (C.K w (α g))

structure IsChain (H δ : ℝ) (Q : ℝ → L.Sub Unit) : Prop where
  pos : 0 < H
  cost_le : S.cost ≤ δ ^ 2 * H
  antitone : AntitoneOn Q (Icc (-S.top) S.top)
  ht_le : ∀ τ ∈ Icc (-S.top) S.top, Bdl (Q τ) ∧ ht (Q τ) ≤ δ ^ 2 * H
  le_rk : ∀ τ ∈ Icc (-S.top) S.top, S.top - τ ≤ w * rk (Q τ)

structure IsLow (H δ : ℝ) (β : ι → Z → ℝ) : Prop extends C.Profiles β where
  pos : 0 < δ
  free (g) : S.Free (β g)
  mass_pos : 0 < ∑ g, mass (β g)
  mass_le : ∑ g, mass (β g) ≤ δ * w
  slope_le : ∑ g, (w * comass (β g) + (C.energy (β g)).toReal) ≤ H * ∑ g, mass (β g)
  cost_le : w * S.cost ≤ δ ^ 2 * H * ∑ g, mass (β g)

end Background

def meanAbove (α : ι → Z → ℝ) (Y : ι → L.SubspaceFlag) (τ : ℝ) : ℝ := (∑ g, mass (α g) * ∫ x, max (x - τ) 0 ∂(Y g).law) / ∑ g, mass (α g)

variable (L) in
class Stepanov : Prop where
  isSections {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w} (S : Background C w) : S.IsSections S.sections
  le_slopes {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w : ℕ} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ ε g V} :
    C.IsLocalizedTestProfile ξ ε α → 0 < w → Bdl V → C.K w (α g) ≤ V → (1 - 2 * ε) * (w * Real.exp ξ) * (1 - rk V) ≤ ht V
  count {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w : ℕ} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ ε} (F : L.Sheaf Unit)
    (P : Finset Nat.Primes) (Δ : ι → Nat.Primes → ℝ) : C.IsLocalizedTestProfile ξ ε α → 0 < w → (∀ g, ∀ p ∈ P, 0 ≤ Δ g p) →
    (∀ g, ∑ p ∈ P, Δ g p ≤ (1 - 3 * ε) * (w * Real.exp ξ)) →
      ∑ g, ∑ p ∈ P, Δ g p * ∫ v, (1 - lenTo (F ⊔ Sheaf.sheaf (C.K w (α g))) v (Δ g p * D.ord p v) / (Δ g p * D.ord p v)) ∂placesOver D p ≤
        (∑ g, mass (α g)) * Real.exp ξ * (1 - rk (Sheaf.sat F) + 6 * ε) + Sheaf.height F
  exists_zeros {D : PrimeDivisors L Nat.Primes} {Z} (C : Curve D Z) {w : ℕ} (c : ℝ) {η : ℝ} : 0 < w → 0 < η → ∃ Q : ℝ → L.Sub Unit, Antitone Q ∧
    (∀ a, Bdl (Q a) ∧ ht (Q a) ≤ η ∧ On C.sites (Q a)) ∧
    (∃ ϑ, IsOpenProfile ϑ ∧ mass ϑ = 1 ∧ (∀ z, 0 < ϑ z → Z.pos z < -c) ∧ ∀ a ∈ Ioo (0 : ℝ) w, Q a = C.K w (a • ϑ)) ∧ ∀ a ∈ Icc (0 : ℝ) w, w - a ≤ w * rk (Q a) ∧
      ∀ (ι : Type) [Fintype ι] (α : ι → Z → ℝ) (ξ ε g), C.IsLocalizedTestProfile ξ ε α → -c ≤ ξ →
        Vanishes D {p | ξ + c < Real.log p} ((a - 2 * ε * w - η) * Real.exp ξ) (Q a) (C.K w (α g))
  below {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w} {S : Background C w} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ δ l m τ X} :
    S.Sees ξ δ α l m → X ≤ S.sections → S.Deep ξ δ α l τ X → Trimmed (δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ) X →
      w * ∑ g, exc X (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (τ - δ * w)) ≤ 100 * δ * ∑ g, mass (α g)
  rk_le {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w} {S : Background C w} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ δ l m τ X} :
    S.Sees ξ δ α l m → X ≤ S.sections → S.Deep ξ δ α l τ X → ht X ≤ δ * (∑ g, mass (α g)) * Real.exp ξ →
      w * rk X ≤ meanAbove α (fun g => average D l (Real.exp ξ) (m g)) τ + 100 * δ * w
  le_rk {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w} {S : Background C w} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ δ l m H Q} :
    S.Sees ξ δ α l m → S.IsChain H δ Q → (∀ τ ∈ Icc (-S.top) S.top, S.Deep ξ δ α l τ (Q τ)) → H ≤ δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ →
      ∀ τ ∈ Icc (-S.top) S.top, meanAbove α (fun g => average D l (Real.exp ξ) (m g)) τ ≤ w * rk (trim H (S.sections ⊓ Q τ)) + 1000 * δ * w
  values {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w} {S : Background C w} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ δ l m H Q} :
    S.Sees ξ δ α l m → S.IsChain H δ Q → (∀ τ ∈ Icc (-S.top) S.top, S.Deep ξ δ α l τ (Q τ)) → H ≤ δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ →
      ∑ g, ∫ τ in -S.top..S.top, dist (C.K w (α g) ⊔ trim H (S.sections ⊓ Q τ)) (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) τ) ≤
        1000 * δ * ∑ g, mass (α g)
  rk_free {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w} {S : Background C w} {φ φ'} : IsOpenProfile φ → IsOpenProfile φ' →
    S.Free φ → S.Free φ' → mass φ ≤ mass φ' → mass φ' < w → rk (S.sections ⊓ C.K w φ') ≤ rk (S.sections ⊓ C.K w φ)
  response_approx_of_crosses {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w} {S : Background C w} {ι : Type} [Fintype ι] {β : ι → Z → ℝ} {H δ B}
    {z : ι → L.SubspaceFlag} {Δ : Nat.Primes → ℝ} (c : ℝ) : S.IsLow H δ β → 0 < B → (∀ g, C.IsMark B (z g) ∧ (z g).In (Neutral ·)) → (∀ p, 0 < Δ p) →
      ∃ (R : ℝ) (A : Nat.Primes → Set L.Place), (∀ p, MeasurableSet (A p)) ∧
        (∀ P : Finset Nat.Primes, ∑ p ∈ P, Δ p * (placesOver D p).real (A p) ≤ H / (B * δ)) ∧
        ∀ p, ∀ᵐ v ∂placesOver D p, v ∉ A p → ∀ ξ α l m, S.Sees ξ δ α l m → -c ≤ ξ → (∀ q ∈ l.support, Real.log q ≤ ξ + c) →
          H ≤ δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ → (1 - δ) * ∑ g, mass (β g) ≤ ∑ g, mass (α g) →
          (∀ g, ReductionLE v (2 * B * Δ p * D.ord p v) (C.K w (β g)) (C.K w (α g))) →
            |(∑ g, mass (β g) * response v (Δ p * D.ord p v) (z g) (average D l (Real.exp ξ) (m g))) / (∑ g, mass (β g)) - R| ≤ 10000 * δ * w * B
  orbit_code {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {x} (z : Z) {ε : ℝ} : IsCode D C.frob x → 0 < ε → ∃ h > 0, ∀ᶠ p in cofinite,
    placesOver D p {v | ∃ k : ℕ, ε < locDist v (h * Real.log p * D.ord p v) (x z) (x (z * C.frob (p, v) ^ k))} ≤ .ofReal ε

end GaussianFoundations.Motives
