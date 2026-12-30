import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.ScaledLattice
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes
import Gln.GaussianModel.Foundations.ChargedBits.LargeMatrices
import Mathlib.NumberTheory.Padics.MahlerBasis

noncomputable section
namespace RankTwoForms.Planes.Pascal
open GaussianFoundations Lattices Matrix Filter Topology NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups

abbrev Pt := Fin 2 → FldInt

def fldRange : Subfield Qbar := datum.emb.fieldRange
instance : NumberField fldRange := .of_ringEquiv Fld _ datum.emb.rangeRestrictFieldEquiv

def site (P : Board) (N : ℕ) (a : Pt) : Fin 2 → Arch := (fldRoot N ^ 2)⁻¹ • P.axes *ᵥ fun j => toArch (a j : Fld)

def triangle (S W : ℝ) : Finset (ℕ × ℕ) := {m ∈ Finset.range (⌊S⌋₊ + 1) ×ˢ Finset.range (⌊W⌋₊ + 1) | m.1 / S + m.2 / W ≤ 1}

def polys (α : Qbar) (S W : ℝ) : Submodule Qbar (Pt → Qbar) :=
  .span Qbar ((fun (m : ℕ × ℕ) (t : Pt) => (intEmb (t 0) - α * intEmb (t 1)) ^ m.1 * intEmb (t 1) ^ m.2) '' triangle S W)

def subfieldIntegers₃ (K : Subfield Qbar) : Subring Qbar := K.toSubring ⊓ (integralClosure ℤ Qbar).toSubring

theorem integral_map {A : Type} [CommRing A] [Algebra.IsIntegral ℤ A] (φ : A →+* Qbar) (u : A) : IsIntegral ℤ (φ u) :=
  (Algebra.IsIntegral.isIntegral u).map φ.toIntAlgHom

def fractions {A : Type} [CommRing A] [Algebra.IsIntegral ℤ A] (φ : A →+* Qbar) (M : Submonoid A) : Subring Qbar where
  carrier := {x | ∃ u ∈ M, IsIntegral ℤ (φ u * x)}
  zero_mem' := ⟨1, one_mem _, by simp [isIntegral_zero]⟩
  one_mem' := ⟨1, one_mem _, by simp [isIntegral_one]⟩
  neg_mem' := fun ⟨u, a, b⟩ => ⟨u, a, by simpa using b.neg⟩
  mul_mem' := fun ⟨u, a, b⟩ ⟨v, c, d⟩ => ⟨u * v, mul_mem a c, by simpa [mul_mul_mul_comm] using b.mul d⟩
  add_mem' := fun ⟨u, a, b⟩ ⟨v, c, d⟩ => ⟨u * v, mul_mem a c, by
    convert ((integral_map φ v).mul b).add ((integral_map φ u).mul d) using 1; simp; ring⟩

abbrev integersAtPrime₂ (𝔭 : HeightOneSpectrum FldInt) : Subring Qbar := fractions intEmb 𝔭.asIdeal.primeCompl

def polyRing (R : Subring Qbar) : Subring (Pt → Qbar) := .closure ((fun c _ => c) '' R ∪ .range fun j t => intEmb (t j))

def mixed : Subring (Pt → Qbar) := ⨅ 𝔭 ∉ Set.range SplitPrime.ideal, polyRing (integersAtPrime₂ 𝔭)

structure IsInt (K : Subfield Qbar) (α : Qbar) (S W : ℝ) (f : Pt → Qbar) : Prop where
  poly : f ∈ polys α S W
  mem (t) : f t ∈ subfieldIntegers₃ K
  coeff : f ∈ mixed

class Ample (Λ : Submodule FldInt Pt) : Prop where
  out : ∃ k, ∀ t, auxMu ^ k • t ∈ Λ

instance (P : Board) : Ample P.pts := ⟨P.aux.imp fun _ h _ => Board.mem_pts.2 fun j => Ideal.mul_mem_right _ _ (h j)⟩

structure IsIntOn (Λ : Submodule FldInt Pt) (K : Subfield Qbar) (α : Qbar) (S W : ℝ) (f : Pt → Qbar) : Prop where
  le : fldRange ≤ K
  away : ∃ k : ℕ, IsInt K α S W (intEmb auxMu ^ k • f)
  int : ∀ t ∈ Λ, IsIntegral ℤ (f t)

def Below (x : Qbar) (c : ℝ) : Prop := ∀ σ : Qbar →+* ℂ, ‖σ x‖ ≤ c

def binom (m : ℕ × ℕ) (t : Pt) : Qbar := Ring.choose (intEmb (t 0)) m.1 * Ring.choose (intEmb (t 1)) m.2

def chooseMod (p : SplitPrime) (k : ℕ) (a : FldInt) (i : ℕ) : ZMod (p.1 ^ k) := (Ring.choose (p.toPadicInt a) i).toZModPow k

def binomMod (p : SplitPrime) (k : ℕ) (m : ℕ × ℕ) (t : Pt) : ZMod (p.1 ^ k) := chooseMod p k (t 0) m.1 * chooseMod p k (t 1) m.2

class Basics : Prop where
  tendsto_card {s w : ℝ} : 0 < s → 0 < w → Tendsto (fun N : ℕ => ((triangle (s * N) (w * N)).card / N ^ 2 : ℝ)) atTop (𝓝 (s * w / 2))
  triangle_mono {S W S' W'} : 0 < S → 0 < W → S ≤ S' → W ≤ W' → triangle S W ⊆ triangle S' W'
  polys_zero {S W} : 0 < S → 0 < W → polys 0 S W = .span Qbar (binom '' triangle S W)
  exists_generators (Λ) [Ample Λ] (K : Subfield Qbar) [NumberField K] {α S W S' W'} : fldRange ≤ K → α ∈ K → 0 < S → 0 < W → S ≤ S' → W ≤ W' →
    ∃ g : Fin (2 * ((triangle S' W').card - (triangle S W).card)) → Pt → Qbar, (∀ j, IsIntOn Λ K α S' W' (g j)) ∧
      ∀ f, IsIntOn Λ K α S' W' f → ∃ c : _ → Qbar, (∀ j, c j ∈ subfieldIntegers₃ K) ∧ IsIntOn Λ K α S W (f - ∑ j, c j • g j)
  expand {K S W f} : 0 < S → 0 < W → IsInt K 0 S W f →
    ∃ c : ℕ × ℕ → Qbar, (∀ m ∈ triangle S W, c m ∈ subfieldIntegers₃ K) ∧ ∑ m ∈ triangle S W, c m • binom m = f
  approx (P : Finset SplitPrime) (k : ℕ) (T : Finset (ℕ × ℕ)) : ∃ (d : FldInt) (b : ℕ × ℕ → Pt → FldInt), d ≠ 0 ∧
    (∀ p ∈ P, ∀ l ≤ k, p.residuePow l d = 1) ∧ ∀ m ∈ T, (∀ t, intEmb (b m t) = intEmb d * binom m t) ∧
      (∀ p ∈ P, ∀ l ≤ k, ∀ t, p.residuePow l (b m t) = binomMod p l m t) ∧
      ∀ K S W, fldRange ≤ K → 0 < S → 0 < W → m ∈ triangle S W → IsInt K 0 S W fun t => intEmb (b m t)

class Heights : Prop where
  exists_basis (ϱ : ℝ) : ∃ C : ℝ, ∀ (P : Board) l, P.Bound l → ∃ (K : Subfield Qbar) (_ : NumberField K), ∀ᶠ N : ℕ in atTop,
    ∃ f : triangle (P.s * N) (P.w * N) → Pt → Qbar, (∀ m, IsIntOn P.pts K P.α (P.s * N) (P.w * N) (f m)) ∧
      polys P.α (P.s * N) (P.w * N) ≤ .span Qbar (.range f) ∧
      ∀ m, ∀ t ∈ P.pts, (∀ j, ‖site P N t j‖ ≤ ϱ) → Below (f m t) (Real.exp (C * l * N))
  exists_basis_zero (ϱ : ℝ) : ∃ C : ℝ, ∀ P : Board, P.α = 0 → (P.w : ℝ) ≤ P.s → (P.area : ℝ) = P.s * P.w → ∀ᶠ N : ℕ in atTop,
    ∃ f : triangle (P.s * N) (P.w * N) → Pt → Qbar, (∀ m, IsInt fldRange P.α (P.s * N) (P.w * N) (f m)) ∧
      polys P.α (P.s * N) (P.w * N) ≤ .span Qbar (.range f) ∧
      ∀ m (t : Pt), (∀ j, ‖site P N t j‖ ≤ ϱ) → Below (f m t) (Real.exp (C * (P.area.skew * (P.s * Real.log (size P.B))) * N))
  round_int (K : Subfield Qbar) [NumberField K] : ∃ C : ℝ, ∀ x ∈ K, ∃ y ∈ subfieldIntegers₃ K, Below (x - y) C
  round (K : Subfield Qbar) [NumberField K] {α} {s w : ℝ} : fldRange ≤ K → α ∈ K → 0 < s → 0 < w → ∃ C : ℝ → ℝ, ∀ᶠ N : ℕ in atTop,
    ∀ f ∈ polys α (s * N) (w * N), (∀ t, f t ∈ K) → ∃ g, IsInt K α (s * N) (w * N) g ∧
      ∀ (ϱ : ℝ) (t : Pt), (∀ j, ‖(t j : Adele)‖ ≤ ϱ * fldRoot N ^ 2) → Below (f t - g t) (Real.exp (C ϱ * N))

class Congruences : Prop where
  restrict {K} {S W : ℝ} {f} {k : ℕ} {a : ℝ} (e : Fin 2 → ℕ) (b : Pt) (p : RayPrime) : fldRange ≤ K → 0 < S → 0 < W →
    1 + (if e 0 = 0 then 0 else k / S) + (if e 1 = 0 then 0 else k / W) ≤ a → IsInt K 0 (p.1 ^ e 0 * S) (p.1 ^ e 1 * W) f →
    ∃ g, IsInt K 0 (a * S) (a * W) g ∧ ∀ (t : Pt) π, p.asIdeal ^ k ≤ .span {π} → IsIntegral ℤ ((f (fun j => b j + p.gen ^ e j * t j) - g t) / intEmb π)
  glue {K} {S W : ℝ} {k : ℕ} {a : ℝ} {ι : Type} [Finite ι] (e : Fin 2 → ℕ) (b : ι → Pt) (g : ι → Pt → Qbar) (p : RayPrime) :
    (∀ i i', (∀ j, b i j - b i' j ∈ p.asIdeal ^ e j) → i = i') → fldRange ≤ K → 0 < S → 0 < W →
    1 + (if e 0 = 0 then 0 else k / S) + (if e 1 = 0 then 0 else k / W) ≤ a → (∀ i, IsInt K 0 S W (g i)) →
    ∃ f, IsInt K 0 (a * (p.1 ^ e 0 * S)) (a * (p.1 ^ e 1 * W)) f ∧
      ∀ i (t : Pt) π, p.asIdeal ^ k ≤ .span {π} → IsIntegral ℤ ((g i t - f fun j => b i j + p.gen ^ e j * t j) / intEmb π)
  directions {F : Type} [Field F] [NumberField F] (e : F →+* Qbar) (α α' : F) (P : Finset (HeightOneSpectrum (𝓞 F)))
    (D : HeightOneSpectrum (𝓞 F) → ℝ) {r : ℝ} : 1 ≤ r → (∀ 𝔭 ∈ P, 0 ≤ D 𝔭 ∧ ∀ k : ℕ, k ≤ r →
      Spot.abs (some 𝔭) (Ring.choose α k) ≤ 1 ∧ Spot.abs (some 𝔭) (Ring.choose α k - Ring.choose α' k) ≤ Real.exp (-D 𝔭)) →
    ∃ (π : F) (n : ℕ), π ≠ 0 ∧ IsIntegral ℤ π ∧ 0 < n ∧ (∀ 𝔭 ∈ P, Spot.abs (some 𝔭) π ≤ Real.exp (-(n * D 𝔭))) ∧
      ∀ X : Board, (X.ideal 1 ≤ X.ideal 0 ∨ ∀ 𝔭 ∈ P, ∃ x ∉ 𝔭.asIdeal, IsIntegral ℤ (e x / intEmb auxMu)) →
      ∀ K, e.fieldRange ≤ K → ∀ W > 0, ∀ (k : ℕ) f, IsIntOn X.pts K (e α) (r * W) W f →
        ∃ g, IsIntOn X.pts K (e α') (r * (W + n * k)) (W + n * k) g ∧ ∀ t ∈ X.pts, IsIntegral ℤ ((f t - g t) / e π ^ k)

end RankTwoForms.Planes.Pascal
