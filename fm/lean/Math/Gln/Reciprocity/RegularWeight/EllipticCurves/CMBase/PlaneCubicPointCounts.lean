import Mathlib
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TraceDifference
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
section

open Finset
open scoped Classical

noncomputable section
namespace DeRhamReciprocity.F.CubicFamilyPointCount

variable {K : Type} [Field K] [Fintype K]

def fam (a b h₁ h₀ t : K) : ℕ :=
  (univ.filter fun p : K × K => p.2 ^ 2 + a * p.1 * p.2 = p.1 ^ 3 + b * p.1 ^ 2 + t * (h₁ * p.1 + h₀)).card

lemma inner_sum (a b h₁ h₀ x y : K) :
    (∑ t : K, (if y ^ 2 + a * x * y = x ^ 3 + b * x ^ 2 + t * (h₁ * x + h₀) then (1 : K) else 0)) =
      if h₁ * x + h₀ = 0 then 0 else 1 := by
  by_cases h : h₁ * x + h₀ = 0
  · rw [if_pos h]
    simp only [h, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      FiniteField.cast_card_eq_zero, zero_mul]
  · rw [if_neg h]
    have e : ∀ t : K, (y ^ 2 + a * x * y = x ^ 3 + b * x ^ 2 + t * (h₁ * x + h₀)) ↔
        t = (y ^ 2 + a * x * y - x ^ 3 - b * x ^ 2) / (h₁ * x + h₀) := by
      intro t
      rw [eq_div_iff h]
      constructor <;> intro e <;> linear_combination -e
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma sum_fam (a b h₁ h₀ : K) : ∑ t : K, (fam a b h₁ h₀ t : K) = 0 := by
  simp only [fam, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  simp only [inner_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only
  split_ifs <;> simp [FiniteField.cast_card_eq_zero]

end DeRhamReciprocity.F.CubicFamilyPointCount
end
end
section

open Finset
open scoped Classical

noncomputable section
namespace DeRhamReciprocity.F.NodalCubicPointCount

variable {K : Type} [Field K] [Fintype K]

def singularCubicEquation (a c d : K) (p : K × K) : Prop := p.2 ^ 2 + a * (p.1 - c) * p.2 = (p.1 - c) ^ 2 * (p.1 - c + d)

def nd (a c d : K) : ℕ := (univ.filter (singularCubicEquation a c d)).card

def rt (a d : K) : ℕ := (univ.filter fun s : K => s ^ 2 + a * s = d).card

lemma key {a c d x y : K} (hE : y ^ 2 + a * (x - c) * y = (x - c) ^ 2 * (x - c + d)) (hx : x - c ≠ 0) :
    (y / (x - c)) ^ 2 + a * (y / (x - c)) = (x - c) + d := by
  have hy : y / (x - c) * (x - c) = y := div_mul_cancel₀ y hx
  have h0 : (x - c) ^ 2 * ((y / (x - c)) ^ 2 + a * (y / (x - c)) - ((x - c) + d)) = 0 := by
    linear_combination hE + (y / (x - c) * (x - c) + y + a * (x - c)) * hy
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hx
  · exact sub_eq_zero.mp h

def fwd (a c d : K) (p : {p : K × K // singularCubicEquation a c d p}) : Option {s : K // ¬ s ^ 2 + a * s = d} :=
  if h : p.1.1 - c = 0 then none else
    some ⟨p.1.2 / (p.1.1 - c), fun hs => h (by
      have k := key (a := a) (d := d) p.2 h
      linear_combination hs - k)⟩

def bwd (a c d : K) : Option {s : K // ¬ s ^ 2 + a * s = d} → {p : K × K // singularCubicEquation a c d p}
  | none => ⟨(c, 0), by simp [singularCubicEquation]⟩
  | some s => ⟨(c + (s.1 ^ 2 + a * s.1 - d), s.1 * (s.1 ^ 2 + a * s.1 - d)), by simp only [singularCubicEquation]; ring⟩

lemma singularCubic_param_left_inv (a c d : K) (p : {p : K × K // singularCubicEquation a c d p}) : bwd a c d (fwd a c d p) = p := by
  obtain ⟨⟨x, y⟩, hE⟩ := p
  have hE' : y ^ 2 + a * (x - c) * y = (x - c) ^ 2 * (x - c + d) := hE
  by_cases h : x - c = 0
  · have hx : x = c := sub_eq_zero.mp h
    have hy : y = 0 := by
      rw [h, mul_zero, zero_mul, add_zero] at hE'
      simpa using hE'
    simp only [fwd, h, dite_true, bwd]
    subst hx; subst hy; rfl
  · have k := key hE' h
    simp only [fwd, h, dite_false, bwd]
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    constructor
    · rw [k]; ring
    · rw [k, add_sub_cancel_right]; exact div_mul_cancel₀ y h

lemma singularCubic_param_right_inv (a c d : K) (o : Option {s : K // ¬ s ^ 2 + a * s = d}) : fwd a c d (bwd a c d o) = o := by
  rcases o with _ | ⟨s, hs⟩
  · simp [bwd, fwd]
  · have hu : s ^ 2 + a * s - d ≠ 0 := sub_ne_zero.mpr hs
    have e1 : c + (s ^ 2 + a * s - d) - c = s ^ 2 + a * s - d := by ring
    simp only [bwd, fwd, e1, hu, dite_false]
    congr 2
    exact mul_div_cancel_right₀ s hu

theorem nd_add_rt_eq_card_add_one (a c d : K) : nd a c d + rt a d = Fintype.card K + 1 := by
  have e : {p : K × K // singularCubicEquation a c d p} ≃ Option {s : K // ¬ s ^ 2 + a * s = d} :=
    ⟨fwd a c d, bwd a c d, singularCubic_param_left_inv a c d, singularCubic_param_right_inv a c d⟩
  have h1 := Fintype.card_congr e
  rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_subtype] at h1
  have h2 : rt a d = Fintype.card {s : K // s ^ 2 + a * s = d} := by
    rw [rt, Fintype.card_subtype]
  have h3 := Fintype.card_subtype_le (fun s : K => s ^ 2 + a * s = d)
  rw [nd, h1, h2]
  omega

end DeRhamReciprocity.F.NodalCubicPointCount
end
end
section

open Finset
open scoped Classical

noncomputable section
namespace DeRhamReciprocity.F.WeierstrassPointCount

open DeRhamReciprocity.F.CubicFamilyPointCount DeRhamReciprocity.F.NodalCubicPointCount

variable {K : Type} [Field K] [Fintype K]

def ptEqv (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    W.toAffine.Point ≃ Option {p : K × K // W.toAffine.Equation p.1 p.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  invFun
    | none => .zero
    | some p => .some p.1.1 p.1.2 ((W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp p.2)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟨_, _⟩, _⟩) <;> rfl

theorem card_pt (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    Nat.card W.toAffine.Point = (univ.filter fun p : K × K => W.toAffine.Equation p.1 p.2).card + 1 := by
  rw [Nat.card_congr (ptEqv W hΔ), Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]

def cubicPencilCurve (a b h₁ h₀ t : K) : WeierstrassCurve K := ⟨a, b, 0, t * h₁, t * h₀⟩

theorem card_point_cubicPencilCurve (a b h₁ h₀ t : K) (hΔ : (cubicPencilCurve a b h₁ h₀ t).Δ ≠ 0) :
    Nat.card (cubicPencilCurve a b h₁ h₀ t).toAffine.Point = fam a b h₁ h₀ t + 1 := by
  have hs : (univ.filter fun p : K × K => (cubicPencilCurve a b h₁ h₀ t).toAffine.Equation p.1 p.2) =
      univ.filter fun p : K × K => p.2 ^ 2 + a * p.1 * p.2 = p.1 ^ 3 + b * p.1 ^ 2 + t * (h₁ * p.1 + h₀) := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [cubicPencilCurve]
    constructor <;> intro e <;> linear_combination e
  rw [card_pt _ hΔ, fam, hs]

theorem select (a b h₁ h₀ : K) (B : Finset K) (hB : ∑ t ∈ B, (fam a b h₁ h₀ t : K) = -1) :
    ∃ t, t ∉ B ∧ (fam a b h₁ h₀ t : K) ≠ 0 := by
  by_contra hc'
  have hc : ∀ t, t ∉ B → (fam a b h₁ h₀ t : K) = 0 := fun t ht => by_contra fun h => hc' ⟨t, ht, h⟩
  have h0 : ∑ t ∈ Bᶜ, (fam a b h₁ h₀ t : K) = 0 :=
    Finset.sum_eq_zero fun t ht => hc t (Finset.mem_compl.mp ht)
  have h1 := Finset.sum_add_sum_compl B fun t => (fam a b h₁ h₀ t : K)
  rw [hB, h0, sum_fam, add_zero] at h1
  exact neg_ne_zero.mpr one_ne_zero h1

theorem fam_cast (a b h₁ h₀ t a' c d : K) (he : ∀ x y : K, (y ^ 2 + a * x * y = x ^ 3 + b * x ^ 2 + t * (h₁ * x + h₀)) ↔
      (y ^ 2 + a' * (x - c) * y = (x - c) ^ 2 * (x - c + d))) :
    (fam a b h₁ h₀ t : K) = 1 - (rt a' d : K) := by
  have h1 := nd_add_rt_eq_card_add_one a' c d
  have h2 : fam a b h₁ h₀ t = nd a' c d := by
    rw [fam, nd]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, singularCubicEquation, he]
  have h3 : ((nd a' c d + rt a' d : ℕ) : K) = ((Fintype.card K + 1 : ℕ) : K) := by rw [h1]
  push_cast at h3
  rw [FiniteField.cast_card_eq_zero, zero_add] at h3
  rw [h2]
  linear_combination h3

theorem card_roots_eq_two_of_ne (a d r₁ r₂ : K) (hr : ∀ s : K, s ^ 2 + a * s - d = (s - r₁) * (s - r₂)) (hne : r₁ ≠ r₂) :
    rt a d = 2 := by
  have : (univ.filter fun s : K => s ^ 2 + a * s = d) = {r₁, r₂} := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [← sub_eq_zero, hr, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rw [rt, this, Finset.card_pair hne]

theorem card_roots_eq_one_of_double_root (a d r : K) (hr : ∀ s : K, s ^ 2 + a * s - d = (s - r) ^ 2) : rt a d = 1 := by
  have : (univ.filter fun s : K => s ^ 2 + a * s = d) = {r} := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rw [← sub_eq_zero, hr, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  rw [rt, this, Finset.card_singleton]

theorem not_dvd (p : ℕ) [CharP K p] (W : WeierstrassCurve K) (N : ℕ) (hN : Nat.card W.toAffine.Point = N + 1)
    (hK : (N : K) ≠ 0) : ¬ (p : ℤ) ∣ ((Nat.card K : ℤ) + 1 - Nat.card W.toAffine.Point) := by
  intro h
  have h1 := (CharP.intCast_eq_zero_iff K p _).mpr h
  rw [hN, Nat.card_eq_fintype_card] at h1
  push_cast at h1
  rw [FiniteField.cast_card_eq_zero] at h1
  exact hK (by linear_combination -h1)

end DeRhamReciprocity.F.WeierstrassPointCount
end
end
section

open Finset
open scoped Classical

noncomputable section
namespace DeRhamReciprocity.F.OrdinaryCubicExistence

open DeRhamReciprocity.F.CubicFamilyPointCount DeRhamReciprocity.F.NodalCubicPointCount DeRhamReciprocity.F.WeierstrassPointCount

variable {K : Type} [Field K] [Fintype K]

def Good (K : Type) [Field K] [Fintype K] : Prop :=
  ∃ W : WeierstrassCurve K, W.Δ ≠ 0 ∧ ∃ N : ℕ, Nat.card W.toAffine.Point = N + 1 ∧ (N : K) ≠ 0

lemma good_of (a b h₁ h₀ : K) (B : Finset K) (hB : ∑ t ∈ B, (fam a b h₁ h₀ t : K) = -1)
    (hΔ : ∀ t, t ∉ B → (cubicPencilCurve a b h₁ h₀ t).Δ ≠ 0) : Good K := by
  obtain ⟨t, ht, hN⟩ := select a b h₁ h₀ B hB
  exact ⟨cubicPencilCurve a b h₁ h₀ t, hΔ t ht, fam a b h₁ h₀ t, card_point_cubicPencilCurve a b h₁ h₀ t (hΔ t ht), hN⟩

theorem good_two (h2 : (2 : K) = 0) : Good K := by
  refine good_of 1 0 0 1 {0} ?_ ?_
  · rw [sum_singleton, fam_cast 1 0 0 1 0 1 0 0 (fun x y => by constructor <;> intro e <;> linear_combination e),
      card_roots_eq_two_of_ne 1 0 0 (-1) (fun s => by ring) (neg_ne_zero.mpr one_ne_zero).symm]
    norm_num
  · intro t ht
    have hΔ : (cubicPencilCurve (1 : K) 0 0 1 t).Δ = t + 2 * (-t - 216 * t ^ 2) := by
      simp only [cubicPencilCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ, h2, zero_mul, add_zero]
    exact fun h => ht (mem_singleton.mpr h)

theorem good_three (h3 : (3 : K) = 0) : Good K := by
  have hne : (1 : K) ≠ -1 := fun h => one_ne_zero (α := K) (by linear_combination h3 - h)
  refine good_of 0 1 0 1 {0} ?_ ?_
  · rw [sum_singleton, fam_cast 0 1 0 1 0 0 0 1 (fun x y => by constructor <;> intro e <;> linear_combination e),
      card_roots_eq_two_of_ne 0 1 1 (-1) (fun s => by ring) hne]
    norm_num
  · intro t ht
    have hΔ : (cubicPencilCurve (0 : K) 1 0 1 t).Δ = -t + 3 * (-21 * t - 144 * t ^ 2) := by
      simp only [cubicPencilCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ, h3, zero_mul, add_zero, neg_ne_zero]
    exact fun h => ht (mem_singleton.mpr h)

theorem good_five (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : Good K := by
  have h27 : (0 : K) ≠ -27 := by
    rw [ne_comm, neg_ne_zero, show (27 : K) = 3 ^ 3 by norm_num]
    exact pow_ne_zero _ h3
  have h6 : (3 : K) ≠ -3 := fun h => h3 (by
    have : (2 : K) * 3 = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left h2)
  refine good_of 0 0 1 (-2) {0, -27} ?_ ?_
  · rw [sum_pair h27, fam_cast 0 0 1 (-2) 0 0 0 0 (fun x y => by constructor <;> intro e <;> linear_combination e),
      fam_cast 0 0 1 (-2) (-27) 0 3 9 (fun x y => by constructor <;> intro e <;> linear_combination e),
      card_roots_eq_one_of_double_root 0 0 0 (fun s => by ring), card_roots_eq_two_of_ne 0 9 3 (-3) (fun s => by ring) h6]
    norm_num
  · intro t ht
    have ht0 : t ≠ 0 := fun h => ht (by simp [h])
    have ht27 : t + 27 ≠ 0 := fun h => ht (by simp [eq_neg_of_add_eq_zero_left h])
    have hΔ : (cubicPencilCurve (0 : K) 0 1 (-2) t).Δ = -(2 ^ 6 * t ^ 2 * (t + 27)) := by
      simp only [cubicPencilCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ ht0)) ht27

end DeRhamReciprocity.F.OrdinaryCubicExistence
end
end
section

open scoped Classical

noncomputable section
namespace DeRhamReciprocity.F.OrdinaryCurveGlobalisation

open DeRhamReciprocity.F.WeierstrassPointCount DeRhamReciprocity.F.OrdinaryCubicExistence

theorem ordinaryCurveOverFiniteField_holds : OrdinaryCurveOverFiniteField := by
  intro K _ _ p _ hp
  have : Fintype K := Fintype.ofFinite K
  have hg : Good K := by
    by_cases e2 : p = 2
    · subst e2
      exact good_two (by exact_mod_cast CharP.cast_eq_zero K 2)
    by_cases e3 : p = 3
    · subst e3
      exact good_three (by exact_mod_cast CharP.cast_eq_zero K 3)
    have h2 : (2 : K) ≠ 0 := by
      have := (CharP.cast_eq_zero_iff K p 2).not.mpr
        (fun h => e2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
      exact_mod_cast this
    have h3 : (3 : K) ≠ 0 := by
      have := (CharP.cast_eq_zero_iff K p 3).not.mpr
        (fun h => e3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
      exact_mod_cast this
    exact good_five h2 h3
  obtain ⟨W, hΔ, N, hN, hK⟩ := hg
  exact ⟨W, hΔ, not_dvd p W N hN hK⟩

end DeRhamReciprocity.F.OrdinaryCurveGlobalisation
end
end
section

namespace DeRhamReciprocity.F

theorem ellipticCurveWithReduction_holds : EllipticCurveWithReduction := OrdinaryCurveGlobalisation.ellipticCurveWithReduction_of OrdinaryCurveGlobalisation.ordinaryCurveOverFiniteField_holds CurveGlobalisation.glob

end DeRhamReciprocity.F

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyCore
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def fam {p s : ℕ} [Fact p.Prime] {I : Type} (σ : I → G) (Y : Fin s → Rep 2 (Ol p)) : I × Fin s → Rep 2 (Ol p) :=
  fun q => cjR (σ q.1) (Y q.2)
def conjugateCharacters {p : ℕ} [Fact p.Prime] {I : Type} (σ : I → G) (θ : G → (Ol p)ˣ) : I → G → (Ol p)ˣ :=
  fun i g => θ ((σ i)⁻¹ * g * σ i)

def CoReg : Prop := SeparableCharpolyDetector → BlockMonomialRegularity → SymmetricPowerBlockAlgebra → ∀ (p s D N : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I]
  (σ : I → G) (Y : Fin s → Rep 2 (Ol p)) (θ : G → (Ol p)ˣ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
  (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p)), FiniteDimensional ℚ L → FiniteDimensional ℚ M →
  GalOver L M → IsCosetRepresentativeSystem L M σ → IsPrd (Gal M) θ Y k eZ Z → IsInducedInBasis L M σ eB Z B → IsRep (Gal L) B → IsRep (Gal M) Z →
  (∀ t, IsRep (Gal M) (Y t)) → IsRep (Gal M) (c1 θ) → (∃ t, ¬ 2 ∣ k t) → IsJointlyZariskiDense M (fam σ Y) (conjugateCharacters σ θ) → RegularElementsDense L B

def CoIrr : Prop := SymmetricPowerBlockAlgebra → ∀ (p s D N : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I]
  (σ : I → G) (Y : Fin s → Rep 2 (Ol p)) (θ : G → (Ol p)ˣ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
  (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p)), FiniteDimensional ℚ L → FiniteDimensional ℚ M →
  GalOver L M → IsCosetRepresentativeSystem L M σ → (∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M) →
  IsPrd (Gal M) θ Y k eZ Z → IsInducedInBasis L M σ eB Z B → IsRep (Gal L) B → IsRep (Gal M) Z →
  (∀ t, IsRep (Gal M) (Y t)) → IsRep (Gal M) (c1 θ) → (∃ t, ¬ 2 ∣ k t) → IsJointlyZariskiDense M (fam σ Y) (conjugateCharacters σ θ) → IsIrreducibleOnCyclotomicTower L B

end DeRhamReciprocity.F.BlockFamilyCore
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.JointDensityFamily
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.BlockFamilyCore

variable {p : ℕ} [Fact p.Prime]

theorem conj_mem {L M : Fld} (hG : GalOver L M) {s : G} (hs : s ∈ Gal L) :
    ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M := by
  intro g
  constructor
  · intro hg
    simpa using hG.2 s⁻¹ (inv_mem hs) g hg
  · intro hg
    simpa [mul_assoc] using hG.2 s hs _ hg

theorem conjRep_inv_conjRep {m : ℕ} {A : Type} [CommRing A] (s : G) (r : Rep m A) : cjR s⁻¹ (cjR s r) = r := by
  funext g
  simp [cjR, mul_assoc]

theorem c1_chs_eq_cjR_c1 {I : Type} (σ : I → G) (θ : G → (Ol p)ˣ) (i : I) : c1 (conjugateCharacters σ θ i) = cjR (σ i) (c1 θ) := rfl

theorem nonempty_index_of_rps {I : Type} {L M : Fld} {σ : I → G} (h : IsCosetRepresentativeSystem L M σ) : Nonempty I := by
  obtain ⟨i, -, -⟩ := h.2 1 (one_mem _)
  exact ⟨i⟩

theorem isJointlyZariskiDense_conjugates (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) (hJ : JointDensityConjugation) (hC : CjL) {s : ℕ} {I : Type} [Fintype I] {L M : Fld}
    (hM : FiniteDimensional ℚ M) (σ : I → G) (Y : Fin s → Rep 2 (Ol p)) (θ : G → (Ol p)ˣ) (hG : GalOver L M)
    (hR : IsCosetRepresentativeSystem L M σ) (hY : ∀ t, IsRep (Gal M) (Y t) ∧ HasBigAdjointImage M (Y t)) (hθ : IsRep (Gal M) (c1 θ))
    (hS : ∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) :
    IsJointlyZariskiDense M (fam σ Y) (conjugateCharacters σ θ) := by
  refine hJ h0 h1 p M (I × Fin s) I (fam σ Y) (conjugateCharacters σ θ) hM ?_ ?_ ?_
  · intro q
    have := hC p 2 M (σ q.1) (Y q.2) hM (conj_mem hG (hR.1 q.1)) (hY q.2).1
    exact ⟨this.1, this.2.1 (hY q.2).2⟩
  · intro i
    rw [c1_chs_eq_cjR_c1]
    exact (hC p 1 M (σ i) (c1 θ) hM (conj_mem hG (hR.1 i)) hθ).1
  · intro q q' hq
    exact hS q.1 q'.1 q.2 q'.2 hq

theorem isJointlyZariskiDense_blocks (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) (hJ : JointDensityConjugation) (hC : CjL) {s : ℕ} {I : Type} [Fintype I] {L M : Fld}
    (hM : FiniteDimensional ℚ M) (σ : I → G) (Y : Fin s → Rep 2 (Ol p)) (θ : G → (Ol p)ˣ) (hG : GalOver L M)
    (hR : IsCosetRepresentativeSystem L M σ) (hY : ∀ t, IsRep (Gal M) (Y t) ∧ HasBigAdjointImage M (Y t)) (hθ : IsRep (Gal M) (c1 θ))
    (hS : ∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) :
    IsJointlyZariskiDense M Y (fun _ : Unit => θ) := by
  obtain ⟨i⟩ := nonempty_index_of_rps hR
  refine hJ h0 h1 p M (Fin s) Unit Y (fun _ => θ) hM hY (fun _ => hθ) ?_
  intro t t' htt
  have hs : (σ i)⁻¹ ∈ Gal L := inv_mem (hR.1 i)
  have hA := hC p 2 M (σ i) (Y t) hM (conj_mem hG (hR.1 i)) (hY t).1
  have hB := hC p 2 M (σ i)⁻¹ (cjR (σ i) (Y t)) hM (conj_mem hG hs) hA.1
  have := hB.2.2 _ rfl HEq.rfl (cjR (σ i) (Y t')) (hS i i t t' (by simpa using htt))
  simpa [conjRep_inv_conjRep] using this

end DeRhamReciprocity.F.JointDensityFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.GaloisTranslatesOfPrimes
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

variable {p : ℕ} [Fact p.Prime]

theorem irreducible_of_irreducible_cyclotomicTower {K : Fld} {n : ℕ} {r : Rep n (Ol p)} (h : IsIrreducibleOnCyclotomicTower K r) : Irr (Gal K) (gen r) := by
  intro V hV
  by_cases hb : V = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  let S : Submodule (Ql p) (Matrix (Fin n) (Fin n) (Ql p)) :=
    { carrier := {X | ∀ w ∈ V, X *ᵥ w ∈ V}
      add_mem' := fun {X Y} hX hY w hw => by
        rw [Matrix.add_mulVec]; exact V.add_mem (hX w hw) (hY w hw)
      zero_mem' := fun w _ => by simp
      smul_mem' := fun c X hX w hw => by
        rw [Matrix.smul_mulVec]; exact V.smul_mem c (hX w hw) }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← h]
    rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    exact hV g hg.1
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hv0 (funext hc)
  rw [eq_top_iff]
  intro w _
  have hX : (Matrix.of fun a b => if b = j then w a / v j else 0) ∈ S := hS ▸ Submodule.mem_top
  have := hX v hvV
  convert this using 1
  funext a
  simp [Matrix.mulVec, dotProduct, ite_mul, div_mul_cancel₀ _ hj]

theorem isRep_mono {H H' : Subgroup G} {m : ℕ} {r : Rep m (Ol p)} (h : IsRep H r) (hle : H' ≤ H) :
    IsRep H' r :=
  ⟨fun a ha b hb => h.1 a (hle ha) b (hle hb), h.2.mono fun _ hx => hle hx⟩

theorem isRep_loc {K : Fld} {P : Ideal Zb} {m : ℕ} {r : Rep m (Ol p)} (h : IsRep (Gal K) r) :
    IsRep (loc K P) r :=
  isRep_mono h inf_le_right

theorem pos_of_equiv {s D : ℕ} {k : Fin s → ℕ} (e : Fin D ≃ ∀ t, Fin (k t + 1)) : 0 < D :=
  Fin.pos (e.symm fun _ => 0)

theorem smul_max (g : G) {P : Ideal Zb} (hP : P.IsMaximal) : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  haveI := hP
  infer_instance

theorem prime_not_mem_smul_ideal (g : G) {P : Ideal Zb} (h : (p : Zb) ∉ P) : (p : Zb) ∉ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p
  rw [this]
  exact h

end DeRhamReciprocity.F.GaloisTranslatesOfPrimes
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.InducedWeightsAssembly
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.JointDensityFamily DeRhamReciprocity.F.GaloisTranslatesOfPrimes

theorem nodup_of_ind {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] (σ : I → G) (ν : HodgeTateWeightFamily p)
    (hI : Nonempty I) (h : ∀ j, (inducedWeights σ ν j).Nodup) (j : Qb →+* Ql p) : (ν j).Nodup := by
  obtain ⟨i⟩ := hI
  have hj : (j.comp (((σ i)⁻¹ : G) : Qb →+* Qb)).comp ((σ i : Qb →+* Qb)) = j := by
    ext x
    simp
  have hle : ν ((j.comp (((σ i)⁻¹ : G) : Qb →+* Qb)).comp ((σ i : Qb →+* Qb))) ≤
      inducedWeights σ ν (j.comp (((σ i)⁻¹ : G) : Qb →+* Qb)) :=
    Finset.single_le_sum (f := fun i' => ν ((j.comp (((σ i)⁻¹ : G) : Qb →+* Qb)).comp ((σ i' : Qb →+* Qb))))
      (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i)
  rw [hj] at hle
  exact Multiset.nodup_of_le hle (h _)

theorem coreOf_of_regular_of_irreducible (hReg : CoReg) (hIrr : CoIrr) : CoreOf := by
  intro h0 h1 hJ hC hSP hRM hSD hSA hPA hPP hGB hJT hIX
  intro p s D N _ ι L M _ _ I _ σ Y πY w a b θ χ wθ aθ k eZ eB Z B ρ μ hc hZ hInd hB hZr hPol hodd hμ hρ hρI hJTd
  have hfL : FiniteDimensional ℚ L := inferInstance
  have hfM : FiniteDimensional ℚ M := inferInstance
  have hY : ∀ t, IsRep (Gal M) (Y t) := fun t => (hc.aut t).att.1
  have hθ : IsRep (Gal M) (c1 θ) := hc.autθ.att.1
  have jzF := isJointlyZariskiDense_conjugates h0 h1 hJ hC hfM σ Y θ hc.gal hc.cosetRepresentatives (fun t => ⟨hY t, hc.big t⟩) hθ hc.sep
  have jzY := isJointlyZariskiDense_blocks h0 h1 hJ hC hfM σ Y θ hc.gal hc.cosetRepresentatives (fun t => ⟨hY t, hc.big t⟩) hθ hc.sep
  have hRg : RegularElementsDense L B :=
    hReg hSP hRM hSA p s D N L M I σ Y θ k eZ eB Z B hfL hfM hc.gal hc.cosetRepresentatives hZ hInd hB hZr hY hθ hodd jzF
  have hIr : IsIrreducibleOnCyclotomicTower L B :=
    hIrr hSA p s D N L M I σ Y θ k eZ eB Z B hfL hfM hc.gal hc.cosetRepresentatives hc.cyc hZ hInd hB hZr hY hθ hodd jzF
  have hμi : ∀ j, (inducedWeights σ (symPowerProductWeights₂ aθ a b k) j).Nodup := fun j => (hμ j).1 ▸ (hμ j).2
  obtain ⟨-, -, Ψz, hAz, hSz⟩ := hPA p s D ι M Y πY w a b θ χ wθ aθ k eZ Z hc.fdM hc.aut hc.autθ hZ
    (nodup_of_ind σ _ (nonempty_index_of_rps hc.cosetRepresentatives) hμi) jzY
  obtain ⟨Ψ, hAΨ, hSΨ⟩ := hIX p N D ι L M I σ eB (wθ + ∑ t, k t * w t) (symPowerProductWeights₂ aθ a b k) Z B Ψz (pos_of_equiv eZ)
    hc.fdL hc.fdM hc.gal hc.cosetRepresentatives hInd hB hAz hμi (irreducible_of_irreducible_cyclotomicTower hIr)
  have hμe : μ = inducedWeights σ (symPowerProductWeights₂ aθ a b k) := funext fun j => (hμ j).1
  subst hμe
  refine ⟨Ψ, hAΨ, ?_, hSD p N L ρ B hfL hρ hB hRg hρI hIr, hRg, hIr, ?_, ?_⟩
  · exact (hPP p s D N L M I σ Y w θ wθ k eZ eB Z B _ hc.fdL hc.fdM hc.gal hc.gal' hc.cosetRepresentatives).2 hInd hB hPol
  · intro P hP hpP
    obtain ⟨β, hρβ, hZβ⟩ := hJTd P hP hpP
    have hBβ := (hJT p).2.2.2.2.2.2 N D L M P I σ eB Z B β hfL hfM hc.gal hP hpP hc.cosetRepresentatives hInd hB hZr hZβ
    refine ⟨((hJT p).2.1 N L P ρ B _ _ hfL hP hpP (isRep_loc hρ) (isRep_loc hB) hρβ hBβ).1 rfl, ?_⟩
    exact hGB p s D N ι L M I σ Y w θ wθ k eZ eB Z B P hc.fdL hc.fdM hc.gal hc.cosetRepresentatives hP hpP hZ hInd hB hZr hY hθ
      fun i => hc.pure _ (GaloisTranslatesOfPrimes.smul_max _ hP) (prime_not_mem_smul_ideal _ hpP)
  · intro P hP hcond
    exact hSΨ P hP fun g hg => ⟨(hcond g hg).1, hSz _ (GaloisTranslatesOfPrimes.smul_max g hP) (hcond g hg).2.1 (hcond g hg).2.2⟩

end DeRhamReciprocity.F.InducedWeightsAssembly
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.BlockDiagonalPolynomial₂
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def phi {F : Type} [CommRing F] {s D : ℕ} (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
    (y : Fin s → Matrix (Fin 2) (Fin 2) F) : Matrix (Fin D) (Fin D) F :=
  fun u v => ∏ t, symMat (k t) (y t) (eZ u t) (eZ v t)

def bd {F I : Type} [CommRing F] {s D N : ℕ} (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
    (eB : Fin N ≃ I × Fin D) (x : ((I × Fin s) × Fin 2 × Fin 2) ⊕ I → F) : Matrix (Fin N) (Fin N) F :=
  fun u v => if (eB u).1 = (eB v).1 then
    x (Sum.inr (eB u).1) * phi k eZ (fun t a b => x (Sum.inl (((eB u).1, t), a, b))) (eB u).2 (eB v).2 else 0

theorem bd_map {F I : Type} [Field F] {s D N : ℕ} (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
    (eB : Fin N ≃ I × Fin D) {R : Type} [CommRing R] (f : R →+* F)
    (hsm : ∀ (A : Type) [CommRing A] (f : A →+* F) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A),
      (symMat k x).map f = symMat k (x.map f))
    (x : ((I × Fin s) × Fin 2 × Fin 2) ⊕ I → R) : (bd k eZ eB x).map f = bd k eZ eB (f ∘ x) := by
  ext u v
  simp only [Matrix.map_apply, bd, phi]
  split_ifs
  · rw [map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    have := congrFun (congrFun (hsm R f (k t) (fun a b => x (Sum.inl (((eB u).1, t), a, b)))) (eZ (eB u).2 t))
      (eZ (eB v).2 t)
    simp only [Matrix.map_apply] at this
    exact this.trans rfl
  · simp

theorem poly_ex {F I : Type} [Field F] {s D N : ℕ} (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
    (eB : Fin N ≃ I × Fin D)
    (hsm : ∀ (A : Type) [CommRing A] (f : A →+* F) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A),
      (symMat k x).map f = symMat k (x.map f))
    (f : MvPolynomial (Fin N × Fin N) F) (A : Matrix (Fin N) (Fin N) F) :
    ∃ F0 : MvPolynomial (((I × Fin s) × Fin 2 × Fin 2) ⊕ I) F, ∀ x,
      MvPolynomial.eval x F0 = MvPolynomial.eval (fun q => (A * bd k eZ eB x) q.1 q.2) f := by
  let Pm : Matrix (Fin N) (Fin N) (MvPolynomial (((I × Fin s) × Fin 2 × Fin 2) ⊕ I) F) :=
    A.map MvPolynomial.C * bd k eZ eB MvPolynomial.X
  obtain ⟨g, hg⟩ : ∃ g : Fin N × Fin N → MvPolynomial (((I × Fin s) × Fin 2 × Fin 2) ⊕ I) F,
    g = fun q => Pm q.1 q.2 := ⟨_, rfl⟩
  refine ⟨MvPolynomial.bind₁ g f, fun x => ?_⟩
  have e1 := MvPolynomial.aeval_bind₁ x g f
  change MvPolynomial.aeval x _ = MvPolynomial.aeval (fun q => (A * bd k eZ eB x) q.1 q.2) f
  rw [e1]
  refine congrArg (fun v => MvPolynomial.aeval v f) (funext fun q => ?_)
  change MvPolynomial.eval x (g q) = _
  rw [hg]
  have h1 : Pm.map (MvPolynomial.eval x) = A * bd k eZ eB x := by
    simp only [Pm]
    rw [Matrix.map_mul, bd_map k eZ eB _ hsm]
    congr 1
    · ext u v; simp
    · congr 1; funext q; simp
  exact congrFun (congrFun h1 q.1) q.2

end DeRhamReciprocity.F.BlockDiagonalPolynomial₂
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.RegularElementExistence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.BlockDiagonalPolynomial₂

theorem reg_ex (hR : BlockMonomialRegularity) (hS : SymmetricPowerBlockAlgebra) {F I : Type} [Field F] [CharZero F] [IsAlgClosed F] [Fintype I]
    {s D N : ℕ} (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D)
    (π : Equiv.Perm I) (hπ : ∀ n : ℕ, (∃ i, (π ^ n) i = i) → π ^ n = 1) (hodd : ∃ t, ¬ 2 ∣ k t)
    (x : I → Matrix (Fin D) (Fin D) F)
    (hx : ∀ i, ∃ (c : F) (y : Fin s → Matrix (Fin 2) (Fin 2) F), c ≠ 0 ∧ (∀ t, (y t).det ≠ 0) ∧
      x i = c • phi k eZ y) :
    ∃ z : I → Fin s → Matrix (Fin 2) (Fin 2) F, (∀ i t, (z i t).det = 1) ∧
      (Matrix.reindex eB.symm eB.symm (fun u v =>
        if π u.1 = v.1 then (x u.1 * phi k eZ (z u.1)) u.2 v.2 else 0)).charpoly.Separable := by
  have h := hS F s D k eZ
  dsimp only at h
  have hm : ∀ y z : Fin s → Matrix (Fin 2) (Fin 2) F, phi k eZ (y * z) = phi k eZ y * phi k eZ z := h.1
  have hs : ∀ (c : F) (y : Fin s → Matrix (Fin 2) (Fin 2) F),
      phi k eZ (fun t => c • y t) = c ^ (∑ t, k t) • phi k eZ y := fun c y => by
    have := h.2.2.1 c y
    simp only [if_true] at this
    exact this
  have hsep : ∀ y : Fin s → Matrix (Fin 2) (Fin 2) F, (∀ t, (y t).det ≠ 0) → ∀ T : Finset F,
      ∃ z : Fin s → Matrix (Fin 2) (Fin 2) F, (∀ t, (z t).det = 1) ∧ (phi k eZ (y * z)).charpoly.Separable ∧
        ∀ t ∈ T, ¬ (phi k eZ (y * z)).charpoly.IsRoot t := h.2.2.2.2.1 hodd
  have hK : 0 < ∑ t, k t := by
    obtain ⟨t0, ht0⟩ := hodd
    have h1 : 0 < k t0 := by
      rcases Nat.eq_zero_or_pos (k t0) with h0 | h0
      · exact absurd (h0 ▸ dvd_zero 2) ht0
      · exact h0
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun t _ => Nat.zero_le (k t)) (Finset.mem_univ t0))
  let Gh : Set (Matrix (Fin D) (Fin D) F) := {m | ∃ y : Fin s → Matrix (Fin 2) (Fin 2) F,
    (∀ t, (y t).det ≠ 0) ∧ m = phi k eZ y}
  let Gs : Set (Matrix (Fin D) (Fin D) F) := {m | ∃ z : Fin s → Matrix (Fin 2) (Fin 2) F,
    (∀ t, (z t).det = 1) ∧ m = phi k eZ z}
  have hxG : ∀ i, x i ∈ Gh := by
    intro i
    obtain ⟨c, y, hc, hy, hxi⟩ := hx i
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c hK
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hc (by rw [← hr, zero_pow hK.ne'])
    refine ⟨fun t => r • y t, fun t => ?_, ?_⟩
    · rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hr0) (hy t)
    · rw [hs, hr, hxi]
  have hGG : ∀ y z, y ∈ Gh → z ∈ Gh → y * z ∈ Gh := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, fun t => ?_, (hm a b).symm⟩
    rw [Pi.mul_apply, Matrix.det_mul]
    exact mul_ne_zero (ha t) (hb t)
  have hGs : ∀ y z, y ∈ Gh → z ∈ Gs → y * z ∈ Gh := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, fun t => ?_, (hm a b).symm⟩
    rw [Pi.mul_apply, Matrix.det_mul, hb t, mul_one]
    exact ha t
  have hsG : ∀ y ∈ Gh, ∀ T : Finset F, ∃ s ∈ Gs, (y * s).charpoly.Separable ∧
      ∀ t ∈ T, ¬ (y * s).charpoly.IsRoot t := by
    rintro _ ⟨a, ha, rfl⟩ T
    obtain ⟨z, hz1, hzs, hzT⟩ := hsep a ha T
    refine ⟨phi k eZ z, ⟨z, hz1, rfl⟩, ?_⟩
    rw [← hm]
    exact ⟨hzs, hzT⟩
  let _ : DecidableEq I := Classical.decEq I
  obtain ⟨sv, hsv, hsep'⟩ := hR F I D N eB π x Gh Gs hπ hxG hGG hGs hsG
  choose z hz hzeq using hsv
  refine ⟨z, hz, ?_⟩
  have hsvz : sv = fun i => phi k eZ (z i) := funext hzeq
  subst hsvz
  convert hsep' using 4

end DeRhamReciprocity.F.RegularElementExistence
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.ConjugationPermutation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem gal_le {L M : Fld} (hgal : GalOver L M) : Gal M ≤ Gal L :=
  IntermediateField.fixingSubgroup_antitone hgal.1

theorem conj_mem {L M : Fld} (hgal : GalOver L M) {a h : G} (ha : a ∈ Gal L) (hh : h ∈ Gal M) :
    a⁻¹ * h * a ∈ Gal M := by
  have := hgal.2 a⁻¹ (inv_mem ha) h hh
  rwa [inv_inv] at this

theorem diag_iff {I : Type} {L M : Fld} {σ : I → G} (hgal : GalOver L M) (hr : IsCosetRepresentativeSystem L M σ) {g : G}
    (hg : g ∈ Gal M) (i j : I) : (σ i)⁻¹ * g * σ j ∈ Gal M ↔ i = j := by
  constructor
  · intro h
    have hL : g * σ j ∈ Gal L := mul_mem (gal_le hgal hg) (hr.1 j)
    refine (hr.2 _ hL).unique (by rwa [← mul_assoc]) ?_
    rw [← mul_assoc]
    exact conj_mem hgal (hr.1 j) hg
  · rintro rfl
    exact conj_mem hgal (hr.1 i) hg

theorem perm_ex {I : Type} [Finite I] {L M : Fld} {σ : I → G} (hgal : GalOver L M) (hr : IsCosetRepresentativeSystem L M σ)
    {g₀ : G} (hg : g₀ ∈ Gal L) : ∃ π : Equiv.Perm I, (∀ i j, (σ i)⁻¹ * g₀ * σ j ∈ Gal M ↔ π i = j) ∧
      ∀ n : ℕ, (∃ i, (π ^ n) i = i) → π ^ n = 1 := by
  have hex : ∀ i, ∃! j, (σ j)⁻¹ * (g₀⁻¹ * σ i) ∈ Gal M := fun i => hr.2 _ (mul_mem (inv_mem hg) (hr.1 i))
  have hinv : ∀ i j, (σ i)⁻¹ * g₀ * σ j ∈ Gal M ↔ (σ j)⁻¹ * (g₀⁻¹ * σ i) ∈ Gal M := by
    intro i j
    rw [← inv_mem_iff (x := (σ i)⁻¹ * g₀ * σ j)]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  choose fw hfw using fun i => (hex i).exists
  have hspec : ∀ i j, (σ i)⁻¹ * g₀ * σ j ∈ Gal M ↔ fw i = j := by
    intro i j
    rw [hinv]
    constructor
    · intro h; exact (hex i).unique (hfw i) h
    · rintro rfl; exact hfw i
  have hinj : Function.Injective fw := by
    intro i i' h
    have h1 := (hspec i (fw i)).2 rfl
    have h2 := (hspec i' (fw i)).2 h.symm
    have hL : g₀ * σ (fw i) ∈ Gal L := mul_mem hg (hr.1 _)
    exact (hr.2 _ hL).unique (by rwa [← mul_assoc]) (by rwa [← mul_assoc])
  let π : Equiv.Perm I := Equiv.ofBijective fw (Finite.injective_iff_bijective.mp hinj)
  have hπ : ∀ i j, (σ i)⁻¹ * g₀ * σ j ∈ Gal M ↔ π i = j := hspec
  refine ⟨π, hπ, ?_⟩
  have hpow : ∀ n : ℕ, ∀ i j, (σ i)⁻¹ * g₀ ^ n * σ j ∈ Gal M ↔ (π ^ n) i = j := by
    intro n
    induction n with
    | zero =>
      intro i j
      simp only [pow_zero, mul_one, Equiv.Perm.one_apply]
      have := diag_iff hgal hr (Subgroup.one_mem _) i j
      rwa [mul_one] at this
    | succ n ih =>
      intro i j
      have e : (σ i)⁻¹ * g₀ ^ (n + 1) * σ j = ((σ i)⁻¹ * g₀ * σ (π i)) * ((σ (π i))⁻¹ * g₀ ^ n * σ j) := by
        rw [pow_succ']; group
      rw [e, Subgroup.mul_mem_cancel_left _ ((hπ i (π i)).2 rfl), ih, pow_succ, Equiv.Perm.mul_apply]
  rintro n ⟨i, hi⟩
  have h1 := (hpow n i i).2 hi
  have h2 : g₀ ^ n ∈ Gal M := by
    have := conj_mem hgal (inv_mem (hr.1 i)) h1
    rwa [inv_inv, show σ i * ((σ i)⁻¹ * g₀ ^ n * σ i) * (σ i)⁻¹ = g₀ ^ n by group] at this
  ext i'
  rw [Equiv.Perm.one_apply]
  exact (hpow n i' i').1 (conj_mem hgal (hr.1 i') h2)

end DeRhamReciprocity.F.ConjugationPermutation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.RepresentationValueAtOne
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.BlockDiagonalPolynomial₂ DeRhamReciprocity.F.ConjugationPermutation

theorem gen_val {p m : ℕ} [Fact p.Prime] (r : Rep m (Ol p)) (h : G) :
    (gen r h).val = (r h).val.map (algebraMap (Ol p) (Ql p)) := rfl

theorem coe_am {p : ℕ} [Fact p.Prime] (x : Ol p) : ((x : Ol p) : Ql p) = algebraMap (Ol p) (Ql p) x := rfl

theorem blk_M {p s D N : ℕ} [Fact p.Prime] {L M : Fld} {I : Type} {σ : I → G} {Y : Fin s → Rep 2 (Ol p)}
    {θ : G → (Ol p)ˣ} {k : Fin s → ℕ} {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {eB : Fin N ≃ I × Fin D}
    {Z : Rep D (Ol p)} {B : Rep N (Ol p)}
    (hsm : ∀ (A : Type) [CommRing A] (f : A →+* Ql p) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A),
      (symMat k x).map f = symMat k (x.map f))
    (hgal : GalOver L M) (hrps : IsCosetRepresentativeSystem L M σ) (hprd : IsPrd (Gal M) θ Y k eZ Z) (hind : IsInducedInBasis L M σ eB Z B)
    {g : G} (hg : g ∈ Gal M) :
    (gen B g).val = bd k eZ eB (cz (BlockFamilyCore.fam σ Y) (BlockFamilyCore.conjugateCharacters σ θ) g 1) := by
  ext u v
  rw [gen_val, Matrix.map_apply, hind g (gal_le hgal hg) u v]
  simp only [bd, phi, cz, Sum.elim_inr, Sum.elim_inl, Pi.one_apply, Matrix.mul_one, BlockFamilyCore.fam,
    BlockFamilyCore.conjugateCharacters]
  by_cases hij : (eB u).1 = (eB v).1
  · have hm := (diag_iff hgal hrps hg _ _).2 hij
    rw [if_pos hm, if_pos hij, hprd _ hm, map_mul, map_prod, ← hij, coe_am]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    have := congrFun (congrFun (hsm (Ol p) (algebraMap (Ol p) (Ql p)) (k t)
      (Y t ((σ (eB u).1)⁻¹ * g * σ (eB u).1)).val) (eZ (eB u).2 t)) (eZ (eB v).2 t)
    rw [Matrix.map_apply] at this
    rw [this]
    rfl
  · rw [if_neg (fun h => hij ((diag_iff hgal hrps hg _ _).1 h)), if_neg hij, map_zero]

theorem gen_mul {p N : ℕ} [Fact p.Prime] {L : Fld} {B : Rep N (Ol p)} (hB : IsRep (Gal L) B) {a b : G}
    (ha : a ∈ Gal L) (hb : b ∈ Gal L) : (gen B (a * b)).val = (gen B a).val * (gen B b).val := by
  rw [gen_val, gen_val, gen_val, hB.1 a ha b hb, Units.val_mul, Matrix.map_mul]

theorem rep_one {p m : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep m (Ol p)} (hr : IsRep H r) : r 1 = 1 := by
  have := hr.1 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
  rw [mul_one] at this
  exact (mul_eq_left.mp this.symm)

theorem chr_one {p : ℕ} [Fact p.Prime] {H : Subgroup G} {θ : G → (Ol p)ˣ} (hθ : IsRep H (c1 θ)) :
    ((θ 1 : Ol p) : Ql p) = 1 := by
  have h1 := congrArg (fun u : GL (Fin 1) (Ol p) => u.val 0 0) (rep_one hθ)
  simp only [c1, TensorProductLifting.dg, Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq] at h1
  rw [h1]
  rfl

end DeRhamReciprocity.F.RepresentationValueAtOne
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.PermutedBlockProducts
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.BlockDiagonalPolynomial₂ DeRhamReciprocity.F.ConjugationPermutation DeRhamReciprocity.F.RepresentationValueAtOne

def xb {F I : Type} {D N : ℕ} (A : Matrix (Fin N) (Fin N) F) (eB : Fin N ≃ I × Fin D) (π : Equiv.Perm I) :
    I → Matrix (Fin D) (Fin D) F := fun i a b => A (eB.symm (i, a)) (eB.symm (π i, b))

theorem gen_one {p m : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep m (Ol p)} (hr : IsRep H r) :
    (gen r 1).val = 1 := by
  rw [gen_val, rep_one hr, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem blk_one {p s D N : ℕ} [Fact p.Prime] {M : Fld} {I : Type} {σ : I → G} {Y : Fin s → Rep 2 (Ol p)}
    {θ : G → (Ol p)ˣ} {k : Fin s → ℕ} {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {eB : Fin N ≃ I × Fin D}
    (hY : ∀ t, IsRep (Gal M) (Y t)) (hθ : IsRep (Gal M) (c1 θ)) (S : I × Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) :
    bd k eZ eB (cz (BlockFamilyCore.fam σ Y) (BlockFamilyCore.conjugateCharacters σ θ) 1 S) = Matrix.of fun u v =>
      if (eB u).1 = (eB v).1 then phi k eZ (fun t => S ((eB u).1, t)) (eB u).2 (eB v).2 else 0 := by
  have hc : ∀ i t, (gen (cjR (σ i) (Y t)) 1).val = 1 := fun i t => by
    rw [show gen (cjR (σ i) (Y t)) 1 = gen (Y t) ((σ i)⁻¹ * 1 * σ i) from rfl, mul_one, inv_mul_cancel,
      gen_one (hY t)]
  ext u v
  simp only [bd, cz, Sum.elim_inr, Sum.elim_inl, BlockFamilyCore.fam, BlockFamilyCore.conjugateCharacters, mul_one, inv_mul_cancel,
    chr_one hθ, one_mul, hc, Matrix.of_apply]

theorem mul_bd {F I : Type} [Field F] [Fintype I] {s D N : ℕ} (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
    (eB : Fin N ≃ I × Fin D) (π : Equiv.Perm I) (x : I → Matrix (Fin D) (Fin D) F)
    (z : I → Fin s → Matrix (Fin 2) (Fin 2) F) (A : Matrix (Fin N) (Fin N) F)
    (hA : ∀ u v, A u v = if π (eB u).1 = (eB v).1 then x (eB u).1 (eB u).2 (eB v).2 else 0) :
    A * (Matrix.of fun u v => if (eB u).1 = (eB v).1 then
        phi k eZ (fun t => z (π.symm (eB u).1) t) (eB u).2 (eB v).2 else 0) =
      Matrix.reindex eB.symm eB.symm (fun u v => if π u.1 = v.1 then (x u.1 * phi k eZ (z u.1)) u.2 v.2 else 0) := by
  ext u v
  rw [Matrix.mul_apply]
  change _ = (if π (eB u).1 = (eB v).1 then (x (eB u).1 * phi k eZ (z (eB u).1)) (eB u).2 (eB v).2 else 0)
  simp only [Matrix.of_apply]
  rw [← Equiv.sum_comp eB.symm]
  simp only [hA, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (π (eB u).1) (fun j hj => by simp [Ne.symm hj])]
  by_cases h : π (eB u).1 = (eB v).1
  · simp [h, Matrix.mul_apply]
    rw [← h]
    simp
  · simp [h]

theorem blk_g0 {p s D N : ℕ} [Fact p.Prime] {L M : Fld} {I : Type} {σ : I → G} {Y : Fin s → Rep 2 (Ol p)}
    {θ : G → (Ol p)ˣ} {k : Fin s → ℕ} {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {eB : Fin N ≃ I × Fin D}
    {Z : Rep D (Ol p)} {B : Rep N (Ol p)}
    (hsm : ∀ (A : Type) [CommRing A] (f : A →+* Ql p) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A),
      (symMat k x).map f = symMat k (x.map f))
    (hprd : IsPrd (Gal M) θ Y k eZ Z) (hind : IsInducedInBasis L M σ eB Z B)
    {g₀ : G} (hg₀ : g₀ ∈ Gal L) (π : Equiv.Perm I) (hπ : ∀ i j, (σ i)⁻¹ * g₀ * σ j ∈ Gal M ↔ π i = j) :
    (∀ u v, (gen B g₀).val u v =
      if π (eB u).1 = (eB v).1 then xb (gen B g₀).val eB π (eB u).1 (eB u).2 (eB v).2 else 0) ∧
    ∀ i, ∃ (c : Ql p) (y : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)), c ≠ 0 ∧ (∀ t, (y t).det ≠ 0) ∧
      xb (gen B g₀).val eB π i = c • phi k eZ y := by
  refine ⟨fun u v => ?_, fun i => ?_⟩
  · by_cases h : π (eB u).1 = (eB v).1
    · rw [if_pos h]
      simp only [xb, h, Prod.mk.eta, Equiv.symm_apply_apply]
    · rw [if_neg h, gen_val, Matrix.map_apply, hind g₀ hg₀ u v, if_neg (fun hm => h ((hπ _ _).1 hm)), map_zero]
  · have hm : (σ i)⁻¹ * g₀ * σ (π i) ∈ Gal M := (hπ i (π i)).2 rfl
    refine ⟨((θ ((σ i)⁻¹ * g₀ * σ (π i)) : Ol p) : Ql p), fun t => (gen (Y t) ((σ i)⁻¹ * g₀ * σ (π i))).val,
      fun h0 => (θ _).ne_zero (Subtype.ext h0), fun t => ?_, ?_⟩
    · exact ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)).ne_zero
    · ext a b
      simp only [xb, Matrix.smul_apply, smul_eq_mul, phi]
      rw [gen_val, Matrix.map_apply, hind g₀ hg₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      dsimp only
      rw [if_pos hm, hprd _ hm, map_mul, map_prod, coe_am]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      have := congrFun (congrFun (hsm (Ol p) (algebraMap (Ol p) (Ql p)) (k t)
        (Y t ((σ i)⁻¹ * g₀ * σ (π i))).val) (eZ a t)) (eZ b t)
      rw [Matrix.map_apply] at this
      rw [this]
      rfl

end DeRhamReciprocity.F.PermutedBlockProducts
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyCore
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.BlockDiagonalPolynomial₂ DeRhamReciprocity.F.RegularElementExistence DeRhamReciprocity.F.ConjugationPermutation DeRhamReciprocity.F.RepresentationValueAtOne DeRhamReciprocity.F.PermutedBlockProducts

theorem coReg_holds : CoReg := by
  intro hSeparableCharpolyDetector hRegM hSymA p s D N _ L M I _ σ Y θ k eZ eB Z B _ _ hgal hrps hprd hind hB _ hY hθ hodd hJZ N' hN'
    g₀ hg₀
  by_contra hne
  have hsm : ∀ (A : Type) [CommRing A] (f : A →+* Ql p) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A),
      (symMat k x).map f = symMat k (x.map f) := by
    have h := hSymA (Ql p) s D k eZ
    dsimp only at h
    exact h.2.2.2.2.2
  obtain ⟨f, hf⟩ := hSeparableCharpolyDetector (Ql p) N
  obtain ⟨π, hπ, hreg⟩ := perm_ex hgal hrps hg₀.1
  obtain ⟨F0, hF0⟩ := poly_ex k eZ eB hsm f (gen B g₀).val
  have key1 : ∀ g ∈ CyclotomicTowerGalois p (M ⊔ N'),
      MvPolynomial.eval (cz (fam σ Y) (conjugateCharacters σ θ) g 1) F0 = 0 := by
    intro g hg
    have hgM : g ∈ Gal M := IntermediateField.fixingSubgroup_antitone le_sup_left hg.1
    have e : (gen B g₀).val * bd k eZ eB (cz (fam σ Y) (conjugateCharacters σ θ) g 1) = (gen B (g₀ * g)).val := by
      rw [← blk_M hsm hgal hrps hprd hind hgM, gen_mul hB hg₀.1 (gal_le hgal hgM)]
    rw [hF0, e]
    by_contra h
    exact hne ⟨g, ⟨IntermediateField.fixingSubgroup_antitone (sup_le_sup_right hgal.1 N') hg.1, hg.2⟩,
      (hf _).1 h⟩
  obtain ⟨hA, hx⟩ := blk_g0 hsm hprd hind hg₀.1 π hπ
  obtain ⟨z, hz1, hzsep⟩ := reg_ex hRegM hSymA k eZ eB π hreg hodd (xb (gen B g₀).val eB π) hx
  have h1 : (1 : G) ∈ CyclotomicTowerGalois p (M ⊔ N') := by
    refine ⟨Subgroup.one_mem _, ?_⟩
    have : AlgEquiv.toRingEquiv (1 : G) = 1 := rfl
    simp [AutomorphyLiftingStatement.eps, this]
  have key2 := hJZ N' hN' F0 key1 1 h1 (fun q => z (π.symm q.1) q.2) (fun q => hz1 _ _)
  have e : (gen B g₀).val * bd k eZ eB (cz (fam σ Y) (conjugateCharacters σ θ) 1 (fun q => z (π.symm q.1) q.2)) =
      Matrix.reindex eB.symm eB.symm (fun u v =>
        if π u.1 = v.1 then (xb (gen B g₀).val eB π u.1 * phi k eZ (z u.1)) u.2 v.2 else 0) := by
    rw [blk_one hY hθ]
    exact mul_bd k eZ eB π _ z _ hA
  rw [hF0, e] at key2
  exact (hf _).2 hzsep key2

end DeRhamReciprocity.F.BlockFamilyCore

end
end
section

open scoped Matrix Classical
open Polynomial

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyCore.BlockPairIdentity

variable {F : Type} [Field F]

def phi {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (y : Fin s → Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin D) (Fin D) F := fun u v => ∏ t, DeRhamReciprocity.F.symMat (k t) (y t) (e u t) (e v t)

def pair {D : ℕ} (c X : Matrix (Fin D) (Fin D) F) : F := ∑ u, ∑ v, c u v * X u v

theorem symMat_scal {A : Type} [CommRing A] (k : ℕ) (c : A) :
    DeRhamReciprocity.F.symMat k (c • (1 : Matrix (Fin 2) (Fin 2) A)) = c ^ k • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) A) := by
  ext i j
  have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
  simp only [DeRhamReciprocity.F.symMat, Matrix.smul_apply, Matrix.one_apply]
  simp
  rw [mul_pow, ← mul_assoc, ← C_pow, ← C_pow, ← C_mul, ← pow_add, Nat.sub_add_cancel hj, coeff_C_mul_X_pow]
  by_cases h : i = j
  · subst h; simp
  · have : i.val ≠ j.val := fun h' => h (Fin.ext h')
    simp [h, this]


theorem phi_scal {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (c : Fin s → F) :
    phi k e (fun t => c t • (1 : Matrix (Fin 2) (Fin 2) F)) = (∏ t, c t ^ k t) • (1 : Matrix (Fin D) (Fin D) F) := by
  ext u v
  simp only [phi, symMat_scal, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : u = v
  · subst h; simp
  · have : e u ≠ e v := fun h' => h (e.injective h')
    obtain ⟨t, ht⟩ := Function.ne_iff.mp this
    rw [if_neg h, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

theorem pair_smul {D : ℕ} (c X : Matrix (Fin D) (Fin D) F) (a : F) : pair c (a • X) = a * pair c X := by
  simp only [pair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

section key
variable [IsAlgClosed F] {s D : ℕ} {k : Fin s → ℕ} {e : Fin D ≃ ∀ t, Fin (k t + 1)}

theorem unpack [CharZero F] (hS : SymmetricPowerBlockAlgebra) (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) :
    (∀ y z : Fin s → Matrix (Fin 2) (Fin 2) F, phi k e (y * z) = phi k e y * phi k e z) ∧
    Submodule.span F (Set.range (phi (F := F) k e)) = ⊤ ∧
    ∀ (A : Type) [CommRing A] (f : A →+* F) (m : ℕ) (x : Matrix (Fin 2) (Fin 2) A),
      (DeRhamReciprocity.F.symMat m x).map f = DeRhamReciprocity.F.symMat m (x.map f) := by
  have h := hS F s D k e
  dsimp only at h
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2⟩

theorem key_inv (hmul : ∀ y z : Fin s → Matrix (Fin 2) (Fin 2) F, phi k e (y * z) = phi k e y * phi k e z)
    (Λ : Matrix (Fin D) (Fin D) F) (h : ∀ y : Fin s → Matrix (Fin 2) (Fin 2) F, (∀ t, (y t).det = 1) → pair Λ (phi k e y) = 0)
    (y : Fin s → Matrix (Fin 2) (Fin 2) F) (hy : ∀ t, (y t).det ≠ 0) : pair Λ (phi k e y) = 0 := by
  choose c hc using fun t => IsAlgClosed.exists_pow_nat_eq ((y t).det) two_pos
  have hc0 : ∀ t, c t ≠ 0 := fun t h0 => hy t (by rw [← hc t, h0]; simp)
  set z : Fin s → Matrix (Fin 2) (Fin 2) F := fun t => (c t)⁻¹ • y t with hzdef
  have hz : ∀ t, (z t).det = 1 := by
    intro t
    simp only [hzdef, Matrix.det_smul, Fintype.card_fin, inv_pow, hc t]
    exact inv_mul_cancel₀ (hy t)
  have hyz : y = (fun t => c t • (1 : Matrix (Fin 2) (Fin 2) F)) * z := by
    funext t
    simp only [Pi.mul_apply, hzdef, smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ (hc0 t), one_smul]
  rw [hyz, hmul, phi_scal, smul_mul_assoc, one_mul, pair_smul, h z hz, mul_zero]

theorem key_all [CharZero F] (hmul : ∀ y z : Fin s → Matrix (Fin 2) (Fin 2) F, phi k e (y * z) = phi k e y * phi k e z)
    (hmap : ∀ (A : Type) [CommRing A] (f : A →+* F) (m : ℕ) (x : Matrix (Fin 2) (Fin 2) A),
      (DeRhamReciprocity.F.symMat m x).map f = DeRhamReciprocity.F.symMat m (x.map f))
    (Λ : Matrix (Fin D) (Fin D) F) (h : ∀ y : Fin s → Matrix (Fin 2) (Fin 2) F, (∀ t, (y t).det = 1) → pair Λ (phi k e y) = 0)
    (y : Fin s → Matrix (Fin 2) (Fin 2) F) : pair Λ (phi k e y) = 0 := by
  let yX : Fin s → Matrix (Fin 2) (Fin 2) F[X] := fun t => (y t).map C + (X : F[X]) • 1
  let P : F[X] := ∑ u, ∑ v, C (Λ u v) * ∏ t, DeRhamReciprocity.F.symMat (k t) (yX t) (e u t) (e v t)
  have hev : ∀ c : F, P.eval c = pair Λ (phi k e (fun t => y t + c • 1)) := by
    intro c
    have hm : ∀ t, (yX t).map (evalRingHom c) = y t + c • 1 := by
      intro t; ext i j; simp [yX, Matrix.one_apply]; split_ifs <;> simp
    simp only [P, pair, phi, eval_finsetSum, eval_mul, eval_C, eval_prod]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← hm t, ← hmap F[X] (evalRingHom c) (k t) (yX t)]
    rfl
  let q : F[X] := ∏ t, (-(y t)).charpoly
  have hq : q ≠ 0 := (Polynomial.monic_prod_of_monic _ _ fun t _ => Matrix.charpoly_monic _).ne_zero
  have hqe : ∀ c : F, q.eval c = ∏ t, (y t + c • 1).det := by
    intro c
    simp only [q, eval_prod, Matrix.eval_charpoly]
    refine Finset.prod_congr rfl fun t _ => ?_
    congr 1
    ext i j
    simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply, add_comm]
  have hPq : P * q = 0 := by
    apply Polynomial.funext
    intro c
    rw [eval_mul, eval_zero, hqe]
    by_cases h0 : ∏ t, (y t + c • 1).det = 0
    · rw [h0, mul_zero]
    · rw [hev, key_inv hmul Λ h _ (fun t => (Finset.prod_ne_zero_iff.mp h0) t (Finset.mem_univ t)), zero_mul]
  have hP : P = 0 := (mul_eq_zero.mp hPq).resolve_right hq
  have h0 := hev 0
  rw [hP, eval_zero] at h0
  simpa using h0.symm

theorem key [CharZero F] (hS : SymmetricPowerBlockAlgebra) (Λ : Matrix (Fin D) (Fin D) F)
    (h : ∀ y : Fin s → Matrix (Fin 2) (Fin 2) F, (∀ t, (y t).det = 1) → pair Λ (phi k e y) = 0) : Λ = 0 := by
  obtain ⟨hmul, hspan, hmap⟩ := unpack (F := F) hS k e
  have hall := key_all hmul hmap Λ h
  have hsp : ∀ X ∈ Submodule.span F (Set.range (phi (F := F) k e)), pair Λ X = 0 := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨y, rfl⟩ := hx; exact hall y
    | zero => simp [pair]
    | add x z _ _ hx hz =>
      simp only [pair, Matrix.add_apply, mul_add, Finset.sum_add_distrib] at hx hz ⊢
      rw [hx, hz, add_zero]
    | smul a x _ hx => rw [pair_smul, hx, mul_zero]
  ext u v
  have := hsp (Matrix.single u v 1) (by rw [hspan]; trivial)
  simpa [pair, Matrix.single_apply, ite_and] using this

end key

theorem pair_neg {D : ℕ} (c X : Matrix (Fin D) (Fin D) F) : pair c (-X) = -pair c X := by
  simp only [pair, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

end DeRhamReciprocity.F.BlockFamilyCore.BlockPairIdentity
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyCore.BlockSignSeparation
open DeRhamReciprocity.F.BlockFamilyCore.BlockPairIdentity

section sep
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {s D : ℕ} {k : Fin s → ℕ} {e : Fin D ≃ ∀ t, Fin (k t + 1)}

theorem phi_sign (hS : SymmetricPowerBlockAlgebra) (t0 : Fin s) (ht0 : ¬ 2 ∣ k t0) (y : Fin s → Matrix (Fin 2) (Fin 2) F) :
    phi k e ((fun t => (if t = t0 then (-1 : F) else 1) • (1 : Matrix (Fin 2) (Fin 2) F)) * y) = -phi k e y := by
  obtain ⟨hmul, -, -⟩ := unpack (F := F) hS k e
  rw [hmul, phi_scal]
  have : (∏ t, (if t = t0 then (-1 : F) else 1) ^ k t) = -1 := by
    rw [Finset.prod_eq_single t0 (fun t _ h => by simp [h]) (by simp)]
    simp only [if_true]
    exact Odd.neg_one_pow (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp ht0))
  rw [this, neg_one_smul, neg_mul, one_mul]

theorem det_sign (t0 t : Fin s) : ((if t = t0 then (-1 : F) else 1) • (1 : Matrix (Fin 2) (Fin 2) F)).det = 1 := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  split_ifs <;> simp

theorem sep_blocks (hS : SymmetricPowerBlockAlgebra) {I : Type} [Fintype I] (t0 : Fin s) (ht0 : ¬ 2 ∣ k t0) (u : I → F) (hu : ∀ i, u i ≠ 0)
    (Λ : I → Matrix (Fin D) (Fin D) F)
    (h : ∀ z : I → Fin s → Matrix (Fin 2) (Fin 2) F, (∀ i t, (z i t).det = 1) → ∑ i, u i * pair (Λ i) (phi k e (z i)) = 0)
    (i : I) : Λ i = 0 := by
  refine key (k := k) (e := e) hS (Λ i) fun y hy => ?_
  let m : Fin s → Matrix (Fin 2) (Fin 2) F := fun t => (if t = t0 then (-1 : F) else 1) • (1 : Matrix (Fin 2) (Fin 2) F)
  have hz : ∀ w : Fin s → Matrix (Fin 2) (Fin 2) F, (∀ t, (w t).det = 1) →
      u i * pair (Λ i) (phi k e w) + ∑ j ∈ Finset.univ.erase i, u j * pair (Λ j) (phi k e 1) = 0 := by
    intro w hw
    have := h (Function.update 1 i w) (fun j t => by
      by_cases hj : j = i
      · subst hj; simp [hw t]
      · simp [hj])
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at this
    rw [Function.update_self] at this
    refine Eq.trans ?_ this
    refine congrArg (HAdd.hAdd _) ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Pi.one_apply]
  have h1 := hz y hy
  have h2 := hz (m * y) (fun t => by rw [Pi.mul_apply, Matrix.det_mul, det_sign, hy t, one_mul])
  rw [phi_sign hS t0 ht0, pair_neg] at h2
  have h3 : u i * (2 * pair (Λ i) (phi k e y)) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 (hu i)
  · rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 two_ne_zero
    · exact h5
end sep

end DeRhamReciprocity.F.BlockFamilyCore.BlockSignSeparation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyCore.PolynomialConjugateUniqueness
open DeRhamReciprocity.F.BlockFamilyCore.BlockPairIdentity DeRhamReciprocity.F.BlockFamilyCore.BlockSignSeparation

variable {p : ℕ} [Fact p.Prime]

def poly {I : Type} [Fintype I] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))
    (Λ : I → Matrix (Fin D) (Fin D) (Ql p)) : MvPolynomial (((I × Fin s) × Fin 2 × Fin 2) ⊕ I) (Ql p) :=
  ∑ i, MvPolynomial.X (Sum.inr i) * ∑ a, ∑ b, MvPolynomial.C (Λ i a b) *
    ∏ t, DeRhamReciprocity.F.symMat (k t) (fun r c => MvPolynomial.X (Sum.inl ((i, t), r, c))) (e a t) (e b t)

theorem eval_poly (hS : SymmetricPowerBlockAlgebra) {I : Type} [Fintype I] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))
    (Λ : I → Matrix (Fin D) (Fin D) (Ql p)) (x : (((I × Fin s) × Fin 2 × Fin 2) ⊕ I) → Ql p) :
    MvPolynomial.eval x (poly k e Λ) =
      ∑ i, x (Sum.inr i) * pair (Λ i) (phi k e fun t r c => x (Sum.inl ((i, t), r, c))) := by
  obtain ⟨-, -, hmap⟩ := unpack (F := Ql p) hS k e
  simp only [poly, pair, phi, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg (HMul.hMul _) ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine congrArg (HMul.hMul _) ?_
  refine Finset.prod_congr rfl fun t _ => ?_
  have h1 := congrFun (congrFun (hmap _ (MvPolynomial.eval x) (k t)
    (fun r c => (MvPolynomial.X (Sum.inl ((i, t), r, c)) : MvPolynomial (((I × Fin s) × Fin 2 × Fin 2) ⊕ I) (Ql p))))
    (e a t)) (e b t)
  refine h1.trans ?_
  exact congrArg (fun m => DeRhamReciprocity.F.symMat (k t) m (e a t) (e b t)) (by funext r c; exact MvPolynomial.eval_X _)

theorem one_mem_cyclotomicTowerGal (K : Fld) : (1 : G) ∈ CyclotomicTowerGalois p K := ⟨one_mem _, by
  simp only [AutomorphyLiftingStatement.eps]
  rw [show (1 : G).toRingEquiv = 1 from rfl]
  simp⟩

theorem le_gal {L M : Fld} (hG : GalOver L M) : Gal M ≤ Gal L := by
  intro g hg
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x (hG.1 hx)

theorem conj_gal {L M : Fld} (hG : GalOver L M) {s g : G} (hs : s ∈ Gal L) (hg : g ∈ Gal M) : s⁻¹ * g * s ∈ Gal M := by
  simpa using hG.2 s⁻¹ (inv_mem hs) g hg

theorem uniq {L M : Fld} {I : Type} {σ : I → G} (hG : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ) {g : G} (hg : g ∈ Gal M) {i j : I}
    (h : (σ i)⁻¹ * g * σ j ∈ Gal M) : i = j := by
  have hx : g * σ j ∈ Gal L := mul_mem (le_gal hG hg) (hR.1 j)
  obtain ⟨i0, -, hu⟩ := hR.2 _ hx
  have h1 := hu i (show (σ i)⁻¹ * (g * σ j) ∈ Gal M by rw [← mul_assoc]; exact h)
  have h2 := hu j (show (σ j)⁻¹ * (g * σ j) ∈ Gal M by rw [← mul_assoc]; exact conj_gal hG (hR.1 j) hg)
  rw [h1, h2]


end DeRhamReciprocity.F.BlockFamilyCore.PolynomialConjugateUniqueness
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyCore.BlockDiagonalEntries
open DeRhamReciprocity.F.BlockFamilyCore.BlockPairIdentity DeRhamReciprocity.F.BlockFamilyCore.BlockSignSeparation DeRhamReciprocity.F.BlockFamilyCore.PolynomialConjugateUniqueness

variable {p : ℕ} [Fact p.Prime]

theorem sum_re {R : Type} [AddCommMonoid R] {I : Type} [Fintype I] {N D : ℕ} (eB : Fin N ≃ I × Fin D) (f : Fin N → R) :
    ∑ u, f u = ∑ i, ∑ a, f (eB.symm (i, a)) := by
  rw [← eB.symm.sum_comp f, Fintype.sum_prod_type]

theorem entry (hS : SymmetricPowerBlockAlgebra) {s D N : ℕ} {L M : Fld} {I : Type} [Fintype I] {σ : I → G} {Y : Fin s → Rep 2 (Ol p)}
    {θ : G → (Ol p)ˣ} {k : Fin s → ℕ} {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {eB : Fin N ≃ I × Fin D}
    {Z : Rep D (Ol p)} {B : Rep N (Ol p)} (hG : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ) (hP : IsPrd (Gal M) θ Y k eZ Z)
    (hI : IsInducedInBasis L M σ eB Z B) {g : G} (hg : g ∈ Gal M) (i : I) (a : Fin D) (j : I) (b : Fin D) :
    (gen B g).val (eB.symm (i, a)) (eB.symm (j, b)) = if j = i then
      ((conjugateCharacters σ θ i g : Ol p) : Ql p) * ∏ t, DeRhamReciprocity.F.symMat (k t) (gen (fam σ Y (i, t)) g).val (eZ a t) (eZ b t) else 0 := by
  obtain ⟨-, -, hmap⟩ := unpack (F := Ql p) hS k eZ
  show algebraMap (Ol p) (Ql p) ((B g).val (eB.symm (i, a)) (eB.symm (j, b))) = _
  rw [hI g (le_gal hG hg)]
  simp only [Equiv.apply_symm_apply]
  split_ifs with h1 h2 h2
  · subst h2
    rw [hP _ h1, map_mul, map_prod]
    refine congrArg (HMul.hMul _) (Finset.prod_congr rfl fun t _ => ?_)
    exact congrFun (congrFun (hmap (Ol p) (algebraMap (Ol p) (Ql p)) (k t) (Y t _).val) _) _
  · exact absurd (uniq hG hR hg h1).symm h2
  · subst h2
    exact absurd (conj_gal hG (hR.1 j) hg) h1
  · exact map_zero _

theorem block (hS : SymmetricPowerBlockAlgebra) {s D N : ℕ} {L M : Fld} {I : Type} [Fintype I] {σ : I → G} {Y : Fin s → Rep 2 (Ol p)}
    {θ : G → (Ol p)ˣ} {k : Fin s → ℕ} {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {eB : Fin N ≃ I × Fin D}
    {Z : Rep D (Ol p)} {B : Rep N (Ol p)} (hG : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ) (hP : IsPrd (Gal M) θ Y k eZ Z)
    (hI : IsInducedInBasis L M σ eB Z B) (c : Matrix (Fin N) (Fin N) (Ql p)) {g : G} (hg : g ∈ Gal M) :
    ∑ u, ∑ v, c u v * (gen B g).val u v = ∑ i, ((conjugateCharacters σ θ i g : Ol p) : Ql p) *
      pair (fun a b => c (eB.symm (i, a)) (eB.symm (i, b))) (phi k eZ fun t => (gen (fam σ Y (i, t)) g).val) := by
  rw [sum_re eB]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pair, phi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_re eB, Finset.sum_eq_single i (fun j _ hj => by simp [entry hS hG hR hP hI hg, hj]) (by simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [entry hS hG hR hP hI hg, if_pos rfl]
  ring

theorem diag (hS : SymmetricPowerBlockAlgebra) {s D N : ℕ} {L M : Fld} {I : Type} [Fintype I] {σ : I → G} {Y : Fin s → Rep 2 (Ol p)}
    {θ : G → (Ol p)ˣ} {k : Fin s → ℕ} {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {eB : Fin N ≃ I × Fin D}
    {Z : Rep D (Ol p)} {B : Rep N (Ol p)} (hG : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ) (hP : IsPrd (Gal M) θ Y k eZ Z)
    (hI : IsInducedInBasis L M σ eB Z B) (hfM : FiniteDimensional ℚ M) (hY : ∀ t, IsRep (Gal M) (Y t))
    (hodd : ∃ t, ¬ 2 ∣ k t) (hJ : IsJointlyZariskiDense M (fam σ Y) (conjugateCharacters σ θ)) (c : Matrix (Fin N) (Fin N) (Ql p))
    (hc : ∀ g ∈ CyclotomicTowerGalois p M, ∑ u, ∑ v, c u v * (gen B g).val u v = 0) (i : I) (a b : Fin D) :
    c (eB.symm (i, a)) (eB.symm (i, b)) = 0 := by
  obtain ⟨t0, ht0⟩ := hodd
  let Λ : I → Matrix (Fin D) (Fin D) (Ql p) := fun i a b => c (eB.symm (i, a)) (eB.symm (i, b))
  have hvan : ∀ g ∈ CyclotomicTowerGalois p (M ⊔ M), MvPolynomial.eval (DeRhamReciprocity.F.cz (fam σ Y) (conjugateCharacters σ θ) g 1) (poly k eZ Λ) = 0 := by
    intro g hg
    rw [sup_idem] at hg
    rw [eval_poly hS, ← hc g hg, block hS hG hR hP hI c hg.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [DeRhamReciprocity.F.cz, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Matrix.mul_one]
    try rfl
  have hY1 : ∀ t, Y t 1 = 1 := fun t => by
    have := (hY t).1 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    simpa using this
  have hgen1 : ∀ i t, (gen (fam σ Y (i, t)) 1).val = 1 := fun i t => by
    show (Matrix.GeneralLinearGroup.map _ (Y t ((σ i)⁻¹ * 1 * σ i))).val = 1
    rw [mul_one, inv_mul_cancel, hY1, map_one]
    rfl
  have hJ1 := hJ M hfM _ hvan 1 (by rw [sup_idem]; exact one_mem_cyclotomicTowerGal M)
  have hu : ∀ i, ((conjugateCharacters σ θ i 1 : Ol p) : Ql p) ≠ 0 := fun i h => (conjugateCharacters σ θ i 1).ne_zero (by exact_mod_cast h)
  have hsep := sep_blocks (k := k) (e := eZ) hS t0 ht0 _ hu Λ (fun z hz => by
    have := hJ1 (fun q => z q.1 q.2) (fun q => hz q.1 q.2)
    rw [eval_poly hS] at this
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [DeRhamReciprocity.F.cz, Sum.elim_inl, Sum.elim_inr, hgen1, Matrix.one_mul]
    try rfl) i
  exact congrFun (congrFun hsep a) b

end DeRhamReciprocity.F.BlockFamilyCore.BlockDiagonalEntries
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyCore.TraceVanishing
open DeRhamReciprocity.F.BlockFamilyCore.BlockPairIdentity DeRhamReciprocity.F.BlockFamilyCore.PolynomialConjugateUniqueness DeRhamReciprocity.F.BlockFamilyCore.BlockDiagonalEntries

variable {p : ℕ} [Fact p.Prime]

theorem tr_eq {N : ℕ} (c X : Matrix (Fin N) (Fin N) (Ql p)) : ∑ u, ∑ v, c u v * X u v = (cᵀ * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem van (hS : SymmetricPowerBlockAlgebra) {s D N : ℕ} {L M : Fld} {I : Type} [Fintype I] {σ : I → G} {Y : Fin s → Rep 2 (Ol p)}
    {θ : G → (Ol p)ˣ} {k : Fin s → ℕ} {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {eB : Fin N ≃ I × Fin D}
    {Z : Rep D (Ol p)} {B : Rep N (Ol p)} (hG : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ) (hP : IsPrd (Gal M) θ Y k eZ Z)
    (hI : IsInducedInBasis L M σ eB Z B) (hfM : FiniteDimensional ℚ M)
    (hcyc : ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M) (hB : IsRep (Gal L) B) (hY : ∀ t, IsRep (Gal M) (Y t))
    (hodd : ∃ t, ¬ 2 ∣ k t) (hJ : IsJointlyZariskiDense M (fam σ Y) (conjugateCharacters σ θ)) (c : Matrix (Fin N) (Fin N) (Ql p))
    (hc : ∀ g ∈ CyclotomicTowerGalois p L, ∑ u, ∑ v, c u v * (gen B g).val u v = 0) : c = 0 := by
  have key : ∀ i a j b, c (eB.symm (i, a)) (eB.symm (j, b)) = 0 := by
    intro i a j b
    obtain ⟨h, hh, hm⟩ := hcyc (σ i * (σ j)⁻¹) (mul_mem (hR.1 i) (inv_mem (hR.1 j)))
    have hij : (σ i)⁻¹ * h * σ j ∈ Gal M := by
      have := conj_gal hG (hR.1 j) (inv_mem hm)
      have e1 : (σ i)⁻¹ * h * σ j = (σ j)⁻¹ * (h⁻¹ * (σ i * (σ j)⁻¹))⁻¹ * σ j := by group
      rw [e1]
      exact this
    set Bh := (gen B h).val with hBh
    set c' : Matrix (Fin N) (Fin N) (Ql p) := Bhᵀ * c with hc'def
    have hc' : ∀ g ∈ CyclotomicTowerGalois p M, ∑ u, ∑ v, c' u v * (gen B g).val u v = 0 := by
      intro g hg
      have hhg : h * g ∈ CyclotomicTowerGalois p L := (DeRhamReciprocity.F.CyclotomicIrreducibilityIff.hSub p L).mul_mem hh ⟨le_gal hG hg.1, hg.2⟩
      have hmul : (gen B (h * g)).val = Bh * (gen B g).val := by
        show (Matrix.GeneralLinearGroup.map _ (B (h * g))).val =
          (Matrix.GeneralLinearGroup.map _ (B h)).val * (Matrix.GeneralLinearGroup.map _ (B g)).val
        rw [hB.1 h hh.1 g (le_gal hG hg.1), map_mul, Units.val_mul]
      have := hc _ hhg
      rw [tr_eq, hmul, ← Matrix.mul_assoc] at this
      rw [tr_eq, hc'def, Matrix.transpose_mul, Matrix.transpose_transpose]
      exact this
    have hd := fun a' => diag hS hG hR hP hI hfM hY hodd hJ c' hc' j a' b
    let x : Fin D → Ql p := fun a'' => c (eB.symm (i, a'')) (eB.symm (j, b))
    have hx : Matrix.vecMul x (gen Z ((σ i)⁻¹ * h * σ j)).val = 0 := by
      funext a'
      have := hd a'
      simp only [hc'def, Matrix.mul_apply, Matrix.transpose_apply] at this
      rw [sum_re eB, Finset.sum_eq_single i ?_ (by simp)] at this
      · simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
        refine Eq.trans ?_ this
        refine Finset.sum_congr rfl fun a'' _ => ?_
        have hBe : Bh (eB.symm (i, a'')) (eB.symm (j, a')) = (gen Z ((σ i)⁻¹ * h * σ j)).val a'' a' := by
          show algebraMap (Ol p) (Ql p) ((B h).val _ _) = _
          rw [hI h hh.1]
          simp only [Equiv.apply_symm_apply, if_pos hij]
          rfl
        rw [hBe]
        simp only [x]
        ring
      · intro i'' _ hi''
        refine Finset.sum_eq_zero fun a'' _ => ?_
        have hz : Bh (eB.symm (i'', a'')) (eB.symm (j, a')) = 0 := by
          show algebraMap (Ol p) (Ql p) ((B h).val _ _) = 0
          rw [hI h hh.1]
          simp only [Equiv.apply_symm_apply]
          rw [if_neg, map_zero]
          intro h2
          apply hi''
          have hx : h * σ j ∈ Gal L := mul_mem hh.1 (hR.1 j)
          obtain ⟨i0, -, hu⟩ := hR.2 _ hx
          rw [hu i'' (show (σ i'')⁻¹ * (h * σ j) ∈ Gal M by rw [← mul_assoc]; exact h2),
            hu i (show (σ i)⁻¹ * (h * σ j) ∈ Gal M by rw [← mul_assoc]; exact hij)]
        rw [hz, zero_mul]
    have hx0 : x = 0 := by
      have := congrArg (fun v => Matrix.vecMul v (gen Z ((σ i)⁻¹ * h * σ j))⁻¹.val) hx
      simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at this
      rwa [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one] at this
    exact congrFun hx0 a
  ext u v
  have := key (eB u).1 (eB u).2 (eB v).1 (eB v).2
  simpa using this

end DeRhamReciprocity.F.BlockFamilyCore.TraceVanishing
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyCore
open DeRhamReciprocity.F.BlockFamilyCore.TraceVanishing

theorem coIrr_holds : CoIrr := by
  intro hS p s D N _ L M I _ σ Y θ k eZ eB Z B _ hfM hG hR hcyc hP hI hB _ hY _ hodd hJ
  unfold IsIrreducibleOnCyclotomicTower Spans
  by_contra hne
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  let c : Matrix (Fin N) (Fin N) (Ql p) := fun u v => f (Matrix.single u v 1)
  have hfX : ∀ X, f X = ∑ u, ∑ v, c u v * X u v := by
    intro X
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : Matrix.single u v (X u v) = X u v • Matrix.single u v (1 : Ql p) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, smul_eq_mul, mul_comm]
  have hc : c = 0 := van hS hG hR hP hI hfM hcyc hB hY hodd hJ c fun g hg => by
    rw [← hfX]
    exact hle (Submodule.subset_span ⟨g, hg, rfl⟩)
  apply hf0
  refine LinearMap.ext fun X => ?_
  rw [hfX]
  simp [hc]

end DeRhamReciprocity.F.BlockFamilyCore

end
end
