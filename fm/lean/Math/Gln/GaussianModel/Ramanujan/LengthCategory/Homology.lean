import Gln.GaussianModel.Ramanujan.LengthCategory.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.SuccPred
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Order.Field.Power
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits

def altSum (a : ℤ → ℝ) : ℝ := ∑ᶠ j, (-1) ^ j * a j

section
variable {a b c : ℤ → ℝ}

theorem altSum_eq_sum {s : Finset ℤ} (h : ∀ j ∉ s, a j = 0) : altSum a = ∑ j ∈ s, (-1) ^ j * a j :=
  finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 fun j hj => by simp [h j hj])

theorem altSum_add (ha : a.support.Finite) (hb : b.support.Finite) : altSum (fun j => a j + b j) = altSum a + altSum b := by
  simp only [altSum, mul_add]
  exact finsum_add_distrib (ha.subset (Function.support_mul_subset_right ..)) (hb.subset (Function.support_mul_subset_right ..))

theorem altSum_const_mul (r : ℝ) (a : ℤ → ℝ) : altSum (fun j => r * a j) = r * altSum a := by
  simp only [altSum, mul_finsum, mul_left_comm]

theorem altSum_shift (a : ℤ → ℝ) (n : ℤ) : altSum (fun j => a (j + n)) = (-1) ^ n * altSum a := by
  rw [altSum, altSum, ← finsum_comp_equiv (Equiv.addRight n) (f := fun j => (-1) ^ j * a j), mul_finsum]
  refine finsum_congr fun j => ?_
  have : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by simp [← mul_zpow]
  rw [Equiv.coe_addRight, zpow_add₀ (by simp)]; linear_combination -((-1) ^ j * a (j + n)) * this

theorem abs_altSum_le (ha : a.support.Finite) (h : ∀ j, 0 ≤ a j) : |altSum a| ≤ ∑ᶠ j, a j := by
  rw [altSum_eq_sum (s := ha.toFinset) (by simp), finsum_eq_sum a ha]
  exact (Finset.abs_sum_le_sum_abs ..).trans (by simp [abs_of_nonneg (h _), abs_neg_one_zpow])

def LongExact (a b c : ℤ → ℝ) : Prop :=
  ∃ x y z : ℤ → ℝ, ∀ j, 0 ≤ x j ∧ 0 ≤ y j ∧ 0 ≤ z j ∧ a (j + 1) = z j + x (j + 1) ∧ b j = x j + y j ∧ c j = y j + z j

namespace LongExact

theorem rotate (h : LongExact a b c) : LongExact b c fun j => a (j + 1) := by
  obtain ⟨x, y, z, h⟩ := h
  exact ⟨y, z, fun j => x (j + 1), fun j => by have := h j; have := h (j + 1); tauto⟩

theorem le₂ (h : LongExact a b c) (j : ℤ) : 0 ≤ b j ∧ b j ≤ a j + c j := by
  obtain ⟨x, y, z, h⟩ := h
  have := h j; have := h (j - 1); rw [sub_add_cancel] at this; grind

theorem le₃ (h : LongExact a b c) (j : ℤ) : 0 ≤ c j ∧ c j ≤ b j + a (j + 1) := h.rotate.le₂ j
theorem le₁ (h : LongExact a b c) (j : ℤ) : 0 ≤ a j ∧ a j ≤ c (j - 1) + b j := by simpa using h.rotate.le₃ (j - 1)

theorem finite₂ (h : LongExact a b c) (ha : a.support.Finite) (hc : c.support.Finite) : b.support.Finite :=
  (ha.union hc).subset fun j => by have := h.le₂ j; simp only [Function.mem_support, Set.mem_union]; grind

theorem finsum_le (h : LongExact a b c) (ha : a.support.Finite) (hc : c.support.Finite) : ∑ᶠ j, b j ≤ ∑ᶠ j, a j + ∑ᶠ j, c j := by
  rw [← finsum_add_distrib ha hc]
  exact finsum_le_finsum (h.finite₂ ha hc) ((ha.union hc).subset (Function.support_add ..)) fun j => (h.le₂ j).2

theorem altSum_eq (h : LongExact a b c) (ha : a.support.Finite) (hc : c.support.Finite) : altSum b = altSum a + altSum c := by
  have hb := h.finite₂ ha hc
  obtain ⟨x, y, z, h⟩ := h
  have hx : x.support.Finite := hb.subset fun j => by have := h j; simp only [Function.mem_support]; clear h; grind
  have hy : y.support.Finite := hb.subset fun j => by have := h j; simp only [Function.mem_support]; clear h; grind
  have hz : z.support.Finite := hc.subset fun j => by have := h j; simp only [Function.mem_support]; clear h; grind
  have := altSum_shift a 1
  rw [funext fun j => (h j).2.2.2.1, altSum_add (b := fun j => x (j + 1)) hz (hx.preimage (add_left_injective 1).injOn), altSum_shift] at this
  rw [funext fun j => (h j).2.2.2.2.1, funext fun j => (h j).2.2.2.2.2, altSum_add hx hy, altSum_add hy hz]
  linarith

end LongExact
end

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] {W X Y Z : C} {ι : Type*} {s : ComplexShape ι}

namespace IsAdditive
variable {ν : C → ℝ} (h : IsAdditive ν)
include h

theorem of_exact {S : ShortComplex C} (e : S.Exact) : ν S.X₂ = ν (image S.f) + ν (image S.g) := by
  linarith [h.homology S, h.of_isZero (S.exact_iff_isZero_homology.1 e)]

theorem complex (K : HomologicalComplex C s) {i j k : ι} (hi : s.prev j = i) (hk : s.next j = k) :
    ν (K.homology j) = ν (K.X j) - ν (image (K.d i j)) - ν (image (K.d j k)) := by subst hi hk; exact h.homology (K.sc j)

theorem sum_homology (K : CochainComplex C ℤ) {m n : ℤ} (hn : m ≤ n) :
    ∑ j ∈ .Ico m n, (-1) ^ j * ν (K.homology j) = ∑ j ∈ .Ico m n, (-1) ^ j * ν (K.X j)
      - (-1) ^ m * ν (image (K.d (m - 1) m)) + (-1) ^ n * ν (image (K.d (n - 1) n)) := by
  induction n, hn using Int.leInduction with
  | base => simp
  | succ n hn ih =>
    rw [← Finset.insert_Ico_right_eq_Ico_add_one hn, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih,
      h.complex K (i := n - 1) (k := n + 1) (by simp) (by simp), add_sub_cancel_right, zpow_add_one₀ (by simp)]
    ring

theorem altSum_homology (K : CochainComplex C ℤ) {m n : ℤ} (b : ∀ j, j < m ∨ n < j → IsZero (K.X j)) :
    altSum (fun j => ν (K.homology j)) = altSum fun j => ν (K.X j) := by
  have z (j) (hj : j ∉ Finset.Ico (m - 1) (max m n + 1)) : IsZero (K.X j) := b j (by rw [Finset.mem_Ico] at hj; omega)
  rw [altSum_eq_sum fun j hj => h.of_isZero (z j hj),
    altSum_eq_sum (a := fun j => ν (K.homology j)) fun j hj => h.of_isZero ((K.sc j).isZero_homology_of_isZero_X₂ (z j hj)),
    h.sum_homology K (by omega), h.of_isZero (.of_mono (image.ι (K.d _ (m - 1))) (b _ (by omega))),
    h.of_isZero (.of_mono (image.ι (K.d _ (max m n + 1))) (b _ (by omega)))]
  ring

variable (p : ∀ X, 0 ≤ ν X)
include p

theorem longExact {A B E : ℤ → C} {f : ∀ j, A j ⟶ B j} {g : ∀ j, B j ⟶ E j} {δ : ∀ j, E j ⟶ A (j + 1)}
    {w₁ : ∀ j, δ j ≫ f (j + 1) = 0} {w₂ : ∀ j, f j ≫ g j = 0} {w₃ : ∀ j, g j ≫ δ j = 0} (e₁ : ∀ j, (ShortComplex.mk _ _ (w₁ j)).Exact)
    (e₂ : ∀ j, (ShortComplex.mk _ _ (w₂ j)).Exact) (e₃ : ∀ j, (ShortComplex.mk _ _ (w₃ j)).Exact) :
    LongExact (fun j => ν (A j)) (fun j => ν (B j)) fun j => ν (E j) :=
  ⟨fun j => ν (image (f j)), fun j => ν (image (g j)), fun j => ν (image (δ j)),
    fun j => ⟨p _, p _, p _, h.of_exact (e₁ j), h.of_exact (e₂ j), h.of_exact (e₃ j)⟩⟩

theorem longExact_complex {S : ShortComplex (CochainComplex C ℤ)} (e : S.ShortExact) :
    LongExact (fun j => ν (S.X₁.homology j)) (fun j => ν (S.X₂.homology j)) fun j => ν (S.X₃.homology j) :=
  h.longExact p (f := fun j => HomologicalComplex.homologyMap S.f j) (fun j => e.homology_exact₁ j _ rfl) e.homology_exact₂ fun j => e.homology_exact₃ j _ rfl

open Pretriangulated in
theorem longExact_triangle {𝒯 : Type*} [Category 𝒯] [HasShift 𝒯 ℤ] [HasZeroObject 𝒯] [Preadditive 𝒯] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive]
    [Pretriangulated 𝒯] (F : 𝒯 ⥤ C) [F.ShiftSequence ℤ] [F.IsHomological] {T : Triangle 𝒯} (hT : T ∈ distTriang 𝒯) :
    LongExact (fun j => ν ((F.shift j).obj T.obj₁)) (fun j => ν ((F.shift j).obj T.obj₂)) fun j => ν ((F.shift j).obj T.obj₃) :=
  h.longExact p (f := fun j => (F.shift j).map T.mor₁) (fun j => F.homologySequence_exact₁ T hT j _ rfl) (F.homologySequence_exact₂ T hT)
    fun j => F.homologySequence_exact₃ T hT j _ rfl

end IsAdditive

variable [SemiLength C] [SemiLength D]

theorem len_homology_le (S : ShortComplex C) : len S.homology ≤ len S.X₂ := by linarith [len_homology S, rank_nonneg S.f, rank_nonneg S.g]
theorem len_homology_le' (K : HomologicalComplex C s) (j : ι) : len (K.homology j) ≤ len (K.X j) := len_homology_le (K.sc j)

theorem len_homology' (K : HomologicalComplex C s) {i j k : ι} (hi : s.prev j = i) (hk : s.next j = k) :
    len (K.homology j) = len (K.X j) - rank (K.d i j) - rank (K.d j k) := isAdditive_len.complex K hi hk

theorem rank_le_of_mono {f : W ⟶ X} {g : Y ⟶ Z} (a : W ⟶ Y) (b : X ⟶ Z) [Mono b] (w : f ≫ b = a ≫ g) : rank f ≤ rank g := by
  rw [← rank_comp_mono f b, w]; exact rank_comp_le_right ..

theorem rank_le_of_epi {f : W ⟶ X} {g : Y ⟶ Z} (a : W ⟶ Y) (b : X ⟶ Z) [Epi a] (w : f ≫ b = a ≫ g) : rank g ≤ rank f := by
  rw [← rank_epi_comp a g, ← w]; exact rank_comp_le_left ..

theorem rank_τ₁_add_τ₃_le {S T : ShortComplex C} (φ : S ⟶ T) [Epi S.g] [Mono T.f] : rank φ.τ₁ + rank φ.τ₃ ≤ rank φ.τ₂ := by
  simpa [← φ.comm₁₂, φ.comm₂₃] using rank_frobenius S.f φ.τ₂ T.g

theorem rank_homologyMap_le {S T : ShortComplex C} (φ : S ⟶ T) : rank (ShortComplex.homologyMap φ) ≤ rank φ.τ₂ :=
  (rank_le_of_epi _ _ (ShortComplex.homologyπ_naturality φ).symm).trans (rank_le_of_mono _ _ (ShortComplex.cyclesMap_i φ))

theorem rank_homologyMap_le' {K L : HomologicalComplex C s} (φ : K ⟶ L) (j : ι) :
    rank (HomologicalComplex.homologyMap φ j) ≤ rank (φ.f j) := rank_homologyMap_le _

section
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {c : ℝ} [Scales F c]

theorem len_homology_map (S : ShortComplex C) : len (S.map F).homology = c * len S.homology := by
  rw [len_congr (S.mapHomologyIso F), len_obj F]

theorem len_homology_map' (K : HomologicalComplex C s) (j : ι) :
    len (((F.mapHomologicalComplex s).obj K).homology j) = c * len (K.homology j) := len_homology_map F (K.sc j)
end

def isoError (f : X ⟶ Y) : ℝ := len (kernel f) + len (cokernel f)

theorem isoError_eq (f : X ⟶ Y) : isoError f = len X + len Y - 2 * rank f := by rw [isoError, len_kernel, len_cokernel]; ring
@[simp] theorem isoError_nonneg (f : X ⟶ Y) : 0 ≤ isoError f := add_nonneg (len_nonneg _) (len_nonneg _)
@[simp] theorem isoError_of_isIso (f : X ⟶ Y) [IsIso f] : isoError f = 0 := by linarith [isoError_eq f, rank_of_mono f, rank_of_epi f]

theorem abs_len_sub_le (f : X ⟶ Y) : |len X - len Y| ≤ isoError f := by
  rw [isoError_eq, abs_le]; constructor <;> linarith [rank_le_src f, rank_le_tgt f]

theorem isoError_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) : isoError (f ≫ g) ≤ isoError f + isoError g := by
  simp only [isoError_eq]; linarith [rank_sylvester f g]

theorem isoError_left_le (f : X ⟶ Y) (g : Y ⟶ Z) : isoError f ≤ isoError (f ≫ g) + isoError g := by
  simp only [isoError_eq]; linarith [rank_comp_le_left f g, rank_le_tgt g]

theorem isoError_right_le (f : X ⟶ Y) (g : Y ⟶ Z) : isoError g ≤ isoError (f ≫ g) + isoError f := by
  simp only [isoError_eq]; linarith [rank_comp_le_right f g, rank_le_src f]

theorem isoError_le_add_rank (f g : X ⟶ Y) : isoError f ≤ isoError g + 2 * rank (f - g) := by
  simp only [isoError_eq]; linarith [(abs_le.1 (abs_rank_sub_le f g)).1]

@[simp] theorem isoError_biprod_map (f : W ⟶ X) (g : Y ⟶ Z) : isoError (biprod.map f g) = isoError f + isoError g := by
  simp only [isoError_eq, len_biprod, rank_biprod_map]; ring

theorem isoError_map (F : C ⥤ D) [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] {c : ℝ} [Scales F c] (f : X ⟶ Y) :
    isoError (F.map f) = c * isoError f := by simp only [isoError_eq, rank_map F, len_obj F]; ring

theorem isoError_eq_zero_iff {C : Type*} [Category C] [Abelian C] [Length C] {X Y : C} {f : X ⟶ Y} : isoError f = 0 ↔ IsIso f :=
  ⟨fun h => (isIso_iff_rank f).2 (by constructor <;> linarith [isoError_eq f, rank_le_src f, rank_le_tgt f]), fun _ => by simp⟩

end RamanujanBound
