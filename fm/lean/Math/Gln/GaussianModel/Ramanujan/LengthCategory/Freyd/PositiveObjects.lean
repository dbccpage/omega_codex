import Gln.GaussianModel.Ramanujan.LengthCategory.Basic

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits ZeroObject
variable {C : Type*} [Category C] [Abelian C] {ν : C → ℝ} {X Y : C} {c : ℝ}

def nuPlus (ν : C → ℝ) (X : C) : ℝ := sSup {r | ∃ (A : C) (i : A ⟶ X), Mono i ∧ ν A = r}

def nuMinus (ν : C → ℝ) (X : C) : ℝ := nuPlus ν X - ν X

def NuPositive (ν : C → ℝ) (X : C) : Prop := ∀ (Q : C) (p : X ⟶ Q), Epi p → 0 ≤ ν Q

structure IsEuler (ν : C → ℝ) : Prop where
  additive : IsAdditive ν
  bounded (X : C) : ∃ c, ∀ (A : C) (i : A ⟶ X), Mono i → ν A ≤ c

omit [Abelian C] in
theorem nuPlus_le (h : ∀ (A : C) (i : A ⟶ X), Mono i → ν A ≤ c) : nuPlus ν X ≤ c :=
  csSup_le ⟨_, X, 𝟙 X, inferInstance, rfl⟩ fun _ ⟨A, i, m, e⟩ => e ▸ h A i m

omit [Abelian C] in
theorem NuPositive.of_epi (h : NuPositive ν X) (p : X ⟶ Y) [Epi p] : NuPositive ν Y := fun Q q _ => h Q (p ≫ q) inferInstance

omit [Abelian C] in
theorem NuPositive.nonneg (h : NuPositive ν X) : 0 ≤ ν X := h X (𝟙 X) inferInstance

namespace IsEuler
variable (h : IsEuler ν)
include h

theorem le_plus (i : Y ⟶ X) [Mono i] : ν Y ≤ nuPlus ν X :=
  have ⟨c, b⟩ := h.bounded X
  le_csSup ⟨c, fun _ ⟨A, i, m, e⟩ => e ▸ b A i m⟩ ⟨Y, i, ‹_›, rfl⟩

theorem plus_nonneg (X : C) : 0 ≤ nuPlus ν X := h.additive.of_isZero (isZero_zero C) ▸ h.le_plus (0 : 0 ⟶ X)
theorem minus_nonneg (X : C) : 0 ≤ nuMinus ν X := sub_nonneg.2 (h.le_plus (𝟙 X))

theorem neg_le_minus (p : X ⟶ Y) [Epi p] : -ν Y ≤ nuMinus ν X := by
  rw [nuMinus]; linarith [h.le_plus (kernel.ι p), h.additive.of_epi p]

theorem minus_le (b : ∀ (Q : C) (p : X ⟶ Q), Epi p → -ν Q ≤ c) : nuMinus ν X ≤ c :=
  sub_le_iff_le_add.2 <| nuPlus_le fun _ i _ => by linarith [b _ (cokernel.π i) inferInstance, h.additive.of_mono i]

theorem plus_le_of_mono (i : X ⟶ Y) [Mono i] : nuPlus ν X ≤ nuPlus ν Y := nuPlus_le fun _ j _ => h.le_plus (j ≫ i)
theorem minus_le_of_epi (p : X ⟶ Y) [Epi p] : nuMinus ν Y ≤ nuMinus ν X := h.minus_le fun _ q _ => h.neg_le_minus (p ≫ q)
theorem plus_congr (e : X ≅ Y) : nuPlus ν X = nuPlus ν Y := (h.plus_le_of_mono e.hom).antisymm (h.plus_le_of_mono e.inv)
theorem minus_congr (e : X ≅ Y) : nuMinus ν X = nuMinus ν Y := (h.minus_le_of_epi e.inv).antisymm (h.minus_le_of_epi e.hom)

theorem plus_of_isZero (z : IsZero X) : nuPlus ν X = 0 :=
  (nuPlus_le fun _ i _ => (h.additive.of_isZero (z.of_mono i)).le).antisymm (h.plus_nonneg X)

theorem minus_of_isZero (z : IsZero X) : nuMinus ν X = 0 := by rw [nuMinus, h.plus_of_isZero z, h.additive.of_isZero z, sub_zero]

theorem plus_le_kernel (f : X ⟶ Y) : nuPlus ν X ≤ nuPlus ν (kernel f) + nuPlus ν Y := nuPlus_le fun _ i _ => by
  linarith [h.additive.kernel (i ≫ f), h.le_plus (image.ι (i ≫ f)), h.le_plus (kernel.lift f (kernel.ι (i ≫ f) ≫ i) (by simp))]

theorem plus_le_add {S : ShortComplex C} (e : S.ShortExact) : nuPlus ν S.X₂ ≤ nuPlus ν S.X₁ + nuPlus ν S.X₃ := by
  rw [h.plus_congr (X := S.X₁) (Y := kernel S.g) (e.fIsKernel.conePointUniqueUpToIso (limit.isLimit _))]
  exact h.plus_le_kernel _

theorem minus_le_add {S : ShortComplex C} (e : S.ShortExact) : nuMinus ν S.X₂ ≤ nuMinus ν S.X₁ + nuMinus ν S.X₃ := by
  simp only [nuMinus]; linarith [h.plus_le_add e, h.additive S e]

theorem minus_le_cokernel (f : X ⟶ Y) : nuMinus ν Y ≤ nuMinus ν X + nuMinus ν (cokernel f) := by
  have : nuMinus ν Y ≤ nuMinus ν (Abelian.image f) + nuMinus ν (cokernel f) := h.minus_le_add (shortExact_kernel (cokernel.π f))
  linarith [h.minus_le_of_epi (Abelian.factorThruImage f)]

theorem plus_biprod (X Y : C) : nuPlus ν (X ⊞ Y) = nuPlus ν X + nuPlus ν Y :=
  (h.plus_le_add (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact).antisymm <|
    le_sub_iff_add_le.1 <| nuPlus_le (X := X) fun A i _ => le_sub_comm.1 <| nuPlus_le (X := Y) fun B j _ =>
      le_sub_iff_add_le'.2 (h.additive.biprod A B ▸ h.le_plus (biprod.map i j))

theorem minus_biprod (X Y : C) : nuMinus ν (X ⊞ Y) = nuMinus ν X + nuMinus ν Y := by
  simp only [nuMinus, h.plus_biprod, h.additive.biprod]; ring

theorem positive_iff : NuPositive ν X ↔ nuMinus ν X = 0 :=
  ⟨fun p => (h.minus_le fun Q q e => neg_nonpos.2 (p Q q e)).antisymm (h.minus_nonneg X),
    fun e _ q _ => neg_nonpos.1 (e ▸ h.neg_le_minus q)⟩

theorem plus_of_positive (p : NuPositive ν X) : nuPlus ν X = ν X := sub_eq_zero.1 (h.positive_iff.1 p)
theorem positive_of_isZero (z : IsZero X) : NuPositive ν X := h.positive_iff.2 (h.minus_of_isZero z)

theorem positive_of_shortExact {S : ShortComplex C} (e : S.ShortExact) (a : NuPositive ν S.X₁) (b : NuPositive ν S.X₃) :
    NuPositive ν S.X₂ := by
  rw [h.positive_iff] at *; linarith [h.minus_le_add e, h.minus_nonneg S.X₂]

theorem positive_biprod (a : NuPositive ν X) (b : NuPositive ν Y) : NuPositive ν (X ⊞ Y) :=
  h.positive_of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact a b

theorem minus_homology (S : ShortComplex C) (p : NuPositive ν S.X₁) : nuMinus ν S.homology = nuMinus ν (kernel S.g) := by
  rw [h.minus_congr S.homologyIsoCokernelLift]
  exact (h.minus_le_of_epi (cokernel.π _)).antisymm (by linarith [h.minus_le_cokernel (kernel.lift S.g S.f S.zero), h.positive_iff.1 p])

end IsEuler
end RamanujanBound
