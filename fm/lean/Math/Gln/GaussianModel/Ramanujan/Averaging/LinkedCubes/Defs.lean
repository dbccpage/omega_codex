import Gln.GaussianModel.Ramanujan.Pigeonhole.Main
import Gln.GaussianModel.Ramanujan.LengthCategory.ColouredSpaces

namespace RamanujanBound.Average

open CategoryTheory Limits

variable {s : ℕ}

abbrev Corner (s : ℕ) := Fin s → Bool

abbrev Face (s : ℕ) := Fin s → Option Bool

def Face.Has (v : Face s) (c : Corner s) : Prop := ∀ i, v i ≠ some (!c i)

structure IsEdge (i : Fin s) (c d : Corner s) : Prop where
  src : c i = true
  tgt : d i = false
  eq (j) : j ≠ i → c j = d j

section

variable {C : Type*} [Category C] [Abelian C] {N : Type} {M J : Corner s → C}
  (j : ∀ c, Fin s → N → (M c ⟶ J c)) (φ : ∀ c d, J c ⟶ J d) (v : Face s) {T : C} (e : ∀ c, T ⟶ M c)

def Obeys : Prop := ∀ i c d, IsEdge i c d → v.Has c → v.Has d → ∀ n, e c ≫ j c i n ≫ φ c d = e d ≫ j d i n

structure IsFace : Prop where
  obeys : Obeys j φ v e
  ext {U : C} (f : U ⟶ T) : (∀ c, v.Has c → f ≫ e c = 0) → f = 0
  lift {U : C} (g : ∀ c, U ⟶ M c) : Obeys j φ v g → ∃ f : U ⟶ T, ∀ c, v.Has c → f ≫ e c = g c

def Accurate [SemiLength C] (i : Fin s) (η : ℝ) : Prop :=
  ∀ v : Face s, v i = none → (∀ l, i < l → v l ≠ none) → ∀ (σ : Bool) {T T' : C} (e : ∀ c, T ⟶ M c) (e' : ∀ c, T' ⟶ M c) (f : T ⟶ T'),
    IsFace j φ v e → IsFace j φ (Function.update v i (some σ)) e' → (∀ c, Face.Has (Function.update v i (some σ)) c → f ≫ e' c = e c) →
      isoError f ≤ η

end

variable {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} {Γ : Type} [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ]

section

variable {C : Type*} [Category C] [Abelian C] [SemiLength C] (Δ : Finset Γ)

def IsLocal (U V : Coloured 𝒞 C) (f : U.obj ⟶ V.obj) : Prop := ∃ g : Γ → (U.obj ⟶ V.obj), (∀ γ, U.IsMap γ V (g γ)) ∧ f = ∑ γ ∈ Δ, g γ

def Defined {ι : Type} (c : ℝ) {M : C} (J : Coloured 𝒞 C) (j : ι → (M ⟶ J.obj)) : Prop :=
  ∃ (U V : Coloured 𝒞 C) (d : U.obj ⟶ V.obj) (q : kernel d ⟶ M), U.density ≤ c ∧ V.density ≤ c ∧ IsLocal Δ U V d ∧ Epi q ∧
    ∀ x, ∃ r, IsLocal Δ U J r ∧ q ≫ j x = kernel.ι d ≫ r

end

structure Linked {K : Type} [Field K] {C : LenCat K} {n : ℕ} (J : (Fin s → Fin n) → Coloured 𝒞 C) (R : Fin s → ℕ) (D : LenCat K) where
  A : Fin s → Bool → Finset (Fin n)
  disjoint (i) : Disjoint (A i true) (A i false)
  card_le (i σ) : (A i σ).card ≤ R i
  mean : Corner s → Mean (Fin s → Fin n) C D
  mem (c a) : (mean c).w a ≠ 0 → ∀ i, a i ∈ A i (c i)
  φ (c d : Corner s) : ((mean c).obj fun a => (J a).obj) ⟶ (mean d).obj fun a => (J a).obj
  coloured (c d B) : ((mean c).map fun a => (J a).e B) ≫ φ c d = φ c d ≫ (mean d).map fun a => (J a).e B
  linear {i c d} (f : (Fin s → Fin n) → K) : IsEdge i c d → (∀ a x, f (Function.update a i x) = f a) →
    ((mean c).map fun a => f a • 𝟙 (J a).obj) ≫ φ c d = φ c d ≫ (mean d).map fun a => f a • 𝟙 (J a).obj

end RamanujanBound.Average
