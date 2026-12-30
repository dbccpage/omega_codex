import Mathlib

noncomputable section
namespace GaussianFoundations.Motives.Example
open WeierstrassCurve Affine

variable {R K k : Type*} [CommRing R] [Field K] [Field k]

def IsSlope (W : Affine R) (x₁ y₁ x₂ y₂ L : R) : Prop := L * (x₁ - x₂) = y₁ - y₂ ∧
  L * (y₁ - W.negY x₂ y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁

theorem isSlope_iff [DecidableEq K] {W : Affine K} {x₁ y₁ x₂ y₂ L : K} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) :
    IsSlope W x₁ y₁ x₂ y₂ L ↔ ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) ∧ W.slope x₁ x₂ y₁ y₂ = L := by
  obtain rfl | hx := eq_or_ne x₁ x₂
  · by_cases hy : y₁ = W.negY x₁ y₂
    · have := ((nonsingular_iff ..).1 h₁).2
      unfold IsSlope negY at *
      grind
    obtain rfl := Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy
    rw [slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.2 hy), IsSlope]
    grind
  rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.2 hx)]
  refine ⟨fun h => ⟨by tauto, h.1.symm⟩, fun h => ⟨h.2.symm, mul_left_cancel₀ (sub_ne_zero.2 hx) ?_⟩⟩
  rw [negY]
  linear_combination (equation_iff ..).1 h₁.1 - (equation_iff ..).1 h₂.1 - (y₁ + y₂ + W.a₁ * x₂ + W.a₃) * h.2

structure IsPlace (i : R →+* K) (f : R →+* k) : Prop where
  injective : Function.Injective i
  total (x) : x ∉ Set.range i → ∃ a, x * i a = 1 ∧ f a = 0

variable {i : R →+* K} {f : R →+* k} {W : Affine R}

variable (i f) in
inductive Reduces {E : Affine K} {E' : Affine k} : E.Point → E'.Point → Prop
  | zero : Reduces 0 0
  | far {x y} (h) : x ∉ Set.range i → Reduces (.some x y h) 0
  | near (x y h h') : Reduces (.some (i x) (i y) h) (.some (f x) (f y) h')

namespace IsPlace
variable (H : IsPlace i f)
include H

theorem of_linear {x : K} {a b : R} (h : x * i a = i b) (ha : f a ≠ 0) : x ∈ Set.range i := by
  by_contra hx
  obtain ⟨c, hc, hf⟩ := H.total x hx
  have : a = b * c := H.injective (by rw [map_mul]; grind)
  simp [this, hf] at ha

theorem of_quadratic {x : K} (a b : R) (h : x ^ 2 + i a * x = i b) : x ∈ Set.range i := by
  by_contra hx
  obtain ⟨c, hc, hf⟩ := H.total x hx
  exact hx (H.of_linear (a := 1) (b := b * c - a) (by simp; grind) (by simp))

theorem unique {E : Affine K} {E' : Affine k} {P Q : E.Point} {A B : E'.Point} (h : Reduces i f P A) (h' : Reduces i f Q B) (e : P = Q) :
    A = B := by
  cases h <;> cases h' <;> simp_all [Point.zero_def, H.injective.eq_iff]

variable [(W.map f).IsElliptic]

omit H in
theorem _root_.GaussianFoundations.Motives.Example.Reduces.of_eq {E : Affine K} {E' : Affine k} {X Y X' Y' h h'} (x y : R) (e₁ : X = i x) (e₂ : Y = i y)
    (e₃ : X' = f x) (e₄ : Y' = f y) : Reduces i f (.some X Y h : E.Point) (.some X' Y' h' : E'.Point) := by
  subst e₁ e₂ e₃ e₄; exact .near ..

theorem exists_reduces (P : (W.map i).Point) : ∃ A : (W.map f).Point, Reduces i f P A := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, .zero⟩
  by_cases hx : x ∈ Set.range i
  swap; exact ⟨0, .far h hx⟩
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := H.of_quadratic (x := y) (W.a₁ * x + W.a₃) (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) (by
    have := (equation_iff ..).1 h.1
    simp at this ⊢
    linear_combination this)
  exact ⟨_, .near x y h (equation_iff_nonsingular.1 (((W.map_equation H.injective x y).1 h.1).map f))⟩

variable [DecidableEq K] [DecidableEq k]
omit [(W.map f).IsElliptic]

theorem add_near {P Q : (W.map i).Point} {A B : (W.map f).Point} (hP : Reduces i f P A) (hQ : Reduces i f Q B) (hA : A ≠ 0) (hB : B ≠ 0) :
    Reduces i f (P + Q) (A + B) := by
  rcases hP with _ | _ | ⟨x₁, y₁, h₁, g₁⟩ <;> try exact (hA rfl).elim
  rcases hQ with _ | _ | ⟨x₂, y₂, h₂, g₂⟩ <;> try exact (hB rfl).elim
  by_cases hxy : i x₁ = i x₂ ∧ i y₁ = (W.map i).negY (i x₂) (i y₂)
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    simp only [map_negY, H.injective.eq_iff] at hxy
    rw [Point.add_of_Y_eq (congrArg f hxy.1) (by rw [map_negY, hxy.2])]
    exact .zero
  have hs := (isSlope_iff h₁ h₂).2 ⟨hxy, rfl⟩
  rw [Point.add_some hxy]
  by_cases hL : (W.map i).slope (i x₁) (i x₂) (i y₁) (i y₂) ∈ Set.range i
  · obtain ⟨L, hL⟩ := hL
    rw [← hL] at hs
    have : IsSlope W x₁ y₁ x₂ y₂ L := ⟨H.injective (by simpa using hs.1), H.injective (by simpa using hs.2)⟩
    obtain ⟨gxy, gL⟩ := (isSlope_iff (L := f L) g₁ g₂).1 ⟨by simpa using congrArg f this.1, by simpa using congrArg f this.2⟩
    rw [Point.add_some gxy]
    exact .of_eq (W.addX x₁ x₂ L) (W.addY x₁ x₂ y₁ L) (by rw [← hL, map_addX]) (by rw [← hL, map_addY]) (by rw [gL, map_addX])
      (by rw [gL, map_addY])
  rw [Point.add_of_Y_eq (h₁ := g₁)]
  · exact .far _ fun ⟨x, hx⟩ => hL (H.of_quadratic W.a₁ (x + W.a₂ + x₁ + x₂) (by simp [hx]; ring))
  · by_contra h
    exact hL (H.of_linear (a := x₁ - x₂) (b := y₁ - y₂) (by simpa using hs.1) (by simpa [sub_eq_zero]))
  · by_contra h
    exact hL (H.of_linear (a := y₁ - W.negY x₂ y₂) (b := x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁)
      (by simpa using hs.2) (by rwa [map_sub, ← map_negY, sub_ne_zero]))

omit [DecidableEq k] in
theorem add_far {x₁ y₁ x₂ y₂ y : K} {x : R} (h₁ h₂ h) (e : (.some x₁ y₁ h₁ + .some x₂ y₂ h₂ : (W.map i).Point) = .some (i x) y h)
    (n₁ : x₁ ∉ Set.range i) (n₂ : x₂ ∉ Set.range i) : False := by
  obtain ⟨t, -, ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x (.some x₁ y₁ h₁) (.some x₂ y₂ h₂)
  rw [Point.addSubMap_sym2x_some_some, e, Point.sym2x_eq] at ht
  generalize (Point.some x₁ y₁ h₁ - .some x₂ y₂ h₂).xRep = r at ht
  simp at ht
  obtain ⟨a, ha, fa⟩ := H.total _ n₁
  obtain ⟨b, hb, fb⟩ := H.total _ n₂
  have e : (x₁ * x₂) ^ 2 - i W.b₄ * (x₁ * x₂) - i W.b₆ * (x₁ + x₂) - i W.b₈ + (x₁ - x₂) ^ 2 * i x ^ 2 =
      (2 * (x₁ + x₂) * (x₁ * x₂) + i W.b₂ * (x₁ * x₂) + i W.b₄ * (x₁ + x₂) + i W.b₆) * i x := by
    linear_combination i x * ht.2.1 - ht.1 - i x ^ 2 * ht.2.2
  have : 1 - (W.b₄ + W.b₆ * (a + b) + W.b₈ * (a * b)) * (a * b) + (a - b) ^ 2 * x ^ 2 =
      (2 * (a + b) + (W.b₂ + W.b₄ * (a + b) + W.b₆ * (a * b)) * (a * b)) * x := H.injective <| by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    have := right_ne_zero_of_mul_eq_one ha
    have := right_ne_zero_of_mul_eq_one hb
    rw [eq_inv_of_mul_eq_one_left ha, eq_inv_of_mul_eq_one_left hb] at e
    linear_combination (norm := (field_simp; ring)) (i a * i b) ^ 2 * e
  simpa [fa, fb] using congrArg f this

theorem exists_hom (W : Affine R) {E : Affine K} {E' : Affine k} [E'.IsElliptic] (e : W.map i = E) (e' : W.map f = E') :
    ∃ r : E.Point →+ E'.Point, ∀ P, Reduces i f P (r P) := by
  subst e e'
  choose r hr using H.exists_reduces (W := W)
  have eq {P A} (h : Reduces i f P A) : r P = A := H.unique (hr P) h rfl
  have neg (P) : r (-P) = -r P := eq <| by
    have := hr P
    generalize r P = A at this
    cases this with
    | zero => exact .zero
    | far h n => exact .far _ n
    | near x y => exact .of_eq x (W.negY x y) rfl (map_negY ..) rfl (map_negY ..)
  have near {P Q} (hP : r P ≠ 0) (hQ : r Q ≠ 0) : r (P + Q) = r P + r Q := eq (H.add_near (hr P) (hr Q) hP hQ)
  have zero {x y h} : r (.some x y h) = 0 ↔ x ∉ Set.range i := by
    refine ⟨fun e => ?_, fun n => eq (.far h n)⟩
    have := hr (.some x y h)
    rw [e] at this
    cases this
    assumption
  have far {P Q} (hP : r P = 0) (hQ : r Q = 0) : r (P + Q) = 0 := by
    rcases P with _ | ⟨x₁, y₁, h₁⟩
    · rwa [← Point.zero_def, zero_add]
    rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · exact hP
    generalize e : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = S
    rcases S with _ | ⟨x, y, h⟩
    · exact eq .zero
    exact zero.2 (by rintro ⟨x, rfl⟩; exact H.add_far _ _ _ e (zero.1 hP) (zero.1 hQ))
  have mixed {P Q} (hP : r P = 0) (hQ : r Q ≠ 0) : r (P + Q) = r Q := by
    have h : r (P + Q) ≠ 0 := fun e => hQ (by simpa using far (P := -P) (by simp [neg, hP]) e)
    have := near (Q := -Q) h (by simpa [neg])
    rwa [add_neg_cancel_right, hP, neg, eq_comm, add_neg_eq_zero] at this
  refine ⟨.mk' r fun P Q => ?_, hr⟩
  by_cases hP : r P = 0 <;> by_cases hQ : r Q = 0
  · rw [far hP hQ, hP, hQ, add_zero]
  · rw [mixed hP hQ, hP, zero_add]
  · rw [add_comm P, mixed hQ hP, hQ, add_zero]
  · exact near hP hQ

end IsPlace
end GaussianFoundations.Motives.Example
