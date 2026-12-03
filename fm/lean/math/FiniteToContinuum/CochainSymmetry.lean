/-!
# Cochain symmetry

Core-only Lean 4.33, no Mathlib, no `Classical.choice`. A port of
`atlas/030_finite_to_continuum/lean4/finite_presentation.lean`, whose rational cochain
presentation uses Mathlib's `ℚ`-linear maps. Here the three cochain levels are arbitrary types,
the bottom level has a chosen element `z0` and the top level a chosen zero `z2`, the coboundaries
are maps with `d1 ∘ d0 = z2`, and a symmetry is a triple of maps commuting with them. Linearity
over `ℚ` and invertibility of the symmetry are used by none of the three legacy statements, so
both are dropped; the zero law `p2 z2 = z2`, a field in a first draft, follows from the
commutation laws whenever the bottom level is inhabited (`symmetry_fixes_zero2`). The source states these are model statements with no Genesis
extension authority; that holds here too.
-/

namespace FiniteToContinuum.CochainSymmetry

universe u

/-- A three-level cochain presentation with `d1 ∘ d0 = 0`. -/
structure Presentation (C0 C1 C2 : Type u) where
  z0 : C0
  z2 : C2
  d0 : C0 → C1
  d1 : C1 → C2
  law : ∀ x, d1 (d0 x) = z2

/-- A symmetry: one map per level commuting with both coboundaries. No zero law and no
invertibility is assumed (the legacy linear equivalences are invertible; no statement here uses
it); that `p2` fixes the top zero follows from the two commutation laws (`symmetry_fixes_zero2`). -/
structure Symmetry {C0 C1 C2 : Type u} (C : Presentation C0 C1 C2) where
  p0 : C0 → C0
  p1 : C1 → C1
  p2 : C2 → C2
  commute0 : ∀ x, C.d0 (p0 x) = p1 (C.d0 x)
  commute1 : ∀ x, C.d1 (p1 x) = p2 (C.d1 x)

/-- The top zero is fixed: `p2 z2 = p2 (d1 (d0 z0)) = d1 (p1 (d0 z0)) = d1 (d0 (p0 z0)) = z2`. -/
theorem symmetry_fixes_zero2 {C0 C1 C2 : Type u} {C : Presentation C0 C1 C2}
    (s : Symmetry C) : s.p2 C.z2 = C.z2 := by
  have h := C.law (s.p0 C.z0)
  rw [s.commute0, s.commute1, C.law] at h
  exact h

theorem symmetry_preserves_cocycles {C0 C1 C2 : Type u} {C : Presentation C0 C1 C2}
    (s : Symmetry C) (x : C1) (hx : C.d1 x = C.z2) : C.d1 (s.p1 x) = C.z2 := by
  rw [s.commute1, hx, symmetry_fixes_zero2]

theorem symmetry_preserves_coboundaries {C0 C1 C2 : Type u} {C : Presentation C0 C1 C2}
    (s : Symmetry C) (x : C1) (hx : ∃ y, C.d0 y = x) : ∃ y, C.d0 y = s.p1 x := by
  obtain ⟨y, hy⟩ := hx
  exact ⟨s.p0 y, by rw [s.commute0, hy]⟩

theorem difference_symmetry_preserves_kernel {V : Type u} (z : V) (D P : V → V)
    (hP : P z = z) (commute : ∀ x, D (P x) = P (D x)) (x : V) (hx : D x = z) :
    D (P x) = z := by
  rw [commute, hx, hP]

/-- Every coboundary is a cocycle. -/
theorem coboundary_is_cocycle {C0 C1 C2 : Type u} (C : Presentation C0 C1 C2) (x : C1)
    (hx : ∃ y, C.d0 y = x) : C.d1 x = C.z2 := by
  obtain ⟨y, hy⟩ := hx
  rw [← hy, C.law]

/-- Fixture: the integer triangle, d0 f = (f1 - f0, f2 - f1, f2 - f0) and
d1 (a, b, c) = a + b - c. -/
def triangle : Presentation (Int × Int × Int) (Int × Int × Int) Int where
  z0 := (0, 0, 0)
  z2 := 0
  d0 f := (f.2.1 - f.1, f.2.2 - f.2.1, f.2.2 - f.1)
  d1 e := e.1 + e.2.1 - e.2.2
  law f := by simp only; omega

/-- Reflection of the triangle, fixing vertex 1 and swapping 0 and 2: edges reverse. -/
def reflection : Symmetry triangle where
  p0 f := (f.2.2, f.2.1, f.1)
  p1 e := (-e.2.1, -e.1, -e.2.2)
  p2 c := -c
  commute0 f := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [triangle] <;> omega
  commute1 e := by simp only [triangle]; omega

theorem reflection_preserves_a_cocycle :
    triangle.d1 (reflection.p1 (1, 2, 3)) = triangle.z2 :=
  symmetry_preserves_cocycles reflection (1, 2, 3) (by decide)

/-- Negative control: a level map that does not commute with `d1` can break a cocycle. -/
theorem noncommuting_map_breaks_cocycle :
    triangle.d1 (1, 2, 3) = triangle.z2 ∧
    triangle.d1 ((fun e : Int × Int × Int => (e.1, e.2.1, 0)) (1, 2, 3)) ≠ triangle.z2 := by
  decide

end FiniteToContinuum.CochainSymmetry
