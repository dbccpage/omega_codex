import Gln.GaussianModel.Ramanujan.Variety.LocalProperties
import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace RamanujanBound.Variety
variable {k : Type} [CommRing k] (X : Variety k)

def ratios (B : Type) [CommRing B] [Algebra X.A B] [Algebra k B] [IsScalarTower k X.A B] : Subalgebra k B where
  carrier := {z | ∃ g, ∃ a ∈ X.deg g, ∃ b ∈ X.deg g, IsUnit (algebraMap X.A B b) ∧ z * algebraMap X.A B b = algebraMap X.A B a}
  algebraMap_mem' c := ⟨0, algebraMap k _ c, SetLike.algebraMap_mem_graded _ c, 1, X.one_mem, by simp [← IsScalarTower.algebraMap_apply]⟩
  mul_mem' := by
    rintro z w ⟨g, a, ha, b, hb, u, e⟩ ⟨h, c, hc, d, hd, v, f⟩
    refine ⟨g + h, _, X.mul_mem ha hc, _, X.mul_mem hb hd, by rw [map_mul]; exact u.mul v, ?_⟩
    simp only [map_mul, ← e, ← f]; ring
  add_mem' := by
    rintro z w ⟨g, a, ha, b, hb, u, e⟩ ⟨h, c, hc, d, hd, v, f⟩
    refine ⟨g + h, _, add_mem (X.mul_mem ha hd) (X.mul_mem hb hc), _, X.mul_mem hb hd, by rw [map_mul]; exact u.mul v, ?_⟩
    simp only [map_mul, map_add, ← e, ← f]; ring

variable {X}

abbrev Form.Away (s : X.Form) : Type := Localization.Away s.val

abbrev Form.Chart (s : X.Form) : Subalgebra k s.Away := X.ratios s.Away

abbrev Point.Local (x : X.Point) : Subalgebra k x.Ring := X.ratios x.Ring

structure Form.IsChart (s : X.Form) : Prop where
  mem_irr : s.val ∈ X.irr
  unit (g : X.G) : ∃ n : ℕ, ∃ a ∈ X.deg (g + n • s.deg), ∃ m : ℕ, a ∣ s.val ^ m

structure Mod.Frame (M : X.Mod) (s : X.Form) (ι : Type) [Fintype ι] where
  deg : ι → X.G
  vec : ι → M
  coord : ι → M →ₗ[X.A] X.A
  vec_mem (i : ι) : vec i ∈ M.deg (deg i)
  coord_mem (i : ι) : coord i ∈ M.homDeg X.O (s.deg - deg i)
  sum_coord (m : M) : ∑ i, coord i m • vec i = s.val • m
  coord_self (i : ι) : coord i (vec i) = s.val
  coord_ne {i j : ι} : i ≠ j → coord i (vec j) = 0

abbrev Point.freeRank (x : X.Point) (M : Type) [AddCommGroup M] [Module X.A M] : ℕ := Module.finrank x.Ring (x.Stalk M)

variable (X)

structure BundleOfRank (M : Type) [AddCommGroup M] [Module X.A M] (r : ℕ) : Prop extends X.Bundle M where
  rank (x : X.Point) : x.freeRank M = r

def RegularAlong (I : Ideal X.A) : Prop := ∀ x ∈ X.zeros I, IsRegularLocalRing x.Ring

variable {X} in
structure Point.Equations (x : X.Point) (J : Ideal X.A) (l : List X.Form) : Prop where
  mem : ∀ s ∈ l, s.val ∈ J
  regular : RingTheory.Sequence.IsWeaklyRegular x.Ring (l.map Form.val)
  span : ∀ a ∈ J, ∃ b ∉ x.ideal, b * a ∈ Ideal.ofList (l.map Form.val)

def IsLocalCompleteIntersection (J : Ideal X.A) : Prop := ∀ x ∈ X.zeros J, ∃ l, x.Equations J l

def IsLocalCompleteIntersectionOf (J : Ideal X.A) (c : ℕ) : Prop := ∀ x ∈ X.zeros J, ∃ l, x.Equations J l ∧ l.length = c

variable {X} in
theorem IsLocalCompleteIntersectionOf.isLocalCompleteIntersection₂ {J : Ideal X.A} {c : ℕ} (h : X.IsLocalCompleteIntersectionOf J c) : X.IsLocalCompleteIntersection J := fun x hx => (h x hx).imp fun _ e => e.1

abbrev conormal (J : Ideal X.A) [X.Homog J] : (X.cut J).Mod := (X.cutMap J).pull (X.O.sub J)

end RamanujanBound.Variety
