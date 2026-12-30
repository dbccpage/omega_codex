import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.PartialMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AwayFromInfinity

noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory RamanujanBound RamanujanBound.Axes
open Grand.Limit (Divisors IsConvex units)
variable {P : Type}

theorem inf_sub_eq (u v w : P → ℝ) : u ⊓ v - w = u - ((u - v) ⊔ 0 + w) := by ext; dsimp; grind

theorem exists_dominant [Divisors P] {u A : P → ℝ} (unit : u ∈ units P) (cv : IsConvex A) (pos : 0 ≤ A) : letI Z := (u - A) ⊔ 0
    ∃ Φ, IsConvex Φ ∧ IsConvex (Φ + Z) ∧ IsConvex (Φ - Z) ∧ 0 ≤ Φ ∧ u ⊔ 0 ≤ Z + Φ ∧ Φ ≤ A + A + -u ⊔ 0 := by
  have a : IsConvex (A - u) := sub_eq_add_neg A u ▸ cv.add (.of_unit (neg_mem unit))
  have b : IsConvex ((A - u) ⊔ 0) := a.max .zero
  refine ⟨A + (A - u) ⊔ 0, cv.add b, ((cv.max (.of_unit unit)).add b).congr fun p => ?_, (cv.add a).congr fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩ <;>
    have := pos p <;> dsimp at this ⊢ <;> grind

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} [Ring R]
  (K : Tests.Cox 𝔸 P) (V : GrMod 𝒜 (ModuleCat.{0} R))

def unity (a b : G) := V.act a b (K.form (b - a)).x

def Opens (g : G) : Prop := ∀ a ∈ K.nef, Function.Bijective (unity K V a (a + g))

variable {K V} {a b c g g' : G}

theorem unity_comp (x : K.ord a ≤ K.ord b) (y : K.ord b ≤ K.ord c) : ⇑(unity K V a c) = unity K V b c ∘ unity K V a b := by
  rw [unity, ← sub_add_sub_cancel c b a, K.form_add (by simpa using y) (by simpa using x)]
  exact funext fun v => congr($(act_comp V (a := a) (b := b) (K.form (b - a)).mem c (K.form (c - b)).x) v)

theorem Opens.add (x : Opens K V g) (y : Opens K V g') (nef : g ∈ K.nef) (p : 0 ≤ K.ord g) (q : 0 ≤ K.ord g') : Opens K V (g + g') := fun a m => by
  rw [← add_assoc, unity_comp (b := a + g) (by simpa using p) (by simpa using q)]; exact (y _ (add_mem m nef)).comp (x a m)

theorem Opens.of_le (h : Opens K V g') (nef : g ∈ K.nef) (pos : 0 ≤ K.ord g) (le : K.ord g ≤ K.ord g') : Opens K V g := fun a m => by
  have x := h a m; have y := h _ (add_mem m nef)
  rw [unity_comp (b := a + g) (by simpa using pos) (by simpa using le)] at x
  rw [unity_comp (b := a + g') (by simpa using le) (by simpa using pos)] at y
  exact ⟨x.1.of_comp, x.2.of_comp_left y.1.of_comp⟩

theorem Opens.kills (h : Opens K V g) (pos : 0 ≤ K.ord g) (zero : unity K V a c = 0) (nef : b ∈ K.nef) (x : K.ord a ≤ K.ord b) (y : K.ord a ≤ K.ord c)
    (le : K.ord c ≤ K.ord (b + g)) : unity K V a b = 0 := ModuleCat.hom_ext <| LinearMap.ext fun v => (h b nef).1 <| by
  simpa [zero] using congrFun ((unity_comp (V := V) (c := b + g) x (by simpa using pos)).symm.trans (unity_comp y le)) v

end FormsAsCovers.Summit.Generic
