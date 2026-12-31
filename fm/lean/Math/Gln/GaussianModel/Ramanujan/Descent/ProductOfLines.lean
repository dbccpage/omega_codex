import Gln.GaussianModel.Ramanujan.Descent.CutContinuity
import Gln.GaussianModel.Ramanujan.Descent.CoprimePolynomials

noncomputable section

namespace RamanujanBound.Descent

open CategoryTheory Limits Pretriangulated Real Set Slicing Axes
open scoped Polynomial ModuleCat.Algebra

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {X Y Z : 𝔸.Large R} {A : 𝔸.Mod R} {x y : Subring.center B}
  {g e : G} {θ ε c : ℝ}

abbrev times (x : Subring.center B) (g : G) (X : 𝔸.Large R) : X ⟶ (𝔸.twist R g).obj X := (𝔸.toTwist R x g).app X

@[reassoc] theorem times_comm (x g) (f : X ⟶ Y) : f ≫ times x g Y = times x g X ≫ (𝔸.twist R g).map f := (𝔸.toTwist R x g).naturality f

def swap (g e : G) (X : 𝔸.Large R) : (𝔸.twist R e).obj ((𝔸.twist R g).obj X) ≅ (𝔸.twist R g).obj ((𝔸.twist R e).obj X) :=
  (𝔸.twistAdd R g e _ rfl).app X ≪≫ ((𝔸.twistAdd R e g _ (add_comm e g)).app X).symm

theorem map_times (x g e) (X : 𝔸.Large R) : (𝔸.twist R e).map (times x g X) ≫ (swap g e X).hom = times x g _ := by
  rw [swap, Iso.trans_hom, ← Category.assoc, Iso.symm_hom, Iso.comp_inv_eq]
  exact (𝔸.twist_map_toTwist R x X rfl).trans (𝔸.toTwist_twist R x X _).symm

theorem times_mul (h : x.1 ∈ 𝒜 g) (y) {d : G} (k : e + g = d) (X : 𝔸.Large R) :
    times (x * y) d X = times x g X ≫ (𝔸.twist R g).map (times y e X) ≫ ((𝔸.twistAdd R e g d k).app X).hom :=
  (𝔸.toTwist_comp R x y X h).symm.trans (_ ≫= (𝔸.twist_map_toTwist R y X k).symm)

theorem isIso_times_one (X : 𝔸.Large R) : IsIso (times 1 0 X) := by
  rw [times, toTwist_eq, mul_of_one, Category.comp_id]; exact ((𝔸.twistZero R).app X).isIso_inv

set_option backward.isDefEq.respectTransparency false in
theorem isIso_times_ext : IsExt X Y Z → IsIso (times x g X) → IsIso (times x g Y) → IsIso (times x g Z) := fun ⟨u, v, w, t⟩ =>
  isIso₃_of_isIso₁₂ (Triangle.homMk (.mk u v w) ((𝔸.twist R g).mapTriangle.obj (.mk u v w)) (times x g X) (times x g Y) (times x g Z)
    (times_comm ..) (times_comm ..) (by
      change w ≫ _ = _ ≫ (𝔸.twist R g).map w ≫ ((𝔸.twist R g).commShiftIso (1 : ℤ)).hom.app X
      rw [← times_comm_assoc, ← NatTrans.shift_app_comm (𝔸.toTwist R x g)]; simp)) t ((𝔸.twist R g).map_distinguished _ t)

theorem upper_twist {σ : Slicing (𝔸.Mod R)} (t : σ.Raises σ (FinPart.map (𝔸.twist R e)).obj ε) (k : e + g = 0) (h : σ.Upper θ X) :
    σ.Upper (θ - ε) ((𝔸.twist R g).obj X) := fun A b =>
  ((Perp.map_iff (𝔸.twist R g)).2 (h _ (t b).mono)).of_iso ((𝔸.twistAdd R e g 0 k ≪≫ 𝔸.twistZero R).app A.obj) (.refl _)

variable (𝔸) in
structure _root_.RamanujanBound.Axes.Line where
  deg : G
  (x y : Subring.center B)
  x_mem : x.1 ∈ 𝒜 deg
  y_mem : y.1 ∈ 𝒜 deg
  noZero : 𝔸.NoZero {x.1, y.1}

structure Gentle (σ : Stability (𝔸.Mod R)) (c : ℝ) (L : 𝔸.Line) : Prop where
  up : σ.Turns σ.toSlicing (FinPart.map (𝔸.twist R L.deg)).obj (π / 6)
  down : σ.Raises σ.toSlicing (FinPart.map (𝔸.twist R (-L.deg))).obj (π / 6)
  mass (E) : σ.mass ((FinPart.map (𝔸.twist R L.deg)).obj E) ≤ c * σ.mass E

variable {K : Type} [Field K] [Algebra K R] {p : K[X]} {L : 𝔸.Line}

def Rooted (L : 𝔸.Line) (p : K[X]) (X : 𝔸.Large R) : Prop := Ratio p (times L.x L.deg X) (times L.y L.deg X)

theorem Rooted.twist (h : Rooted L p X) (e : G) : Rooted L p ((𝔸.twist R e).obj X) :=
  (h.map (𝔸.twist R e)).comp (swap L.deg e X).hom (map_times ..) (map_times ..)

theorem ratio_comm (y) (f : X ⟶ Y) [IsIso (times x g X)] [IsIso (times x g Y)] :
    f ≫ times y g Y ≫ inv (times x g Y) = (times y g X ≫ inv (times x g X)) ≫ f := by
  rw [← cancel_mono (times x g Y)]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, times_comm _ _ f, IsIso.inv_hom_id_assoc]

namespace Gentle

variable (h : Gentle σ c L)
include h

abbrev line : Line σ c where
  up := FinPart.map (𝔸.twist R L.deg)
  equivalence := { essSurj := ⟨fun E => ⟨(FinPart.map (𝔸.twist R (-L.deg))).obj E,
    ⟨ObjectProperty.isoMk _ ((𝔸.twistAdd R _ _ 0 (neg_add_cancel L.deg) ≪≫ 𝔸.twistZero R).app E.obj)⟩⟩⟩ }
  x E := ⟨times L.x L.deg E.obj⟩
  comm f := ObjectProperty.hom_ext _ (times_comm _ _ f.hom)
  turns := h.up
  mass_le := h.mass
  koszul E :=
    have : IsIso (times L.y L.deg _) := 𝔸.isIso_toTwist_cone E.obj L.x_mem L.y_mem L.noZero (tri_cone (times L.x L.deg E.obj))
    have e : cone (times L.x L.deg ((𝔸.twist R L.deg).obj E.obj)) ≅ cone (times L.x L.deg E.obj) :=
      coneCongr (.refl _) (swap ..) ((map_times ..).trans (Category.id_comp _).symm) ≪≫ coneMap .. ≪≫ (@asIso _ _ _ _ _ this).symm
    ⟨ObjectProperty.isoMk _ ((coneObj _).symm ≪≫ Iso.trans (by exact e) (coneObj _))⟩
  avoids t a b := (ObjectProperty.isIso_hom_iff _).1
    (isIso_times_ext (FinPart.isExt_iff.1 t) ((ObjectProperty.isIso_hom_iff _).2 a) ((ObjectProperty.isIso_hom_iff _).2 b))

theorem isIso_iff : IsIso (h.line.x A) ↔ IsIso (times L.x L.deg A.obj) := (ObjectProperty.isIso_hom_iff _).symm

theorem hereditary (p : K[X]) : Hereditary σ fun E => Rooted L p E.obj := by
  convert h.line.avoiding.hereditary (fun {E} i => haveI := h.isIso_iff.1 i;
    ⟨Polynomial.aeval (A := End E.obj) (times L.y L.deg E.obj ≫ inv (times L.x L.deg E.obj)) p⟩) fun a b f =>
      haveI := h.isIso_iff.1 a; haveI := h.isIso_iff.1 b; ObjectProperty.hom_ext _ (aeval_comm (ratio_comm _ f.hom) p) with E
  exact ⟨fun k => haveI := k.isIso; ⟨h.isIso_iff.2 k.isIso, ObjectProperty.hom_ext _ (ratio_iff.1 k)⟩,
    fun ⟨i, z⟩ => haveI := h.isIso_iff.1 i; ratio_iff.2 (congrArg (·.hom) z)⟩

theorem apart {T T' : Finset K} (d : Disjoint T T') {n : ℕ} (l : T.card + T'.card ≤ n) {A A' : 𝔸.Mod R}
    (a : Rooted L (∏ t ∈ T, (.X - .C t)) A.obj) (a' : Rooted L (∏ t ∈ T', (.X - .C t)) A'.obj) : h.line.Apart n A A' := by
  let P : Pencil (𝔸.Large R) := ⟨𝔸.twist R L.deg, times L.x L.deg, times L.y L.deg, times_comm _ _, times_comm _ _⟩
  have k (n) {E F : 𝔸.Mod R} (e : E ⟶ F) (z : P.Kills (.replicate n ((1, 0) : K × K)) e.hom) : h.line.Kills n e := by
    induction n generalizing F with
    | zero => exact ObjectProperty.hom_ext _ z
    | succ n ih =>
      rw [List.replicate_succ, Pencil.Kills, one_smul, zero_smul, add_zero] at z
      exact ih (e ≫ h.line.x F) z
  exact ⟨h.isIso_iff.2 a.isIso, h.isIso_iff.2 a'.isIso, fun f u g v e =>
    k n _ (P.kills_of_disjoint (a := f.hom) (u := u.hom) (b := g.hom) (v := v.hom) d l a a' (congrArg (·.hom) e))⟩

variable {j : A.obj ⟶ X} (b : σ.below θ A) (u : σ.Upper θ (cone j))
include b u

theorem avoids_cut (i : IsIso (times L.x L.deg X)) : IsIso (times L.x L.deg A.obj) :=
  have : σ.Upper θ (cone (times L.x L.deg A.obj)) := (ext_comp rfl).upper₁
    ((ext_comp (times_comm L.x L.deg j)).upper₂ u (.zero ((tri_cone _).isIso_left.1 i)))
    ((upper_twist h.down (neg_add_cancel _) u).of_iso (coneMap ..).symm)
  h.isIso_iff.1 (h.line.isIso_iff.2 ((h.line.below_fib b).isZero (upper_obj.1 (this.of_iso (coneObj (h.line.x A))))))

theorem rooted_cut (k : Rooted L p X) : Rooted L p A.obj := by
  have := k.isIso
  have := h.avoids_cut b u this
  refine ratio_iff.2 (congrArg (·.hom) (upper_ext (u := ⟨_⟩) (v := 0) u b ((aeval_comm (ratio_comm (x := L.x) L.y j) p).symm.trans ?_)))
  rw [ratio_iff.1 k]; exact comp_zero.trans zero_comp.symm

end Gentle

theorem isIso_times_cut {j : A.obj ⟶ X} (b : σ.below θ A) (u : σ.Upper θ (cone j)) (_ : IsIso (times x g A.obj)) (_ : IsIso (times x g X))
    (i : IsIso (times y g X)) : IsIso (times y g (cone j)) := by
  have n := ratio_comm (x := x) (g := g) y j
  have : IsIso (times y g X ≫ inv (times x g X)) := inferInstance
  suffices IsIso (times y g A.obj ≫ inv (times x g A.obj)) from isIso_times_ext (ext_cone j) (.of_isIso_comp_right _ (inv (times x g A.obj))) i
  generalize times y g X ≫ inv (times x g X) = f at *
  generalize times y g A.obj ≫ inv (times x g A.obj) = a at *
  obtain ⟨v, e⟩ := upper_lift u b (j ≫ inv f)
  exact ⟨v.hom, congrArg (·.hom) (upper_ext (u := ObjectProperty.homMk a ≫ v) (v := 𝟙 _) u b (by simp [e, ← reassoc_of% n])),
    congrArg (·.hom) (upper_ext (u := v ≫ ObjectProperty.homMk a) (v := 𝟙 _) u b (by simp [← n, reassoc_of% e]))⟩

end RamanujanBound.Descent
