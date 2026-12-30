import Gln.GaussianModel.Foundations.Statement.LinesOfPrimes
import Gln.GaussianModel.Foundations.Lines.Isomorphisms.MainResults
import Gln.GaussianModel.Foundations.Lines.Closure.MainResults
import Gln.GaussianModel.Foundations.Lines.Points.Main

noncomputable section
namespace GaussianFoundations.Lines
open Galois Function Model Flags
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {A : Flags Ω} {K K' : Type} [Field K] [Field K']

theorem exists_ringHom_of_affine {f : K → K'} (i : Injective f) (f₀ : f 0 = 0) (f₁ : f 1 = 1)
    (h : ∀ {b c}, b ≠ c → ∀ z, f ((c - b) * z + b) = (f c - f b) * f z + f b) (t : (2 : K') ≠ 0 → ∃ z : K, z ≠ 0 ∧ z ≠ 1) :
    ∃ g : K →+* K', ⇑g = f := by
  have mul (a b) : f (a * b) = f a * f b := by
    obtain rfl | n := eq_or_ne 0 a
    · simp [f₀]
    · simpa [f₀] using h n b
  have sub {c} (n : c ≠ 0) (b) : f (c - b) = f c - f b := by
    obtain ⟨z, rfl⟩ : c ∣ b := (IsUnit.mk0 c n).dvd
    simpa [f₀, mul, neg_add_eq_sub] using h n z
  have neg : f (-1) = -1 := by
    by_cases e : (2 : K') = 0
    · obtain m | m := mul_self_eq_one_iff.1 (show f (-1) * f (-1) = 1 by rw [← mul]; simpa)
      · linear_combination m + e
      · exact m
    obtain ⟨z, n, n'⟩ := t e
    have := mul (-1) (z - 1)
    rw [neg_one_mul, neg_sub, sub n, sub one_ne_zero] at this
    exact mul_right_cancel₀ (sub_ne_zero.2 (i.ne n')) (by linear_combination -this)
  refine ⟨⟨⟨⟨f, f₁⟩, mul⟩, f₀, fun a b => ?_⟩, rfl⟩
  obtain rfl | n := eq_or_ne a 0
  · simp [f₀]
  · have := sub n (-1 * b)
    rw [mul, neg] at this; simpa using this

theorem exists_third_element [Infinite K] : ∃ z : K, z ≠ 0 ∧ z ≠ 1 := by
  classical simpa using Infinite.exists_notMem_finset ({0, 1} : Finset K)

namespace Flags

def Affine (b c z w : A.Point) : Prop := ∃ L, IsGraph (A.about b.step c.step) A L ∧ Box L w.step z.step

structure IsCoord (f : A.Point → K) : Prop where
  injective : Injective f
  zero {z} : z.step = A.x → f z = 0
  one {z} : z.step = A.m → f z = 1
  affine {b c z w} : b ≠ c → (Affine b c z w ↔ f w = (f c - f b) * f z + f b)

end Flags

namespace Line.Models
variable {N : Type} [Finite N] [Nonempty N] {E : N × Fin 8 → Space Ω} [∀ i, Nontrivial (E i).Sub] {r : N} {B : Line (Model E) r}
  (h : B.Models A)

theorem about_point {b c : A.Point} (n : b ≠ c) : (B.about _ _ (h.point.injective.ne n)).Models (A.about b.step c.step) :=
  ⟨fun k => (h.tripod k).about rfl (h.step_point b k) (h.step_point c k)⟩

theorem isCoord [Infinite B.Point] : IsCoord h.point where
  injective := h.point.injective
  zero e := Line.Point.ext <| funext fun k => by rw [h.step_point, e]; exact (h.tripod k).x.symm
  one e := Line.Point.ext <| funext fun k => by rw [h.step_point, e]; exact (h.tripod k).m.symm
  affine {b c z w} n := by
    have k : (0 : Fin 8) ≠ 1 := by decide
    have key {L} (g : IsGraph (A.about b.step c.step) A L) := (h.box_iff h k (L := L) (a := w) (b := z)).symm.trans <|
      Line.box_affine_iff ((((h.about_point n).tripod 0).isGraph_iff (h.tripod 1) (by simp)).2 g)
    obtain ⟨D, d⟩ := B.hasGraph_about _ _ (h.point.injective.ne n) k
    obtain ⟨L, g, -⟩ := ((h.about_point n).tripod 0).exists_graph (h.tripod 1) d
    exact ⟨fun ⟨_, g, b⟩ => (key g).1 b, fun e => ⟨L, g, (key g).2 e⟩⟩

end Line.Models

namespace Flags
variable [A.IsLine] (j : SitedFieldEmbedding Ω Ω')

variable (A) in
theorem exists_row : ∃ B : Line (Model fun _ : Unit × Fin 8 => A.space) (), B.Models A := A.exists_models _ _ fun _ => rfl

theorem affine_map {b c z w : A.Point} (n : b ≠ c) : Affine (b.map j) (c.map j) (z.map j) (w.map j) ↔ Affine b c z w := by
  refine ⟨fun ⟨L, g, x⟩ => ?_, fun ⟨L, g, x⟩ => ⟨_, (isGraph_map j).2 g, (box_map j).2 x⟩⟩
  obtain ⟨L, l, rfl⟩ := IsGraph.exists_map j (isLine_about n).tripod IsLine.tripod g
  exact ⟨L, l, (box_map j).1 x⟩

variable {j} in
theorem IsCoord.restrict {f : (A.map j).Point → K} (h : IsCoord f) : IsCoord fun z : A.Point => f (z.map j) where
  injective := h.injective.comp (Point.map_injective j)
  zero e := h.zero (funext fun _ => by simp [e])
  one e := h.one (funext fun _ => by simp [e])
  affine n := (affine_map j n).symm.trans (h.affine ((Point.map_injective j).ne n))

variable (A) in
theorem exists_coord [Infinite (A.map j).Point] : ∃ (K : Type) (_ : Field K) (f : (A.map j).Point → K) (S : Subfield K),
    IsCoord f ∧ Set.range (fun z : A.Point => f (z.map j)) = S := by
  obtain ⟨B, h⟩ := (A.map j).exists_row
  have := h.point.infinite_iff.1 ‹_›
  let e := extend (fun _ : Unit × Fin 8 => A.space) (fun _ => (A.map j).space) j fun _ => rfl
  have old {k Y} : h.leg k Y ∈ Set.range e ↔ ∃ X : A.space.Sub, X.map j = Y := leg_mem_range j _ rfl rfl
  obtain ⟨S, s⟩ := B.exists_subfield e.isGround fun k t => by
    rw [(h.tripod k).deg, (h.tripod k).x, (h.tripod k).m]; exact ⟨old.2 ⟨_, rfl⟩, old.2 ⟨_, rfl⟩, old.2 ⟨_, rfl⟩⟩
  refine ⟨_, _, _, S, h.isCoord, Set.ext <| h.point.surjective.forall.2 fun z => ?_⟩
  rw [SetLike.mem_coe, s _ 0, h.step_point]; simp only [old]; simp only [Set.mem_range, h.point.apply_eq_iff_eq]
  exact ⟨by rintro ⟨a, rfl⟩ c; exact ⟨_, rfl⟩, z.exists_map j⟩

variable (A) in
theorem exists_descends_self : ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω'), (A.map j).Descends (A.map j) :=
  let ⟨E, h⟩ := exists_descends fun _ : Unit => A; ⟨_, _, _, E.j, h () ()⟩

variable (A) in
theorem exists_field : ∃ _ : Field A.Point, IsCoord (id : A.Point → _) ∧
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (K : Type) (_ : Field K) (f : (A.map j).Point → K),
      Infinite (A.map j).Point ∧ IsCoord f ∧ Nonempty (A.Point →+* K) := by
  obtain ⟨Ω', _, _, j, d⟩ := A.exists_descends_self
  have := d.infinite
  obtain ⟨K, _, f, S, h, s⟩ := A.exists_coord j
  let e : A.Point ≃ S := (Equiv.ofInjective _ h.restrict.injective).trans (.subtypeEquivRight (Set.ext_iff.1 s))
  let F := e.field
  let g : A.Point →+* K := S.subtype.comp e.ringEquiv.toRingHom
  have c : IsCoord g := h.restrict
  refine ⟨F, ⟨injective_id, fun z => g.injective ((c.zero z).trans g.map_zero.symm),
    fun z => g.injective ((c.one z).trans g.map_one.symm), fun n => ?_⟩, _, _, _, j, K, _, f, this, h, ⟨g⟩⟩
  rw [c.affine n, ← g.injective.eq_iff, g.map_add, g.map_mul, g.map_sub]; rfl

end Flags

instance pointFields : PointFields := ⟨fun A _ => A.exists_field.choose⟩

namespace Flags
variable [A.IsLine] (j : SitedFieldEmbedding Ω Ω')

variable (A) in
theorem isCoord_id : IsCoord (id : A.Point → _) := A.exists_field.choose_spec.1

theorem affine_iff {b c z w : A.Point} (n : b ≠ c) : Affine b c z w ↔ w = (c - b) * z + b := A.isCoord_id.affine n

theorem step_zero : (0 : A.Point).step = A.x := let ⟨_, _, _, e, _⟩ := Isom.exists_points A; A.isCoord_id.zero e ▸ e
theorem step_one : (1 : A.Point).step = A.m := let ⟨_, _, _, _, e⟩ := Isom.exists_points A; A.isCoord_id.one e ▸ e

theorem IsCoord.exists_ringHom {f : A.Point → K} (h : IsCoord f) (t : (2 : K) ≠ 0 → ∃ z : A.Point, z ≠ 0 ∧ z ≠ 1) :
    ∃ g : A.Point →+* K, ⇑g = f :=
  exists_ringHom_of_affine h.injective (h.zero step_zero) (h.one step_one) (fun n _ => (h.affine n).1 ((affine_iff n).2 rfl)) t

theorem exists_third_point {A' : Flags Ω'} (e : A.map j = A') [Infinite A'.Point] {f : A'.Point → K} (h : IsCoord f) (t : (2 : K) ≠ 0) :
    ∃ z : A.Point, z ≠ 0 ∧ z ≠ 1 := by
  subst e
  obtain ⟨K', _, f', S, h', s⟩ := A.exists_coord j
  obtain ⟨g, -⟩ := h.exists_ringHom fun _ => exists_third_element
  obtain ⟨g', -⟩ := h'.exists_ringHom fun _ => exists_third_element
  rw [← map_ofNat g, map_ne_zero, ← map_ne_zero g', map_ofNat] at t
  obtain ⟨z, e⟩ := s.ge (ofNat_mem S 2)
  refine ⟨z, ?_, ?_⟩ <;> rintro rfl
  · exact t (e.symm.trans (h'.restrict.zero step_zero))
  · exact one_ne_zero (α := K') (by linear_combination e.symm.trans (h'.restrict.one step_one))

variable (A) in
theorem exists_incl : ∃ g : A.Point →+* (A.map j).Point, ⇑g = fun z => z.map j :=
  (A.map j).isCoord_id.restrict.exists_ringHom fun t => by
    obtain ⟨_, _, _, j', K, _, f, _, h, ⟨g⟩⟩ := (A.map j).exists_field.choose_spec.2
    let g : (A.map j).Point →+* K := g
    exact exists_third_point _ (A.map_map j j').symm h (by rwa [← map_ofNat g, map_ne_zero])

variable (A) in
def incl : A.Point →+* (A.map j).Point := (A.exists_incl j).choose

theorem incl_apply (z) : A.incl j z = z.map j := congrFun (A.exists_incl j).choose_spec z

variable (A) in
abbrev extension (rich : (⊤ : SubField Ω).Rich → (⊤ : SubField Ω').Rich) : A.Extension := ⟨Ω', j, rich, A.incl j, fun _ _ => by rw [incl_apply]; rfl⟩

end Flags

theorem Line.Models.exists_ringEquiv {N : Type} [Finite N] [Nonempty N] {E : N × Fin 8 → Space Ω} [∀ i, Nontrivial (E i).Sub] {r : N}
    {B : Line (Model E) r} [A.IsLine] [Infinite B.Point] (h : B.Models A) : ∃ e : A.Point ≃+* B.Point, ⇑e = h.point :=
  have := h.point.infinite_iff.2 ‹_›
  let ⟨g, e⟩ := h.isCoord.exists_ringHom fun _ => exists_third_element
  ⟨.ofBijective g (e ▸ h.point.bijective), e⟩

end GaussianFoundations.Lines
