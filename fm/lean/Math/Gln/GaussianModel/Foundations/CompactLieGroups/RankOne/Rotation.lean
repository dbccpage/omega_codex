import Gln.GaussianModel.Foundations.CompactLieGroups.Defs
import Gln.GaussianModel.Foundations.CompactLieGroups.RankOne.Quaternions

noncomputable section
namespace GaussianFoundations.Lie
open Quaternion Set Topology Function Matrix

theorem descend {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    {p : X → Y} (c : Continuous p) (s : Surjective p) {f : X → Z} (k : Continuous f) (h : ∀ x y, p x = p y → f x = f y) :
    ∃ F : Y → Z, Continuous F ∧ ∀ x, F (p x) = f x :=
  have e (x) : f (surjInv s (p x)) = f x := h _ _ (surjInv_eq s _)
  ⟨f ∘ surjInv s, (c.isClosedMap.isQuotientMap c s).continuous_iff.2 (k.congr fun x => (e x).symm), e⟩

theorem equiv_of_same_ker {X Y Z : Type*} [Group X] [Group Y] [Group Z] [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z] (p : X →* Y) (c : Continuous p) (s : Surjective p) (f : X →* Z) (k : Continuous f) (t : Surjective f)
    (h : ∀ x, p x = 1 ↔ f x = 1) : Nonempty (Y ≃ₜ* Z) := by
  replace h (x y) : p x = p y ↔ f x = f y := by simpa [div_eq_one] using h (x / y)
  obtain ⟨F, cF, e⟩ := descend c s k fun x y => (h x y).1
  obtain ⟨P, cP, d⟩ := descend k t c fun x y => (h x y).2
  exact ⟨⟨⟨F, P, s.forall.2 (by simp [e, d]), t.forall.2 (by simp [e, d])⟩, s.forall₂.2 (by simp only [← map_mul, e, implies_true])⟩, cF, cP⟩

instance instIsTopologicalGroupSubtypeMatrixMemSubmonoidSpecialUnitaryGroupOfIsTopologicalRingOfContinuousStar {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R] [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R] :
    IsTopologicalGroup (specialUnitaryGroup n R) where
  continuous_inv := continuous_subtype_val.star.subtype_mk _

theorem star_eq_adjugate {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R] (A : specialUnitaryGroup n R) (i j) :
    star (A.1 j i) = A.1.adjugate i j :=
  congr($(left_inv_eq_right_inv A.2.1.1 (by simp [mul_adjugate, show A.1.det = 1 from A.2.2] : A.1 * A.1.adjugate = 1)) i j)

def pauli : ℍ →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
  map_one' := by simp [one_fin_two, Complex.ext_iff]
  map_mul' a b := by simp [Complex.ext_iff]; and_intros <;> ring

theorem det_pauli (q) : (pauli q).det = 1 ↔ q ∈ S3 := by
  rw [S3.mem]; simp [pauli, Complex.ext_iff]; grind

def toSU2 : S3 →* SU2 := (pauli.comp (Submonoid.unitSphere ℍ).subtype).codRestrict _ fun q : S3 => by
  have : star (pauli q) = pauli q.1⁻¹ := by simp [← Matrix.ext_iff, S3.inv_eq, pauli, Complex.ext_iff]
  exact ⟨mem_unitaryGroup_iff.2 (show pauli q * star (pauli q) = 1 by simp [this, ← map_mul, ne_zero_of_mem_unit_sphere q]), (det_pauli q).2 q.2⟩

theorem toSU2_val (q) : (toSU2 q).1 = pauli q := rfl

theorem toSU2_bijective : Bijective toSU2 := by
  refine ⟨fun a b h => ?_, fun A => ?_⟩
  · simp [Subtype.ext_iff, toSU2_val, pauli] at h
    exact S3.ext_iff.2 (by tauto)
  have e : pauli ⟨(A.1 0 0).re, (A.1 0 0).im, (A.1 0 1).re, (A.1 0 1).im⟩ = A := by
    have := star_eq_adjugate A
    simp [← Matrix.ext_iff, pauli, adjugate_fin_two, Complex.ext_iff] at this ⊢; grind
  exact ⟨⟨_, (det_pauli _).1 (e ▸ A.2.2)⟩, Subtype.ext e⟩

def S3.equivSU2 : S3 ≃ₜ* SU2 :=
  have c : Continuous pauli := by simp only [pauli, MonoidHom.coe_mk, OneHom.coe_mk, Complex.mk_eq_add_mul_I]; fun_prop
  .mk' (Continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ toSU2_bijective) ((c.comp continuous_subtype_val).subtype_mk _)) toSU2.map_mul

def euler : ℍ →* Matrix (Fin 3) (Fin 3) ℝ where
  toFun q := let a := q.re; let b := q.imI; let c := q.imJ; let d := q.imK
    !![a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2, 2 * (b * c - a * d), 2 * (b * d + a * c);
      2 * (b * c + a * d), a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2, 2 * (c * d - a * b);
      2 * (b * d - a * c), 2 * (c * d + a * b), a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2]
  map_one' := by simp [one_fin_three]
  map_mul' a b := by simp; and_intros <;> ring

def rot : S3 →* SpecialOrthogonalThree := (euler.comp (Submonoid.unitSphere ℍ).subtype).codRestrict _ fun q : S3 => by
  have : star (euler q) = euler q.1⁻¹ := by simp [← Matrix.ext_iff, Fin.forall_fin_succ, S3.inv_eq, euler, sub_eq_add_neg]
  refine ⟨mem_unitaryGroup_iff.2 (show euler q * star (euler q) = 1 by simp [this, ← map_mul, ne_zero_of_mem_unit_sphere q]), ?_⟩
  show (euler q).det = 1
  refine .trans ?_ (congr($(S3.sum_sq q) ^ 3).trans (one_pow 3))
  simp [euler, det_fin_three]; ring

theorem rot_val (q) : (rot q).1 = euler q := rfl

@[fun_prop] theorem continuous_rot : Continuous rot :=
  have c : Continuous euler := by simp only [euler, MonoidHom.coe_mk, OneHom.coe_mk]; fun_prop
  (c.comp continuous_subtype_val).subtype_mk _

theorem rot_eq_one {q} : rot q = 1 ↔ q = 1 ∨ q = -1 := by
  rw [Subtype.ext_iff, rot_val]
  refine ⟨fun h => S3.sq_eq_one (S3.re_eq_one.1 ?_), by rintro (rfl | rfl) <;> simp [euler, one_fin_three]⟩
  have := S3.sum_sq q
  simp [euler, one_fin_three] at h ⊢; grind

theorem rot_eq {p q} : rot p = rot q ↔ p = q ∨ p = -q := by
  rw [← div_eq_one, ← map_div, rot_eq_one]; simp [div_eq_iff_eq_mul]

theorem rot_surjective : Surjective rot := fun A => by
  have o (i j) := congr($(A.2.1.1) i j)
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at o
  let u (j) : S3 := ⟨⟨0, A.1 0 j, A.1 1 j, A.1 2 j⟩, S3.mem.2 (by simpa [sq] using o j j)⟩
  obtain ⟨g, e⟩ := S3.conj_pair (u := S3.I) (v := S3.J) (u' := u 0) (v' := u 1) rfl rfl rfl rfl (by have := o 0 1; simp [u] at this ⊢; linarith)
  have h : ∀ i, (rot g).1 i 0 = A.1 i 0 ∧ (rot g).1 i 1 = A.1 i 1 := by
    simp [S3.ext_iff, S3.inv_eq, u] at e
    simp [Fin.forall_fin_succ, rot_val, euler]; and_intros <;> linarith
  refine ⟨g, Subtype.ext (Matrix.ext fun i j => ?_)⟩
  fin_cases j
  exacts [(h i).1, (h i).2, (star_eq_adjugate (rot g) 2 i).trans (.trans (by fin_cases i <;> simp [adjugate_fin_three, h]) (star_eq_adjugate A 2 i).symm)]

instance : CompactSpace SpecialOrthogonalThree := rot_surjective.compactSpace continuous_rot
instance : ConnectedSpace SpecialOrthogonalThree := rot_surjective.connectedSpace continuous_rot
instance : CompactSpace SU2 := S3.equivSU2.toHomeomorph.compactSpace
instance : ConnectedSpace SU2 := S3.equivSU2.surjective.connectedSpace S3.equivSU2.continuous

open scoped Matrix.Norms.Operator in
instance : IsLie SpecialOrthogonalThree := ⟨Galois.noSmallSubgroups_of_injective SpecialOrthogonalThree.subtype continuous_subtype_val Subtype.val_injective⟩
open scoped Matrix.Norms.Operator in
instance : IsLie SU2 := ⟨Galois.noSmallSubgroups_of_injective SU2.subtype continuous_subtype_val Subtype.val_injective⟩
instance : IsLie S3 := ⟨Galois.noSmallSubgroups_of_injective (G := S3) (Submonoid.unitSphere ℍ).subtype continuous_subtype_val Subtype.val_injective⟩

theorem SpecialOrthogonalThree.noncomm : ∃ a b : SpecialOrthogonalThree, a * b ≠ b * a :=
  ⟨rot S3.I, rot ⟨⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩, S3.mem.2 (by norm_num)⟩, by norm_num [Subtype.ext_iff, rot_val, euler]⟩

instance : IsSimpleGroup SpecialOrthogonalThree where
  exists_pair_ne := have ⟨_, _, h⟩ := SpecialOrthogonalThree.noncomm; ⟨_, _, h⟩
  eq_bot_or_eq_top_of_normal N _ := or_iff_not_imp_right.2 fun t => N.eq_bot_iff_forall.2 <| rot_surjective.forall.2 fun _ m =>
    rot_eq_one.2 (S3.normal (N.comap rot) (fun e => t (Subgroup.comap_injective rot_surjective e)) m)

theorem SpecialOrthogonalThree.isSimple : IsSimple SpecialOrthogonalThree := ⟨SpecialOrthogonalThree.noncomm, fun _ n _ => n.eq_bot_or_eq_top⟩

theorem SpecialOrthogonalThree.center_eq_bot : Subgroup.center SpecialOrthogonalThree = ⊥ := (Subgroup.Normal.eq_bot_or_eq_top inferInstance).resolve_right fun e =>
  have ⟨a, b, h⟩ := SpecialOrthogonalThree.noncomm
  h (Subgroup.mem_center_iff.1 (e ▸ trivial) a)

end GaussianFoundations.Lie
