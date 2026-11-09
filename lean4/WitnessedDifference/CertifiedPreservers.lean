import WitnessedDifference.FiniteHermitianization

/-!
# Certified pure-ray separation and rational phases

The supplied compatible form and complex structure are the preceding R9
construction. Positive definiteness is an explicit additional hypothesis.
No preserver classification, arithmetic norm criterion or implementation
correctness is postulated here. This core-only module proves its declared
algebraic statements directly over cleared denominators with zero Classical.choice.
-/

namespace WitnessedDifference.CertifiedPreservers

open WitnessedDifference.FiniteHermitianization

set_option linter.checkUnivs false
set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

universe u

def PositiveDefinite {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) : Prop :=
  ∀ x, F.form x x = 0 → x = vzero

theorem form_zero_left {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) : F.form vzero x = 0 := by
  have hv : vzero = vsmul (0 : Int) x := by
    funext i
    simp [vzero, vsmul]
  rw [hv, F.smul_left]
  omega

theorem form_positive {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (x : QVec ι) (hx : x ≠ vzero) : 0 < F.form x x := by
  have hn := F.nonnegative x
  have hne : F.form x x ≠ 0 := fun h => hx (hpos x h)
  omega

theorem form_smul_self {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (z : GaussianRat) (x : QVec ι) :
    F.form (complexSmul C z x) (complexSmul C z x) = gnorm z * F.form x x := by
  have h := congrArg GaussianRat.re (hermitian_smul_left F z x (complexSmul C z x))
  rw [hermitian_smul_right F z x x, hermitian_self] at h
  simp only [hermitian, gmul, gconj, gnorm] at h ⊢
  rw [h]
  int_ring

/-- An unnormalised residual avoids any hidden square root or division. -/
def separationResidual {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) : QVec ι :=
  vadd (vsmul (F.form x x) y) (vneg (complexSmul C (hermitian F x y) x))

theorem separation_residual_identity {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    F.form (separationResidual F x y) (separationResidual F x y) =
      F.form x x * (F.form x x * F.form y y - gnorm (hermitian F x y)) := by
  have hsym := F.symmetric y x
  have hJ := F.symmetric y (C.J x)
  have hxx := hermitian_self_im_zero F x
  simp only [hermitian] at hxx
  have hxJx : F.form x (C.J x) = 0 := by
    rw [F.symmetric x (C.J x), hxx]
  simp only [separationResidual, F.add_left, form_add_right,
    F.smul_left, form_smul_right, form_neg_left, form_neg_right,
    complexSmul, hermitian, gnorm, form_J_isometry]
  rw [hsym, hJ, hxx, hxJx]
  int_ring

theorem int_nonneg_of_pos_mul_nonneg {a b : Int} (ha : 0 < a) (hab : 0 ≤ a * b) : 0 ≤ b := by
  if hb : 0 ≤ b then
    exact hb
  else
    have hnb : 1 ≤ -b := by omega
    have h1 : 1 * 1 ≤ a * (-b) := Int.mul_le_mul ha hnb (by decide) (by omega)
    have h2 : a * (-b) = -(a * b) := by int_ring
    omega

theorem cauchy_schwarz {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (x y : QVec ι) (hx : x ≠ vzero) :
    gnorm (hermitian F x y) ≤ F.form x x * F.form y y := by
  have hr := form_positive F hpos x hx
  have hn := F.nonnegative (separationResidual F x y)
  rw [separation_residual_identity] at hn
  have hdiff := int_nonneg_of_pos_mul_nonneg hr hn
  omega

/-- Cleared-denominator transition numerator `|h(x, y)|²`. -/
def transition {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) : Int :=
  gnorm (hermitian F x y)

theorem transition_bounds {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (x y : QVec ι) (hx : x ≠ vzero) :
    0 ≤ transition F x y ∧ transition F x y ≤ F.form x x * F.form y y :=
  ⟨gnorm_nonnegative (hermitian F x y), cauchy_schwarz F hpos x y hx⟩

theorem transition_self {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) :
    transition F x x = F.form x x * F.form x x := by
  unfold transition
  rw [hermitian_self]
  simp only [gnorm]
  int_ring

def SameRay {ι : Type u} (C : ComplexStructure ι) (x y : QVec ι) : Prop :=
  ∃ z : GaussianRat, z ≠ gzero ∧ y = complexSmul C z x

theorem transition_one_implies_same_ray {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (x y : QVec ι) (hx1 : F.form x x = 1) (hy1 : F.form y y = 1)
    (hone : transition F x y = 1) : SameRay C x y := by
  have hz : F.form (separationResidual F x y) (separationResidual F x y) = 0 := by
    rw [separation_residual_identity, hx1, hy1]
    dsimp [transition] at hone
    rw [hone]
    rfl
  have hw := hpos _ hz
  refine ⟨hermitian F x y, ?_, ?_⟩
  · intro hzero
    dsimp [transition] at hone
    rw [hzero] at hone
    cases hone
  · funext j
    have hj := congrFun hw j
    simp only [separationResidual, vadd, vsmul, vneg, hx1, vzero] at hj
    omega

theorem gnorm_conj (z : GaussianRat) : gnorm (gconj z) = gnorm z := by
  simp only [gnorm, gconj]
  int_ring

theorem transition_scale_left {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) (z : GaussianRat) (hz : gnorm z = 1) :
    transition F (complexSmul C z x) y = transition F x y := by
  unfold transition
  rw [hermitian_smul_left, gnorm_mul, gnorm_conj, hz, Int.one_mul]

theorem transition_symmetric {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    transition F x y = transition F y x := by
  unfold transition
  rw [hermitian_conjugate_symmetry F x y, gnorm_conj]

theorem transition_scale_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) (z : GaussianRat) (hz : gnorm z = 1) :
    transition F x (complexSmul C z y) = transition F x y := by
  rw [transition_symmetric F x, transition_scale_left F y x z hz,
    transition_symmetric F y x]

theorem transition_representative_independent {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) (a b : GaussianRat)
    (ha : gnorm a = 1) (hb : gnorm b = 1) :
    transition F (complexSmul C a x) (complexSmul C b y) = transition F x y := by
  rw [transition_scale_left F x _ a ha, transition_scale_right F x y b hb]

theorem table_injective_iff_same_ray {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (x y : QVec ι) (hx1 : F.form x x = 1) (hy1 : F.form y y = 1) :
    (∀ v, transition F x v = transition F y v) ↔
      (∃ z : GaussianRat, gnorm z = 1 ∧ y = complexSmul C z x) := by
  constructor
  · intro h
    have hone : transition F x y = 1 := by
      rw [h y, transition_self F y, hy1]
      rfl
    have hsr := transition_one_implies_same_ray F hpos x y hx1 hy1 hone
    have hz : F.form (separationResidual F x y) (separationResidual F x y) = 0 := by
      rw [separation_residual_identity, hx1, hy1]
      dsimp [transition] at hone
      rw [hone]
      rfl
    have hw := hpos _ hz
    refine ⟨hermitian F x y, hone, ?_⟩
    funext j
    have hj := congrFun hw j
    simp only [separationResidual, vadd, vsmul, vneg, hx1, vzero] at hj
    omega
  · rintro ⟨z, hz, rfl⟩ v
    exact (transition_scale_left F x v z hz).symm

/-- Cleared-denominator rational circle point `(1 - t², 2t)` of norm `(1 + t²)²`. -/
def phase (t : Int) : GaussianRat :=
  ⟨1 - t * t, t + t⟩

theorem phase_has_unit_norm (t : Int) :
    gnorm (phase t) = (1 + t * t) * (1 + t * t) := by
  simp only [gnorm, phase]
  int_ring

theorem phase_counterexample :
    gnorm (⟨3, 4⟩ : GaussianRat) = 25 ∧
      (⟨3, 4⟩ : GaussianRat) ≠ ⟨5, 0⟩ ∧
      (⟨3, 4⟩ : GaussianRat) ≠ ⟨-5, 0⟩ ∧
      (⟨3, 4⟩ : GaussianRat) ≠ ⟨0, 5⟩ ∧
      (⟨3, 4⟩ : GaussianRat) ≠ ⟨0, -5⟩ := by
  decide

theorem phase_inverse (t : Int) : (phase t).im = t + t := rfl

theorem phase_injective (s t : Int) (h : phase s = phase t) : s = t := by
  have him := congrArg GaussianRat.im h
  dsimp [phase] at him
  omega

theorem phase_covers_unit_norm (z : GaussianRat) (hn : gnorm z = 1)
    (hre : z.re = 1) : z = phase 0 := by
  have him2 : z.im * z.im = 0 := by
    dsimp [gnorm] at hn
    rw [hre] at hn
    omega
  have him0 := int_sq_eq_zero him2
  apply gaussian_ext
  · exact hre
  · exact him0

theorem int_sq_eq_one {x : Int} (h : x * x = 1) : x = 1 ∨ x = -1 := by
  if h1 : x = 1 then exact Or.inl h1
  else if hm1 : x = -1 then exact Or.inr hm1
  else if h0 : x = 0 then subst h0; revert h; decide
  else if hgt : 2 ≤ x then
    have hp : 2 * 2 ≤ x * x := Int.mul_le_mul hgt hgt (by decide) (by omega)
    exact False.elim (by omega)
  else
    have hlt : 2 ≤ -x := by omega
    have hp : 2 * 2 ≤ (-x) * (-x) := Int.mul_le_mul hlt hlt (by decide) (by omega)
    have heq : (-x) * (-x) = x * x := by int_ring
    exact False.elim (by omega)

theorem unit_norm_phase_classification (z : GaussianRat) :
    gnorm z = 1 ↔ z = gone ∨ z = gneg gone ∨ z = gi ∨ z = gneg gi := by
  constructor
  · intro hn
    dsimp [gnorm] at hn
    have hre2 := rat_square_nonnegative z.re
    have him2 := rat_square_nonnegative z.im
    if h0 : z.re * z.re = 0 then
      have hre0 := int_sq_eq_zero h0
      have him1 : z.im * z.im = 1 := by omega
      rcases int_sq_eq_one him1 with him_pos | him_neg
      · exact Or.inr (Or.inr (Or.inl (gaussian_ext hre0 him_pos)))
      · exact Or.inr (Or.inr (Or.inr (gaussian_ext hre0 him_neg)))
    else
      have him0_sq : z.im * z.im = 0 := by omega
      have him0 := int_sq_eq_zero him0_sq
      have hre1 : z.re * z.re = 1 := by omega
      rcases int_sq_eq_one hre1 with hre_pos | hre_neg
      · exact Or.inl (gaussian_ext hre_pos him0)
      · exact Or.inr (Or.inl (gaussian_ext hre_neg him0))
  · rintro (rfl | rfl | rfl | rfl) <;> decide

theorem equal_multiplier_iff_unit_phase (a : GaussianRat) :
    gnorm a * 1 = 1 ↔ gnorm a = 1 := by
  constructor <;> intro h <;> omega

/-- The scalar-linearity input is explicit; no field classification is an axiom. -/
structure RationalScalarHom where
  toFun : GaussianRat → GaussianRat
  map_add : ∀ z w, toFun (gadd z w) = gadd (toFun z) (toFun w)
  map_mul : ∀ z w, toFun (gmul z w) = gmul (toFun z) (toFun w)
  fix_rational : ∀ r : Int, toFun ⟨r, 0⟩ = ⟨r, 0⟩

theorem int_mul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  if ha : a = 0 then exact Or.inl ha
  else if hb : b = 0 then exact Or.inr hb
  else
    have hsq : (a * a) * (b * b) = 0 := by
      calc (a * a) * (b * b) = (a * b) * (a * b) := by int_ring
        _ = 0 * 0 := by rw [h]
        _ = 0 := rfl
    have ha2 : 1 ≤ a * a := by
      have hnn := rat_square_nonnegative a
      if ha0 : a * a = 0 then exact False.elim (ha (int_sq_eq_zero ha0))
      else omega
    have hb2 : 1 ≤ b * b := by
      have hnn := rat_square_nonnegative b
      if hb0 : b * b = 0 then exact False.elim (hb (int_sq_eq_zero hb0))
      else omega
    have hp := Int.mul_le_mul ha2 hb2 (by decide) (by omega)
    exact False.elim (by omega)

theorem square_minus_one_roots (z : GaussianRat) (h : gmul z z = gneg gone) :
    z = gi ∨ z = gneg gi := by
  have hre := congrArg GaussianRat.re h
  have him := congrArg GaussianRat.im h
  have ha := rat_square_nonnegative z.re
  simp only [gmul, gneg, gone] at hre him
  have hprod : z.re * z.im = 0 := by
    have hcomm : z.im * z.re = z.re * z.im := Int.mul_comm z.im z.re
    rw [hcomm] at him
    omega
  rcases int_mul_eq_zero hprod with hre0 | him0
  · have him1 : z.im * z.im = 1 := by rw [hre0] at hre; omega
    rcases int_sq_eq_one him1 with him_pos | him_neg
    · exact Or.inl (gaussian_ext hre0 him_pos)
    · exact Or.inr (gaussian_ext hre0 him_neg)
  · rw [him0] at hre
    exact False.elim (by omega)

theorem rational_scalar_hom_two_branches (φ : RationalScalarHom) :
    (∀ z, φ.toFun z = z) ∨ (∀ z, φ.toFun z = gconj z) := by
  have hs := φ.map_mul gi gi
  rw [gi_square] at hs
  have hm : φ.toFun (gneg gone) = gneg gone := φ.fix_rational (-1)
  rw [hm] at hs
  have expand (z : GaussianRat) :
      φ.toFun z = gadd ⟨z.re, 0⟩ (gmul ⟨z.im, 0⟩ (φ.toFun gi)) := by
    have hz : z = gadd ⟨z.re, 0⟩ (gmul ⟨z.im, 0⟩ gi) := by
      apply gaussian_ext <;> simp only [gadd, gmul, gi] <;> omega
    conv => lhs; rw [hz]
    rw [φ.map_add, φ.map_mul, φ.fix_rational, φ.fix_rational]
  rcases square_minus_one_roots (φ.toFun gi) hs.symm with hi | hi
  · left
    intro z
    rw [expand, hi]
    apply gaussian_ext <;> simp only [gadd, gmul, gi] <;> omega
  · right
    intro z
    rw [expand, hi]
    apply gaussian_ext <;> simp only [gadd, gmul, gi, gneg, gconj] <;> omega

def rayProjection {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (g x : QVec ι) : QVec ι :=
  complexSmul C (hermitian F g x) g

theorem projection_pairing {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (g x : QVec ι) (hg : F.form g g = 1) :
    hermitian F g (rayProjection F g x) = hermitian F g x := by
  unfold rayProjection
  rw [hermitian_smul_right, hermitian_self, hg]
  exact gmul_one (hermitian F g x)

theorem projection_idempotent {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (g x : QVec ι) (hg : F.form g g = 1) :
    rayProjection F g (rayProjection F g x) = rayProjection F g x := by
  change complexSmul C (hermitian F g (rayProjection F g x)) g = _
  rw [projection_pairing F g x hg]
  rfl

theorem projection_selfadjoint {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (g x y : QVec ι) :
    hermitian F (rayProjection F g x) y = hermitian F x (rayProjection F g y) := by
  unfold rayProjection
  rw [hermitian_smul_left, hermitian_smul_right,
    hermitian_conjugate_symmetry F x g]
  apply gaussian_ext <;> simp only [gmul, gconj] <;> int_ring

theorem projection_probability {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (g x : QVec ι) (hg : F.form g g = 1) :
    F.form (rayProjection F g x) (rayProjection F g x) =
      transition F x g := by
  unfold rayProjection
  rw [form_smul_self, hg, Int.mul_one, transition_symmetric F x g]
  rfl

theorem projection_zero_iff_zero_probability {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (g x : QVec ι) (hg : F.form g g = 1) :
    rayProjection F g x = vzero ↔ transition F x g = 0 := by
  have hp := projection_probability F g x hg
  constructor
  · intro hz
    rw [hz, form_zero_left] at hp
    exact hp.symm
  · intro hz
    apply hpos
    rw [hp, hz]

theorem projection_same_ray_at_positive_probability {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (g x : QVec ι) (hg : F.form g g = 1)
    (hp : 0 < transition F x g) : SameRay C g (rayProjection F g x) := by
  refine ⟨hermitian F g x, ?_, rfl⟩
  intro hz
  have he : rayProjection F g x = vzero := by
    unfold rayProjection
    rw [hz]
    funext j
    simp only [complexSmul, gzero, vadd, vsmul, vzero]
    omega
  have hzero := (projection_zero_iff_zero_probability F hpos g x hg).mp he
  omega

theorem projection_complement_mass {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (g x : QVec ι) (hg : F.form g g = 1) :
    F.form (rayProjection F g x) (rayProjection F g x) +
      F.form (vadd x (vneg (rayProjection F g x)))
        (vadd x (vneg (rayProjection F g x))) = F.form x x := by
  have hs := congrArg GaussianRat.re (projection_selfadjoint F g x (rayProjection F g x))
  rw [projection_idempotent F g x hg] at hs
  have hsym := F.symmetric (rayProjection F g x) x
  simp only [hermitian] at hs
  simp only [F.add_left, form_add_right, form_neg_left, form_neg_right]
  omega

end WitnessedDifference.CertifiedPreservers
