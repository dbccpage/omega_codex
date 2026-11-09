import WitnessedDifference.FiniteHermitianization

/-!
# Certified pure-ray separation and rational phases

The supplied compatible form and complex structure are the preceding R9
construction. Positive definiteness is an explicit additional hypothesis.
No preserver classification, arithmetic norm criterion or implementation
correctness is postulated here. This core-only module proves its declared
algebraic statements directly over exact rationals with zero Classical.choice.
-/

namespace WitnessedDifference.CertifiedPreservers

open WitnessedDifference.FiniteHermitianization

set_option linter.checkUnivs false
set_option linter.unusedSimpArgs false

universe u

def PositiveDefinite {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) : Prop :=
  ∀ x, F.form x x = 0 → x = vzero

theorem form_zero_left {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x : QVec ι) : F.form vzero x = 0 := by
  have hv : vzero = vsmul (0 : Rat) x := by
    funext i
    dsimp [vzero, vsmul]
    exact (Q.zero_mul (x i)).symm
  rw [hv, F.smul_left, Q.zero_mul]

theorem form_positive {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (x : QVec ι) (hx : x ≠ vzero) : 0 < F.form x x := by
  have hn := F.nonnegative x
  have hne : F.form x x ≠ 0 := fun h => hx (hpos x h)
  exact Q.pos_of_nonneg_of_ne_zero hn hne

theorem form_smul_self {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (z : GaussianRat) (x : QVec ι) :
    F.form (complexSmul C z x) (complexSmul C z x) = gnorm z * F.form x x := by
  have h := congrArg GaussianRat.re (hermitian_smul_left F z x (complexSmul C z x))
  rw [hermitian_smul_right F z x x, hermitian_self] at h
  simp only [hermitian, gmul, gconj, gnorm] at h ⊢
  rw [h]
  rat_ring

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
  rat_ring

theorem cauchy_schwarz {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (x y : QVec ι) (hx : x ≠ vzero) :
    gnorm (hermitian F x y) ≤ F.form x x * F.form y y := by
  have hr := form_positive F hpos x hx
  have hn := F.nonnegative (separationResidual F x y)
  rw [separation_residual_identity] at hn
  have hm : F.form x x * 0 ≤
      F.form x x * (F.form x x * F.form y y - gnorm (hermitian F x y)) := by
    rw [Q.mul_zero]
    exact hn
  have he := Q.le_of_mul_le_mul_left hm hr
  exact (Q.le_iff_sub_nonneg _ _).mpr he

def transition {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) : Rat :=
  gnorm (hermitian F x y) / (F.form x x * F.form y y)

theorem transition_bounds {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (x y : QVec ι) (hx : x ≠ vzero) (hy : y ≠ vzero) :
    0 ≤ transition F x y ∧ transition F x y ≤ 1 := by
  have hd := Q.mul_pos (form_positive F hpos x hx) (form_positive F hpos y hy)
  have hdn : F.form x x * F.form y y ≠ 0 := Q.ne_of_gt hd
  have hn := gnorm_nonnegative (hermitian F x y)
  have hc := cauchy_schwarz F hpos x y hx
  have he : transition F x y * (F.form x x * F.form y y) =
      gnorm (hermitian F x y) := Q.div_mul_cancel hdn
  constructor
  · apply Q.le_of_mul_le_mul_right (c := F.form x x * F.form y y) _ hd
    rw [Q.zero_mul, he]
    exact hn
  · apply Q.le_of_mul_le_mul_right (c := F.form x x * F.form y y) _ hd
    rw [Q.one_mul, he]
    exact hc

theorem transition_self {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (x : QVec ι) (hx : x ≠ vzero) : transition F x x = 1 := by
  have hr := form_positive F hpos x hx
  have hnn : F.form x x * F.form x x ≠ 0 := Q.ne_of_gt (Q.mul_pos hr hr)
  unfold transition
  rw [hermitian_self]
  dsimp [gnorm]
  have h0 : F.form x x * F.form x x + 0 * 0 = F.form x x * F.form x x := by rat_ring
  rw [h0]
  exact Q.div_self hnn

def SameRay {ι : Type u} (C : ComplexStructure ι) (x y : QVec ι) : Prop :=
  ∃ z : GaussianRat, z ≠ gzero ∧ y = complexSmul C z x

theorem transition_one_implies_same_ray {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (x y : QVec ι) (hx : x ≠ vzero) (hy : y ≠ vzero)
    (hone : transition F x y = 1) : SameRay C x y := by
  have hr := form_positive F hpos x hx
  have hs := form_positive F hpos y hy
  have hrn : F.form x x ≠ 0 := Q.ne_of_gt hr
  have hdn : F.form x x * F.form y y ≠ 0 := Q.ne_of_gt (Q.mul_pos hr hs)
  have he : gnorm (hermitian F x y) = F.form x x * F.form y y := by
    have h1 := (Q.div_eq_iff hdn).mp hone
    rw [Q.one_mul] at h1
    exact h1
  have hz : F.form (separationResidual F x y) (separationResidual F x y) = 0 := by
    rw [separation_residual_identity, he, Q.sub_self, Q.mul_zero]
  have hw := hpos _ hz
  let z : GaussianRat := ⟨F.form x y / F.form x x, F.form (C.J x) y / F.form x x⟩
  have hmap : y = complexSmul C z x := by
    funext j
    have hj := congrFun hw j
    simp only [separationResidual, vadd, vsmul, vneg, complexSmul, hermitian, vzero] at hj
    have ha := Q.div_mul_cancel (a := F.form x y) hrn
    have hb := Q.div_mul_cancel (a := F.form (C.J x) y) hrn
    dsimp [complexSmul, vadd, vsmul, z]
    apply Q.eq_of_sub_eq_zero
    have hmul : (y j - (F.form x y / F.form x x * x j + F.form (C.J x) y / F.form x x * C.J x j)) * F.form x x = 0 := by
      calc (y j - (F.form x y / F.form x x * x j + F.form (C.J x) y / F.form x x * C.J x j)) * F.form x x
        _ = F.form x x * y j - ((F.form x y / F.form x x * F.form x x) * x j + (F.form (C.J x) y / F.form x x * F.form x x) * C.J x j) := by rat_ring
        _ = F.form x x * y j - (F.form x y * x j + F.form (C.J x) y * C.J x j) := by rw [ha, hb]
        _ = F.form x x * y j + -(F.form x y * x j + F.form (C.J x) y * C.J x j) := by rat_ring
        _ = 0 := hj
    rcases Q.mul_eq_zero.mp hmul with h0 | h0
    · exact h0
    · exact False.elim (hrn h0)
  refine ⟨z, ?_, hmap⟩
  intro hzero
  rw [hzero] at hmap
  have hyzero : y = vzero := by
    funext j
    have hj := congrFun hmap j
    dsimp [complexSmul, gzero, vadd, vsmul, vzero] at hj ⊢
    rw [hj]
    rat_ring
  exact hy hyzero

theorem gnorm_conj (z : GaussianRat) : gnorm (gconj z) = gnorm z := by
  dsimp [gnorm, gconj]
  rat_ring

theorem transition_scale_left {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) (z : GaussianRat) (hz : z ≠ gzero) :
    transition F (complexSmul C z x) y = transition F x y := by
  have hn : gnorm z ≠ 0 := fun h => hz ((gnorm_eq_zero_iff z).mp h)
  unfold transition
  rw [hermitian_smul_left, gnorm_mul, gnorm_conj, form_smul_self]
  have hc := Q.mul_inv_cancel (gnorm z) hn
  calc (gnorm z * gnorm (hermitian F x y)) / ((gnorm z * F.form x x) * F.form y y)
    _ = (gnorm z * (gnorm z)⁻¹) * (gnorm (hermitian F x y) / (F.form x x * F.form y y)) := by
      simp only [Q.div_def, Q.inv_mul_rev, Q.mul_assoc, Q.mul_comm, Q.mul_left_comm]
    _ = 1 * (gnorm (hermitian F x y) / (F.form x x * F.form y y)) := by rw [hc]
    _ = gnorm (hermitian F x y) / (F.form x x * F.form y y) := Q.one_mul _

theorem transition_symmetric {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) :
    transition F x y = transition F y x := by
  unfold transition
  rw [hermitian_conjugate_symmetry F x y, gnorm_conj]
  rw [Q.mul_comm (F.form x x) (F.form y y)]

theorem transition_scale_right {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) (z : GaussianRat) (hz : z ≠ gzero) :
    transition F x (complexSmul C z y) = transition F x y := by
  rw [transition_symmetric F x, transition_scale_left F y x z hz,
    transition_symmetric F y x]

theorem transition_representative_independent {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (x y : QVec ι) (a b : GaussianRat)
    (ha : a ≠ gzero) (hb : b ≠ gzero) :
    transition F (complexSmul C a x) (complexSmul C b y) = transition F x y := by
  rw [transition_scale_left F x _ a ha, transition_scale_right F x y b hb]

theorem table_injective_iff_same_ray {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (x y : QVec ι) (hx : x ≠ vzero) (hy : y ≠ vzero) :
    (∀ v, v ≠ vzero → transition F x v = transition F y v) ↔ SameRay C x y := by
  constructor
  · intro h
    apply transition_one_implies_same_ray F hpos x y hx hy
    rw [h y hy, transition_self F hpos y hy]
  · rintro ⟨z, hz, rfl⟩ v _
    exact (transition_scale_left F x v z hz).symm

theorem one_add_sq_pos (t : Rat) : 0 < 1 + t * t := by
  induction t using Quotient.ind with
  | _ t =>
    change 0 * (1 * (t.den * t.den)) < (1 * (t.den * t.den) + (t.num * t.num) * 1) * 1
    have hd := Int.mul_pos t.den_pos t.den_pos
    have hsq := int_sq_nonneg t.num
    have h0 : 0 * (1 * (t.den * t.den)) = 0 := Int.zero_mul _
    omega

theorem one_add_sq_ne_zero (t : Rat) : 1 + t * t ≠ 0 :=
  Q.ne_of_gt (one_add_sq_pos t)

/-- The rational circle, not merely four roots of unity, supplies equal-multiplier phases. -/
def phase (t : Rat) : GaussianRat :=
  ⟨(1 - t * t) / (1 + t * t), (2 * t) / (1 + t * t)⟩

theorem phase_has_unit_norm (t : Rat) : gnorm (phase t) = 1 := by
  have hd := one_add_sq_ne_zero t
  have hdd := Q.mul_ne_zero hd hd
  dsimp [gnorm, phase]
  rw [Q.div_mul_div, Q.div_mul_div, Q.add_div]
  apply (Q.div_eq_iff hdd).mpr
  rat_ring

theorem phase_counterexample :
    gnorm (⟨3/5, 4/5⟩ : GaussianRat) = 1 ∧
      (⟨3/5, 4/5⟩ : GaussianRat) ≠ gone ∧
      (⟨3/5, 4/5⟩ : GaussianRat) ≠ gneg gone ∧
      (⟨3/5, 4/5⟩ : GaussianRat) ≠ gi ∧
      (⟨3/5, 4/5⟩ : GaussianRat) ≠ gneg gi := by
  decide

theorem phase_inverse (t : Rat) : (phase t).im / (1 + (phase t).re) = t := by
  have hd := one_add_sq_ne_zero t
  have hre : 1 + (phase t).re = 2 / (1 + t * t) := by
    dsimp [phase]
    apply (Q.eq_div_iff hd).mpr
    rw [Q.add_mul, Q.one_mul, Q.div_mul_cancel hd]
    rat_ring
    rfl
  have h2 : (2 : Rat) ≠ 0 := by decide
  have h1re : 1 + (phase t).re ≠ 0 := by
    rw [hre]
    intro h0
    have hmul := (Q.div_eq_iff hd).mp h0
    rw [Q.zero_mul] at hmul
    exact h2 hmul
  apply (Q.div_eq_iff h1re).mpr
  rw [hre]
  dsimp [phase]
  apply (Q.div_eq_iff hd).mpr
  calc 2 * t
    _ = t * (2 / (1 + t * t) * (1 + t * t)) := by rw [Q.div_mul_cancel hd]; rat_ring
    _ = t * (2 / (1 + t * t)) * (1 + t * t) := by rat_ring

theorem phase_injective (s t : Rat) (h : phase s = phase t) : s = t := by
  have hs := phase_inverse s
  have ht := phase_inverse t
  rw [h] at hs
  exact hs.symm.trans ht

theorem phase_covers_unit_norm (z : GaussianRat) (hn : gnorm z = 1)
    (hne : z.re ≠ -1) : z = phase (z.im / (1 + z.re)) := by
  have hd : 1 + z.re ≠ 0 := by
    intro h0
    apply hne
    calc z.re
      _ = (1 + z.re) - 1 := by rat_ring
      _ = 0 - 1 := by rw [h0]
      _ = -1 := by rfl
  have hc : (z.im / (1 + z.re)) * (1 + z.re) = z.im := Q.div_mul_cancel hd
  generalize z.im / (1 + z.re) = t at hc ⊢
  have htd := one_add_sq_ne_zero t
  dsimp [gnorm] at hn
  have ht_im : z.im * t = 1 - z.re := by
    apply Q.eq_of_sub_eq_zero
    have hmul : (z.im * t - (1 - z.re)) * (1 + z.re) = 0 := by
      calc (z.im * t - (1 - z.re)) * (1 + z.re)
        _ = z.im * (t * (1 + z.re)) - (1 - z.re) * (1 + z.re) := by rat_ring
        _ = z.im * z.im - (1 - z.re) * (1 + z.re) := by rw [hc]
        _ = (z.re * z.re + z.im * z.im) - 1 := by rat_ring
        _ = 1 - 1 := by rw [hn]
        _ = 0 := by rat_ring
    rcases Q.mul_eq_zero.mp hmul with h0 | h0
    · exact h0
    · exact False.elim (hd h0)
  apply gaussian_ext <;> dsimp [phase]
  · apply (Q.eq_div_iff htd).mpr
    apply Q.eq_of_sub_eq_zero
    calc z.re * (1 + t * t) - (1 - t * t)
      _ = (z.re - 1) + t * (t * (1 + z.re)) := by rat_ring
      _ = (z.re - 1) + z.im * t := by rw [hc, Q.mul_comm t z.im]
      _ = (z.re - 1) + (1 - z.re) := by rw [ht_im]
      _ = 0 := by rat_ring
  · apply (Q.eq_div_iff htd).mpr
    apply Q.eq_of_sub_eq_zero
    calc z.im * (1 + t * t) - 2 * t
      _ = z.im + (z.im * t) * t - 2 * t := by rat_ring
      _ = z.im + (1 - z.re) * t - 2 * t := by rw [ht_im]
      _ = z.im - t * (1 + z.re) := by rat_ring
      _ = z.im - z.im := by rw [hc]
      _ = 0 := by rat_ring

theorem unit_norm_phase_classification (z : GaussianRat) :
    gnorm z = 1 ↔ z = gneg gone ∨ ∃ t : Rat, z = phase t := by
  constructor
  · intro hn
    by_cases h : z.re = -1
    · left
      have hzero : z.im * z.im = 0 := by
        dsimp [gnorm] at hn
        calc z.im * z.im
          _ = ((-1 : Rat) * (-1) + z.im * z.im) - 1 := by
            have h11 : (-1 : Rat) * (-1) = 1 := by decide
            rw [h11]
            rat_ring
          _ = (z.re * z.re + z.im * z.im) - 1 := by rw [← h]
          _ = 1 - 1 := by rw [hn]
          _ = 0 := by rat_ring
      have hz : z.im = 0 := (Q.mul_eq_zero.mp hzero).elim id id
      apply gaussian_ext
      · exact h
      · exact hz
    · exact Or.inr ⟨_, phase_covers_unit_norm z hn h⟩
  · rintro (rfl | ⟨t, rfl⟩)
    · decide
    · exact phase_has_unit_norm t

theorem equal_multiplier_iff_unit_phase (a : GaussianRat) (c : Rat) (hc : c ≠ 0) :
    gnorm a * c = c ↔ gnorm a = 1 := by
  constructor
  · intro h
    apply Q.eq_of_sub_eq_zero
    have hmul : (gnorm a - 1) * c = 0 := by
      calc (gnorm a - 1) * c
        _ = gnorm a * c - c := by rat_ring
        _ = c - c := by rw [h]
        _ = 0 := Q.sub_self c
    rcases Q.mul_eq_zero.mp hmul with h0 | h0
    · exact h0
    · exact False.elim (hc h0)
  · intro h
    rw [h, Q.one_mul]

/-- The rational-linearity input is explicit; no field classification is an axiom. -/
structure RationalScalarHom where
  toFun : GaussianRat → GaussianRat
  map_add : ∀ z w, toFun (gadd z w) = gadd (toFun z) (toFun w)
  map_mul : ∀ z w, toFun (gmul z w) = gmul (toFun z) (toFun w)
  fix_rational : ∀ r : Rat, toFun ⟨r, 0⟩ = ⟨r, 0⟩

theorem square_minus_one_roots (z : GaussianRat) (h : gmul z z = gneg gone) :
    z = gi ∨ z = gneg gi := by
  have hre := congrArg GaussianRat.re h
  have him := congrArg GaussianRat.im h
  have ha := rat_square_nonnegative z.re
  simp only [gmul, gneg, gone] at hre him
  have h2 : (2 : Rat) ≠ 0 := by decide
  have hprod : 2 * (z.re * z.im) = 0 := by
    calc 2 * (z.re * z.im)
      _ = z.re * z.im + z.im * z.re := by rat_ring
      _ = -0 := him
      _ = 0 := Q.neg_zero
  have hre_im : z.re * z.im = 0 := by
    rcases Q.mul_eq_zero.mp hprod with h0 | h0
    · exact False.elim (h2 h0)
    · exact h0
  rcases Q.mul_eq_zero.mp hre_im with hre0 | him0
  · have hp : (z.im - 1) * (z.im + 1) = 0 := by
      calc (z.im - 1) * (z.im + 1)
        _ = 0 * 0 - 1 - (0 * 0 - z.im * z.im) := by rat_ring
        _ = 0 * 0 - 1 - (z.re * z.re - z.im * z.im) := by rw [← hre0]
        _ = 0 * 0 - 1 - (-1) := by rw [hre]
        _ = 0 := by rat_ring
    rcases Q.mul_eq_zero.mp hp with hplus | hminus
    · left
      apply gaussian_ext
      · exact hre0
      · exact Q.eq_of_sub_eq_zero hplus
    · right
      apply gaussian_ext
      · exact hre0
      · dsimp [gi, gneg]
        calc z.im
          _ = (z.im + 1) - 1 := by rat_ring
          _ = 0 - 1 := by rw [hminus]
          _ = -1 := by rat_ring
  · have hre_sq : z.re * z.re = -1 := by
      calc z.re * z.re
        _ = z.re * z.re - 0 * 0 := by rat_ring
        _ = z.re * z.re - z.im * z.im := by rw [← him0]
        _ = -1 := hre
    rw [hre_sq] at ha
    have hfalse : ¬ ((0 : Rat) ≤ -1) := by decide
    exact False.elim (hfalse ha)

theorem rational_scalar_hom_two_branches (φ : RationalScalarHom) :
    (∀ z, φ.toFun z = z) ∨ (∀ z, φ.toFun z = gconj z) := by
  have hs := φ.map_mul gi gi
  rw [gi_square] at hs
  have hm : φ.toFun (gneg gone) = gneg gone := φ.fix_rational (-1)
  rw [hm] at hs
  have expand (z : GaussianRat) :
      φ.toFun z = gadd ⟨z.re, 0⟩ (gmul ⟨z.im, 0⟩ (φ.toFun gi)) := by
    have hz : z = gadd ⟨z.re, 0⟩ (gmul ⟨z.im, 0⟩ gi) := by
      apply gaussian_ext <;> dsimp [gadd, gmul, gi] <;> rat_ring
    conv => lhs; rw [hz]
    rw [φ.map_add, φ.map_mul, φ.fix_rational, φ.fix_rational]
  rcases square_minus_one_roots (φ.toFun gi) hs.symm with hi | hi
  · left
    intro z
    rw [expand, hi]
    apply gaussian_ext <;> dsimp [gadd, gmul, gi] <;> rat_ring
  · right
    intro z
    rw [expand, hi]
    apply gaussian_ext <;> dsimp [gadd, gmul, gi, gneg, gconj] <;> rat_ring

def gdivideReal (z : GaussianRat) (r : Rat) : GaussianRat := ⟨z.re / r, z.im / r⟩

def rayProjection {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (g x : QVec ι) : QVec ι :=
  complexSmul C (gdivideReal (hermitian F g x) (F.form g g)) g

theorem projection_pairing {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (g x : QVec ι) (hg : F.form g g ≠ 0) :
    hermitian F g (rayProjection F g x) = hermitian F g x := by
  unfold rayProjection
  rw [hermitian_smul_right, hermitian_self]
  have ha := Q.div_mul_cancel (a := (hermitian F g x).re) hg
  have hb := Q.div_mul_cancel (a := (hermitian F g x).im) hg
  apply gaussian_ext <;> dsimp [gdivideReal, gmul]
  · rw [ha]; rat_ring
  · rw [hb]; rat_ring

theorem projection_idempotent {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (g x : QVec ι) (hg : F.form g g ≠ 0) :
    rayProjection F g (rayProjection F g x) = rayProjection F g x := by
  change complexSmul C
    (gdivideReal (hermitian F g (rayProjection F g x)) (F.form g g)) g = _
  rw [projection_pairing F g x hg]
  rfl

theorem projection_selfadjoint {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (g x y : QVec ι) :
    hermitian F (rayProjection F g x) y = hermitian F x (rayProjection F g y) := by
  unfold rayProjection
  rw [hermitian_smul_left, hermitian_smul_right,
    hermitian_conjugate_symmetry F x g]
  apply gaussian_ext <;> dsimp [gdivideReal, gmul, gconj, Q.div_def] <;> rat_ring

theorem gnorm_divideReal (z : GaussianRat) (r : Rat) :
    gnorm (gdivideReal z r) = gnorm z / (r * r) := by
  dsimp [gnorm, gdivideReal]
  rw [Q.div_mul_div, Q.div_mul_div, Q.add_div]

theorem projection_probability {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (g x : QVec ι) (hg : F.form g g ≠ 0) :
    F.form (rayProjection F g x) (rayProjection F g x) / F.form x x =
      transition F x g := by
  unfold rayProjection transition
  rw [form_smul_self, gnorm_divideReal, hermitian_conjugate_symmetry F g x, gnorm_conj]
  have hn := Q.mul_inv_cancel (F.form g g) hg
  calc (gnorm (hermitian F g x) / (F.form g g * F.form g g) * F.form g g) / F.form x x
    _ = (F.form g g * (F.form g g)⁻¹) * (gnorm (hermitian F g x) / (F.form x x * F.form g g)) := by
      simp only [Q.div_def, Q.inv_mul_rev, Q.mul_assoc, Q.mul_comm, Q.mul_left_comm]
    _ = 1 * (gnorm (hermitian F g x) / (F.form x x * F.form g g)) := by rw [hn]
    _ = gnorm (hermitian F g x) / (F.form x x * F.form g g) := Q.one_mul _

theorem projection_zero_iff_zero_probability {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (g x : QVec ι) (hg : g ≠ vzero) (hx : x ≠ vzero) :
    rayProjection F g x = vzero ↔ transition F x g = 0 := by
  have hgn : F.form g g ≠ 0 := Q.ne_of_gt (form_positive F hpos g hg)
  have hxn : F.form x x ≠ 0 := Q.ne_of_gt (form_positive F hpos x hx)
  have hp := projection_probability F g x hgn
  constructor
  · intro hz
    rw [hz, form_zero_left, Q.zero_div] at hp
    exact hp.symm
  · intro hz
    apply hpos
    have hc := Q.div_mul_cancel
      (a := F.form (rayProjection F g x) (rayProjection F g x)) hxn
    rw [hp, hz, Q.zero_mul] at hc
    exact hc.symm

theorem projection_same_ray_at_positive_probability {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (g x : QVec ι) (hg : g ≠ vzero) (hx : x ≠ vzero)
    (hp : 0 < transition F x g) : SameRay C g (rayProjection F g x) := by
  refine ⟨gdivideReal (hermitian F g x) (F.form g g), ?_, rfl⟩
  intro hz
  have he : rayProjection F g x = vzero := by
    unfold rayProjection
    rw [hz]
    funext j
    dsimp [complexSmul, gzero, vadd, vsmul, vzero]
    rat_ring
  have hzero := (projection_zero_iff_zero_probability F hpos g x hg hx).mp he
  exact (Q.ne_of_gt hp) hzero

theorem projection_complement_mass {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (g x : QVec ι) (hg : F.form g g ≠ 0) :
    F.form (rayProjection F g x) (rayProjection F g x) +
      F.form (vadd x (vneg (rayProjection F g x)))
        (vadd x (vneg (rayProjection F g x))) = F.form x x := by
  have hs := congrArg GaussianRat.re (projection_selfadjoint F g x (rayProjection F g x))
  rw [projection_idempotent F g x hg] at hs
  have hsym := F.symmetric (rayProjection F g x) x
  dsimp [hermitian] at hs
  simp only [F.add_left, form_add_right, form_neg_left, form_neg_right]
  rw [hsym, ← hs]
  rat_ring

end WitnessedDifference.CertifiedPreservers
