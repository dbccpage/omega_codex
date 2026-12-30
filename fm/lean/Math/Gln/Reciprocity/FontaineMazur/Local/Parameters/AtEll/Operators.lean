import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.PeriodRing

noncomputable section

open PeriodRingTheory Polynomial TensorProduct Filter FontaineMazurTheory.Local.Periods FontaineMazurTheory.Local.Periods.Range

namespace FontaineMazurTheory.Local.Parameters.AtEll

variable {ℓ : ℕ} [Fact ℓ.Prime] (g h : GalK ℚ_[ℓ])

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

section

variable (p : (Bmax ℓ)[X]) (y : Bst ℓ)

theorem incl_injective : Function.Injective (incl ℓ) :=
  Polynomial.map_injective _ (IsLocalization.injective (Bcris ℓ) (powers_le_nonZeroDivisors_of_noZeroDivisors (twoPiI_ne_zero (ℓ := ℓ))))

theorem incl_X : incl ℓ X = X := map_X _

theorem extend_incl (f hf) : extend ℓ f hf (incl ℓ p) = incl ℓ (f p) := by
  suffices ((extend ℓ f hf).comp (incl ℓ)).toRingHom = ((incl ℓ).comp f).toRingHom from RingHom.congr_fun this p
  refine Polynomial.ringHom_ext (fun b => ?_) ?_
  · change extend ℓ f hf (incl ℓ (C b)) = _
    rw [incl_C, extend, aevalTower_C, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]; rfl
  · change extend ℓ f hf (incl ℓ X) = _
    rw [incl_X, extend, aevalTower_X]; rfl

theorem actSt_incl : actSt ℓ g (incl ℓ p) = incl ℓ (polynomialGaloisAction (ℓ := ℓ) g p) := extend_incl ..

theorem frobSt_incl : frobSt ℓ (incl ℓ p) = incl ℓ (frX ℓ 1 p) := extend_incl ..

theorem derSt_incl : derSt ℓ (incl ℓ p) = incl ℓ (derivative p) := derivative_map ..

theorem derSt_mul (z : Bst ℓ) : derSt ℓ (y * z) = derSt ℓ y * z + y * derSt ℓ z := derivative_mul

theorem derSt_const_mul (b : Bmax ℓ) : derSt ℓ (incl ℓ (C b) * y) = incl ℓ (C b) * derSt ℓ y := by
  rw [incl_C]; exact derivative_C_mul ..

theorem exists_denominator : ∃ m p, incl ℓ (C (twoPiI ℓ ^ m)) * y = incl ℓ p := by
  obtain ⟨_, ⟨m, rfl⟩, e⟩ := IsLocalization.integerNormalization_spec (.powers (twoPiI ℓ)) y
  exact ⟨m, IsLocalization.integerNormalization (.powers (twoPiI ℓ)) y, by rw [incl_C, C_mul', algebraMap_smul]; exact e.symm⟩

theorem isUnit_incl_pow (m : ℕ) : IsUnit (incl ℓ (C (twoPiI ℓ ^ m))) := by rw [map_pow, map_pow]; exact (isUnit_incl ℓ).pow m

theorem eq_of_incl (f f' : Bst ℓ →ₐ[ℚ_[ℓ]] Bst ℓ) (h : ∀ p, f (incl ℓ p) = f' (incl ℓ p)) : f y = f' y := by
  obtain ⟨m, p, e⟩ := exists_denominator y
  refine ((isUnit_incl_pow m).map f).mul_left_cancel ?_
  rw [← map_mul, e, h, h, ← map_mul, e]

theorem derSt_extend (f hf) (q : ℚ_[ℓ]) (comm : ∀ p, derivative (f p) = q • f (derivative p)) :
    derSt ℓ (extend ℓ f hf y) = q • extend ℓ f hf (derSt ℓ y) := by
  obtain ⟨m, p, e⟩ := exists_denominator y
  have key p : derSt ℓ (extend ℓ f hf (incl ℓ p)) = q • extend ℓ f hf (derSt ℓ (incl ℓ p)) := by
    rw [extend_incl, derSt_incl, comm, derSt_incl, extend_incl, map_smul]
  refine ((isUnit_incl_pow m).map (extend ℓ f hf)).mul_left_cancel ?_
  rw [mul_smul_comm, ← map_mul, ← derSt_const_mul, e, ← key, ← e, map_mul, derSt_mul, key, derSt_incl, derivative_C]
  simp only [map_zero, smul_zero, zero_mul, zero_add]

theorem polynomialGaloisAction_one : polynomialGaloisAction (ℓ := ℓ) 1 p = p := by
  have : cocycle (ℓ := ℓ) 1 = 0 := by
    have := polynomialGaloisAction_mul (ℓ := ℓ) 1 1 X
    rwa [one_mul, polynomialGaloisAction_X, map_add, polynomialGaloisAction_X, polynomialGaloisAction_C, one_smul, left_eq_add, C_eq_zero] at this
  rw [polynomialGaloisAction_eq_comp, this, map_zero, add_zero, comp_X]
  exact Polynomial.ext fun _ => (coeff_map ..).trans (one_smul (GalK ℚ_[ℓ]) _)

end

def ofSt : Bst ℓ →+* 𝔹 := (Algebra.TensorProduct.includeRight (R := ℚ_[ℓ]) (A := 𝕜) (B := Bst ℓ)).toRingHom

def coord (l : 𝕜 →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) : 𝔹 →+ Bst ℓ := ((TensorProduct.lid ℚ_[ℓ] (Bst ℓ)).toLinearMap ∘ₗ l.rTensor (Bst ℓ)).toAddMonoidHom

variable (l : PadicAlgCl ℓ →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (a : PadicAlgCl ℓ) (c : ℚ_[ℓ]) (y : Bst ℓ) (x z : PeriodRing ℓ)

theorem smul_ofSt : a • ofSt y = (a ⊗ₜ y : 𝕜 ⊗[ℚ_[ℓ]] Bst ℓ) := (tmul_eq_smul_one_tmul a y).symm

theorem ofSt_smul : ofSt (c • y) = algebraMap _ 𝕜 c • ofSt y := by
  rw [smul_ofSt, Algebra.algebraMap_eq_smul_one, smul_tmul]; rfl

@[elab_as_elim] theorem induction {P : 𝔹 → Prop} (x : 𝔹) (pure : ∀ (a : 𝕜) y, P (a • ofSt y))
    (add : ∀ x z, P x → P z → P (x + z)) : P x :=
  TensorProduct.induction_on (motive := P) x (show P 0 by simpa using pure 0 0) (fun a y => smul_ofSt a y ▸ pure a y) add

@[simp] theorem act_ofSt : act g (ofSt y) = ofSt (actSt ℓ g y) := rfl
@[simp] theorem frob_ofSt : frob ℓ (ofSt y) = ofSt (frobSt ℓ y) := rfl
@[simp] theorem der_ofSt : der ℓ (ofSt y) = ofSt (derSt ℓ y) := rfl
@[simp] theorem coord_pure : coord l (a • ofSt y) = l a • y := by rw [smul_ofSt]; rfl

theorem mem_span_coord : x ∈ Submodule.span 𝕜 (Set.range fun l => ofSt (coord l x)) := by
  classical
  let b := Module.Free.chooseBasis ℚ_[ℓ] 𝕜
  obtain ⟨f, e⟩ := TensorProduct.eq_repr_basis_left b (N := Bst ℓ) x
  replace e : ∑ i ∈ f.support, b i • ofSt (f i) = x := (Finset.sum_congr rfl fun _ _ => smul_ofSt ..).trans e
  nth_rw 2 [← e]
  exact sum_mem fun i m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.coord i, congrArg ofSt (by
    simp only [← e, map_sum, coord_pure, Module.Basis.coord_apply, b.repr_self_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', if_pos m])⟩)

attribute [irreducible] ofSt coord

instance : Nontrivial 𝔹 := by
  have := (incl_injective (ℓ := ℓ)).nontrivial
  obtain ⟨l, e⟩ := Module.Projective.exists_dual_eq_one ℚ_[ℓ] (one_ne_zero (α := 𝕜))
  exact Function.Surjective.nontrivial (f := coord l) fun y => ⟨(1 : 𝕜) • ofSt y, by rw [coord_pure, e, one_smul]⟩

variable {x} in
theorem eq_zero_of_coord (h : ∀ l, coord l x = 0) : x = 0 := by simpa [h] using mem_span_coord x

theorem coord_smul : coord l (a • x) = coord (l ∘ₗ .mulLeft _ a) x := by
  induction x using induction <;> simp [smul_smul, *]

theorem coord_algebraMap_smul : coord l (algebraMap _ 𝕜 c • x) = c • coord l x := by
  induction x using induction <;> simp [smul_smul, ← Algebra.smul_def c (A := 𝕜), *]

theorem coord_ofSt_mul : coord l (ofSt y * x) = y * coord l x := by
  induction x using induction <;> simp [← map_mul, mul_add, *]

theorem coord_act : coord l (act g x) = actSt ℓ g (coord l x) := by induction x using induction <;> simp [*]
theorem coord_frob : coord l (frob ℓ x) = frobSt ℓ (coord l x) := by induction x using induction <;> simp [*]
theorem coord_der : coord l (der ℓ x) = derSt ℓ (coord l x) := by induction x using induction <;> simp [*]

@[simp] theorem act_one : act (ℓ := ℓ) 1 = 1 := AlgHom.ext fun x => by
  have e y : actSt ℓ 1 y = y := eq_of_incl y _ (.id _ _) fun p => by rw [actSt_incl, polynomialGaloisAction_one]; rfl
  induction x using induction <;> simp_all

theorem act_mul : act (g * h) = act g * act h := AlgHom.ext fun x => by
  have e y : actSt ℓ (g * h) y = actSt ℓ g (actSt ℓ h y) :=
    eq_of_incl y _ (actSt ℓ g * actSt ℓ h) fun p => by simp only [AlgHom.mul_apply, actSt_incl, polynomialGaloisAction_mul]
  induction x using induction <;> simp_all

theorem commute_frob : Commute (act g) (frob ℓ) := AlgHom.ext fun x => by
  have e y : actSt ℓ g (frobSt ℓ y) = frobSt ℓ (actSt ℓ g y) :=
    eq_of_incl y (actSt ℓ g * frobSt ℓ) (frobSt ℓ * actSt ℓ g) fun p => by
      simp only [AlgHom.mul_apply, actSt_incl, frobSt_incl, polynomialGaloisAction_polynomialFrobenius]
  induction x using induction <;> simp_all

theorem der_act : der ℓ (act g x) = act g (der ℓ x) := by
  have e y : derSt ℓ (actSt ℓ g y) = (1 : ℚ_[ℓ]) • actSt ℓ g (derSt ℓ y) :=
    derSt_extend y _ _ 1 fun p => by rw [one_smul, derivative_polynomialGaloisAction₂]
  induction x using induction <;> simp [*]

theorem der_frob : der ℓ (frob ℓ x) = (ℓ : 𝕜) • frob ℓ (der ℓ x) := by
  have e y : derSt ℓ (frobSt ℓ y) = (ℓ : ℚ_[ℓ]) • frobSt ℓ (derSt ℓ y) :=
    derSt_extend y _ _ _ fun p => by rw [derivative_polynomialFrobenius, pow_one]
  induction x using induction <;> simp [ofSt_smul, smul_comm (ℓ : 𝕜), *]

theorem der_mul : der ℓ (x * z) = der ℓ x * z + x * der ℓ z := by
  induction x using induction with
  | add _ _ a b => simp only [add_mul, map_add, a, b]; abel
  | pure a y =>
    induction z using induction with
    | add _ _ a b => simp only [mul_add, map_add, a, b]; abel
    | pure b y' => simp [← map_mul, derSt_mul]

def weil (j : ℕ) (g : GalK ℚ_[ℓ]) : 𝔹 →ₐ[𝕜] 𝔹 := act g * frob ℓ ^ j

@[simp] theorem weil_zero : weil 0 g = act g := by simp [weil]

theorem weil_mul (i j : ℕ) : weil (i + j) (g * h) = weil i g * weil j h := by
  rw [weil, act_mul, pow_add, ((commute_frob h).pow_right i).mul_mul_mul_comm]; rfl

theorem weil_succ (j : ℕ) : weil (j + 1) g x = weil j g (frob ℓ x) := rfl

theorem der_weil (j : ℕ) : der ℓ (weil j g x) = (ℓ : 𝕜) ^ j • weil j g (der ℓ x) := by
  induction j generalizing x with
  | zero => simp [der_act]
  | succ j ih => simp only [weil_succ, ih, der_frob, map_smul, pow_succ, mul_smul]

def cyc : GalK ℚ_[ℓ] →* 𝕜 := (algebraMap ℚ_[ℓ] 𝕜).toMonoidHom.comp chi

theorem cyc_apply : cyc g = algebraMap _ 𝕜 (chi g) := rfl

theorem cyc_ne_zero : cyc g ≠ 0 := (_root_.map_ne_zero (algebraMap _ 𝕜)).2 (chi_ne_zero g)

variable (ℓ) in
def ofPoly : (Bmax ℓ)[X] →+* 𝔹 := ofSt.comp (incl ℓ).toRingHom

variable (ℓ) in
def ofMax : Bmax ℓ →+* 𝔹 := (ofPoly ℓ).comp C

variable (p : (Bmax ℓ)[X]) (b : Bmax ℓ)

theorem ofPoly_apply : ofPoly ℓ p = ofSt (incl ℓ p) := rfl

theorem ofMax_apply : ofMax ℓ b = ofPoly ℓ (C b) := rfl

theorem ofPoly_smul : ofPoly ℓ (c • p) = algebraMap _ 𝕜 c • ofPoly ℓ p := by rw [ofPoly_apply, map_smul, ofSt_smul]; rfl

theorem ofMax_smul : ofMax ℓ (c • b) = algebraMap _ 𝕜 c • ofMax ℓ b := by rw [ofMax_apply, ← smul_C, ofPoly_smul]; rfl

theorem act_ofPoly : act g (ofPoly ℓ p) = ofPoly ℓ (polynomialGaloisAction (ℓ := ℓ) g p) := by rw [ofPoly_apply, act_ofSt, actSt_incl]; rfl

theorem act_ofMax : act g (ofMax ℓ b) = ofMax ℓ (g • b) := by rw [ofMax_apply, act_ofPoly, polynomialGaloisAction_C]; rfl

theorem frob_ofMax : frob ℓ (ofMax ℓ b) = ofMax ℓ (fr b) := by rw [ofMax_apply, ofPoly_apply, frob_ofSt, frobSt_incl, polynomialFrobenius_C₂]; rfl

theorem der_ofMax : der ℓ (ofMax ℓ b) = 0 := by rw [ofMax_apply, ofPoly_apply, der_ofSt, derSt_incl, derivative_C, map_zero, map_zero]

theorem weil_ofMax (j : ℕ) : weil j g (ofMax ℓ b) = ofMax ℓ (g • fr^[j] b) := by
  induction j generalizing b with
  | zero => rw [weil_zero, act_ofMax]; rfl
  | succ j ih => rw [weil_succ, frob_ofMax, ih]; rfl

variable (ℓ) in
def tt : 𝔹 := ofMax ℓ (twoPiI ℓ)

theorem isUnit_tt : IsUnit (tt ℓ) := (isUnit_incl ℓ).map ofSt

theorem tt_pow (m : ℕ) : tt ℓ ^ m = ofMax ℓ (twoPiI ℓ ^ m) := (map_pow ..).symm

theorem weil_tt (j : ℕ) : weil j g (tt ℓ) = ((ℓ : 𝕜) ^ j * cyc g) • tt ℓ := by
  induction j with
  | zero => rw [weil_zero, tt, ofMax_apply, act_ofPoly, polynomialGaloisAction_twoPiI, ofPoly_smul, pow_zero, one_mul]; rfl
  | succ j ih =>
    have : frob ℓ (tt ℓ) = (ℓ : 𝕜) • tt ℓ := by rw [tt, frob_ofMax, fr_twoPiI, map_mul, map_natCast, Algebra.smul_def, map_natCast]
    rw [weil_succ, this, map_smul, ih, smul_smul, pow_succ', mul_assoc]

theorem act_tt : act g (tt ℓ) = cyc g • tt ℓ := by simpa using weil_tt g 0

theorem der_tt_mul (m : ℕ) : der ℓ (tt ℓ ^ m * x) = tt ℓ ^ m * der ℓ x := by rw [der_mul, tt_pow, der_ofMax, zero_mul, zero_add]

end FontaineMazurTheory.Local.Parameters.AtEll
