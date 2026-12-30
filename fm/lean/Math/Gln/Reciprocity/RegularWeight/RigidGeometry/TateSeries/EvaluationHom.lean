import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.Evaluation

namespace ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] {I : Ideal A} {ι : Type*} [IsAdicComplete I A]

theorem restricted_eval_mul {f g : MvPowerSeries ι A} (hf : IsRes I f) (hg : IsRes I g) (a : ι → A) :
    evF I (f * g) a = evF I f a * evF I g a := by
  refine restricted_eval_eq_of_forall_mk_eq (hf.mul hg) a fun k P hP => ?_
  obtain ⟨Pf, hPf⟩ := hf.exists_poly k
  obtain ⟨Pg, hPg⟩ := hg.exists_poly k
  have : P = Pf * Pg := MvPolynomial.coe_injective _ _ (by rw [hP, MvPolynomial.coe_mul, hPf, hPg, map_mul])
  rw [map_mul, mk_restricted_eval_eq_polynomial_eval hf a k Pf hPf, mk_restricted_eval_eq_polynomial_eval hg a k Pg hPg, this, map_mul]

theorem restricted_eval_add {f g : MvPowerSeries ι A} (hf : IsRes I f) (hg : IsRes I g) (a : ι → A) :
    evF I (f + g) a = evF I f a + evF I g a := by
  refine restricted_eval_eq_of_forall_mk_eq (hf.add hg) a fun k P hP => ?_
  obtain ⟨Pf, hPf⟩ := hf.exists_poly k
  obtain ⟨Pg, hPg⟩ := hg.exists_poly k
  have : P = Pf + Pg := MvPolynomial.coe_injective _ _ (by rw [hP, MvPolynomial.coe_add, hPf, hPg, map_add])
  rw [map_add, mk_restricted_eval_eq_polynomial_eval hf a k Pf hPf, mk_restricted_eval_eq_polynomial_eval hg a k Pg hPg, this, map_add]

theorem restricted_eval_C (r : A) (a : ι → A) : evF I (MvPowerSeries.C r) a = r := by
  refine restricted_eval_eq_of_forall_mk_eq (isRes_C r) a fun k P hP => ?_
  have : P = MvPolynomial.C (Ideal.Quotient.mk (I ^ k) r) :=
    MvPolynomial.coe_injective _ _ (by rw [hP, MvPolynomial.coe_C, MvPowerSeries.map_C])
  rw [this, MvPolynomial.eval_C]

omit [IsAdicComplete I A] in
theorem isRes_X (i : ι) : IsRes I (MvPowerSeries.X i : MvPowerSeries ι A) := by
  classical
  refine IsNull.of_support {Finsupp.single i 1} fun j hj => ?_
  rw [MvPowerSeries.coeff_X, if_neg (by simpa using hj)]

theorem restricted_eval_X (i : ι) (a : ι → A) : evF I (MvPowerSeries.X i) a = a i := by
  refine restricted_eval_eq_of_forall_mk_eq (isRes_X i) a fun k P hP => ?_
  have : P = MvPolynomial.X i :=
    MvPolynomial.coe_injective _ _ (by rw [hP, MvPolynomial.coe_X, MvPowerSeries.map_X])
  rw [this, MvPolynomial.eval_X]

variable (I) in
noncomputable def evI (a : ι → A) : RestrictedSeriesSubalgebra I ι →ₐ[A] A where
  toFun f := evF I f.1 a
  map_one' := by
    have := restricted_eval_C (I := I) (1 : A) a
    rwa [map_one] at this
  map_mul' f g := restricted_eval_mul f.2 g.2 a
  map_zero' := by
    have := restricted_eval_C (I := I) (0 : A) a
    rwa [map_zero] at this
  map_add' f g := restricted_eval_add f.2 g.2 a
  commutes' r := by
    show evF I (algebraMap A (MvPowerSeries ι A) r) a = r
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, restricted_eval_C]

theorem restricted_evalHom_apply (a : ι → A) (f : RestrictedSeriesSubalgebra I ι) : evI I a f = evF I f.1 a := rfl

noncomputable def ev {R : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] {σ : Type*} (a : σ → R) : Res R σ →ₐ[R] R :=
  evI (IsLocalRing.maximalIdeal R) a

end ChangeOfWeight.TateRestrictedSeries
