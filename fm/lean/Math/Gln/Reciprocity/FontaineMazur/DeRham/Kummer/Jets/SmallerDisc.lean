import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Cover.FiniteCover

noncomputable section

open Polynomial

namespace FontaineMazurTheory.DeRham.Kummer

section

variable {A Ω : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field Ω] [Algebra A Ω] [FaithfulSMul A Ω]

variable (A) in
theorem exists_subfield_fg [IsNoetherianRing A] [CharZero A] {t : Set Ω} (fin : t.Finite)
    (int : ∀ f ∈ t, IsIntegral A f) : ∃ E : Subfield Ω, t ⊆ E ∧ (∀ a, algebraMap A Ω a ∈ E) ∧
      ∀ N : Submodule A Ω, (∀ f ∈ N, IsIntegral A f ∧ f ∈ E) → N.FG := by
  let _ := FractionRing.liftAlgebra A Ω
  let E := IntermediateField.adjoin (FractionRing A) t
  have := fin.to_subtype
  have : FiniteDimensional (FractionRing A) E :=
    IntermediateField.finiteDimensional_adjoin fun f hf => (int f hf).tower_top
  have := IsIntegralClosure.finite A (FractionRing A) E (integralClosure A E)
  refine ⟨E.toSubfield, IntermediateField.subset_adjoin _ _, fun a => (algebraMap A E a).2, fun N h => ?_⟩
  exact (Submodule.fg_range ((E.val.restrictScalars A).comp (integralClosure A E).val).toLinearMap).of_le fun f hf =>
    ⟨⟨⟨f, (h f hf).2⟩, (isIntegral_algHom_iff (E.val.restrictScalars A) Subtype.val_injective).1 (h f hf).1⟩, rfl⟩

theorem isIntegral_of_smul_of_smul {p d : A} (prime : Prime p) (not : ¬p ∣ d) {f : Ω} (hp : IsIntegral A (p • f))
    (hd : IsIntegral A (d • f)) : IsIntegral A f := by
  let _ := FractionRing.liftAlgebra A Ω
  let K := FractionRing A
  have inj := IsFractionRing.injective A K
  have ne := (map_ne_zero_iff _ inj).2 prime.ne_zero
  have int : IsIntegral K f := by
    have := (hp.tower_top (A := K)).smul (algebraMap A K p)⁻¹
    rwa [← algebraMap_smul K p f, inv_smul_smul₀ ne] at this
  have key {r : A} (ne : r ≠ 0) (h : IsIntegral A (r • f)) (i : ℕ) :
      ∃ a, algebraMap A K a = (minpoly K f).coeff i * algebraMap A K r ^ ((minpoly K f).natDegree - i) := by
    rw [← coeff_scaleRoots, ← IsIntegrallyClosed.minpoly_smul ((map_ne_zero_iff _ inj).2 ne) int, algebraMap_smul,
      minpoly.isIntegrallyClosed_eq_field_fractions' K h]
    exact ⟨_, (coeff_map ..).symm⟩
  have : minpoly K f ∈ lifts (algebraMap A K) := (lifts_iff_coeff_lifts _).2 fun i => by
    obtain ⟨a, ha⟩ := key prime.ne_zero hp i
    obtain ⟨b, hb⟩ := key (by rintro rfl; simp at not) hd i
    generalize (minpoly K f).natDegree - i = k at ha hb
    obtain ⟨c, rfl⟩ := prime.pow_dvd_of_dvd_mul_left (a := d ^ k) (b := a) k (mt prime.dvd_of_dvd_pow not)
      ⟨b, inj (by simp only [map_mul, map_pow, ha, hb]; ring)⟩
    exact ⟨c, mul_right_cancel₀ (pow_ne_zero k ne) (by rw [← ha, map_mul, map_pow, mul_comm])⟩
  obtain ⟨P, e, -, monic⟩ := lifts_and_natDegree_eq_and_monic this (minpoly.monic int)
  exact ⟨P, monic, (aeval_map_algebraMap K f P).symm.trans (e ▸ minpoly.aeval K f)⟩

end

theorem exists_completion {B : Type} [CommRing B] [IsNoetherianRing B] (x : B) :
    ∃ (R : Type) (_ : CommRing R) (j : B →+* R), HenselianRing R (Ideal.span {j x}) ∧
      (∀ f, IsRegular f → IsLeftRegular (j f)) ∧ (∀ f, j x ∣ j f → x ∣ f) ∧ ∀ g, ∃ f h, g = j f + j x * h := by
  let I := Ideal.span {x}
  let j := algebraMap B (AdicCompletion I B)
  have fg : I.FG := IsNoetherian.noetherian I
  have e : I.map j = Ideal.span {j x} := by rw [Ideal.map_span, Set.image_singleton]
  have : IsAdicComplete (Ideal.span {j x}) (AdicCompletion I B) :=
    e ▸ (IsAdicComplete.map_algebraMap_iff ..).2 (AdicCompletion.isAdicComplete fg)
  have ker (g) : j x ∣ g ↔ AdicCompletion.eval I B 1 g = 0 := by
    rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval fg, pow_one, Ideal.smul_top_eq_map, e]
    exact Ideal.mem_span_singleton.symm
  refine ⟨_, _, j, inferInstance, fun f hf a b h => ?_, fun f h => ?_, fun g => ?_⟩
  · exact Module.Flat.isSMulRegular_of_isRegular hf (by simpa only [Algebra.smul_def] using h)
  · simpa [I, Ideal.mem_span_singleton] using (Submodule.Quotient.mk_eq_zero (x := f) _).1 ((ker _).1 h)
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I B 1 g)
  exact ⟨f, ((ker (g - j f)).2 ((map_sub ..).trans (sub_eq_zero.2 hf.symm))).imp fun _ => sub_eq_iff_eq_add'.1⟩

namespace Cover

variable {L : Type} [CommRing L] (Y : Cover L)

theorem algebraMap_eq (P : L[X]) : algebraMap L[X] Y.B P = aeval Y.x P := by
  rw [x, aeval_algebraMap_apply, aeval_X_left_apply]

theorem algebraMap_ne_zero {d : L} (ne : d ≠ 0) : algebraMap L Y.B d ≠ 0 := by
  simpa [IsScalarTower.algebraMap_apply L L[X] Y.B] using ne

structure IsNormal : Prop where
  flat : ∀ {d : L} {f : Y.B}, d ≠ 0 → Y.x ∣ d • f → Y.x ∣ f
  dvd : ∀ {d : L} {f : Y.B}, d ≠ 0 → algebraMap L Y.B d ^ 2 ∣ f * (f - algebraMap L Y.B d) → algebraMap L Y.B d ∣ f

theorem exists_shrink [IsDomain L] [IsPrincipalIdealRing L] [CharZero L] {a : L} (ne : a ≠ 0) :
    ∃ (Z : Cover L) (i : Y.B →ₐ[L] Z.B), Z.IsNormal ∧ Function.Injective i ∧ i Y.x = a • Z.x ∧
      ∀ f, ∃ d ≠ (0 : L), ∃ g, d • f = i g := by
  obtain ⟨Ω, _, _, j, inj⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra L Ω) (j : Y.B →ₐ[L] Ω), Function.Injective j :=
    ⟨FractionRing Y.B, inferInstance, inferInstance, IsScalarTower.toAlgHom .., IsFractionRing.injective _ _⟩
  have nz {d : L} (h : d ≠ 0) : algebraMap L Ω d ≠ 0 := j.commutes d ▸ (map_ne_zero_iff _ inj).2 (Y.algebraMap_ne_zero h)
  obtain ⟨y, hy⟩ : algebraMap L Ω a ∣ j Y.x := (nz ne).isUnit.dvd
  let _ : Algebra L[X] Ω := (aeval y).toRingHom.toAlgebra
  have alg (P : L[X]) : algebraMap L[X] Ω P = aeval y P := rfl
  have : IsScalarTower L L[X] Ω := .of_algebraMap_eq fun d => (aeval_C y d).symm
  have down (P : L[X]) : j (algebraMap L[X] Y.B P) = algebraMap L[X] Ω (P.comp (C a * X)) := by
    simp [algebraMap_eq, ← aeval_algHom_apply, hy, alg, aeval_comp]
  have up (P : L[X]) : a ^ P.natDegree • algebraMap L[X] Ω P = j (algebraMap L[X] Y.B (P.scaleRoots a)) := by
    rw [algebraMap_eq, ← aeval_algHom_apply, hy, aeval_def, scaleRoots_eval₂_mul, Algebra.smul_def, map_pow]; rfl
  have : FaithfulSMul L[X] Ω := (faithfulSMul_iff_algebraMap_injective ..).2 <| (injective_iff_map_eq_zero _).2
    fun P h => by_contra fun hP => scaleRoots_ne_zero hP a <|
      FaithfulSMul.algebraMap_injective L[X] Y.B (inj (by simp [← up, h]))
  have int (g : Y.B) : IsIntegral L[X] (j g) := (Algebra.IsIntegral.isIntegral (R := L[X]) g).map_of_comp_eq
    (compRingHom (C a * X)) j.toRingHom (RingHom.ext fun P => (down P).symm)
  let T : Subalgebra L[X] Ω :=
    { carrier := {f | ∃ d ≠ (0 : L), ∃ g, d • f = j g}
      mul_mem' := fun ⟨d, hd, g, e⟩ ⟨d', hd', g', e'⟩ => ⟨d * d', mul_ne_zero hd hd', g * g', by
        rw [map_mul, ← e, ← e', smul_mul_smul_comm]⟩
      add_mem' := fun ⟨d, hd, g, e⟩ ⟨d', hd', g', e'⟩ => ⟨d * d', mul_ne_zero hd hd', d' • g + d • g', by
        simp only [map_add, map_smul, ← e, ← e', smul_add, smul_smul, mul_comm]⟩
      algebraMap_mem' := fun P => ⟨_, pow_ne_zero _ ne, _, up P⟩ }
  let B := integralClosure L[X] Ω ⊓ T
  have : Module.Finite L[X] B := by
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := L[X]) (M := Y.B)
    obtain ⟨E, sub, base, fg⟩ := exists_subfield_fg L[X] (t.finite_toSet.image j) (Set.forall_mem_image.2 fun g _ => int g)
    have mem (g : Y.B) : j g ∈ E := by
      obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.1 (ht.ge (Submodule.mem_top (x := g)))
      simp only [map_sum, Algebra.smul_def, map_mul, down]
      exact sum_mem fun g hg => mul_mem (base _) (sub ⟨g, hg, rfl⟩)
    refine Module.Finite.iff_fg.2 (fg B.toSubmodule fun f hf => ⟨hf.1, ?_⟩)
    obtain ⟨d, hd, g, e⟩ := hf.2
    simpa [← e, Algebra.smul_def, nz hd] using div_mem (mem g) (mem (algebraMap L _ d))
  have : FaithfulSMul L[X] B := (faithfulSMul_iff_algebraMap_injective ..).2 fun _ _ h =>
    FaithfulSMul.algebraMap_injective L[X] Ω (congrArg Subtype.val h)
  have div {d : L} (hd : d ≠ 0) (f : B) : ∃ p ∈ T, f.1 = algebraMap L Ω d * p := by
    obtain ⟨p, hp⟩ : algebraMap L Ω d ∣ f.1 := (nz hd).isUnit.dvd
    obtain ⟨d', hd', g, e⟩ := f.2.2
    exact ⟨p, ⟨d' * d, mul_ne_zero hd' hd, g, by rw [← e, hp, mul_smul, Algebra.smul_def d]⟩, hp⟩
  refine ⟨⟨B⟩, j.codRestrict (B.restrictScalars L) fun g => ⟨int g, 1, one_ne_zero, g, one_smul ..⟩, ⟨?_, ?_⟩,
    fun _ _ h => inj (congrArg Subtype.val h), Subtype.ext ?_, fun (f : B) => ?_⟩
  · rintro d (f : B) hd ⟨g : B, e⟩
    replace e : d • f.1 = algebraMap L[X] Ω X * g.1 := congrArg Subtype.val e
    obtain ⟨p, mem, hp⟩ := div hd g
    have eq : f.1 = algebraMap L[X] Ω X * p := mul_left_cancel₀ (nz hd) (by rw [← Algebra.smul_def, e, hp]; ring)
    refine ⟨⟨p, isIntegral_of_smul_of_smul prime_X (d := C d) (by simpa [X_dvd_iff] using hd) ?_ ?_, mem⟩, Subtype.ext eq⟩
    · rw [Algebra.smul_def, ← eq]; exact f.2.1
    · rw [Algebra.smul_def, alg, aeval_C, ← hp]; exact g.2.1
  · rintro d (f : B) hd ⟨g : B, e⟩
    replace e : f.1 * (f.1 - algebraMap L Ω d) = algebraMap L Ω d ^ 2 * g.1 := congrArg Subtype.val e
    obtain ⟨p, mem, hp⟩ := div hd f
    have eq : g.1 = p ^ 2 - p := mul_left_cancel₀ (pow_ne_zero 2 (nz hd)) (by rw [← e, hp]; ring)
    refine ⟨⟨p, IsIntegral.of_aeval_monic (p := X ^ 2 - X) (by monicity!) ?_ ?_, mem⟩, Subtype.ext hp⟩
    · rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
    · rw [map_sub, aeval_X_pow, aeval_X, ← eq]; exact g.2.1
  · change j Y.x = a • algebraMap L[X] Ω X
    rw [alg, aeval_X, hy, Algebra.smul_def]
  · obtain ⟨d, hd, g, e⟩ := f.2.2
    exact ⟨d, hd, g, Subtype.ext e⟩

end Cover

end FontaineMazurTheory.DeRham.Kummer
