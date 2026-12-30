import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Steps
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.LocalExistence
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.BlockPurity
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.PeriodFlag
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.GradedPeriods
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.JordanHolder
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Twists

set_option autoImplicit false

open PeriodRingTheory NumberField Matrix Filter Topology FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.CMFields.Above

namespace MainClauses.ArithmeticGeometry.PureGeometricRepresentations

variable {ℓ r : ℕ} [Fact ℓ.Prime]

open FontaineMazurTheory.Local.Parameters Summand in
theorem isFontaine_of_frame {n : Type} [Fintype n] [DecidableEq n] {x : WeilDeligneTheory.Pt} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}
    {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {R : GalK ℚ_[ℓ] →* Matrix n n (PadicAlgCl ℓ)} (F : Frame R)
    {p : Matrix (Fin r) n (PadicAlgCl ℓ)} {s : Matrix n (Fin r) (PadicAlgCl ℓ)} (one : p * s = 1)
    (hp : ∀ g, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal x.k → p * R g = M (Periods.restrict e g) * p)
    (hs : ∀ g, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal x.k → s * M (Periods.restrict e g) = R g * s)
    {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r} {A : Matrix (Fin r) (Fin r) (PeriodRing ℓ)} (h : IsPeriodsOf M V e A) : IsFontaine x M V := by
  obtain ⟨B, small⟩ := exists_small_basis F.nonempty_basis.some (x.k.fixingSubgroup_isOpen.preimage (continuous_restrict e))
    ((CharactersWithLocalConditions.Gal x.k).comap (Periods.restrict e)).one_mem
  obtain ⟨b, X, Y, YX, injective, range, operator⟩ := exists_basis B (M := fun g => M (Periods.restrict e g)) one
    (fun g m => hp g (small g m)) fun g m => hs g (small g m)
  have smooth : IsSmooth R (up s * A) := h.smooth.mono fun g k => k.2.mul_left (hs g k.1)
  have zero (y) (k : B.coords (up s * A) *ᵥ y = 0) : y = 0 := by
    obtain ⟨η, const, val, kills⟩ := (smooth.mul_up (replicateCol Unit y)).exists_smul_eq_zero B
      (by rw [coords_mul_up, ← replicateCol_mulVec, k]; rfl)
    refine h.free η const val y ?_
    simpa only [Matrix.mul_smul, ← Matrix.mul_assoc, ← up_mul, one, up_one, Matrix.one_mul, Matrix.mul_zero] using
      congrArg (up p * ·) kills
  have power : B.N * B.coords (up s * A) = B.coords (up s * A) * V.N := by
    rw [← smooth.coords_der, map_up_mul, h.der_eq, ← Matrix.mul_assoc, coords_mul_up]
  have comm (g) (m : g ∈ B.H) : s * p * R g = R g * (s * p) := by
    rw [Matrix.mul_assoc, hp g (small g m), ← Matrix.mul_assoc, hs g (small g m), Matrix.mul_assoc]
  have near : ∀ᶠ g in 𝓝 1, s * p * R g = R g * (s * p) := eventually_of_mem B.H.mem_nhds_one comm
  have fix : s * p * s = s := by rw [Matrix.mul_assoc, one, Matrix.mul_one]
  have idem : s * p * (s * p) = s * p := by rw [← Matrix.mul_assoc, fix]
  have rank : (s * p).trace = Fintype.card (Fin r) := by rw [trace_mul_comm, one, trace_one]
  generalize s * p = P at comm near fix idem rank
  have basis : IsSmooth R B.A := B.eventually_left
  have trace : (up P).trace = algebraMap (PadicAlgCl ℓ) (PeriodRing ℓ) P.trace :=
    (AddMonoidHom.map_trace (algebraMap (PadicAlgCl ℓ) (PeriodRing ℓ)) P).symm
  obtain ⟨U, W, factor, -⟩ := exists_factor (n := Fin r) (e := B.coords (up P * B.A))
    (by rw [← (basis.up_mul near).coords_up_mul B near, ← Matrix.mul_assoc, ← up_mul, idem])
    (by rw [trace_coords B (trace ▸ Subalgebra.algebraMap_mem ..), trace, value_algebraMap, rank])
  have keeps : U * W * B.coords (up s * A) = B.coords (up s * A) := by
    rw [factor, ← smooth.coords_up_mul B near, ← Matrix.mul_assoc, ← up_mul, fix]
  have through : B.A * up (U * W) = up P * B.A := by
    rw [factor]
    exact B.mul_coords (fun g m => (B.left g m).mul_left (comm g m)) (by rw [← Matrix.mul_smul, B.smul])
  obtain ⟨left, right⟩ := operator (push P) id (U * W)
    (fun d => by rw [id, push_apply, push_apply, mulVec_mulVec, ← up_mul, fix])
    fun v => replicateCol_injective (ι := Unit) (by
      rw [col_push, B.col_combine, B.col_combine, replicateCol_mulVec, up_mul (U * W), ← Matrix.mul_assoc, ← Matrix.mul_assoc, through])
  have unit : Y * (U * W) * X = 1 := Matrix.ext_iff_mulVec.2 fun y => by rw [one_mulVec]; exact (injective (right y)).symm
  rw [unit, Matrix.mul_one] at left
  have unit' : W * X * (Y * U) = 1 := mul_eq_one_comm.1 (by simpa only [Matrix.mul_assoc] using unit)
  have back : X * (Y * B.coords (up s * A)) = B.coords (up s * A) :=
    calc X * (Y * B.coords (up s * A)) = U * W * X * (Y * (U * W * B.coords (up s * A))) := by rw [← left, keeps]
      _ = U * (W * X * (Y * U)) * W * B.coords (up s * A) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [unit', Matrix.mul_one, keeps]
  have inj : Function.Injective (Y * B.coords (up s * A)).mulVecLin := (injective_iff_map_eq_zero _).2 fun y k => zero y (by
    rw [← back, ← mulVec_mulVec, ← mulVecLin_apply (Y * _), k, mulVec_zero])
  have move {T : Matrix n n (PadicAlgCl ℓ)} {S : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)}
      (k : T * B.coords (up s * A) = B.coords (up s * A) * S) (y : Fin r → PadicAlgCl ℓ) :
      (Y * T * X) *ᵥ (Y * B.coords (up s * A)) *ᵥ y = (Y * B.coords (up s * A)) *ᵥ S *ᵥ y := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, back, Matrix.mul_assoc, k, Matrix.mul_assoc]
  refine ⟨e, B.H.toOpenSubgroup, value ℓ, b ∘ₗ (Y * B.coords (up s * A)).mulVecLin, h.mem_iff, small, injective.comp inj, ?_,
    fun y => ?_, fun φ g j k deg y => ?_⟩
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 inj))]
    exact range
  · obtain ⟨-, mono⟩ := operator (monodromy ℓ n) (monodromy ℓ (Fin r)) B.N (monodromy_push s) fun v => by
      simpa only [pow_one] using B.monodromy_combine v 1
    exact (mono _).trans (congrArg b (move power y))
  · obtain ⟨g', lifts, isWeil⟩ := ReciprocityAllWeights.EtaleCohomologyOfVarieties.Change.exists_lift h.mem_iff φ
    obtain rfl := restrict_injective e (k.trans lifts.symm)
    have inside : Periods.restrict e g ∈ CharactersWithLocalConditions.Gal x.k := by rw [k]; exact (WeilDeligneTheory.weilGroup_le_loc φ.2).2
    obtain ⟨-, action⟩ := operator (weilAction R j g) (weilAction (fun g => M (Periods.restrict e g)) j g) (B.mat j g)
      (weilAction_push (hs _ inside) j) fun v => B.weilAction_combine v (isWeil j deg)
    refine (action _).trans (congrArg b (move ?_ y))
    rw [← smooth.coords_weil B (isWeil j deg), map_mul_alg, map_up, ← Matrix.mul_assoc, ← up_mul,
      ← hs g inside, up_mul, Matrix.mul_assoc, h.weil_eq φ _ j k deg, ← Matrix.mul_assoc, coords_mul_up]

set_option synthInstance.maxHeartbeats 200000 in
theorem isFontaine_of_isPeriodsOf {k : CharactersWithLocalConditions.Fld} [NumberField k] {ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} (cont : Continuous ρ)
    (ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (deRham : FontaineMazurTheory.IsDeRham (ρ.comp ι.autCongr.symm.toMonoidHom)) {v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)}
    {V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} {A : Matrix (Fin r) (Fin r) (PeriodRing ℓ)}
    (periods : IsPeriodsOf (matrixOf ρ) V e A) : IsFontaine (WeilDeligneTheory.ptV k v) (matrixOf ρ) V := by
  have coefficients : FontaineMazurTheory.DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ ρ := fun e φ v => by
    obtain ⟨f, mem, eq⟩ := deRham.coefficientsIn (e.comp ι.symm.toRingEquiv.toRingHom) φ v
    refine ⟨f, mem, fun g s k => ?_⟩
    have := eq g (ι.autCongr s) fun x => by simpa using k (ι.symm x)
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
  have hM := ReciprocityAllWeights.EtaleCohomologyOfVarieties.isExtended_matrixOf ρ
  have : Finite (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal k) := Subgroup.quotient_finite_of_isOpen _ k.fixingSubgroup_isOpen
  have := Fintype.ofFinite (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal k)
  have := Classical.decEq (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal k)
  have a : FontaineMazurTheory.Local.Parameters.AtEll.IsAdmissible hM.induced := fun y z => entry_mem (f := (matrixOf ρ · y.2 z.2)) cont coefficients
    (fun g => congrFun₂ (ReciprocityAllWeights.EtaleCohomologyOfVarieties.matrixOf_apply ρ g) _ _) (fun g no => congrFun₂ (hM.zero g (ReciprocityAllWeights.EtaleCohomologyOfVarieties.range_inclusion k ▸ no)) _ _)
    y.1.out⁻¹ z.1.out
  obtain ⟨F⟩ := a.nonempty_frame e
  exact isFontaine_of_frame (x := WeilDeligneTheory.ptV k v) F (hM.onto_mul_into 1) (fun g m => hM.onto_mul_induced m)
    (fun g m => ReciprocityAllWeights.EtaleCohomologyOfVarieties.Exists.into_one_mul hM m) periods

open ReciprocityAllWeights.EtaleCohomologyOfVarieties in
theorem st_above : St_above := by
  intro k _ ι ℓ _ r ρ cont
  obtain ⟨P, lam, ρ', pos, tri, graded, ss⟩ := exists_graded cont
  refine ⟨ρ', ss, ⟨grade lam lam ∘ₗ LinearMap.mulRight _ (P⁻¹).val ∘ₗ LinearMap.mulLeft _ P.val, graded⟩, fun deRham v V hV => ?_⟩
  obtain ⟨e, A, periods⟩ := exists_isPeriodsOf hV
  have both (g : CharactersWithLocalConditions.G) : IsTri lam lam (P.val * matrixOf ρ g * (P⁻¹).val) ∧
      grade lam lam (P.val * matrixOf ρ g * (P⁻¹).val) = matrixOf ρ' g := by
    by_cases m : g ∈ CharactersWithLocalConditions.Gal k
    · obtain ⟨σ, rfl⟩ := (ReciprocityAllWeights.EtaleCohomologyOfVarieties.range_inclusion k).ge m
      rw [ReciprocityAllWeights.EtaleCohomologyOfVarieties.matrixOf_apply, ReciprocityAllWeights.EtaleCohomologyOfVarieties.matrixOf_apply]
      exact ⟨tri σ, (graded σ).symm⟩
    · rw [(ReciprocityAllWeights.EtaleCohomologyOfVarieties.isExtended_matrixOf ρ).zero g m, (ReciprocityAllWeights.EtaleCohomologyOfVarieties.isExtended_matrixOf ρ').zero g m, mul_zero, zero_mul, _root_.map_zero]
      exact ⟨fun _ _ _ => rfl, rfl⟩
  obtain ⟨Q, μ, V₁, A₁, ρ₁, -, periods₁, triA, triρ, triN, free⟩ := exists_triangular pos (fun g => (both g).1) (periods_left periods P)
  obtain ⟨V₂, ρ₂, -, periods₂⟩ := periods_grade (fun g => (both g).1) periods₁ triA triρ triN free
  rw [funext fun g => (both g).2] at periods₂
  refine ⟨V₂, isFontaine_of_isPeriodsOf ss.1 ι deRham periods₂, fun g _ => ?_⟩
  have diagonal : (grade μ μ (V₁.ρ g)).trace = (V₁.ρ g).trace := Finset.sum_congr rfl fun a _ => if_pos rfl
  rw [ρ₂, diagonal, ρ₁, trace_units_conj']

end MainClauses.ArithmeticGeometry.PureGeometricRepresentations
