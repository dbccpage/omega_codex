import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.FixedChain
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LocalComponents
import Gln.GaussianModel.AllRanks.CuspForms.DeterminantCentre
import Mathlib.Algebra.Module.Lattice

noncomputable section

namespace FormsAsCovers.Tests.Cusp

open Grand Grand.𝔸 FormsAsCovers.Tube NumberField
open Matrix hiding vec diag
open GaussianFoundations.Ideles (Adele integral)
open RamanujanBound.Cusp (GA global compArch)
open Grand.Cusp (unitsOff mem_unitsOff_empty)

theorem entries_mem {R : Type} [CommRing R] {k : ℕ} (S : Subring R) {A : Matrix (Fin k) (Fin k) R} :
    (∀ i j, A i j ∈ S) ↔ ∀ x, (∀ i, x i ∈ S) → ∀ i, (A *ᵥ x) i ∈ S :=
  ⟨fun h x m i => S.sum_mem (t := .univ) fun j _ => mul_mem (h i j) (m j), fun h i j => by
    simpa using h (Pi.single j 1) (fun l => by by_cases e : l = j <;> simp [e]) i⟩

section

variable {E : Type} [Field E] [NumberField E] {k : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem exists_integer {a : E} (h : algebraMap E _ a ∈ integral E) : ∃ b : 𝓞 E, b = a :=
  IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 E) E a fun v =>
    (v.valuedAdicCompletion_eq_valuation' a).ge.trans (Valued.toNormedField.norm_le_one_iff.1 (GaussianFoundations.Ideles.mem_integral.1 h v))

theorem exists_integral_basis [IsPrincipalIdealRing (𝓞 E)] {R : Type} [CommRing R] [Algebra E R] {S : Subring R} (mem : ∀ a : 𝓞 E, algebraMap E R a ∈ S)
    (rat : ∀ a, algebraMap E R a ∈ S → ∃ b : 𝓞 E, b = a) (nat : ∀ x : R, ∃ D : ℕ, D ≠ 0 ∧ D * x ∈ S) (dense : ∀ x, ∃ a, x + algebraMap E R a ∈ S)
    (g : GL (Fin k) R) : ∃ γ : GL (Fin k) E, ∀ i j, (g * GeneralLinearGroup.map (algebraMap E R) γ).1 i j ∈ S ∧ (g * GeneralLinearGroup.map (algebraMap E R) γ)⁻¹.1 i j ∈ S := by
  have den (g : GL (Fin k) R) : ∃ D : ℕ, D ≠ 0 ∧ ∀ x, (∀ i, x i ∈ S) → ∀ i, D * (g.1 *ᵥ x) i ∈ S := by
    choose D ne m using fun p : Fin k × Fin k => nat (g.1 p.1 p.2)
    obtain ⟨N, z, d⟩ : ∃ N ≠ 0, ∀ p, D p ∣ N := ⟨∏ p, D p, Finset.prod_ne_zero_iff.2 fun p _ => ne p, fun p => Finset.dvd_prod_of_mem _ (by simp)⟩
    refine ⟨N, z, fun x h i => ?_⟩
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine sum_mem fun j _ => ?_
    obtain ⟨c, rfl⟩ := d (i, j)
    convert mul_mem (mul_mem (m (i, j)) (h j)) (natCast_mem _ c) using 1
    push_cast; ring
  let f : (Fin k → E) →ₗ[E] Fin k → R := g.1.mulVecLin.restrictScalars E ∘ₗ (Algebra.linearMap E _).compLeft _
  have val (ξ) : f ξ = g.1 *ᵥ fun i => algebraMap E _ (ξ i) := rfl
  clear_value f
  let M : Submodule (𝓞 E) (Fin k → E) := ⟨⟨⟨{ξ | ∀ i, f ξ i ∈ S}, fun a b i => by simpa using add_mem (a i) (b i)⟩, by simp⟩, fun a ξ m i => by
    rw [← algebraMap_smul E, f.map_smul, Pi.smul_apply, Algebra.smul_def]; exact mul_mem (mem a) (m i)⟩
  have : M.IsLattice E := by
    constructor
    · obtain ⟨D, z, m⟩ := den g⁻¹
      refine (Submodule.fg_range ((D : E)⁻¹ • (Algebra.linearMap (𝓞 E) E).compLeft (Fin k))).of_le fun ξ h => ?_
      choose t e using fun i => rat (D * ξ i) (by simpa only [val, mulVec_mulVec, Units.inv_mul, one_mulVec, map_mul, map_natCast] using m _ h i)
      exact ⟨t, funext fun i => by simp [e, z]⟩
    · obtain ⟨D, z, m⟩ := den g
      refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun E _)).2 fun j =>
        (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := E).2 z)).1 (Submodule.subset_span fun i => ?_)
      rw [f.map_smul, Pi.smul_apply, Algebra.smul_def, map_natCast, val]
      exact m _ (fun l => by by_cases e : l = j <;> simp [e]) i
  let b := Module.finBasisOfFinrankEq (𝓞 E) M (n := k) (by simpa using Submodule.IsLattice.finrank_of_pi E M)
  obtain ⟨γ, e⟩ : IsUnit (of fun i j => (b j).1 i) := linearIndependent_cols_iff_isUnit.1 (by
    convert (b.extendOfIsLattice E).linearIndependent; ext; simp)
  have mul (ξ : Fin k → E) : ((g * GeneralLinearGroup.map (algebraMap E R) γ).1 *ᵥ fun i => algebraMap E _ (ξ i)) = f (γ.1 *ᵥ ξ) := by
    rw [val, Units.val_mul, ← mulVec_mulVec]; exact congrArg _ (funext fun i => ((algebraMap E R).map_mulVec γ.1 ξ i).symm)
  have sum (t : Fin k → 𝓞 E) : (γ.1 *ᵥ fun i => t i) = (b.equivFun.symm t).1 := by ext; simp [e, mulVec, dotProduct, Algebra.smul_def, mul_comm]
  have int (i j) : (g * GeneralLinearGroup.map (algebraMap E R) γ).1 i j ∈ S := by simpa [val, mul_apply, mulVec, dotProduct, e] using (b j).2 i
  refine ⟨γ, fun i j => ⟨int i j, (entries_mem _).2 (fun x m => ?_) i j⟩⟩
  choose ξ h using fun i => dense (((g * GeneralLinearGroup.map (algebraMap E R) γ)⁻¹.1 *ᵥ x) i)
  have := (entries_mem _).1 int ((g * GeneralLinearGroup.map (algebraMap E R) γ)⁻¹.1 *ᵥ x + fun i => algebraMap E _ (ξ i)) h
  rw [mulVec_add, mul, mulVec_mulVec, Units.mul_inv, one_mulVec] at this
  obtain ⟨t, o⟩ := b.equivFun.symm.surjective ⟨γ.1 *ᵥ ξ, fun i => (add_mem_cancel_left (m i)).1 (this i)⟩
  obtain rfl := mulVec_injective_of_isUnit γ.isUnit ((sum t).trans (congrArg Subtype.val o))
  exact fun i => (add_mem_cancel_right (mem (t i))).1 (h i)

theorem exists_basis [IsPrincipalIdealRing (𝓞 E)] (g : GA k E) : ∃ γ, g * global γ ∈ unitsOff k ∅ :=
  (exists_integral_basis (E := E) (S := integral E) GaussianFoundations.Ideles.algebraMap_mem_integral (fun _ => exists_integer) GaussianFoundations.Ideles.exists_nat_mul_integral
    GaussianFoundations.Ideles.exists_add_integral g).imp fun _ => mem_unitsOff_empty.2

end

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {A : Matrix (Fin (frank n)) (Fin (frank n)) (Adele (Fld n))}
  {x : Fin (frank n) → Adele (Fld n)} {g : GA (frank n) (Fld n)}

variable (n) in
@[irreducible] def integralCoords : (Fin (frank n) → Adele (Fld n)) ≃+ (Fin n → 𝔸) :=
  (adelicCoordinates n).toAddEquiv.trans (GeneralLinearGroup.toLin (ratGL (coords n).mat)⁻¹).toLinearEquiv.toAddEquiv

theorem integralCoords_eq : integralCoords n x = (ratGL (coords n).mat)⁻¹.1 *ᵥ adelicCoordinates n x := by rw [integralCoords]; rfl

theorem integralCoords_smul (r) : integralCoords n (adeleInclusion n r • x) = r • integralCoords n x := by simp only [integralCoords_eq, adelicCoordinates_smul, mulVec_smul]

theorem integralCoords_rat (q) : integralCoords n (fun i => algebraMap (Fld n) _ ((restrictionCoordinates n).symm ((coords n).mat.1 *ᵥ q) i)) = rat q := by
  rw [integralCoords_eq, adelicCoordinates_rat, LinearEquiv.apply_symm_apply, ← rationalGL_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec]

theorem integralCoords_int (t : Fin (frank n) → 𝓞 (Fld n)) : integralCoords n (fun i => algebraMap (Fld n) _ (t i)) = Tube.diag ((coords n).vec t) := by
  have := integralCoords_rat (n := n) fun i => (coords n).vec t i
  rw [Coords.mat_vec, LinearEquiv.symm_apply_apply] at this
  exact this.trans (funext fun _ => map_intCast (algebraMap ℚ 𝔸) _)

theorem integralCoords_mem : (∀ i, (integralCoords n x i).2 ∈ Zhat) ↔ ∀ i, x i ∈ integral (Fld n) := by
  have k (x) (h : ∀ i, (integralCoords n x i).2 ∈ Zhat) (j) : x j ∈ integral (Fld n) := by
    rw [show x = ∑ i, adeleInclusion n (integralCoords n x i) • fun j => algebraMap (Fld n) _ ((coords n).vec.symm (Pi.single i 1) j) from (integralCoords n).injective (by
      simp only [map_sum, integralCoords_smul, integralCoords_int]; ext1; simp [Tube.diag, Pi.single_apply]), Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact sum_mem fun i _ => mul_mem (adeleInclusion_mem_integral (h i)) (GaussianFoundations.Ideles.algebraMap_mem_integral _)
  refine ⟨k x, fun h i => ?_⟩
  choose q m using fun i => exists_sub_mem_Zhat (integralCoords n x i).2
  have e := integralCoords_rat q
  generalize (restrictionCoordinates n).symm _ = ξ at e
  have a := k (x - fun i => algebraMap (Fld n) (Adele (Fld n)) (ξ i)) (by rw [(integralCoords n).map_sub, e]; exact m)
  simp only [Pi.sub_apply] at a
  choose t o using fun j => exists_integer (a := ξ j) (by simpa only [sub_sub_cancel] using (integral _).sub_mem (h j) (a j))
  simp only [← o, integralCoords_int] at e
  have : algebraMap ℚ 𝔸f (q i) = (coords n).vec t i := congrArg (fun x => (x i).2) e.symm
  simpa [this] using add_mem (m i) (intCast_mem _ ((coords n).vec t i))

variable (n) in
def repMat : Matrix (Fin (frank n)) (Fin (frank n)) (Adele (Fld n)) →+* Matrix (Fin n) (Fin n) 𝔸 :=
  (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (ratGL (coords n).mat)⁻¹)).comp (resMat n)

variable (n) in
@[irreducible] def rep : GA (frank n) (Fld n) →* GL (Fin n) 𝔸 := reframe.symm.toMonoidHom.comp (resGL n)

theorem rep_eq : rep n g = reframe.symm (resGL n g) := by rw [rep]; rfl

theorem repMat_eq : repMat n A = (ratGL (coords n).mat)⁻¹.1 * resMat n A * (ratGL (coords n).mat).1 := rfl

theorem val_rep : (rep n g).1 = repMat n g.1 := by rw [rep_eq, repMat_eq, reframe, MulAut.conj_symm_apply, Units.val_mul, Units.val_mul, val_restrictScalarsGL]

attribute [irreducible] repMat

@[simp] theorem reframe_rep : reframe (rep n g) = resGL n g := by rw [rep_eq, MulEquiv.apply_symm_apply]

theorem rep_injective : Function.Injective (rep n) := fun _ _ e => restrictScalarsGL_injective n (by rw [← reframe_rep, e, reframe_rep])

theorem repMat_integralCoords : repMat n A *ᵥ integralCoords n x = integralCoords n (A *ᵥ x) := by
  simp only [repMat_eq, integralCoords_eq, ← mulVec_mulVec, mulVec_inv, resMat_adelicCoordinates]

theorem rep_global (γ) : rep n (global γ) = ratGL ((coords n).mat⁻¹ * restrictScalarsRat₂ n γ * (coords n).mat) := by simp [rep_eq, restrictScalarsGL_global, reframe]

theorem absDet_rep : absDet (rep n g) = Grand.Cusp.detNorm g := by simp [rep_eq, reframe, Grand.Cusp.detNorm_apply]

theorem repMat_mem : (∀ i j, (repMat n A i j).2 ∈ Zhat) ↔ ∀ i j, A i j ∈ integral (Fld n) := by
  refine (entries_mem (Zhat.comap (RingHom.snd ℝ 𝔸f))).trans ?_
  simp only [(integralCoords n).surjective.forall, repMat_integralCoords, Subring.mem_comap, RingHom.coe_snd, integralCoords_mem, entries_mem]

theorem repMat_int (M : Matrix _ _ (𝓞 (Fld n))) : repMat n (M.map fun a => algebraMap (Fld n) _ a) = (toInt (coords n).vec M).map Int.cast :=
  ext_of_mulVec_single fun j => by
    obtain ⟨t, e⟩ := (coords n).vec.surjective (Pi.single j 1)
    have f (A : Matrix (Fin n) (Fin n) ℤ) (v) : A.map Int.cast *ᵥ Tube.diag v = Tube.diag (A *ᵥ v) := by ext1; simp [mulVec, dotProduct]
    rw [show Pi.single j 1 = Tube.diag ((coords n).vec t) by ext1; simp [e, Pi.single_apply], f, toInt_mulVec, ← integralCoords_int, ← integralCoords_int, repMat_integralCoords]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct])

set_option backward.isDefEq.respectTransparency false in
theorem repMat_multiples (z : N ≠ 0) : (∀ i j, (repMat n A i j).2 ∈ multiples N) ↔ ∀ i j, A i j ∈ GaussianFoundations.Ideles.multiples (Fld n) N := by
  obtain ⟨B, rfl⟩ : ∃ B, N • B = A := ⟨(N : Fld n)⁻¹ • A, by rw [← Nat.cast_smul_eq_nsmul (Fld n), smul_inv_smul₀ (by simpa)]⟩
  have a (y : 𝔸f) : N • y ∈ multiples N ↔ y ∈ Zhat := by
    rw [mem_multiples_iff (by simpa), ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by simpa)]
  have p (v : GaussianFoundations.Ideles.Place (Fld n)) : 0 < ‖(N : v.adicCompletion (Fld n))‖ := by
    rw [norm_pos_iff, ← map_natCast (algebraMap (Fld n) _), map_ne_zero]; simpa
  simp only [map_nsmul, Matrix.smul_apply, Prod.smul_snd, a, repMat_mem]
  simp only [GaussianFoundations.Ideles.mem_multiples, GaussianFoundations.Ideles.mem_integral, nsmul_eq_mul, map_mul, map_natCast, norm_mul, mul_le_iff_le_one_right (p _)]

variable (n) in
theorem exists_real : ∃ l : Matrix (Fin (frank n)) (Fin (frank n)) (mixedEmbedding.mixedSpace (Fld n)) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
    Function.Injective l ∧ ∀ g, (realGL (rep n g)).1 = l (compArch g).1 := by
  let c := realGL (ratGL (coords n).mat)
  have s (r : ℝ) (A) : resMatR n (r • A) = r • resMatR n A :=
    mulVec_injective (funext ((realVectorCoords n).surjective.forall.2 fun x => by simp only [smul_mulVec, resMatR_realVectorCoords, map_smul]))
  exact ⟨⟨⟨fun A => c⁻¹.1 * resMatR n A * c.1, by simp [mul_add, add_mul]⟩, by simp [s]⟩,
    fun _ _ e => (Restriction.arch n).mat_injective (c⁻¹.mul_right_inj.1 (c.mul_left_inj.1 e)), fun g => by
      simp only [rep_eq, reframe, MulAut.conj_symm_apply, map_mul, map_inv, realGL_restrictScalarsGL]; rfl⟩

end FormsAsCovers.Tests.Cusp
