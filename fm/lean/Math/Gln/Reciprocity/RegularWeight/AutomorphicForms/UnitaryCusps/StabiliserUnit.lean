import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.BorelElements
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.StabiliserUnitReal
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem embeddingProduct_sq_of_real (u : F) (hc : cmConjugation F u = u) :
    embeddingProduct u ^ 2 = ((∏ w : InfinitePlace F, w u ^ InfinitePlace.mult w : ℝ) : ℂ) := by
  simp only [IsTotallyComplex.mult_eq, embeddingProduct, ← Finset.prod_pow]
  push_cast
  refine Finset.prod_congr rfl fun w _ => ?_
  have h1 : conj (w.embedding u) = w.embedding u := by rw [← conj_emb, hc]
  rw [← InfinitePlace.norm_embedding_eq, ← Complex.mul_conj', h1, sq]

theorem embeddingProduct_pow_unit (u : F) (hu : IsIntegral ℤ u) (hu' : IsIntegral ℤ u⁻¹) (hu0 : u ≠ 0)
    (hc : cmConjugation F u = u) (k : ℕ) (hk : Even k) : embeddingProduct u ^ k = 1 := by
  let a : 𝓞 F := ⟨u, hu⟩
  let b : 𝓞 F := ⟨u⁻¹, hu'⟩
  have hab : a * b = 1 := Subtype.ext (by show u * u⁻¹ = (1 : F); exact mul_inv_cancel₀ hu0)
  have hunit : IsUnit a := isUnit_iff_exists_inv.2 ⟨b, hab⟩
  have hN0 := NumberField.Units.norm F hunit.unit
  have hN : |Algebra.norm ℚ u| = 1 := by
    rw [IsUnit.unit_spec] at hN0
    exact hN0
  have hsq : embeddingProduct u ^ 2 = 1 := by
    rw [embeddingProduct_sq_of_real u hc, InfinitePlace.prod_eq_abs_norm, hN]
    simp
  obtain ⟨m, rfl⟩ := hk
  rw [← two_mul, pow_mul, hsq, one_pow]

theorem int_conj {x : F} (hx : IsIntegral ℤ x) : IsIntegral ℤ (cmConjugation F x) :=
  hx.map (cmConjugation F).toIntAlgHom

theorem real_of_int (u : F) (n : ℕ) (hn : 3 ≤ n) (hu0 : u ≠ 0) (hu' : IsIntegral ℤ u⁻¹)
    (h1 : IsIntegral ℤ ((u - 1) / n)) : cmConjugation F u = u := by
  have hc0 : cmConjugation F u ≠ 0 := (map_ne_zero _).2 hu0
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hζ : u / cmConjugation F u = 1 := by
    refine eq_one_of_int _ n hn ?_ fun w => ?_
    · have e : (u / cmConjugation F u - 1) / n = ((u - 1) / n - cmConjugation F ((u - 1) / n)) * cmConjugation F u⁻¹ := by
        simp only [map_div₀, map_sub, map_one, map_natCast, map_inv₀]
        field_simp
        ring
      rw [e]
      exact (h1.sub (int_conj h1)).mul (int_conj hu')
    · rw [map_div₀, conj_emb, norm_div, Complex.norm_conj]
      exact div_self (norm_ne_zero_iff.2 ((map_ne_zero _).2 hu0))
  exact ((div_eq_one_iff_eq hc0).1 hζ).symm

theorem det_ne_of_stab {Γ : Subgroup (GL BlockIndex₅ F)} {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (hL : IsSemi L) (s : Γ)
    (A : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) (hsA : s.1.val * L = L * A) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 : s.1.val *ᵥ (L *ᵥ v) = 0 := by
    rw [mulVec_mulVec, hsA, ← mulVec_mulVec, hAv, mulVec_zero]
  have h2 : L *ᵥ v = 0 := by
    have := congrArg (fun x => (s.1⁻¹).val *ᵥ x) h1
    simp only [mulVec_mulVec, mulVec_zero] at this
    rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at this
  exact hv (hL.1 (by rw [h2, mulVec_zero]))

theorem unit_of_int (hI : LatticeDeterminantIntegrality F) : PUnit F := by
  intro Γ Λ n hA
  obtain ⟨hD, hS⟩ := hI Γ Λ n hA
  have hn : 3 ≤ n := by have := hA.ten; omega
  refine ⟨det_one_of hA hD, fun L hL s _ A hsA k hk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hS L hL s ‹_› A hsA
  have hne := det_ne_of_stab hL s A hsA
  exact embeddingProduct_pow_unit _ h1 h2 hne (real_of_int _ n hn hne h2 h3) k hk

end UnitaryCusps.StabiliserUnitReal
end
end
section
set_option linter.unusedSectionVars false
open NumberField
noncomputable section
namespace UnitaryCusps.StabiliserUnitReal
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem seriesTermInvariance_of_integrality (hI : LatticeDeterminantIntegrality F) : SeriesTermInvariance F := seriesTermInvariance_of_unit (unit_of_int hI)

theorem eisensteinModerateGrowth_of_integrality (hI : LatticeDeterminantIntegrality F) (hC : SeriesLocalSummableBound F) (hG : PGrowth F) : EisensteinModerateGrowth F :=
  eisensteinModerateGrowth_of_unit (unit_of_int hI) hC hG

end UnitaryCusps.StabiliserUnitReal
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace LatticeGramDeterminant
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def LatDet (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Submodule (𝓞 F) (ι → F)), M.FG →
    Submodule.span F (M : Set (ι → F)) = ⊤ → ∀ B : Matrix ι ι F, (∀ v ∈ M, B *ᵥ v ∈ M) →
    ∀ n : ℕ, 0 < n → IsIntegral ℤ B.det ∧ IsIntegral ℤ (((1 + (n : F) • B).det - 1) / n)

theorem ringOfIntegers_smul_def (d : 𝓞 F) (x : F) : d • x = algebraMap (𝓞 F) F d * x := Algebra.smul_def _ _

theorem exists_mul_mem {ι : Type} (M : Submodule (𝓞 F) (ι → F))
    (hs : Submodule.span F (M : Set (ι → F)) = ⊤) (v : ι → F) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ d • v ∈ M := by
  have hv : v ∈ Submodule.span F (M : Set (ι → F)) := by rw [hs]; trivial
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd, hdx⟩ := hx
    obtain ⟨e, he, hey⟩ := hy
    refine ⟨d * e, mul_ne_zero hd he, ?_⟩
    rw [smul_add]
    refine M.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact M.smul_mem _ hdx
    · rw [mul_smul]; exact M.smul_mem _ hey
  | smul a x _ hx =>
    obtain ⟨d, hd, hdx⟩ := hx
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hqF : algebraMap (𝓞 F) F q ≠ 0 := by
      simpa using hq0
    refine ⟨q * d, mul_ne_zero hq0 hd, ?_⟩
    have e : (q * d) • ((algebraMap (𝓞 F) F p / algebraMap (𝓞 F) F q) • x) = p • (d • x) := by
      ext i
      simp only [Pi.smul_apply, ringOfIntegers_smul_def, smul_eq_mul, map_mul]
      field_simp
    rw [e]
    exact M.smul_mem _ hdx

def planeLattice (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) : Submodule (𝓞 F) (Fin IwahoriModel.Rank.r → F) :=
  Λ.comap (L.mulVecLin.restrictScalars (𝓞 F))

theorem planeLattice_fg {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hf : Λ.FG) {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F}
    (hL : Function.Injective L.mulVec) : (planeLattice Λ L).FG := by
  have hle : (planeLattice Λ L).map (L.mulVecLin.restrictScalars (𝓞 F)) ≤ Λ := Submodule.map_comap_le _ _
  have h1 : ((planeLattice Λ L).map (L.mulVecLin.restrictScalars (𝓞 F))).FG := by
    exact Submodule.FG.of_le hf hle
  exact Submodule.fg_of_fg_map_injective _ hL h1

theorem span_planeLattice {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)}
    (hs : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) :
    Submodule.span F (planeLattice Λ L : Set (Fin IwahoriModel.Rank.r → F)) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨d, hd, hm⟩ := exists_mul_mem Λ hs (L *ᵥ a)
  have hdF : algebraMap (𝓞 F) F d ≠ 0 := by simpa using hd
  have h1 : d • a ∈ planeLattice Λ L := by
    show L *ᵥ (d • a) ∈ Λ
    have : L *ᵥ (d • a) = d • (L *ᵥ a) := by
      ext i
      simp only [Pi.smul_apply, ringOfIntegers_smul_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rwa [this]
  have e : a = (algebraMap (𝓞 F) F d)⁻¹ • (d • a) := by
    ext i
    simp only [Pi.smul_apply, ringOfIntegers_smul_def, smul_eq_mul]
    field_simp
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h1)

theorem core_lat (hG : LatDet F) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Submodule (𝓞 F) (ι → F))
    (hf : M.FG) (hp : Submodule.span F (M : Set (ι → F)) = ⊤) (T : Matrix ι ι F) (n : ℕ) (hn : 0 < n)
    (hlev : ∀ v ∈ M, ∃ v' ∈ M, T *ᵥ v - v = n • v') :
    IsIntegral ℤ T.det ∧ IsIntegral ℤ ((T.det - 1) / n) := by
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  obtain ⟨B, hBd⟩ : ∃ B : Matrix ι ι F, B = (n : F)⁻¹ • (T - 1) := ⟨_, rfl⟩
  have hB : ∀ v ∈ M, B *ᵥ v ∈ M := by
    intro v hv
    obtain ⟨v', hv', e⟩ := hlev v hv
    have : B *ᵥ v = v' := by
      rw [hBd, smul_mulVec, sub_mulVec, one_mulVec, e]
      ext i
      simp [hn0]
    rwa [this]
  have hT : ∀ v ∈ M, T *ᵥ v ∈ M := by
    intro v hv
    obtain ⟨v', hv', e⟩ := hlev v hv
    have : T *ᵥ v = v + n • v' := by rw [← e]; abel
    rw [this]
    exact M.add_mem hv (nsmul_mem hv' n)
  have hTB : 1 + (n : F) • B = T := by
    rw [hBd, smul_smul, mul_inv_cancel₀ hn0, one_smul]
    abel
  have h2 := (hG ι M hf hp B hB n hn).2
  rw [hTB] at h2
  exact ⟨(hG ι M hf hp T hT 1 one_pos).1, h2⟩

theorem lat_aux (hG : LatDet F) {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ}
    (hA : Arith Γ Λ n) {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (hL : Function.Injective L.mulVec) (s : GL BlockIndex₅ F)
    (hs : s ∈ Γ) (A : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) (hsA : s.val * L = L * A) :
    IsIntegral ℤ A.det ∧ IsIntegral ℤ ((A.det - 1) / n) := by
  have hn : 0 < n := by have := hA.ten; omega
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine core_lat hG (planeLattice Λ L) (planeLattice_fg hA.fg hL) (span_planeLattice hA.span L) A n hn fun v hv => ?_
  obtain ⟨v', hv', e⟩ := hA.lev s hs (L *ᵥ v) hv
  have hLA : L *ᵥ (A *ᵥ v) = s.val *ᵥ (L *ᵥ v) := by rw [mulVec_mulVec, mulVec_mulVec, hsA]
  refine ⟨(n : F)⁻¹ • (A *ᵥ v - v), ?_, ?_⟩
  · show L *ᵥ ((n : F)⁻¹ • (A *ᵥ v - v)) ∈ Λ
    have : L *ᵥ ((n : F)⁻¹ • (A *ᵥ v - v)) = v' := by
      rw [mulVec_smul, mulVec_sub, hLA, e]
      ext i
      simp [hn0]
    rwa [this]
  · generalize A *ᵥ v - v = x
    ext i
    simp [hn0]

theorem latticeDeterminantIntegrality_of_latticeDet (hG : LatDet F) : StabiliserUnitReal.LatticeDeterminantIntegrality F := by
  intro Γ Λ n hA
  have hn : 0 < n := by have := hA.ten; omega
  refine ⟨fun γ hγ => (core_lat hG Λ hA.fg hA.span γ.val n hn (hA.lev γ hγ)).2, fun L hL s hs A hsA => ?_⟩
  obtain ⟨h1, h2⟩ := lat_aux hG hA hL.1 s.1 s.2 A hsA
  obtain ⟨A', hA'⟩ := StabiliserUnitReal.stab_coeff L s⁻¹ (inv_mem hs)
  obtain ⟨h3, -⟩ := lat_aux hG hA hL.1 (s⁻¹).1 (s⁻¹).2 A' hA'
  have hone : A * A' = 1 := by
    have e : L * (A * A') = L := by
      have e1 : s.1.val * (s⁻¹).1.val = 1 := by
        rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]
        simp
      rw [← Matrix.mul_assoc, ← hsA, Matrix.mul_assoc, ← hA', ← Matrix.mul_assoc, e1, Matrix.one_mul]
    refine Matrix.ext_of_mulVec_single fun j => hL.1 ?_
    show L *ᵥ _ = L *ᵥ _
    rw [mulVec_mulVec, e, one_mulVec]
  have hdet : A.det * A'.det = 1 := by rw [← det_mul, hone, det_one]
  have hinv : A.det⁻¹ = A'.det := (eq_inv_of_mul_eq_one_right hdet).symm
  exact ⟨h1, by rwa [hinv], h2⟩

end LatticeGramDeterminant
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.StabiliserUnitReal
variable [IwahoriModel.Rank]
open UniformisedCompactification.EisensteinHermitianForm (det_cong det_int)
variable {F : Type} [Field F] [NumberField F]

theorem exists_basis_rows {ι : Type} [Fintype ι] [DecidableEq ι] (M : Submodule (𝓞 F) (ι → F))
    (hsp : Submodule.span F (M : Set (ι → F)) = ⊤) :
    ∃ R0 : ι → ι → F, (∀ j, R0 j ∈ M) ∧ (Matrix.of R0).det ≠ 0 := by
  obtain ⟨b, hbM, hbsp, hli⟩ := exists_linearIndependent F (M : Set (ι → F))
  rw [hsp] at hbsp
  have hsp' : ⊤ ≤ Submodule.span F (Set.range ((↑) : b → ι → F)) := by
    rw [Subtype.range_coe, hbsp]
  let e : b ≃ ι := (Module.Basis.mk hli hsp').indexEquiv (Pi.basisFun F ι)
  refine ⟨fun j => (e.symm j : ι → F), fun j => hbM (e.symm j).2, ?_⟩
  have hli' : LinearIndependent F (Matrix.of fun j => (e.symm j : ι → F)).row :=
    hli.comp e.symm e.symm.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli'
  exact hli'.ne_zero

theorem latDet_gen : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Submodule (𝓞 F) (ι → F)), M.FG →
    Submodule.span F (M : Set (ι → F)) = ⊤ → ∀ B : Matrix ι ι F, (∀ v ∈ M, B *ᵥ v ∈ M) →
      ∀ n : ℕ, 0 < n → IsIntegral ℤ B.det ∧ IsIntegral ℤ (((1 + (n : F) • B).det - 1) / n) := by
  intro ι _ _ M hM hsp B hB n hn
  obtain ⟨R0, hR0, h0⟩ := exists_basis_rows M hsp
  refine ⟨det_int M hM R0 hR0 h0 B hB, det_cong M hM R0 hR0 h0 n hn _ fun v hv => ⟨B *ᵥ v, hB v hv, ?_⟩⟩
  rw [add_mulVec, one_mulVec, smul_mulVec, add_sub_cancel_left, Nat.cast_smul_eq_nsmul]

end UnitaryCusps.StabiliserUnitReal
end
end
section
set_option linter.unusedSectionVars false
open NumberField
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem latDetA : LatticeGramDeterminant.LatDet F := fun ι _ _ M hf hs B hB n hn => StabiliserUnitReal.latDet_gen ι M hf hs B hB n hn

theorem stabiliserUnit_integrality : StabiliserUnitReal.LatticeDeterminantIntegrality F := LatticeGramDeterminant.latticeDeterminantIntegrality_of_latticeDet latDetA

theorem seriesTermInvariance_holds : SeriesTermInvariance F := StabiliserUnitReal.seriesTermInvariance_of_integrality stabiliserUnit_integrality

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace FrameStability

def matrixQuadForm (Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (x : Fin IwahoriModel.Rank.r → ℂ) : ℝ := (star x ⬝ᵥ (Q *ᵥ x)).re

theorem splitForm_mul_fromRows {n : Type} (A B : Matrix (Fin IwahoriModel.Rank.r) n ℂ) :
    Sfm ℂ * fromRows A B = fromRows B A := by
  unfold Sfm
  rw [fromBlocks_mul_fromRows]
  simp

theorem frame_form (A B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    (fromRows A B)ᴴ * Sfm ℂ * fromRows A B = Aᴴ * B + Bᴴ * A := by
  rw [Matrix.mul_assoc, splitForm_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

theorem std_form (ζ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    (fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ))ᴴ * Sfm ℂ * fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) = ζ + ζᴴ := by
  rw [frame_form]; simp [add_comm]

theorem quad_expand (A B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (x : Fin IwahoriModel.Rank.r → ℂ) :
    star x ⬝ᵥ ((Aᴴ * B + Bᴴ * A) *ᵥ x) = star (A *ᵥ x) ⬝ᵥ (B *ᵥ x) + star (B *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star x) Aᴴ,
    dotProduct_mulVec (star x) Bᴴ, star_mulVec, star_mulVec]

theorem neg_low_det (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) : Z.toRows₂.det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := hZ.dotProduct_mulVec_pos hx
  have hZe : Z = fromRows Z.toRows₁ Z.toRows₂ := (fromRows_toRows Z).symm
  rw [hZe, frame_form, neg_mulVec, dotProduct_neg, quad_expand, hz] at h1
  simp at h1

theorem inj_of_det {n : Type} [Fintype n] [DecidableEq n] (h : Matrix n n ℂ) (hd : h.det ≠ 0) :
    Function.Injective h.mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det h).mpr (isUnit_iff_ne_zero.mpr hd))

theorem chg_neg (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hd : h.det ≠ 0)
    (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) : (-((Z * h)ᴴ * Sfm ℂ * (Z * h))).PosDef := by
  have := hZ.conjTranspose_mul_mul_same (inj_of_det h hd)
  have e : -((Z * h)ᴴ * Sfm ℂ * (Z * h)) = hᴴ * -(Zᴴ * Sfm ℂ * Z) * h := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rwa [e]

theorem frame_split (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) :
    Z = fromRows (Z.toRows₁ * Z.toRows₂⁻¹) (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) * Z.toRows₂ ∧
      (-((Z.toRows₁ * Z.toRows₂⁻¹) + (Z.toRows₁ * Z.toRows₂⁻¹)ᴴ)).PosDef := by
  have hd := neg_low_det Z hZ
  have hu : IsUnit Z.toRows₂.det := isUnit_iff_ne_zero.mpr hd
  have e1 : Z = fromRows (Z.toRows₁ * Z.toRows₂⁻¹) (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) * Z.toRows₂ := by
    rw [fromRows_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu]
    simp [fromRows_toRows]
  refine ⟨e1, ?_⟩
  have hi : (Z.toRows₂⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv]; simpa using hd
  have h2 := chg_neg Z _ hi hZ
  have e2 : Z * Z.toRows₂⁻¹ = fromRows (Z.toRows₁ * Z.toRows₂⁻¹) (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) := by
    have e3 := congrArg (· * Z.toRows₂⁻¹) e1
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] at e3
    exact e3
  rw [e2, std_form] at h2
  exact h2

theorem neg_inv_eq (Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hu : IsUnit Q.det) : (-Q)⁻¹ = -Q⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv _ hu]

theorem star_dotProduct_splitForm_mulVec (a b : Fin IwahoriModel.Rank.r → ℂ) :
    star (Sum.elim a b) ⬝ᵥ (Sfm ℂ *ᵥ Sum.elim a b) = star a ⬝ᵥ b + star b ⬝ᵥ a := by
  unfold Sfm
  rw [fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type]

theorem majorantNormSq_fromRows_expand (ζ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hQ : (-(ζ + ζᴴ)).PosDef) (a b : Fin IwahoriModel.Rank.r → ℂ) :
    majorantNormSq (fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)) (Sum.elim a b) = (star a ⬝ᵥ b + star b ⬝ᵥ a).re +
      2 * matrixQuadForm (-(ζ + ζᴴ))⁻¹ (a + ζᴴ *ᵥ b) := by
  set Q := -(ζ + ζᴴ) with hQd
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have e0 : (fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ))ᴴ * Sfm ℂ * fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) = -Q := by rw [std_form, hQd, neg_neg]
  have e1 : Sfm ℂ * fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) = fromRows 1 ζ := splitForm_mul_fromRows _ _
  have e2 : (fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ))ᴴ * Sfm ℂ = fromCols 1 ζᴴ := by
    have hs : (Sfm ℂ : Matrix BlockIndex₅ BlockIndex₅ ℂ)ᴴ = Sfm ℂ := by simp [Sfm, fromBlocks_conjTranspose]
    have : ((Sfm ℂ) * fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ))ᴴ = (fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ))ᴴ * Sfm ℂ := by
      rw [conjTranspose_mul, hs]
    rw [← this, e1, conjTranspose_fromRows_eq_fromCols_conjTranspose]; simp
  have e3 : fromCols (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) ζᴴ *ᵥ Sum.elim a b = a + ζᴴ *ᵥ b := by
    rw [fromCols_mulVec_sumElim]; simp
  unfold majorantNormSq majorantMatrix matrixQuadForm
  rw [e0, neg_inv_eq Q hu]
  set p := a + ζᴴ *ᵥ b with hp
  have e4 : Sfm ℂ * fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) * -Q⁻¹ * (fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ))ᴴ * Sfm ℂ =
      -((fromCols (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) ζᴴ)ᴴ * Q⁻¹ * fromCols 1 ζᴴ) := by
    rw [Matrix.mul_assoc _ _ (Sfm ℂ), e2, e1, conjTranspose_fromCols_eq_fromRows_conjTranspose]
    simp [fromBlocks_neg]
  rw [e4, sub_mulVec, dotProduct_sub, star_dotProduct_splitForm_mulVec, smul_mulVec, dotProduct_smul, neg_mulVec,
    dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, e3, dotProduct_mulVec (star _) _ (Q⁻¹ *ᵥ p),
    ← star_mulVec, e3]
  simp [Complex.add_re]

theorem majorantNormSq_fromRows_eq (ζ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hQ : (-(ζ + ζᴴ)).PosDef) (a b : Fin IwahoriModel.Rank.r → ℂ) :
    majorantNormSq (fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)) (Sum.elim a b) =
      2 * matrixQuadForm (-(ζ + ζᴴ))⁻¹ (a - ((1 / 2 : ℂ) • (ζ - ζᴴ)) *ᵥ b) + 1 / 2 * matrixQuadForm (-(ζ + ζᴴ)) b := by
  rw [majorantNormSq_fromRows_expand ζ hQ]
  set Q := -(ζ + ζᴴ) with hQd
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  set X := (1 / 2 : ℂ) • (ζ - ζᴴ) with hX
  set u := a - X *ᵥ b with hud
  set w := Q⁻¹ *ᵥ u with hw
  have hH : Qᴴ = Q := hQ.1.eq
  have hXH : Xᴴ = -X := by
    rw [hX, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    simp only [star_div₀, star_one, star_ofNat]
    ext i j; simp; ring
  have hp : a + ζᴴ *ᵥ b = u - (1 / 2 : ℂ) • (Q *ᵥ b) := by
    rw [hud, hX, hQd, smul_mulVec, sub_mulVec, neg_mulVec, add_mulVec]
    module
  have hq : Q⁻¹ *ᵥ (u - (1 / 2 : ℂ) • (Q *ᵥ b)) = w - (1 / 2 : ℂ) • b := by
    rw [mulVec_sub, mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec]
  have hQw : Q *ᵥ w = u := by
    rw [hw, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  have f1 : star (Q *ᵥ b) ⬝ᵥ w = star b ⬝ᵥ u := by
    rw [star_mulVec, hH, ← dotProduct_mulVec, hQw]
  have f2 : star (Q *ᵥ b) ⬝ᵥ b = star b ⬝ᵥ (Q *ᵥ b) := by
    rw [star_mulVec, hH, ← dotProduct_mulVec]
  have f3 : star (X *ᵥ b) ⬝ᵥ b = -(star b ⬝ᵥ (X *ᵥ b)) := by
    rw [star_mulVec, hXH, ← dotProduct_mulVec, neg_mulVec, dotProduct_neg]
  have f4 : star u ⬝ᵥ b + star b ⬝ᵥ u = star a ⬝ᵥ b + star b ⬝ᵥ a := by
    rw [hud, star_sub, sub_dotProduct, dotProduct_sub, f3]; ring
  have hs : star ((1 / 2 : ℂ) • (Q *ᵥ b)) = (1 / 2 : ℂ) • star (Q *ᵥ b) := by
    rw [star_smul]; simp
  have main : star (u - (1 / 2 : ℂ) • (Q *ᵥ b)) ⬝ᵥ (w - (1 / 2 : ℂ) • b) =
      star u ⬝ᵥ w - (1 / 2 : ℂ) * (star u ⬝ᵥ b + star b ⬝ᵥ u) + (1 / 4 : ℂ) * (star b ⬝ᵥ (Q *ᵥ b)) := by
    rw [star_sub, hs, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, f1, f2]
    simp only [smul_eq_mul]
    ring
  unfold matrixQuadForm
  rw [hp, hq, main, f4, ← hw]
  generalize star a ⬝ᵥ b + star b ⬝ᵥ a = A
  generalize star u ⬝ᵥ w = B
  generalize star b ⬝ᵥ Q *ᵥ b = C
  simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
  ring

theorem quad_nonneg {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hQ : Q.PosDef) (x : Fin IwahoriModel.Rank.r → ℂ) : 0 ≤ matrixQuadForm Q x := by
  by_cases hx : x = 0
  · simp [matrixQuadForm, hx]
  · exact (hQ.re_dotProduct_pos hx).le

theorem half_matrixQuadForm_le_majorantNormSq (ζ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hQ : (-(ζ + ζᴴ)).PosDef) (a b : Fin IwahoriModel.Rank.r → ℂ) :
    1 / 2 * matrixQuadForm (-(ζ + ζᴴ)) b ≤ majorantNormSq (fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)) (Sum.elim a b) := by
  rw [majorantNormSq_fromRows_eq ζ hQ]
  have := quad_nonneg hQ.inv (a - ((1 / 2 : ℂ) • (ζ - ζᴴ)) *ᵥ b)
  linarith

theorem majorantNormSq_elim_zero (ζ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hQ : (-(ζ + ζᴴ)).PosDef) (a : Fin IwahoriModel.Rank.r → ℂ) :
    majorantNormSq (fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)) (Sum.elim a 0) = 2 * matrixQuadForm (-(ζ + ζᴴ))⁻¹ a := by
  rw [majorantNormSq_fromRows_eq ζ hQ]
  simp [matrixQuadForm]

def euclideanNormSq (x : Fin IwahoriModel.Rank.r → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

theorem euclideanNormSq_nonneg (x : Fin IwahoriModel.Rank.r → ℂ) : 0 ≤ euclideanNormSq x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_sq_le_euclideanNormSq (x : Fin IwahoriModel.Rank.r → ℂ) (i : Fin IwahoriModel.Rank.r) : ‖x i‖ ^ 2 ≤ euclideanNormSq x :=
  Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem quad_two (M : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (x : Fin IwahoriModel.Rank.r → ℂ) : matrixQuadForm M x =
    (∑ i, star (x i) * ∑ j, M i j * x j).re := by
  simp [matrixQuadForm, dotProduct, mulVec]

theorem quad_sub (P Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (x : Fin IwahoriModel.Rank.r → ℂ) :
    matrixQuadForm (P - Q) x = matrixQuadForm P x - matrixQuadForm Q x := by
  simp [matrixQuadForm, sub_mulVec, dotProduct_sub]

theorem quad_one (x : Fin IwahoriModel.Rank.r → ℂ) : matrixQuadForm 1 x = euclideanNormSq x := by
  simp only [matrixQuadForm, one_mulVec, euclideanNormSq, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

theorem quad_sub_smul (Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (R : ℝ) (x : Fin IwahoriModel.Rank.r → ℂ) :
    matrixQuadForm (Q - (R : ℂ) • 1) x = matrixQuadForm Q x - R * euclideanNormSq x := by
  rw [quad_sub, ← quad_one]
  simp [matrixQuadForm, smul_mulVec, dotProduct_smul]

theorem quad_ge {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} {R : ℝ} (h : (Q - (R : ℂ) • 1).PosDef) (x : Fin IwahoriModel.Rank.r → ℂ) :
    R * euclideanNormSq x ≤ matrixQuadForm Q x := by
  have := quad_nonneg h x
  rw [quad_sub_smul] at this
  linarith

theorem quad_herm {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (_hQ : Q.IsHermitian) (x : Fin IwahoriModel.Rank.r → ℂ) : matrixQuadForm Q x =
    ∑ i, ∑ j, (star (x i) * Q i j * x j).re := by
  rw [quad_two, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]

end FrameStability
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open Matrix
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps.DiscMajorantBound
variable [IwahoriModel.Rank]

abbrev RankSquareMatrix : Type := Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ
abbrev RankVector : Type := Fin IwahoriModel.Rank.r → ℂ

def rd (x y : RankVector) : ℝ := (star x ⬝ᵥ y).re
def qf (A : RankSquareMatrix) (x : RankVector) : ℝ := rd x (A *ᵥ x)

theorem realDot_comm (x y : RankVector) : rd x y = rd y x := by
  simp only [rd, dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring
theorem realDot_add_left (x y z : RankVector) : rd (x + y) z = rd x z + rd y z := by
  simp only [rd, star_add, add_dotProduct, Complex.add_re]
theorem realDot_add_right (x y z : RankVector) : rd x (y + z) = rd x y + rd x z := by
  simp only [rd, dotProduct_add, Complex.add_re]
theorem realDot_neg_right (x y : RankVector) : rd x (-y) = - rd x y := by
  simp only [rd, dotProduct_neg, Complex.neg_re]
theorem realDot_conjTranspose_mulVec (M : RankSquareMatrix) (x y : RankVector) : rd (Mᴴ *ᵥ x) y = rd x (M *ᵥ y) := by
  unfold rd
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

def rr : ℝ := (IwahoriModel.Rank.r : ℝ)

theorem one_le_rank_real : 1 ≤ rr := by
  unfold rr
  exact_mod_cast IwahoriModel.Rank.pos

theorem abs_realDot_le (x y : RankVector) : |rd x y| ≤ rr * ‖x‖ * ‖y‖ := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin IwahoriModel.Rank.r)), ‖star (x i) * y i‖ ≤ ‖x‖ * ‖y‖ := fun i _ => by
    rw [norm_mul, norm_star]
    exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
  unfold rd
  calc _ ≤ ‖star x ⬝ᵥ y‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ‖star (x i) * y i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin IwahoriModel.Rank.r, ‖x‖ * ‖y‖ := Finset.sum_le_sum h
    _ = _ := by simp [rr, mul_assoc]

theorem mv_le {M : RankSquareMatrix} {K : ℝ} (hK : ∀ i j, ‖M i j‖ ≤ K) (x : RankVector) :
    ‖M *ᵥ x‖ ≤ rr * K * ‖x‖ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK ⟨0, IwahoriModel.Rank.pos⟩ ⟨0, IwahoriModel.Rank.pos⟩)
  have hr := one_le_rank_real
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h : ∀ j ∈ (Finset.univ : Finset (Fin IwahoriModel.Rank.r)), ‖M i j * x j‖ ≤ K * ‖x‖ := fun j _ => by
    rw [norm_mul]
    exact mul_le_mul (hK i j) (norm_le_pi_norm x j) (norm_nonneg _) hK0
  calc ‖(M *ᵥ x) i‖ ≤ ∑ j, ‖M i j * x j‖ := norm_sum_le Finset.univ fun j => M i j * x j
    _ ≤ ∑ _j : Fin IwahoriModel.Rank.r, K * ‖x‖ := Finset.sum_le_sum h
    _ = _ := by simp [rr, mul_assoc]

theorem hermitian_splitForm_conjTranspose_eq_self : (Sfm ℂ)ᴴ = Sfm ℂ := by
  simp [Sfm, fromBlocks_conjTranspose]

theorem majorantMatrix_mul_of_isUnit (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (h : RankSquareMatrix) (hh : IsUnit h.det) :
    majorantMatrix (z * h) = majorantMatrix z := by
  have hh' : IsUnit hᴴ.det := by
    rw [det_conjTranspose]
    exact hh.star
  unfold majorantMatrix
  have e1 : (z * h)ᴴ * Sfm ℂ * (z * h) = hᴴ * (zᴴ * Sfm ℂ * z) * h := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_mul]
  congr 2
  obtain ⟨Bi, hBi⟩ : ∃ Bi, Bi = (zᴴ * Sfm ℂ * z)⁻¹ := ⟨_, rfl⟩
  rw [← hBi]
  calc Sfm ℂ * (z * h) * (h⁻¹ * (Bi * hᴴ⁻¹)) * (hᴴ * zᴴ) * Sfm ℂ
      = Sfm ℂ * z * (h * h⁻¹) * Bi * (hᴴ⁻¹ * hᴴ) * zᴴ * Sfm ℂ := by
        simp only [Matrix.mul_assoc]
    _ = Sfm ℂ * z * Bi * zᴴ * Sfm ℂ := by
        rw [mul_nonsing_inv _ hh, nonsing_inv_mul _ hh']
        simp

theorem majorantNormSq_mul_of_isUnit (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (h : RankSquareMatrix) (hh : IsUnit h.det) (v : BlockIndex₅ → ℂ) :
    majorantNormSq (z * h) v = majorantNormSq z v := by
  unfold majorantNormSq
  rw [majorantMatrix_mul_of_isUnit z h hh]

theorem majorantNormSq_eq_re_sub (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (v : BlockIndex₅ → ℂ) :
    majorantNormSq z v = (star v ⬝ᵥ (Sfm ℂ *ᵥ v)).re
      - 2 * (star (zᴴ *ᵥ (Sfm ℂ *ᵥ v)) ⬝ᵥ ((zᴴ * Sfm ℂ * z)⁻¹ *ᵥ (zᴴ *ᵥ (Sfm ℂ *ᵥ v)))).re := by
  obtain ⟨Bi, hBi⟩ : ∃ Bi, Bi = (zᴴ * Sfm ℂ * z)⁻¹ := ⟨_, rfl⟩
  rw [← hBi]
  unfold majorantNormSq majorantMatrix
  rw [← hBi, sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, dotProduct_smul]
  have e : star v ⬝ᵥ ((Sfm ℂ * z * Bi * zᴴ * Sfm ℂ) *ᵥ v)
      = star (zᴴ *ᵥ (Sfm ℂ *ᵥ v)) ⬝ᵥ (Bi *ᵥ (zᴴ *ᵥ (Sfm ℂ *ᵥ v))) := by
    rw [star_mulVec, star_mulVec, conjTranspose_conjTranspose, hermitian_splitForm_conjTranspose_eq_self, ← dotProduct_mulVec,
      dotProduct_mulVec]
    simp only [dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]
  rw [e]
  simp
end UnitaryCusps.DiscMajorantBound
end
end
section
set_option linter.unusedSectionVars false
open Matrix
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps.DiscMajorantBound
variable [IwahoriModel.Rank]

def frm (ζ : RankSquareMatrix) : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ := fromRows ζ 1
def negTwiceRealPart (ζ : RankSquareMatrix) : RankSquareMatrix := -(ζ + ζᴴ)

theorem hermitian_negTwiceRealPart_conjTranspose (ζ : RankSquareMatrix) : (negTwiceRealPart ζ)ᴴ = negTwiceRealPart ζ := by
  simp only [negTwiceRealPart, conjTranspose_neg, conjTranspose_add, conjTranspose_conjTranspose]
  rw [add_comm]

theorem splitForm_mulVec (v : BlockIndex₅ → ℂ) : Sfm ℂ *ᵥ v = Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl) := by
  have := fromBlocks_mulVec (0 : RankSquareMatrix) (1 : RankSquareMatrix) (1 : RankSquareMatrix) (0 : RankSquareMatrix) v
  simpa [Sfm] using this

theorem w_eq (ζ : RankSquareMatrix) (v : BlockIndex₅ → ℂ) :
    (frm ζ)ᴴ *ᵥ (Sfm ℂ *ᵥ v) = (v ∘ Sum.inl) + ζᴴ *ᵥ (v ∘ Sum.inr) := by
  rw [splitForm_mulVec, frm, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mulVec]
  simp [add_comm]

theorem frm_mulVec (ζ : RankSquareMatrix) (x : RankVector) : frm ζ *ᵥ x = Sum.elim (ζ *ᵥ x) x := by
  simp [frm, fromRows_mulVec]

theorem b_eq (ζ : RankSquareMatrix) : (frm ζ)ᴴ * Sfm ℂ * frm ζ = -negTwiceRealPart ζ := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have := w_eq ζ (frm ζ *ᵥ Pi.single j 1)
  rw [← mulVec_mulVec, ← mulVec_mulVec, this, frm_mulVec]
  simp [negTwiceRealPart, add_comm]
  ext i
  rfl

theorem s_eq (v : BlockIndex₅ → ℂ) :
    (star v ⬝ᵥ (Sfm ℂ *ᵥ v)).re = 2 * rd (v ∘ Sum.inl) (v ∘ Sum.inr) := by
  rw [splitForm_mulVec]
  simp only [rd, dotProduct, Fintype.sum_sum_type, Complex.add_re, Complex.re_sum, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, Function.comp_apply]
  have e : ∀ i, (star (v (Sum.inr i)) * v (Sum.inl i)).re = (star (v (Sum.inl i)) * v (Sum.inr i)).re := fun i => by
    simp
    ring
  simp only [e]
  ring

theorem exP (ζ : RankSquareMatrix) (hA : (negTwiceRealPart ζ).PosDef) (v : BlockIndex₅ → ℂ) :
    ∃ p : RankVector, negTwiceRealPart ζ *ᵥ p = (v ∘ Sum.inl) + ζᴴ *ᵥ (v ∘ Sum.inr) ∧
      majorantNormSq (frm ζ) v = 2 * rd (v ∘ Sum.inl) (v ∘ Sum.inr) + 2 * qf (negTwiceRealPart ζ) p := by
  have hu : IsUnit (negTwiceRealPart ζ).det := (Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit
  obtain ⟨w, hw⟩ : ∃ w, w = (v ∘ Sum.inl) + ζᴴ *ᵥ (v ∘ Sum.inr) := ⟨_, rfl⟩
  refine ⟨(negTwiceRealPart ζ)⁻¹ *ᵥ w, ?_, ?_⟩
  · rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, hw]
  · have hinv : (-negTwiceRealPart ζ)⁻¹ = -(negTwiceRealPart ζ)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [neg_mul_neg, mul_nonsing_inv _ hu]
    have hqf : qf (negTwiceRealPart ζ) ((negTwiceRealPart ζ)⁻¹ *ᵥ w) = rd ((negTwiceRealPart ζ)⁻¹ *ᵥ w) w := by
      unfold qf
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    rw [majorantNormSq_eq_re_sub, s_eq, b_eq, w_eq, ← hw, hqf, hinv, realDot_comm ((negTwiceRealPart ζ)⁻¹ *ᵥ w) w]
    rw [neg_mulVec, dotProduct_neg, Complex.neg_re]
    simp only [rd]
    ring

theorem quadForm_add_of_hermitian (A : RankSquareMatrix) (hA : Aᴴ = A) (b p : RankVector) :
    qf A (b + p) = qf A b + qf A p + 2 * rd p (A *ᵥ b) := by
  have h := realDot_conjTranspose_mulVec A b p
  rw [hA] at h
  unfold qf
  rw [mulVec_add, realDot_add_left, realDot_add_right, realDot_add_right, ← h, realDot_comm (A *ᵥ b) p]
  ring

theorem majorantNormSq_eq_sum_squares (ζ : RankSquareMatrix) (v : BlockIndex₅ → ℂ) (p : RankVector)
    (hp : negTwiceRealPart ζ *ᵥ p = (v ∘ Sum.inl) + ζᴴ *ᵥ (v ∘ Sum.inr))
    (hm : majorantNormSq (frm ζ) v = 2 * rd (v ∘ Sum.inl) (v ∘ Sum.inr) + 2 * qf (negTwiceRealPart ζ) p) :
    majorantNormSq (frm ζ) v = qf (negTwiceRealPart ζ) ((v ∘ Sum.inr) + p) + qf (negTwiceRealPart ζ) p := by
  obtain ⟨a, ha⟩ : ∃ a, a = v ∘ Sum.inl := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = v ∘ Sum.inr := ⟨_, rfl⟩
  rw [← ha] at hp hm
  rw [← hb] at hp hm ⊢
  have hae : a = negTwiceRealPart ζ *ᵥ p + -(ζᴴ *ᵥ b) := by rw [hp]; abel
  have h1 : rd a b = rd (negTwiceRealPart ζ *ᵥ p) b - rd b (ζ *ᵥ b) := by
    rw [hae, realDot_add_left]
    have : rd (-(ζᴴ *ᵥ b)) b = -rd (ζᴴ *ᵥ b) b := by
      rw [realDot_comm, realDot_neg_right, realDot_comm]
    rw [this, realDot_conjTranspose_mulVec]
    ring
  have h2 : qf (negTwiceRealPart ζ) b = -2 * rd b (ζ *ᵥ b) := by
    unfold qf negTwiceRealPart
    rw [neg_mulVec, add_mulVec, realDot_neg_right, realDot_add_right, realDot_comm b (ζᴴ *ᵥ b), realDot_conjTranspose_mulVec]
    ring
  have h3 : rd (negTwiceRealPart ζ *ᵥ p) b = rd p (negTwiceRealPart ζ *ᵥ b) := by
    have := realDot_conjTranspose_mulVec (negTwiceRealPart ζ) p b
    rwa [hermitian_negTwiceRealPart_conjTranspose] at this
  rw [hm, quadForm_add_of_hermitian _ (hermitian_negTwiceRealPart_conjTranspose ζ), h1, h3, h2]
  ring

theorem majorant_two_sided_bound (ζ : RankSquareMatrix) (L : ℝ) (hL : 1 ≤ L) (hA : (negTwiceRealPart ζ).PosDef) (hz : ∀ i j, ‖ζ i j‖ ≤ L)
    (hq : ∀ x, ‖x‖ ^ 2 ≤ L * qf (negTwiceRealPart ζ) x) (v : BlockIndex₅ → ℂ) :
    majorantNormSq (frm ζ) v ≤ 76 * rr ^ 4 * L ^ 3 * ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ 76 * rr ^ 4 * L ^ 3 * majorantNormSq (frm ζ) v := by
  obtain ⟨p, hp, hm⟩ := exP ζ hA v
  have hs := majorantNormSq_eq_sum_squares ζ v p hp hm
  obtain ⟨a, ha⟩ : ∃ a, a = v ∘ Sum.inl := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = v ∘ Sum.inr := ⟨_, rfl⟩
  rw [← ha] at hp hm
  rw [← hb] at hp hm hs
  have hL0 : 0 < L := by linarith
  have hav : ‖a‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    rw [ha]; exact norm_le_pi_norm v _
  have hbv : ‖b‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    rw [hb]; exact norm_le_pi_norm v _
  have hzh : ∀ i j, ‖ζᴴ i j‖ ≤ L := fun i j => by
    rw [conjTranspose_apply, norm_star]; exact hz j i
  have hAe : ∀ i j, ‖negTwiceRealPart ζ i j‖ ≤ 2 * L := fun i j => by
    have : negTwiceRealPart ζ i j = -(ζ i j + ζᴴ i j) := rfl
    rw [this, norm_neg]
    linarith [norm_add_le (ζ i j) (ζᴴ i j), hz i j, hzh i j]
  have hzb : ‖ζᴴ *ᵥ b‖ ≤ rr * L * ‖b‖ := mv_le hzh b
  have hAp : ‖negTwiceRealPart ζ *ᵥ p‖ ≤ rr * (2 * L) * ‖p‖ := mv_le hAe p
  have hp1 := hq p
  have hR := one_le_rank_real
  have hR0 : 0 < rr := by linarith
  have hRL : 1 ≤ rr * L := one_le_mul_of_one_le_of_one_le hR hL
  obtain ⟨X, hX⟩ : ∃ X, X = rr ^ 4 * L ^ 3 := ⟨_, rfl⟩
  have hXR : rr ≤ X := by
    have h1 : rr ≤ rr ^ 4 := le_self_pow₀ hR (by norm_num)
    have h2 : 1 ≤ L ^ 3 := one_le_pow₀ hL
    rw [hX]
    nlinarith [pow_pos hR0 4]
  have hXL : L ≤ X := by
    have h1 : 1 ≤ rr ^ 4 := one_le_pow₀ hR
    have h2 : L ≤ L ^ 3 := le_self_pow₀ hL (by norm_num)
    rw [hX]
    nlinarith [pow_pos hL0 3]
  have hn := norm_nonneg v
  rw [show 76 * rr ^ 4 * L ^ 3 = 76 * X by rw [hX]; ring]
  constructor
  · obtain ⟨w, hw⟩ : ∃ w, w = a + ζᴴ *ᵥ b := ⟨_, rfl⟩
    have hqp : qf (negTwiceRealPart ζ) p = rd p w := by unfold qf; rw [hp, hw]
    have hr := (abs_le.1 (abs_realDot_le p w)).2
    rw [← hqp] at hr
    have hpw : ‖p‖ ≤ rr * L * ‖w‖ := by
      by_contra h
      push Not at h
      have h0 : 0 < ‖p‖ := lt_of_le_of_lt (by positivity) h
      have h1 : ‖p‖ * ‖p‖ ≤ (rr * L * ‖w‖) * ‖p‖ := by
        calc ‖p‖ * ‖p‖ = ‖p‖ ^ 2 := by ring
          _ ≤ L * qf (negTwiceRealPart ζ) p := hp1
          _ ≤ L * (rr * ‖p‖ * ‖w‖) := by gcongr
          _ = _ := by ring
      linarith [mul_lt_mul_of_pos_right h h0]
    have hwv : ‖w‖ ≤ 2 * (rr * L) * ‖v‖ := by
      have h1 : ‖w‖ ≤ ‖a‖ + ‖ζᴴ *ᵥ b‖ := hw ▸ norm_add_le _ _
      have h2 : rr * L * ‖b‖ ≤ rr * L * ‖v‖ := by gcongr
      nlinarith
    have hw0 := norm_nonneg w
    have hq2 : qf (negTwiceRealPart ζ) p ≤ 4 * X * ‖v‖ ^ 2 := by
      have h2 : rr * ‖p‖ * ‖w‖ ≤ rr * (rr * L * ‖w‖) * ‖w‖ := by gcongr
      have h3 : ‖w‖ ^ 2 ≤ (2 * (rr * L) * ‖v‖) ^ 2 := pow_le_pow_left₀ hw0 hwv 2
      have h4 : rr ^ 2 * L * ‖w‖ ^ 2 ≤ rr ^ 2 * L * (2 * (rr * L) * ‖v‖) ^ 2 := by gcongr
      rw [hX]
      nlinarith
    have hab := (abs_le.1 (abs_realDot_le a b)).2
    have hab2 : rr * ‖a‖ * ‖b‖ ≤ rr * ‖v‖ * ‖v‖ := by gcongr
    have h5 : rr * ‖v‖ ^ 2 ≤ X * ‖v‖ ^ 2 := by gcongr
    rw [hm]
    nlinarith
  · obtain ⟨q₁, hq₁⟩ : ∃ q₁, q₁ = qf (negTwiceRealPart ζ) (b + p) := ⟨_, rfl⟩
    obtain ⟨q₂, hq₂⟩ : ∃ q₂, q₂ = qf (negTwiceRealPart ζ) p := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = majorantNormSq (frm ζ) v := ⟨_, rfl⟩
    rw [← hq₁, ← hq₂, ← hM] at hs
    rw [← hM]
    have hb1 := hq (b + p)
    rw [← hq₁] at hb1
    rw [← hq₂] at hp1
    have hq1n : 0 ≤ q₁ := (mul_nonneg_iff_of_pos_left hL0).1 ((sq_nonneg _).trans hb1)
    have hq2n : 0 ≤ q₂ := (mul_nonneg_iff_of_pos_left hL0).1 ((sq_nonneg _).trans hp1)
    have hM0 : 0 ≤ M := by linarith
    have hbb : ‖b‖ ≤ ‖b + p‖ + ‖p‖ := by
      have e : b = (b + p) - p := by abel
      calc ‖b‖ = ‖(b + p) - p‖ := by rw [← e]
        _ ≤ _ := norm_sub_le _ _
    have hb2 : ‖b‖ ^ 2 ≤ 2 * L * M := by
      have h1 : ‖b‖ ^ 2 ≤ (‖b + p‖ + ‖p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbb 2
      nlinarith [sq_nonneg (‖b + p‖ - ‖p‖)]
    have hp2 : ‖p‖ ^ 2 ≤ L * M := by nlinarith
    have haa : ‖a‖ ≤ rr * (2 * L) * ‖p‖ + rr * L * ‖b‖ := by
      have e : a = negTwiceRealPart ζ *ᵥ p - ζᴴ *ᵥ b := by rw [hp]; abel
      calc ‖a‖ = ‖negTwiceRealPart ζ *ᵥ p - ζᴴ *ᵥ b‖ := by rw [← e]
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have ha2 : ‖a‖ ^ 2 ≤ 12 * rr ^ 2 * L ^ 3 * M := by
      have h1 : ‖a‖ ^ 2 ≤ (rr * (2 * L) * ‖p‖ + rr * L * ‖b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) haa 2
      have h2 : (rr * (2 * L) * ‖p‖ + rr * L * ‖b‖) ^ 2
          ≤ (rr * L) ^ 2 * (8 * ‖p‖ ^ 2 + 2 * ‖b‖ ^ 2) := by
        nlinarith [sq_nonneg (rr * L * (2 * ‖p‖ - ‖b‖))]
      have h3 : (rr * L) ^ 2 * (8 * ‖p‖ ^ 2 + 2 * ‖b‖ ^ 2)
          ≤ (rr * L) ^ 2 * (8 * (L * M) + 2 * (2 * L * M)) := by
        gcongr
      have h4 : (rr * L) ^ 2 * (8 * (L * M) + 2 * (2 * L * M)) = 12 * rr ^ 2 * L ^ 3 * M := by ring
      linarith
    have hXM : 0 ≤ X * M := mul_nonneg (hR0.le.trans hXR) hM0
    have hb3 : ‖b‖ ^ 2 ≤ 76 * X * M := by
      have h1 : L * M ≤ X * M := by gcongr
      linarith
    have ha3 : ‖a‖ ^ 2 ≤ 76 * X * M := by
      have h1 : rr ^ 2 ≤ rr ^ 4 := pow_le_pow_right₀ hR (by norm_num)
      have h2 : rr ^ 2 * (L ^ 3 * M) ≤ rr ^ 4 * (L ^ 3 * M) := by gcongr
      have h3 : 0 ≤ rr ^ 4 * (L ^ 3 * M) := mul_nonneg (pow_pos hR0 4).le (mul_nonneg (pow_pos hL0 3).le hM0)
      rw [hX]
      linarith
    have hv : ‖v‖ ≤ max ‖a‖ ‖b‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
      rintro (i | i)
      · have : ‖v (Sum.inl i)‖ ≤ ‖a‖ := by
          have e : a i = v (Sum.inl i) := by rw [ha]; rfl
          rw [← e]
          exact norm_le_pi_norm a i
        exact this.trans (le_max_left _ _)
      · have : ‖v (Sum.inr i)‖ ≤ ‖b‖ := by
          have e : b i = v (Sum.inr i) := by rw [hb]; rfl
          rw [← e]
          exact norm_le_pi_norm b i
        exact this.trans (le_max_right _ _)
    rcases le_total ‖a‖ ‖b‖ with h | h
    · rw [max_eq_right h] at hv
      exact (pow_le_pow_left₀ hn hv 2).trans hb3
    · rw [max_eq_left h] at hv
      exact (pow_le_pow_left₀ hn hv 2).trans ha3
end UnitaryCusps.DiscMajorantBound
end
end
section
set_option linter.unusedSectionVars false
open Matrix
open scoped ComplexOrder
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps.DiscMajorantBound
variable [IwahoriModel.Rank]

theorem quadForm_real_smul (A : RankSquareMatrix) (t : ℝ) (x : RankVector) : qf A ((t : ℂ) • x) = t ^ 2 * qf A x := by
  simp only [qf, rd, mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct]
  simp
  ring

theorem posLow (A : RankSquareMatrix) (hA : A.PosDef) : ∃ K : ℝ, 0 < K ∧ ∀ x, ‖x‖ ^ 2 ≤ K * qf A x := by
  have hc : Continuous fun x : RankVector => qf A x := by
    simp only [qf, rd, dotProduct, mulVec]
    simp only [Pi.star_apply]
    fun_prop
  have hS : IsCompact (Metric.sphere (0 : RankVector) 1) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : RankVector) 1).Nonempty := by
    have : Nonempty (Fin IwahoriModel.Rank.r) := ⟨⟨0, IwahoriModel.Rank.pos⟩⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : RankVector)
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    exact ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, by simp [norm_smul, hn.ne']⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne hc.continuousOn
  have hx₀n : ‖x₀‖ = 1 := by simpa using hx₀
  have hx₀0 : x₀ ≠ 0 := fun h => by simp [h] at hx₀n
  have hm : 0 < qf A x₀ := hA.re_dotProduct_pos hx₀0
  refine ⟨(qf A x₀)⁻¹, inv_pos.2 hm, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, qf, rd]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ Metric.sphere (0 : RankVector) 1 := by
    simp [norm_smul, hn.ne']
  have h2 := hmin h1
  simp only [Set.mem_ofPred_eq, quadForm_real_smul] at h2
  rw [← div_eq_inv_mul, le_div_iff₀ hm]
  rw [inv_pow] at h2
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h2
  linarith

def hq (ζ : RankSquareMatrix) (x : RankVector) : ℂ := star x ⬝ᵥ (ζ *ᵥ x)

def eB (i : Fin IwahoriModel.Rank.r) : RankVector := Pi.single i 1

def sQ (ζ : RankSquareMatrix) (i j : Fin IwahoriModel.Rank.r) : ℝ :=
  ‖hq ζ (eB i)‖ + ‖hq ζ (eB j)‖ + ‖hq ζ (eB i + eB j)‖ + ‖hq ζ (eB i + Complex.I • eB j)‖

theorem star_eB_dotProduct_mulVec_eB (ζ : RankSquareMatrix) (i j : Fin IwahoriModel.Rank.r) : star (eB i) ⬝ᵥ (ζ *ᵥ eB j) = ζ i j := by
  have e : star (eB i) = eB i := by
    ext k
    by_cases h : k = i
    · subst h; simp [eB]
    · simp [eB, h]
  rw [e]
  simp [eB]

theorem sesquilinearDiag_add (ζ : RankSquareMatrix) (x y : RankVector) :
    hq ζ (x + y) = hq ζ x + hq ζ y + star x ⬝ᵥ (ζ *ᵥ y) + star y ⬝ᵥ (ζ *ᵥ x) := by
  simp only [hq, mulVec_add, star_add, dotProduct_add, add_dotProduct]
  ring

theorem norm_polarisation_le (q₁ q₂ q₃ q₄ t : ℂ) (ht : ‖t‖ = 1) :
    ‖q₃ - q₁ - q₂ - t * (q₄ - q₁ - q₂)‖ ≤ 2 * (‖q₁‖ + ‖q₂‖ + ‖q₃‖ + ‖q₄‖) := by
  have h1 := norm_sub_le (q₃ - q₁ - q₂) (t * (q₄ - q₁ - q₂))
  have h2 := norm_sub_le (q₃ - q₁) q₂
  have h3 := norm_sub_le q₃ q₁
  have h4 := norm_sub_le (q₄ - q₁) q₂
  have h5 := norm_sub_le q₄ q₁
  rw [norm_mul, ht, one_mul] at h1
  linarith [norm_nonneg q₁, norm_nonneg q₂, norm_nonneg q₃, norm_nonneg q₄]

theorem polar (ζ : RankSquareMatrix) (i j : Fin IwahoriModel.Rank.r) : ‖ζ i j‖ ≤ sQ ζ i j := by
  have e1 : hq ζ (eB i) = ζ i i := star_eB_dotProduct_mulVec_eB ζ i i
  have e2 : hq ζ (eB j) = ζ j j := star_eB_dotProduct_mulVec_eB ζ j j
  have e3 : hq ζ (eB i + eB j) = ζ i i + ζ j j + ζ i j + ζ j i := by
    rw [sesquilinearDiag_add, e1, e2, star_eB_dotProduct_mulVec_eB, star_eB_dotProduct_mulVec_eB]
  have e4 : hq ζ (eB i + Complex.I • eB j) = ζ i i + ζ j j + Complex.I * ζ i j - Complex.I * ζ j i := by
    have h1 : hq ζ (Complex.I • eB j) = ζ j j := by
      simp only [hq, mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have := star_eB_dotProduct_mulVec_eB ζ j j
      rw [this]
      simp only [Complex.star_def, Complex.conj_I]
      linear_combination (-ζ j j) * Complex.I_sq
    have h2 : star (eB i) ⬝ᵥ (ζ *ᵥ (Complex.I • eB j)) = Complex.I * ζ i j := by
      rw [mulVec_smul, dotProduct_smul, star_eB_dotProduct_mulVec_eB, smul_eq_mul]
    have h3 : star (Complex.I • eB j) ⬝ᵥ (ζ *ᵥ eB i) = -Complex.I * ζ j i := by
      rw [star_smul, smul_dotProduct, star_eB_dotProduct_mulVec_eB, smul_eq_mul]
      simp
    rw [sesquilinearDiag_add, e1, h1, h2, h3]
    ring
  have t1 := norm_polarisation_le (hq ζ (eB i)) (hq ζ (eB j)) (hq ζ (eB i + eB j)) (hq ζ (eB i + Complex.I • eB j))
    Complex.I (by simp)
  have f1 : hq ζ (eB i + eB j) - hq ζ (eB i) - hq ζ (eB j)
      - Complex.I * (hq ζ (eB i + Complex.I • eB j) - hq ζ (eB i) - hq ζ (eB j)) = 2 * ζ i j := by
    rw [e1, e2, e3, e4]
    linear_combination (ζ j i - ζ i j) * Complex.I_sq
  rw [f1, norm_mul] at t1
  simp only [Complex.norm_ofNat] at t1
  unfold sQ
  linarith

theorem quadForm_negTwiceRealPart (ζ : RankSquareMatrix) (x : RankVector) : qf (negTwiceRealPart ζ) x = -2 * (hq ζ x).re := by
  have e : rd x (ζ *ᵥ x) = (hq ζ x).re := rfl
  unfold qf negTwiceRealPart
  rw [neg_mulVec, add_mulVec, realDot_neg_right, realDot_add_right, realDot_comm x (ζᴴ *ᵥ x), realDot_conjTranspose_mulVec, e]
  ring

theorem det_unit (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    IsUnit z.toRows₂.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hzx : z *ᵥ x = Sum.elim (z.toRows₁ *ᵥ x) 0 := by
    conv_lhs => rw [← fromRows_toRows z]
    rw [fromRows_mulVec, hx]
  have key : star x ⬝ᵥ ((-(zᴴ * Sfm ℂ * z)) *ᵥ x) = 0 := by
    rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_neg, dotProduct_mulVec,
      ← star_mulVec, hzx, splitForm_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  exact (hz.dotProduct_mulVec_pos hx0).ne' key

def frameNormalForm₂ (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : RankSquareMatrix := z.toRows₁ * z.toRows₂⁻¹

theorem frm_dec (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (h : IsUnit z.toRows₂.det) :
    frm (frameNormalForm₂ z) * z.toRows₂ = z := by
  unfold frm frameNormalForm₂
  rw [fromRows_mul, Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.mul_one, Matrix.one_mul,
    fromRows_toRows]

theorem negTwiceRealPart_frameNormalForm_posDef (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    (negTwiceRealPart (frameNormalForm₂ z)).PosDef := by
  have hu := det_unit z hz
  obtain ⟨h, hh⟩ : ∃ h, h = z.toRows₂ := ⟨_, rfl⟩
  rw [← hh] at hu
  have hd : frm (frameNormalForm₂ z) * h = z := hh ▸ frm_dec z (hh ▸ hu)
  have e : -(zᴴ * Sfm ℂ * z) = hᴴ * negTwiceRealPart (frameNormalForm₂ z) * h := by
    conv_lhs => rw [← hd]
    have := b_eq (frameNormalForm₂ z)
    rw [conjTranspose_mul]
    calc _ = -(hᴴ * ((frm (frameNormalForm₂ z))ᴴ * Sfm ℂ * frm (frameNormalForm₂ z)) * h) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [this]; simp
  rw [e] at hz
  have hinj : Function.Injective (h⁻¹).mulVec := by
    apply Matrix.mulVec_injective_of_isUnit
    exact (Matrix.isUnit_nonsing_inv_iff).2 ((Matrix.isUnit_iff_isUnit_det _).2 hu)
  have := hz.conjTranspose_mul_mul_same hinj
  have hc : (h⁻¹)ᴴ * hᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv _ hu]
    simp
  have e2 : (h⁻¹)ᴴ * (hᴴ * negTwiceRealPart (frameNormalForm₂ z) * h) * h⁻¹ = negTwiceRealPart (frameNormalForm₂ z) := by
    calc _ = ((h⁻¹)ᴴ * hᴴ) * negTwiceRealPart (frameNormalForm₂ z) * (h * h⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc, mul_nonsing_inv _ hu]; simp
  rwa [e2] at this
end UnitaryCusps.DiscMajorantBound
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace FrameStability

def hermitianDet (Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : ℝ := Q.det.re

theorem det_herm {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hQ : Q.IsHermitian) : Q.det = (hermitianDet Q : ℂ) := by
  have h : star Q.det = Q.det := by rw [← det_conjTranspose, hQ.eq]
  exact (Complex.conj_eq_iff_re.mp h).symm

theorem det_pos' {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hQ : Q.PosDef) : 0 < hermitianDet Q := by
  exact (Complex.lt_def.mp hQ.det_pos).1

theorem quad_smul (c : ℝ) (M : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (x : Fin IwahoriModel.Rank.r → ℂ) :
    matrixQuadForm ((c : ℂ) • M) x = c * matrixQuadForm M x := by
  unfold matrixQuadForm
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem inv_quad {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hQ : Q.PosDef) (x : Fin IwahoriModel.Rank.r → ℂ) :
    matrixQuadForm Q⁻¹ x * hermitianDet Q = matrixQuadForm Q.adjugate x := by
  have e : Q.adjugate = (hermitianDet Q : ℂ) • Q⁻¹ := by
    have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
    rw [Matrix.inv_def, ← det_herm hQ.1, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hu.ne_zero, one_smul]
  rw [e, quad_smul, mul_comm]

theorem re_star_dot (u a : Fin IwahoriModel.Rank.r → ℂ) : (star u ⬝ᵥ a).re = (star a ⬝ᵥ u).re := by
  rw [star_dotProduct, Complex.star_def, Complex.conj_re]

theorem quad_inv {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hQ : Q.PosDef) (a : Fin IwahoriModel.Rank.r → ℂ) :
    matrixQuadForm Q (Q⁻¹ *ᵥ a) = matrixQuadForm Q⁻¹ a := by
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  unfold matrixQuadForm
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec, re_star_dot]

theorem quad_cs {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hQ : Q.PosDef) (x a : Fin IwahoriModel.Rank.r → ℂ) :
    ‖star x ⬝ᵥ a‖ ^ 2 ≤ matrixQuadForm Q x * matrixQuadForm Q⁻¹ a := by
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have hH : Qᴴ = Q := hQ.1.eq
  set u := Q⁻¹ *ᵥ a with hud
  have hQu : Q *ᵥ u = a := by rw [hud, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  set C := star x ⬝ᵥ a with hC
  set B := matrixQuadForm Q⁻¹ a with hB
  have hB0 : 0 ≤ B := quad_nonneg hQ.inv a
  have hBu : matrixQuadForm Q u = B := quad_inv hQ a
  rcases hB0.eq_or_lt with h0 | hpos
  · have hu0 : u = 0 := by
      by_contra hne
      have : 0 < (star u ⬝ᵥ Q *ᵥ u).re := hQ.re_dotProduct_pos hne
      have e : (star u ⬝ᵥ Q *ᵥ u).re = B := hBu
      linarith
    have ha : a = 0 := by rw [← hQu, hu0, mulVec_zero]
    simp [hC, ha, ← h0]
  have f1 : star u ⬝ᵥ (Q *ᵥ x) = star C := by
    have f0 : star u ᵥ* Q = star a := by conv_rhs => rw [← hQu, star_mulVec, hH]
    rw [hC, ← star_dotProduct, dotProduct_mulVec, f0]
  have f2 : (star u ⬝ᵥ a).re = B := by rw [← hBu]; unfold matrixQuadForm; rw [hQu]
  have key := quad_nonneg hQ ((B : ℂ) • x - star C • u)
  set n : ℝ := ‖C‖ ^ 2 with hn
  have hCC : star C * C = (n : ℂ) := by
    rw [hn, Complex.star_def, Complex.conj_mul']; norm_cast
  set A := star x ⬝ᵥ (Q *ᵥ x) with hA
  set D := star u ⬝ᵥ a with hD
  have e : star ((B : ℂ) • x - star C • u) ⬝ᵥ (Q *ᵥ ((B : ℂ) • x - star C • u)) =
      ((B ^ 2 : ℝ) : ℂ) * A - ((2 * B * n : ℝ) : ℂ) + (n : ℂ) * D := by
    have hb : star (B : ℂ) = B := Complex.conj_ofReal B
    simp only [mulVec_sub, mulVec_smul, star_sub, star_smul, dotProduct_sub, sub_dotProduct, smul_dotProduct,
      dotProduct_smul, hQu, f1, smul_eq_mul, star_star, hb, ← hC, ← hA, ← hD]
    push_cast
    linear_combination (-(2 * (B : ℂ)) + D) * hCC
  have e2 : matrixQuadForm Q ((B : ℂ) • x - star C • u) = B ^ 2 * matrixQuadForm Q x - 2 * B * n + n * B := by
    unfold matrixQuadForm
    rw [e, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.re_ofReal_mul, f2]
  rw [e2] at key
  have : 0 ≤ B * (matrixQuadForm Q x * B - n) := by nlinarith
  have := nonneg_of_mul_nonneg_right this hpos
  linarith

theorem inv_low {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hQ : Q.PosDef) (a : Fin IwahoriModel.Rank.r → ℂ) (i : Fin IwahoriModel.Rank.r) :
    ‖a i‖ ^ 2 ≤ (Q i i).re * matrixQuadForm Q⁻¹ a := by
  have h := quad_cs hQ (Pi.single i 1) a
  have e1 : star (Pi.single i 1 : Fin IwahoriModel.Rank.r → ℂ) ⬝ᵥ a = a i := by simp
  have e2 : matrixQuadForm Q (Pi.single i 1) = (Q i i).re := by simp [matrixQuadForm]
  rwa [e1, e2] at h

def truncateCoords (c : Fin IwahoriModel.Rank.r) (u : Fin IwahoriModel.Rank.r → ℂ) : Fin IwahoriModel.Rank.r → ℂ := fun i => if i ≤ c then u i else 0

theorem quad_proj (c : Fin IwahoriModel.Rank.r) (u : Fin IwahoriModel.Rank.r → ℂ) : matrixQuadForm (initialProjector c) u = euclideanNormSq (truncateCoords c u) := by
  simp only [matrixQuadForm, initialProjector, mulVec_diagonal, euclideanNormSq, truncateCoords, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [one_mul, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  · simp

theorem inv_le {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hQ : Q.PosDef) {R : ℝ} (hR : 0 < R) {c : Fin IwahoriModel.Rank.r}
    (h : (Q - (R : ℂ) • initialProjector c).PosDef) (a : Fin IwahoriModel.Rank.r → ℂ) (ha : ∀ i, ¬ i ≤ c → a i = 0) :
    R * matrixQuadForm Q⁻¹ a ≤ euclideanNormSq a := by
  set u := Q⁻¹ *ᵥ a with hud
  set B := matrixQuadForm Q⁻¹ a with hB
  have hB0 : 0 ≤ B := quad_nonneg hQ.inv a
  have hBu : matrixQuadForm Q u = B := quad_inv hQ a
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have hQu : Q *ᵥ u = a := by rw [hud, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  have h1 : R * euclideanNormSq (truncateCoords c u) ≤ B := by
    have := quad_nonneg h u
    rw [quad_sub, quad_smul, quad_proj, hBu] at this
    linarith
  have h2 : star (truncateCoords c u) ⬝ᵥ a = star u ⬝ᵥ a := by
    simp only [dotProduct, Pi.star_apply, truncateCoords]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · simp [ha i hi]
  have h3 : B ≤ ‖star (truncateCoords c u) ⬝ᵥ a‖ := by
    rw [h2]
    have e : (star u ⬝ᵥ a).re = B := by rw [← hBu]; unfold matrixQuadForm; rw [hQu]
    rw [← e]
    exact Complex.re_le_norm _
  have h4 := quad_cs PosDef.one (truncateCoords c u) a
  rw [inv_one, quad_one, quad_one] at h4
  have hn := euclideanNormSq_nonneg a
  have h5 : B ^ 2 ≤ euclideanNormSq (truncateCoords c u) * euclideanNormSq a := (pow_le_pow_left₀ hB0 h3 2).trans h4
  rcases hB0.eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using hn
  · have h6 : R * B ^ 2 ≤ B * euclideanNormSq a := by
      calc R * B ^ 2 ≤ R * (euclideanNormSq (truncateCoords c u) * euclideanNormSq a) := by gcongr
        _ = (R * euclideanNormSq (truncateCoords c u)) * euclideanNormSq a := by ring
        _ ≤ B * euclideanNormSq a := by gcongr
    have : B * (R * B) ≤ B * euclideanNormSq a := by nlinarith
    exact le_of_mul_le_mul_left this hpos

theorem diag_re (A : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (i : Fin IwahoriModel.Rank.r) : ((-(A + Aᴴ)) i i).re = -2 * (A i i).re := by
  simp [conjTranspose_apply]; ring

theorem off_norm (A : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (i j : Fin IwahoriModel.Rank.r) : ‖(-(A + Aᴴ)) i j‖ ≤ ‖A i j‖ + ‖A j i‖ := by
  simp only [Matrix.neg_apply, Matrix.add_apply, conjTranspose_apply, norm_neg]
  exact (norm_add_le _ _).trans (by simp)

end FrameStability
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace FrameStability
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem top_zero {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (hs : IsStandardBoundarySequence ζ δ) (w : InfinitePlace F) (a : Fin IwahoriModel.Rank.r → ℂ)
    (ha : ∀ i, ¬ i ≤ δ.1 → a i = 0) :
    Tendsto (fun m => majorantNormSq (fromRows (ζ m w) (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)) (Sum.elim a 0)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hn : 0 ≤ euclideanNormSq a := euclideanNormSq_nonneg a
  have hR : 0 < 2 * (euclideanNormSq a + 1) / ε := by positivity
  filter_upwards [hs.top w (2 * (euclideanNormSq a + 1) / ε)] with m hm
  have hQ := hs.dom m w
  have hf := quad_nonneg hQ.inv a
  rw [majorantNormSq_elim_zero _ hQ, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have h1 := inv_le hQ hR hm a ha
  set f := matrixQuadForm (-(ζ m w + (ζ m w)ᴴ))⁻¹ a
  have h2 : 2 * (euclideanNormSq a + 1) * f ≤ euclideanNormSq a * ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h1
    exact h1
  by_contra hc
  push Not at hc
  nlinarith

theorem quad_add {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hQ : Q.IsHermitian) (x y : Fin IwahoriModel.Rank.r → ℂ) :
    matrixQuadForm Q (x + y) = matrixQuadForm Q x + matrixQuadForm Q y + 2 * (star x ⬝ᵥ (Q *ᵥ y)).re := by
  have e : (star y ⬝ᵥ (Q *ᵥ x)).re = (star x ⬝ᵥ (Q *ᵥ y)).re := by
    have f0 : star y ᵥ* Q = star (Q *ᵥ y) := by rw [star_mulVec, hQ.eq]
    rw [dotProduct_mulVec, f0, re_star_dot]
  unfold matrixQuadForm
  simp only [mulVec_add, star_add, dotProduct_add, add_dotProduct, Complex.add_re]
  linarith

theorem sum_big (c : Fin IwahoriModel.Rank.r) (f : Fin IwahoriModel.Rank.r → ℂ) (h : ∀ i, i ≤ c → f i = 0) :
    ∑ i, f i = ∑ i : BIx c, f i.1 := by
  refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun i hi => h i ?_) (fun i => rfl)).symm
  by_contra hc
  exact hi ⟨⟨i, not_le.mp hc⟩, rfl⟩

theorem mask_add (c : Fin IwahoriModel.Rank.r) (b : Fin IwahoriModel.Rank.r → ℂ) : truncateCoords c b + (b - truncateCoords c b) = b := by
  simp

theorem euclideanNormSq_split_truncateCoords (c : Fin IwahoriModel.Rank.r) (b : Fin IwahoriModel.Rank.r → ℂ) : euclideanNormSq b = euclideanNormSq (truncateCoords c b) + euclideanNormSq (b - truncateCoords c b) := by
  simp only [euclideanNormSq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ≤ c <;> simp [truncateCoords, hi]

theorem card_sum (x : Fin IwahoriModel.Rank.r → ℂ) : (∑ i, ‖x i‖) ^ 2 ≤ (IwahoriModel.Rank.r : ℝ) * euclideanNormSq x := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖x i‖)
  simpa [euclideanNormSq] using this

theorem cross_le {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} {c : Fin IwahoriModel.Rank.r} {K : ℝ}
    (hoff : ∀ i j, c < j → ‖Q i j‖ ≤ K) (x y : Fin IwahoriModel.Rank.r → ℂ) (hy : ∀ j, j ≤ c → y j = 0) :
    ‖star x ⬝ᵥ (Q *ᵥ y)‖ ≤ K * (∑ i, ‖x i‖) * ∑ j, ‖y j‖ := by
  simp only [dotProduct, mulVec, Pi.star_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, norm_star]
  have : ‖∑ j, Q i j * y j‖ ≤ K * ∑ j, ‖y j‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]
    by_cases hj : j ≤ c
    · simp [hy j hj]
    · exact mul_le_mul_of_nonneg_right (hoff i j (not_le.mp hj)) (norm_nonneg _)
  calc ‖x i‖ * ‖∑ j, Q i j * y j‖ ≤ ‖x i‖ * (K * ∑ j, ‖y j‖) := by gcongr
    _ = K * (‖x i‖ * ∑ j, ‖y j‖) := by ring

theorem quad_split {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hQ : Q.IsHermitian) {c : Fin IwahoriModel.Rank.r} {K μ : ℝ}
    (hμ : 0 < μ) (hoff : ∀ i j, c < j → ‖Q i j‖ ≤ K)
    (hlow : ∀ x, (∀ i, i ≤ c → x i = 0) → μ * euclideanNormSq x ≤ matrixQuadForm Q x)
    (htop : (Q - ((2 * K ^ 2 * (IwahoriModel.Rank.r : ℝ) ^ 2 / μ + μ / 2 : ℝ) : ℂ) • initialProjector c).PosDef) (b : Fin IwahoriModel.Rank.r → ℂ) :
    μ / 2 * euclideanNormSq b ≤ matrixQuadForm Q b := by
  set ρ : ℝ := ((IwahoriModel.Rank.r : ℕ) : ℝ) with hρd
  have hρ : 0 < ρ := by rw [hρd]; exact_mod_cast IwahoriModel.Rank.pos
  set x := truncateCoords c b with hx
  set y := b - x with hy
  have hy0 : ∀ j, j ≤ c → y j = 0 := fun j hj => by simp [hy, hx, truncateCoords, hj]
  have hmm : truncateCoords c x = x := by
    ext i; by_cases hi : i ≤ c <;> simp [hx, truncateCoords, hi]
  have e1 : (2 * K ^ 2 * ρ ^ 2 / μ + μ / 2) * euclideanNormSq x ≤ matrixQuadForm Q x := by
    have := quad_nonneg htop x
    rw [quad_sub, quad_smul, quad_proj, hmm] at this
    linarith
  have e2 := hlow y hy0
  have e3 := cross_le hoff x y hy0
  have e4 := card_sum x
  have e5 := card_sum y
  have hb : matrixQuadForm Q b = matrixQuadForm Q x + matrixQuadForm Q y + 2 * (star x ⬝ᵥ (Q *ᵥ y)).re := by
    conv_lhs => rw [← mask_add c b]
    exact quad_add hQ _ _
  have e6 : -(K * (∑ i, ‖x i‖) * ∑ j, ‖y j‖) ≤ (star x ⬝ᵥ (Q *ᵥ y)).re :=
    (neg_le_neg e3).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  rw [hb, euclideanNormSq_split_truncateCoords c b]
  set s := ∑ i, ‖x i‖
  set t := ∑ j, ‖y j‖
  set n := euclideanNormSq x
  set p := euclideanNormSq y
  have hn : 0 ≤ n := euclideanNormSq_nonneg x
  have h7 : 2 * (K * s * t) ≤ 2 * K ^ 2 * ρ ^ 2 / μ * n + μ / 2 * p := by
    have a1 : 2 * (K * s * t) ≤ 2 * K ^ 2 * ρ / μ * s ^ 2 + μ / (2 * ρ) * t ^ 2 := by
      have e : 2 * K ^ 2 * ρ / μ * s ^ 2 + μ / (2 * ρ) * t ^ 2 - 2 * (K * s * t) =
          (2 * K * ρ * s - μ * t) ^ 2 / (2 * ρ * μ) := by
        field_simp
        ring
      have : 0 ≤ (2 * K * ρ * s - μ * t) ^ 2 / (2 * ρ * μ) := by positivity
      linarith
    have a2 : 2 * K ^ 2 * ρ / μ * s ^ 2 ≤ 2 * K ^ 2 * ρ / μ * (ρ * n) := by gcongr
    have a3 : μ / (2 * ρ) * t ^ 2 ≤ μ / (2 * ρ) * (ρ * p) := by gcongr
    have a4 : 2 * K ^ 2 * ρ / μ * (ρ * n) = 2 * K ^ 2 * ρ ^ 2 / μ * n := by ring
    have a5 : μ / (2 * ρ) * (ρ * p) = μ / 2 * p := by field_simp
    linarith
  nlinarith

theorem block_low {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} {c : Fin IwahoriModel.Rank.r} {μ : ℝ}
    (h : (Q.submatrix (Subtype.val : BIx c → Fin IwahoriModel.Rank.r) Subtype.val - (μ : ℂ) • (1 : Matrix (BIx c) (BIx c) ℂ)).PosDef)
    (x : Fin IwahoriModel.Rank.r → ℂ) (hx : ∀ i, i ≤ c → x i = 0) : μ * euclideanNormSq x ≤ matrixQuadForm Q x := by
  set y : BIx c → ℂ := fun i => x i.1 with hy
  set A := Q.submatrix (Subtype.val : BIx c → Fin IwahoriModel.Rank.r) Subtype.val with hA
  have g0 : 0 ≤ (star y ⬝ᵥ ((A - (μ : ℂ) • (1 : Matrix (BIx c) (BIx c) ℂ)) *ᵥ y)).re := by
    by_cases hne : y = 0
    · simp [hne]
    · exact (show 0 < (star y ⬝ᵥ ((A - (μ : ℂ) • (1 : Matrix (BIx c) (BIx c) ℂ)) *ᵥ y)).re from h.re_dotProduct_pos hne).le
  have g1 : star y ⬝ᵥ (A *ᵥ y) = star x ⬝ᵥ (Q *ᵥ x) := by
    simp only [dotProduct, Pi.star_apply]
    rw [sum_big c (fun i => star (x i) * (Q *ᵥ x) i) (fun i hi => by simp [hx i hi])]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [mulVec, dotProduct]
    rw [sum_big c (fun j => Q i.1 j * x j) (fun j hj => by simp [hx j hj])]
    rfl
  have g2 : (star y ⬝ᵥ y).re = euclideanNormSq x := by
    rw [← quad_one]
    have : star y ⬝ᵥ y = star x ⬝ᵥ x := by
      simp only [dotProduct, Pi.star_apply]
      rw [sum_big c (fun i => star (x i) * x i) (fun i hi => by simp [hx i hi])]
    rw [this]
    simp [matrixQuadForm]
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul, g1, g2] at g0
  unfold matrixQuadForm
  linarith

theorem quad_single (Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (i : Fin IwahoriModel.Rank.r) :
    matrixQuadForm Q (Pi.single i 1) = (Q i i).re := by
  simp [matrixQuadForm]

theorem q1_lim {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (hs : IsStandardBoundarySequence ζ δ) (w : InfinitePlace F) (i : BIx δ.1) :
    Tendsto (fun m => ((-(ζ m w + (ζ m w)ᴴ)) i.1 i.1).re) atTop (𝓝 (-2 * (δ.2 w i i).re)) := by
  simp only [diag_re]
  exact ((Complex.continuous_re.tendsto _).comp (hs.lim w i i)).const_mul _

theorem q0_top {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (hs : IsStandardBoundarySequence ζ δ) (w : InfinitePlace F) {i : Fin IwahoriModel.Rank.r} (hi : i ≤ δ.1) :
    Tendsto (fun m => ((-(ζ m w + (ζ m w)ᴴ)) i i).re) atTop atTop := by
  refine tendsto_atTop.2 fun R => (hs.top w R).mono fun m hm => ?_
  have h1 := quad_nonneg hm (Pi.single i 1)
  have e : (-(ζ m w + (ζ m w)ᴴ) - (R : ℂ) • initialProjector δ.1) i i = (-(ζ m w + (ζ m w)ᴴ)) i i - R := by
    rw [Matrix.sub_apply, Matrix.smul_apply, initialProjector, diagonal_apply_eq, if_pos hi]
    simp
  rw [quad_single, e, Complex.sub_re, Complex.ofReal_re] at h1
  linarith

theorem r_bound {ζ : ℕ → PlacewiseMatrix F} {c : Fin IwahoriModel.Rank.r} {C : ℝ}
    (hC : ∀ m w i j, ‖(ζ m w - (ζ m w)ᴴ) i j‖ ≤ C ∧ (c < i ∨ c < j → ‖ζ m w i j‖ ≤ C))
    (m : ℕ) (w : InfinitePlace F) {i j : Fin IwahoriModel.Rank.r} (h : c < i ∨ c < j) : ‖(-(ζ m w + (ζ m w)ᴴ)) i j‖ ≤ 2 * C := by
  have h1 := (hC m w i j).2 h
  have h2 := (hC m w j i).2 h.symm
  have := off_norm (ζ m w) i j
  linarith

theorem low_q {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (hs : IsStandardBoundarySequence ζ δ) (w : InfinitePlace F) : ∃ κ : ℝ, 0 < κ ∧
    ∀ᶠ m in atTop, ∀ b, κ * euclideanNormSq b ≤ matrixQuadForm (-(ζ m w + (ζ m w)ᴴ)) b := by
  obtain ⟨C, hC⟩ := hs.bdd
  set A : ℕ → Matrix (BIx δ.1) (BIx δ.1) ℂ := fun m =>
    (-(ζ m w + (ζ m w)ᴴ)).submatrix Subtype.val Subtype.val with hA
  have hB : (-(δ.2 w + (δ.2 w)ᴴ)).PosDef := hs.neg w
  have hAH : ∀ m, (A m).IsHermitian := fun m => (hs.dom m w).1.submatrix _
  have hlim : ∀ i j, Tendsto (fun m => A m i j) atTop (𝓝 ((-(δ.2 w + (δ.2 w)ᴴ)) i j)) := by
    intro i j
    have h1 := hs.lim w i j
    have h3 := (Complex.continuous_conj.tendsto _).comp (hs.lim w j i)
    simpa [hA, Function.comp_def, conjTranspose_apply] using (h1.add h3).neg
  obtain ⟨μ, hμ, ev⟩ := ComplexMatrixInequalities.eventually_low hB hAH hlim
  have hoff : ∀ m i j, δ.1 < j → ‖(-(ζ m w + (ζ m w)ᴴ)) i j‖ ≤ 2 * C := fun m i j hj =>
    r_bound hC m w (Or.inr hj)
  refine ⟨μ / 2, half_pos hμ, ?_⟩
  filter_upwards [ev, hs.top w (2 * (2 * C) ^ 2 * ((IwahoriModel.Rank.r : ℕ) : ℝ) ^ 2 / μ + μ / 2)] with m hm ht b
  exact quad_split (hs.dom m w).1 hμ (hoff m) (fun x hx => block_low hm x hx) ht b

theorem low_b {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (hs : IsStandardBoundarySequence ζ δ) (w : InfinitePlace F) : ∃ κ : ℝ, 0 < κ ∧
    ∀ᶠ m in atTop, ∀ a b : Fin IwahoriModel.Rank.r → ℂ,
      κ * euclideanNormSq b ≤ majorantNormSq (fromRows (ζ m w) (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)) (Sum.elim a b) ∧
      (b = 0 → ∀ i, δ.1 < i →
        κ * ‖a i‖ ^ 2 ≤ majorantNormSq (fromRows (ζ m w) (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)) (Sum.elim a b)) := by
  obtain ⟨κ₀, hκ₀, ev⟩ := low_q hs w
  obtain ⟨C, hC⟩ := hs.bdd
  set D := 2 * |C| + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨min (κ₀ / 2) (2 / D), lt_min (by positivity) (by positivity), ?_⟩
  filter_upwards [ev] with m hm a b
  have hP := hs.dom m w
  constructor
  · have h1 := hm b
    have h2 := half_matrixQuadForm_le_majorantNormSq _ hP a b
    have hn := euclideanNormSq_nonneg b
    calc min (κ₀ / 2) (2 / D) * euclideanNormSq b ≤ κ₀ / 2 * euclideanNormSq b := by gcongr; exact min_le_left _ _
      _ ≤ _ := by linarith
  · rintro rfl i hi
    rw [majorantNormSq_elim_zero _ hP]
    have i1 := inv_low hP a i
    have hf := quad_nonneg hP.inv a
    have i2 : ((-(ζ m w + (ζ m w)ᴴ)) i i).re ≤ D := by
      have h3 := (hC m w i i).2 (Or.inl hi)
      have h4 := Complex.re_le_norm ((-(ζ m w + (ζ m w)ᴴ)) i i)
      have h5 := off_norm (ζ m w) i i
      have h6 := le_abs_self C
      linarith
    set f := matrixQuadForm (-(ζ m w + (ζ m w)ᴴ))⁻¹ a
    have i3 : ‖a i‖ ^ 2 ≤ D * f := i1.trans (by gcongr)
    calc min (κ₀ / 2) (2 / D) * ‖a i‖ ^ 2 ≤ 2 / D * (D * f) := by
          gcongr
          exact min_le_right _ _
      _ = 2 * f := by field_simp

end FrameStability
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem eisensteinModerateGrowth_of_summable_of_growth (hC : StabiliserUnitReal.SeriesLocalSummableBound F) (hG : StabiliserUnitReal.PGrowth F) : EisensteinModerateGrowth F :=
  StabiliserUnitReal.eisensteinModerateGrowth_of_integrality stabiliserUnit_integrality hC hG

end UnitaryCusps
end
end
