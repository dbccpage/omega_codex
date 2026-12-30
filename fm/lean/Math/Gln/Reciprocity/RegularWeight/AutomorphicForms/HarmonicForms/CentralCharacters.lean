import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.DifferenceOperator
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.QuotientDatum
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.LevelSubgroup
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL localComponentGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AdelicNormEmbeddingSum
section emb
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem conjugate_coE_ne (i : AutomorphicRepresentationsGL.CP E) : ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) ≠ AutomorphicRepresentationsGL.coE i := fun e =>
  (InfinitePlace.not_isReal_iff_isComplex.2 i.2) (InfinitePlace.isReal_iff.2 e)
theorem infinitePlace_mk_coE₂ (i : AutomorphicRepresentationsGL.CP E) : InfinitePlace.mk (AutomorphicRepresentationsGL.coE i) = i.1 := InfinitePlace.mk_embedding _
theorem sum_emb (f : (E →+* ℂ) → ℝ) : ∑ τ, f τ = ∑ i : AutomorphicRepresentationsGL.CP E, (f (AutomorphicRepresentationsGL.coE i) + f (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) := by
  classical
  let P : AutomorphicRepresentationsGL.CP E × Bool → (E →+* ℂ) := fun p => if p.2 then AutomorphicRepresentationsGL.coE p.1 else ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE p.1)
  have mkP : ∀ p, InfinitePlace.mk (P p) = p.1.1 := fun p => by
    rcases p with ⟨i, b⟩
    cases b
    · simp only [P]; simp [InfinitePlace.mk_conjugate_eq, infinitePlace_mk_coE₂]
    · simp only [P]; simp [infinitePlace_mk_coE₂]
  have hb : Function.Bijective P := by
    refine ⟨fun p q h => ?_, fun τ => ?_⟩
    · have h1 : p.1 = q.1 := Subtype.ext (by rw [← mkP p, ← mkP q, h])
      rcases p with ⟨i, b⟩
      rcases q with ⟨j, c⟩
      obtain rfl : i = j := h1
      cases b <;> cases c
      · rfl
      · exact absurd h (conjugate_coE_ne i)
      · exact absurd h.symm (conjugate_coE_ne i)
      · rfl
    · let i : AutomorphicRepresentationsGL.CP E := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
      have hc : AutomorphicRepresentationsGL.coE i = (InfinitePlace.mk τ).embedding := by simp [AutomorphicRepresentationsGL.coE, i]
      rcases InfinitePlace.embedding_mk_eq τ with e | e
      · exact ⟨(i, true), by simp only [P]; simp [hc, e]⟩
      · refine ⟨(i, false), ?_⟩
        simp only [P]
        simp only [Bool.false_eq_true, if_false]
        rw [hc, e]
        ext x
        simp [ComplexEmbedding.conjugate_coe_eq]
  rw [← hb.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [P]
end emb
section hw
variable {N d : ℕ}
theorem sc_val {R : Type} [CommRing R] (t : Rˣ) : (Matrix.GeneralLinearGroup.scalar (Fin N) t).val = (t : R) • (1 : Matrix (Fin N) (Fin N) R) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.GeneralLinearGroup.scalar, h, Matrix.one_apply, Matrix.diagonal]
theorem prod_zpow_eq_zpow_sum_complex₂ {ι : Type} (t : ℂ) (ht : t ≠ 0) (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, t ^ a i = t ^ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ht]
theorem highestWeight_scalar_eq_zpow_smul_one {a : Fin N → ℤ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (t : ℂˣ) :
    ξ (Matrix.GeneralLinearGroup.scalar (Fin N) t) = ((t : ℂ) ^ (∑ j, a j)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨-, ⟨-, hI⟩, v, hv, hb⟩ := h
  set b : GL (Fin N) ℂ := Matrix.GeneralLinearGroup.scalar (Fin N) t with hbdef
  set c : ℂ := (t : ℂ) ^ (∑ j, a j) with hc
  have bv : b.val = (t : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := sc_val t
  have hbt : b.val.BlockTriangular id := fun i j hij => by
    have : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    simp [bv, Matrix.one_apply, this]
  have h1 : ξ b *ᵥ v = c • v := by
    rw [hb b hbt]
    congr 1
    rw [hc, ← prod_zpow_eq_zpow_sum_complex₂ _ t.ne_zero]
    exact Finset.prod_congr rfl fun i _ => by simp [bv]
  have cen : ∀ g : GL (Fin N) ℂ, b * g = g * b := fun g => Units.ext (by simp [bv])
  let V : Submodule ℂ (Fin d → ℂ) := LinearMap.ker (ξ b - c • (1 : Matrix (Fin d) (Fin d) ℂ)).mulVecLin
  have memV : ∀ w, w ∈ V ↔ ξ b *ᵥ w = c • w := fun w => by
    simp [V, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]
  have hinv : ∀ g, ∀ w ∈ V, ξ g *ᵥ w ∈ V := fun g w hw => by
    rw [memV] at hw ⊢
    rw [Matrix.mulVec_mulVec, ← map_mul, cen, map_mul, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  rcases hI V hinv with e | e
  · exact absurd ((Submodule.mem_bot ℂ).1 (e ▸ (memV v).2 h1)) hv
  · ext i j
    have := (memV (Pi.single j 1)).1 (e ▸ Submodule.mem_top)
    have h2 := congrFun this i
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h2
end hw
section nu
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
def abD (g : GLa E N) : ℝ := AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, g) : AutomorphicRepresentationsGL.GA E (Fin N)))
theorem abD_eq_abF_det (g : GLa E N) : abD g = AutomorphicRepresentationsGL.abF (Matrix.GeneralLinearGroup.det g) := by
  simp [abD, AutomorphicRepresentationsGL.ideleNorm_eq_prod, AutomorphicRepresentationsGL.adelicDet]
theorem abD_mul (g h : GLa E N) : abD (g * h) = abD g * abD h := by
  simp only [abD_eq_abF_det, map_mul, AutomorphicRepresentationsGL.finiteIdelicNorm_mul]
theorem abD_pos (g : GLa E N) : 0 < abD g := AutomorphicRepresentationsGL.ideleNorm_pos₂ _
theorem abD_one : abD (1 : GLa E N) = 1 := by simp [abD_eq_abF_det, AutomorphicRepresentationsGL.finiteIdelicNorm_one]
def nu (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (N : ℕ) (s : ℝ) : GLa E N →* ℂˣ where
  toFun g := Units.mk0 ((abD g ^ s : ℝ) : ℂ) (by exact_mod_cast (Real.rpow_pos_of_pos (abD_pos g) s).ne')
  map_one' := Units.ext (by simp [abD_one])
  map_mul' g h := Units.ext (by
    simp only [Units.val_mk0, Units.val_mul, abD_mul, Real.mul_rpow (abD_pos g).le (abD_pos h).le]; push_cast; rfl)
theorem nu_val (s : ℝ) (g : GLa E N) : ((nu E N s g : ℂˣ) : ℂ) = ((abD g ^ s : ℝ) : ℂ) := rfl
theorem nu_inv_val (s : ℝ) (g : GLa E N) : (((nu E N s g)⁻¹ : ℂˣ) : ℂ) = ((abD g ^ (-s) : ℝ) : ℂ) := by
  rw [Units.val_inv_eq_inv_val, nu_val, Real.rpow_neg (abD_pos g).le]; push_cast; rfl
theorem abD_eq_one_of_mem_integral {J : ∀ w : Pl E, Subgroup (AutomorphicComparison.GLv (Fin N) w)} (hJ : ∀ w, J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) {g : GLa E N} (hg : g ∈ prodGL J) : abD g = 1 := by
  rw [abD_eq_abF_det, AutomorphicRepresentationsGL.abF]
  refine finprod_eq_one_of_forall_eq_one fun w => ?_
  have h1 : localComponentGL w g ∈ J w := (Subgroup.mem_iInf.1 hg w)
  have h2 := SymplecticTransfer.norm_det_integralGLSubgroup (hJ w h1)
  have h3 : (localComponentGL w g).val.det = AutomorphicRepresentationsGL.ev w (Matrix.GeneralLinearGroup.det g).val := by
    show (g.val.map (AutomorphicRepresentationsGL.ev w)).det = AutomorphicRepresentationsGL.ev w g.val.det
    exact (RingHom.map_det _ _).symm
  rw [← h3]; exact h2
theorem prod_norm_det_sq_mul_abD_eq_one (γ : GLq E N) : (∏ i : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE i γ.val.det‖) ^ 2 * abD (rationalToAdelicGL₅ E N γ) = 1 := by
  have h := AutomorphicRepresentationsGL.ideleNorm_principal_eq_one (K := E) (Matrix.GeneralLinearGroup.det γ)
  rw [AutomorphicRepresentationsGL.ideleNorm_eq_prod, Finset.prod_eq_one (fun w _ => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)), one_mul] at h
  rw [abD_eq_abF_det, ← Finset.prod_pow]
  have h3 : Matrix.GeneralLinearGroup.det (rationalToAdelicGL₅ E N γ) = (AutomorphicRepresentationsGL.principalIdele₂ E (Matrix.GeneralLinearGroup.det γ)).2 := Units.ext (by
    show ((γ.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))).det = _
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl)
  rw [h3]
  exact h
end nu
end AdelicNormEmbeddingSum
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)
open LocallySymmetricDeRham (latticeImage)
open AutomorphicCohomology.AdelicNormEmbeddingSum
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ParabolicMapInjective
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
section par
theorem blockTriangular_map_iff {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (hf : Function.Injective f) {N : ℕ} (b : Fin N → Bool)
    (M : Matrix (Fin N) (Fin N) R) : (M.map f).BlockTriangular b ↔ M.BlockTriangular b :=
  forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => by simp [map_eq_zero_iff f hf]
theorem par_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (hf : Function.Injective f) {N : ℕ} (σ : Finset ℕ)
    (g : GL (Fin N) R) : Matrix.GeneralLinearGroup.map f g ∈ standardParabolic R' N σ ↔ g ∈ standardParabolic R N σ := by
  simp only [standardParabolic, Subgroup.mem_iInf]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  have h2 : ((Matrix.GeneralLinearGroup.map f g)⁻¹).val = (g⁻¹).val.map f := by rw [← map_inv]; rfl
  show (_ ∧ _) ↔ (_ ∧ _)
  rw [h2]
  exact and_congr (blockTriangular_map_iff f hf _ g.val) (blockTriangular_map_iff f hf _ (g⁻¹).val)
theorem sc_par {R : Type} [CommRing R] {N : ℕ} (σ : Finset ℕ) (t : Rˣ) : Matrix.GeneralLinearGroup.scalar (Fin N) t ∈ standardParabolic R N σ := by
  simp only [standardParabolic, Subgroup.mem_iInf]
  intro j _
  have h : ∀ (s : Rˣ) (b : Fin N → Bool), (Matrix.GeneralLinearGroup.scalar (Fin N) s).val.BlockTriangular b := fun s b i k hik => by
    have : i ≠ k := fun e => by subst e; exact lt_irrefl _ hik
    simp [sc_val, this]
  refine ⟨h t _, ?_⟩
  rw [← map_inv]
  exact h _ _
end par
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
abbrev c2 (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) := AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2))
def xA (γ : GLq E (n + 1)) (k : ℤ) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) := AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * c2 E n ^ k
theorem xA_mul (a b : GLq E (n + 1)) (i j : ℤ) : xA a i * xA b j = xA (a * b) (i + j) := by
  have : c2 E n ^ i * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin (n + 1)) b = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ b * c2 E n ^ i :=
    Commute.zpow_left (show Commute (c2 E n) _ from AutomorphicRepresentationsGL.adelicScalar_comm _ _) i
  show AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a * _ * (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ b * _) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (a * b) * c2 E n ^ (i + j)
  rw [map_mul, _root_.zpow_add, ← mul_assoc, mul_assoc (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a), this]; simp only [mul_assoc]
theorem xA_one : xA (1 : GLq E (n + 1)) 0 = 1 := by simp [xA]
abbrev t2 (k : ℤ) : ℂˣ := Units.mk0 (2 : ℂ) two_ne_zero ^ k
theorem archimedean_component_eq_map_mul_scalar (γ : GLq E (n + 1)) (k : ℤ) (i : AutomorphicRepresentationsGL.CP E) : (UnitaryTraceFormula.eH E n (xA γ k)).1 i =
    Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ * Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) (t2 k) := by
  have h1 := UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_rational (A0 E n) 1 γ i
  have h2 := UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_scalar_two_zpow (A0 E n) (N := n + 1) 1 k i
  show UnitaryBaseChange.MatrixLatticeDatum.eI (A0 E n) 1 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * c2 E n ^ k).1 i = _
  rw [Prod.fst_mul, map_mul]
  show UnitaryBaseChange.MatrixLatticeDatum.eI (A0 E n) 1 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ).1 i * UnitaryBaseChange.MatrixLatticeDatum.eI (A0 E n) 1 (c2 E n ^ k).1 i = _
  rw [h1, h2, map_zpow]
  simp only [mul_left_inj]
  have e : ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) i) = 1 := rfl
  rw [e, inv_one, one_mul, mul_one]
  rfl
theorem e0_xA (γ : GLq E (n + 1)) (k : ℤ) : e0 E (n + 1) (UnitaryTraceFormula.eH E n (xA γ k)).2 = rationalToAdelicGL₅ E _ γ := by
  rw [UnitaryTraceFormula.adelicEquiv_snd, ContinuousMulEquiv.apply_symm_apply]
  have h : (c2 E n).2 = 1 := map_one (Matrix.GeneralLinearGroup.scalar (Fin (n + 1)))
  show (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ).2 * (c2 E n).2 ^ k = _
  rw [h, _root_.one_zpow, mul_one]
  rfl
theorem rat_inj : Function.Injective (rationalToAdelicGL₅ E (n + 1)) := fun a b h => Units.ext (Matrix.ext fun i j => by
  have h2 : (rationalToAdelicGL₅ E (n + 1) a).val i j = (rationalToAdelicGL₅ E (n + 1) b).val i j := by rw [h]
  exact (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).injective h2)
theorem nonempty_complexPlaces : Nonempty (AutomorphicRepresentationsGL.CP E) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩
theorem map_inj (i : AutomorphicRepresentationsGL.CP E) : Function.Injective (AutomorphicRepresentationsGL.coE i) := (AutomorphicRepresentationsGL.coE i).injective
theorem eH_xA_mem_parS_iff (i : AutomorphicRepresentationsGL.CP E) (σ : Finset ℕ) (γ : GLq E (n + 1)) (k : ℤ) :
    (UnitaryTraceFormula.eH E n (xA γ k)).1 i ∈ standardParabolic ℂ (n + 1) σ ↔ γ ∈ standardParabolic E (n + 1) σ := by
  rw [archimedean_component_eq_map_mul_scalar, Subgroup.mul_mem_cancel_right _ (sc_par σ _)]
  exact par_map _ (AutomorphicRepresentationsGL.coE i).injective σ γ
section lat
variable [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
theorem mem_Γ (u : GeneralLinearDatum l) (x : GiN E n × GfN E n) : x ∈ u.Γ ↔ ∃ γ k, x = UnitaryTraceFormula.eH E n (xA γ k) := by
  constructor
  · rintro ⟨g, hg, e⟩
    obtain ⟨p, rfl⟩ := SimpleTraceFormula.Soft.mem_Gam.1 hg
    exact ⟨p.1, p.2, e.symm⟩
  · rintro ⟨γ, k, rfl⟩
    exact ⟨_, SimpleTraceFormula.Soft.mem_Gam.2 ⟨(γ, k), rfl⟩, rfl⟩
def fw (n : ℕ) (σ : Finset ℕ) : standardParabolic E (n + 1) σ × Multiplicative ℤ →* GiN E n × GfN E n where
  toFun p := UnitaryTraceFormula.eH E n (xA p.1.1 (Multiplicative.toAdd p.2))
  map_one' := by
    show UnitaryTraceFormula.eH E n (xA (1 : GLq E (n + 1)) 0) = 1
    rw [xA_one, map_one]
  map_mul' p q := by
    rw [← map_mul, xA_mul]; rfl
theorem fw_injective (σ : Finset ℕ) : Function.Injective (fw (E := E) n σ) := by
  refine (injective_iff_map_eq_one _).2 fun p hp => ?_
  have hp' : UnitaryTraceFormula.eH E n (xA p.1.1 (Multiplicative.toAdd p.2)) = 1 := hp
  have h1 : rationalToAdelicGL₅ E (n + 1) p.1.1 = 1 := by
    rw [← e0_xA p.1.1 (Multiplicative.toAdd p.2), hp']; exact map_one _
  have h2 : p.1.1 = 1 := rat_inj (by rw [h1, map_one])
  obtain ⟨i⟩ := nonempty_complexPlaces (E := E)
  have h3 := archimedean_component_eq_map_mul_scalar p.1.1 (Multiplicative.toAdd p.2) i
  rw [hp', h2, map_one, one_mul] at h3
  have h3' : (1 : GL (Fin (n + 1)) ℂ) = Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) (t2 (Multiplicative.toAdd p.2)) := h3
  have h4 : (2 : ℂ) ^ (Multiplicative.toAdd p.2) = 1 := by
    have h5 : (Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) (t2 (Multiplicative.toAdd p.2))).val 0 0 = 1 := by rw [← h3']; simp
    rw [sc_val] at h5
    simpa [t2] using h5
  have h6 : (2 : ℝ) ^ (Multiplicative.toAdd p.2) = 1 := by
    have := congrArg norm h4
    simpa using this
  have h7 : Multiplicative.toAdd p.2 = 0 := by
    exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) (h6.trans (zpow_zero _).symm)
  exact Prod.ext (Subtype.ext h2) h7
theorem ex_p (u : GeneralLinearDatum l) (σ : Finset ℕ) (Δ : Subgroup (GiN E n × GfN E n))
    (hΔ : ∀ x, x ∈ Δ ↔ x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) σ) :
    ∃ p : Δ ≃* standardParabolic E (n + 1) σ × Multiplicative ℤ, ∀ x : Δ, x.1 = UnitaryTraceFormula.eH E n (xA (p x).1.1 (Multiplicative.toAdd (p x).2)) := by
  have hm : ∀ y, fw (E := E) n σ y ∈ Δ := fun y => (hΔ _).2 ⟨(mem_Γ u _).2 ⟨_, _, rfl⟩, fun i => (eH_xA_mem_parS_iff i σ _ _).2 y.1.2⟩
  let f : standardParabolic E (n + 1) σ × Multiplicative ℤ →* Δ := (fw (E := E) n σ).codRestrict Δ hm
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => fw_injective σ (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨h1, h2⟩ := (hΔ _).1 x.2
    obtain ⟨γ, k, e⟩ := (mem_Γ u _).1 h1
    obtain ⟨i⟩ := nonempty_complexPlaces (E := E)
    have hγ : γ ∈ standardParabolic E (n + 1) σ := (eH_xA_mem_parS_iff i σ γ k).1 (e ▸ h2 i)
    exact ⟨(⟨γ, hγ⟩, Multiplicative.ofAdd k), Subtype.ext e.symm⟩
  refine ⟨(MulEquiv.ofBijective f hf).symm, fun x => ?_⟩
  have := (MulEquiv.ofBijective f hf).apply_symm_apply x
  exact (congrArg Subtype.val this).symm
end lat
end ParabolicMapInjective
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)
open AutomorphicCohomology.AdelicNormEmbeddingSum AutomorphicCohomology.ParabolicMapInjective
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ConjugateScalarFactor
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem conj_sc {N : ℕ} (t : ℂˣ) (r : ℝ) (ht : (t : ℂ) = r) :
    Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.GeneralLinearGroup.scalar (Fin N) t) = Matrix.GeneralLinearGroup.scalar (Fin N) t := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show starRingEnd ℂ ((Matrix.GeneralLinearGroup.scalar (Fin N) t).val i j) = _
  rw [sc_val, Matrix.smul_apply]
  simp [ht, Matrix.one_apply]
  split_ifs <;> simp
theorem fac {N d d' : ℕ} (c : (complexGLSymmetricSpace N).CoefficientSystem (Fin d × Fin d')) {a b : Fin N → ℤ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ}
    (ex : ℝ) (hW : ∀ g, c.W g = ((‖g.val.det‖ ^ (-ex) : ℝ) : ℂ) • (ξ g ⊗ₖ ξ' (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g)))
    (ha : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (hb : DefiniteUnitaryGroup.IsHighestWeightRep b ξ') (g : GL (Fin N) ℂ) (r : ℝ) (hr : 0 < r) (t : ℂˣ) (ht : (t : ℂ) = r) (p q : Fin d × Fin d') :
    c.W (g * Matrix.GeneralLinearGroup.scalar (Fin N) t) p q =
      ((‖g.val.det‖ ^ (-ex) * ((r ^ N) ^ (-ex) * (r ^ (∑ j, a j) * r ^ (∑ j, b j))) : ℝ) : ℂ) *
        (ξ g p.1 q.1 * ξ' (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g) p.2 q.2) := by
  have hdet : ‖(g * Matrix.GeneralLinearGroup.scalar (Fin N) t).val.det‖ = ‖g.val.det‖ * r ^ N := by
    rw [Units.val_mul, Matrix.det_mul, norm_mul, sc_val, Matrix.det_smul, norm_mul, Matrix.det_one, ht]
    simp [abs_of_pos hr]
  rw [hW, map_mul, map_mul, conj_sc t r ht, map_mul, highestWeight_scalar_eq_zpow_smul_one ha, highestWeight_scalar_eq_zpow_smul_one hb, hdet, ht,
    Real.mul_rpow (norm_nonneg _) (pow_pos hr N).le]
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.mul_smul, Matrix.mul_one, smul_eq_mul]
  push_cast
  ring
theorem S1 (γ : GLq E (n + 1)) (ex : ℝ) : ∏ i : AutomorphicRepresentationsGL.CP E, ‖(Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ).val.det‖ ^ (-ex) = abD (rationalToAdelicGL₅ E (n + 1) γ) ^ (ex / 2) := by
  have e1 : ∀ i : AutomorphicRepresentationsGL.CP E, (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ).val.det = AutomorphicRepresentationsGL.coE i γ.val.det := fun i => by
    show (γ.val.map (AutomorphicRepresentationsGL.coE i)).det = _
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simp only [e1]
  rw [Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]
  have hd := prod_norm_det_sq_mul_abD_eq_one γ
  set P := ∏ i : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE i γ.val.det‖ with hP
  have hpos : 0 < P := Finset.prod_pos fun i _ => norm_pos_iff.2 (by
    rw [Ne, map_eq_zero]
    exact (Matrix.isUnit_iff_isUnit_det _).1 γ.isUnit |>.ne_zero)
  have hD : abD (rationalToAdelicGL₅ E (n + 1) γ) = (P ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hd
  rw [hD, Real.inv_rpow (pow_pos hpos 2).le, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, Real.rpow_neg hpos.le]
  congr 2
  push_cast
  ring
theorem S2 (l : GeneralLinearWeight E (n + 1)) (r : ℝ) (hr : 0 < r) : ∏ i : AutomorphicRepresentationsGL.CP E, ((r ^ (n + 1)) ^ (-l.ex) *
    (r ^ (∑ j, l.a (AutomorphicRepresentationsGL.coE i) j) * r ^ (∑ j, l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j))) = 1 := by
  have hc : (Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ) ≠ 0 := by
    have := nonempty_complexPlaces (E := E)
    exact_mod_cast Fintype.card_ne_zero
  have e : ∀ i : AutomorphicRepresentationsGL.CP E, (r ^ (n + 1)) ^ (-l.ex) * (r ^ (∑ j, l.a (AutomorphicRepresentationsGL.coE i) j) * r ^ (∑ j, l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j)) =
      r ^ (((n + 1 : ℕ) : ℝ) * -l.ex + ((∑ j, (l.a (AutomorphicRepresentationsGL.coE i) j : ℝ)) + ∑ j, (l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j : ℝ))) := fun i => by
    rw [Real.rpow_add hr, Real.rpow_add hr, Real.rpow_mul hr.le, Real.rpow_natCast]
    congr 2
    · rw [← Int.cast_sum, Real.rpow_intCast]
    · rw [← Int.cast_sum, Real.rpow_intCast]
  simp only [e]
  rw [← Real.rpow_sum_of_pos hr, Finset.sum_add_distrib, ← sum_emb (fun τ => ∑ j, (l.a τ j : ℝ))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, GeneralLinearWeight.ex]
  have : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [show (Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ) * (((n + 1 : ℕ) : ℝ) * -((∑ τ, ∑ j, (l.a τ j : ℝ)) / (((n + 1 : ℕ) : ℝ) * Fintype.card (AutomorphicRepresentationsGL.CP E)))) = -∑ τ, ∑ j, (l.a τ j : ℝ) by
    field_simp]
  simp
end ConjugateScalarFactor
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL localComponentGL IsLev)
open LocallySymmetricDeRham (OpenLev)
open AutomorphicCohomology.CohomologyPullbackLevel AutomorphicCohomology.AdelicNormEmbeddingSum AutomorphicCohomology.ParabolicMapInjective AutomorphicCohomology.ConjugateScalarFactor
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CohomologicalNormalization
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
theorem fin_ord {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K H : Subgroup G) (hK : IsCompact (K : Set G))
    (hH : IsOpen (H : Set G)) (x : G) (hx : x ∈ K) : ∃ m : ℕ, 0 < m ∧ x ^ m ∈ H := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have ho : IsOpen ((H.subgroupOf K : Subgroup K) : Set K) := hH.preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen _ ho
  have hi : (H.subgroupOf K).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨m, hm, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi ⟨x, hx⟩
  exact ⟨m, hm, by simpa [Subgroup.mem_subgroupOf] using h⟩
theorem act_ext {S T 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] {L : Level S 𝒢} {a b : L.Act T} (h : ∀ t g, (a.op t).coeff g = (b.op t).coeff g) : a = b := by
  have h2 : a.op = b.op := funext fun t => MonoidAlgebra.ext (DFunLike.ext _ _ (h t))
  cases a; cases b; cases h2; rfl
theorem matRep_apply {Γ δ : Type} [Group Γ] [Fintype δ] [DecidableEq δ] (W : Γ →* Matrix δ δ ℂ) (x : Γ) (v : δ → ℂ) : matRep W x v = W x *ᵥ v := rfl
def twM {Γ δ : Type} [Group Γ] [Fintype δ] [DecidableEq δ] (ν : Γ →* ℂˣ) (W : Γ →* Matrix δ δ ℂ) : Γ →* Matrix δ δ ℂ where
  toFun γ := ((ν γ : ℂˣ) : ℂ) • W γ
  map_one' := by simp
  map_mul' x y := by rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
theorem W_xA (u : GeneralLinearDatum l) (W : GLq E (n + 1) →* Matrix l.δ l.δ ℂ)
    (hW : ∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) (γ : GLq E (n + 1)) (k : ℤ) :
    u.w.W (UnitaryTraceFormula.eH E n (xA γ k)).1 = ((nu E (n + 1) (l.ex / 2) (rationalToAdelicGL₅ E _ γ) : ℂˣ) : ℂ) • W γ := by
  refine Matrix.ext fun p q => ?_
  have hr : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have ht : ((t2 k : ℂˣ) : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by simp [t2]
  have hf := fun i : AutomorphicRepresentationsGL.CP E => fac (u.c i) l.ex (u.cW i) (l.hw i) (l.hw' i) (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) _ hr (t2 k) ht (p i) (q i)
  have hR : ∀ p q : l.δ, (((nu E (n + 1) (l.ex / 2) (rationalToAdelicGL₅ E _ γ) : ℂˣ) : ℂ) • W γ) p q = ((abD (rationalToAdelicGL₅ E (n + 1) γ) ^ (l.ex / 2) : ℝ) : ℂ) *
      ∏ i, (l.ξ i (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) (p i).1 (q i).1 *
        l.ξ' i (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) (p i).2 (q i).2) := fun p q => by
    rw [Matrix.smul_apply, hW, smul_eq_mul, nu_val]
    rfl
  refine Eq.trans ?_ (hR p q).symm
  rw [UnitaryBaseChange.Sym.CoefficientSystem.pi_W, SP.piKronecker_apply₂]
  have h3 : ∀ i, (u.c i).W ((UnitaryTraceFormula.eH E n (xA γ k)).1 i) (p i) (q i) = _ := fun i => (congrArg (fun g => (u.c i).W g (p i) (q i)) (archimedean_component_eq_map_mul_scalar γ k i)).trans (hf i)
  rw [Finset.prod_congr rfl fun i _ => h3 i, Finset.prod_mul_distrib, ← Complex.ofReal_prod, Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (congrArg _ ?_) rfl
  exact (congrArg₂ (· * ·) (S1 γ l.ex) (S2 l _ hr)).trans (mul_one _)
theorem lev_facts (u : GeneralLinearDatum l) (L : Level ℂ (GLa E (n + 1))) (S : Finset (Pl E)) (h : IsProductLevelGL L S) :
    OpenLev (pulledBackGeneralLinearLevel L) ∧ IsCompact ((pulledBackGeneralLinearLevel L).K : Set (GfN E n)) ∧ (pulledBackGeneralLinearLevel L).K ≤ KfN E n := by
  obtain ⟨J1, h1, hK, -⟩ := h.prod
  obtain ⟨J2, h2, -, hk⟩ := h.ker
  let J3 : ∀ w : Pl E, Subgroup (AutomorphicComparison.GLv (Fin (n + 1)) w) := fun w => J1 w ⊓ J2 w
  have h3 : IsLev J3 := ⟨fun w => ⟨(h1.1 w).1.inter (h2.1 w).1, inf_le_left.trans (h1.1 w).2⟩,
    (h1.2.union h2.2).subset fun w hw => by
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hw (by simp only [J3]; rw [hc.1, hc.2, inf_idem])⟩
  have op3 : IsOpen (prodGL J3 : Set (GLa E (n + 1))) := TwistedTraceFormula.J.J0_open u.d.hS (J := J3) h3
  have cp3 : IsCompact (prodGL J3 : Set (GLa E (n + 1))) := TwistedTraceFormula.J.J0_compact u.d.hS (J := J3) h3
  have cp1 : IsCompact (L.K : Set (GLa E (n + 1))) := hK ▸ TwistedTraceFormula.J.J0_compact u.d.hS (J := J1) h1
  have m31 : ∀ x, x ∈ prodGL J3 → x ∈ L.K := fun x hx => hK ▸ Subgroup.mem_iInf.2 fun w => (Subgroup.mem_iInf.1 hx w).1
  have m32 : ∀ x, x ∈ prodGL J3 → x ∈ prodGL J2 := fun x hx => Subgroup.mem_iInf.2 fun w => (Subgroup.mem_iInf.1 hx w).2
  refine ⟨⟨fun x => ?_, (prodGL J3).comap (eN E n), op3.preimage (e0 E (n + 1)).continuous,
    (e0 E (n + 1)).toHomeomorph.isCompact_preimage.2 cp3, fun x hx => m31 _ hx, fun x hx => hk ⟨_, m31 _ hx⟩ (m32 _ hx)⟩,
    (e0 E (n + 1)).toHomeomorph.isCompact_preimage.2 cp1, fun x hx => ?_⟩
  · obtain ⟨m, hm, hx⟩ := fin_ord L.K (prodGL J3) cp1 op3 (eN E n x.1) x.2
    have e1 : (pulledBackGeneralLinearLevel L).χ x ^ m = 1 := by
      rw [← map_pow]
      exact hk ⟨_, m31 _ (by simpa using hx)⟩ (m32 _ (by simpa using hx))
    have e2 : ‖(((pulledBackGeneralLinearLevel L).χ x : ℂˣ) : ℂ)‖ ^ m = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, e1]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 e2
  · have hx' : eN E n x ∈ prodGL J1 := hK ▸ hx
    exact Subgroup.mem_iInf.2 fun w => (h1.1 w).2 (Subgroup.mem_iInf.1 hx' w)
theorem cohN_holds : GeneralLinearCohomologyComparison := by
  intro hI hZ hT E _ _ n _ _ l u L S hL
  obtain ⟨o1, o2, o3⟩ := lev_facts u L S hL
  refine ⟨o1, o2, o3, fun T _ _ a => ?_⟩
  obtain ⟨J1, h1, hK, -⟩ := hL.prod
  have hν : ∀ x ∈ L.K, nu E (n + 1) (l.ex / 2) x = 1 := fun x hx => Units.ext (by
    rw [nu_val, abD_eq_one_of_mem_integral (fun w => (h1.1 w).2) (hK ▸ hx)]; simp)
  obtain ⟨a1, ha1, -⟩ := hT ℂ T (GLa E (n + 1)) Unit PUnit L a (nu E (n + 1) (l.ex / 2)) hν
  refine ⟨pullbackLevelAction (e0 E (n + 1)).toMulEquiv a1, fun t g => ?_, fun σ Δ W hW hΔ => ?_⟩
  · rw [pullbackLevelAction_coeff, ha1, nu_inv_val, mul_comm, neg_div]
    rfl
  obtain ⟨p, hp⟩ := ex_p u σ Δ hΔ
  obtain ⟨a2, ha2, hco⟩ := hT ℂ T (GLa E (n + 1)) (standardParabolic E (n + 1) σ) (l.δ → ℂ) L a (nu E (n + 1) (l.ex / 2)) hν
  obtain rfl : a2 = a1 := act_ext fun t g => by rw [ha2, ha1]
  let ιP : standardParabolic E (n + 1) σ →* GLa E (n + 1) := (rationalToAdelicGL₅ E _).comp (standardParabolic E _ σ).subtype
  let Wt : standardParabolic E (n + 1) σ →* Matrix l.δ l.δ ℂ := twM ((nu E (n + 1) (l.ex / 2)).comp ιP) (W.comp (standardParabolic E _ σ).subtype)
  have hρ : ∀ γ x, matRep Wt γ x = ((nu E (n + 1) (l.ex / 2) (ιP γ) : ℂˣ) : ℂ) • matRep (W.comp (standardParabolic E _ σ).subtype) γ x := fun γ x => by
    rw [matRep_apply, matRep_apply]
    exact Matrix.smul_mulVec _ _ _
  have hc := hco (matRep (W.comp (standardParabolic E _ σ).subtype)) (matRep Wt) ιP hρ
  have hW' : ∀ x : Δ, u.w.W x.1.1 = Wt (p x).1 := fun x => by
    rw [hp x]
    exact W_xA u W hW _ _
  have hg : ∀ k, Nonempty (latticeCoefficientCohomology u.w Δ (pullbackLevelAction (e0 E (n + 1)).toMulEquiv a2) k ≃ₗ[T]
      groupCohomology (Rep.res (MonoidHom.fst (standardParabolic E (n + 1) σ) (Multiplicative ℤ)) (coefficientModule a2 (matRep Wt) ιP)) k) := fun k =>
    coh_pull hI (e0 E (n + 1)).toMulEquiv a2 _ _ (matRep Wt) ιP p
      (fun x => (congrArg (fun y : GiN E n × GfN E n => e0 E (n + 1) y.2) (hp x)).trans (e0_xA _ _))
      (fun x v => by
        show u.w.W x.1.1 *ᵥ v = Wt (p x).1 *ᵥ v
        rw [hW' x]
        rfl) k
  have hz := hZ T (standardParabolic E (n + 1) σ) (coefficientModule a2 (matRep Wt) ιP)
  refine ⟨fun Q hQ => (LocallySymmetricDeRham.ReindexWeightContinuity.latticeImage_discrete u.d.g Q hQ).subset fun x hx => ⟨hx.1, ((hΔ x).1 hx.2).1⟩, ?_, fun k => ?_⟩
  · obtain ⟨e1⟩ := hg 0
    obtain ⟨e2⟩ := hz.1
    obtain ⟨e3⟩ := hc 0
    exact ⟨e1 ≪≫ₗ e2 ≪≫ₗ e3.symm⟩
  · obtain ⟨e1⟩ := hg (k + 1)
    obtain ⟨e2⟩ := hz.2 k
    obtain ⟨e3⟩ := hc (k + 1)
    obtain ⟨e4⟩ := hc k
    exact ⟨e1 ≪≫ₗ e2 ≪≫ₗ e3.symm.prodCongr e4.symm⟩
end CohomologicalNormalization
theorem cohN_holds : GeneralLinearCohomologyComparison := CohomologicalNormalization.cohN_holds
end AutomorphicCohomology
end
end
