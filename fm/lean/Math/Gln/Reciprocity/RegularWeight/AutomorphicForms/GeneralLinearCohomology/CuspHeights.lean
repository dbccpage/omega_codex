import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.GraysonHeights
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Compactness
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.ParabolicSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.AdelicHeight
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Existence
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AdelicInvolution
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Polygons
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.CasimirOperator
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.PolygonInvariance
section
open NumberField Module Matrix
open TwistedTraceFormula.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeightDegreeRational
variable {K : Type} [Field K] {N : ℕ}
def eg (g : GL (Fin N) K) : (Fin N → K) ≃ₗ[K] (Fin N → K) :=
  LinearEquiv.ofLinearMap (toLin' g.val) (toLin' (g⁻¹).val) (by rw [← toLin'_mul]; simp) (by rw [← toLin'_mul]; simp)
theorem linearEquivOfGL_toLinearMap₂ (g : GL (Fin N) K) : (eg g).toLinearMap = toLin' g.val := rfl
theorem linearEquivOfGL_symm_toLinearMap₂ (g : GL (Fin N) K) : (eg g).symm.toLinearMap = toLin' (g⁻¹).val := rfl
theorem grayson_map {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Submodule K V → ℝ) (e : V ≃ₗ[K] V) (W : Submodule K V) :
    gray (fun U => D (U.map e.toLinearMap)) W = gray D (W.map e.toLinearMap) := by
  let o : Submodule K V ≃o Submodule K V := Submodule.orderIsoMapComap e
  have oa : ∀ U, o U = U.map e.toLinearMap := fun U => rfl
  have sl : ∀ A B, slope (fun U => D (U.map e.toLinearMap)) A B = slope D (o A) (o B) := by
    intro A B
    have fr : ∀ A, finrank K (o A) = finrank K A := fun A => LinearEquiv.finrank_map_eq e A
    unfold slope
    rw [fr, fr]
    rfl
  unfold gray
  rw [← oa]
  congr 2
  · ext y
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨o U, o.lt_iff_lt.2 hU, (sl U W).symm⟩
    · rintro ⟨U, hU, rfl⟩
      obtain ⟨U', rfl⟩ := o.surjective U
      exact ⟨U', o.lt_iff_lt.1 hU, sl U' W⟩
  · ext y
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨o U, o.lt_iff_lt.2 hU, (sl W U).symm⟩
    · rintro ⟨U, hU, rfl⟩
      obtain ⟨U', rfl⟩ := o.surjective U
      exact ⟨U', o.lt_iff_lt.1 hU, sl W U'⟩
theorem stab_of {g : GL (Fin N) K} {k : ℕ} (hk : k ≤ N)
    (hz : ∀ i j : Fin N, k ≤ (i : ℕ) → (j : ℕ) < k → g.val i j = 0) :
    (standardFlagSubspace K N k).map (eg g).symm.toLinearMap = standardFlagSubspace K N k := by
  have le : (standardFlagSubspace K N k).map (eg g).toLinearMap ≤ standardFlagSubspace K N k := by
    rintro _ ⟨v, hv, rfl⟩
    refine WeightedUnfolding.mem_std'.2 fun a ha => ?_
    show (toLin' g.val v) a = 0
    rw [toLin'_apply, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases Nat.lt_or_ge (j : ℕ) k with c | c
    · rw [hz a j ha c, zero_mul]
    · rw [WeightedUnfolding.mem_std'.1 hv j c, mul_zero]
  have e := Submodule.eq_of_le_of_finrank_le le (by rw [LinearEquiv.finrank_map_eq])
  conv_lhs => rw [← e]
  rw [← Submodule.map_comp]
  simp
theorem std_ne [NumberField K] {k : ℕ} (h0 : 1 ≤ k) (h1 : k < N) : standardFlagSubspace K N k ≠ ⊥ ∧ standardFlagSubspace K N k ≠ ⊤ := by
  have r := Ch.rk_std (K := K) (N := N) h1.le
  constructor
  · intro h; rw [h, finrank_bot] at r; omega
  · intro h; rw [h, finrank_top, Module.finrank_fin_fun] at r; omega
section deg
variable [NumberField K]
theorem deg_pow (c : AutomorphicRepresentationsGL.IdeleGroup₃ K) (m : ℤ) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (W : Submodule K (Fin N → K)) (hW : finrank K W ≠ 0) :
    deg ((AutomorphicRepresentationsGL.scA c : AutomorphicRepresentationsGL.GA K (Fin N)) ^ m * x) W = deg x W + m * finrank K W * LocallySymmetricDeRham.UpperTriangularParabolicGL2.LL c := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show ((k : ℤ) + 1) = 1 + (k : ℤ) by ring, _root_.zpow_one_add, mul_assoc, LocallySymmetricDeRham.UpperTriangularParabolicGL2.deg_scalar_mul c _ W hW, ih]
    push_cast; ring
  | pred k ih =>
    have h := LocallySymmetricDeRham.UpperTriangularParabolicGL2.deg_scalar_mul c ((AutomorphicRepresentationsGL.scA c : AutomorphicRepresentationsGL.GA K (Fin N)) ^ (-(k : ℤ) - 1) * x) W hW
    have e : (AutomorphicRepresentationsGL.scA c : AutomorphicRepresentationsGL.GA K (Fin N)) * ((AutomorphicRepresentationsGL.scA c : AutomorphicRepresentationsGL.GA K (Fin N)) ^ (-(k : ℤ) - 1) * x) =
        (AutomorphicRepresentationsGL.scA c : AutomorphicRepresentationsGL.GA K (Fin N)) ^ (-(k : ℤ)) * x := by
      rw [← mul_assoc, ← _root_.zpow_one_add]; ring_nf
    rw [e, ih] at h
    push_cast at h ⊢; linarith
theorem deg_gam (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (η : GL (Fin N) K) (c : AutomorphicRepresentationsGL.IdeleGroup₃ K) (m : ℤ) (x : AutomorphicRepresentationsGL.GA K (Fin N))
    (U : Submodule K (Fin N → K)) :
    deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ η * (AutomorphicRepresentationsGL.scA c : AutomorphicRepresentationsGL.GA K (Fin N)) ^ m * x) U =
      deg x (U.map (eg η).symm.toLinearMap) + m * finrank K U * LocallySymmetricDeRham.UpperTriangularParabolicGL2.LL c := by
  by_cases hU : finrank K U = 0
  · have hb : U = ⊥ := Submodule.finrank_eq_zero.1 hU
    subst hb
    rw [Submodule.map_bot, (h2 K N _).1, (h2 K N x).1, hU]
    simp
  · have e : (U.map (eg η).symm.toLinearMap).map (toLin' η.val) = U := by
      rw [← linearEquivOfGL_toLinearMap₂, ← Submodule.map_comp]; simp
    have t := (h1 K N ((AutomorphicRepresentationsGL.scA c : AutomorphicRepresentationsGL.GA K (Fin N)) ^ m * x)).2.1 η (U.map (eg η).symm.toLinearMap)
    rw [e] at t
    have fr : finrank K (U.map (eg η).symm.toLinearMap) = finrank K U := LinearEquiv.finrank_map_eq _ U
    rw [mul_assoc, t, deg_pow c m x _ (by rw [fr]; exact hU), fr]
end deg
end HeightDegreeRational
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField Module Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0 eH)
open LocallySymmetricDeRham (latticeImage)
open TwistedTraceFormula.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeightInvariance
open HeightDegreeRational
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
abbrev gE (η : GL (Fin (n + 1)) E) (m : ℤ) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) := AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ m
theorem gam_cases [LG (GiN E n)] [LG (GfN E n)] (d : UnitaryTraceFormula.LatticeDatumChoices E n) {γ : GiN E n × GfN E n} (hγ : γ ∈ latticeImage d.g) :
    ∃ (η : GL (Fin (n + 1)) E) (m : ℤ), γ = eH E n (gE η m) := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hγ
  obtain ⟨p, rfl⟩ := SimpleTraceFormula.Soft.mem_Gam.1 hh
  exact ⟨p.1, p.2, rfl⟩
theorem gam_ent (η : GL (Fin (n + 1)) E) (m : ℤ) (i : AutomorphicRepresentationsGL.CP E) (a c : Fin (n + 1)) :
    ((eH E n (gE η m)).1 i).val a c = AutomorphicRepresentationsGL.coE i (η.val a c) * (2 : ℂ) ^ m := by
  rw [map_mul, UnitaryTraceFormula.adelicEquiv_rational, UnitaryTraceFormula.MatrixAlgebraLatticeDatum.adelicEquiv_scalar_two_zpow]
  show ((A0 E n).gl i η * GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ m).val a c = _
  have hz : (GeneralLinearGroup.scalar (Fin (n + 1)) (Units.mk0 (2 : ℂ) two_ne_zero)) ^ m =
      GeneralLinearGroup.scalar (Fin (n + 1)) ((Units.mk0 (2 : ℂ) two_ne_zero) ^ m) := (map_zpow _ _ _).symm
  rw [hz, Units.val_mul]
  have hv : ∀ v : ℂˣ, (GeneralLinearGroup.scalar (Fin (n + 1)) v).val = diagonal fun _ => (v : ℂ) := fun v => rfl
  rw [hv, Matrix.mul_diagonal, Units.val_zpow_eq_zpow_val]
  rfl
theorem par_zero (η : GL (Fin (n + 1)) E) (m : ℤ) (j : ℕ)
    (hP : ∀ i, (eH E n (gE η m)).1 i ∈ parJ ℂ (n + 1) j) (a c : Fin (n + 1)) (ha : j ≤ (a : ℕ)) (hc : (c : ℕ) < j) :
    η.val a c = 0 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.1 (LocallySymmetricDeRham.UpperTriangularParabolicGL2.card_complexPlaces_pos₄ (E := E))
  have lt : decide (j ≤ (c : ℕ)) < decide (j ≤ (a : ℕ)) := by
    rw [decide_eq_false (by omega), decide_eq_true ha]; exact Bool.false_lt_true
  have h := (hP i).1 lt
  rw [gam_ent] at h
  exact (mul_eq_zero.1 h).elim (fun h => (map_eq_zero _).1 h) (fun h => absurd h (zpow_ne_zero _ two_ne_zero))
theorem ht_gam (hG : GraysonHeightProperties) (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (j : Fin n) (η : GL (Fin (n + 1)) E) (m : ℤ)
    (y : GiN E n × GfN E n) : GeneralLinearCuspStatements.ht j (eH E n (gE η m) * y) =
      gray (deg ((eH E n).symm y)) ((standardFlagSubspace E (n + 1) (j.val + 1)).map (eg η).symm.toLinearMap) := by
  unfold GeneralLinearCuspStatements.ht
  rw [map_mul, ContinuousMulEquiv.symm_apply_apply]
  set x := (eH E n).symm y
  obtain ⟨w0, w1⟩ := std_ne (K := E) (N := n + 1) (k := j.val + 1) (by omega) (by omega)
  have d0 : ∀ U, deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * x) U = deg x (U.map (eg η).symm.toLinearMap) := fun U => by
    have := deg_gam h1 h2 η (AutomorphicRepresentationsGL.aI (Real.log 2)) 0 x U
    simpa using this
  have dm := fun U => deg_gam h1 h2 η (AutomorphicRepresentationsGL.aI (Real.log 2)) m x U
  have c4 := (hG E (Fin (n + 1) → E) (adelicDegreeFunction h2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * x)) (adelicDegreeFunction h2 (gE η m * x))).2.2.2.1
    (m * LocallySymmetricDeRham.UpperTriangularParabolicGL2.LL (AutomorphicRepresentationsGL.aI (Real.log 2) : AutomorphicRepresentationsGL.IdeleGroup₃ E)) (fun U => by
      show deg _ U = deg _ U + _
      rw [dm, d0]; ring) _ w0 w1
  rw [show deg (gE η m * x) = (adelicDegreeFunction h2 (gE η m * x)).deg from rfl, c4]
  show gray (deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * x)) _ = _
  rw [show deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * x) = fun U => deg x (U.map (eg η).symm.toLinearMap) from funext d0]
  exact grayson_map (deg x) (eg η).symm _
theorem czInv_holds : GeneralLinearCuspStatements.HeightParabolicInvariance := by
  intro hG h1 h2 E _ _ n _ _ d hL γ hγ j hP x
  obtain ⟨η, m, rfl⟩ := gam_cases d hγ
  rw [ht_gam hG h1 h2, stab_of (by omega) (fun a c ha hc => par_zero η m _ hP a c ha hc)]
  rfl
end HeightInvariance
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField Module Matrix MeasureTheory
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum TwistedTraceFormula.C
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0 eH)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeightLocalMeasurability
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem wI_A0_eq_self (i : AutomorphicRepresentationsGL.CP E) : wI (A0 E n) i = i := Subtype.ext (InfinitePlace.mk_embedding i.1)
theorem sw_A0_eq_self (i : AutomorphicRepresentationsGL.CP E) (g : GL (Fin (n + 1)) ℂ) : sw (A0 E n) i g = g := by
  have : (A0 E n).φ i = AutomorphicRepresentationsGL.coE (wI (A0 E n) i) := by
    rw [show wI (A0 E n) i = i from wI_A0_eq_self i]; rfl
  unfold sw
  rw [if_pos this]
  rfl
theorem archComponent_apply₂ (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) (i : AutomorphicRepresentationsGL.CP E) : (eH E n x).1 i = x.1.2 i := by
  refine (UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_apply (A0 E n) 1 x.1 i).trans ?_
  show 1 * _ * 1⁻¹ = _
  rw [one_mul, inv_one, mul_one, sw_A0_eq_self, wI_A0_eq_self]
theorem inf_symm (y : (A0 E n).ArchimedeanGLProduct × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) (i : AutomorphicRepresentationsGL.CP E) : ((eH E n).symm y).1.2 i = y.1 i := by
  rw [← archComponent_apply₂]; simp
theorem ht_lip (hG : GraysonHeightProperties) (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (Q : Set (GiN E n × GfN E n)) (hQ : IsCompact Q) :
    ∃ C, ∀ (j : Fin n) x, ∀ q ∈ Q, |GeneralLinearCuspStatements.ht j (x * q) - GeneralLinearCuspStatements.ht j x| ≤ C := by
  have hQ' := hQ.image (eH E n).symm.continuous
  obtain ⟨B, B0, hB⟩ := Ch.lip_cpt h1 (hQ'.union hQ'.inv)
  refine ⟨4 * ((n + 1) * B), fun j x q hq => ?_⟩
  have hz : (eH E n).symm q ∈ (eH E n).symm '' Q := ⟨q, hq, rfl⟩
  have bnd : ∀ U, |deg ((eH E n).symm x * (eH E n).symm q) U - deg ((eH E n).symm x) U| ≤ (n + 1) * B := fun U => by
    have a1 := hB _ (.inl hz) ((eH E n).symm x) U
    have a3 := hB ((eH E n).symm q)⁻¹ (.inr (Set.mem_inv.2 (by rw [inv_inv]; exact hz))) ((eH E n).symm x * (eH E n).symm q) U
    rw [mul_inv_cancel_right] at a3
    have r : (finrank E U : ℝ) ≤ n + 1 := by
      have := Submodule.finrank_le U
      rw [Module.finrank_fin_fun] at this
      exact_mod_cast this
    have r0 : (0 : ℝ) ≤ finrank E U := by positivity
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨w0, w1⟩ := HeightDegreeRational.std_ne (K := E) (N := n + 1) (k := j.val + 1) (by omega) (by omega)
  unfold GeneralLinearCuspStatements.ht
  rw [map_mul]
  exact (hG E _ (adelicDegreeFunction h2 ((eH E n).symm x)) (adelicDegreeFunction h2 ((eH E n).symm x * (eH E n).symm q))).2.2.1 _ bnd _ w0 w1
theorem ht_right (h1 : DegreeInvariance) (j : Fin n) {k : GiN E n} (hk : k ∈ (SymmetricSpaceGL E n).K) {u : GfN E n} (hu : u ∈ KfN E n)
    (x : GiN E n × GfN E n) : GeneralLinearCuspStatements.ht j (x.1 * k, x.2 * u) = GeneralLinearCuspStatements.ht j x := by
  have hm : ((x.1 * k, x.2 * u) : GiN E n × GfN E n) = x * (k, u) := rfl
  have hκK : (eH E n).symm (k, u) ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E (n + 1) := Subgroup.subset_closure ⟨fun w => isEmptyElim w, fun w => by
      rw [inf_symm]
      exact hk w (Set.mem_univ w), fun v => by
      have := (Subgroup.mem_iInf.1 hu) v
      exact this⟩
  unfold GeneralLinearCuspStatements.ht
  rw [hm, map_mul]
  have e : deg ((eH E n).symm x * (eH E n).symm (k, u)) = deg ((eH E n).symm x) :=
    funext fun W => (h1 E (n + 1) _).2.2.1 _ hκK W
  rw [e]
theorem ht_meas [LG (GiN E n)] (h1 : DegreeInvariance) (j : Fin n) (y : GfN E n) : Measurable fun x => GeneralLinearCuspStatements.ht j (x, y) := by
  have cU : ∀ U, Continuous fun x : GiN E n => deg ((eH E n).symm (x, y)) U := fun U =>
    (FundamentalDomainFolding.deg_cont h1 U).comp ((eH E n).symm.continuous.comp (Continuous.prodMk_left y))
  unfold GeneralLinearCuspStatements.ht gray
  simp only [sInf_image', sSup_image']
  refine Measurable.sub (Measurable.iInf fun U => ?_) (Measurable.iSup fun U => ?_)
  · exact (((cU _).sub (cU _)).div_const _).measurable
  · exact (((cU _).sub (cU _)).div_const _).measurable
theorem heightLocalProperties_holds : GeneralLinearCuspStatements.HeightLocalProperties := by
  intro hG h1 h2 E _ _ n _ _ d hL
  exact ⟨fun j k hk u hu x => ht_right h1 j hk hu x, fun j y => ht_meas h1 j y, fun Q hQ => ht_lip hG h1 h2 Q hQ⟩
end HeightLocalMeasurability
end AutomorphicCohomology
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace GapDecayL2Bound
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField SymplecticTransfer WhittakerFunctionals EisensteinContinuation.K SimpleTraceFormula.CuspFormSmoothing
open LocalHarmonicAnalysis.Red hiding aT
open LocalHarmonicAnalysis.CuspFormDecay hiding pI continuous_archimedeanEntries matL dL
open LocallySymmetricDeRham.UpperTriangularParabolicGL2 (fundamentalDomainL2Norm l2L)
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)} {Γ : Subgroup H}
theorem algB (b c a A : ℝ) (ha : 0 < a) (J K : ℕ) : b * (c / a) ^ (J + K) * A * a ^ K = (b * c ^ K) * (c / a) ^ J * A := by
  rw [pow_add, div_pow c a K]; field_simp
set_option maxHeartbeats 1000000 in
theorem bound_linear_L2_norm_decay [NeZero (Fintype.card ι)] (P : KD D ι) [Countable Γ] (μ : Measure H) [μ.IsHaarMeasure] {S : Set H}
    (hS : IsFundamentalDomain Γ S μ) {𝒩 : Set (Subgroup H)} (h𝒩 : ∀ c, (∃ b, c < b) → ComapUnipotentRadical j c ∈ 𝒩)
    (emb : IsClosedEmbedding j) {ω : Set (GL ι (R × B))} {E : Set (ι → (R × B)ˣ)} (c r : ℝ)
    (hω : IsCompact ω) (hE : IsCompact E) (hU : ∀ u ∈ ω, IsUpperUnitriangularGL u)
    (count : ∀ {Ω : Set H}, IsCompact Ω → ∀ {ω Y : Set (GL ι (R × B))}, IsCompact ω → IsCompact Y →
      ∃ (N : H → ℝ) (b : ℝ) (p : ℕ), 0 ≤ b ∧ (∀ g, 1 ≤ N g) ∧
      (∀ g x, {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.Finite ∧ ({γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.ncard : ℝ) ≤ 1 * N g ^ (1 : ℝ)) ∧
      ∀ g, ∀ υ ∈ ω, ∀ k ∈ Y, ∀ τ h, 0 ≤ h → (∀ i, |τ i| ≤ h) → j g = υ * aT τ * k → N g ≤ b * Real.exp h ^ p)
    (isQ : ∀ (c : ι) [LocallyCompactSpace (ComapUnipotentRadical j c)], ∃ ν E, IsQ Γ (ComapUnipotentRadical j c) ν E)
    (mk : ∀ (c : ι) (u : GL ι (R × B)), Rad (wc c) u.val → ∃ h, j h = u)
    (rat : ∀ η, ∃ h ∈ Γ, j h = D.rat η)
    {a : H → ℂ} (ka : Ker (ι → ι → R) (pF.comp j).ker (fun g => dL (j g)) a)
    (aw : ∀ᶠ w in 𝓝 (1 : GL ι (R × B)), pI w = 1 → ∀ y z, j y = w → a (y⁻¹ * z) = a z) (J0 : ℕ) :
    ∃ M : ℝ, ∀ φ ∈ C2 Γ 𝒩 μ S, ∀ g, ∀ υ ∈ ω, ∀ t, ∀ d ∈ E, ∀ k ∈ P.K, (∀ i j, i ≤ j → -c ≤ t i - t j) → |∑ i, t i| ≤ r →
      j g = υ * aT t * (dU d * k) → ∃ s : ℝ, 0 ≤ s ∧
        (∀ i, |t i| ≤ (|r| + Fintype.card ι * (2 * Fintype.card ι * |c|)) + Fintype.card ι * s) ∧
        ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ * Real.exp (J0 * s) ≤ M * fundamentalDomainL2Norm μ S φ := by
  have hΩ := (hE.image continuous_dU).mul P.cpt
  set Ω := dU '' E * (P.K : Set (GL ι (R × B)))
  obtain ⟨K2, hK2, Hc⟩ := core (μ := μ) ka (MonoidHom.id H) continuous_id
  obtain ⟨N, B1, p, B10, N1, Nc, hB1⟩ := count hK2 hω hΩ
  obtain ⟨C0, C00, hC⟩ := l2L hS N1 hK2 Nc
  set n := Fintype.card ι
  set D' := |r| + n * (2 * n * |c|) with hD'
  have hD0 : 0 ≤ D' := by positivity
  obtain ⟨J, hJ⟩ := exists_nat_ge (((n * p : ℕ) : ℝ) * ((1 / 2 : ℝ) + (0 : ℕ)))
  obtain ⟨b, b0, Hc⟩ := Hc (J + 1 + J0 - 1 + 0)
  have hJe : J + 1 + J0 - 1 + 0 + 1 = (J + 1) + J0 := by omega
  set B2 := B1 * Real.exp D' ^ p with hB2
  have B20 : 0 ≤ B2 := by positivity
  have key : ∀ c0 : ι, (∃ b, c0 < b) → ∃ B', ∀ φ ∈ C2 Γ 𝒩 μ S, ∀ g : H, ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ τ s, j g = υ * aT τ * k →
      0 ≤ s → (∀ i, |τ i| ≤ D' + n * s) → (∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) →
      ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ * Real.exp (J0 * s) ≤ B' * fundamentalDomainL2Norm μ S φ := fun c0 hc0 => by
    have : LocallyCompactSpace (ComapUnipotentRadical j c0) := locallyCompactSpace_closed_subgroup ((isClosed_unipotentRadicalGL _).preimage emb.continuous)
    obtain ⟨ν, E', q⟩ := isQ c0
    obtain ⟨K, hK, hEK⟩ := q.2.2.2
    obtain ⟨T, hT, hTN, hred⟩ := reduce D c0 (hK.image (emb.continuous.comp continuous_subtype_val))
      (by rintro _ ⟨u, -, rfl⟩; exact mem_unipotentRadicalGL.1 u.2) (conj_unif' hω (conj_unif' hΩ aw))
    obtain ⟨R0, hR0⟩ := (hω.prod (hT.union hT.inv)).exists_bound_of_continuousOn
      (f := fun p => matL (p.1⁻¹ * p.2 * p.1)) (continuous_archimedeanMatrix₂.comp (by fun_prop)).continuousOn
    obtain ⟨R1, hR1⟩ := (hΩ.union hΩ.inv).exists_bound_of_continuousOn continuous_archimedeanMatrix₂.continuousOn
    set c3 : ℝ := n * (n * (|R1| * |R0|) * |R1|) with hc3
    have c30 : 0 ≤ c3 := by positivity
    refine ⟨(b * c3 ^ J0) * c3 ^ (J + 1) * C0 * B2 ^ ((1 / 2 : ℝ) + (0 : ℕ)) *
      (1 : ℝ) ^ (((n * p : ℕ) : ℝ) * ((1 / 2 : ℝ) + (0 : ℕ)) - (J + 1 : ℕ)), fun φ hφ g υ hυ k hk τ s eg s0 hH hs => ?_⟩
    have L0 : 0 ≤ fundamentalDomainL2Norm μ S φ := ENNReal.toReal_nonneg
    have ep := Real.exp_pos s
    have Hg := Hc φ hφ.1 g _ (mul_nonneg (mul_nonneg C00 L0) (Real.rpow_nonneg (zero_le_one.trans (N1 g)) _))
      (hC φ hφ.1 hφ.2.1 hφ.2.2.1 g)
    have kq : ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ ≤ b * (c3 / Real.exp s) ^ ((J + 1) + J0) * (C0 * fundamentalDomainL2Norm μ S φ * N g ^ (1 / 2 : ℝ)) := by
      rw [← hJe]
      refine Hg.2 Γ (ComapUnipotentRadical j c0) ν E' {Y | j Y.1 ∈ T} (c3 / Real.exp s) q
        (by positivity) hφ.2.1 (hφ.2.2.2 _ (h𝒩 c0 hc0) ν E' q) (fun Y hY => ⟨?_, ?_⟩) fun u hu => ?_
      · show pF (j (g⁻¹ * Y.1 * g)) = 1
        simp [(hTN _ hY).2]
      · have k1 : ∀ Z ∈ T ∪ T⁻¹, Rad (wc c0) Z.val → d1 ((j g)⁻¹ * Z * j g) ≤ c3 / Real.exp s := fun Z h1 h2 => by
          have b0 := (contract (conj_U (hU υ hυ) h2) fun x y h => hs x y (wc_lt_wc_iff.1 h).1 (wc_lt_wc_iff.1 h).2).trans
            (mul_le_mul_of_nonneg_left ((hR0 (υ, Z) ⟨hυ, h1⟩).trans (le_abs_self _)) (Real.exp_pos _).le)
          have b1 := (hR1 k (.inl hk)).trans (le_abs_self _)
          have b2 := (hR1 k⁻¹ (.inr (by simpa using hk))).trans (le_abs_self _)
          have : 0 ≤ d1 ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) := norm_nonneg _
          rw [show (j g)⁻¹ * Z * j g = k⁻¹ * ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) * k by rw [eg]; group]
          calc _ ≤ _ := d1_conj k _
            _ ≤ n * (n * (|R1| * (Real.exp (-s) * |R0|)) * |R1|) := by gcongr
            _ = _ := by rw [hc3, Real.exp_neg]; ring
        simp only [MonoidHom.id_apply, map_inv, map_mul, dL, inv_inv]
        refine max_le ?_ (k1 _ (.inl hY) (mem_unipotentRadicalGL.1 Y.2))
        simpa [mul_assoc] using k1 (j Y.1)⁻¹ (.inr (by simpa using hY)) (mem_unipotentRadicalGL.1 (inv_mem Y.2))
      · obtain ⟨η, h1, Y, h2, w, h3, h4, h5, h6⟩ := hred _ ⟨u, hEK hu, rfl⟩
        have mkN : ∀ u, Rad (wc c0) u.val → ∃ y : ComapUnipotentRadical j c0, j y.1 = u := fun u hu =>
          let ⟨h, e⟩ := mk c0 u hu; ⟨⟨h, by rw [Subgroup.mem_comap, e]; exact mem_unipotentRadicalGL.2 hu⟩, e⟩
        obtain ⟨y1, y1Γ, e1⟩ := rat η
        obtain ⟨yY, eY⟩ := mkN Y (hTN Y h2).1
        obtain ⟨yw, ew⟩ := mkN w h4
        refine ⟨⟨y1, by rw [Subgroup.mem_comap, e1]; exact mem_unipotentRadicalGL.2 h1⟩, y1Γ, yY, by rwa [mem_setOf_eq, eY], yw,
          fun Y' hY' => Subtype.ext (emb.injective ?_), fun z => ?_, Subtype.ext (emb.injective ?_)⟩
        · simp only [Subgroup.coe_mul, map_mul, eY, ew]; exact fin_comm (hTN _ hY').2 h5
        · have h7 : pI (υ⁻¹ * w * υ) = 1 := by simp [h5]
          refine h3 υ hυ k hk (by simp [h5]) _ z ?_
          simp only [MonoidHom.id_apply, map_inv, map_mul, ew]
          rw [show (j g)⁻¹ * w * j g = k⁻¹ * ((aT τ)⁻¹ * ((υ⁻¹ * w * υ) * aT τ)) * k by rw [eg]; group,
            fin_comm (aT_F τ) h7, inv_mul_cancel_left]
        · simp only [Subgroup.coe_mul, map_mul, e1, eY, ew]; exact h6
    have Nb : N g ≤ B2 * Real.exp s ^ (n * p) := by
      refine (hB1 g υ hυ k hk τ _ (by positivity) hH eg).trans_eq ?_
      rw [Real.exp_add, Real.exp_nat_mul, mul_pow, ← pow_mul, mul_assoc]
    have hX : ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ * Real.exp s ^ J0 ≤ (b * c3 ^ J0) * (c3 / Real.exp s) ^ (J + 1) *
        (C0 * fundamentalDomainL2Norm μ S φ * N g ^ (1 / 2 : ℝ)) := by
      calc _ ≤ b * (c3 / Real.exp s) ^ ((J + 1) + J0) * (C0 * fundamentalDomainL2Norm μ S φ * N g ^ (1 / 2 : ℝ)) * Real.exp s ^ J0 := by gcongr
        _ = _ := algB _ _ _ _ ep _ _
    have ar := arith (t := 1) (a := Real.exp s) (r := 1 / 2) (C := C0 * fundamentalDomainL2Norm μ S φ) (c3 := c3) (c := n * p) (J := J + 1) (N := 0)
      (B1 := B2) one_pos (Real.one_le_exp s0) (N1 g) Nb (by positivity) c30 (by positivity) (by norm_num)
      (by push_cast at hJ ⊢; linarith) hX
    rw [pow_zero, mul_one, ← Real.exp_nat_mul] at ar
    · refine ar.trans_eq ?_
      ring
  choose! B' hB' using key
  obtain ⟨B3, h2⟩ := (Set.finite_range B').bddAbove
  refine ⟨max B3 (b * C0 * B2 ^ (1 / 2 : ℝ)), fun φ hφ g υ hυ τ d hd k hk ht hr eg => ?_⟩
  have kΩ : dU d * k ∈ Ω := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  have L0 : 0 ≤ fundamentalDomainL2Norm μ S φ := ENNReal.toReal_nonneg
  rcases comb (monoEquivOfFin ι rfl) (abs_nonneg c) (abs_nonneg r)
    (fun a b h => (neg_le_neg (le_abs_self c)).trans (ht a b h.le)) (hr.trans (le_abs_self r))
    with h | ⟨c0, hc0, s, s0, h3, h4⟩
  · refine ⟨0, le_rfl, fun i => by simpa using h i, ?_⟩
    have Nb : N g ≤ B2 := by
      have := hB1 g υ hυ _ kΩ τ D' hD0 h eg
      exact this
    have N0 : 0 ≤ N g := zero_le_one.trans (N1 g)
    have Hg := (Hc φ hφ.1 g _ (mul_nonneg (mul_nonneg C00 L0) (Real.rpow_nonneg N0 _)) (hC φ hφ.1 hφ.2.1 hφ.2.2.1 g)).1
    have e1 : N g ^ (1 / 2 : ℝ) ≤ B2 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow N0 Nb (by norm_num)
    have e2 : b * (C0 * fundamentalDomainL2Norm μ S φ * N g ^ (1 / 2 : ℝ)) ≤ b * (C0 * fundamentalDomainL2Norm μ S φ * B2 ^ (1 / 2 : ℝ)) := by gcongr
    simp only [mul_zero, Real.exp_zero, mul_one]
    refine (Hg.trans e2).trans ?_
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_max_right _ _) L0)
  · exact ⟨s, s0, h3, (hB' c0 hc0 φ hφ g υ hυ _ kΩ τ s eg s0 h3 h4).trans
      (mul_le_mul_of_nonneg_right ((h2 ⟨c0, rfl⟩).trans (le_max_left _ _)) L0)⟩
end GapDecayL2Bound
end AutomorphicCohomology
end
end
section
open NumberField Matrix Module MeasureTheory
open scoped Pointwise
open SimpleTraceFormula
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG isClosedEmbedding_jG aT)
open LocalHarmonicAnalysis.Red (IsUpperUnitriangularGL dU)
open LocallySymmetricDeRham.UpperTriangularParabolicGL2 (fundamentalDomainL2Norm fin_arith)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace CuspidalDecayBound
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
theorem aT_zero : (aT (0 : Fin N → ℝ) : GL (Fin N) (AdeleRingProduct K)) = 1 := by
  have := LocalHarmonicAnalysis.FlathNumberField.aT_add (R := LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (0 : Fin N → ℝ) 0
  rw [add_zero] at this
  exact left_eq_mul.1 this
theorem aT_pow (τ : Fin N → ℝ) (m : ℕ) : (aT (m • τ) : GL (Fin N) (AdeleRingProduct K)) = aT τ ^ m := by
  induction m with
  | zero => simp [aT_zero]
  | succ m ih => rw [succ_nsmul, LocalHarmonicAnalysis.FlathNumberField.aT_add, ih, pow_succ]
set_option maxHeartbeats 1000000 in
theorem convolution_exponential_decay (hn : 0 < N) (s : SimpleTraceFormula.Soft K N) {c : ℝ} (hc : 0 < c) [LG (AutomorphicRepresentationsGL.GA K (Fin N))]
    [Countable (Gam K N c)] (μ : Measure (AutomorphicRepresentationsGL.GA K (Fin N))) [IsTwoSidedHaarMeasure μ] (D : Set (AutomorphicRepresentationsGL.GA K (Fin N)))
    (hD : IsFundamentalDomain (Gam K N c) D μ) (a : ArchimedeanGL₄ K N → ℂ) (f : GF K N → ℂ) (ha : SmI a) (hf : IsLocallyConstantCompactSupport₂ f)
    {m : ℕ} (b : Fin m → AutomorphicRepresentationsGL.GA K (Fin N) → ℝ)
    (lip : ∀ Q : Set (AutomorphicRepresentationsGL.GA K (Fin N)), IsCompact Q → ∃ C, ∀ j x, ∀ q ∈ Q, |b j (x * q) - b j x| ≤ C)
    (B0 : ℝ) (hB0 : ∀ j, ∀ γ ∈ Gam K N c, b j γ ≤ B0) (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, ∀ φ ∈ SymplecticTransfer.C2 (Gam K N c) (AdelicUnipotentRadicals K N) μ D, ∀ g,
      ‖∫ x, a x.1 * f x.2 * φ (g * x) ∂μ‖ ≤ B * fundamentalDomainL2Norm μ D φ ∧
      ∀ j, ‖∫ x, a x.1 * f x.2 * φ (g * x) ∂μ‖ ≤ B * fundamentalDomainL2Norm μ D φ * Real.exp (-M * b j g) := by
  have := s.lgF
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin N)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin N) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  have hmem : ∀ γ ∈ Gam K N c, ∃ (η : GL (Fin N) K) (m : ℤ), γ = AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ η * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI c) ^ m :=
    fun γ h => let ⟨p, hp, _⟩ := (s.mem hn c hc γ).1 h; ⟨p.1, p.2, hp⟩
  obtain ⟨ω, E, c', r, hω, hE, hU, h4⟩ := CuspFormSmoothing.exists_siegel_decomposition_adelic hn χ P hc
  have g3 := fun c0 (_ : LocallyCompactSpace (LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical (LocalHarmonicAnalysis.FlathNumberField.jG (K := K) (ι := Fin N)) c0)) =>
    CuspFormSmoothing.exists_quotientMeasure_unipotent (Γ := Gam K N c) LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG (s.disc hn c hc) (CuspFormSmoothing.exists_mem_lattice_eq_rational χ c) c0
  have g4 := CuspFormSmoothing.kernel_smooth_testFunction_adelic (s.smoothInverse a ha).1 ha hf
  have g5 := CuspFormSmoothing.awA (A := a) s.tdF hf
  have g2 : ∀ {Ω : Set (AutomorphicRepresentationsGL.GA K (Fin N))}, IsCompact Ω → ∀ {ω Y : Set (GL (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K))},
      IsCompact ω → IsCompact Y → _ := fun {_} hΩ {_ _} hω hY => CuspFormSmoothing.countA hn χ hc hmem hΩ hω hY
  have hΩ := (hE.image LocalHarmonicAnalysis.Red.continuous_dU).mul P.cpt
  set Ω := dU '' E * (P.K : Set (GL (Fin N) (AdeleRingProduct K))) with hΩd
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin N => Set.Icc (-1 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_Icc
  have hA := hbox.image (LocalHarmonicAnalysis.FlathNumberField.aT_cont (R := LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin N))
  obtain ⟨Cq, hCq⟩ := lip _ (isClosedEmbedding_jG.isCompact_preimage ((hω.union hΩ).union hA))
  set c1 := |Cq| with hc1
  have c10 : 0 ≤ c1 := abs_nonneg _
  have hq : ∀ j x, ∀ q, jG q ∈ (ω ∪ Ω) ∪ aT '' (Set.pi Set.univ fun _ : Fin N => Set.Icc (-1 : ℝ) 1) →
      |b j (x * q) - b j x| ≤ c1 := fun j x q h => (hCq j x q h).trans (le_abs_self _)
  set n : ℝ := ((Fintype.card (Fin N) : ℕ) : ℝ) with hnn
  set D' : ℝ := |r| + n * (2 * n * |c'|) with hD'
  have n0 : 0 ≤ n := by positivity
  have D0 : 0 ≤ D' := by positivity
  obtain ⟨J0, hJ0⟩ := exists_nat_ge (M * (n * c1))
  have : NeZero (Fintype.card (Fin N)) := ⟨by simp; omega⟩
  obtain ⟨M', hM'⟩ := GapDecayL2Bound.bound_linear_L2_norm_decay (D := LocalHarmonicAnalysis.FlathNumberField.adK χ) (j := LocalHarmonicAnalysis.FlathNumberField.jG (K := K) (ι := Fin N)) P μ hD
    (fun c0 hc0 => CuspFormSmoothing.nh_jG_of_exists_lt c0 hc0) LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG c' r hω hE hU g2 (fun c0 _ => g3 c0 inferInstance) CuspFormSmoothing.mkA (CuspFormSmoothing.exists_mem_lattice_eq_rational χ c) g4 g5 J0
  set C0 : ℝ := B0 + (D' + 4) * c1 with hC0
  refine ⟨|M'| * Real.exp |M * C0|, fun φ hφ g => ?_⟩
  obtain ⟨γ, hγ, υ, hυ, t, dd, hdd, k, hk, ht, hr, e1⟩ := h4 g
  have eφ : ∫ x, a x.1 * f x.2 * φ (g * x) ∂μ = LocalHarmonicAnalysis.CuspFormDecay.cv μ (fun x => a x.1 * f x.2) φ (γ * g) := by
    simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, mul_assoc, hφ.2.1 γ hγ]
  obtain ⟨s', s0, hts, hB⟩ := hM' φ hφ (γ * g) υ hυ t dd hdd k hk ht hr e1
  rw [← eφ] at hB
  have hbd : ∀ j, b j g ≤ C0 + n * c1 * s' := fun j => by
    set mm : ℕ := ⌈D' + n * s'⌉₊ + 1 with hmm
    have x0 : 0 ≤ D' + n * s' := by positivity
    have mm1 : (mm : ℝ) ≤ D' + n * s' + 2 := by
      have := Nat.ceil_lt_add_one x0
      rw [hmm]; push_cast; linarith
    have mm2 : D' + n * s' ≤ mm := by
      rw [hmm]; push_cast; linarith [Nat.le_ceil (D' + n * s')]
    have mp : (0 : ℝ) < mm := by rw [hmm]; positivity
    set τ : Fin N → ℝ := fun i => t i / mm with hτ
    have eτ : mm • τ = t := by
      funext i
      simp only [Pi.smul_apply, hτ, nsmul_eq_mul]
      field_simp
    have hτb : τ ∈ Set.pi Set.univ fun _ : Fin N => Set.Icc (-1 : ℝ) 1 := fun i _ => by
      have h1 : |t i| ≤ mm := (hts i).trans mm2
      have h2 := abs_le.1 h1
      simp only [hτ, Set.mem_Icc]
      constructor
      · rw [le_div_iff₀ mp]; linarith
      · rw [div_le_iff₀ mp]; linarith
    set A : AutomorphicRepresentationsGL.GA K (Fin N) := tG (aT τ)
    set U : AutomorphicRepresentationsGL.GA K (Fin N) := tG υ
    set Y : AutomorphicRepresentationsGL.GA K (Fin N) := tG (dU dd * k)
    have hx : γ * g = U * A ^ mm * Y := by
      apply isClosedEmbedding_jG.injective
      rw [e1, map_mul, map_mul, map_pow, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, ← aT_pow, eτ]
    have eg : g = γ⁻¹ * U * A ^ mm * Y := by
      rw [show γ⁻¹ * U * A ^ mm * Y = γ⁻¹ * (U * A ^ mm * Y) by simp only [mul_assoc], ← hx, inv_mul_cancel_left]
    have qU : jG U ∈ (ω ∪ Ω) ∪ aT '' (Set.pi Set.univ fun _ : Fin N => Set.Icc (-1 : ℝ) 1) := by
      rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]; exact .inl (.inl hυ)
    have qY : jG Y ∈ (ω ∪ Ω) ∪ aT '' (Set.pi Set.univ fun _ : Fin N => Set.Icc (-1 : ℝ) 1) := by
      rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]; exact .inl (.inr ⟨_, ⟨dd, hdd, rfl⟩, k, hk, rfl⟩)
    have qA : jG A ∈ (ω ∪ Ω) ∪ aT '' (Set.pi Set.univ fun _ : Fin N => Set.Icc (-1 : ℝ) 1) := by
      rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]; exact .inr ⟨τ, hτb, rfl⟩
    have w1 := (abs_le.1 (hq j γ⁻¹ U qU)).2
    have w2 := LatticeHeightWordBound.word (h := b j) (Q := jG ⁻¹' ((ω ∪ Ω) ∪ aT '' (Set.pi Set.univ fun _ : Fin N => Set.Icc (-1 : ℝ) 1)))
      (c := c1) (fun x q h => hq j x q h) qA (γ⁻¹ * U) mm
    have w3 := (abs_le.1 (hq j (γ⁻¹ * U * A ^ mm) Y qY)).2
    have w0 := hB0 j _ (inv_mem hγ)
    rw [← eg] at w3
    have w4 : (mm : ℝ) * c1 ≤ (D' + n * s' + 2) * c1 := mul_le_mul_of_nonneg_right mm1 c10
    rw [hC0]
    nlinarith
  have L0 : 0 ≤ fundamentalDomainL2Norm μ D φ := ENNReal.toReal_nonneg
  have hb : ∀ j, M * b j g ≤ |M * C0| + J0 * s' := fun j => by
    have e1 : M * b j g ≤ M * (C0 + n * c1 * s') := mul_le_mul_of_nonneg_left (hbd j) hM
    have e2 : (M * (n * c1)) * s' ≤ J0 * s' := mul_le_mul_of_nonneg_right hJ0 s0
    have e3 := le_abs_self (M * C0)
    nlinarith
  have m0 : 0 ≤ (J0 : ℝ) * s' := by positivity
  by_cases hm : Nonempty (Fin m)
  · obtain ⟨j0⟩ := hm
    exact ⟨(fin_arith hB (norm_nonneg _) m0 L0 (hb j0)).1, fun j => (fin_arith hB (norm_nonneg _) m0 L0 (hb j)).2⟩
  · refine ⟨?_, fun j => absurd ⟨j⟩ hm⟩
    exact (fin_arith (ε := 0) (b := 0) hB (norm_nonneg _) m0 L0 (by simpa using by positivity)).1
end CuspidalDecayBound
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace MatrixFamilyEntries
def matrixFamilyOfEntries (I : Type) (N : ℕ) : (I → Fin N → Fin N → ℂ) →ₗ[ℝ] (I → Matrix (Fin N) (Fin N) ℂ) where
  toFun M i := Matrix.of (M i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end MatrixFamilyEntries
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
set_option maxHeartbeats 2000000 in
theorem czDec_holds : GeneralLinearCuspStatements.CuspFormHeightDecay := by
  intro hG hD1 hD2 E _ _ n _ _ d hLie C hb a f hc ha hf N0 hN0
  have hL : ContDiff ℝ (⊤ : ℕ∞) (MatrixFamilyEntries.matrixFamilyOfEntries (AutomorphicRepresentationsGL.CP E) (n + 1)) :=
    (LinearMap.toContinuousLinearMap (MatrixFamilyEntries.matrixFamilyOfEntries (AutomorphicRepresentationsGL.CP E) (n + 1))).contDiff
  have sa : SmI fun x : SimpleTraceFormula.ArchimedeanGL₄ E (n + 1) => a (UnitaryBaseChange.MatrixLatticeDatum.eI (A0 E n) 1 x) := by
    refine UnitaryBaseChange.SmoothedCuspFormBound.smooth_comp_archCoordinates (A0 E n) 1 hc fun x => ?_
    obtain ⟨F, hF, ev⟩ := ha x
    exact ⟨F ∘ MatrixFamilyEntries.matrixFamilyOfEntries (AutomorphicRepresentationsGL.CP E) (n + 1), hF.comp hL, ev.mono fun y hy => by
      rw [hy]
      rfl⟩
  have sf : IsLocallyConstantCompactSupport₂ fun x => f ((e0 E (n + 1)).symm x) :=
    ⟨hf.1.comp_continuous (e0 E (n + 1)).symm.continuous, hf.2.comp_homeomorph (e0 E (n + 1)).symm.toHomeomorph⟩
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  obtain ⟨B0, hB0⟩ := LatticeHeightWordBound.heights_uniformly_bddAbove_on_lattice C
  have lip : ∀ Q : Set (AutomorphicRepresentationsGL.GA E (Fin (n + 1))), IsCompact Q → ∃ c, ∀ j x, ∀ q ∈ Q,
      |C.b j (d.g.e (x * q)) - C.b j (d.g.e x)| ≤ c := fun Q hQ => by
    obtain ⟨c, hc⟩ := C.lip (d.g.e '' Q) (hQ.image d.g.e.continuous)
    refine ⟨c, fun j x q hq => ?_⟩
    rw [map_mul]
    exact hc j _ _ ⟨q, hq, rfl⟩
  obtain ⟨B, H⟩ := CuspidalDecayBound.convolution_exponential_decay (K := E) (Nat.succ_pos n) d.hS (c := Real.log 2) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos d.μ d.D (d.hD _) _ _ sa sf
    (fun j y => C.b j (d.g.e y)) lip B0 (fun j γ hγ => hB0 j _ (Subgroup.mem_map.2 ⟨γ, hγ, rfl⟩)) N0 hN0
  refine ⟨B, fun φ y => ?_⟩
  obtain ⟨h1, h2⟩ := H φ.1 φ.2 y
  rw [EisensteinContinuation.N.norm_hilbertEmbedding]
  exact ⟨h1, h2⟩
end AutomorphicCohomology
end
end
section
open Module Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace RankConvexity
section gr
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
theorem gray_eq_of_lattice_iso (D D' : Submodule K V → ℝ) (e : Submodule K V ≃o Submodule K V)
    (hr : ∀ U, finrank K (e U) = finrank K U) (hD : ∀ U, D' U = D (e U)) (W : Submodule K V) :
    gray D' W = gray D (e W) := by
  have s : ∀ U U' : Submodule K V, slope D' U U' = slope D (e U) (e U') := fun U U' => by
    simp only [slope, hD, hr]
  unfold gray
  congr 2
  · ext y
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨e U, e.lt_iff_lt.2 hU, (s U W).symm⟩
    · rintro ⟨U, hU, rfl⟩
      refine ⟨e.symm U, ?_, ?_⟩
      · show e.symm U < W
        rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hU
      · show slope D' (e.symm U) W = _
        rw [s, e.apply_symm_apply]
  · ext y
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨e U, e.lt_iff_lt.2 hU, (s W U).symm⟩
    · rintro ⟨U, hU, rfl⟩
      refine ⟨e.symm U, ?_, ?_⟩
      · show W < e.symm U
        rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hU
      · show slope D' W (e.symm U) = _
        rw [s, e.apply_symm_apply]
end gr
section flag
variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
theorem rk_img {b : ℕ → V} {m : ℕ} (h : LinearIndepOn K b (↑(Finset.range m) : Set ℕ)) :
    finrank K (Submodule.span K (b '' (↑(Finset.range m) : Set ℕ))) = m := by
  have e := finrank_span_eq_card (R := K) h
  rw [Set.image_eq_range]
  exact e.trans (by simp)
theorem flag_step (s : Finset ι) (r : ι → ℕ) (F : ι → Submodule K V)
    (hr : ∀ i ∈ s, finrank K (F i) = r i)
    (hc : ∀ i ∈ s, ∀ i' ∈ s, r i ≤ r i' → F i ≤ F i') (m : ℕ) (hm : m ≤ finrank K V) :
    ∃ b : ℕ → V, LinearIndepOn K b (↑(Finset.range m) : Set ℕ) ∧
      (∀ i ∈ s, r i ≤ m → Submodule.span K (b '' (↑(Finset.range (r i)) : Set ℕ)) = F i) ∧
      (∀ i ∈ s, m ≤ r i → Submodule.span K (b '' (↑(Finset.range m) : Set ℕ)) ≤ F i) := by
  induction m with
  | zero =>
    refine ⟨0, by simp, fun i hi h => ?_, fun i hi h => by simp⟩
    have h0 : r i = 0 := by omega
    have : F i = ⊥ := Submodule.finrank_eq_zero.1 (by rw [hr i hi, h0])
    rw [this, h0]; simp
  | succ m ih =>
    obtain ⟨b, hb, h1, h2⟩ := ih (by omega)
    obtain ⟨G, hG, hGF⟩ : ∃ G : Submodule K V, m + 1 ≤ finrank K G ∧ ∀ i ∈ s, m + 1 ≤ r i → G ≤ F i := by
      by_cases hne : (s.filter fun i => m + 1 ≤ r i).Nonempty
      · obtain ⟨i0, h0, hmin⟩ := Finset.exists_min_image _ r hne
        obtain ⟨h0s, h0m⟩ := Finset.mem_filter.1 h0
        refine ⟨F i0, by rw [hr i0 h0s]; exact h0m, fun i hi him => ?_⟩
        exact hc i0 h0s i hi (hmin i (Finset.mem_filter.2 ⟨hi, him⟩))
      · refine ⟨⊤, by rw [finrank_top]; exact hm, fun i hi him => ?_⟩
        exact absurd ⟨i, Finset.mem_filter.2 ⟨hi, him⟩⟩ hne
    obtain ⟨v, hvG, hv⟩ : ∃ v ∈ G, v ∉ Submodule.span K (b '' (↑(Finset.range m) : Set ℕ)) := by
      by_contra hcon
      push Not at hcon
      have := Submodule.finrank_mono (show G ≤ _ from hcon)
      rw [rk_img hb] at this
      omega
    set b' := Function.update b m v with hb'
    have img : ∀ k ≤ m, b' '' (↑(Finset.range k) : Set ℕ) = b '' (↑(Finset.range k) : Set ℕ) := fun k hk =>
      Set.image_congr fun a ha => by
        have : a ≠ m := by
          have : a < k := by simpa using ha
          omega
        simp [hb', this]
    have ins : (↑(Finset.range (m + 1)) : Set ℕ) = insert m (↑(Finset.range m) : Set ℕ) := by
      ext a; simp
    have nm : m ∉ (↑(Finset.range m) : Set ℕ) := by simp
    have bm : b' m = v := by simp [hb']
    have li : LinearIndepOn K b' (↑(Finset.range (m + 1)) : Set ℕ) := by
      rw [ins, linearIndepOn_insert nm]
      refine ⟨hb.congr fun a ha => ?_, ?_⟩
      · have : a ≠ m := by
          have : a < m := by simpa using ha
          omega
        simp [hb', this]
      · rw [img m le_rfl, bm]; exact hv
    have up : ∀ i ∈ s, m + 1 ≤ r i → Submodule.span K (b' '' (↑(Finset.range (m + 1)) : Set ℕ)) ≤ F i := by
      intro i hi him
      rw [ins, Set.image_insert_eq, Submodule.span_le, bm, img m le_rfl]
      rintro _ (rfl | hx)
      · exact hGF i hi him hvG
      · exact h2 i hi (by omega) (Submodule.subset_span hx)
    refine ⟨b', li, fun i hi him => ?_, up⟩
    rcases Nat.lt_or_ge (r i) (m + 1) with hlt | hge
    · rw [img _ (by omega)]; exact h1 i hi (by omega)
    · have e : r i = m + 1 := by omega
      rw [e]
      refine Submodule.eq_of_le_of_finrank_eq (up i hi hge) ?_
      rw [rk_img li, hr i hi, e]
end flag
section std
variable {K ι : Type} [Field K] {N : ℕ}
theorem mem_std {i : ℕ} {v : Fin N → K} (h : v ∈ TwistedTraceFormula.C.standardFlagSubspace K N i) (a : Fin N) (ha : i ≤ a) : v a = 0 := by
  unfold TwistedTraceFormula.C.standardFlagSubspace at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    have : c ≠ a := fun e => by
      have : (c : ℕ) < i := hc
      rw [e] at this; omega
    simp [this.symm]
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]
theorem single_mem {i : ℕ} (c : Fin N) (h : (c : ℕ) < i) : (Pi.single c (1 : K) : Fin N → K) ∈ TwistedTraceFormula.C.standardFlagSubspace K N i :=
  Submodule.subset_span ⟨c, h, rfl⟩
theorem flag_GL (s : Finset ι) (r : ι → ℕ) (F : ι → Submodule K (Fin N → K))
    (hr : ∀ i ∈ s, finrank K (F i) = r i)
    (hc : ∀ i ∈ s, ∀ i' ∈ s, r i ≤ r i' → F i ≤ F i') :
    ∃ η : GL (Fin N) K, ∀ i ∈ s, (TwistedTraceFormula.C.standardFlagSubspace K N (r i)).map (Matrix.toLin' η.val) = F i := by
  have fr : finrank K (Fin N → K) = N := Module.finrank_fin_fun K
  obtain ⟨b, hb, h1, -⟩ := flag_step s r F hr hc N fr.ge
  let A : Matrix (Fin N) (Fin N) K := Matrix.of fun a c => b c a
  have col : ∀ c : Fin N, A.mulVec (Pi.single c 1) = b c := fun c => by
    funext a
    simp [A, Matrix.mulVec_single]
  have li : LinearIndependent K A.col := by
    have : LinearIndependent K fun c : Fin N => b c := by
      have := hb.comp (fun c : Fin N => (⟨c, by simp⟩ : (↑(Finset.range N) : Set ℕ)))
        (fun c c' e => Fin.ext (congrArg Subtype.val e))
      exact this
    have e : A.col = fun c : Fin N => b c := by
      funext c a; rfl
    rw [e]; exact this
  have u : IsUnit A := Matrix.linearIndependent_cols_iff_isUnit.1 li
  obtain ⟨η, hη⟩ := u
  refine ⟨η, fun i hi => ?_⟩
  have hN : r i ≤ N := calc
    r i = finrank K (F i) := (hr i hi).symm
    _ ≤ finrank K (Fin N → K) := Submodule.finrank_le _
    _ = N := fr
  rw [← h1 i hi hN, TwistedTraceFormula.C.standardFlagSubspace, Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨c, by simpa using hc, ?_⟩
    rw [Matrix.toLin'_apply, hη, col]
  · rintro ⟨c, hc, rfl⟩
    have hc' : c < r i := by simpa using hc
    refine ⟨_, ⟨⟨c, by omega⟩, hc', rfl⟩, ?_⟩
    rw [Matrix.toLin'_apply, hη, col]
end std
theorem conv_le (e : ℕ → ℝ) (N : ℕ) (h0 : e 0 = 0) (hN : e N = 0)
    (hc : ∀ k, 1 ≤ k → k < N → 2 * e k ≤ e (k - 1) + e (k + 1)) : ∀ k ≤ N, e k ≤ 0 := by
  have a : ∀ k, k < N → ((k : ℝ) + 1) * e k ≤ k * e (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      have i := ih (by omega)
      have c := hc (k + 1) (by omega) hk
      simp only [Nat.add_sub_cancel] at c
      push_cast
      nlinarith [show (0 : ℝ) ≤ k by positivity]
  have b : ∀ t, t ≤ N → e (N - t) ≤ 0 := by
    intro t
    induction t with
    | zero => intro _; simp [hN]
    | succ t ih =>
      intro ht
      have i := ih (by omega)
      have c := a (N - (t + 1)) (by omega)
      have e1 : N - (t + 1) + 1 = N - t := by omega
      rw [e1] at c
      have p : (0 : ℝ) ≤ ((N - (t + 1) : ℕ) : ℝ) := by positivity
      have : ((((N - (t + 1) : ℕ) : ℝ)) + 1) * e (N - (t + 1)) ≤ 0 := c.trans (mul_nonpos_of_nonneg_of_nonpos p i)
      by_contra hcon
      push Not at hcon
      have : 0 < ((((N - (t + 1) : ℕ) : ℝ)) + 1) * e (N - (t + 1)) := by positivity
      linarith
  intro k hk
  have := b (N - k) (by omega)
  rwa [show N - (N - k) = k by omega] at this
theorem diff_le (q : ℕ → ℝ) (N : ℕ) (T : ℝ) (hT : 0 ≤ T) (h0 : q 0 = 0) (hN : q N = 0)
    (hg : ∀ k, 1 ≤ k → k < N → 2 * q k - q (k - 1) - q (k + 1) ≤ T) : ∀ k ≤ N, q k ≤ T * (N : ℝ) ^ 2 := by
  intro k hk
  have c := conv_le (fun k => q k - T * ((k : ℝ) * ((N : ℝ) - k)) / 2) N (by simp [h0]) (by simp [hN]) (fun k h1 h2 => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have := hg (m + 1) h1 h2
    simp only [Nat.add_sub_cancel] at this ⊢
    push_cast
    nlinarith) k hk
  have c' : q k - T * ((k : ℝ) * ((N : ℝ) - k)) / 2 ≤ 0 := c
  have k0 : (0 : ℝ) ≤ k := by positivity
  have kN : (k : ℝ) ≤ N := by exact_mod_cast hk
  have : (k : ℝ) * ((N : ℝ) - k) ≤ (N : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hT, mul_nonneg hT (mul_nonneg k0 (sub_nonneg.2 kN))]
end RankConvexity
end AutomorphicCohomology
end
end
section
open scoped Matrix
open NumberField Matrix Module
open TwistedTraceFormula.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace FlagLinearMap
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
def lq (η : GL (Fin N) E) : (Fin N → E) ≃ₗ[E] (Fin N → E) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' (η⁻¹).val) (Matrix.toLin' η.val)
    (by rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one])
theorem lq_apply (η : GL (Fin N) E) (v : Fin N → E) : lq η v = (η⁻¹).val *ᵥ v := rfl
theorem lq_symm (η : GL (Fin N) E) (v : Fin N → E) : (lq η).symm v = η.val *ᵥ v := rfl
theorem rk_lq (η : GL (Fin N) E) (W : Submodule E (Fin N → E)) : finrank E (W.map (lq η).toLinearMap) = finrank E W :=
  LinearEquiv.finrank_map_eq (lq η) W
theorem deg_rat (d1 : DegreeInvariance) (η : GL (Fin N) E) (y : AutomorphicRepresentationsGL.GA E (Fin N)) (W : Submodule E (Fin N → E)) :
    deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * y) W = deg y (W.map (lq η).toLinearMap) := by
  have h := (d1 E N y).2.1 η (W.map (lq η).toLinearMap)
  have e : (W.map (lq η).toLinearMap).map (Matrix.toLin' η.val) = W := by
    rw [← Submodule.map_comp]
    have : (Matrix.toLin' η.val).comp (lq η).toLinearMap = LinearMap.id := by
      exact LinearMap.ext fun v => (lq η).symm_apply_apply v
    rw [this, Submodule.map_id]
  rwa [e] at h
theorem gray_deg_ratG_mul (d1 : DegreeInvariance) (η : GL (Fin N) E) (y : AutomorphicRepresentationsGL.GA E (Fin N)) (W : Submodule E (Fin N → E)) :
    gray (deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * y)) W = gray (deg y) (W.map (lq η).toLinearMap) :=
  RankConvexity.gray_eq_of_lattice_iso _ _ (Submodule.orderIsoMapComap (lq η)) (fun U => rk_lq η U) (fun U => deg_rat d1 η y U) W
theorem gray_deg_sc2_mul (hG : GraysonHeightProperties) (d1 : DegreeInvariance) (d2 : DegreeSupermodularNorthcott) (y : AutomorphicRepresentationsGL.GA E (Fin N)) (z : ℤ) (W : Submodule E (Fin N → E))
    (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) : gray (deg (sc2 E z * y)) W = gray (deg y) W :=
  (hG E (Fin N → E) (adelicDegreeFunction d2 y) (adelicDegreeFunction d2 (sc2 E z * y))).2.2.2.1 (z * AntidiagonalForm.dK E) (fun U => by
    show deg _ U = deg _ U + _
    rw [AntidiagonalForm.deg_sc]; ring) W h0 h1
theorem pol_le (hG : GraysonHeightProperties) (d2 : DegreeSupermodularNorthcott) (hN : 1 ≤ N) (y : AutomorphicRepresentationsGL.GA E (Fin N)) (T : ℝ) (hT : 0 ≤ T)
    (h : ∀ W : Submodule E (Fin N → E), W ≠ ⊥ → W ≠ ⊤ → gray (deg y) W ≤ T) (k : ℕ) (h1 : 1 ≤ k) (h2 : k < N) :
    pol d2 y k ≤ T * (N : ℝ) ^ 2 := by
  have fr : finrank E (Fin N → E) = N := Module.finrank_fin_fun E
  obtain ⟨p0, pN, -, -, -⟩ := hn1 E _ (adelicDegreeFunction d2 y)
  rw [fr] at pN
  have gp := (hG E (Fin N → E) (adelicDegreeFunction d2 y) (adelicDegreeFunction d2 y)).2.2.2.2 T hT h
  have N0 : (N : ℝ) ≠ 0 := by
    have : 0 < N := hN
    positivity
  refine RankConvexity.diff_le (fun k => pol d2 y k) N T hT ?_ ?_ (fun k a b => ?_) k h2.le
  · simp only [pol]
    rw [p0]; simp
  · simp only [pol]
    rw [pN]
    show deg y ⊤ - _ = 0
    rw [div_self N0]; ring
  · have := gp k a (by rwa [fr])
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    unfold DegF.gap at this
    simp only [pol, Nat.add_sub_cancel] at this ⊢
    push_cast
    have e : (2 * ((m : ℝ) + 1) / N - (m : ℝ) / N - ((m : ℝ) + 1 + 1) / N) = 0 := by
      field_simp; ring
    linear_combination this - deg y ⊤ * e
theorem exists_set_ratG_mul_mem_of_gray_le (hG : GraysonHeightProperties) (d1 : DegreeInvariance) (d2 : DegreeSupermodularNorthcott) (hN : 1 ≤ N) (T : ℝ) : ∃ Ω : Set (AutomorphicRepresentationsGL.GA E (Fin N)), IsCompact Ω ∧
    ∀ x : AutomorphicRepresentationsGL.GA E (Fin N), (∀ W : Submodule E (Fin N → E), W ≠ ⊥ → W ≠ ⊤ → gray (deg x) W ≤ T) →
      ∃ (η : GL (Fin N) E) (z : ℤ), AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * (sc2 E z * x) ∈ Ω := by
  have N0 : (0 : ℝ) < N := by
    have : 0 < N := hN
    positivity
  have dp : 0 < AntidiagonalForm.dK E := LocallySymmetricDeRham.UpperTriangularParabolicGL2.zero_lt_dK
  set L : ℝ := N * AntidiagonalForm.dK E with hL
  have Lp : 0 < L := by positivity
  set T0 := max T 0 with hT0
  have t0 : 0 ≤ T0 := le_max_right _ _
  have c0 : 0 ≤ T0 * (N : ℝ) ^ 2 := by positivity
  obtain ⟨Ω, hΩ, hc⟩ := cpt d1 E N d2 (T0 * (N : ℝ) ^ 2 + L) hN
  refine ⟨Ω, hΩ, fun x hx => ?_⟩
  set z : ℤ := -⌊deg x ⊤ / L⌋ with hz
  have rt : (finrank E (⊤ : Submodule E (Fin N → E)) : ℝ) = N := by
    rw [finrank_top, Module.finrank_fin_fun]
  have d : deg (sc2 E z * x) ⊤ = L * Int.fract (deg x ⊤ / L) := by
    rw [AntidiagonalForm.deg_sc, rt, Int.fract, hz, mul_sub, mul_div_cancel₀ _ Lp.ne', hL]
    push_cast
    ring
  have f0 := Int.fract_nonneg (deg x ⊤ / L)
  have f1 := Int.fract_lt_one (deg x ⊤ / L)
  obtain ⟨γ, hγ⟩ := hc (sc2 E z * x) (fun k h1 h2' => by
      have := pol_le hG d2 hN (sc2 E z * x) T0 t0 (fun W a b => by
        rw [gray_deg_sc2_mul hG d1 d2 x z W a b]; exact (hx W a b).trans (le_max_left _ _)) k h1 h2'
      linarith) (by rw [d]; positivity) (by rw [d]; nlinarith)
  exact ⟨γ, z, hγ⟩
theorem blockTriangular_of_mulVec_mem {i : ℕ} {A : Matrix (Fin N) (Fin N) E} (h : ∀ v ∈ standardFlagSubspace E N i, A *ᵥ v ∈ standardFlagSubspace E N i) :
    A.BlockTriangular (fun x : Fin N => decide (i ≤ x.val)) := by
  intro a c hlt
  have hc : (c : ℕ) < i := by
    by_contra hn
    have : decide (i ≤ c.val) = true := by simpa using hn
    have hlt' : decide (i ≤ c.val) < decide (i ≤ a.val) := hlt
    rw [this] at hlt'
    exact absurd hlt' (by simp)
  have ha : i ≤ (a : ℕ) := by
    by_contra hn
    have : decide (i ≤ a.val) = false := by simpa using hn
    have hlt' : decide (i ≤ c.val) < decide (i ≤ a.val) := hlt
    rw [this] at hlt'
    exact absurd hlt' (by simp)
  have := RankConvexity.mem_std (h _ (RankConvexity.single_mem (K := E) c hc)) a ha
  simpa [Matrix.mulVec_single] using this
theorem blockTriangular_and_inv_of_stabilizes {i : ℕ} (η : GL (Fin N) E) (h : (standardFlagSubspace E N i).map (lq η).toLinearMap = standardFlagSubspace E N i) :
    η.val.BlockTriangular (fun x : Fin N => decide (i ≤ x.val)) ∧
      (η⁻¹).val.BlockTriangular (fun x : Fin N => decide (i ≤ x.val)) := by
  constructor
  · refine blockTriangular_of_mulVec_mem fun v hv => ?_
    rw [← h] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have : η.val *ᵥ ((lq η).toLinearMap w) = w := (lq η).symm_apply_apply w
    rwa [this]
  · refine blockTriangular_of_mulVec_mem fun v hv => ?_
    rw [← h]
    exact ⟨v, hv, rfl⟩
theorem flag_lq {ι : Type} (s : Finset ι) (r : ι → ℕ) (F : ι → Submodule E (Fin N → E))
    (hr : ∀ i ∈ s, finrank E (F i) = r i) (hc : ∀ i ∈ s, ∀ i' ∈ s, r i ≤ r i' → F i ≤ F i') :
    ∃ ζ : GL (Fin N) E, ∀ i ∈ s, (standardFlagSubspace E N (r i)).map (lq ζ).toLinearMap = F i := by
  obtain ⟨η, h⟩ := RankConvexity.flag_GL s r F hr hc
  refine ⟨η⁻¹, fun i hi => ?_⟩
  rw [← h i hi]
  congr 1
end FlagLinearMap
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter Module Matrix
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula UnitaryBaseChange TwistedTraceFormula.C
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0 eH)
open LocallySymmetricDeRham (latticeImage)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace HeightReduction
open GeneralLinearCuspStatements FlagLinearMap
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem sc2_eq {N : ℕ} (z : ℤ) : sc2 E (N := N) z = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ z := by
  have e : Complex.exp ((Real.log 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  refine Prod.ext (Prod.ext (funext fun w => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) (funext fun w => ?_)) ?_
  · have e1 : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin N)).1.2 w =
        GeneralLinearGroup.scalar (Fin N) (Units.mk0 (2 : ℂ) two_ne_zero) := by
      exact congrArg (GeneralLinearGroup.scalar (Fin N)) (Units.ext e)
    show (Units.mk0 (2 : ℂ) two_ne_zero ^ z) • (1 : GL (Fin N) ℂ) = ((AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin N)).1.2 w) ^ z
    rw [e1, ← map_zpow, LocallySymmetricDeRham.UpperTriangularParabolicGL2.scal_eq]
  · show (1 : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = ((AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin N)).2) ^ z
    have e2 : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin N)).2 = 1 := map_one (GeneralLinearGroup.scalar (Fin N))
    rw [e2, _root_.one_zpow]
abbrev gE (η : GL (Fin (n + 1)) E) (m : ℤ) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) := AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ m
theorem rk_ne {W : Submodule E (Fin (n + 1) → E)} {r : ℕ} (h : finrank E W = r) (h1 : 1 ≤ r) (h2 : r < n + 1) : W ≠ ⊥ ∧ W ≠ ⊤ := by
  constructor
  · rintro rfl
    rw [finrank_bot] at h; omega
  · rintro rfl
    rw [finrank_top, Module.finrank_fin_fun] at h; omega
theorem grayson_deg_rational_mul (hG : GraysonHeightProperties) (d1 : DegreeInvariance) (d2 : DegreeSupermodularNorthcott) (η : GL (Fin (n + 1)) E) (m : ℤ) (y : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))
    {W : Submodule E (Fin (n + 1) → E)} (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) :
    gray (deg (gE η m * y)) W = gray (deg y) (W.map (lq η).toLinearMap) := by
  have e : gE η m * y = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * (sc2 E m * y) := by rw [sc2_eq, mul_assoc]
  have r := rk_lq η W
  have a0 : W.map (lq η).toLinearMap ≠ ⊥ := fun h => h0 ((map_eq_bot_iff (Submodule.orderIsoMapComap (lq η))).1 h)
  have a1 : W.map (lq η).toLinearMap ≠ ⊤ := fun h => h1 ((map_eq_top_iff (Submodule.orderIsoMapComap (lq η))).1 h)
  rw [e, gray_deg_ratG_mul d1, gray_deg_sc2_mul hG d1 d2 y m _ a0 a1]
theorem rk_s (j : Fin n) : finrank E (standardFlagSubspace E (n + 1) (j.val + 1)) = j.val + 1 := Ch.rk_std (by omega)
theorem ht_gam (hG : GraysonHeightProperties) (d1 : DegreeInvariance) (d2 : DegreeSupermodularNorthcott) (j : Fin n) (η : GL (Fin (n + 1)) E) (m : ℤ) (x : GiN E n × GfN E n) :
    ht j (eH E n (gE η m) * x) = gray (deg ((eH E n).symm x)) ((standardFlagSubspace E (n + 1) (j.val + 1)).map (lq η).toLinearMap) := by
  obtain ⟨a, b⟩ := rk_ne (rk_s (E := E) j) (by omega) (by omega)
  unfold ht
  have e : (eH E n).symm (eH E n (gE η m) * x) = gE η m * (eH E n).symm x := by
    rw [map_mul, ContinuousMulEquiv.symm_apply_apply]
  rw [e]
  exact grayson_deg_rational_mul hG d1 d2 η m _ a b
section lat
variable [LG (GiN E n)] [LG (GfN E n)] (d : UnitaryTraceFormula.LatticeDatumChoices E n)
theorem gam_cases {γ : GiN E n × GfN E n} (hγ : γ ∈ latticeImage d.g) : ∃ (η : GL (Fin (n + 1)) E) (m : ℤ), γ = eH E n (gE η m) := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hγ
  obtain ⟨p, rfl⟩ := Soft.mem_Gam.1 hh
  exact ⟨p.1, p.2, rfl⟩
theorem gE_mem (η : GL (Fin (n + 1)) E) (m : ℤ) : eH E n (gE η m) ∈ latticeImage d.g :=
  Subgroup.mem_map.2 ⟨gE η m, Soft.mem_Gam.2 ⟨(η, m), rfl⟩, rfl⟩
end lat
theorem gam_par {i : ℕ} (η : GL (Fin (n + 1)) E) (m : ℤ)
    (h : (standardFlagSubspace E (n + 1) i).map (lq η).toLinearMap = standardFlagSubspace E (n + 1) i) (c : (A0 E n).I) :
    (eH E n (gE η m)).1 c ∈ parJ ℂ (n + 1) i := by
  have e : (eH E n (gE η m)).1 c = (A0 E n).gl c η * GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ m := by
    rw [map_mul, UnitaryTraceFormula.adelicEquiv_rational, UnitaryTraceFormula.MatrixAlgebraLatticeDatum.adelicEquiv_scalar_two_zpow]; rfl
  rw [e]
  refine mul_mem ?_ (zpow_mem ?_ m)
  · obtain ⟨a, b⟩ := blockTriangular_and_inv_of_stabilizes η h
    refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
    · show AutomorphicRepresentationsGL.coE c (η.val x y) = 0
      rw [a hxy, map_zero]
    · rw [← map_inv]
      show AutomorphicRepresentationsGL.coE c ((η⁻¹).val x y) = 0
      rw [b hxy, map_zero]
  · refine ⟨?_, ?_⟩
    · exact Matrix.blockTriangular_diagonal _
    · rw [← map_inv]
      exact Matrix.blockTriangular_diagonal _
theorem czRed_holds : HeightReductionTheory := by
  intro hG d1 d2 E _ _ n _ _ d hL
  refine ⟨fun j γ hγ x h1 h2 => ?_, fun σ T x hT h => ?_, fun T => ?_⟩
  · obtain ⟨η, m, rfl⟩ := gam_cases d hγ
    rw [ht_gam hG d1 d2] at h2
    set y := (eH E n).symm x with hy
    set W := standardFlagSubspace E (n + 1) (j.val + 1) with hW
    have r0 : finrank E W = j.val + 1 := rk_s j
    have r1 : finrank E (W.map (lq η).toLinearMap) = j.val + 1 := (rk_lq η W).trans r0
    obtain ⟨a0, a1⟩ := rk_ne r0 (by omega) (by omega)
    obtain ⟨b0, b1⟩ := rk_ne r1 (by omega) (by omega)
    have e : W.map (lq η).toLinearMap = W := by
      rcases (hG E (Fin (n + 1) → E) (adelicDegreeFunction d2 y) (adelicDegreeFunction d2 y)).1 W _ a0 a1 b0 b1 h1 h2 with h | h
      · exact (Submodule.eq_of_le_of_finrank_eq h (by rw [r0, r1])).symm
      · exact Submodule.eq_of_le_of_finrank_eq h (by rw [r0, r1])
    exact fun c => gam_par η m e c
  · set y := (eH E n).symm x with hy
    have h' : ∀ j ∈ σ, ∃ η : GL (Fin (n + 1)) E, T < gray (deg y) ((standardFlagSubspace E (n + 1) (j.val + 1)).map (lq η).toLinearMap) := by
      intro j hj
      obtain ⟨γ, hγ, hT'⟩ := h j hj
      obtain ⟨η, m, rfl⟩ := gam_cases d hγ
      rw [ht_gam hG d1 d2] at hT'
      exact ⟨η, hT'⟩
    choose! η hη using h'
    set F : Fin n → Submodule E (Fin (n + 1) → E) := fun j => (standardFlagSubspace E (n + 1) (j.val + 1)).map (lq (η j)).toLinearMap with hF
    have rF : ∀ j, finrank E (F j) = j.val + 1 := fun j => (rk_lq (η j) _).trans (rk_s j)
    obtain ⟨ζ, hζ⟩ := flag_lq σ (fun j : Fin n => j.val + 1) F (fun j _ => rF j) (fun i hi i' hi' hle => by
      obtain ⟨a0, a1⟩ := rk_ne (rF i) (by omega) (by omega)
      obtain ⟨b0, b1⟩ := rk_ne (rF i') (by omega) (by omega)
      rcases (hG E (Fin (n + 1) → E) (adelicDegreeFunction d2 y) (adelicDegreeFunction d2 y)).1 (F i) (F i') a0 a1 b0 b1
        (lt_of_le_of_lt hT (hη i hi)) (lt_of_le_of_lt hT (hη i' hi')) with h | h
      · exact h
      · refine (Submodule.eq_of_le_of_finrank_eq h ?_).ge
        rw [rF, rF]; exact le_antisymm (by
          have := Submodule.finrank_mono h
          rwa [rF, rF] at this) hle)
    refine ⟨_, gE_mem d ζ 0, fun j hj => ?_⟩
    rw [ht_gam hG d1 d2, hζ j hj]
    exact hη j hj
  · obtain ⟨Ω, hΩ, hc⟩ := exists_set_ratG_mul_mem_of_gray_le (E := E) (N := n + 1) hG d1 d2 (by omega) T
    refine ⟨eH E n '' Ω, hΩ.image (eH E n).continuous, fun x hx => ?_⟩
    obtain ⟨η, z, hm⟩ := hc ((eH E n).symm x) fun W h0 h1 => by
      have p1 : 1 ≤ finrank E W := Nat.one_le_iff_ne_zero.2 fun h => h0 (Submodule.finrank_eq_zero.1 h)
      have p2 : finrank E W < n + 1 := by
        have := Submodule.finrank_lt h1
        rwa [Module.finrank_fin_fun] at this
      obtain ⟨ζ, hζ⟩ := flag_lq ({()} : Finset Unit) (fun _ => finrank E W) (fun _ => W) (fun _ _ => rfl) (fun _ _ _ _ _ => le_rfl)
      have e0 := hζ () (Finset.mem_singleton_self _)
      have := hx ⟨finrank E W - 1, by omega⟩ _ (gE_mem d ζ 0)
      rw [ht_gam hG d1 d2] at this
      have e1 : finrank E W - 1 + 1 = finrank E W := by omega
      simp only [e1] at this
      rwa [e0] at this
    rw [sc2_eq, ← mul_assoc] at hm
    refine ⟨(eH E n (gE η z))⁻¹, inv_mem (gE_mem d η z), _, ⟨_, hm, rfl⟩, ?_⟩
    have e : eH E n (gE η z * (eH E n).symm x) = eH E n (gE η z) * x := by
      rw [map_mul _ (gE η z), ContinuousMulEquiv.apply_symm_apply]
    show x = (eH E n (gE η z))⁻¹ * eH E n (gE η z * (eH E n).symm x)
    rw [e, inv_mul_cancel_left]
end HeightReduction
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical Matrix.Norms.Operator
open Matrix MeasureTheory Filter NormedSpace
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology.ParabolicIwasawaData
variable {I : Type} [Fintype I] {N : ℕ}
abbrev MM (N : ℕ) : Type := Matrix (Fin N) (Fin N) ℂ
abbrev GG (I : Type) (N : ℕ) : Type := I → GL (Fin N) ℂ
def Blk (σ : Finset ℕ) (M : MM N) : Prop := ∀ m ∈ σ, ∀ a b : Fin N, b.val < m → m ≤ a.val → M a b = 0
variable {σ : Finset ℕ}
theorem blk_mul {A B : MM N} (h : Blk σ A) (k : Blk σ B) : Blk σ (A * B) := fun m hm a b h1 h2 => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c.val < m
  · rw [h m hm a c hc h2, zero_mul]
  · rw [k m hm c b h1 (not_lt.1 hc), mul_zero]
theorem blk_one : Blk σ (1 : MM N) := fun m hm a b h1 h2 => by
  refine Matrix.one_apply_ne fun e => ?_
  subst e; omega
theorem blk_inv (g : GL (Fin N) ℂ) (h : Blk σ g.val) : Blk σ (g⁻¹).val := fun m hm a b h1 h2 => by
  have hb : g.val.BlockTriangular (fun x : Fin N => decide (m ≤ x.val)) := fun i j hij => by
    by_cases c1 : m ≤ i.val
    · by_cases c2 : m ≤ j.val
      · simp [c1, c2] at hij
      · exact h m hm i j (not_le.1 c2) c1
    · have e : decide (m ≤ i.val) = false := decide_eq_false c1
      simp only [e] at hij
      exact absurd hij (by cases decide (m ≤ j.val) <;> decide)
  let _ : Invertible g.val := Units.invertible g
  have hi := Matrix.blockTriangular_inv_of_blockTriangular hb
  rw [Matrix.coe_units_inv]
  refine hi ?_
  show decide (m ≤ b.val) < decide (m ≤ a.val)
  rw [decide_eq_true h2, decide_eq_false (not_le.2 h1)]
  decide
def lpS (I : Type) [Fintype I] (N : ℕ) (σ : Finset ℕ) : Submodule ℝ (I → MM N) where
  carrier := {Z | ∀ i, Blk σ (Z i)}
  add_mem' := fun {A B} hA hB i m hm a b h1 h2 => by simp [hA i m hm a b h1 h2, hB i m hm a b h1 h2]
  zero_mem' := fun i m hm a b h1 h2 => by simp
  smul_mem' := fun c A hA i m hm a b h1 h2 => by simp [hA i m hm a b h1 h2]
theorem mul_lp {Z W : I → MM N} (h : Z ∈ lpS I N σ) (k : W ∈ lpS I N σ) : Z * W ∈ lpS I N σ := fun i => blk_mul (h i) (k i)
theorem one_lp : (1 : I → MM N) ∈ lpS I N σ := fun i => blk_one
theorem pow_lp {Z : I → MM N} (h : Z ∈ lpS I N σ) (n : ℕ) : Z ^ n ∈ lpS I N σ := by
  induction n with
  | zero => simpa using one_lp
  | succ n ih => rw [pow_succ]; exact mul_lp ih h
theorem exp_lp {Z : I → MM N} (h : Z ∈ lpS I N σ) : exp Z ∈ lpS I N σ := by
  have hc : IsClosed ((lpS I N σ : Submodule ℝ (I → MM N)) : Set (I → MM N)) := Submodule.closed_of_finiteDimensional _
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) Z).tendsto_sum_nat
  refine hc.mem_of_tendsto hs (Eventually.of_forall fun n => ?_)
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (pow_lp h k)
def pS (I : Type) [Fintype I] (N : ℕ) (σ : Finset ℕ) : Subgroup (GG I N) where
  carrier := {x | ∀ i, Blk σ (x i).val}
  mul_mem' := fun {a b} ha hb i => by
    simpa using blk_mul (ha i) (hb i)
  one_mem' := fun i => by simpa using blk_one
  inv_mem' := fun {x} hx i => by simpa using blk_inv _ (hx i)
theorem mem_pS {x : GG I N} : x ∈ pS I N σ ↔ ∀ i, Blk σ (x i).val := Iff.rfl
def cut (σ : Finset ℕ) (a : Fin N) : ℕ := (σ.filter (a.val < ·)).card
theorem cut_le {a b : Fin N} (h : ∀ m ∈ σ, ¬(a.val < m ∧ m ≤ b.val)) : cut σ a ≤ cut σ b := by
  refine Finset.card_le_card fun m hm => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
  refine Finset.mem_filter.2 ⟨h1, ?_⟩
  have := h m h1
  omega
theorem cut_of {M M' : MM N} (h : Blk σ M) (k : Blk σ M') (hh : ∀ a b, M' a b = 0 → M b a = 0) {a b : Fin N}
    (hn : M a b ≠ 0) : cut σ a = cut σ b := by
  refine le_antisymm (cut_le fun m hm e => hn (hh b a (k m hm b a e.1 e.2))) (cut_le fun m hm e => hn (h m hm a b e.1 e.2))
theorem comm_of {k : MM N} {d : Fin N → ℂ} (h : ∀ a b, k a b ≠ 0 → d a = d b) : k * diagonal d = diagonal d * k := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases e : k a b = 0
  · simp [e]
  · rw [h a b e, mul_comm]
def dgS (I : Type) (N : ℕ) (σ : Finset ℕ) : I → MM N := fun _ => diagonal fun a => ((cut σ a : ℕ) : ℂ)
theorem flagDiagonal_mem_parabolicLie : dgS I N σ ∈ lpS I N σ := fun i m hm a b h1 h2 => by
  refine Matrix.diagonal_apply_ne _ fun e => ?_
  subst e; omega
theorem exp_smul_flagDiagonal (t : ℝ) (i : I) : (exp (t • dgS I N σ)) i = diagonal fun a : Fin N => ((Real.exp (t * cut σ a) : ℝ) : ℂ) := by
  refine (Pi.coe_exp _ _).trans ?_
  have : (t • dgS I N σ) i = diagonal fun a : Fin N => ((t * cut σ a : ℝ) : ℂ) := by
    ext a b
    by_cases e : a = b
    · subst e; simp [dgS]
    · simp [dgS, e]
  rw [this]
  refine (Matrix.exp_diagonal _).trans ?_
  congr 1
  ext a
  refine (Pi.coe_exp _ _).trans ?_
  simp [Complex.ofReal_exp, ← Complex.exp_eq_exp_ℂ]
theorem herm_eq (Z H : MM N) (hH : Hᴴ = H) (hW : (Z - H)ᴴ = -(Z - H)) (a b : Fin N) :
    H a b = (Z a b + star (Z b a)) / 2 := by
  have e1 := congrFun (congrFun hW a) b
  have e2 := congrFun (congrFun hH a) b
  simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.neg_apply, star_sub] at e1 e2
  rw [e2] at e1
  linear_combination (-1 / 2) * e1
theorem frob (H : MM N) : (Hᴴ * H).trace.re = ∑ a, ∑ b, ‖H b a‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
theorem ent_le (Z W H H' : MM N) (hZ : Blk σ Z) (t : ℝ) (ht : 0 ≤ t)
    (hW : ∀ a b, W a b = ((Real.exp (t * ((cut σ b : ℝ) - cut σ a)) : ℝ) : ℂ) * Z a b)
    (e1 : ∀ a b, H a b = (Z a b + star (Z b a)) / 2) (e2 : ∀ a b, H' a b = (W a b + star (W b a)) / 2) (a b : Fin N) :
    ‖H' a b‖ ≤ ‖H a b‖ := by
  rcases lt_trichotomy (cut σ a) (cut σ b) with c | c | c
  · have h0 : Z a b = 0 := by
      by_contra hn
      have : cut σ b ≤ cut σ a := cut_le fun m hm e => hn (hZ m hm a b e.1 e.2)
      omega
    have : (cut σ a : ℝ) ≤ cut σ b := by exact_mod_cast c.le
    rw [e1, e2, hW a b, hW b a, h0]
    simp only [mul_zero, zero_add, star_mul', Complex.star_def, Complex.conj_ofReal, norm_div, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have : Real.exp (t * ((cut σ a : ℝ) - cut σ b)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h3 := norm_nonneg ((starRingEnd ℂ) (Z b a))
    nlinarith
  · have e3 : (cut σ a : ℝ) = cut σ b := by exact_mod_cast c
    rw [e1, e2, hW a b, hW b a, e3]
    simp
  · have h0 : Z b a = 0 := by
      by_contra hn
      have : cut σ a ≤ cut σ b := cut_le fun m hm e => hn (hZ m hm b a e.1 e.2)
      omega
    have : (cut σ b : ℝ) ≤ cut σ a := by exact_mod_cast c.le
    rw [e1, e2, hW a b, hW b a, h0]
    simp only [mul_zero, star_zero, add_zero, norm_div, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have : Real.exp (t * ((cut σ b : ℝ) - cut σ a)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h3 := norm_nonneg (Z a b)
    nlinarith
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (GG I N)] [LG (GG I N)]
structure Hyp (S : Sym (GG I N) (I → MM N) ι κ) : Prop where
  K : ∀ k, k ∈ S.K ↔ ∀ i, (k i).valᴴ * (k i).val = 1
  r : ∀ x i, S.r x i = (x i).val
  top : S.g = ⊤
  lie : MatrixLieAlgebraData (I := I) S
variable {S : Sym (GG I N) (I → MM N) ι κ} (h : Hyp S)
include h
theorem r_lp {x : GG I N} (hx : x ∈ pS I N σ) : S.r x ∈ lpS I N σ := fun i => by rw [h.r]; exact hx i
theorem ex_mem (Z : S.g) (hZ : Z.1 ∈ lpS I N σ) (t : ℝ) : S.ex Z t ∈ pS I N σ := fun i => by
  rw [← h.r, S.r_ex]; exact exp_lp (Submodule.smul_mem _ t hZ) i
theorem mem_g (Z : I → MM N) : Z ∈ S.g := by rw [h.top]; trivial
def A0g (σ : Finset ℕ) : S.g := ⟨dgS I N σ, mem_g h _⟩
theorem hermitian_flagDiagonal_mem_range_vecY : dgS I N σ ∈ Set.range (noncompactCombination S) := (h.lie.herm _).2 ⟨mem_g h _, fun i => by
  simp [dgS, Matrix.diagonal_conjTranspose]⟩
theorem r_ex_A0 (t : ℝ) (i : I) : S.r (S.ex (A0g h σ) t) i = diagonal fun a : Fin N => ((Real.exp (t * cut σ a) : ℝ) : ℂ) := by
  rw [S.r_ex]; exact exp_smul_flagDiagonal t i
theorem ex_A0 (t : ℝ) (i : I) : (S.ex (A0g h σ) t i).val = diagonal fun a : Fin N => ((Real.exp (t * cut σ a) : ℝ) : ℂ) := by
  rw [← h.r]; exact r_ex_A0 h t i
theorem ctr (t : ℝ) (ht : 0 ≤ t) (y y' : ι → ℝ) (Z : S.g) (hZ : Z.1 ∈ lpS I N σ) (h1 : InCompactLieAlgebra₂ S (Z.1 - noncompactCombination S y))
    (h2 : InCompactLieAlgebra₂ S (S.r (S.ex (A0g h σ) (-t)) * Z.1 * S.r (S.ex (A0g h σ) t) - noncompactCombination S y')) : y' ⬝ᵥ y' ≤ y ⬝ᵥ y := by
  obtain ⟨c, c0, hc⟩ := h.lie.nrm
  rw [hc y, hc y']
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) c0.le
  set W := S.r (S.ex (A0g h σ) (-t)) * Z.1 * S.r (S.ex (A0g h σ) t) with hWd
  have herm : ∀ y i, (noncompactCombination S y i)ᴴ = noncompactCombination S y i := fun y => ((h.lie.herm _).1 ⟨y, rfl⟩).2
  have sk1 := ((h.lie.skew _).1 h1).2 i
  have sk2 := ((h.lie.skew _).1 h2).2 i
  have hWi : ∀ a b, W i a b = ((Real.exp (t * ((cut σ b : ℝ) - cut σ a)) : ℝ) : ℂ) * Z.1 i a b := fun a b => by
    rw [hWd, Pi.mul_apply, Pi.mul_apply, r_ex_A0, r_ex_A0, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  rw [frob, frob]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact ent_le (Z.1 i) (W i) _ _ (hZ i) t ht hWi (herm_eq _ _ (herm y i) sk1) (herm_eq _ _ (herm y' i) sk2) b a
def upT (H : MM N) : MM N := fun a b => if a < b then 2 * H a b else if a = b then H a b else 0
theorem upperTriangularPart_block (H : MM N) : Blk σ (upT H) := fun m hm a b h1 h2 => by
  have e1 : ¬ a < b := fun e => by have : a.val < b.val := e; omega
  have e2 : a ≠ b := fun e => by subst e; omega
  simp [upT, e1, e2]
theorem upperTriangularPart_sub_skewHermitian (H : MM N) (hH : Hᴴ = H) : (upT H - H)ᴴ = -(upT H - H) := by
  ext a b
  have e := congrFun (congrFun hH a) b
  simp only [Matrix.conjTranspose_apply] at e
  simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.neg_apply, upT, star_sub]
  rcases lt_trichotomy a b with c | c | c
  · have c1 : ¬ b < a := not_lt.2 c.le
    have c2 : b ≠ a := c.ne'
    simp [c, c1, c2, e]
    ring
  · subst c
    simp [e]
  · have c1 : ¬ a < b := not_lt.2 c.le
    have c2 : a ≠ b := c.ne'
    simp [c, c1, c2, e, star_mul', Complex.star_def]
    ring
def para (σ : Finset ℕ) (iw : ∀ x : GG I N, ∃ p ∈ pS I N σ, ∃ k ∈ S.K, x = p * k) : ParabolicData S where
  P := pS I N σ
  a := (hermitian_flagDiagonal_mem_range_vecY (σ := σ) h).choose
  A0 := A0g h σ
  hA := (hermitian_flagDiagonal_mem_range_vecY h).choose_spec.symm
  mem := ex_mem h _ flagDiagonal_mem_parabolicLie
  iw := iw
  cen := fun k hk hK t => S.emb.injective <| by
    rw [map_mul, map_mul]
    funext i
    rw [Pi.mul_apply, Pi.mul_apply, r_ex_A0, h.r]
    refine comm_of fun a b hn => ?_
    have hu : (k i)⁻¹.val = (k i).valᴴ := Units.inv_eq_of_mul_eq_one_left ((h.K k).1 hK i)
    have h2 : Blk σ (k i).valᴴ := hu ▸ blk_inv _ (hk i)
    rw [cut_of (hk i) h2 (fun a b e => by
      have : star ((k i).val b a) = 0 := e
      simpa using this) hn]
  lp := lpS I N σ
  lp_ex := fun Z hZ t => ex_mem h Z hZ t
  lie := fun y => by
    have herm := ((h.lie.herm _).1 ⟨y, rfl⟩).2
    set H := noncompactCombination S y
    refine ⟨⟨fun i => upT (H i), mem_g h _⟩, fun i => upperTriangularPart_block h _, (h.lie.skew _).2 ⟨mem_g h _, fun i => upperTriangularPart_sub_skewHermitian h _ (herm i)⟩⟩
  ad := fun Z hZ t => mul_lp (mul_lp (r_lp h (ex_mem h _ flagDiagonal_mem_parabolicLie _)) hZ) (r_lp h (ex_mem h _ flagDiagonal_mem_parabolicLie _))
  kc := fun Z hZ hK => by
    funext i
    have sk := ((h.lie.skew _).1 hK).2 i
    show Z.1 i * dgS I N σ i = dgS I N σ i * Z.1 i
    refine comm_of fun a b hn => ?_
    have h2 : Blk σ (Z.1 i)ᴴ := fun m hm a b h1 h2 => by
      rw [sk]; simpa using hZ i m hm a b h1 h2
    rw [cut_of (hZ i) h2 (fun a b e => by
      have : star (Z.1 i b a) = 0 := e
      simpa using this) hn]
  adK := fun m hm hK Z hZ => mul_lp (mul_lp (r_lp h hm) hZ) (r_lp h ((pS I N σ).inv_mem hm))
theorem iwG (x : GG I N) : ∃ p ∈ pS I N σ, ∃ k ∈ S.K, x = p * k := by
  choose b k hk hb he using fun i => AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ (x i)
  refine ⟨b, fun i m hm a c h1 h2 => hb i (show c < a from ?_), k, (h.K k).2 fun i => ?_, funext he⟩
  · show c.val < a.val
    omega
  · exact AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 (hk i)
end AutomorphicCohomology.ParabolicIwasawaData
end
end
section
open NumberField Matrix Module
open AdelicSymplecticBasics (Pl Fv toV)
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology.StandardSubspaceScaling
section mat
variable {N k : ℕ}
def cnt (m : ℕ) (s : Fin k → Fin N) : ℕ := (Finset.univ.filter fun j => (s j).val < m).card
def fI (m : ℕ) (τ : ℝ) : Fin N → ℝ := fun a => if a.val < m then τ else 0
def dL (f : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ := diagonal fun a => ((Real.exp (f a) : ℝ) : ℂ)
theorem expDiagonal_mul (f g : Fin N → ℝ) : dL f * dL g = dL (f + g) := by
  rw [dL, dL, dL, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  rfl
theorem expDiagonal_zero : dL (0 : Fin N → ℝ) = 1 := by
  simp [dL]
def dG (f : Fin N → ℝ) : GL (Fin N) ℂ := ⟨dL f, dL (-f), by rw [expDiagonal_mul, add_neg_cancel, expDiagonal_zero], by rw [expDiagonal_mul, neg_add_cancel, expDiagonal_zero]⟩
theorem expDiagonalGL_add (f g : Fin N → ℝ) : dG (f + g) = dG f * dG g := Units.ext (expDiagonal_mul f g).symm
theorem expDiagonalGL_zero : dG (0 : Fin N → ℝ) = 1 := Units.ext expDiagonal_zero
theorem det_submatrix_expDiagonal_mul (f : Fin N → ℝ) (A : Matrix (Fin N) (Fin k) ℂ) (s : Fin k → Fin N) :
    ((dL f * A).submatrix s id).det = (∏ j, ((Real.exp (f (s j)) : ℝ) : ℂ)) * (A.submatrix s id).det := by
  have e : (dL f * A).submatrix s id = diagonal (fun j => ((Real.exp (f (s j)) : ℝ) : ℂ)) * A.submatrix s id := by
    ext i j; simp [dL, Matrix.diagonal_mul]
  rw [e, det_mul, det_diagonal]
theorem sum_indicatorWeight_eq_count_mul (m : ℕ) (τ : ℝ) (s : Fin k → Fin N) : ∑ j, fI m τ (s j) = cnt m s * τ := by
  simp [fI, cnt, Finset.sum_ite]
theorem norm_minor (m : ℕ) (τ : ℝ) (A : Matrix (Fin N) (Fin k) ℂ) (s : Fin k → Fin N) :
    ‖((dL (N := N) (fI m (-τ)) * A).submatrix s id).det‖ ^ 2 = Real.exp (-(2 * τ * cnt m s)) * ‖(A.submatrix s id).det‖ ^ 2 := by
  rw [det_submatrix_expDiagonal_mul, norm_mul, norm_prod, mul_pow]
  have e : ∏ j, ‖((Real.exp (fI m (-τ) (s j)) : ℝ) : ℂ)‖ = Real.exp (cnt m s * (-τ)) := by
    rw [← sum_indicatorWeight_eq_count_mul, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [e, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring
theorem gram_expDiagonal_bounds (m : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) (A : Matrix (Fin N) (Fin k) ℂ) (c1 c2 : ℕ)
    (h : ∀ s : Fin k → Fin N, (A.submatrix s id).det ≠ 0 → c1 ≤ cnt m s ∧ cnt m s ≤ c2) :
    Real.exp (-(2 * τ * c2)) * auxiliaryConstruction₅ A ≤ auxiliaryConstruction₅ (dL (N := N) (fI m (-τ)) * A) ∧
      auxiliaryConstruction₅ (dL (N := N) (fI m (-τ)) * A) ≤ Real.exp (-(2 * τ * c1)) * auxiliaryConstruction₅ A := by
  unfold auxiliaryConstruction₅
  rw [← mul_div_assoc, ← mul_div_assoc]
  have hk : (0 : ℝ) ≤ k.factorial := by positivity
  constructor <;> refine div_le_div_of_nonneg_right ?_ hk <;> rw [Finset.mul_sum] <;>
    refine Finset.sum_le_sum fun s _ => ?_ <;> rw [norm_minor] <;> by_cases e : (A.submatrix s id).det = 0
  · simp [e]
  · have := (h s e).2
    have c : (cnt m s : ℝ) ≤ c2 := by exact_mod_cast this
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith
  · simp [e]
  · have := (h s e).1
    have c : (c1 : ℝ) ≤ cnt m s := by exact_mod_cast this
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith
theorem log_bd (m : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) (A : Matrix (Fin N) (Fin k) ℂ) (c1 c2 : ℕ) (hA : 0 < auxiliaryConstruction₅ A)
    (h : ∀ s : Fin k → Fin N, (A.submatrix s id).det ≠ 0 → c1 ≤ cnt m s ∧ cnt m s ≤ c2) :
    -(2 * τ * c2) + Real.log (auxiliaryConstruction₅ A) ≤ Real.log (auxiliaryConstruction₅ (dL (N := N) (fI m (-τ)) * A)) ∧
      Real.log (auxiliaryConstruction₅ (dL (N := N) (fI m (-τ)) * A)) ≤ -(2 * τ * c1) + Real.log (auxiliaryConstruction₅ A) := by
  obtain ⟨h1, h2⟩ := gram_expDiagonal_bounds m τ hτ A c1 c2 h
  have p1 : 0 < Real.exp (-(2 * τ * c2)) * auxiliaryConstruction₅ A := mul_pos (Real.exp_pos _) hA
  have p2 : 0 < Real.exp (-(2 * τ * c1)) * auxiliaryConstruction₅ A := mul_pos (Real.exp_pos _) hA
  have p3 := lt_of_lt_of_le p1 h1
  have l1 := Real.log_le_log p1 h1
  have l2 := Real.log_le_log p3 h2
  rw [Real.log_mul (Real.exp_pos _).ne' hA.ne', Real.log_exp] at l1 l2
  exact ⟨l1, l2⟩
theorem inj_of {A : Matrix (Fin N) (Fin k) ℂ} {s : Fin k → Fin N} (h : (A.submatrix s id).det ≠ 0) : Function.Injective s := by
  intro i j e
  by_contra hn
  exact h (Matrix.det_zero_of_row_eq hn (by funext c; simp [e]))
theorem cnt_le_min {A : Matrix (Fin N) (Fin k) ℂ} {s : Fin k → Fin N} (m : ℕ) (h : (A.submatrix s id).det ≠ 0) : cnt m s ≤ min k m := by
  refine le_min ?_ ?_
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun j => (s j).val < m) (t := Finset.range m)
      (fun j => (s j).val) (fun j hj => by simpa using hj)
      (fun i _ j _ e => inj_of h (Fin.ext e))
    simpa [cnt] using this
theorem k_le_cnt {A : Matrix (Fin N) (Fin k) ℂ} {s : Fin k → Fin N} (m : ℕ) (hz : ∀ a : Fin N, m ≤ a.val → ∀ c, A a c = 0)
    (h : (A.submatrix s id).det ≠ 0) : k ≤ cnt m s := by
  have e : (Finset.univ.filter fun j => (s j).val < m) = Finset.univ := Finset.filter_true_of_mem fun j _ => by
    by_contra hn
    exact h (Matrix.det_eq_zero_of_row_eq_zero j fun c => hz _ (not_lt.1 hn) _)
  simp [cnt, e]
theorem mem_rng {A : Matrix (Fin N) (Fin k) ℂ} {s : Fin k → Fin N} (a : Fin N) (hc : ∃ z, A *ᵥ z = Pi.single a 1)
    (h : (A.submatrix s id).det ≠ 0) : a ∈ Set.range s := by
  by_contra hn
  obtain ⟨z, hz⟩ := hc
  have z0 : z ≠ 0 := by
    rintro rfl
    have := congrFun hz a
    simp at this
  have : (A.submatrix s id) *ᵥ z = 0 := by
    funext j
    have e := congrFun hz (s j)
    have e2 : s j ≠ a := fun e => hn ⟨j, e⟩
    simpa [Matrix.mulVec, dotProduct, e2] using e
  exact h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨z, z0, this⟩)
theorem m_le_cnt {A : Matrix (Fin N) (Fin k) ℂ} {s : Fin k → Fin N} (m : ℕ) (hm : m ≤ N)
    (hc : ∀ a : Fin N, a.val < m → ∃ z, A *ᵥ z = Pi.single a 1) (h : (A.submatrix s id).det ≠ 0) : m ≤ cnt m s := by
  have e : Finset.range m ⊆ (Finset.univ.filter fun j => (s j).val < m).image fun j => (s j).val := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    obtain ⟨j, hj⟩ := mem_rng (⟨i, by omega⟩ : Fin N) (hc _ hi') h
    refine Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hj]; exact hi'⟩, by rw [hj]⟩
  have := (Finset.card_le_card e).trans Finset.card_image_le
  simpa [cnt] using this
end mat
section deg
open AutomorphicCohomology.ParabolicIwasawaData (Blk blk_inv)
variable {K : Type} [Field K] [NumberField K] {N k : ℕ}
def aG (K : Type) [Field K] [NumberField K] (f : Fin N → ℝ) : AutomorphicRepresentationsGL.GA K (Fin N) := ((1, fun _ => dG f), 1)
theorem aG_add_eq_mul (f g : Fin N → ℝ) : aG K (f + g) = aG K f * aG K g :=
  Prod.ext (Prod.ext (mul_one 1).symm (funext fun w => expDiagonalGL_add f g)) (mul_one 1).symm
theorem aG_zero_eq_one : aG K (0 : Fin N → ℝ) = 1 :=
  Prod.ext (Prod.ext rfl (funext fun w => expDiagonalGL_zero)) rfl
theorem localNorm_mul_diagonal_eq_gram (y : AutomorphicRepresentationsGL.GA K (Fin N)) (m : ℕ) (τ : ℝ) (w : AutomorphicRepresentationsGL.CP K) (B : Matrix (Fin N) (Fin k) K) :
    nuC w ((y * aG K (fI m τ)).1.2 w) B = auxiliaryConstruction₅ (dL (N := N) (fI m (-τ)) * ((y.1.2 w)⁻¹.val * B.map (AutomorphicRepresentationsGL.coE w))) := by
  rw [nuC_eq_gramDet]
  have e : ((dG (fI m τ : Fin N → ℝ))⁻¹ : GL (Fin N) ℂ).val = dL (fI m (-τ)) := by
    have : -(fI m τ : Fin N → ℝ) = fI m (-τ) := funext fun a => by by_cases h : a.val < m <;> simp [fI, h]
    rw [← this]; rfl
  have e1 : (y * aG K (fI m τ)).1.2 w = y.1.2 w * dG (fI m τ) := rfl
  rw [e1, _root_.mul_inv_rev, Units.val_mul, e, Matrix.mul_assoc]
theorem degree_mul_diagonal_bounds (y : AutomorphicRepresentationsGL.GA K (Fin N)) (m : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) (B : Matrix (Fin N) (Fin k) K) (hB : HasNonzeroMaximalMinor B) (c1 c2 : ℕ)
    (h : ∀ w, ∀ s : Fin k → Fin N, (((y.1.2 w)⁻¹.val * B.map (AutomorphicRepresentationsGL.coE w)).submatrix s id).det ≠ 0 → c1 ≤ cnt m s ∧ cnt m s ≤ c2) :
    degB y B + 2 * τ * Fintype.card (AutomorphicRepresentationsGL.CP K) * c1 ≤ degB (y * aG K (fI m τ)) B ∧
      degB (y * aG K (fI m τ)) B ≤ degB y B + 2 * τ * Fintype.card (AutomorphicRepresentationsGL.CP K) * c2 := by
  have hR : ∀ w, nuR w ((y * aG K (fI m τ)).1.1 w) B = nuR w (y.1.1 w) B := fun w => by
    have : (y * aG K (fI m τ)).1.1 w = y.1.1 w * 1 := rfl
    rw [this, mul_one]
  have hF : (y * aG K (fI m τ)).2 = y.2 := mul_one _
  have hC := fun w => log_bd m τ hτ ((y.1.2 w)⁻¹.val * B.map (AutomorphicRepresentationsGL.coE w)) c1 c2 (gramDet_inv_mul_pos _ _ (nz_map _ hB)) (h w)
  simp only [← localNorm_mul_diagonal_eq_gram, ← nuC_eq_gramDet] at hC
  have s1 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (hC w).1
  have s2 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (hC w).2
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s1 s2
  unfold degB
  simp only [hR, hF]
  constructor <;> nlinarith
theorem inv_mul_lower_rows_eq_zero {m : ℕ} (u : GL (Fin N) ℂ) (hu : Blk {m} u.val) (B : Matrix (Fin N) (Fin k) ℂ) (hz : ∀ b : Fin N, m ≤ b.val → ∀ c, B b c = 0) :
    ∀ a : Fin N, m ≤ a.val → ∀ c, (u⁻¹.val * B) a c = 0 := by
  intro a ha c
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b.val < m
  · rw [blk_inv u hu m (Finset.mem_singleton_self m) a b hb ha, zero_mul]
  · rw [hz b (not_lt.1 hb), mul_zero]
theorem exists_inv_mul_mulVec_eq_single {m : ℕ} (u : GL (Fin N) ℂ) (hu : Blk {m} u.val) (B : Matrix (Fin N) (Fin k) ℂ)
    (hc : ∀ b : Fin N, b.val < m → ∃ z, B *ᵥ z = Pi.single b 1) (a : Fin N) (ha : a.val < m) :
    ∃ z, (u⁻¹.val * B) *ᵥ z = Pi.single a 1 := by
  have hr : ∀ c : Fin N → ℂ, (∀ b : Fin N, m ≤ b.val → c b = 0) → c ∈ LinearMap.range B.mulVecLin := fun c h0 => by
    have e : c = ∑ b, c b • (Pi.single b 1 : Fin N → ℂ) := by
      funext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    refine Submodule.sum_mem _ fun b _ => ?_
    by_cases hb : b.val < m
    · obtain ⟨z, hz⟩ := hc b hb
      exact Submodule.smul_mem _ _ ⟨z, hz⟩
    · rw [h0 b (not_lt.1 hb), zero_smul]; exact zero_mem _
  obtain ⟨z, hz⟩ := hr (fun r => u.val r a) (fun b hb => hu m (Finset.mem_singleton_self m) b a ha hb)
  refine ⟨z, ?_⟩
  rw [← Matrix.mulVec_mulVec]
  have hz' : B *ᵥ z = fun r => u.val r a := hz
  rw [hz']
  have : (fun r => u.val r a) = u.val *ᵥ Pi.single a 1 := by
    funext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [this, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
abbrev bM (U : Submodule K (Fin N → K)) : Matrix (Fin N) (Fin (finrank K U)) K := columnMatrix₄ fun j => ((Module.finBasis K U j : U) : Fin N → K)
theorem col_E {m : ℕ} (U : Submodule K (Fin N → K)) (hU : standardFlagSubspace K N m ≤ U) (w : AutomorphicRepresentationsGL.CP K) (b : Fin N) (hb : b.val < m) :
    ∃ z, (bM U).map (AutomorphicRepresentationsGL.coE w) *ᵥ z = Pi.single b 1 := by
  have hm : (Pi.single b 1 : Fin N → K) ∈ U := hU (FundamentalDomainFolding.mem_std.2 fun a ha => Pi.single_eq_of_ne (by rintro rfl; omega) _)
  have e := (Module.finBasis K U).sum_repr ⟨_, hm⟩
  refine ⟨fun c => AutomorphicRepresentationsGL.coE w ((Module.finBasis K U).repr ⟨_, hm⟩ c), ?_⟩
  funext r
  have e2 := congrArg (fun v : U => (v : Fin N → K) r) e
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at e2
  have e3 : (Pi.single b (1 : ℂ) : Fin N → ℂ) r = AutomorphicRepresentationsGL.coE w ((Pi.single b (1 : K) : Fin N → K) r) := by
    by_cases c : r = b
    · subst c; simp
    · simp [Pi.single_apply, c]
  rw [e3, ← e2, map_sum]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, mul_comm]
  rfl
theorem finrank_std {m : ℕ} (hm : m ≤ N) : finrank K (standardFlagSubspace K N m) = m := by
  rw [← Ch.span_range_sb_eq_stdW hm, finrank_span_eq_card (Ch.linearIndependent_sb hm)]
  simp
theorem scale {m : ℕ} (hm : m ≤ N) {τ : ℝ} (hτ : 0 ≤ τ) (y : AutomorphicRepresentationsGL.GA K (Fin N)) (hy : ∀ w, Blk {m} (y.1.2 w).val) :
    (∀ U : Submodule K (Fin N → K), deg y U ≤ deg (y * aG K (fI m τ)) U ∧
      deg (y * aG K (fI m τ)) U ≤ deg y U + 2 * τ * Fintype.card (AutomorphicRepresentationsGL.CP K) * min (finrank K U : ℝ) (finrank K (standardFlagSubspace K N m))) ∧
    (∀ U : Submodule K (Fin N → K), U ≤ standardFlagSubspace K N m → deg (y * aG K (fI m τ)) U = deg y U + 2 * τ * Fintype.card (AutomorphicRepresentationsGL.CP K) * finrank K U) ∧
    (∀ U : Submodule K (Fin N → K), standardFlagSubspace K N m ≤ U → deg (y * aG K (fI m τ)) U = deg y U + 2 * τ * Fintype.card (AutomorphicRepresentationsGL.CP K) * finrank K (standardFlagSubspace K N m)) := by
  rw [finrank_std hm]
  refine ⟨fun U => ?_, fun U hU => ?_, fun U hU => ?_⟩
  · have := degree_mul_diagonal_bounds y m τ hτ (bM U) (LocallySymmetricDeRham.UpperTriangularParabolicGL2.nz_basis U) 0 (min (finrank K U) m) fun w s hs => ⟨Nat.zero_le _, cnt_le_min m hs⟩
    rw [Nat.cast_min] at this
    have h0 := this.1
    simp only [Nat.cast_zero, mul_zero, add_zero] at h0
    exact ⟨h0, this.2⟩
  · have := degree_mul_diagonal_bounds y m τ hτ (bM U) (LocallySymmetricDeRham.UpperTriangularParabolicGL2.nz_basis U) (finrank K U) (finrank K U) fun w s hs =>
      ⟨k_le_cnt m (inv_mul_lower_rows_eq_zero _ (hy w) _ fun b hb c => ?_) hs, (cnt_le_min m hs).trans (min_le_left _ _)⟩
    · exact le_antisymm this.2 this.1
    · have h1 := FundamentalDomainFolding.mem_std.1 (hU ((Module.finBasis K U c).2)) b hb
      show AutomorphicRepresentationsGL.coE w (((Module.finBasis K U c : U) : Fin N → K) b) = 0
      rw [h1, map_zero]
  · have := degree_mul_diagonal_bounds y m τ hτ (bM U) (LocallySymmetricDeRham.UpperTriangularParabolicGL2.nz_basis U) m m fun w s hs =>
      ⟨m_le_cnt m hm (exists_inv_mul_mulVec_eq_single _ (hy w) _ (col_E U hU w)) hs, (cnt_le_min m hs).trans (min_le_right _ _)⟩
    exact le_antisymm this.2 this.1
end deg
end AutomorphicCohomology.StandardSubspaceScaling
end
end
section
open NumberField Module Matrix
open TwistedTraceFormula.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ParabolicHeightDegree
variable {K : Type} [Field K] {N : ℕ}
def eg (g : GL (Fin N) K) : (Fin N → K) ≃ₗ[K] (Fin N → K) :=
  LinearEquiv.ofLinearMap (toLin' g.val) (toLin' (g⁻¹).val) (by rw [← toLin'_mul]; simp) (by rw [← toLin'_mul]; simp)
theorem linearEquivOfGL_toLinearMap_eq (g : GL (Fin N) K) : (eg g).toLinearMap = toLin' g.val := rfl
theorem linearEquivOfGL_symm_toLinearMap_eq (g : GL (Fin N) K) : (eg g).symm.toLinearMap = toLin' (g⁻¹).val := rfl
theorem grayson_comp_map {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Submodule K V → ℝ) (e : V ≃ₗ[K] V) (W : Submodule K V) :
    gray (fun U => D (U.map e.toLinearMap)) W = gray D (W.map e.toLinearMap) := by
  let o : Submodule K V ≃o Submodule K V := Submodule.orderIsoMapComap e
  have oa : ∀ U, o U = U.map e.toLinearMap := fun U => rfl
  have sl : ∀ A B, slope (fun U => D (U.map e.toLinearMap)) A B = slope D (o A) (o B) := by
    intro A B
    have fr : ∀ A, finrank K (o A) = finrank K A := fun A => LinearEquiv.finrank_map_eq e A
    unfold slope
    rw [fr, fr]
    rfl
  unfold gray
  rw [← oa]
  congr 2
  · ext y
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨o U, o.lt_iff_lt.2 hU, (sl U W).symm⟩
    · rintro ⟨U, hU, rfl⟩
      obtain ⟨U', rfl⟩ := o.surjective U
      exact ⟨U', o.lt_iff_lt.1 hU, sl U' W⟩
  · ext y
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨o U, o.lt_iff_lt.2 hU, (sl W U).symm⟩
    · rintro ⟨U, hU, rfl⟩
      obtain ⟨U', rfl⟩ := o.surjective U
      exact ⟨U', o.lt_iff_lt.1 hU, sl W U'⟩
theorem stab_of {g : GL (Fin N) K} {k : ℕ} (hk : k ≤ N)
    (hz : ∀ i j : Fin N, k ≤ (i : ℕ) → (j : ℕ) < k → g.val i j = 0) :
    (standardFlagSubspace K N k).map (eg g).symm.toLinearMap = standardFlagSubspace K N k := by
  have le : (standardFlagSubspace K N k).map (eg g).toLinearMap ≤ standardFlagSubspace K N k := by
    rintro _ ⟨v, hv, rfl⟩
    refine WeightedUnfolding.mem_std'.2 fun a ha => ?_
    show (toLin' g.val v) a = 0
    rw [toLin'_apply, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases Nat.lt_or_ge (j : ℕ) k with c | c
    · rw [hz a j ha c, zero_mul]
    · rw [WeightedUnfolding.mem_std'.1 hv j c, mul_zero]
  have e := Submodule.eq_of_le_of_finrank_le le (by rw [LinearEquiv.finrank_map_eq])
  conv_lhs => rw [← e]
  rw [← Submodule.map_comp]
  simp
theorem std_ne [NumberField K] {k : ℕ} (h0 : 1 ≤ k) (h1 : k < N) : standardFlagSubspace K N k ≠ ⊥ ∧ standardFlagSubspace K N k ≠ ⊤ := by
  have r := Ch.rk_std (K := K) (N := N) h1.le
  constructor
  · intro h; rw [h, finrank_bot] at r; omega
  · intro h; rw [h, finrank_top, Module.finrank_fin_fun] at r; omega
section deg
variable [NumberField K]
theorem deg_pow (c : AutomorphicRepresentationsGL.IdeleGroup₃ K) (m : ℤ) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (W : Submodule K (Fin N → K)) (hW : finrank K W ≠ 0) :
    deg ((AutomorphicRepresentationsGL.scA c : AutomorphicRepresentationsGL.GA K (Fin N)) ^ m * x) W = deg x W + m * finrank K W * LocallySymmetricDeRham.UpperTriangularParabolicGL2.LL c := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show ((k : ℤ) + 1) = 1 + (k : ℤ) by ring, _root_.zpow_one_add, mul_assoc, LocallySymmetricDeRham.UpperTriangularParabolicGL2.deg_scalar_mul c _ W hW, ih]
    push_cast; ring
  | pred k ih =>
    have h := LocallySymmetricDeRham.UpperTriangularParabolicGL2.deg_scalar_mul c ((AutomorphicRepresentationsGL.scA c : AutomorphicRepresentationsGL.GA K (Fin N)) ^ (-(k : ℤ) - 1) * x) W hW
    have e : (AutomorphicRepresentationsGL.scA c : AutomorphicRepresentationsGL.GA K (Fin N)) * ((AutomorphicRepresentationsGL.scA c : AutomorphicRepresentationsGL.GA K (Fin N)) ^ (-(k : ℤ) - 1) * x) =
        (AutomorphicRepresentationsGL.scA c : AutomorphicRepresentationsGL.GA K (Fin N)) ^ (-(k : ℤ)) * x := by
      rw [← mul_assoc, ← _root_.zpow_one_add]; ring_nf
    rw [e, ih] at h
    push_cast at h ⊢; linarith
theorem deg_gam (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (η : GL (Fin N) K) (c : AutomorphicRepresentationsGL.IdeleGroup₃ K) (m : ℤ) (x : AutomorphicRepresentationsGL.GA K (Fin N))
    (U : Submodule K (Fin N → K)) :
    deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ η * (AutomorphicRepresentationsGL.scA c : AutomorphicRepresentationsGL.GA K (Fin N)) ^ m * x) U =
      deg x (U.map (eg η).symm.toLinearMap) + m * finrank K U * LocallySymmetricDeRham.UpperTriangularParabolicGL2.LL c := by
  by_cases hU : finrank K U = 0
  · have hb : U = ⊥ := Submodule.finrank_eq_zero.1 hU
    subst hb
    rw [Submodule.map_bot, (h2 K N _).1, (h2 K N x).1, hU]
    simp
  · have e : (U.map (eg η).symm.toLinearMap).map (toLin' η.val) = U := by
      rw [← linearEquivOfGL_toLinearMap_eq, ← Submodule.map_comp]; simp
    have t := (h1 K N ((AutomorphicRepresentationsGL.scA c : AutomorphicRepresentationsGL.GA K (Fin N)) ^ m * x)).2.1 η (U.map (eg η).symm.toLinearMap)
    rw [e] at t
    have fr : finrank K (U.map (eg η).symm.toLinearMap) = finrank K U := LinearEquiv.finrank_map_eq _ U
    rw [mul_assoc, t, deg_pow c m x _ (by rw [fr]; exact hU), fr]
end deg
end ParabolicHeightDegree
end AutomorphicCohomology
end
end
section
open NumberField Matrix Module
open TwistedTraceFormula.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GraysonHeightFlagChain
open ParabolicIwasawaData StandardSubspaceScaling
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
theorem std_mono {m m' : ℕ} (h : m ≤ m') : standardFlagSubspace K N m ≤ standardFlagSubspace K N m' :=
  Submodule.span_mono (Set.image_mono fun a (ha : a.val < m) => lt_of_lt_of_le ha h)
theorem blk_diag {σ : Finset ℕ} (f : Fin N → ℝ) : Blk σ (dG f).val := fun m hm a b h1 h2 => by
  refine Matrix.diagonal_apply_ne _ fun e => ?_
  subst e; omega
theorem cut_insert {ρ : Finset ℕ} {m : ℕ} (h : m ∉ ρ) (a : Fin N) (t : ℝ) :
    t * (cut (insert m ρ) a : ℝ) = t * cut ρ a + fI m t a := by
  have e : cut (insert m ρ) a = cut ρ a + (if a.val < m then 1 else 0) := by
    unfold cut
    rw [Finset.filter_insert]
    by_cases c : a.val < m
    · simp only [c, if_true]
      rw [Finset.card_insert_of_notMem (fun hh => h (Finset.mem_filter.1 hh).1)]
    · simp [c]
  rw [e]
  by_cases c : a.val < m <;> simp [c, fI] <;> ring
theorem step (hG : GraysonHeightProperties) (h2 : DegreeSupermodularNorthcott) {m : ℕ} (hm : m ≤ N) {τ : ℝ} (hτ : 0 ≤ τ) (y : AutomorphicRepresentationsGL.GA K (Fin N)) (hy : ∀ w, Blk {m} (y.1.2 w).val)
    (W : Submodule K (Fin N → K)) (w0 : W ≠ ⊥) (w1 : W ≠ ⊤) (hW : W ≤ standardFlagSubspace K N m ∨ standardFlagSubspace K N m ≤ W) :
    gray (deg y) W ≤ gray (deg (y * aG K (fI m τ))) W ∧
      (W = standardFlagSubspace K N m → gray (deg y) W + 2 * τ * Fintype.card (AutomorphicRepresentationsGL.CP K) ≤ gray (deg (y * aG K (fI m τ))) W) := by
  obtain ⟨s1, s2, s3⟩ := scale hm hτ y hy
  have hT : 0 ≤ 2 * τ * (Fintype.card (AutomorphicRepresentationsGL.CP K) : ℝ) := by positivity
  exact (hG K (Fin N → K) (adelicDegreeFunction h2 y) (adelicDegreeFunction h2 (y * aG K (fI m τ)))).2.1 (standardFlagSubspace K N m) _ hT s1 s2 s3 W w0 w1 hW
theorem chain (hG : GraysonHeightProperties) (h2 : DegreeSupermodularNorthcott) (σ : Finset ℕ) (hσ : ∀ m ∈ σ, 1 ≤ m ∧ m < N) {t : ℝ} (ht : 0 ≤ t) (y : AutomorphicRepresentationsGL.GA K (Fin N))
    (hy : ∀ w, Blk σ (y.1.2 w).val) (ρ : Finset ℕ) (hρ : ρ ⊆ σ) : ∀ m ∈ σ,
    gray (deg y) (standardFlagSubspace K N m) + (if m ∈ ρ then 2 * t * (Fintype.card (AutomorphicRepresentationsGL.CP K) : ℝ) else 0) ≤
      gray (deg (y * aG K (fun a => t * cut ρ a))) (standardFlagSubspace K N m) := by
  induction ρ using Finset.induction_on with
  | empty =>
    intro m _
    have e : (fun a : Fin N => t * (cut ∅ a : ℝ)) = 0 := funext fun a => by simp [cut]
    rw [e, aG_zero_eq_one, mul_one]
    simp
  | insert m' ρ hn ih =>
    intro m hm
    have ih' := ih (fun a ha => hρ (Finset.mem_insert_of_mem ha)) m hm
    have hm' : m' ∈ σ := hρ (Finset.mem_insert_self _ _)
    have e : (fun a : Fin N => t * (cut (insert m' ρ) a : ℝ)) = (fun a : Fin N => t * (cut ρ a : ℝ)) + fI m' t :=
      funext fun a => cut_insert hn a t
    rw [e, aG_add_eq_mul, ← mul_assoc]
    set y' := y * aG K (fun a : Fin N => t * (cut ρ a : ℝ))
    have hy' : ∀ w, Blk σ (y'.1.2 w).val := fun w => blk_mul (hy w) (blk_diag _)
    have hy2 : ∀ w, Blk {m'} (y'.1.2 w).val := fun w a ha => hy' w a (by rw [Finset.mem_singleton.1 ha]; exact hm')
    obtain ⟨w0, w1⟩ := ParabolicHeightDegree.std_ne (K := K) (N := N) (hσ m hm).1 (hσ m hm).2
    have st := step hG h2 (hσ m' hm').2.le ht y' hy2 (standardFlagSubspace K N m) w0 w1
      ((le_total m m').imp std_mono std_mono)
    by_cases c : m = m'
    · subst c
      have := st.2 rfl
      simp only [hn, if_false, add_zero] at ih'
      simp only [Finset.mem_insert_self, if_true]
      linarith
    · have e2 : (m ∈ insert m' ρ) ↔ m ∈ ρ := by simp [c]
      simp only [e2]
      linarith [st.1]
end GraysonHeightFlagChain
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField Module Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0 eH)
open LocallySymmetricDeRham (latticeImage ParabolicData)
open TwistedTraceFormula.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CuspRegionCut
open ParabolicIwasawaData StandardSubspaceScaling GraysonHeightFlagChain ParabolicHeightDegree
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem wI0 (i : AutomorphicRepresentationsGL.CP E) : wI (A0 E n) i = i := Subtype.ext (InfinitePlace.mk_embedding i.1)
theorem sw0 (i : AutomorphicRepresentationsGL.CP E) (g : GL (Fin (n + 1)) ℂ) : sw (A0 E n) i g = g := by
  have : (A0 E n).φ i = AutomorphicRepresentationsGL.coE (wI (A0 E n) i) := by
    rw [show wI (A0 E n) i = i from wI0 i]; rfl
  unfold sw
  rw [if_pos this]
  rfl
theorem archComponent_eq (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) (i : AutomorphicRepresentationsGL.CP E) : (eH E n x).1 i = x.1.2 i := by
  refine (UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_apply (A0 E n) 1 x.1 i).trans ?_
  show 1 * _ * 1⁻¹ = _
  rw [one_mul, inv_one, mul_one, sw0, wI0]
theorem inf_symm (y : (A0 E n).ArchimedeanGLProduct × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) (i : AutomorphicRepresentationsGL.CP E) : ((eH E n).symm y).1.2 i = y.1 i := by
  rw [← archComponent_eq]; simp
theorem fin_symm (y : (A0 E n).ArchimedeanGLProduct × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) : ((eH E n).symm y).2 = e0 E (n + 1) y.2 := rfl
abbrev gE (η : GL (Fin (n + 1)) E) (m : ℤ) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) := AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ m
theorem gam_cases [LG (GiN E n)] [LG (GfN E n)] (d : UnitaryTraceFormula.LatticeDatumChoices E n) {γ : GiN E n × GfN E n} (hγ : γ ∈ latticeImage d.g) :
    ∃ (η : GL (Fin (n + 1)) E) (m : ℤ), γ = eH E n (gE η m) := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hγ
  obtain ⟨p, rfl⟩ := SimpleTraceFormula.Soft.mem_Gam.1 hh
  exact ⟨p.1, p.2, rfl⟩
theorem grayson_deg_lattice_mul (hG : GraysonHeightProperties) (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (η : GL (Fin (n + 1)) E) (m : ℤ) (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))
    (W : Submodule E (Fin (n + 1) → E)) (w0 : W ≠ ⊥) (w1 : W ≠ ⊤) :
    gray (deg (gE η m * x)) W = gray (deg x) (W.map (eg η).symm.toLinearMap) := by
  have d0 : ∀ U, deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * x) U = deg x (U.map (eg η).symm.toLinearMap) := fun U => by
    have := deg_gam h1 h2 η (AutomorphicRepresentationsGL.aI (Real.log 2)) 0 x U
    simpa using this
  have dm := fun U => deg_gam h1 h2 η (AutomorphicRepresentationsGL.aI (Real.log 2)) m x U
  have c4 := (hG E (Fin (n + 1) → E) (adelicDegreeFunction h2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * x)) (adelicDegreeFunction h2 (gE η m * x))).2.2.2.1
    (m * LocallySymmetricDeRham.UpperTriangularParabolicGL2.LL (AutomorphicRepresentationsGL.aI (Real.log 2) : AutomorphicRepresentationsGL.IdeleGroup₃ E)) (fun U => by
      show deg _ U = deg _ U + _
      rw [dm, d0]; ring) _ w0 w1
  rw [show deg (gE η m * x) = (adelicDegreeFunction h2 (gE η m * x)).deg from rfl, c4]
  show gray (deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * x)) _ = _
  rw [show deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * x) = fun U => deg x (U.map (eg η).symm.toLinearMap) from funext d0]
  exact grayson_comp_map (deg x) (eg η).symm _
theorem blk_tri {N m : ℕ} {M : MM N} (h : Blk {m} M) : M.BlockTriangular (fun x : Fin N => decide (m ≤ x.val)) := fun i j hij => by
  by_cases c1 : m ≤ i.val
  · by_cases c2 : m ≤ j.val
    · simp [c1, c2] at hij
    · exact h m (Finset.mem_singleton_self m) i j (not_le.1 c2) c1
  · have e : decide (m ≤ i.val) = false := decide_eq_false c1
    simp only [e] at hij
    exact absurd hij (by cases decide (m ≤ j.val) <;> decide)
theorem mem_maximalParabolic_iff {N m : ℕ} (g : GL (Fin N) ℂ) : g ∈ parJ ℂ N m ↔ Blk {m} g.val := by
  constructor
  · intro h m' hm a b h1 h2
    rw [Finset.mem_singleton.1 hm] at h1 h2
    refine h.1 ?_
    show decide (m ≤ b.val) < decide (m ≤ a.val)
    rw [decide_eq_true h2, decide_eq_false (not_le.2 h1)]
    decide
  · exact fun h => ⟨blk_tri h, blk_tri (blk_inv g h)⟩
def cs (σ : Finset (Fin n)) : Finset ℕ := σ.image fun j => j.val + 1
theorem cs_one (j : Fin n) : cs {j} = {j.val + 1} := by simp [cs]
theorem cs_mem {σ : Finset (Fin n)} {m : ℕ} (h : m ∈ cs σ) : 1 ≤ m ∧ m < n + 1 := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h
  omega
theorem blk_cs {N : ℕ} {σ : Finset (Fin n)} {M : MM N} : Blk (cs σ) M ↔ ∀ j ∈ σ, Blk (cs {j}) M := by
  constructor
  · intro h j hj m hm
    rw [cs_one, Finset.mem_singleton] at hm
    exact h m (Finset.mem_image.2 ⟨j, hj, hm.symm⟩)
  · intro h m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
    exact h j hj _ (by rw [cs_one]; exact Finset.mem_singleton_self _)
variable [LG (GiN E n)] [LG (GfN E n)]
theorem hypN (hL : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL E n)) :
    @Hyp (A0 E n).I _ (n + 1) _ _ _ _ _ _ (instMeasurableSpaceHI (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL E n) :=
  @Hyp.mk (A0 E n).I _ (n + 1) _ _ _ _ _ _ (instMeasurableSpaceHI (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL E n)
    (fun k => (Sym.pi_mem_K _ _ _ _).trans (forall_congr' fun i => AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact)) (fun x i => rfl)
    (by rw [Sym.pi_g]; simp [complexGLSymmetricSpace]) hL
def pp (hL : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL E n)) (σ : Finset (Fin n)) : ParabolicData (SymmetricSpaceGL E n) :=
  @para (A0 E n).I _ (n + 1) _ _ _ _ _ _ (instMeasurableSpaceHI (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL E n) (hypN hL) (cs σ)
    (@iwG (A0 E n).I _ (n + 1) _ _ _ _ _ _ _ (instMeasurableSpaceHI (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL E n) (hypN hL))
theorem ex_eq (hL : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL E n)) (σ : Finset (Fin n)) (t : ℝ) :
    (SymmetricSpaceGL E n).ex (pp hL σ).A0 t = fun _ => dG (fun a => t * (cut (cs σ) a : ℝ)) :=
  funext fun i => Units.ext ((@ex_A0 (A0 E n).I _ (n + 1) (cs σ) _ _ _ _ _ _ (instMeasurableSpaceHI (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL E n) (hypN hL) t i).trans rfl)
theorem symm_expDiagonalGL_eq (f : Fin (n + 1) → ℝ) : (eH E n).symm ((fun _ => dG f : GiN E n), (1 : GfN E n)) = aG E f :=
  Prod.ext (Prod.ext (Subsingleton.elim _ _) (funext fun w => inf_symm _ w)) (by rw [fin_symm]; exact map_one _)
theorem kap_mem {k : GiN E n} (hk : k ∈ (SymmetricSpaceGL E n).K) : (eH E n).symm (k, (1 : GfN E n)) ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E (n + 1) :=
  Subgroup.subset_closure ⟨fun w => isEmptyElim w, fun w => by rw [inf_symm]; exact (Sym.pi_mem_K _ _ _ _).1 hk w, fun v => by
    rw [fin_symm, map_one, map_one]; exact one_mem _⟩
theorem red (h1 : DegreeInvariance) (hL : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL E n)) (σ : Finset (Fin n)) (x : GiN E n × GfN E n) :
    ∃ Y : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), (∀ w, Blk (cs σ) (Y.1.2 w).val) ∧ deg ((eH E n).symm x) = deg Y ∧
      ∀ t, deg ((eH E n).symm ((pp hL σ).flow t x)) = deg (Y * aG E (fun a => t * (cut (cs σ) a : ℝ))) := by
  have hs := ((pp hL σ).iw x.1).choose_spec
  set p0 := ((pp hL σ).iw x.1).choose
  have hq := hs.2.choose_spec
  set kk := (pp hL σ).kk x.1 with hkk
  have hk : kk ∈ (SymmetricSpaceGL E n).K := hq.1
  have e0 : x.1 = p0 * kk := hq.2
  have dK : ∀ y : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), deg (y * (eH E n).symm (kk, (1 : GfN E n))) = deg y :=
    fun y => funext fun W => (h1 E (n + 1) y).2.2.1 _ (kap_mem hk) W
  refine ⟨(eH E n).symm (p0, x.2), fun w => by rw [inf_symm]; exact hs.1 w, ?_, fun t => ?_⟩
  · have e : x = (p0, x.2) * (kk, (1 : GfN E n)) := Prod.ext e0 (mul_one _).symm
    conv_lhs => rw [e, map_mul]
    exact dK _
  · set a := (SymmetricSpaceGL E n).ex (pp hL σ).A0 t with ha
    have f1 : (pp hL σ).flow t x = (p0, x.2) * (a, (1 : GfN E n)) * (kk, (1 : GfN E n)) := by
      refine Prod.ext ?_ (show x.2 = x.2 * 1 * 1 by simp)
      show x.1 * kk⁻¹ * a * kk = p0 * a * kk
      rw [e0, mul_inv_cancel_right]
    rw [f1, map_mul, dK, map_mul, ha, ex_eq, symm_expDiagonalGL_eq]
theorem cut_one (m : ℕ) (t : ℝ) : (fun a : Fin (n + 1) => t * (cut {m} a : ℝ)) = fI m t := funext fun a => by
  by_cases c : a.val < m <;> simp [cut, fI, Finset.filter_singleton, c]
end CuspRegionCut
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
open ParabolicIwasawaData StandardSubspaceScaling GraysonHeightFlagChain ParabolicHeightDegree CuspRegionCut in
theorem czPar_holds : GeneralLinearCuspStatements.StandardParabolicFlows := by
  intro hG h1 h2 E _ _ n _ _ d hL
  refine ⟨pp hL, ?_, ?_, ?_, ?_, ?_⟩
  · intro j x
    show (∀ i, Blk (cs {j}) (x i).val) ↔ _
    rw [cs_one]
    exact forall_congr' fun i => (mem_maximalParabolic_iff _).symm
  · intro σ hσ x
    show (∀ i, Blk (cs σ) (x i).val) ↔ ∀ j ∈ σ, ∀ i, Blk (cs {j}) (x i).val
    exact ⟨fun h j hj i => blk_cs.1 (h i) j hj, fun h i => blk_cs.2 fun j hj => h j hj i⟩
  · intro j t ht0 y y' Z hZ i1 i2
    exact @ctr (A0 E n).I _ (n + 1) (cs {j}) _ _ _ _ _ _ (instMeasurableSpaceHI (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL E n) (hypN hL) t ht0 y y' Z hZ i1 i2
  · intro σ j hj x t ht0
    obtain ⟨Y, hY, e1, e2⟩ := red h1 hL σ x
    unfold GeneralLinearCuspStatements.ht
    rw [e1, e2 t]
    have hm : j.val + 1 ∈ cs σ := Finset.mem_image.2 ⟨j, hj, rfl⟩
    have := chain (K := E) (N := n + 1) hG h2 (cs σ) (fun m hm => cs_mem hm) ht0 Y hY (cs σ) subset_rfl _ hm
    rw [if_pos hm] at this
    have c1 : (1 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) := by exact_mod_cast LocallySymmetricDeRham.UpperTriangularParabolicGL2.card_complexPlaces_pos₄ (E := E)
    nlinarith
  · intro j j' hne γ hγ x t ht0 a1 a2
    obtain ⟨η, m, rfl⟩ := gam_cases d hγ
    obtain ⟨Y, hY, e1, e2⟩ := red h1 hL {j} x
    obtain ⟨v0, v1⟩ := std_ne (K := E) (N := n + 1) (k := j.val + 1) (by omega) (by omega)
    obtain ⟨w0, w1⟩ := std_ne (K := E) (N := n + 1) (k := j'.val + 1) (by omega) (by omega)
    set W := (standardFlagSubspace E (n + 1) (j'.val + 1)).map (eg η).symm.toLinearMap with hW
    have fr : finrank E W = j'.val + 1 := (LinearEquiv.finrank_map_eq _ _).trans (finrank_std (by omega))
    have u0 : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at fr; omega
    have u1 : W ≠ ⊤ := fun h => by rw [h, finrank_top, Module.finrank_fin_fun] at fr; omega
    have hE : ∀ z, GeneralLinearCuspStatements.ht j' (eH E n (gE η m) * z) = gray (deg ((eH E n).symm z)) W := fun z => by
      unfold GeneralLinearCuspStatements.ht
      rw [map_mul, ContinuousMulEquiv.symm_apply_apply]
      exact grayson_deg_lattice_mul hG h1 h2 η m _ _ w0 w1
    rw [hE] at a2
    rw [hE, hE, e2 t, e1]
    rw [e1] at a2
    unfold GeneralLinearCuspStatements.ht at a1
    rw [e1] at a1
    have cmp := (hG E (Fin (n + 1) → E) (adelicDegreeFunction h2 Y) (adelicDegreeFunction h2 Y)).1 _ W v0 v1 u0 u1 a1 a2
    have hY' : ∀ w, Blk {j.val + 1} (Y.1.2 w).val := fun w => by rw [← cs_one]; exact hY w
    rw [cs_one, cut_one]
    exact (step hG h2 (by omega) ht0 Y hY' W u0 u1 cmp.symm).1
end AutomorphicCohomology
end
end
section
noncomputable section
namespace AutomorphicCohomology
theorem cuspN_holds : GeneralLinearCusps :=
  GeneralLinearCuspStatements.cusps_of_height_properties HeightInvariance.czInv_holds HeightLocalMeasurability.heightLocalProperties_holds HeightReduction.czRed_holds czPar_holds czDec_holds
end AutomorphicCohomology
end
end
