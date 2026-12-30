import Gln.Reciprocity.FontaineMazur.Automorphy.FunctionalEquations.Phase
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LPolynomialDegree
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate Polynomial

namespace FontaineMazurTheory.Automorphy.Completion.Equations

open AutomorphicRepresentationsGL (Cusp HeckeM evq)
open AutomorphicTensorProduct (localComponentClass ψv)
open AutomorphicComparison (Rp GLv)

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {n m : ℕ} {v : Place E} {P P' Pd : ℂ[X]} {ε : ℂ → ℂ}

section Conjugates

variable {ρ σ : Rp (GLv (Fin n) v)} {ρ' σ' : Rp (GLv (Fin m) v)} {ψ : AddChar (AdelicSymplecticBasics.Fv E v) Circle}

private theorem isConjugate_symm (h : AutomorphicRepresentationsGL.Ex.IsComplexConjugateRep ρ σ) : AutomorphicRepresentationsGL.Ex.IsComplexConjugateRep σ ρ :=
  let ⟨e, d, de, ed, comm⟩ := h
  ⟨d, e, ed, de, fun g y => by rw [← de (ρ.π g (d y)), comm, ed]⟩

private theorem conj_mem_whittakerModel₂ (h : AutomorphicRepresentationsGL.Ex.IsComplexConjugateRep ρ σ) {W} (hW : W ∈ AutomorphicRepresentationsGL.Wh ρ ψ) : (fun g => conj (W g)) ∈ AutomorphicRepresentationsGL.Wh σ ψ⁻¹ := by
  obtain ⟨d, e, -, de, comm⟩ := isConjugate_symm h
  obtain ⟨Λ, hΛ, y, rfl⟩ := hW
  refine ⟨⟨⟨fun x => conj (Λ (d x)), by simp⟩, by simp⟩, fun u hu x => ?_, e y, by simp [comm, de]⟩
  change conj (Λ (d _)) = _ * conj (Λ (d x))
  rw [comm, hΛ u hu, map_mul, AddChar.inv_apply', Circle.coe_inv_eq_conj]

private theorem conj_cpow_real {x : ℝ} (hx : 0 ≤ x) (s : ℂ) : conj ((x : ℂ) ^ s) = (x : ℂ) ^ conj s := by
  rw [Complex.cpow_conj _ _ (Complex.arg_ofReal_of_nonneg hx ▸ Real.pi_pos.ne), Complex.conj_ofReal]

private theorem dvd_conj (c : AutomorphicRepresentationsGL.Ex.IsComplexConjugateRep ρ σ) (c' : AutomorphicRepresentationsGL.Ex.IsComplexConjugateRep ρ' σ') (h : LocalHarmonicAnalysis.WhittakerTypeLFactors.LL ρ ρ' ψ P) (h' : LocalHarmonicAnalysis.WhittakerTypeLFactors.LL σ σ' ψ P') :
    P ∣ P'.map (starRingEnd ℂ) := by
  refine LocalHarmonicAnalysis.WhittakerTypeLFactors.lGenerator_dvd_of_quotient h ?_
  rintro _ ⟨hn, hm, W, hW, W', hW', Φ, rfl⟩
  obtain ⟨e, ⟨R, N, laurent⟩, x, far⟩ := (LocalHarmonicAnalysis.WhittakerTypeLFactors.LL_inv_character_iff.2 h').2.1 _
    ⟨hn, hm, _, conj_mem_whittakerModel₂ c hW, _, conj_mem_whittakerModel₂ c' hW', ⟨conj ∘ Φ.1, Φ.2.1.comp _, Φ.2.2.comp_left (map_zero _)⟩, rfl⟩
  have zeta {k : ℕ} (z : ℂ) (f : GLv (Fin k) v → ℂ) (s : ℂ) : conj (LocalHarmonicAnalysis.MirabolicRankinSelberg.QuotientZetaIntegral z f s) = LocalHarmonicAnalysis.MirabolicRankinSelberg.QuotientZetaIntegral (conj z) (fun g => conj (f g)) (conj s) := by
    simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.QuotientZetaIntegral, AutomorphicRepresentationsGL.intN, Complex.conj_tsum, map_mul, Complex.conj_ofReal, ← integral_conj, ← map_sub]
    refine tsum_congr fun μ => congrArg _ (integral_congr_ae (.of_forall fun g => congrArg _ ?_))
    exact conj_cpow_real (norm_nonneg _) _
  refine ⟨fun s => conj (e (conj s)), ⟨R.map (starRingEnd ℂ), N, fun s => ?_⟩, x, fun s hs => ?_⟩
  · simpa [← Polynomial.eval_map_apply, conj_cpow_real (SymplecticTransfer.residueCard_pos₃ v).le] using congrArg conj (laurent (conj s))
  · simp only [far (conj s) hs, map_mul, zeta, LocalHarmonicAnalysis.WhittakerTypeLFactors.fk, ← Polynomial.eval_map_apply, conj_cpow_real (SymplecticTransfer.residueCard_pos₃ v).le, map_neg,
      Function.comp_apply, Complex.conj_conj, map_sub, map_div₀, map_add, map_natCast, map_ofNat]
    rfl

theorem factor_conj (c : AutomorphicRepresentationsGL.Ex.IsComplexConjugateRep ρ σ) (c' : AutomorphicRepresentationsGL.Ex.IsComplexConjugateRep ρ' σ') (h : LocalHarmonicAnalysis.WhittakerTypeLFactors.LL ρ ρ' ψ P) (h' : LocalHarmonicAnalysis.WhittakerTypeLFactors.LL σ σ' ψ P') :
    P' = P.map (starRingEnd ℂ) := by
  obtain ⟨u, eq⟩ := associated_of_dvd_dvd (dvd_conj (isConjugate_symm c) (isConjugate_symm c') h' h)
    (by simpa [Polynomial.map_map] using Polynomial.map_dvd (starRingEnd ℂ) (dvd_conj c c' h h'))
  obtain ⟨a, -, ha⟩ := Polynomial.isUnit_iff.1 u.isUnit
  obtain rfl : a = 1 := by simpa [← ha, h.1, h'.1] using congrArg (Polynomial.eval 0) eq
  simpa [← ha] using eq

end Conjugates

variable {π : Cusp E (Fin n)} {π' : Cusp E (Fin m)} {Y : Multiset ℂ}

variable (π π' v) in
def factor : ℂ[X] × ℤ := Classical.epsilon fun x => ∃ Pd, ∃ c ≠ (0 : ℂ),
  BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass π v) (localComponentClass π' v) x.1 Pd fun s => c * (SymplecticTransfer.qv v : ℂ) ^ (-(x.2 * s))

theorem factor_congr {σ : Cusp E (Fin n)} {σ' : Cusp E (Fin m)} (h : localComponentClass π v = localComponentClass σ v) (h' : localComponentClass π' v = localComponentClass σ' v) :
    factor v π π' = factor v σ σ' := by rw [factor, factor, h, h']

theorem exists_factor (v : Place E) (π : Cusp E (Fin n)) (π' : Cusp E (Fin m)) (hn : 0 < n) (hm : 0 < m) : ∃ Pd, ∃ c ≠ (0 : ℂ),
    AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (ψv v) (factor v π π').1 Pd fun s => c * (SymplecticTransfer.qv v : ℂ) ^ (-((factor v π π').2 * s)) := by
  obtain ⟨-, -, good, dim, generic, -⟩ := BaseChangeAndInduction.Main.glob E n π v hn
  obtain ⟨-, -, -, dim', generic', -⟩ := BaseChangeAndInduction.Main.glob E m π' v hm
  obtain ⟨P, Pd, ε, h⟩ := BaseChangeAndInduction.G.exists_classRankinSelbergData good (hn.trans_eq dim.symm) (hm.trans_eq dim'.symm) generic generic'
  obtain ⟨c, k, ne, eq⟩ := h.mono good
  obtain rfl := funext eq
  obtain ⟨Pd, c, ne, h⟩ := Classical.epsilon_spec (p := fun x : ℂ[X] × ℤ => ∃ Pd, ∃ c ≠ (0 : ℂ),
    BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass π v) (localComponentClass π' v) x.1 Pd fun s => c * (SymplecticTransfer.qv v : ℂ) ^ (-(x.2 * s))) ⟨(P, k), Pd, c, ne, h⟩
  exact ⟨Pd, c, ne, (BaseChangeAndInduction.SupportCharacterSeparation.LE_loc_iff_GD_localComponent BaseChangeAndInduction.Main.glob hn hm).2 h⟩

theorem factor_eval_zero (hn : 0 < n) (hm : 0 < m) (v : Place E) : (factor v π π').1.eval 0 = 1 :=
  let ⟨_, _, _, h⟩ := exists_factor v π π' hn hm
  (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one h).1

theorem natDegree_factor_le (hn : 0 < n) (hm : 0 < m) : (factor v π π').1.natDegree ≤ n * m := by
  obtain ⟨_, _, _, h⟩ := exists_factor v π π' hn hm
  simpa only [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent] using UnitaryLift.LPolynomialDegreeBound.natDegree_lPolynomial_le (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v) (((BaseChangeAndInduction.SupportCharacterSeparation.LE_loc_iff_GD_localComponent BaseChangeAndInduction.Main.glob hn hm).1 h).ld (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v)).1

private theorem localComponentClass_conj_eq_dual (hn : 0 < n) (u : π.Unitary) : localComponentClass (RankinSelbergTheory.HeckeEigenvalueBound.bar π) v = LocalHarmonicAnalysis.ClassTwistDual.mirrorClass (localComponentClass π v) :=
  have dual : LocalHarmonicAnalysis.ClassTwistDual.IsDualClass₂ (localComponentClass π v) (localComponentClass (RankinSelbergTheory.HeckeEigenvalueBound.bar π) v) :=
    LocalHarmonicAnalysis.ClassTwistDual.isDualClass_of_isDual (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good _ v) ((LocalCoefficients.locF_holds E n π v).2.2.2.2.2.2.2 u (RankinSelbergTheory.HeckeEigenvalueBound.bar π) rfl)
  dual.uniq (LocalHarmonicAnalysis.ClassTwistDual.DU_thc_of_GP (LocalHarmonicAnalysis.ClassTwistDual.hy (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v)) (BaseChangeAndInduction.CuspFormLocalComponents₂.generic_localComponent RankinSelbergTheory.Main.sha π v hn))

theorem dual_eq_conj (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary) (h : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (ψv v) P Pd ε) :
    Pd = P.map (starRingEnd ℂ) := by
  have good := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v
  have facts {π : Cusp E (Fin n)} {π' : Cusp E (Fin m)} {P Pd ε} (h : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (ψv v) P Pd ε) :
      LocalHarmonicAnalysis.WhittakerTypeLFactors.LL (π.loc v) (π'.loc v) (ψv v) P ∧ AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (localComponentClass π v) (localComponentClass π' v) = P ∧
        AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (LocalHarmonicAnalysis.ClassTwistDual.mirrorClass (localComponentClass π v)) (LocalHarmonicAnalysis.ClassTwistDual.mirrorClass (localComponentClass π' v)) = Pd :=
    have g := BaseChangeAndInduction.Main.glob E n π v hn
    have g' := BaseChangeAndInduction.Main.glob E m π' v hm
    ⟨(LocalHarmonicAnalysis.WhittakerTypeLFactors.lPolynomial_of_lEpsilonFactors good.1 good.2 g.1.1 g'.1.1 h).1, AutomorphicTensorProduct.lp_le good hn hm g.1 g'.1 g.2.1 g'.2.1 h⟩
  obtain ⟨_, _, _, h'⟩ := exists_factor v (RankinSelbergTheory.HeckeEigenvalueBound.bar π) (RankinSelbergTheory.HeckeEigenvalueBound.bar π') hn hm
  rw [← (facts h).2.2, ← localComponentClass_conj_eq_dual hn u, ← localComponentClass_conj_eq_dual hm u', (facts h').2.1]
  exact factor_conj (RankinSelbergTheory.HeckeEigenvalueBound.isConjugate_loc_bar π v) (RankinSelbergTheory.HeckeEigenvalueBound.isConjugate_loc_bar π' v) (facts h).1 (facts h').1

theorem exponent_unique {c c' : ℂ} {k k' : ℤ} (ne : c ≠ 0)
    (h : (fun s : ℂ => c * (SymplecticTransfer.qv v : ℂ) ^ (-(k * s))) = fun s : ℂ => c' * (SymplecticTransfer.qv v : ℂ) ^ (-(k' * s))) : k = k' := by
  obtain rfl : c = c' := by simpa using congrFun h 0
  have eq := congrArg (phase · 0) h
  simp only [(phase_monomial ne (SymplecticTransfer.residueCard_pos₃ v) _).2, neg_inj] at eq
  exact Int.cast_injective (mul_right_cancel₀ (log_residueCard_pos v).ne' eq)

variable (π v Y) in
def HasSatake : Prop := ∃ α, HeckeM (π.loc v) α ∧ AutomorphicRepresentationsGL.ms α = Y

theorem HasSatake.sph (h : HasSatake v π Y) : (π.loc v).Sph := h.choose_spec.1.1

theorem HasSatake.card (h : HasSatake v π Y) : Y.card = n := by
  obtain ⟨α, -, rfl⟩ := h
  simp [AutomorphicRepresentationsGL.ms]

theorem HasSatake.eq (h : HasSatake v π Y) : AutomorphicTensorProduct.sat (π.loc v) = Y :=
  let ⟨α, h, e⟩ := h
  ((RamanujanSelberg.satakeLocalComponentProperties_holds E n π v).2.2.2 α h).trans e

theorem HasSatake.hasRoots {Z Z' : System E} (h : HasSatake v π (Z v)) (h' : HasSatake v π' (Z' v)) (hn : 0 < n) (hm : 0 < m) :
    HasRoots (factor v π π').1 (product Z Z' v) := fun x => by
  obtain ⟨α, h, e⟩ := h
  obtain ⟨β, h', e'⟩ := h'
  obtain ⟨_, _, _, k⟩ := exists_factor v π π' hn hm
  rw [(BaseChangeAndInduction.SupportCharacterSeparation.lPolynomial_eq_eulerPolynomial_of_unramified BaseChangeAndInduction.Main.glob hn hm h h' k).1, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval, product, ← e, ← e']
  simp only [AutomorphicRepresentationsGL.ms, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map]; rfl

theorem HasSatake.exponent_eq_zero {Y'} (h : HasSatake v π Y) (h' : HasSatake v π' Y') (hn : 0 < n) (hm : 0 < m)
    (unram : SymplecticTransfer.Unram v (ψv v)) : (factor v π π').2 = 0 := by
  obtain ⟨_, _, ne, k⟩ := exists_factor v π π' hn hm
  exact exponent_unique (c' := 1) ne
    (((BaseChangeAndInduction.SupportCharacterSeparation.lPolynomial_eq_eulerPolynomial_of_unramified BaseChangeAndInduction.Main.glob hn hm h.choose_spec.1 h'.choose_spec.1 k).2.2 unram).trans (funext fun _ => by simp))

theorem hasSatake_dual {S : Finset (Place E)} {t : Place E → Fin n → ℂ} (hn : 0 < n) (u : π.Unitary) (h : RankinSelbergTheory.Sat π S t) (hv : v ∉ S) :
    HasSatake v π.dual (conjugate (ofFn t) v) := by
  obtain ⟨γ, dual, eq⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual h
  have same := ((BaseChangeAndInduction.Main.exponentBounds_holds E n π v hn u).1 (h v hv).1).2
  rw [HasSatake.eq ⟨_, h v hv, rfl⟩] at same
  exact ⟨_, dual v hv, (eq v hv).trans (same.trans (Multiset.map_map ..)).symm⟩

end FontaineMazurTheory.Automorphy.Completion.Equations
