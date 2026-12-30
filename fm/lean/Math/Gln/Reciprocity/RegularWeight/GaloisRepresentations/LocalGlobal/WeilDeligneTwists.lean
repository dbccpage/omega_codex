import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.UnramifiedTwist
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.IsometricExtensions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.HenniartEpsilonFactors
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfAdditiveCharacter
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.TemperedBound
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalSelfDuality
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Levels
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.TransportToPlaces
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.AttachedRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.Uniqueness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.PoleCounts
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.GaloisRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.AlmostSquareIntegrable
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
noncomputable section
namespace LocalCorrespondence
namespace LocalFieldBasicFacts
set_option backward.isDefEq.respectTransparency false
variable {x : LF} {n : ℕ}

theorem q_ne (x : LF) : (x.q : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 fun e => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
theorem deg_mul (a b : x.W) : deg (a * b) = deg a + deg b := rfl
theorem deg_one : deg (1 : x.W) = 0 := rfl
theorem nrm_mul (s : ℂ) (a b : x.W) : nrm s (a * b) = nrm s a * nrm s b := by
  unfold nrm
  rw [deg_mul, ← Complex.cpow_add _ _ (q_ne x)]
  congr 1
  push_cast
  ring
theorem nrm_one (s : ℂ) : nrm s (1 : x.W) = 1 := by simp [nrm, deg_one]
theorem nrm_ne (s : ℂ) (w : x.W) : nrm s w ≠ 0 := fun e =>
  q_ne x ((Complex.cpow_eq_zero_iff _ _).1 e).1
def twH (ρ : x.W →* Mat n) (s : ℂ) : x.W →* Mat n where
  toFun w := nrm s w • ρ w
  map_one' := by simp [nrm_one]
  map_mul' a b := by rw [map_mul, nrm_mul, smul_mul_smul_comm]
def weilDegreeHom₂ (x : LF) : x.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp x.W.subtype
theorem open_deg (x : LF) : IsOpen (((weilDegreeHom₂ x).ker : Subgroup x.W) : Set x.W) := by
  have : Continuous (weilDegreeHom₂ x) := continuous_snd.comp continuous_subtype_val
  have h := (isOpen_discrete ({1} : Set (Multiplicative ℤ))).preimage this
  convert h using 1
  ext w
  exact MonoidHom.mem_ker
theorem open_tw (ρ : x.W →* Mat n) (s : ℂ) (h : IsOpen {w | ρ w = 1}) : IsOpen {w | twH ρ s w = 1} := by
  have h0 : IsOpen ((ρ.ker ⊓ (weilDegreeHom₂ x).ker : Subgroup x.W) : Set x.W) := by
    rw [Subgroup.coe_inf]
    exact IsOpen.inter h (open_deg x)
  have h1 : (ρ.ker ⊓ (weilDegreeHom₂ x).ker : Subgroup x.W) ≤ (twH ρ s).ker := by
    intro w hw
    have a : ρ w = 1 := hw.1
    have b : deg w = 0 := congrArg Multiplicative.toAdd hw.2
    show nrm s w • ρ w = 1
    simp [a, nrm, b]
  exact Subgroup.isOpen_mono h1 h0
def twistWeilDeligne₂ (V : WD x n) (s : ℂ) : WD x n where
  ρ := twH V.ρ s
  N := V.N
  smooth := open_tw _ _ V.smooth
  nil := V.nil
  rel w := by
    show (nrm s w • V.ρ w) * V.N = nrm 1 w • (V.N * (nrm s w • V.ρ w))
    rw [smul_mul_assoc, V.rel w, mul_smul_comm, smul_comm]
  ss w := by
    show Module.End.IsSemisimple (nrm s w • V.ρ w).mulVecLin
    have : (nrm s w • V.ρ w).mulVecLin = nrm s w • (V.ρ w).mulVecLin := by
      ext1; simp
    rw [this]
    exact Module.End.IsSemisimple_smul _ (V.ss w)
theorem tr_tw (V : WD x n) (s : ℂ) : (twistWeilDeligne₂ V s).tr = V.tr * nrm s := by
  funext w
  show (nrm s w • V.ρ w).trace = (V.ρ w).trace * nrm s w
  rw [Matrix.trace_smul, smul_eq_mul, mul_comm]
theorem ch_theta_apply (M : LocalFieldModel x) (t : x.W → ℂ) (w : x.W) : M.ch t (M.θ w) = t w := by
  simp [LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero₃]
theorem chn (h1 : Flat) (M : LocalFieldModel x) (t : x.W → ℂ) (s : ℂ) :
    M.ch (t * nrm s) = M.ch t * WeilDeligneTheory.nrm M.pt.k M.pt.P s := by
  funext g
  by_cases hg : g ∈ M.pt.W
  · obtain ⟨w, e⟩ := M.θ.surjective ⟨g, hg⟩
    obtain rfl : (M.θ w : CharactersWithLocalConditions.G) = g := congrArg Subtype.val e
    show M.ch _ (M.θ w) = M.ch t (M.θ w) * WeilDeligneTheory.nrm _ _ s (M.θ w)
    rw [ch_theta_apply, ch_theta_apply, (h1 x M).1]
    rfl
  · simp [LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero₃, hg]
theorem exists_weil_deligne_rep_of_character (h1 : Flat) (M : LocalFieldModel x) (n : ℕ) (t : CharactersWithLocalConditions.G → ℂ) (ht : WeilDeligneTheory.IsCh M.pt.k M.pt.P n t) :
    ∃ V : WD x n, M.ch V.tr = t ∧ V.tr = fun w => t (M.θ w) := by
  obtain ⟨ρ, hs, rfl⟩ := ht
  let W0 : WeilDeligneTheory.WeilDeligneRep₂ M.pt.k M.pt.P ℂ n := ⟨ρ, 0, hs, IsNilpotent.zero, fun w => by simp⟩
  obtain ⟨⟨V', hV'⟩, hf⟩ := WeilDeligneTheory.P.parFacts.fss M.pt n W0
  obtain ⟨hF, hp⟩ := hf V' hV'
  obtain ⟨V, rfl⟩ := ((h1 x M).2 n).2 V' hF
  have e : M.ch V.tr = WeilDeligneTheory.ch ρ := by
    obtain ⟨-, -, a, -⟩ := ((h1 x M).2 n).1 V
    rw [← a]
    show WeilDeligneTheory.chP M.pt (M.fl V).par = _
    rw [hp]
    exact WeilDeligneTheory.P.parFacts.chP M.pt n W0
  refine ⟨V, e, ?_⟩
  funext w
  rw [← e, ch_theta_apply]
theorem qc (pt : WeilDeligneTheory.Pt) : (SymplecticTransfer.qv pt.v : ℂ) = (pt.q : ℂ) := by
  rw [AutomorphicRepresentationsGL.Lc.q_eq]
  simp
open scoped Classical in
theorem exists_polynomial_eq_Linv (pt : WeilDeligneTheory.Pt) (a : WeilDeligneTheory.IrrF pt × ℝ) : ∃ Q : Polynomial ℂ, Q.eval 0 = 1 ∧
    ∀ s, AutomorphicRepresentationsGL.evq pt.v Q s = (WeilDeligneTheory.locOf pt).Linv a.1 (s + a.2) := by
  by_cases h : WeilDeligneTheory.IsUnramifiedIrreducible a.1.1
  · refine ⟨1 - Polynomial.C (a.1.1.1 (WeilDeligneTheory.Phi pt.k pt.P) * (pt.q : ℂ) ^ (-((a.2 : ℂ) + (a.1.2 : ℂ) / 2))) * Polynomial.X,
      by simp, fun s => ?_⟩
    have hq : (pt.q : ℂ) ≠ 0 := WeilDeligneTheory.q_ne WeilDeligneTheory.weil pt
    show _ = if WeilDeligneTheory.IsUnramifiedIrreducible a.1.1 then _ else _
    rw [if_pos h, AutomorphicRepresentationsGL.evq, qc]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_assoc, ← Complex.cpow_add _ _ hq]
    congr 3
    ring
  · refine ⟨1, by simp, fun s => ?_⟩
    show _ = if WeilDeligneTheory.IsUnramifiedIrreducible a.1.1 then _ else _
    rw [if_neg h]
    simp [AutomorphicRepresentationsGL.evq]
theorem lin (pt : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par pt) : ∃ Q : Polynomial ℂ, Q.eval 0 = 1 ∧ ∀ s, AutomorphicRepresentationsGL.evq pt.v Q s = ParameterLFactorInv φ s := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨1, by simp, fun s => by simp [AutomorphicRepresentationsGL.evq, ParameterLFactorInv]⟩
  | cons a φ ih =>
    obtain ⟨Q, h0, hQ⟩ := ih
    obtain ⟨R, r0, hR⟩ := exists_polynomial_eq_Linv pt a
    refine ⟨R * Q, by simp [h0, r0], fun s => ?_⟩
    simp only [AutomorphicRepresentationsGL.evq, ParameterLFactorInv, Polynomial.eval_mul, Multiset.map_cons, Multiset.prod_cons] at hQ hR ⊢
    rw [hR s, hQ s]
theorem linM (M : LocalFieldModel x) (φ : WeilDeligneTheory.Par M.pt) : ∃ Q : Polynomial ℂ, Q.eval 0 = 1 ∧
    ∀ s, AutomorphicRepresentationsGL.evq x.v Q s = ParameterLFactorInv φ s := by
  obtain ⟨Q, h0, h⟩ := lin M.pt φ
  refine ⟨Q, h0, fun s => (h s).symm ▸ ?_⟩
  have : (SymplecticTransfer.qv x.v : ℂ) = (SymplecticTransfer.qv M.pt.v : ℂ) := by
    rw [qc, M.q]
    rfl
  simp only [AutomorphicRepresentationsGL.evq, this]
theorem epsI_ne_zero (pt : WeilDeligneTheory.Pt) (ψ) (a : WeilDeligneTheory.IrrF pt) (z : ℂ) (h : WeilDeligneTheory.GoodPsi pt ψ) : WeilDeligneTheory.indecomposableEpsilon pt ψ a z ≠ 0 := by
  rw [WeilDeligneTheory.E.indecomposableEpsilon_eq]
  obtain ⟨k, hk⟩ := WeilDeligneTheory.E.isLocalWeilCharacter_mul_segment (WeilDeligneTheory.E.ch_of_irreducible a.1) a.2 z
  exact mul_ne_zero ((WeilDeligneTheory.E.isEps ClassFieldsTheory.deligne41).ne pt ψ _ k _ h (WeilDeligneTheory.psi'.sd pt ψ h).1 hk)
    (Finset.prod_ne_zero_iff.2 fun i _ => WeilDeligneTheory.E.xf_ne_zero a.1 _)
theorem epsne (pt : WeilDeligneTheory.Pt) (ψ) (φ : WeilDeligneTheory.Par pt) (s : ℂ) (h : WeilDeligneTheory.GoodPsi pt ψ) : WeilDeligneTheory.epsPsi pt ψ φ s ≠ 0 := by
  refine Multiset.prod_ne_zero fun e => ?_
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 e
  exact epsI_ne_zero pt ψ a.1 _ h ha
theorem laws (pt : WeilDeligneTheory.Pt) : (WeilDeligneTheory.locOf pt).Laws :=
  WeilDeligneTheory.laws_fin WeilDeligneTheory.weil pt (WeilDeligneTheory.mainEps ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 ClassFieldsTheory.deligne511).2.1
theorem good (M : LocalFieldModel x) (ψ : AddChar x.K Circle) (hc : Continuous ψ) (hn : ψ ≠ 1) : WeilDeligneTheory.GoodPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c ψ) :=
  ⟨hc.comp M.tp.cont, fun e => hn (AddChar.ext _ _ fun a => by
    obtain ⟨a, rfl⟩ := M.c.surjective a
    exact DFunLike.congr_fun e a)⟩
theorem exists_eq_of_good_psi (h6 : MsE) (M : LocalFieldModel x) (ψ') (h : WeilDeligneTheory.GoodPsi M.pt ψ') : ∃ D : Ms x, AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ = ψ' := by
  obtain ⟨D, hD⟩ := (h6 x).2 (AutomorphicRepresentationsGL.Ld.pψ M.c.symm ψ') (h.1.comp M.tp.symm.cont) fun e => h.2 (AddChar.ext _ _ fun a => by
    have := DFunLike.congr_fun e (M.c a)
    simpa [AutomorphicRepresentationsGL.Ld.pψ] using this)
  refine ⟨D, AddChar.ext _ _ fun a => ?_⟩
  simp [hD, AutomorphicRepresentationsGL.Ld.pψ]
theorem eps (h1 : Flat) (h2 : ModelEpsilonDetCompat) (M : LocalFieldModel x) (ε) (D : Ms x) (n) (V : WD x n) (Φ) (s : ℂ) (hE : AgE ε M) (hΦ : deg Φ = -1) :
    V.eps ε Φ D.ψ s = WeilDeligneTheory.epsPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) (M.par V) s := by
  rw [(WeilDeligneTheory.mainEps ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 ClassFieldsTheory.deligne511).2.2 M.pt n (M.fl V) _ s (good M _ D.cont D.ne)]
  obtain ⟨e1, e2⟩ := h2 x M n V Φ s hΦ
  unfold WD.eps WeilDeligneTheory.WeilDeligneRep₂.eps
  rw [e1, e2, ← tr_tw, hE D n (twistWeilDeligne₂ V s), tr_tw, LocalFieldModel.e0, chn h1, (((h1 x M).2 n).1 V).2.2.2]
end LocalFieldBasicFacts
open LocalFieldBasicFacts in
theorem parameterFacts_of (h1 : Flat) (h2 : ModelEpsilonDetCompat) (h3 : WeilDeligneParameterBijection) (h4 : WeilDeligneParameterDual) (h5 : ParameterTensorCompat) (h6 : MsE) (h7 : ModelNonempty) : EpsilonFactorProperties where
  good _ M ψ hc hn := good M ψ hc hn
  goodx _ M ψ' h := exists_eq_of_good_psi h6 M ψ' h
  isCh x M n V := by
    refine ⟨(M.fl V).ρ, (M.fl V).smooth, ?_⟩
    exact ((((h1 x M).2 n).1 V).2.2.2).symm
  existsRepOfCharacter _ M n t h := exists_weil_deligne_rep_of_character h1 M n t h
  tws _ _ V s := ⟨twistWeilDeligne₂ V s, tr_tw V s⟩
  chn _ M t s := chn h1 M t s
  lin := lin
  linM _ M φ := linM M φ
  epsne pt ψ φ s h := epsne pt ψ φ s h
  dual x n V := by
    obtain ⟨M⟩ := h7 x
    obtain ⟨U, hU⟩ := (h3 x M n).2 (dualP (M.par V)) (by
      rw [(laws M.pt).parameterDim_dualParameter]
      exact (((h1 x M).2 n).1 V).2.1)
    exact ⟨U, (h4 x M n V U).2 hU⟩
  ten x n m V V' := by
    obtain ⟨M⟩ := h7 x
    obtain ⟨U, hU⟩ := (h3 x M (n * m)).2 (tenP (M.par V) (M.par V')) (by
      rw [(laws M.pt).dim_tensorParameter, (((h1 x M).2 n).1 V).2.1, (((h1 x M).2 m).1 V').2.1])
    exact ⟨U, (h5 x M n m _ V V' U).2 hU⟩
  eps _ M ε D n V Φ s hE hΦ := eps h1 h2 M ε D n V Φ s hE hΦ
  phi x := by
    obtain ⟨M⟩ := h7 x
    obtain ⟨m, d, -⟩ := WeilDeligneTheory.weil.phi M.pt
    refine ⟨M.θ.symm ⟨_, m⟩, ?_⟩
    rw [← M.deg, MulEquiv.apply_symm_apply]
    exact d
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace CharacterInductionDimension
variable {x y : LF}
theorem ov_one_of_le {e : Ext x y} {M : LocalFieldModel x} {M' : LocalFieldModel y} (hl : M.pt.IsLocalExtension M'.pt) (hi : ∀ z, e.b (M.ι z) = M'.ι z) :
    ModelLiesOver e M M' 1 := ⟨hl.1, one_mem _, fun z => by simpa using hi z⟩
theorem lies_over_one_of_le {p p' : WeilDeligneTheory.Pt} (hl : p.IsLocalExtension p') : WeilDeligneTheory.Ov p p' 1 := ⟨hl.1, one_mem _, by simpa using hl.2.symm⟩
theorem chP_indP {p p' : WeilDeligneTheory.Pt} (hl : p.IsLocalExtension p') (φ : WeilDeligneTheory.Par p') :
    WeilDeligneTheory.chP p (AutomorphicRepresentationsGL.indP p p' 1 φ) = WeilDeligneTheory.induceCharacter p.W p'.W (WeilDeligneTheory.chP p' φ) := by
  rw [LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_induced (lies_over_one_of_le hl) φ]
  have hw : WeilDeligneTheory.WW p.k p'.P = p.W := by rw [← hl.2]
  rw [hw]
  funext g
  by_cases hg : g ∈ p.W
  · rw [WeilDeligneTheory.restrictConjCharacter_of_mem hg]; simp
  · rw [WeilDeligneTheory.restrictConjCharacter_of_not_mem hg]; exact (WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ hg).symm
theorem dim_indP {p p' : WeilDeligneTheory.Pt} (hl : p.IsLocalExtension p') (φ : WeilDeligneTheory.Par p') :
    parameterDim (AutomorphicRepresentationsGL.indP p p' 1 φ) = p'.W.relIndex p.W * parameterDim φ := by
  have := WeilDeligneTheory.dim_induceParameter WeilDeligneTheory.weil (lies_over_one_of_le hl) φ
  have hw : WeilDeligneTheory.WW p.k p'.P = p.W := by rw [← hl.2]
  rw [hw] at this
  exact this
theorem localFieldModel_ch_add (M : LocalFieldModel x) (t t' : x.W → ℂ) : M.ch (t + t') = M.ch t + M.ch t' := by
  funext g
  by_cases hg : g ∈ M.pt.W
  · simp [LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ hg]
  · simp [LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ hg]
end CharacterInductionDimension
open CharacterInductionDimension
theorem chi (h1 : ParameterInductionCompat) (h2 : WeilDeligneParameterBijection) (h3 : Flat) (h4 : EXc) : CHi := by
  intro x y e M M' hl hi m V
  have ov := ov_one_of_le hl hi
  have key : ∀ n (U : WD x n), WD.IsInd (fun _ : Unit => e) (fun _ => V) U ↔
      M.par U = AutomorphicRepresentationsGL.indP M.pt M'.pt 1 (M'.par V) := fun n U => by
    have := h1 x M Unit (fun _ => y) (fun _ => e) (fun _ => M') (fun _ => 1) (fun _ => ov) m n (fun _ => V) U
    simpa using this
  have dV := ((h3 y M').2 m).1 V
  refine ⟨?_, fun n U hU => ?_⟩
  · have hd : parameterDim (AutomorphicRepresentationsGL.indP M.pt M'.pt 1 (M'.par V)) = e.deg * m := by
      rw [dim_indP hl, dV.2.1, (h4 x y e M M' hl hi).2.1]
    obtain ⟨U, hU⟩ := (h2 x M _).2 _ hd
    exact ⟨U, (key _ U).2 hU⟩
  · rw [← ((h3 x M).2 n).1 U |>.2.2.1, (key n U).1 hU, chP_indP hl, dV.2.2.1]
theorem first_epsilon_factor_property_of_models (h0 : ModelNonempty) (h1 : CompatibleModelsExist) (h2 : CHi) (h3 : EXc) (K : EpsilonFactorProperties) (h5 : TateFactorsGL1) : EPe := by
  intro hR a ε hA hE
  have G : ∀ {x : LF} (M : LocalFieldModel x) (D : Ms x), WeilDeligneTheory.GoodPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) := fun M D => K.good _ M D.ψ D.cont D.ne
  have S : ∀ {x : LF} (M : LocalFieldModel x) (D : Ms x), (WeilDeligneTheory.sd M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ)).IsAddHaarMeasure :=
    fun M D => (WeilDeligneTheory.psi'.sd _ _ (G M D)).1
  refine ⟨fun x D n V => ?_, fun x D n m l V V' U hU => ?_, fun x y e D D' m n V V' U U' hψ hU hU' => ?_,
    fun x D σ τ χ V V' Φ hσ hτ hd hV hΦ => ?_⟩
  · obtain ⟨M⟩ := h0 x
    rw [hE x M D n V]
    exact (WeilDeligneTheory.E.isEps ClassFieldsTheory.deligne41).ne _ _ _ n _ (G M D) (S M D) (K.isCh x M n V)
  · obtain ⟨M⟩ := h0 x
    rw [hE x M D l U, hE x M D n V, hE x M D m V', hU, LocalFieldModel.e0, localFieldModel_ch_add]
    exact (WeilDeligneTheory.E.isEps ClassFieldsTheory.deligne41).add _ _ _ n m _ _ (G M D) (S M D) (K.isCh x M n V) (K.isCh x M m V')
  · obtain ⟨M, M', hl, hi, -, ht, -⟩ := h1 x y e
    have c1 := (h2 x y e M M' hl hi m V).2 n U hU
    have c2 := (h2 x y e M M' hl hi m V').2 n U' hU'
    rw [hE x M D n U, hE x M D n U', hE y M' D' m V, hE y M' D' m V', LocalFieldModel.e0, LocalFieldModel.e0, LocalFieldModel.e0, LocalFieldModel.e0, c1, c2]
    refine (WeilDeligneTheory.E.isEps ClassFieldsTheory.deligne41).ind _ _ _ _ _ _ m _ _ hl (G M D) (fun b => ?_) (S M D) (S M' D') (K.isCh y M' m V)
      (K.isCh y M' m V')
    show D'.ψ (M'.c b) = D.ψ (M.c _)
    rw [hψ, ht]
  · obtain ⟨M⟩ := h0 x
    have h := h5 hR x M D σ τ χ V V' Φ hσ hτ (fun w u hu => by
      rw [hd w, show a x w = u from Units.ext ((hA x M w).trans hu.symm)]) hV hΦ
    have e : (fun s => ε x D.ψ (V.tr * nrm s)) = fun s => M.e0 D.ψ (V.tr * nrm s) := funext fun s => by
      obtain ⟨U, hU⟩ := K.tws x 1 V s
      rw [← hU]; exact hE x M D 1 U
    rw [e]; exact h
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence.LocalPairPullback
open AutomorphicRepresentationsGL.Ld
variable {x : LF} {n m : ℕ}
section tr
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : AdelicSymplecticBasics.Pl K} {w : AdelicSymplecticBasics.Pl L}
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem pull_pull (c : AdelicSymplecticBasics.Fv K v ≃+* AdelicSymplecticBasics.Fv L w) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι w)) : pull c.symm (pull c ρ) = ρ := by
  obtain ⟨Y, π⟩ := ρ
  refine congrArg (AutomorphicComparison.Rp.mk Y) (MonoidHom.ext fun g => congrArg π (gm_gm g))
theorem psi_psi (c : AdelicSymplecticBasics.Fv K v ≃+* AdelicSymplecticBasics.Fv L w) (ψ : AddChar (AdelicSymplecticBasics.Fv L w) Circle) : pψ c.symm (pψ c ψ) = ψ := by
  ext a
  simp [pψ]
theorem le_one {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} {ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) v)} {ψ P Pd ε}
    (h : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : P.eval 0 = 1 ∧ Pd.eval 0 = 1 := by
  rcases h with ⟨-, a⟩ | ⟨-, a⟩ | ⟨e, a⟩
  · exact ⟨a.1.1, a.2.1.1⟩
  · exact ⟨a.1.1, a.2.1.1⟩
  · exact ⟨a.1.1, a.2.1.1⟩
end tr
section one
theorem det_ne {A : Mat 1} (h : A 0 0 ≠ 0) (S : Submodule ℂ (Fin 1 → ℂ)) : WeilDeligneTheory.detOn A S ≠ 0 := by
  have e : ∀ a : Fin 1 → ℂ, A.mulVecLin a = A 0 0 • a := fun a => by
    funext i
    rw [Subsingleton.elim i 0]
    simp [Matrix.mulVec, dotProduct]
  have st : ∀ a ∈ S, A.mulVecLin a ∈ S := fun a ha => by rw [e]; exact S.smul_mem _ ha
  have r : A.mulVecLin.restrict st = A 0 0 • LinearMap.id := LinearMap.ext fun a => Subtype.ext (e a)
  rw [WeilDeligneTheory.detOn, dif_pos st, r, LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_ne_zero _ h
theorem eq_zero_of_isNilpotent_mat_one {A : Mat 1} (h : IsNilpotent A) : A = 0 := by
  obtain ⟨k, hk⟩ := h
  have d : A.det ^ k = 0 := by rw [← Matrix.det_pow, hk, Matrix.det_zero]
  have : A 0 0 = 0 := (Matrix.det_fin_one A).symm.trans (IsNilpotent.eq_zero (⟨k, d⟩ : IsNilpotent A.det))
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, this]; rfl
theorem eps_one (pt : WeilDeligneTheory.Pt) (V : WeilDeligneTheory.WeilDeligneRep₂ pt.k pt.P ℂ 1) (h : V.N = 0) (ψ) (s : ℂ) :
    V.eps pt ψ s = WeilDeligneTheory.deligneEpsilon pt ψ (WeilDeligneTheory.sd pt ψ) (WeilDeligneTheory.ch V.ρ * WeilDeligneTheory.nrm pt.k pt.P s) := by
  have e : V.invN = V.inv := by
    rw [WeilDeligneTheory.WeilDeligneRep₂.invN, h, Matrix.mulVecLin_zero, LinearMap.ker_zero, inf_top_eq]
  obtain ⟨p, -, q, -⟩ := WeilDeligneTheory.weil.phi pt
  have u : (V.Fr) 0 0 ≠ 0 := by
    intro z
    have k := congrArg Matrix.det (map_mul V.ρ ⟨_, p⟩ (⟨_, p⟩ : pt.W)⁻¹)
    rw [mul_inv_cancel, map_one, Matrix.det_one, Matrix.det_mul, Matrix.det_fin_one (V.ρ ⟨_, p⟩)] at k
    rw [WeilDeligneTheory.WeilDeligneRep₂.Fr, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ p] at z
    rw [z] at k
    simp at k
  have q0 : ((pt.q : ℂ)) ≠ 0 := by
    have : pt.q ≠ 0 := by omega
    exact_mod_cast this
  have a : (-(pt.q : ℂ) ^ (-s) • V.Fr) 0 0 ≠ 0 := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.2 (by simp [Complex.cpow_eq_zero_iff, q0])) u
  rw [WeilDeligneTheory.WeilDeligneRep₂.eps, e, div_self (det_ne a _), mul_one]
end one
section gl
variable (M : LocalFieldModel x)
abbrev un (M : LocalFieldModel x) : M.pt.Kˣ →* x.Kˣ := Units.map M.c.toRingHom.toMonoidHom
theorem tw_eq {σ : Irr x 1} {χ} (h : σ.IsCentralCharacter χ) {χ' : M.pt.Kˣ →* ℂˣ}
    (e : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.twC (AutomorphicRepresentationsGL.triv _) (χ'.comp GeneralLinearGroup.det)) (pull M.c σ.rp)) (z) : χ' z = χ (un M z) := by
  have e2 : ∃ e : ℂ ≃ₗ[ℂ] σ.V, ∀ g (c : ℂ), e (((χ' (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • c) = σ.π (gm M.c g) (e c) := e
  obtain ⟨e, he⟩ := e2
  have k := he (GeneralLinearGroup.scalar (Fin 1) z) (1 : ℂ)
  have g : gm M.c (GeneralLinearGroup.scalar (Fin 1) z) = RamanujanSelberg.blockScalarDiagonal 1 (un M z) := Units.ext (Matrix.ext fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [RamanujanSelberg.blockScalarDiagonal, GeneralLinearGroup.scalar])
  have d : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) z) = z := Units.ext (by
    simp [GeneralLinearGroup.scalar])
  rw [map_smul, g, h, d] at k
  have y0 : e (1 : ℂ) ≠ 0 := fun y => one_ne_zero (e.injective (y.trans (map_zero e).symm))
  exact Units.ext (smul_left_injective ℂ y0 k)
theorem r_iso (R : RR) {pt : WeilDeligneTheory.Pt} {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) pt.v)} (h : ρ.Good) (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') :
    AutomorphicRepresentationsGL.rec' pt _ ρ = AutomorphicRepresentationsGL.rec' pt _ ρ' :=
  (R pt).iso _ _ (.refl _) ρ ρ' h (let ⟨e, he⟩ := e; ⟨e, fun g y => by
    have : AutomorphicRepresentationsGL.Lc.rx (.refl (Fin n)) g = g := Units.ext rfl
    rw [AutomorphicRepresentationsGL.Lc.reidx_pi, this]; exact he g y⟩)
theorem rc_eq (I : GenericInducedData) (R : RR) (σ : Irr x 1) : ∃ χ' : M.pt.Kˣ →* ℂˣ, (∀ χ, σ.IsCentralCharacter χ → ∀ z, χ' z = χ (un M z)) ∧
    M.rc σ = WeilDeligneTheory.parameterOfQuasicharacter M.pt χ' := by
  have g := M.tp.good (I.good x 1 σ)
  obtain ⟨χ', a, e⟩ := AutomorphicRepresentationsGL.Ld.exists_iso_character_twist_of_gl_one g
  refine ⟨χ', fun χ h => tw_eq M h e, ?_⟩
  exact (r_iso R g (AutomorphicRepresentationsGL.Lc.RIso.symm e)).trans ((R M.pt).gl1 χ' a)
end gl
end LocalCorrespondence.LocalPairPullback
namespace LocalCorrespondence
open LocalPairPullback AutomorphicRepresentationsGL.Ld
theorem pair (I : GenericInducedData) (K : EpsilonFactorProperties) : PairStatementForModels := by
  intro R x M ψ n m σ τ hc h1 hn hm gs gt
  have gp := K.good x M ψ hc h1
  have g1 := M.tp.good (I.good x n σ)
  have g2 := M.tp.good (I.good x m τ)
  have e1 := (I.genM x M n σ _ gp).1 gs
  have e2 := (I.genM x M m τ _ gp).1 gt
  obtain ⟨P, Pd, ε, h⟩ := LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds M.pt n m _ _ _ hn hm g1 g2 gp e1 e2
  have r := (R M.pt).pair n m _ _ _ P Pd ε hn hm g1 g2 gp e1 e2 h
  have l := M.tp.symm.le h
  rw [pull_pull, pull_pull, psi_psi] at l
  refine ⟨P, Pd, ε, l, (le_one h).1, (le_one h).2, fun s => ?_⟩
  obtain ⟨a, b, c⟩ := r s
  rw [M.tp.q] at a b
  exact ⟨a, b, c⟩
theorem gl1 (I : GenericInducedData) (K : EpsilonFactorProperties) (h1 : PairStatementForModels) (h2 : JPt) (h3 : JPa) (h4 : Flat) (h5 : ParameterLFactorCompat) (h6 : WeilDeligneParameterDual) : TateFactorsGL1 := by
  intro R x M D σ τ χ V V' Φ cs ct hd hv hΦ
  obtain ⟨χ', e, hs⟩ := rc_eq M I R σ
  obtain ⟨χ1, e1, ht⟩ := rc_eq M I R τ
  have c1 : χ1 = 1 := MonoidHom.ext fun z => e1 1 ct z
  have hN : V.N = 0 := eq_zero_of_isNilpotent_mat_one V.nil
  have gp := K.good x M D.ψ D.cont D.ne
  have hp : M.par V = M.rc σ := by
    rw [hs, WeilDeligneTheory.parameterOfQuasicharacter]
    refine (WeilDeligneTheory.P.par_N0 (M.fl V) hN).trans (congrArg _ ?_)
    refine congrArg (WeilDeligneTheory.subgroupExtendByZero₃ (A := ℂ) (H := M.pt.W)) (funext fun w => ?_)
    have k := hd (M.θ.symm w) (un M (WeilDeligneTheory.weilReciprocityMap M.pt w)) (by rw [MulEquiv.apply_symm_apply]; rfl)
    rw [e χ cs, ← k]
    rw [Matrix.det_fin_one, Matrix.trace_fin_one]; rfl
  have ten : tenP (M.rc σ) (M.rc τ) = M.par V := by
    have g := M.tp.good (I.good x 1 σ)
    rw [ht, c1, hp, ← (R M.pt).tw _ _ 1 g continuous_const]
    refine Eq.symm (r_iso R g ?_)
    exact ⟨LinearEquiv.refl ℂ _, fun g y => by simp [AutomorphicRepresentationsGL.twC]⟩
  obtain ⟨P, Pd, ε, h, -, -, E⟩ := h1 R x M D.ψ 1 1 σ τ D.cont D.ne one_pos one_pos (I.gen1 x σ) (I.gen1 x τ)
  have L := (h2 x D 1 1 σ τ _ _ _).2 (h3 x D.ψ 1 1 σ τ P Pd ε D.cont D.ne one_pos (I.gen1 x σ) (I.gen1 x τ) h)
  simp only [ten] at E
  have a1 : AutomorphicRepresentationsGL.evq x.v P = V.WeilDeligneLFactorInv Φ := funext fun s => by rw [(E s).1, h5 x M 1 V Φ s hΦ]
  have a2 : AutomorphicRepresentationsGL.evq x.v Pd = V'.WeilDeligneLFactorInv Φ := funext fun s => by
    rw [(E s).2.1, ← (h6 x M 1 V V').1 hv, h5 x M 1 V' Φ s hΦ]
  have a3 : ε = fun s => M.e0 D.ψ (V.tr * nrm s) := funext fun s => by
    rw [(E s).2.2, (WeilDeligneTheory.mainEps ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 ClassFieldsTheory.deligne511).2.2 M.pt 1 (M.fl V) _ s gp, eps_one _ _ hN, LocalFieldModel.e0, K.chn,
      (((h4 x M).2 1).1 V).2.2.2]
  rw [a1, a2, a3] at L
  exact L
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace EpsilonFactorRankOne
variable {x y : LF} {n : ℕ}

theorem ch_apply_theta (M : LocalFieldModel x) (t : x.W → ℂ) (w : x.W) : M.ch t (M.θ w) = t w := by
  simp [LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero₃]

theorem mul_nrm_zero₂ (t : x.W → ℂ) : t * nrm 0 = t := by
  funext w
  simp [nrm]

theorem e0_trace_ne_zero (K : EpsilonFactorProperties) (M : LocalFieldModel x) (D : Ms x) (V : WD x n) : M.e0 D.ψ V.tr ≠ 0 := by
  have G0 := K.good x M D.ψ D.cont D.ne
  exact (LocalLanglandsCorrespondence.tr.isEps).ne _ _ _ n _ G0 (WeilDeligneTheory.psi'.sd _ _ G0).1 (K.isCh x M n V)

def chi (M : LocalFieldModel x) (χ : M.pt.Kˣ →* ℂˣ) : x.Kˣ →* ℂˣ := χ.comp (Units.map (M.c.symm : x.K →* M.pt.K))

theorem chi_cont (M : LocalFieldModel x) (χ : M.pt.Kˣ →* ℂˣ) (h : Continuous χ) : Continuous (chi M χ) :=
  h.comp (Continuous.units_map _ M.tp.symm.cont)

theorem det_eq (M : LocalFieldModel x) (V : WD x 1) (χ : M.pt.Kˣ →* ℂˣ) (h : M.ch V.tr = WeilDeligneTheory.chQ M.pt χ) (w : x.W) (u : x.Kˣ)
    (hu : (u : x.K) = M.c (WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w))) : (V.ρ w).det = (chi M χ u : ℂˣ) := by
  have e : Units.map (M.c.symm : x.K →* M.pt.K) u = WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w) := by
    apply Units.ext
    change M.c.symm (u : x.K) = _
    rw [hu]
    exact M.c.symm_apply_apply _
  have h1 : V.tr w = (χ (WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w)) : ℂ) := by
    rw [← ch_apply_theta M V.tr w, h]
    simp [WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃]
  rw [chi, MonoidHom.comp_apply, e, ← h1, Matrix.det_fin_one, WD.tr, Matrix.trace_fin_one]

def trivialWeilDeligneRep (x : LF) (m : ℕ) : WD x m where
  ρ := 1
  N := 0
  smooth := by simp
  nil := IsNilpotent.zero
  rel w := by simp
  ss w := by
    have : ((1 : x.W →* Mat m) w).mulVecLin = LinearMap.id := by
      ext1
      simp
    rw [this]
    exact Module.End.isSemisimple_id

theorem trivialWeilDeligneRep_tr (x : LF) (m : ℕ) : (trivialWeilDeligneRep x m).tr = fun _ => (m : ℂ) := by
  funext w
  simp [trivialWeilDeligneRep, WD.tr]

theorem trivialWeilDeligneRep_isInd (e : Ext x y) (he : e.deg = 1) (m : ℕ) :
    WD.IsInd (fun _ : Unit => e) (fun _ => trivialWeilDeligneRep y m) (trivialWeilDeligneRep x m) := by
  refine ⟨by simp [he], fun _ => 1, ?_, fun _ => ⟨by simp [trivialWeilDeligneRep], fun w' w _ => by simp [trivialWeilDeligneRep]⟩⟩
  refine top_le_iff.1 (le_iSup₂_of_le () 1 ?_)
  simp [trivialWeilDeligneRep]

theorem eps_pow {ε : EpsilonFactorFunction} {a : ArtinMapFamily} (hE : IsEps a ε) (D : Ms x) (m : ℕ) :
    ε x D.ψ (trivialWeilDeligneRep x m).tr = ε x D.ψ (trivialWeilDeligneRep x 1).tr ^ m := by
  induction m with
  | zero =>
    have h := hE.add x D 0 0 0 (trivialWeilDeligneRep x 0) (trivialWeilDeligneRep x 0) (trivialWeilDeligneRep x 0) (by
      funext w
      simp [trivialWeilDeligneRep_tr])
    have h0 := hE.ne x D 0 (trivialWeilDeligneRep x 0)
    rw [pow_zero]
    exact mul_left_cancel₀ h0 (by rw [mul_one]; exact h.symm)
  | succ m ih =>
    have h := hE.add x D m 1 (m + 1) (trivialWeilDeligneRep x m) (trivialWeilDeligneRep x 1) (trivialWeilDeligneRep x (m + 1)) (by
      funext w
      simp [trivialWeilDeligneRep_tr])
    rw [h, ih, pow_succ]

theorem tr_gen {A B : Type} [Field A] [Field B] [Algebra A B] (h : Module.finrank A B = 1) (a : A) :
    Algebra.trace A B (algebraMap A B a) = a := by
  have _ : Module.Finite A B := Module.finite_of_finrank_pos (by omega)
  have := Algebra.trace_algebraMap (R := A) (S := B) a
  rwa [h, one_smul] at this

theorem tr_self (e : Ext x y) (he : e.deg = 1) (a : x.K) : e.tr (e.f a) = a :=
  @tr_gen x.K y.K _ _ e.f.toAlgebra he a

theorem ch_trivialWeilDeligneRep (M : LocalFieldModel x) : M.ch (trivialWeilDeligneRep x 1).tr = WeilDeligneTheory.triv M.pt.W := by
  funext g
  simp [LocalFieldModel.ch, WeilDeligneTheory.triv, WeilDeligneTheory.subgroupExtendByZero₃, trivialWeilDeligneRep_tr]

theorem eps_one (h1 : EpsilonRankOneCompat) (hR : RR) {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hE : IsEps a ε) (hA : ∀ x (M : LocalFieldModel x), ArtinMapAgrees a M)
    (h2 : PremodelUnderIsomorphism) (h3 : WeilGroupIso) (h4 : PremodelExistence) (e : Ext x y) (he : e.deg = 1) (D : Ms x) (D' : Ms y)
    (hψ : ∀ b, D'.ψ b = D.ψ (e.tr b)) : ε x D.ψ (trivialWeilDeligneRep x 1).tr = ε y D'.ψ (trivialWeilDeligneRep y 1).tr := by
  obtain ⟨pt, c', tp⟩ := h4.2 y
  obtain ⟨ι', p'⟩ := h4.1 y pt c' tp
  obtain ⟨c, hc, p⟩ := h2 x y e pt c' ι' he p'
  rw [h1 hR a ε hE x (p.toModel₂ h3) (hA _ _) D (trivialWeilDeligneRep x 1), h1 hR a ε hE y (p'.toModel₂ h3) (hA _ _) D' (trivialWeilDeligneRep y 1),
    LocalFieldModel.e0, LocalFieldModel.e0, ch_trivialWeilDeligneRep, ch_trivialWeilDeligneRep]
  have hp : AutomorphicRepresentationsGL.Ld.pψ c D.ψ = AutomorphicRepresentationsGL.Ld.pψ c' D'.ψ := DFunLike.ext _ _ fun b => by
    change D.ψ (c b) = D'.ψ (c' b)
    rw [hψ, ← hc, tr_self e he]
  change WeilDeligneTheory.deligneEpsilon pt (AutomorphicRepresentationsGL.Ld.pψ c D.ψ) (WeilDeligneTheory.sd pt (AutomorphicRepresentationsGL.Ld.pψ c D.ψ)) _ =
    WeilDeligneTheory.deligneEpsilon pt (AutomorphicRepresentationsGL.Ld.pψ c' D'.ψ) (WeilDeligneTheory.sd pt (AutomorphicRepresentationsGL.Ld.pψ c' D'.ψ)) _
  rw [hp]
  rfl

end EpsilonFactorRankOne

theorem epsilonRankOne_of (I : GenericInducedData) (K : EpsilonFactorProperties) (h1 : TateFactorsGL1) (h2 : JPt) (h3 : FEu) (h5 : ParameterLFactorCompat) : EpsilonRankOneCompat := by
  intro hR a ε hE x M hA D V
  have hch := K.isCh x M 1 V
  obtain ⟨χ', hc', hχ'⟩ := ((WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).ch1 M.pt _).1 hch
  obtain ⟨σ, hσ⟩ := I.one x (EpsilonFactorRankOne.chi M χ') (EpsilonFactorRankOne.chi_cont M χ' hc')
  obtain ⟨τ, hτ⟩ := I.one x 1 continuous_const
  obtain ⟨V', hV'⟩ := K.dual x 1 V
  obtain ⟨Φ, hΦ⟩ := K.phi x
  have hdet := EpsilonFactorRankOne.det_eq M V χ' hχ'
  have L1 := hE.one x D σ τ (EpsilonFactorRankOne.chi M χ') V V' Φ hσ hτ
    (fun w => hdet w _ (by rw [hA w])) hV' hΦ
  have L2 := h1 hR x M D σ τ (EpsilonFactorRankOne.chi M χ') V V' Φ hσ hτ hdet hV' hΦ
  obtain ⟨Q, q0, hQ⟩ := K.linM x M (M.par V)
  obtain ⟨Qd, qd0, hQd⟩ := K.linM x M (M.par V')
  have e1 : V.WeilDeligneLFactorInv Φ = AutomorphicRepresentationsGL.evq x.v Q := funext fun s => by rw [hQ, h5 x M 1 V Φ s hΦ]
  have e2 : V'.WeilDeligneLFactorInv Φ = AutomorphicRepresentationsGL.evq x.v Qd := funext fun s => by rw [hQd, h5 x M 1 V' Φ s hΦ]
  rw [e1, e2] at L1 L2
  have ne1 : ∀ s, ε x D.ψ (V.tr * nrm s) ≠ 0 := fun s => by
    obtain ⟨U, hU⟩ := K.tws x 1 V s
    rw [← hU]
    exact hE.ne x D 1 U
  have ne2 : ∀ s, M.e0 D.ψ (V.tr * nrm s) ≠ 0 := fun s => by
    obtain ⟨U, hU⟩ := K.tws x 1 V s
    rw [← hU]
    exact EpsilonFactorRankOne.e0_trace_ne_zero K M D U
  have := (h3 x D.ψ 1 1 σ τ Q Qd Q Qd _ _ one_pos le_rfl ((h2 x D 1 1 σ τ _ _ _).1 L1)
    ((h2 x D 1 1 σ τ _ _ _).1 L2) q0 qd0 q0 qd0 ne1 ne2).2.2
  have h0 := congrFun this 0
  simpa only [EpsilonFactorRankOne.mul_nrm_zero₂] using h0
theorem einv (h1 : EpsilonRankOneCompat) (h2 : PremodelUnderIsomorphism) (h3 : WeilGroupIso) (h4 : PremodelExistence) : EpsilonExtensionInvariance := by
  intro hR a ε hE hA x y e D D' m n V U he hψ hI
  have hn : n = m := by
    have := hI.1
    simpa [he] using this
  subst hn
  have h := hE.ind x y e D D' n n V (EpsilonFactorRankOne.trivialWeilDeligneRep y n) U (EpsilonFactorRankOne.trivialWeilDeligneRep x n) hψ hI (EpsilonFactorRankOne.trivialWeilDeligneRep_isInd e he n)
  have h0 := EpsilonFactorRankOne.eps_one h1 hR hE hA h2 h3 h4 e he D D' hψ
  rw [EpsilonFactorRankOne.eps_pow hE D' n, EpsilonFactorRankOne.eps_pow hE D n, h0, mul_comm] at h
  exact mul_left_cancel₀ (pow_ne_zero n (hE.ne y D' 1 (EpsilonFactorRankOne.trivialWeilDeligneRep y 1))) h

theorem second_epsilon_factor_property_of_invariance (K : EpsilonFactorProperties) (h1 : EpsilonAgreementAtRefl) (h2 : EpsilonExtensionInvariance) (h3 : PointAboveIsExtension) (h4 : EXc) (h5 : CHi) (h6 : MsE) (h7 : WeilGroupIso) : EPu := by
  intro hR a ε hE hA x M D n V
  have hle : M.pt.IsLocalExtension M.pt := ⟨le_rfl, rfl⟩
  have hid : M.pt.IsExt M.pt (RingHom.id _) :=
    ⟨continuous_id, fun a b h => by rw [Subtype.ext h]; rfl⟩
  obtain ⟨e, p⟩ := h3 x M.pt M.c M.ι M.pt M.pre hle
  set M' := p.toModel₂ h7 with hM'
  have hb : ∀ z, e.b (M.ι z) = M'.ι z := fun _ => rfl
  obtain ⟨-, hdeg, htr, -⟩ := h4 x _ e M M' hle hb
  have he : e.deg = 1 := by
    rw [hdeg]
    exact Subgroup.relIndex_self _
  have G0 := K.good x M D.ψ D.cont D.ne
  obtain ⟨D', hD'⟩ := (h6 (lf M.pt.v)).2 (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) G0.1 G0.2
  obtain ⟨V', hc, -⟩ := K.existsRepOfCharacter _ M' n (M.ch V.tr) (K.isCh x M n V)
  obtain ⟨⟨U, hU⟩, hch⟩ := h5 x _ e M M' hle hb n V'
  have hUc := hch _ U hU
  rw [hc] at hUc
  have hUc' : M.ch U.tr = M.ch V.tr := hUc.trans (LocalLanglandsCorrespondence.tr.inducedChar_eq_self_of_isChar hle rfl (K.isCh x M n V))
  have hUV : U.tr = V.tr := funext fun w => by
    rw [← EpsilonFactorRankOne.ch_apply_theta M U.tr w, hUc', EpsilonFactorRankOne.ch_apply_theta]
  have hψ : ∀ b, D'.ψ b = D.ψ (e.tr b) := fun b => by
    have t : M.pt.tr M.pt b = b := LocalLanglandsCorrespondence.tr.tr_e hle rfl hid b
    have e1 : e.tr b = M.c b := by
      have := htr b
      change e.tr b = M.c (M.pt.tr M.pt b) at this
      rwa [t] at this
    rw [hD', e1]
    rfl
  have hI := h2 hR a ε hE hA x _ e D D' n _ V' U he hψ hU
  rw [hUV] at hI
  rw [hI, h1 hR a ε hE hA h7 M.pt _ p D' n V', LocalFieldModel.e0, LocalFieldModel.e0, hc]
  have hp : AutomorphicRepresentationsGL.Ld.pψ M'.c D'.ψ = AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ := hD'
  rw [hp]
  rfl
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace LocalLanglandsTwistDual
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Ld
open WeilDeligneTheory hiding shift
variable {x : LF} {n m : ℕ}
abbrev cu (M : LocalFieldModel x) : M.pt.Kˣ →* x.Kˣ := Units.map M.c.toRingHom.toMonoidHom
theorem continuous_cu₂ (M : LocalFieldModel x) : Continuous (cu M) := Continuous.units_map _ M.tp.cont
theorem good_p (I : GenericInducedData) (M : LocalFieldModel x) (σ : Irr x n) : (pull M.c σ.rp).Good := M.tp.good (I.good x n σ)
theorem r_iso {pt : Pt} {r : RecFun pt} (R : IsRec pt r) {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ ρ' : Rp (GLv ι pt.v)} (h : ρ.Good) (e : IsIsomorphicRep ρ ρ') : r ι ρ = r ι ρ' :=
  R.iso ι ι (.refl _) ρ ρ' h (let ⟨e, he⟩ := e; ⟨e, fun g y =>
    (congrArg e (congrArg (fun k => ρ.π k y) (Units.ext rfl : _ = g))).trans (he g y)⟩)
theorem apply_reidx_of_good {pt : Pt} {r : RecFun pt} (R : IsRec pt r) {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) {ρ : Rp (GLv ι pt.v)} (h : ρ.Good) : r ι' (reidx e ρ) = r ι ρ :=
  (R.iso ι ι' e ρ _ h ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩).symm
theorem rep_iso_symm {H : Type} [Group H] {ρ ρ' : Rp H} (h : IsIsomorphicRep ρ ρ') : IsIsomorphicRep ρ' ρ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun g y => e.injective (by simp [he])⟩
theorem pull_reidx₂ {pt : Pt} {y : LF} {c : pt.K ≃+* y.K} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) (ρ : Rp (GLv ι y.v)) : pull c (reidx e ρ) = reidx e (pull c ρ) := rfl
theorem iso_pull (I : GenericInducedData) (hR : RR) (M : LocalFieldModel x) (σ τ : Irr x n) : σ.Iso τ ↔ M.rc σ = M.rc τ :=
  (I.isoM x M n σ τ).trans ⟨fun h => r_iso (hR M.pt) (good_p I M σ) h,
    fun h => (hR M.pt).inj _ _ _ (good_p I M σ) (good_p I M τ) h⟩
theorem cc_pull (M : LocalFieldModel x) {ρ : Rp (GLv (Fin n) x.v)} {ω : x.Kˣ →* ℂˣ} (h : IsLocalCentralCharacter ρ ω) :
    IsLocalCentralCharacter (pull M.c ρ) (ω.comp (cu M)) := fun z => by
  show ρ.π (gm M.c _) = _
  rw [gm_sc]
  exact h _
theorem tw_pull (M : LocalFieldModel x) {ρ ρ' : Rp (GLv (Fin n) x.v)} {χ : x.Kˣ →* ℂˣ}
    (h : IsIsomorphicRep (twC ρ (χ.comp GeneralLinearGroup.det)) ρ') :
    IsIsomorphicRep (twC (pull M.c ρ) ((χ.comp (cu M)).comp GeneralLinearGroup.det)) (pull M.c ρ') := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun g y => ?_⟩
  have k := he (gm M.c g) y
  have d : GeneralLinearGroup.det (gm M.c g) = cu M (GeneralLinearGroup.det g) := Units.ext (gm_det g)
  refine Eq.trans ?_ k
  show e ((χ (cu M (GeneralLinearGroup.det g)) : ℂ) • ρ.π (gm M.c g) y) = e ((χ (GeneralLinearGroup.det (gm M.c g)) : ℂ) • ρ.π (gm M.c g) y)
  rw [d]
theorem dual_pull (M : LocalFieldModel x) {ρ ρ' : Rp (GLv (Fin n) x.v)} (h : AutomorphicRepresentationsGL.IsDual ρ ρ') :
    AutomorphicRepresentationsGL.IsDual (pull M.c ρ) (pull M.c ρ') := by
  obtain ⟨B, b, k⟩ := h
  exact ⟨B, b, fun g => k (gm M.c g)⟩
end LocalLanglandsTwistDual
open LocalLanglandsTwistDual
theorem first_local_langlands_property_of_parameters (I : GenericInducedData) (h1 : WeilDeligneParameterBijection) (h2 : Flat) (h3 : ParameterTwistCompat) (h4 : WeilDeligneParameterDual) (h5 : PSp) : LLa := by
  intro hR a r x M hA hr
  have R := hR M.pt
  refine ⟨fun n σ τ => ?_, fun n V => ?_, fun n σ ω hω w => ?_, fun n σ τ χ hχ hτ => ?_, fun n σ τ hd => ?_, fun n σ hn => ?_⟩
  · rw [iso_pull I hR M, (h1 x M n).1, hr, hr]
  · obtain ⟨ρ, g, e⟩ := R.surj (Fin n) (M.par V) (by simpa using ((h2 x M).2 n).1 V |>.2.1)
    obtain ⟨σ, rfl⟩ := I.exM x M n ρ g
    exact ⟨σ, ((h1 x M n).1 _ _).2 ((hr n σ).trans e)⟩
  · have := R.cc (Fin n) _ _ n (M.fl (r x n σ)).ρ (good_p I M σ) (cc_pull M ((I.cc x n σ ω).1 hω)) (M.fl (r x n σ)).smooth
      (by rw [(((h2 x M).2 n).1 (r x n σ)).2.2.2, ← (((h2 x M).2 n).1 (r x n σ)).2.2.1, hr]) (M.θ w)
    have e : a x w = LocalLanglandsTwistDual.cu M (WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w)) := Units.ext (hA w)
    have k : (M.fl (r x n σ)).ρ (M.θ w) = (r x n σ).ρ w := by simp [LocalFieldModel.fl]
    rw [e, ← k]
    exact this
  · have cχ : Continuous (χ.comp (cu M)) := hχ.comp (continuous_cu₂ M)
    have t := R.tw (Fin n) _ _ (good_p I M σ) cχ
    obtain ⟨X, hN, hX⟩ := (h3 x M n (r x n σ) (r x n τ) _ cχ).2 (by
      rw [hr, hr]
      exact (r_iso R (good_p I M τ) (rep_iso_symm (tw_pull M ((I.tw x n σ τ χ).1 hτ)))).trans t)
    refine ⟨X, hN, fun w => ?_⟩
    have e : a x w = LocalLanglandsTwistDual.cu M (WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w)) := Units.ext (hA w)
    rw [e]
    exact hX w
  · exact ((h4 x M n _ _).2 (by
      rw [hr, hr]
      exact R.dual _ _ _ (good_p I M σ) (good_p I M τ) (dual_pull M ((I.dual x n σ τ).1 hd))))
  · rw [I.scM x M n σ, (h5 x M).1 n, hr]
    exact R.sc (Fin n) _ ⟨⟨0, hn⟩⟩ (good_p I M σ)
theorem second_local_langlands_property_of_parameters (I : GenericInducedData) (K : EpsilonFactorProperties) (h1 : PairStatementForModels) (h2 : JPt) (h3 : JPa) (h4 : ParameterTensorCompat) (h5 : WeilDeligneParameterDual) (h6 : ParameterLFactorCompat) (h7 : PSp)
    (h8 : PSum) (h9 : QuotientToBlocks) : LLb := by
  intro hR ε r x M hE hr
  have R := hR M.pt
  refine ⟨fun D n m σ τ U U' Φ hm gσ gτ ht hd hΦ => ?_, fun m n k σ τ hm sc q => ?_, fun n k d σ t τ ha he q => ?_⟩
  · by_cases hmn : m ≤ n
    · obtain ⟨P, Pd, e, hl, -, -, hs⟩ := h1 hR x M D.ψ n m σ τ D.cont D.ne (by omega) hm gσ gτ
      have L := (h2 x D n m σ τ _ _ _).2 (h3 x D.ψ n m σ τ _ _ e D.cont D.ne hm gσ gτ hl)
      have pu : M.par U = tenP (M.rc σ) (M.rc τ) := by
        rw [← hr, ← hr]; exact (h4 x M n m _ _ _ _).1 ht
      have pu' : M.par U' = dualP (tenP (M.rc σ) (M.rc τ)) := by
        rw [← pu]; exact (h5 x M _ _ _).1 hd
      have a : AutomorphicRepresentationsGL.evq x.v P = U.WeilDeligneLFactorInv Φ := funext fun s => by rw [(hs s).1, h6 x M _ U Φ s hΦ, pu]
      have b : AutomorphicRepresentationsGL.evq x.v Pd = U'.WeilDeligneLFactorInv Φ := funext fun s => by rw [(hs s).2.1, h6 x M _ U' Φ s hΦ, pu']
      have c : e = U.eps ε Φ D.ψ := funext fun s => by rw [(hs s).2.2, K.eps x M ε D _ U Φ s hE hΦ, pu]
      rwa [a, b, c] at L
    · exact fun ω _ => ⟨fun h => absurd h.le hmn, fun k h h' => absurd (h ▸ h' ▸ le_rfl) hmn⟩
  · obtain ⟨a, t, e⟩ := ((hR M.pt).sc (Fin m) _ ⟨⟨0, hm⟩⟩ (LocalLanglandsTwistDual.good_p I M σ)).1 ((I.scM x M m σ).1 sc)
    obtain ⟨b, hmo, hsu, f, hq⟩ := h9 x n (k + 1) (fun _ => m) (fun _ => σ) _ τ (fun _ => hm) q
    have hz : (fun i : Fin (k + 1) => ((i : ℕ) : ℂ) - (k : ℂ) / 2) = fun i => -AutomorphicRepresentationsGL.rhoB (k + 1) i := funext fun i => by
      simp only [AutomorphicRepresentationsGL.rhoB]; push_cast; ring
    have hq' := M.tp.quo (by rw [hz] at hq; exact hq)
    have hp := R.seg n ⟨k + 1, b, hmo, hsu⟩ _ a t _ (hsu 0).choose.pos (fun i => ⟨M.tp.good (AutomorphicRepresentationsGL.Lc.good_reidx _ (I.good x m σ)), by
      rw [LocalLanglandsTwistDual.pull_reidx₂]; exact (LocalLanglandsTwistDual.apply_reidx_of_good R _ (LocalLanglandsTwistDual.good_p I M σ)).trans e⟩) (LocalLanglandsTwistDual.good_p I M τ) hq'
    exact ((h7 x M).2.1 m n k (r x m σ) (r x n τ) a t (by rw [hr]; exact e)).2 (by rw [hr]; exact hp)
  · have dpos : ∀ i, 0 < d i := fun i => by
      obtain ⟨⟨m, k, V, hV, hS⟩, -⟩ := he i
      have := hV.1
      rw [hS.1]; positivity
    choose a ha' using fun i => ((h7 x M).2.2 _ _ _).1 (he i)
    obtain ⟨b, hmo, hsu, f, hq⟩ := h9 x n k d σ 0 τ dpos q
    have hp := R.lang n ⟨k, b, hmo, hsu⟩ _ (fun i => (a i, t i)) _ (fun i => ⟨M.tp.good (AutomorphicRepresentationsGL.Lc.good_reidx _ (I.good x _ (σ i))), by
      rw [LocalLanglandsTwistDual.pull_reidx₂]; exact (LocalLanglandsTwistDual.apply_reidx_of_good R _ (LocalLanglandsTwistDual.good_p I M (σ i))).trans ((hr _ _).symm.trans (ha' i))⟩)
      (fun i j e => AutomorphicRepresentationsGL.Lc.noPrec (a := fun i => (a i, t i)) ha i j e) (LocalLanglandsTwistDual.good_p I M τ) (M.tp.quo hq)
    have z : (0 : Fin k → ℂ) = fun i => (((fun _ => 0 : Fin k → ℝ) i : ℝ) : ℂ) := by ext; simp
    rw [z]
    refine (h8 x M (Fin k) d (fun i => r x _ (σ i)) _ n (r x n τ)).2 ?_
    rw [hr]
    exact hp.trans (Finset.sum_congr rfl fun i _ => by rw [shift_zero, ha'])
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace LocalCorrespondence
namespace LocalInductionRestriction
variable {x y : LF} {n : ℕ}

theorem norm_map_comm_of_extension (e : Ext x y) {pt pt' : WeilDeligneTheory.Pt} {c : pt.K ≃+* x.K} {c' : pt'.K ≃+* y.K}
    (h : pt.IsLocalExtension pt') {f : pt.K →+* pt'.K} (hf : pt.IsExt pt' f) (H : ∀ a, e.f (c a) = c' (f a)) (b : pt'.K) :
    e.nm (c' b) = c (pt.nm pt' b) := by
  rw [WeilDeligneTheory.F.localNorm_eq₂ h.1 ((WeilDeligneTheory.F.isExt_iff h.1).1 hf), Ext.nm]
  let _ := f.toAlgebra
  let _ := e.f.toAlgebra
  rw [Algebra.norm_eq_of_equiv_equiv c c' (RingHom.ext H), c.apply_symm_apply]

theorem ind_of_res (e : Ext x y) (hd : e.deg = 1) {V : WD x n} {U : WD y n} (h : WD.IsRes e V U) :
    WD.IsInd (fun _ : Unit => e) (fun _ => U) V := by
  obtain ⟨X, h1, h2⟩ := h
  have hl : X⁻¹.val * X.val = 1 := by simp
  have hr : X.val * X⁻¹.val = 1 := by simp
  refine ⟨by simp [hd], fun _ => X⁻¹.val, ?_, fun _ => ⟨?_, fun w' w hw => ?_⟩⟩
  · refine top_le_iff.1 (le_iSup₂_of_le () 1 fun b _ => ?_)
    refine ⟨X.val *ᵥ b, ?_⟩
    simp [Matrix.mulVec_mulVec]
  · calc V.N * X⁻¹.val = X⁻¹.val * (X.val * V.N) * X⁻¹.val := by
          rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
      _ = X⁻¹.val * U.N := by rw [← h1, Matrix.mul_assoc, Matrix.mul_assoc, hr, Matrix.mul_one]
  · calc V.ρ w * X⁻¹.val = X⁻¹.val * (X.val * V.ρ w) * X⁻¹.val := by
          rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
      _ = X⁻¹.val * U.ρ w' := by rw [← h2 w' w hw, Matrix.mul_assoc, Matrix.mul_assoc, hr, Matrix.mul_one]
end LocalInductionRestriction

theorem natural (R : RR) (hM : MOD) (h0 : ModelNonempty) (h1 : CompatibleModelsExist) (h2 : EXc) (h3 : EpsilonExtensionInvariance) (h4 : ParameterRestrictionCompat) (h5 : PremodelUnderIsomorphism) (h6 : WeilGroupIso)
    (h7 : Indep) (I : GenericInducedData) : ∀ a ε r, IsLocalLanglandsData a ε r → Natural a ε r := by
  intro a ε r h x y e
  have A : ∀ x (M : LocalFieldModel x), ArtinMapAgrees a M := fun x M => (hM a ε r h x M).1
  refine ⟨fun w' w hw => ?_, fun hd => ⟨fun D D' n V U hψ hr => ?_, fun n σ τ j hj => ?_⟩⟩
  · obtain ⟨M, M', hl, hb, -, -, hI⟩ := h1 x y e
    have hc := (h2 x y e M M' hl hb).1
    obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext _ _ hl
    rw [A x M w, A y M' w', LocalInductionRestriction.norm_map_comm_of_extension e hl hf (hc f hf),
      (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).norm M.pt M'.pt hl (M.θ w) (M'.θ w') ((hI w' w).1 hw)]
  · have hs := ExtensionDecompositionGroup.surj1 e.f hd
    refine h3 R a ε h.2.1 A x y e D D' n n U V hd (fun b => ?_) (LocalInductionRestriction.ind_of_res e hd hr)
    obtain ⟨u, rfl⟩ := hs b
    rw [EpsilonFactorRankOne.tr_self e hd, hψ]
  · exact isRes_reciprocity_of_equivariant hM R h0 h4 h5 h6 h7 I h x y e hd n σ τ j hj
end LocalCorrespondence
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF
open scoped NNReal
noncomputable section
namespace LocalCorrespondence
namespace LocalFunctionalEquation
open SymplecticTransfer AdelicSymplecticBasics
variable {x : LF} {m n : ℕ}
theorem KO_eq_integralGL (x : LF) (m : ℕ) : RamanujanSelberg.KO x.v m = IntegralGLSubgroup x.v (Fin m) := by
  ext g
  rw [mem_integralGLSubgroup]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨fun i j => (mem_int_iff _).1 (h.val i j).2, fun i j => ?_⟩
    rw [← map_inv]
    exact (mem_int_iff _).1 ((h⁻¹).val i j).2
  · rintro ⟨a, b⟩
    let A : Matrix (Fin m) (Fin m) (x.v.adicCompletionIntegers x.F) :=
      of fun i j => ⟨g.val i j, (mem_int_iff _).2 (a i j)⟩
    let B : Matrix (Fin m) (Fin m) (x.v.adicCompletionIntegers x.F) :=
      of fun i j => ⟨(g⁻¹).val i j, (mem_int_iff _).2 (b i j)⟩
    have hA : A.map (x.v.adicCompletionIntegers x.F).subtype = g.val := rfl
    have hB : B.map (x.v.adicCompletionIntegers x.F).subtype = (g⁻¹).val := rfl
    have inj : Function.Injective fun M : Matrix (Fin m) (Fin m) (x.v.adicCompletionIntegers x.F) =>
        M.map (x.v.adicCompletionIntegers x.F).subtype := Matrix.map_injective Subtype.val_injective
    refine ⟨⟨A, B, inj ?_, inj ?_⟩, Units.ext rfl⟩
    · show (A * B).map _ = (1 : Matrix _ _ _).map _
      rw [Matrix.map_mul, hA, hB, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    · show (B * A).map _ = (1 : Matrix _ _ _).map _
      rw [Matrix.map_mul, hA, hB, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
def integralGLContinuousMulEquiv (x : LF) (m : ℕ) : RamanujanSelberg.KO x.v m ≃ₜ* IntegralGLSubgroup x.v (Fin m) :=
  { MulEquiv.subgroupCongr (KO_eq_integralGL x m) with
    continuous_toFun := continuous_subtype_val.subtype_mk _
    continuous_invFun := continuous_subtype_val.subtype_mk _ }
theorem integral_comp_equiv_eq_mul_haarN {H H' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H]
    [BorelSpace H] [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [CompactSpace H'] [MeasurableSpace H']
    [BorelSpace H'] [SecondCountableTopology H'] (e : H ≃ₜ* H') (μ : Measure H) [μ.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : H' → ℂ, ∫ k, f (e k) ∂μ = (c : ℂ) * ∫ k, f k ∂normalizedHaar H' Set.univ := by
  have := e.isHaarMeasure_map μ
  obtain ⟨c, c0, h⟩ := haar_eq_smul (μ.map e) (normalizedHaar H' Set.univ)
  refine ⟨c, c0, fun f => ?_⟩
  have e1 : ∫ k, f (e k) ∂μ = ∫ k, f k ∂μ.map e :=
    (integral_map_equiv e.toHomeomorph.toMeasurableEquiv f).symm
  rw [e1, h, integral_smul_nnreal_measure]
  rfl
section gen
variable {F : Type} [Field F] [NumberField F] (v : Pl F) (m : ℕ)
theorem sc2 : SecondCountableTopology (IntegralGLSubgroup v (Fin m)) := by
  have h1 : SecondCountableTopology (Fv F v) := inferInstance
  have h2 : SecondCountableTopology (GL (Fin m) (Fv F v)) := glSecondCountable
  exact secondCountable_subgroup _
set_option synthInstance.maxHeartbeats 400000 in
theorem int_left {g : GL (Fin m) (Fv F v)} (hg : g ∈ IntegralGLSubgroup v (Fin m)) (f : GL (Fin m) (Fv F v) → ℂ) :
    ∫ k : IntegralGLSubgroup v (Fin m), f (g * k.1) ∂normalizedHaar (IntegralGLSubgroup v (Fin m)) Set.univ =
      ∫ k : IntegralGLSubgroup v (Fin m), f k.1 ∂normalizedHaar (IntegralGLSubgroup v (Fin m)) Set.univ := by
  have := sc2 v m
  exact integral_mul_left_eq_self (μ := normalizedHaar (IntegralGLSubgroup v (Fin m)) Set.univ) (fun k : IntegralGLSubgroup v (Fin m) => f k.1) ⟨g, hg⟩
end gen
theorem integral_dk_eq_mul_haarN (D : Ms x) (m : ℕ) : ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : x.G m → ℂ,
    ∫ k, f k.1 ∂D.dk m = (c : ℂ) * ∫ k : IntegralGLSubgroup x.v (Fin m), f k.1 ∂normalizedHaar (IntegralGLSubgroup x.v (Fin m)) Set.univ := by
  have := D.haarK m
  have : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩
  have : CompactSpace (RamanujanSelberg.KO x.v m) := (integralGLContinuousMulEquiv x m).symm.toHomeomorph.compactSpace
  have := sc2 x.v m
  obtain ⟨c, c0, h⟩ := integral_comp_equiv_eq_mul_haarN (integralGLContinuousMulEquiv x m) (D.dk m)
  exact ⟨c, c0, fun f => h fun k => f k.1⟩
theorem ev_val (W : x.G n → ℂ) (g : x.G n) : ev W g.val = W g := by
  have d : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rw [ev, dif_pos d]; congr 1; exact Units.ext rfl
theorem ev_eq (W : x.G n → ℂ) (M) (h : IsUnit M) : ev W M = W (AutomorphicRepresentationsGL.toGL M) := by
  have := ev_val W (AutomorphicRepresentationsGL.toGL M)
  rwa [AutomorphicRepresentationsGL.Ld.tv h] at this
theorem norm_pi (D : Ms x) : ‖D.ϖ.val‖ = (qv x.v)⁻¹ := by
  have := norm_of_val x.v D.unif
  simpa using this
theorem exists_unit_diagonal_uniformizer_pow (D : Ms x) (a : Fin m → ℤ) : ∃ u : Fin m → (Fv x.F x.v)ˣ, (∀ i, ‖(u i).val‖ = 1) ∧
    (diagonal fun i => (D.ϖ ^ a i).val) = (tμ m x.v a * dg u).val := by
  refine ⟨fun i => (unif x.v ^ a i)⁻¹ * D.ϖ ^ a i, fun i => ?_, ?_⟩
  · rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_unif_zpow,
      Units.val_zpow_eq_zpow_val, norm_zpow, norm_pi, _root_.inv_zpow']
    exact inv_mul_cancel₀ (zpow_pos (residueCard_pos₃ x.v) _).ne'
  · rw [tμ, ← diagonalGL_mul₂]
    show _ = diagonal _
    congr 1; funext i
    simp
theorem ev_diagonal_uniformizer_mul (D : Ms x) (a : Fin m → ℤ) (f : x.G m → ℂ) (u : Fin m → (Fv x.F x.v)ˣ) (d : (diagonal fun i => (D.ϖ ^ a i).val) = (tμ m x.v a * dg u).val) (g : x.G m) : ev f (diagonal (fun i => (D.ϖ ^ a i).val) * g.val) = f (tμ m x.v a * (dg u * g)) := by
  rw [d, ← Units.val_mul, mul_assoc, ev_val]
theorem term (D : Ms x) (a : Fin m → ℤ) (f : x.G m → ℂ) {c : ℝ≥0} (h : ∀ f : x.G m → ℂ,
    ∫ k, f k.1 ∂D.dk m = (c : ℂ) * ∫ k : IntegralGLSubgroup x.v (Fin m), f k.1 ∂normalizedHaar (IntegralGLSubgroup x.v (Fin m)) Set.univ) :
    ∫ k, ev f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk m =
      (c : ℂ) * ∫ k : IntegralGLSubgroup x.v (Fin m), f (tμ m x.v a * k.1) ∂normalizedHaar (IntegralGLSubgroup x.v (Fin m)) Set.univ := by
  obtain ⟨u, hu, d⟩ := exists_unit_diagonal_uniformizer_pow D a
  have hK := LocalLanglandsCorrespondence.psi.dg_mem_integralGL_of_norm_eq_one u hu
  have k := h (fun g => f (tμ m x.v a * (dg u * g)))
  have L := int_left x.v m hK (fun g => f (tμ m x.v a * g))
  rw [← L, ← k]
  exact integral_congr_ae (.of_forall fun k => ev_diagonal_uniformizer_mul D a f u d k.1)
theorem wt (a : Fin m → ℤ) : (∏ i : Fin m, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) =
    (((δnh x.v a ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hq : (x.q : ℂ) = ((qv x.v : ℝ) : ℂ) := by simp [qv, LF.q]
  have e : ∀ i : Fin m, ((qv x.v : ℝ) : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i) =
      ((qv x.v ^ (((m : ℤ) - 1 - 2 * i.val) * a i) : ℝ) : ℂ) := fun i => by push_cast; rfl
  rw [hq]
  simp_rw [e]
  rw [← Complex.ofReal_prod]
  congr 1
  unfold δnh
  rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have q0 := residueCard_pos₃ x.v
  rw [← Real.rpow_intCast, ← Real.rpow_natCast _ 2, ← Real.rpow_mul q0.le, ← Real.rpow_neg q0.le]
  congr 1; push_cast; ring
theorem tilde_eq (W : x.G n → ℂ) : tilde W = AutomorphicRepresentationsGL.tilde W := by
  funext g
  have hu : IsUnit (g⁻¹).valᵀ := ((Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).1 (g⁻¹).isUnit))
  have e : (g⁻¹).valᵀ.submatrix Fin.rev id = (Jn n (Fv x.F x.v) * AutomorphicRepresentationsGL.toGL (g⁻¹).valᵀ).val := by
    rw [Units.val_mul, AutomorphicRepresentationsGL.Ld.tv hu]
    ext i j
    simp [Matrix.mul_apply, Jn_val]
  rw [tilde, e, ev_val]
  rfl
theorem partialLongWeylTranslate_eq_rt (hm : m < n) (W : x.G n → ℂ) : partialLongWeylTranslate m W = rt (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m x.v) W := by
  funext g
  have e : g.val * (of fun a b : Fin n => if a.val < m then (if a = b then (1 : x.K) else 0)
      else if a.val + b.val + 1 = n + m then 1 else 0) = (g * AutomorphicRepresentationsGL.partialLongWeylElement₂ n m x.v).val := by
    rw [Units.val_mul, AutomorphicRepresentationsGL.partialLongWeylElement₂, AutomorphicRepresentationsGL.Ld.tv (AutomorphicRepresentationsGL.Ld.isUnit_partialWeylMatrix hm)]
  rw [partialLongWeylTranslate, e, ev_val]
  rfl
theorem ev_blk (hm : m < n) {j : ℕ} (W : x.G n → ℂ) (h : x.G m) (u : Fin j → Fin m → Fv x.F x.v) :
    ev W (blk n h fun p => u p.1 p.2) = W (AutomorphicRepresentationsGL.blk n h u) :=
  ev_eq W _ (AutomorphicRepresentationsGL.Ld.blk_unit hm h u)
theorem last_row_eq_vecMul {k : ℕ} (g : x.G (k + 1)) : g.val (Fin.last k) = eA (k + 1) x.K ᵥ* g.val := by
  funext j
  simp only [vecMul, dotProduct, eA]
  rw [Finset.sum_eq_single (Fin.last k) (fun b _ e => by
    have : b.val ≠ k := fun c => e (Fin.ext (by simpa using c))
    simp [this]) (by simp)]
  simp
theorem rankinSelbergIntegralLowerRank_eq_smul (h2 : JPm) (D : Ms x) {c : ℂ} (hc : ∀ f : x.G m → ℂ, iwasawaIntegral₂ D f = c * AutomorphicRepresentationsGL.intN f) (hm : m < n)
    (j : ℕ) (W : x.G n → ℂ) (W' : x.G m → ℂ) : RankinSelbergIntegralLowerRank D j W W' = c • AutomorphicRepresentationsGL.PsiJ D.ψ j W W' := by
  funext s
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold RankinSelbergIntegralLowerRank AutomorphicRepresentationsGL.PsiJ
  rw [hc]
  refine congrArg (c * AutomorphicRepresentationsGL.intN ·) (funext fun h => ?_)
  have e := ((h2 x D).1 j m fun u => ev W (blk n h u)).trans
    (congrArg _ (integral_congr_ae (.of_forall fun u => ev_blk hm W h u)))
  rw [e]
theorem rankinSelbergIntegralEqualRank_eq_smul (D : Ms x) {k : ℕ} {c : ℂ} (hc : ∀ f : x.G (k + 1) → ℂ, iwasawaIntegral₂ D f = c * AutomorphicRepresentationsGL.intN f)
    (W W' : x.G (k + 1) → ℂ) (φ : (Fin (k + 1) → x.K) → ℂ) : RankinSelbergIntegralEqualRank D W W' φ = c • AutomorphicRepresentationsGL.PsiE W W' φ := by
  funext s
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold RankinSelbergIntegralEqualRank AutomorphicRepresentationsGL.PsiE
  rw [hc]
  refine congrArg (c * AutomorphicRepresentationsGL.intN ·) (funext fun g => ?_)
  rw [last_row_eq_vecMul]
def sc (c : ℂ) (p : (ℂ → ℂ) × (ℂ → ℂ)) : (ℂ → ℂ) × (ℂ → ℂ) := (c • p.1, c • p.2)
theorem quot_sc (c : ℂ) {P Ψ e : ℂ → ℂ} (h : Quot x P Ψ e) : Quot x P (c • Ψ) (c • e) := by
  obtain ⟨⟨p, N, hp⟩, r, hr⟩ := h
  refine ⟨⟨Polynomial.C c * p, N, fun s => ?_⟩, r, fun s hs => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, ← hp s, mul_assoc]
  · simp only [Pi.smul_apply, smul_eq_mul, hr s hs, mul_assoc]
theorem functionalEquation_image_scale {c : ℂ} (c0 : c ≠ 0) {𝓘 : Set ((ℂ → ℂ) × (ℂ → ℂ))} {P Pd ε : ℂ → ℂ} (h : HasLocalFactors x 𝓘 P Pd ε) :
    HasLocalFactors x (sc c '' 𝓘) P Pd ε := by
  obtain ⟨⟨Ψ, hΨ, hq⟩, ⟨Ψ', hΨ', hq'⟩, h2⟩ := h
  refine ⟨⟨Ψ, ?_, hq⟩, ⟨Ψ', ?_, hq'⟩, ?_⟩
  · refine Submodule.span_le.2 ?_ hΨ
    rintro _ ⟨p, hp, rfl⟩
    have e : p.1 = c⁻¹ • (sc c p).1 := by simp [sc, smul_smul, inv_mul_cancel₀ c0]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
  · refine Submodule.span_le.2 ?_ hΨ'
    rintro _ ⟨p, hp, rfl⟩
    have e : p.2 = c⁻¹ • (sc c p).2 := by simp [sc, smul_smul, inv_mul_cancel₀ c0]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e, e', a, b, k⟩ := h2 p hp
    refine ⟨c • e, c • e', quot_sc c a, quot_sc c b, fun s => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, k s]
    ring
theorem functionalEquation_scale_iff {c : ℂ} (c0 : c ≠ 0) {𝓘 𝓙 : Set ((ℂ → ℂ) × (ℂ → ℂ))} (e : 𝓙 = sc c '' 𝓘) (P Pd ε : ℂ → ℂ) :
    HasLocalFactors x 𝓙 P Pd ε ↔ HasLocalFactors x 𝓘 P Pd ε := by
  subst e
  refine ⟨fun h => ?_, functionalEquation_image_scale c0⟩
  have k : sc c⁻¹ '' (sc c '' 𝓘) = 𝓘 := by
    rw [Set.image_image]
    convert Set.image_id 𝓘 using 2
    simp [sc, smul_smul, inv_mul_cancel₀ c0]
  exact k ▸ functionalEquation_image_scale (inv_ne_zero c0) h
end LocalFunctionalEquation
open LocalFunctionalEquation in
theorem jacquet_piatetski_shapiro_shalika_first_property : JPi := fun x D m => by
  obtain ⟨c, c0, h⟩ := integral_dk_eq_mul_haarN D m
  refine ⟨c, by exact_mod_cast c0, fun f => ?_⟩
  unfold iwasawaIntegral₂ AutomorphicRepresentationsGL.intN
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [term D a f h, wt]
  ring
open LocalFunctionalEquation in
theorem aux_term_four (h1 : JPi) (h2 : JPm) (I : GenericInducedData) : JPt := by
  intro x D n m σ τ P Pd ε
  refine forall_congr' fun ω => imp_congr_right fun _ => and_congr ?_ ?_
  · refine imp_congr_right fun hm => ?_
    obtain ⟨c, c0, hc⟩ := h1 x D m
    refine functionalEquation_scale_iff c0 ?_ _ _ _
    ext Ψ
    simp only [Set.mem_ofPred_eq, Set.mem_image, I.wh]
    constructor
    · rintro ⟨W, hW, W', hW', rfl⟩
      refine ⟨_, ⟨W, hW, W', hW', rfl⟩, ?_⟩
      rw [sc, rankinSelbergIntegralLowerRank_eq_smul h2 D hc hm, rankinSelbergIntegralLowerRank_eq_smul h2 D hc hm, tilde_eq, tilde_eq, partialLongWeylTranslate_eq_rt hm]
    · rintro ⟨_, ⟨W, hW, W', hW', rfl⟩, rfl⟩
      refine ⟨W, hW, W', hW', ?_⟩
      rw [sc, rankinSelbergIntegralLowerRank_eq_smul h2 D hc hm, rankinSelbergIntegralLowerRank_eq_smul h2 D hc hm, tilde_eq, tilde_eq, partialLongWeylTranslate_eq_rt hm]
  · refine forall_congr' fun k => forall_congr' fun h => forall_congr' fun h' => ?_
    obtain ⟨c, c0, hc⟩ := h1 x D (k + 1)
    refine functionalEquation_scale_iff c0 ?_ _ _ _
    ext Ψ
    simp only [Set.mem_ofPred_eq, Set.mem_image, I.wh]
    constructor
    · rintro ⟨W, hW, W', hW', φ, h3, h4, rfl⟩
      refine ⟨_, ⟨W, hW, W', hW', φ, ⟨h3, h4⟩, rfl⟩, ?_⟩
      rw [sc, rankinSelbergIntegralEqualRank_eq_smul D hc, rankinSelbergIntegralEqualRank_eq_smul D hc, tilde_eq, tilde_eq, (h2 x D).2]
    · rintro ⟨_, ⟨W, hW, W', hW', φ, ⟨h3, h4⟩, rfl⟩, rfl⟩
      refine ⟨W, hW, W', hW', φ, h3, h4, ?_⟩
      rw [sc, rankinSelbergIntegralEqualRank_eq_smul D hc, rankinSelbergIntegralEqualRank_eq_smul D hc, tilde_eq, tilde_eq, (h2 x D).2]
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence.LocalGenericityComparison
variable {x : LF} {n : ℕ}
theorem mu_eq (c : Fin n) : RamanujanSelberg.TemperedCasselmanBound₂.mu n (c.val + 1) 1 = fun a : Fin n => if a ≤ c then (1 : ℤ) else 0 :=
  funext fun a => by
    simp only [RamanujanSelberg.TemperedCasselmanBound₂.mu, Fin.le_def, Nat.lt_succ_iff, Nat.cast_one]
theorem vn (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)) (c : Fin n) :
    Submodule.span ℂ {z | ∃ (u : RamanujanSelberg.Blk n (c.val + 1) → x.K) (a : ρ.Y), z = ρ.π (RamanujanSelberg.uni u) a - a} =
    Submodule.span ℂ {z | ∃ u ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin n => if a ≤ c then (1 : ℤ) else 0) x.K, ∃ y, z = ρ.π u y - y} := by
  have := RamanujanSelberg.TemperedCasselmanBound₂.jacquetModuleKernel_eq_coinvariantKernel (ρ := ρ) (i := c.val + 1) (N := 1) one_pos
  rw [mu_eq] at this
  exact this
theorem sc (σ : Irr x n) : σ.SC ↔ AutomorphicRepresentationsGL.SCusp σ.rp := by
  constructor
  · rintro h c ⟨b, hb⟩ y
    have hb' : c.val < b.val := hb
    have := h (c.val + 1) (by omega) (by omega)
    have e := (vn σ.rp c).symm.trans this
    exact e.ge (Submodule.mem_top (x := y))
  · intro h i h0 hn
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have e := vn σ.rp ⟨j, by omega⟩
    exact e.trans (eq_top_iff.2 fun y _ => h ⟨j, by omega⟩ ⟨⟨j + 1, hn⟩, Fin.lt_def.2 (by simp)⟩ y)
theorem rad_gm {pt : WeilDeligneTheory.Pt} (c : pt.K ≃+* x.K) (wt : Fin n → ℤ) (u : AutomorphicComparison.GLv (Fin n) pt.v) :
    AutomorphicRepresentationsGL.Ld.gm c u ∈ SymplecticTransfer.unipotentRadicalGL wt x.K ↔ u ∈ SymplecticTransfer.unipotentRadicalGL wt pt.K := by
  simp only [SymplecticTransfer.mem_unipotentRadicalGL]
  refine forall₃_congr fun i j _ => ?_
  rw [AutomorphicRepresentationsGL.Ld.gm_val, ← c.injective.eq_iff]
  simp [one_apply, apply_ite c]
theorem sc_pull {pt : WeilDeligneTheory.Pt} (c : pt.K ≃+* x.K) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)) :
    AutomorphicRepresentationsGL.SCusp ρ ↔ AutomorphicRepresentationsGL.SCusp (AutomorphicRepresentationsGL.Ld.pull c ρ) := by
  have e : ∀ wt : Fin n → ℤ, {z | ∃ u ∈ SymplecticTransfer.unipotentRadicalGL wt pt.K, ∃ y : ρ.Y, z = ρ.π (AutomorphicRepresentationsGL.Ld.gm c u) y - y} =
      {z | ∃ u ∈ SymplecticTransfer.unipotentRadicalGL wt x.K, ∃ y : ρ.Y, z = ρ.π u y - y} := fun wt => by
    ext z
    constructor
    · rintro ⟨u, hu, y, rfl⟩
      exact ⟨_, (rad_gm c wt u).2 hu, y, rfl⟩
    · rintro ⟨u, hu, y, rfl⟩
      obtain ⟨u, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := c) u
      exact ⟨u, (rad_gm c wt u).1 hu, y, rfl⟩
  refine forall₃_congr fun a _ y => Iff.of_eq ?_
  exact congrArg (y ∈ Submodule.span ℂ ·) (e _).symm
theorem scM (M : LocalFieldModel x) (σ : Irr x n) : σ.SC ↔ AutomorphicRepresentationsGL.SCusp (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) :=
  (sc σ).trans (sc_pull M.c σ.rp)
theorem gen (σ : Irr x n) (ψ : AddChar x.K Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) :
    σ.Generic ↔ AutomorphicRepresentationsGL.Generic σ.rp ψ := by
  constructor
  · intro h
    obtain ⟨W, hW, h0⟩ := h ψ hc h1
    exact ⟨W, GenericIrreducibleCharacters.wh σ ψ ▸ hW, h0⟩
  · rintro ⟨W, hW, h0⟩ ψ' hc' h1'
    obtain ⟨a, rfl⟩ := RankinSelbergTheory.LocalZetaIntegrals₂.exists_shift hc h1 hc' h1'
    refine ⟨_, (GenericIrreducibleCharacters.wh σ _).symm ▸ LocalLanglandsCorrespondence.psi.whittaker_mulShift hW a, fun e => h0 (funext fun g => ?_)⟩
    simpa using congrFun e ((LocalLanglandsCorrespondence.psi.dA n a)⁻¹ * g)
theorem generic_iff_generic_pull (M : LocalFieldModel x) (σ : Irr x n) (ψ) (g : WeilDeligneTheory.GoodPsi M.pt ψ) :
    σ.Generic ↔ AutomorphicRepresentationsGL.Generic (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) ψ := by
  let ψ0 : AddChar x.K Circle := AutomorphicRepresentationsGL.Ld.pψ M.c.symm ψ
  have e : AutomorphicRepresentationsGL.Ld.pψ M.c ψ0 = ψ := AddChar.ext _ _ fun a => by simp [ψ0, AutomorphicRepresentationsGL.Ld.pψ]
  have c0 : Continuous ψ0 := g.1.comp M.tp.symm.cont
  have n0 : ψ0 ≠ 1 := fun h => g.2 (AddChar.ext _ _ fun a => by
    rw [← e, h]; simp [AutomorphicRepresentationsGL.Ld.pψ])
  have hw := AutomorphicRepresentationsGL.Ld.whittakerModel_pullback (c := M.c) σ.rp ψ0
  rw [gen σ ψ0 c0 n0, ← e]
  constructor
  · rintro ⟨W, hW, h0⟩
    refine ⟨_, hw.symm ▸ Set.mem_image_of_mem _ hW, fun k => h0 (funext fun a => ?_)⟩
    obtain ⟨a, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := M.c) a
    exact congrFun k a
  · rintro ⟨W, hW, h0⟩
    obtain ⟨W', hW', rfl⟩ := hw.subset hW
    exact ⟨W', hW', fun k => h0 (by rw [k]; rfl)⟩
end LocalCorrespondence.LocalGenericityComparison
namespace LocalCorrespondence
theorem generic_induced_data_holds : GenericInducedData where
  good _ _ := GenericIrreducibleCharacters.good
  ex _ _ := GenericIrreducibleCharacters.ex
  exM _ M _ := GenericIrreducibleCharacters.exM M
  tw _ _ := GenericIrreducibleCharacters.tw
  iso _ _ := GenericIrreducibleCharacters.iso
  isoM _ M _ := GenericIrreducibleCharacters.iso_iff_pull_iso M
  dual _ _ := GenericIrreducibleCharacters.dual
  cc _ _ := GenericIrreducibleCharacters.cc
  auxiliary_fact₂ _ _ := GenericIrreducibleCharacters.auxiliary_fact₂
  sc _ _ := LocalGenericityComparison.sc
  scM _ M _ := LocalGenericityComparison.scM M
  wh _ _ := GenericIrreducibleCharacters.wh
  gen _ _ := LocalGenericityComparison.gen
  genM _ M _ := LocalGenericityComparison.generic_iff_generic_pull M
  one _ := GenericIrreducibleCharacters.one
  gen1 _ := GenericIrreducibleCharacters.generic_of_rank_one
end LocalCorrespondence
end
end
section
namespace LocalCorrespondence
structure Dic : Prop where
  iso : WeilDeligneParameterBijection
  sum : PSum
  ten : ParameterTensorCompat
  dual : WeilDeligneParameterDual
  sp : PSp
  res : ParameterRestrictionCompat
  ind : ParameterInductionCompat
  le : ParameterLFactorCompat
  flat : Flat
  twistAux₂ : ParameterTwistCompat
  eps : ModelEpsilonDetCompat
  ov : ModelExtensionCompat
  indep : Indep
  exo : EXo
namespace Fin1
theorem aux_term_four : JPt := LocalCorrespondence.aux_term_four jacquet_piatetski_shapiro_shalika_first_property jacquet_piatetskiShapiro_first_statement generic_induced_data_holds
theorem jacquet_piatetski_shapiro_shalika_second_property : JPa := LocalCorrespondence.jacquet_piatetskiShapiro_of_genericInducedData generic_induced_data_holds
theorem functional_equation_property : FEu := LocalCorrespondence.functional_equation_of_genericInducedData generic_induced_data_holds
variable (d : Dic)
include d
theorem parameterFacts_holds : EpsilonFactorProperties := LocalCorrespondence.parameterFacts_of d.flat d.eps d.iso d.dual d.ten local_langlands_aux_statement_holds Fin0.modelNonempty_holds
theorem chi : CHi := LocalCorrespondence.chi d.ind d.iso d.flat (Fin0.exc d.ov)
theorem pair : PairStatementForModels := LocalCorrespondence.pair generic_induced_data_holds (parameterFacts_holds d)
theorem gl1 : TateFactorsGL1 := LocalCorrespondence.gl1 generic_induced_data_holds (parameterFacts_holds d) (pair d) aux_term_four jacquet_piatetski_shapiro_shalika_second_property d.flat d.le d.dual
theorem ei : EpsilonModelIndependence := LocalCorrespondence.ei Fin0.mv (Fin0.finite_extension_statement_holds d.ov) (Fin0.exc d.ov) Fin0.dw3 Fin0.dw1 (parameterFacts_holds d)
theorem first_epsilon_factor_property : EPe := LocalCorrespondence.first_epsilon_factor_property_of_models Fin0.modelNonempty_holds (Fin0.exAll d.ov) (chi d) (Fin0.exc d.ov) (parameterFacts_holds d) (gl1 d)
theorem epsilonRankOne_holds : EpsilonRankOneCompat := LocalCorrespondence.epsilonRankOne_of generic_induced_data_holds (parameterFacts_holds d) (gl1 d) aux_term_four functional_equation_property d.le
theorem einv : EpsilonExtensionInvariance := LocalCorrespondence.einv (epsilonRankOne_holds d) Fin0.ex1 Fin0.dw3 dw4
theorem epsilonAgreementAtRefl_holds : EpsilonAgreementAtRefl := LocalCorrespondence.epsilonAgreementAtRefl_of_inputs (parameterFacts_holds d) (epsilonRankOne_holds d) emb Fin0.up (Fin0.exc d.ov) (chi d) local_langlands_aux_statement_holds dw4
theorem second_epsilon_factor_property : EPu := LocalCorrespondence.second_epsilon_factor_property_of_invariance (parameterFacts_holds d) (epsilonAgreementAtRefl_holds d) (einv d) Fin0.up (Fin0.exc d.ov) (chi d) local_langlands_aux_statement_holds Fin0.dw3
theorem first_local_langlands_property : LLa := LocalCorrespondence.first_local_langlands_property_of_parameters generic_induced_data_holds d.iso d.flat d.twistAux₂ d.dual d.sp
theorem second_local_langlands_property : LLb := LocalCorrespondence.second_local_langlands_property_of_parameters generic_induced_data_holds (parameterFacts_holds d) (pair d) aux_term_four jacquet_piatetski_shapiro_shalika_second_property d.ten d.dual d.le d.sp d.sum quotientToBlocks_holds
theorem llcParameterUniqueness_holds : LLCParameterWellDefined := LocalCorrespondence.llcParameterUniqueness_of_inputs generic_induced_data_holds d.iso
theorem auxiliary_local_property₂ : UNb := LocalCorrespondence.henniart_second_aux_statement_of_compat generic_induced_data_holds (parameterFacts_holds d) (llcParameterUniqueness_holds d) d.iso d.flat d.sp d.sum d.ten d.dual d.le aux_term_four jacquet_piatetski_shapiro_shalika_second_property functional_equation_property blocksToQuotient_holds
theorem san : LocalDataNonempty := ⟨fun x => ⟨let ⟨ψ, a, b⟩ := (local_langlands_aux_statement_holds x).1; let ⟨D, _⟩ := (local_langlands_aux_statement_holds x).2 ψ a b; ⟨D⟩, (local_langlands_aux_statement_holds x).2, (parameterFacts_holds d).phi x⟩,
  exIm (Fin0.exAll d.ov), d.exo⟩
theorem MOD_of_RR (R : RR) : MOD := modOf R (Fin0.artin_reciprocity_aux_holds d.ov) (second_epsilon_factor_property d) henniart_first_aux_statement (llcParameterUniqueness_holds d) (auxiliary_local_property₂ d) generic_induced_data_holds
theorem exR (R : RR) : ∃ a ε r, IsLocalLanglandsData a ε r :=
  exL R Fin0.modelNonempty_holds (Fin0.are d.ov) (Fin0.artin_reciprocity_aux_holds d.ov) (ei d) (first_epsilon_factor_property d) (first_local_langlands_property d) (second_local_langlands_property d) d.iso generic_induced_data_holds
end Fin1
end LocalCorrespondence
end
section
namespace LocalCorrespondence
theorem dic : Dic := ⟨WeilDeligneDictionary.pIso, WeilDeligneDictionary.Fin1.pSum, WeilDeligneDictionary.Fin1.parameterTensorCompat_holds, WeilDeligneDictionary.Fin1.pDual, WeilDeligneDictionary.Fin1.pSp, WeilDeligneDictionary.Fin1.pRes, WeilDeligneDictionary.Fin1.pInd,
  WeilDeligneDictionary.Fin1.pLE, WeilDeligneDictionary.flat, WeilDeligneDictionary.Fin1.parameterTwistCompat_holds, WeilDeligneDictionary.Fin1.pEps, WeilDeligneDictionary.Fin1.ovFact, WeilDeligneDictionary.indep, fun F K _ _ _ _ _ => (WeilDeligneDictionary.gExt F K).1⟩
theorem rrS (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : RR := (LocalCoefficients.recs S).1
theorem MOD_of_supercuspidalCorrespondenceExists (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : MOD := Fin1.MOD_of_RR dic (rrS S)
theorem exAll' : CompatibleModelsExist := Fin0.exAll dic.ov
end LocalCorrespondence
end
section
namespace LocalCorrespondence
theorem local_langlands_of_supercuspidal_correspondence (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : LLC :=
  llc_of_henniartUniqueness Fin0.all (Fin1.san dic) (Fin1.exR dic (rrS S)) (MOD_of_supercuspidalCorrespondenceExists S) (rrS S) Fin0.modelNonempty_holds dic.iso (Fin0.artin_reciprocity_aux_holds dic.ov) (Fin1.second_epsilon_factor_property dic)
    (henniart generic_induced_data_holds (Fin1.parameterFacts_holds dic) (MOD_of_supercuspidalCorrespondenceExists S) Fin0.modelNonempty_holds dic.iso dic.flat dic.sp dic.ten dic.le Fin1.aux_term_four Fin1.jacquet_piatetski_shapiro_shalika_second_property Fin1.functional_equation_property
      (Fin1.llcParameterUniqueness_holds dic) (Fin1.auxiliary_local_property₂ dic))
    (natural (rrS S) (MOD_of_supercuspidalCorrespondenceExists S) Fin0.modelNonempty_holds exAll' (Fin0.exc dic.ov) (Fin1.einv dic) dic.res Fin0.ex1 Fin0.dw3 dic.indep generic_induced_data_holds)
end LocalCorrespondence
end
section
namespace RegularReciprocity.WeilDeligneComparison₂
theorem locExM : LocEx :=
  locEx_of RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.exists_adelicModelComparison RamanujanSelberg.isoB RamanujanSelberg.sanDom RamanujanSelberg.isoD RamanujanSelberg.bdd RamanujanSelberg.upH
    (fun _ _ _ _ π v => RamanujanSelberg.FlathPullbackForm.flath_j π v) (fun _ _ _ _ π _ h => (RamanujanSelberg.FiniteVectorLocalAveraging.ev_fix π h).mono fun _ hv k hk => hv k hk)
theorem locSanM (hP : PadicCl) : St.LocalComponentsWellDefined :=
  locSan_of (LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds locExM hP
theorem recI : RecIsoInvariant := fun x n π ρ h => LocalCoefficients.Det.rec_iso LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (LocalCoefficients.locF_holds _ n π x.v).1.1 h
theorem decompositionOfZeroCharacterEmpty_holds : DecompositionOfZeroCharacterEmpty := fun x n V j hp => by
  obtain ⟨m, hB⟩ := WeilDeligneTheory.P.isSmoothCharacterBounded_prim V j
  have hZ : WeilDeligneTheory.Z x ((WeilDeligneTheory.dec x.k x.P (V.prim j)).map fun c => ((c.1, j), c.2 + 0)) = WeilDeligneTheory.Z x 0 := by
    funext t g
    rw [WeilDeligneTheory.Z_dec WeilDeligneTheory.weil x hB j 0 t g, hp, map_zero]
    simp
  exact Multiset.map_eq_zero.1 (WeilDeligneTheory.Z_inj WeilDeligneTheory.weil x hZ)
theorem bTr_holds : BTr := bTr (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) recI WeilDeligneDictionary.flat WeilDeligneDictionary.indep
theorem no_monodromy_of_twisted_parameter : NoMonodromyOfTwistedParameter := noMonodromyOfTwistedParameter_of_models (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) recI decompositionOfZeroCharacterEmpty_holds
theorem inertiaEqDegreeZero_holds : InertiaEqDegreeZero := fun x g => by
  have := x.max
  exact ⟨fun h => WeilDeligneTheory.localInertiaGroup_le_weilGroup h, fun hW => ⟨fun h0 => WeilDeligneTheory.isDeg_zero.1 (h0 ▸ WeilDeligneTheory.isDeg_deg hW),
    fun hI => (WeilDeligneTheory.isDeg_zero.2 hI).deg_eq⟩⟩
theorem weilDeligne_of_parameter_eq (hA : WdAt) : WeilDeligneOfParameterEq :=
  bWD (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) recI WeilDeligneDictionary.flat WeilDeligneDictionary.indep hA thC inertiaEqDegreeZero_holds
theorem local_global_comparison_of_weilDeligne (hW : WeilDeligneOfParameterEq) : RegularReciprocity.LocalGlobal₂.LocalGlobalImplications :=
  localGlobalImplications_of_local_steps (fun hL3 => sphericalCompatibility_of_local_steps RegularReciprocity.w0_down RegularAlgebraicPatching.twistRegularAlgebraic_holds SphericalLocalCompatibility.latSt (SphericalLocalCompatibility.attSt RegularAlgebraicPatching.twAbsL) RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL
    RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds hL3 RegularReciprocity.ReciprocityAssembly₂.uniqG) bTr_holds hW no_monodromy_of_twisted_parameter locExM
theorem local_global_comparison (hA : WdAt) : RegularReciprocity.LocalGlobal₂.LocalGlobalImplications := local_global_comparison_of_weilDeligne (weilDeligne_of_parameter_eq hA)
section
open DworkFamily.St

theorem wdEx : WdEx := fun l n _ x r hr hl =>
  AutomorphicRepresentationsGL.Wf.wd_spec hl (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep (hr.mono AutomorphyLiftingStatement.loc_le))

theorem fssEx : FrobeniusSemisimplificationExists := fun x n V => by
  obtain ⟨V', h⟩ := WeilDeligneTheory.P.exists_isFrobeniusSemisimplification V
  have s := WeilDeligneTheory.P.isFrobeniusSemisimplification_spec h
  obtain ⟨hN, F, u, h1, h2, h3, h4, h5⟩ := h
  exact ⟨V', s.1, WeilDeligneTheory.P.par_ext s.2, hN, F, u, WeilDeligneTheory.P.deg_F h1, h2, WeilDeligneTheory.P.isFrobeniusSemisimplification_comm (WeilDeligneTheory.P.deg_F h1) h3 h5, h5⟩

theorem isoPar : IsoPar := fun x n V V' h h' e => WeilDeligneTheory.P.iso_of_prim h h' (WeilDeligneTheory.P.prim_of_par e)

theorem nrmNe : NrmNe := fun x c g => WeilDeligneTheory.nrm_ne WeilDeligneTheory.weil x c g

theorem degFr : DegFr := fun x F hF => by
  have := x.fd; have := x.max
  have hW : F ∈ x.W := by simpa using inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hF)
  have hd : WeilDeligneTheory.deg x.k x.P F = -1 := by
    have := WeilDeligneTheory.deg_inv hW; rw [WeilDeligneTheory.deg_frob hF] at this; omega
  refine ⟨hW, hd, fun m σ hσ => ?_⟩
  rw [WeilDeligneTheory.deg_mul (zpow_mem hW m) (WeilDeligneTheory.localInertiaGroup_le_weilGroup hσ), WeilDeligneTheory.deg_zpow hW, WeilDeligneTheory.deg_eq_zero_of_mem_localInertiaGroup hσ, hd]; ring

theorem z_shift (x : WeilDeligneTheory.Pt) (φ : Multiset (WeilDeligneTheory.IrrF x × ℝ)) (c : ℝ) (t g) :
    WeilDeligneTheory.Z x (φ.map fun a => (a.1, a.2 + c)) t g = WeilDeligneTheory.Z x φ t g * WeilDeligneTheory.nrm x.k x.P c g := by
  rw [WeilDeligneTheory.Z_apply, WeilDeligneTheory.Z_apply, ← Multiset.sum_map_mul_right, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp, WeilDeligneTheory.TwistedIrreducibleInvariant, Pi.mul_apply]
  push_cast
  rw [WeilDeligneTheory.nrm_add WeilDeligneTheory.weil x]
  simp only [Pi.mul_apply]; ring

theorem twEx : TwEx := fun x n V c hV => by
  have := x.fd; have := x.max
  let V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n := ⟨WeilDeligneTheory.twR (WeilDeligneTheory.weilNormHom WeilDeligneTheory.weil x c) V.ρ, V.N, WeilDeligneTheory.Smooth.tw WeilDeligneTheory.weil V.smooth c, V.nil,
    fun w => by rw [WeilDeligneTheory.twistRep_apply₅, smul_mul_assoc, V.rel, mul_smul_comm, smul_comm]⟩
  have hρ : ∀ w, V'.ρ w = WeilDeligneTheory.nrm x.k x.P c (w : CharactersWithLocalConditions.G) • V.ρ w := fun w => rfl
  refine ⟨V', fun w hw => ?_, rfl, hρ, WeilDeligneTheory.Z_inj WeilDeligneTheory.weil x (funext fun t => funext fun g => ?_)⟩
  · rw [hρ, show (WeilDeligneTheory.nrm x.k x.P c (w : CharactersWithLocalConditions.G) • V.ρ w).mulVecLin = WeilDeligneTheory.nrm x.k x.P c (w : CharactersWithLocalConditions.G) • (V.ρ w).mulVecLin from
      LinearMap.ext fun v => by simp]
    exact Module.End.IsSemisimple_smul _ (hV w hw)
  · change _ = WeilDeligneTheory.Z x (V.par.map fun a => (a.1, a.2 + c)) t g
    rw [z_shift]
    by_cases hg : g ∈ x.W
    · rw [WeilDeligneTheory.P.Z_par _ le_rfl, WeilDeligneTheory.P.Z_par _ le_rfl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have st := WeilDeligneTheory.P.stable_kerInfRangePow (WeilDeligneTheory.P.rel V ⟨g, hg⟩) (WeilDeligneTheory.P.nu_ne ℂ x _)
      rw [show WeilDeligneTheory.WeilDeligneRep₂.prim V' j g = _ from WeilDeligneTheory.P.prim_eq _ j ⟨g, hg⟩, show V.prim j g = _ from WeilDeligneTheory.P.prim_eq V j ⟨g, hg⟩]
      have hN : V'.N = V.N := rfl
      simp only [WeilDeligneTheory.P.pr, hρ, hN, WeilDeligneTheory.P.L_smul, WeilDeligneTheory.P.traceOn_smul (st _)]; ring
    · rw [WeilDeligneTheory.Z_not _ _ _ hg, WeilDeligneTheory.Z_not _ _ _ hg, zero_mul]

theorem wdAt_holds : WdAt := wdAt_of wdEx fssEx twEx isoPar nrmNe degFr
theorem sphericalCompatibility_of_galoisRepExists (hL3 : St.GaloisRepExistsAlmostEverywhere) : Scf :=
  sphericalCompatibility_of_local_steps RegularReciprocity.w0_down RegularAlgebraicPatching.twistRegularAlgebraic_holds SphericalLocalCompatibility.latSt (SphericalLocalCompatibility.attSt RegularAlgebraicPatching.twAbsL) RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL
    RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds hL3 RegularReciprocity.ReciprocityAssembly₂.uniqG
theorem isWeilDeligneAwayFromP_of_parameter_eq (hL3 : St.GaloisRepExistsAlmostEverywhere) (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (f : RamanujanSelberg.Form F)
    (e : ℤ) (hF : St.IsTotallyRealOrCM F) (hreg : UnitaryTraceFormula.RegAlgTw f e) (hsat : St.HasSatakeAlmostEverywhere f.φ) (ρ : DworkFamily.St.Rep p f.n)
    (hρ : DworkFamily.St.IsRep F ρ) (hss : St.IsSemisimpleOver F ρ) (hatt : St.AttachedAlmostEverywhere ι f.φ e ρ)
    (hL : ∀ (Pi : AutomorphicRepresentationsGL.Cusp F (Fin f.n)) (r : AutomorphyLiftingStatement.Rep f.n (AutomorphyLiftingStatement.Ol p)), (RegularReciprocity.SphericalLocalCompatibility.normTwistedCuspForm Pi e).π.IsRegularAlgebraic →
      AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple (RegularReciprocity.SphericalLocalCompatibility.normTwistedCuspForm Pi e) p ι r → St.Iso F ρ (AutomorphyLiftingStatement.gen r) → AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal F) r →
      ∀ (P : Ideal Zb) (hP : P.IsMaximal), (p : Zb) ∉ P →
        WeilDeligneTheory.wdPar ((RegularReciprocity.SphericalLocalCompatibility.normTwistedCuspForm Pi e).pt P hP) ι (fun g => (AutomorphyLiftingStatement.gen r g).val) = (RegularReciprocity.SphericalLocalCompatibility.normTwistedCuspForm Pi e).normalizedTwistParameter P hP)
    (a ε rc) (hIsL : LocalCorrespondence.IsLocalLanglandsData a ε rc) (v : RamanujanSelberg.Pl F) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) f.n) (i : Qb →+* (LocalCorrespondence.lf v).Kb)
    (hloc : St.LocOf v f.φ σ) (hov : St.Over v i) (hp : (p : NumberField.RingOfIntegers F) ∉ v.asIdeal) :
    St.IsWeilDeligneAwayFromP ι ρ i (rc _ _ σ) ((1 - (f.n : ℂ) + e) / 2) := by
  obtain ⟨Pi, r, hra, hat, hiso, hr, hlink⟩ := sphericalCompatibility_of_galoisRepExists hL3 p F ι f e ρ hF hreg hsat hρ hss hatt
  exact weilDeligne_of_parameter_eq wdAt_holds p F ι f.n Pi e v σ i ρ r a ε rc hIsL ⟨f.pos, hlink v σ hloc, hov, hp, hρ, hiso, hr⟩
    fun P hP hv => hL Pi r hra hat hiso hr P hP (not_mem_P hv hp)
theorem resSpec : ResSpec := fun p _ j γ z => PadicHodge.res_spec j γ z
theorem weilElementHasDegree_holds : WeilElementHasDegree := fun x g hg => by
  have := x.fd
  have := x.max
  exact WeilDeligneTheory.isDeg_deg hg
theorem padicClM (hDZ : FrobeniusDegreeResidue) : PadicCl :=
  padicCl_of LocalCorrespondence.Fin0.modelExistsAtPoint_holds WeilDeligneDictionary.indep (fun p _ => PadicHodge.trans p) resSpec weilElementHasDegree_holds hDZ
theorem denseJ : DenseJ := fun p _ j x => (LarsenPink.dense j x one_pos).imp fun _ h => h.1
theorem unitIsFractionOfIntegers_holds : UnitIsFractionOfIntegers := fun p _ P j y hP hj hy => LarsenPink.frac hP hj hy
theorem algebraicIntegerNormLeOne_holds : AlgebraicIntegerNormLeOne := fun p _ j x => LarsenPink.norm_j j x
theorem frobeniusDegreeResidue_holds : FrobeniusDegreeResidue := frobeniusDegreeResidue_of denseJ unitIsFractionOfIntegers_holds algebraicIntegerNormLeOne_holds resSpec
theorem padicClM' : PadicCl := padicClM frobeniusDegreeResidue_holds
end
end RegularReciprocity.WeilDeligneComparison₂
namespace RegularReciprocity.LocalGlobal₂
theorem locSan : St.LocalComponentsWellDefined := RegularReciprocity.WeilDeligneComparison₂.locSanM RegularReciprocity.WeilDeligneComparison₂.padicClM'
end RegularReciprocity.LocalGlobal₂
namespace RegularReciprocity.LocalGlobal₂
theorem localGlobalImplications_holds : LocalGlobalImplications := RegularReciprocity.WeilDeligneComparison₂.local_global_comparison RegularReciprocity.WeilDeligneComparison₂.wdAt_holds
end RegularReciprocity.LocalGlobal₂
end
