import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.IsomorphismInvariance
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.NonpolarisedIwahoriLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.CrystallineLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.SecondBlock
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.WeightsAndUnramifiedPlaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.ChangeOfEmbedding
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.BiquadraticExtension
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.FrobeniusSemilinear
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.ConjugatePlace
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.SteinbergPlace
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.LocalDegree
import Mathlib
import Gln.Reciprocity.RegularWeight.RepresentationTheory.GL2Weights.FiniteOrderDichotomy
import Gln.Reciprocity.RegularWeight.RepresentationTheory.GL2Weights.WeylCharacterFormula
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.SymmetricPowerPurity
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.DeRhamLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.AutomorphySemistable
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Existence
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.NewtonHodge.OneFactor
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.PolarisedForms
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.ComparisonPlaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.DoubleCosetComposition
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.StableEigenlines
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.CharacterWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.LinearFormExponents
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.EquivariantSL2Maps
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility

theorem liftOf_of (hq : SemistableIsoInvariance.ResidueCardLePowDegree) : T.LiftOf2 := by
  intro tools locS iwP bfF pzc limS autS atPS
  intro p n _ ι K Y _ μ R R' π' hn fd mu av rep unr aut sph pol cg span off rel geo
  obtain ⟨Ni, fNi, hNi⟩ := iwP n K π' (by omega) fd aut.conjSelfDual₂.1
  obtain ⟨L, ext, tw, bf, hkp, hTw⟩ := SemistableIsoInvariance.tower tools.avoidFieldsTransfer tools.frattiniAvoidField₂ (p ^ n) fd av rep aut.att.1 fNi
  have fL : FiniteDimensional ℚ L := bf.fd.1.fd
  have nL : NumberField L := ⟨⟩
  have p0 := SemistableIsoInvariance.pol0_of_keeps rep unr aut cg span off (FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw) fL hkp
  have irr : Irr (Gal L) (gen R') :=
    FramedDeformation.IrreducibleOfSpan.irr_of_span (fun h hh => (Subgroup.mem_inf.1 hh.1).1) p0.big'
  obtain ⟨π'', A, U, hbc⟩ := SemistableIsoInvariance.base hn fd aut tw irr
  have iw : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → HasIwahoriFixedVector π'' P := fun P hP hl =>
    hNi L π'' tw U hbc P hP (hTw P hP hl).1
  have deg : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → n ≤ PerfectRingCohomology.deg p L P := fun P hP hl =>
    (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 ((hTw P hP hl).2.trans (hq p L P fL hP hl))
  obtain ⟨wt, hwt⟩ := FramedDeformation.CrystallineLiftingExtension.ra hn ι A
  have wm : ∀ j : Qb →+* Ql p, (Finset.univ.val.map fun i : Fin n =>
      -((wt (rsC L (ι.toRingHom.comp j)) i : ℂ) + AutomorphicRepresentationsGL.rhoB n i)) =
      (μ j).map fun a : ℤ => ((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (a : ℂ) := fun j => by
    rw [← (hwt _).2, A.inf j]
  have sd : FramedDeformation.Seed True L ι wt π'' R' :=
    ⟨hn, bf, A.conjSelfDual₂, hwt, A.att, fun P hP hl => by simpa [FramedDeformation.Lvl] using iw P hP hl⟩
  obtain ⟨lo, hlo⟩ := (Set.finite_range fun q : (L →+* ℂ) × Fin n => wt q.1 q.2).bddBelow
  obtain ⟨hi, hhi⟩ := (Set.finite_range fun q : (L →+* ℂ) × Fin n => wt q.1 q.2).bddAbove
  have hb : ∀ τ i, lo ≤ wt τ i ∧ wt τ i + n ≤ hi + n := fun τ i =>
    ⟨hlo ⟨(τ, i), rfl⟩, by have := hhi ⟨(τ, i), rfl⟩; simp only at this; omega⟩
  have hle : lo ≤ hi + n := by
    obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
    have := hb τ ⟨0, by omega⟩
    omega
  have autC : (semistableBox p n lo (hi + n)).Aut True L ι wt := autS p n L ι wt lo (hi + n) hn bf deg hb
  have wt0 : (fun φ : L →+* ℂ => wt (φ.comp (IntermediateField.inclusion (le_refl L)).toRingHom)) = wt :=
    funext fun φ => rfl
  have boxCrystallineQuotientExists_holds : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → IsSemistableWeightsInRange n lo (hi + n) L P R' := fun P hP hl =>
    autC L (le_refl L) π'' R' Relation.ReflTransGen.refl A.conjSelfDual₂ (by rw [wt0]; exact hwt) A.att irr
      (fun P hP hl => by simpa [FramedDeformation.Lvl] using iw P hP hl) P hP hl
  let bd : Fld → ℕ := fun L' => Module.finrank ℚ (kp L') * (n * (n - 1) / 2)
  let tp : Fld → ℕ := fun L' => if FramedDeformation.RegAt L' R' then bd L' else bd L' - 1
  have main := pzc p n True L ι wt π'' R R' (semistableBox p n lo (hi + n)) tp sd p0 (SemistableIsoInvariance.box_inv p n lo (hi + n))
    (limS p n lo (hi + n) hle) autC (by
    intro B a r r' pr hε er er'
    obtain ⟨S, hS, eS⟩ := FramedDeformation.SecondBlockReduction₂.exists_isRep_toBlocks22 pr.fd pr.pos pr.gh er p0.rep
    obtain ⟨S', hS', eS'⟩ := FramedDeformation.SecondBlockReduction₂.exists_isRep_toBlocks22 pr.fd pr.pos pr.gh' er' p0.rep'
    obtain ⟨tq, atq, bq⟩ := atPS p n True L a ι r r' R R' S S' lo (hi + n) pr.fd pr.pos hle
      (fun P hP hl => (bf.ell P hP hl).1) pr.gh pr.gh' er er' (fun g hg => ⟨eS g hg, eS' g hg⟩)
      p0.rep p0.rep' hS hS'
      (fun g hg => ⟨p0.red g hg, FramedDeformation.SecondBlockReduction₂.red_eq fun i j => by
        rw [← eS g hg, ← eS' g hg]
        exact pr.cong g (AutomorphicRepresentationsGL.gal_anti pr.fd.1.le hg) (Sum.inr i) (Sum.inr j)⟩)
      (fun _ => ⟨n - 1, hε⟩) (fun P hP hl => ⟨rel P hP hl, boxCrystallineQuotientExists_holds P hP hl, fun h => absurd trivial h⟩)
    rw [if_pos trivial] at atq
    refine FramedDeformation.TowerRegularityDescent.localConditionAtPrime_mono atq fun L' tw' fd' => ?_
    obtain ⟨b1, b2⟩ := bq L' tw' fd'
    simp only [if_pos trivial] at b1 b2
    show tq L' ≤ if FramedDeformation.RegAt L' R' then bd L' else bd L' - 1
    split_ifs with hr
    · exact b1
    · have : tq L' < bd L' := lt_of_le_of_ne b1 fun e => hr (b2 e.ge)
      omega)
  have concl := main.2 fun L' _ _ => by
    show (if FramedDeformation.RegAt L' R' then bd L' else bd L' - 1) ≤ bd L'
    split_ifs <;> omega
  obtain ⟨π, cs, w, hat, -⟩ := concl
  exact ⟨L, nL, π, ext, ⟨cs.1, fun _ => cs, hat, aut.reg, fun j => by rw [(w _).2]; exact wm j⟩,
    fun h => False.elim h⟩

theorem liftOf2 : T.LiftOf2 := liftOf_of ResidueCardinalityBound.qqDeg

end SemistableCompatibility

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace SemistableCompatibility.OpenFieldResidualTrivial
variable {p n : ℕ} [Fact p.Prime]

theorem open_fld {K : Fld} [FiniteDimensional ℚ K] {Y : Type} [TopologicalSpace Y] {f : G → Y}
    (hf : ContinuousOn f (Gal K)) {O : Set Y} (hO : IsOpen O) (h1 : f 1 ∈ O) :
    ∃ N : Fld, K ≤ N ∧ FiniteDimensional ℚ N ∧ ∀ g ∈ Gal N, f g ∈ O := by
  have hm := (hf 1 (Gal K).one_mem).preimage_mem_nhdsWithin (hO.mem_nhds h1)
  obtain ⟨u, hu, hus⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hm
  obtain ⟨E, hE, hEu⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb u).1 hu
  refine ⟨K ⊔ E, le_sup_left, IntermediateField.finiteDimensional_sup K E, fun g hg => ?_⟩
  have hg' : g ∈ K.fixingSubgroup ⊓ E.fixingSubgroup := by
    rw [← IntermediateField.fixingSubgroup_sup]; exact hg
  exact hus ⟨hEu (Subgroup.mem_inf.1 hg').2, (Subgroup.mem_inf.1 hg').1⟩

theorem res_zero {x : Ol p} : IsLocalRing.residue (Ol p) x = 0 ↔ ‖(x : Ql p)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, ← PadicAlgCl.valuation_coe]
  exact_mod_cast Iff.rfl

theorem red_triv {K : Fld} [FiniteDimensional ℚ K] {r : Rep n (Ol p)} (hr : IsRep (Gal K) r) :
    ∃ N : Fld, K ≤ N ∧ FiniteDimensional ℚ N ∧ ∀ g ∈ Gal N, red r g = 1 := by
  have h1 : r 1 = 1 := by
    have e := hr.1 1 (Gal K).one_mem 1 (Gal K).one_mem
    rw [mul_one] at e
    exact (mul_eq_left.1 e.symm)
  let O : Set (Matrix (Fin n) (Fin n) (Ql p)) := ⋂ i, ⋂ j, {A | A i j - (1 : Matrix (Fin n) (Fin n) (Ql p)) i j ∈ Metric.ball (0 : Ql p) 1}
  have hO : IsOpen O := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => by
    have hc : Continuous fun A : Matrix (Fin n) (Fin n) (Ql p) => A i j - (1 : Matrix (Fin n) (Fin n) (Ql p)) i j :=
      (Continuous.matrix_elem continuous_id i j).sub continuous_const
    exact hc.isOpen_preimage _ Metric.isOpen_ball
  have hg1 : (gen r 1).val = 1 := by
    simp only [gen, h1, map_one, Units.val_one]
  obtain ⟨N, hKN, hN, hg⟩ := open_fld hr.2 hO (by
    simp only [O, Set.mem_iInter, Set.mem_ofPred_eq, hg1, sub_self, Metric.mem_ball, dist_self, zero_lt_one, implies_true])
  refine ⟨N, hKN, hN, fun g hgN => ?_⟩
  have hm := hg g hgN
  simp only [O, Set.mem_iInter, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] at hm
  ext i j
  have e : IsLocalRing.residue (Ol p) ((r g).val i j - (1 : Matrix (Fin n) (Fin n) (Ol p)) i j) = 0 := by
    rw [res_zero]
    have := hm i j
    simpa [gen, Matrix.one_apply, apply_ite] using this
  rw [map_sub, sub_eq_zero] at e
  simpa [red, Matrix.one_apply, apply_ite] using e

theorem scal_of {K : Fld} [FiniteDimensional ℚ K] {r : Rep n (Ol p)} (hr : IsRep (Gal K) r) :
    ∃ N : Fld, K ≤ N ∧ FiniteDimensional ℚ N ∧ ∀ N' : Fld, N ≤ N' → DeRhamReciprocity.Scal (Gal N') r := by
  obtain ⟨N, hKN, hN, hg⟩ := red_triv hr
  refine ⟨N, hKN, hN, fun N' hN' g hg' => ⟨1, ?_⟩⟩
  have : g ∈ Gal N := IntermediateField.fixingSubgroup_antitone hN' hg'
  rw [hg g this, Units.val_one, Matrix.charpoly_one, Fintype.card_fin, map_one]
end SemistableCompatibility.OpenFieldResidualTrivial
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace SemistableCompatibility.TraceZeroNoStableLine
variable {p : ℕ} [Fact p.Prime]

theorem mul_self_eq_neg_det_smul_of_trace_zero {X : Matrix (Fin 2) (Fin 2) (Ql p)} (h : X.trace = 0) : X * X = (-X.det) • (1 : Matrix (Fin 2) (Fin 2) (Ql p)) := by
  rw [Matrix.trace_fin_two] at h
  have h' : X 1 1 = -X 0 0 := by linear_combination h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h'] <;> ring

theorem det_sub {X : Matrix (Fin 2) (Fin 2) (Ql p)} (h : X.trace = 0) (l : Ql p) :
    (X - l • (1 : Matrix (Fin 2) (Fin 2) (Ql p))).det = X.det + l ^ 2 := by
  rw [Matrix.trace_fin_two] at h
  have h' : X 1 1 = -X 0 0 := by linear_combination h
  simp [Matrix.det_fin_two, h']; ring

theorem ker_prop {X : Matrix (Fin 2) (Fin 2) (Ql p)} (h0 : X ≠ 0) (hd : X.det = 0) :
    LinearMap.ker (Matrix.toLin' X) ≠ ⊥ ∧ LinearMap.ker (Matrix.toLin' X) ≠ ⊤ := by
  constructor
  · intro hb
    obtain ⟨v, hv, hXv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    apply hv
    have : v ∈ LinearMap.ker (Matrix.toLin' X) := by simpa using hXv
    rw [hb] at this; simpa using this
  · intro ht
    apply h0
    have : Matrix.toLin' X = 0 := LinearMap.ker_eq_top.1 ht
    simpa using congrArg LinearMap.toMatrix' this


theorem one_of_hom {N : Fld} {r : Rep 2 (Ql p)} (hH : IsHom (Gal N) r) : r 1 = 1 := by
  have e := hH 1 (Gal N).one_mem 1 (Gal N).one_mem
  rw [mul_one] at e
  exact mul_eq_left.1 e.symm

theorem comm_of {A : GL (Fin 2) (Ql p)} {X : Matrix (Fin 2) (Fin 2) (Ql p)} {c : Ql p}
    (e : A.val * X * A⁻¹.val = c • X) : A.val * X = c • (X * A.val) := by
  have := congrArg (· * A.val) e
  simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Matrix.smul_mul] at this
  exact this

theorem c_ne {A : GL (Fin 2) (Ql p)} {X : Matrix (Fin 2) (Fin 2) (Ql p)} {c : Ql p} (h0 : X ≠ 0)
    (e : A.val * X = c • (X * A.val)) : c ≠ 0 := by
  rintro rfl
  apply h0
  have := congrArg (A⁻¹.val * ·) e
  simpa [← Matrix.mul_assoc, Units.inv_mul] using this


theorem inv_comm {A : GL (Fin 2) (Ql p)} {X : Matrix (Fin 2) (Fin 2) (Ql p)} {c : Ql p} (hc : c ≠ 0)
    (e : A.val * X = c • (X * A.val)) : X * A.val = c⁻¹ • (A.val * X) := by
  rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem ker_inv {A : GL (Fin 2) (Ql p)} {Z : Matrix (Fin 2) (Fin 2) (Ql p)} {c : Ql p}
    (e : Z * A.val = c • (A.val * Z)) {v : Fin 2 → Ql p} (hv : v ∈ LinearMap.ker (Matrix.toLin' Z)) :
    A.val *ᵥ v ∈ LinearMap.ker (Matrix.toLin' Z) := by
  have hv' : Z *ᵥ v = 0 := by simpa using hv
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, e, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero, smul_zero]

theorem sq_one {A : GL (Fin 2) (Ql p)} {X : Matrix (Fin 2) (Fin 2) (Ql p)} {c : Ql p} (ht : X.trace = 0)
    (hd : X.det ≠ 0) (e : A.val * X * A⁻¹.val = c • X) : c = 1 ∨ c = -1 := by
  have h1 : (A.val * X * A⁻¹.val) * (A.val * X * A⁻¹.val) = A.val * (X * X) * A⁻¹.val := by
    simp only [Matrix.mul_assoc]; congr 1; rw [← Matrix.mul_assoc A⁻¹.val, Units.inv_mul, Matrix.one_mul]
  have h3 : A.val * ((-X.det) • (1 : Matrix (Fin 2) (Fin 2) (Ql p))) * A⁻¹.val = (-X.det) • 1 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv]
  rw [e, smul_mul_smul_comm, mul_self_eq_neg_det_smul_of_trace_zero ht, smul_smul, h3] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
  have hd' : -X.det ≠ 0 := neg_ne_zero.2 hd
  have : c * c = 1 := by
    have := mul_right_cancel₀ hd' (h2.trans (one_mul _).symm)
    exact this
  rcases mul_self_eq_one_iff.1 this with h | h
  · exact Or.inl h
  · exact Or.inr h


theorem ex_ent {X : Matrix (Fin 2) (Fin 2) (Ql p)} (h0 : X ≠ 0) : ∃ i j, X i j ≠ 0 := by
  by_contra h
  push Not at h
  exact h0 (Matrix.ext h)

theorem line_false {N : Fld} [FiniteDimensional ℚ N] {r : Rep 2 (Ql p)}
    (hH : IsHom (Gal N) r) (hc : ContinuousOn (fun g => (r g).val) (Gal N))
    (hI : ∀ N' : Fld, N ≤ N' → FiniteDimensional ℚ N' → Irr (Gal N') r)
    {X : Matrix (Fin 2) (Fin 2) (Ql p)} (h0 : X ≠ 0) (ht : X.trace = 0)
    (hX : ∀ g ∈ Gal N, ∃ c : Ql p, (r g).val * X * (r g)⁻¹.val = c • X) : False := by
  by_cases hd : X.det = 0
  · obtain ⟨hb, htop⟩ := ker_prop h0 hd
    rcases hI N le_rfl inferInstance (LinearMap.ker (Matrix.toLin' X)) (fun g hg v hv => by
      obtain ⟨c, e⟩ := hX g hg
      have e' := comm_of e
      exact ker_inv (inv_comm (c_ne h0 e') e') hv) with h | h
    · exact hb h
    · exact htop h
  · obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (-X.det) two_pos
    set Z := X - l • (1 : Matrix (Fin 2) (Fin 2) (Ql p)) with hZ
    have hZ0 : Z ≠ 0 := by
      intro h
      have hX : X = l • 1 := sub_eq_zero.1 h
      have : l = 0 := by
        have := ht; rw [hX, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at this
        simpa using this
      apply hd
      have h2 : -X.det = 0 := by rw [← hl, this]; ring
      exact neg_eq_zero.1 h2
    have hZd : Z.det = 0 := by rw [hZ, det_sub ht, hl]; ring
    obtain ⟨hb, htop⟩ := ker_prop hZ0 hZd
    obtain ⟨i₀, j₀, hij⟩ := ex_ent h0
    let f : G → Ql p := fun g => ((r g).val * X + X * (r g).val) i₀ j₀
    have hf : ContinuousOn f (Gal N) := by
      have hm : Continuous fun A : Matrix (Fin 2) (Fin 2) (Ql p) => (A * X + X * A) i₀ j₀ :=
        ((continuous_id.matrix_mul continuous_const).add (continuous_const.matrix_mul continuous_id)).matrix_elem i₀ j₀
      exact hm.comp_continuousOn hc
    have h2 : (2 : Ql p) * X i₀ j₀ ≠ 0 := mul_ne_zero two_ne_zero hij
    have hf1 : f 1 ∈ Metric.ball ((2 : Ql p) * X i₀ j₀) ‖(2 : Ql p) * X i₀ j₀‖ := by
      have : f 1 = 2 * X i₀ j₀ := by
        simp only [f, one_of_hom hH, Units.val_one, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply]; ring
      rw [this, Metric.mem_ball, dist_self]; exact norm_pos_iff.2 h2
    obtain ⟨N', hNN', hN', hfN⟩ := OpenFieldResidualTrivial.open_fld hf Metric.isOpen_ball hf1
    rcases hI N' hNN' hN' (LinearMap.ker (Matrix.toLin' Z)) (fun g hg v hv => by
      have hgN : g ∈ Gal N := IntermediateField.fixingSubgroup_antitone hNN' hg
      obtain ⟨c, e⟩ := hX g hgN
      have e' := comm_of e
      rcases sq_one ht hd e with rfl | rfl
      · refine ker_inv (c := 1) ?_ hv
        rw [one_smul, hZ, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, e', one_smul]
      · exfalso
        have hfg := hfN g hg
        have : f g = 0 := by
          simp only [f, e', neg_smul, one_smul, Matrix.add_apply, Matrix.neg_apply]; ring
        rw [this, Metric.mem_ball, dist_comm, dist_zero_right] at hfg
        exact lt_irrefl _ hfg) with h | h
    · exact hb h
    · exact htop h

end SemistableCompatibility.TraceZeroNoStableLine
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace SemistableCompatibility.TraceZeroBigImage
variable {p : ℕ} [Fact p.Prime]


def sl0 : Submodule (Ql p) (Matrix (Fin 2) (Fin 2) (Ql p)) := LinearMap.ker (Matrix.traceLinearMap (Fin 2) (Ql p) (Ql p))

theorem mem_traceZero_iff {X : Matrix (Fin 2) (Fin 2) (Ql p)} : X ∈ sl0 ↔ X.trace = 0 := by
  simp [sl0]

theorem finrank_traceZero : Module.finrank (Ql p) (sl0 (p := p)) = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 2) (Ql p) (Ql p))
  have hr : LinearMap.range (Matrix.traceLinearMap (Fin 2) (Ql p) (Ql p)) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Matrix.diagonal ![c, 0], ?_⟩
    simp
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_matrix, Module.finrank_self] at h
  simp only [Fintype.card_fin] at h
  change Module.finrank (Ql p) (LinearMap.ker (Matrix.traceLinearMap (Fin 2) (Ql p) (Ql p))) = 3
  omega


def trB : LinearMap.BilinForm (Ql p) (Matrix (Fin 2) (Fin 2) (Ql p)) :=
  (LinearMap.mul (Ql p) (Matrix (Fin 2) (Fin 2) (Ql p))).compr₂ (Matrix.traceLinearMap (Fin 2) (Ql p) (Ql p))

theorem traceForm_apply_eq_trace_mul (X Y : Matrix (Fin 2) (Fin 2) (Ql p)) : trB X Y = (X * Y).trace := rfl

theorem traceForm_isRefl : (trB (p := p)).IsRefl := fun X Y h => by
  rw [traceForm_apply_eq_trace_mul] at *; rwa [Matrix.trace_mul_comm]

theorem inf_traceForm_aux (W : Submodule (Ql p) (Matrix (Fin 2) (Fin 2) (Ql p))) : W ⊓ (trB (p := p)).orthogonal ⊤ = ⊥ := by
  rw [eq_bot_iff]
  intro X hX'
  have hX := (LinearMap.BilinForm.mem_orthogonal_iff).1 (Submodule.mem_inf.1 hX').2
  have h : ∀ Y : Matrix (Fin 2) (Fin 2) (Ql p), (Y * X).trace = 0 := fun Y => hX Y Submodule.mem_top
  have h00 := h !![1, 0; 0, 0]
  have h01 := h !![0, 0; 1, 0]
  have h10 := h !![0, 1; 0, 0]
  have h11 := h !![0, 0; 0, 1]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  simp at h00 h01 h10 h11
  rw [Submodule.mem_bot]
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

theorem finrank_perp (W : Submodule (Ql p) (Matrix (Fin 2) (Fin 2) (Ql p))) :
    Module.finrank (Ql p) W + Module.finrank (Ql p) ((trB (p := p)).orthogonal W) = 4 := by
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal traceForm_isRefl W
  rw [inf_traceForm_aux, finrank_bot, Module.finrank_matrix, Module.finrank_self] at h
  simpa using h


variable {N : Fld} [FiniteDimensional ℚ N] {r : Rep 2 (Ql p)}

omit [FiniteDimensional ℚ N] in
theorem inv_of_hom (hH : IsHom (Gal N) r) {g : G} (hg : g ∈ Gal N) : r g⁻¹ = (r g)⁻¹ := by
  have e := hH g hg g⁻¹ ((Gal N).inv_mem hg)
  rw [mul_inv_cancel, TraceZeroNoStableLine.one_of_hom hH] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem fin1_false (hH : IsHom (Gal N) r) (hc : ContinuousOn (fun g => (r g).val) (Gal N))
    (hI : ∀ N' : Fld, N ≤ N' → FiniteDimensional ℚ N' → Irr (Gal N') r)
    {U : Submodule (Ql p) (Matrix (Fin 2) (Fin 2) (Ql p))} (h1 : Module.finrank (Ql p) U = 1)
    (ht : ∀ X ∈ U, X.trace = 0) (hinv : ∀ g ∈ Gal N, ∀ X ∈ U, (r g).val * X * (r g)⁻¹.val ∈ U) : False := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 h1
  refine TraceZeroNoStableLine.line_false hH hc hI (X := v.1) (fun h => hv0 (Subtype.ext h)) (ht _ v.2) fun g hg => ?_
  obtain ⟨c, e⟩ := hv ⟨_, hinv g hg v.1 v.2⟩
  exact ⟨c, (congrArg Subtype.val e).symm⟩

theorem conj_tr (A : GL (Fin 2) (Ql p)) (X : Matrix (Fin 2) (Fin 2) (Ql p)) : (A.val * X * A⁻¹.val).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]

theorem adIrr (hH : IsHom (Gal N) r) (hc : ContinuousOn (fun g => (r g).val) (Gal N))
    (hI : ∀ N' : Fld, N ≤ N' → FiniteDimensional ℚ N' → Irr (Gal N') r) : DeRhamReciprocity.AdIrr (Gal N) r := by
  intro W ht hinv
  have hle : W ≤ sl0 := fun X hX => mem_traceZero_iff.2 (ht X hX)
  have h3 : Module.finrank (Ql p) W ≤ 3 := finrank_traceZero (p := p) ▸ Submodule.finrank_mono hle
  rcases (by omega : Module.finrank (Ql p) W = 0 ∨ Module.finrank (Ql p) W = 1 ∨
      Module.finrank (Ql p) W = 2 ∨ Module.finrank (Ql p) W = 3) with h | h | h | h
  · exact Or.inl (Submodule.finrank_eq_zero.1 h)
  · exact (fin1_false hH hc hI h ht hinv).elim
  · exfalso
    have hp2 : Module.finrank (Ql p) ((trB (p := p)).orthogonal W) = 2 := by have := finrank_perp W; omega
    set W' := (trB (p := p)).orthogonal W with hW'
    have h1in : (1 : Matrix (Fin 2) (Fin 2) (Ql p)) ∈ W' :=
      (LinearMap.BilinForm.mem_orthogonal_iff).2 fun n hn => by
        show trB n 1 = 0
        rw [traceForm_apply_eq_trace_mul, Matrix.mul_one]; exact ht n hn
    have h1out : (1 : Matrix (Fin 2) (Fin 2) (Ql p)) ∉ sl0 := by
      rw [mem_traceZero_iff, Matrix.trace_one, Fintype.card_fin]; norm_num
    have hlt : sl0 < sl0 ⊔ W' := lt_of_le_of_ne le_sup_left fun e => h1out (e ▸ Submodule.mem_sup_right h1in)
    have hgt := Submodule.finrank_lt_finrank_of_lt hlt
    have hle4 : Module.finrank (Ql p) (sl0 ⊔ W' : Submodule (Ql p) (Matrix (Fin 2) (Fin 2) (Ql p))) ≤ 4 := by
      have := Submodule.finrank_le (sl0 ⊔ W')
      rwa [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] at this
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (sl0 (p := p)) W'
    rw [finrank_traceZero] at hgt hs
    rw [hp2] at hs
    refine fin1_false hH hc hI (U := sl0 ⊓ W') (by omega) (fun X hX => mem_traceZero_iff.1 (Submodule.mem_inf.1 hX).1)
      fun g hg X hX => ?_
    obtain ⟨hX1, hX2⟩ := Submodule.mem_inf.1 hX
    refine Submodule.mem_inf.2 ⟨mem_traceZero_iff.2 ((conj_tr _ _).trans (mem_traceZero_iff.1 hX1)), ?_⟩
    refine (LinearMap.BilinForm.mem_orthogonal_iff).2 fun n hn => ?_
    show trB n _ = 0
    have hn' : (r g⁻¹).val * n * (r g⁻¹)⁻¹.val ∈ W := hinv g⁻¹ ((Gal N).inv_mem hg) n hn
    rw [inv_of_hom hH hg, inv_inv] at hn'
    have := (LinearMap.BilinForm.mem_orthogonal_iff).1 hX2 _ hn'
    change trB _ X = 0 at this
    rw [traceForm_apply_eq_trace_mul] at this ⊢
    rw [← this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  · right
    have e : W = sl0 := Submodule.eq_of_le_of_finrank_eq hle (h.trans finrank_traceZero.symm)
    intro X hX
    rw [e]; exact mem_traceZero_iff.2 hX


theorem hom_gen {H : Subgroup G} {r : Rep 2 (Ol p)} (h : IsHom H r) : IsHom H (gen r) := fun a ha b hb => by
  simp only [gen, h a ha b hb, map_mul]

theorem bigA_of_stronglyIrreducible {K : Fld} [FiniteDimensional ℚ K] {r : Rep 2 (Ol p)} (hr : IsRep (Gal K) r) (hs : DeRhamReciprocity.StrIrr K r) :
    DeRhamReciprocity.HasBigAdjointImage K r := by
  obtain ⟨N, hKN, hN, hsc⟩ := OpenFieldResidualTrivial.scal_of hr
  have hGN : Gal N ≤ Gal K := IntermediateField.fixingSubgroup_antitone hKN
  refine ⟨le_rfl, N, hKN, hN, adIrr (fun a ha b hb => hom_gen hr.1 a (hGN ha) b (hGN hb))
    (hr.2.mono fun g hg => hGN hg) fun N' h1 h2 => hs N' (hKN.trans h1) h2, hsc N le_rfl⟩

end SemistableCompatibility.TraceZeroBigImage
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.ComplexConjPairingPolarisation
variable {p : ℕ} [Fact p.Prime]
variable {k : Fld} [NumberField k] [NumberField.IsCMField k] {c : G}

theorem c_mem (hc : AutomorphicRepresentationsGL.IsCx c) {y : Qb} (hy : y ∈ k) : c y ∈ k := by
  rw [← AutomorphicRepresentationsGL.La.cc_eq hc ⟨y, hy⟩]; exact SetLike.coe_mem _

theorem cc (hc : AutomorphicRepresentationsGL.IsCx c) (y : Qb) : c (c y) = y := by
  have := DFunLike.congr_fun (AutomorphicRepresentationsGL.La.complexConjugation_sq hc) y; simpa using this

theorem complexConj_mul_mul_mem_gal₂ (hc : AutomorphicRepresentationsGL.IsCx c) {g : G} (hg : g ∈ Gal k) : c * g * c ∈ Gal k := by
  simp only [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro y hy
  simp only [AlgEquiv.mul_apply]
  rw [hg _ (c_mem hc hy), cc hc]

theorem cc'_mem {c' : G} (hc : AutomorphicRepresentationsGL.IsCx c) (hc' : AutomorphicRepresentationsGL.IsCx c') : c * c' ∈ Gal k := by
  simp only [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  simp only [AlgEquiv.mul_apply]
  rw [← AutomorphicRepresentationsGL.La.cc_eq hc' ⟨y, hy⟩, ← AutomorphicRepresentationsGL.La.cc_eq hc, NumberField.IsCMField.complexConj_apply_apply]

theorem cyclotomicChar_complexConj_mul_mul (hc : AutomorphicRepresentationsGL.IsCx c) (g : G) : eps p (c * g * c) = eps p g := by
  rw [LocalLiftingRing.B.eps_mul, LocalLiftingRing.B.eps_mul, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hc]; ring

theorem eps_ne (g : G) : eps p g ≠ 0 := by
  intro h
  have e := LocalLiftingRing.B.eps_mul (l := p) g g⁻¹
  rw [mul_inv_cancel, h, zero_mul] at e
  have : eps p (1 : G) = 1 := by
    have e1 : (1 : G).toRingEquiv = 1 := rfl
    simp [eps, e1]
  rw [this] at e; exact one_ne_zero e

def IsConjugatePairing (k : Fld) (c : G) (ρ : Rep 2 (Ql p)) (Y : Matrix (Fin 2) (Fin 2) (Ql p)) : Prop :=
  ∀ g ∈ Gal k, eps p g • ((ρ g).valᵀ * Y * (ρ (c * g * c)).val) = Y

theorem pairing_inv_of_conjugate_dual_relation {ρ : Rep 2 (Ql p)} (hc : AutomorphicRepresentationsGL.IsCx c) {X : GL (Fin 2) (Ql p)}
    (h : ∀ g ∈ Gal k, eps p g ^ (2 - 1) • ((ρ (c * g * c⁻¹)).val * X.val * (ρ g).valᵀ) = X.val) :
    IsConjugatePairing k c ρ X⁻¹.val := by
  intro g hg
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_left (AutomorphicRepresentationsGL.La.complexConjugation_sq hc)
  have e := h g hg
  rw [hci, pow_one] at e
  set A := (ρ g).val
  set B := (ρ (c * g * c)).val
  have h1 : (eps p g • (X⁻¹.val * B * X.val)) * Aᵀ = 1 := by
    calc (eps p g • (X⁻¹.val * B * X.val)) * Aᵀ = X⁻¹.val * (eps p g • (B * X.val * Aᵀ)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = 1 := by rw [e, Units.inv_mul]
  have h2 : Aᵀ * (eps p g • (X⁻¹.val * B * X.val)) = 1 := mul_eq_one_comm.1 h1
  calc eps p g • (Aᵀ * X⁻¹.val * B) = (Aᵀ * (eps p g • (X⁻¹.val * B * X.val))) * X⁻¹.val := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = X⁻¹.val := by rw [h2, Matrix.one_mul]

theorem conj_conj_of_isCx (hc : AutomorphicRepresentationsGL.IsCx c) (g : G) : c * (c * g * c) * c = g := by
  have h := AutomorphicRepresentationsGL.La.complexConjugation_sq hc
  calc c * (c * g * c) * c = (c * c) * g * (c * c) := by simp only [mul_assoc]
    _ = g := by rw [h, one_mul, mul_one]

theorem isConjugatePairing_transpose {ρ : Rep 2 (Ql p)} (hc : AutomorphicRepresentationsGL.IsCx c) {Y : Matrix (Fin 2) (Fin 2) (Ql p)} (h : IsConjugatePairing k c ρ Y) :
    IsConjugatePairing k c ρ Yᵀ := by
  intro g hg
  have e := h (c * g * c) (complexConj_mul_mul_mem_gal₂ hc hg)
  rw [conj_conj_of_isCx hc, cyclotomicChar_complexConj_mul_mul hc] at e
  have e' := congrArg Matrix.transpose e
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at e'
  rw [Matrix.mul_assoc]; exact e'


theorem commute_inv_mul_transpose_of_pairing {ρ : Rep 2 (Ql p)} {Y : Matrix (Fin 2) (Fin 2) (Ql p)} (hY : IsUnit Y.det)
    (h1 : IsConjugatePairing k c ρ Y) (h2 : IsConjugatePairing k c ρ Yᵀ) {g : G} (hg : g ∈ Gal k) :
    (ρ (c * g * c)).val * (Y⁻¹ * Yᵀ) = (Y⁻¹ * Yᵀ) * (ρ (c * g * c)).val := by
  have e1 := h1 g hg
  have e2 := h2 g hg
  set A := (ρ g).val
  set B := (ρ (c * g * c)).val
  have k1 : Aᵀ * (Y * B * (Y⁻¹ * Yᵀ)) = Aᵀ * (Yᵀ * B) := by
    apply smul_right_injective _ (eps_ne (p := p) g)
    simp only
    calc eps p g • (Aᵀ * (Y * B * (Y⁻¹ * Yᵀ))) = (eps p g • (Aᵀ * Y * B)) * (Y⁻¹ * Yᵀ) := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = Yᵀ := by rw [e1, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hY, Matrix.one_mul]
      _ = eps p g • (Aᵀ * (Yᵀ * B)) := by rw [← Matrix.mul_assoc, e2]
  have hA : (ρ g)⁻¹.valᵀ * Aᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have k2 : Y * B * (Y⁻¹ * Yᵀ) = Yᵀ * B := by
    have := congrArg ((ρ g)⁻¹.valᵀ * ·) k1
    simpa only [← Matrix.mul_assoc, hA, Matrix.one_mul] using this
  have k3 : Y * (B * (Y⁻¹ * Yᵀ)) = Y * ((Y⁻¹ * Yᵀ) * B) := by
    rw [← Matrix.mul_assoc, k2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hY, Matrix.one_mul]
  have := congrArg (Y⁻¹ * ·) k3
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hY, Matrix.one_mul] using this

theorem schur {H : Subgroup G} {ρ : Rep 2 (Ql p)} (hI : Irr H ρ) {Z : Matrix (Fin 2) (Fin 2) (Ql p)}
    (hZ : ∀ h ∈ H, (ρ h).val * Z = Z * (ρ h).val) : ∃ l : Ql p, Z = l • 1 := by
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root (C 1 * X ^ 2 + C (-Z.trace) * X + C Z.det)
    (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
  have hd : (Z - l • (1 : Matrix (Fin 2) (Fin 2) (Ql p))).det = 0 := by
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at hl
    rw [Matrix.det_fin_two] at ⊢ hl
    rw [Matrix.trace_fin_two] at hl
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero, sub_zero]
    linear_combination hl
  refine ⟨l, ?_⟩
  set M := Z - l • (1 : Matrix (Fin 2) (Fin 2) (Ql p)) with hM
  rcases hI (LinearMap.ker (Matrix.toLin' M)) (fun h hh v hv => by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
      have hMA : M * (ρ h).val = (ρ h).val * M := by
        rw [hM, Matrix.sub_mul, Matrix.mul_sub, hZ h hh, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hMA, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_zero]) with h | h
  · exfalso
    obtain ⟨v, hv, hXv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    apply hv
    have : v ∈ LinearMap.ker (Matrix.toLin' M) := by rw [LinearMap.mem_ker, Matrix.toLin'_apply]; exact hXv
    rw [h] at this; simpa using this
  · have : Matrix.toLin' M = 0 := LinearMap.ker_eq_top.1 h
    have := congrArg LinearMap.toMatrix' this
    simp only [LinearMap.toMatrix'_toLin', map_zero] at this
    exact sub_eq_zero.1 this


theorem sign_of {ρ : Rep 2 (Ql p)} (hc : AutomorphicRepresentationsGL.IsCx c) (hI : Irr (Gal k) ρ) {Y : Matrix (Fin 2) (Fin 2) (Ql p)}
    (hY : Y.det ≠ 0) (h : IsConjugatePairing k c ρ Y) : ∃ s : ℤˣ, Yᵀ = ((s : ℤ) : Ql p) • Y := by
  have hu : IsUnit Y.det := isUnit_iff_ne_zero.2 hY
  obtain ⟨l, hl⟩ := schur hI (Z := Y⁻¹ * Yᵀ) fun g hg => by
    have := commute_inv_mul_transpose_of_pairing hu h (isConjugatePairing_transpose hc h) (complexConj_mul_mul_mem_gal₂ hc hg)
    rwa [conj_conj_of_isCx hc] at this
  have e1 : Yᵀ = l • Y := by
    have := congrArg (Y * ·) hl
    simpa only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
      using this
  have e2 : Y = (l * l) • Y := by
    have := congrArg Matrix.transpose e1
    rw [Matrix.transpose_transpose, Matrix.transpose_smul, e1, smul_smul] at this
    exact this
  have hY0 : Y ≠ 0 := fun h0 => hY (by rw [h0]; simp)
  have hl2 : l * l = 1 := by
    by_contra hne
    apply hY0
    have : ((l * l) - 1) • Y = 0 := by rw [sub_smul, ← e2, one_smul, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  rcases mul_self_eq_one_iff.1 hl2 with h1 | h1
  · exact ⟨1, by rw [e1, h1]; simp⟩
  · exact ⟨-1, by rw [e1, h1]; simp⟩

theorem eps_cc {c' : G} (hc : AutomorphicRepresentationsGL.IsCx c) (hc' : AutomorphicRepresentationsGL.IsCx c') : eps p (c * c') = 1 := by
  rw [LocalLiftingRing.B.eps_mul, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hc, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hc']; ring

theorem exists_sign_polarized_of_irreducible {r : Rep 2 (Ol p)} (hH : IsHom (Gal k) (gen r)) (hcsd : UnitarySimilitudeShimura.IsConjugateSelfDual k r) (hI : Irr (Gal k) (gen r)) :
    ∃ ε : ℤˣ, SemistableCompatibility.HasPairingOfSign k 1 ε r := by
  obtain ⟨c₀, hc₀⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  obtain ⟨X₀, hX₀⟩ := hcsd c₀ hc₀
  have hP₀ : IsConjugatePairing k c₀ (gen r) X₀⁻¹.val := pairing_inv_of_conjugate_dual_relation hc₀ hX₀
  have hd₀ : X₀⁻¹.val.det ≠ 0 := (Matrix.isUnits_det_units X₀⁻¹).ne_zero
  obtain ⟨s, hs⟩ := sign_of hc₀ hI hd₀ hP₀
  refine ⟨s, fun c hc => ?_⟩
  set Y := X₀⁻¹.val
  set ρ := gen r
  have obj52 := AutomorphicRepresentationsGL.La.complexConjugation_sq hc₀
  have csq := AutomorphicRepresentationsGL.La.complexConjugation_sq hc
  set h := c₀ * c with hh
  have hmem : h ∈ Gal k := cc'_mem hc₀ hc
  have hmem' : c * c₀ ∈ Gal k := cc'_mem hc hc₀
  have eh : eps p h = 1 := eps_cc hc₀ hc
  have kh : (ρ h).valᵀ * Y = Y * (ρ h).val := by
    have e := hP₀ h hmem
    have g1 : c₀ * h * c₀ = c * c₀ := by
      rw [hh, ← mul_assoc, obj52, one_mul]
    rw [eh, one_smul, g1] at e
    have g2 : (ρ (c * c₀)).val * (ρ h).val = 1 := by
      rw [← Units.val_mul, ← hH _ hmem' _ hmem, hh]
      have : c * c₀ * (c₀ * c) = 1 := by rw [mul_assoc, ← mul_assoc c₀, obj52, one_mul, csq]
      rw [this, TraceZeroNoStableLine.one_of_hom hH, Units.val_one]
    calc (ρ h).valᵀ * Y = (ρ h).valᵀ * Y * ((ρ (c * c₀)).val * (ρ h).val) := by rw [g2, Matrix.mul_one]
      _ = Y * (ρ h).val := by rw [← Matrix.mul_assoc, e]
  refine ⟨(ρ h).valᵀ * Y, ?_, ?_, fun g hg => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.smul_mul, kh]
  · rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (Matrix.isUnits_det_units (ρ h)).ne_zero hd₀
  · have hu : h * g ∈ Gal k := mul_mem hmem hg
    have g3 : c * g * c = (c₀ * (h * g) * c₀) * h := by
      rw [hh]
      calc c * g * c = (c₀ * c₀) * c * g * ((c₀ * c₀) * c) := by rw [obj52, one_mul]
        _ = c₀ * (c₀ * c * g) * c₀ * (c₀ * c) := by simp only [mul_assoc]
    have e := hP₀ (h * g) hu
    rw [LocalLiftingRing.B.eps_mul, eh, one_mul, hH _ hmem _ hg, Units.val_mul, Matrix.transpose_mul] at e
    show eps p g ^ (1 : ℤ) • ((ρ g).valᵀ * ((ρ h).valᵀ * Y) * (ρ (c * g * c)).val) = (ρ h).valᵀ * Y
    rw [zpow_one, g3, hH _ (complexConj_mul_mul_mem_gal₂ hc₀ hu) _ hmem, Units.val_mul]
    calc eps p g • ((ρ g).valᵀ * ((ρ h).valᵀ * Y) * ((ρ (c₀ * (h * g) * c₀)).val * (ρ h).val))
        = (eps p g • ((ρ g).valᵀ * (ρ h).valᵀ * Y * (ρ (c₀ * (h * g) * c₀)).val)) * (ρ h).val := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (ρ h).valᵀ * Y := by rw [e, kh]

end SemistableCompatibility.ComplexConjPairingPolarisation
end
end
section

open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility
theorem stAut_of (hA : T.MatchingOfSplitPlaces) (hG : NonPolarizableAndCovers.GeoPol2) (I : SpectralInputs) : T.StAut := by
  intro k _ _ p _ ι w m l D Y lam α r P bf mu hw hm hl irr sphY off bc gd si
  have fdk : FiniteDimensional ℚ k := inferInstance
  have rep := gd.rep
  have hI : Irr (Gal k) (gen r) := si k le_rfl fdk
  obtain ⟨ε, hε⟩ := ComplexConjPairingPolarisation.exists_sign_polarized_of_irreducible (TraceZeroBigImage.hom_gen rep.1) gd.conjSelfDual₂ hI
  have ae := SteinbergAutomorphicWeights.splitAe I D irr off bc ι gd.attachedAtPlaces
  have att : AutomorphyLifting.E.IsAttachedHalfExponent P ι (AutomorphyLifting.E.hf 2) r := hA k p ι 2 P l.a r (by norm_num) bc.1 bc.2.1 rep gd.ss ae
  have wt : P.Wt l.a := bc.1.2.2
  have rc : P.IsRegularAlgebraicConjSelfDual := ⟨⟨_, wt⟩, bc.1.2.1⟩
  exact ⟨ε, P, ⟨⟨bc.1.1, inferInstance, bc.1.2.1⟩, att, SteinbergAutomorphicWeights.isRegularHodgeTate_steinbergWeights m, fun j => SteinbergAutomorphicWeights.infinitesimalCharacter_eq_map_steinbergWeights ι hl wt j⟩, TraceZeroBigImage.bigA_of_stronglyIrreducible rep si, hε,
    SteinbergAutomorphicWeights.deRham_steinberg_weight hG ι hl rc wt (SteinbergAutomorphicWeights.atP_of_attached_semisimple ι att gd.ss), SteinbergAutomorphicWeights.sphAway I bf.fd D irr off bc⟩
end SemistableCompatibility
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace SemistableCompatibility.AutomorphyAscentChain
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

theorem polTr_of {k K : Fld} (hKk : Gal K ≤ Gal k) (ι : Ql p ≃+* ℂ) {ρ : DworkFamily.St.Rep p 3} (hρ : DworkFamily.St.IsRep K ρ)
    (polarization_condition : RegularReciprocity.IsSymmetricPairingPolarised k ρ) : RegularReciprocity.PolTr K ι 2 1 ρ := by
  intro c hc g hg
  obtain ⟨X, -, hX⟩ := polarization_condition c hc
  have h := hX g (hKk hg)
  have e0 : DworkFamily.St.eps p g ≠ 0 := SemistableCompatibility.SymmetricSquarePolarisation.eps_ne g
  set t : Ql p := (DworkFamily.St.eps p g)⁻¹ ^ (3 - 1) with ht
  have tne : t ≠ 0 := pow_ne_zero _ (inv_ne_zero e0)
  have h' : t⁻¹ • ((ρ g).valᵀ * X.val * (ρ (c * g * c)).val) = X.val := by
    rw [h, smul_smul, inv_mul_cancel₀ tne, one_smul]
  have hXd : X.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit |>.ne_zero
  have hB := SemistableCompatibility.EmbeddingTwistCrystalline.pair_solve (inv_ne_zero tne) hXd h'
  have hinv : (ρ g)⁻¹ = ρ g⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_ |>.symm
    rw [← hρ.1 _ ((DworkFamily.St.Gal K).inv_mem hg) _ hg, inv_mul_cancel]
    have e := hρ.1 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    rw [one_mul] at e
    exact (mul_left_cancel (a := ρ 1) (by rw [mul_one, ← e])).symm
  simp only [RegularReciprocity.trc]
  rw [hB, inv_inv, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ (Ne.isUnit hXd), Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_transpose, hinv]
  simp [ht, smul_eq_mul, zpow_neg, zpow_ofNat]

theorem unr_up {k L : Fld} {n : ℕ} {r : Rep n (Ol p)} (h : AutomorphyLifting.UnrAe k r) (le : k ≤ L) : AutomorphyLifting.UnrAe L r := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun P hP ho g hg => hB P hP ho g ⟨hg.1, CharactersWithLocalConditions.Gal_anti le hg.2⟩⟩

theorem le_of_chain {F L : Fld} (h : DeRhamReciprocity.Chain F L) : F ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.1

theorem up_aut (T : DeRhamReciprocity.SharedTransferHypotheses) (ι : Ql p ≃+* ℂ) {k : Fld} [NumberField k] {m : ℕ} {r : Rep 2 (Ol p)}
    (hr : IsRep (Gal k) r) (hu : AutomorphyLifting.UnrAe k r) (hb : DeRhamReciprocity.HasBigAdjointImage k r) (polarization_condition : RegularReciprocity.IsSymmetricPairingPolarised k (gen (SemistableCompatibility.SymmetricSquarePolarisation.symSquareRep r)))
    {L : Fld} (hL : RegularReciprocity.IsCMNumberField₂ L) (hkL : k ≤ L) (s : RegularReciprocity.W0.C L) (w : ℤ)
    (hmt : RegularReciprocity.World.FrobeniusSatakeMatch (W := RegularReciprocity.W0) ι {s} w (gen (SemistableCompatibility.SymmetricSquarePolarisation.symSquareRep r)))
    (hwt : RegularReciprocity.World.WtI (W := RegularReciprocity.W0) ι {s} w (SemistableCompatibility.SymmetricWeightsRegular.muSym p m))
    (hsph : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → RegularReciprocity.W0.sph s P) :
    ∃ (K : Fld) (_ : NumberField K) (π : AutomorphicRepresentationsGL.Cusp K (Fin 3)), PolarisedDeformation.Fd K ∧ k ≤ K ∧
      DeRhamReciprocity.Aut K ι w (SemistableCompatibility.SymmetricWeightsRegular.muSym p m) (SemistableCompatibility.SymmetricSquarePolarisation.symSquareRep r) π ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PolarisedDeformation.Sph π P := by
  set S := SemistableCompatibility.SymmetricSquarePolarisation.symSquareRep r with hS
  have laws := T.win.laws
  have cal := T.win.calc'
  have fk : FiniteDimensional ℚ k := inferInstance
  obtain ⟨nL, cL⟩ := hL
  have fL : FiniteDimensional ℚ L := inferInstance
  have niceL : RegularReciprocity.Nice L := ⟨nL, Or.inr cL⟩
  obtain ⟨K, fdK, chLK, -⟩ := DeRhamReciprocity.fdUp_holds L L ⟨nL, cL⟩ fL
    ⟨le_rfl, fun g hg h hh => (Gal L).mul_mem ((Gal L).mul_mem hg hh) ((Gal L).inv_mem hg)⟩
  have hLK : L ≤ K := le_of_chain chLK
  have hkK : k ≤ K := hkL.trans hLK
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  letI nK : NumberField K := { to_finiteDimensional := fK }
  have niceK := DeRhamReciprocity.CharacterWeightRegularity.nice_of_fd T fdK
  have regS : DworkFamily.IsRegularHodgeTate 3 (SemistableCompatibility.SymmetricWeightsRegular.muSym p m) := fun j => SemistableCompatibility.SymmetricWeightsRegular.muSym_nodup m j
  obtain ⟨A', hBC⟩ := laws.bc L K niceL niceK hLK {s}
  have repSk : IsRep (Gal k) S := SemistableCompatibility.SymmetricSquarePolarisation.sym2_rep hr
  have unrSk : AutomorphyLifting.UnrAe k S := SemistableCompatibility.SymmetricSquarePolarisation.sym2_unr hu
  have bL := (T.brG p 3 L fL).1 S
  have bK := (T.brG p 3 K fK).1 S
  have repL := bL.1.mp (SemistableCompatibility.CrystallineSymmetricLocal.rep_le repSk hkL)
  have unrL := bL.2.1.mp (unr_up unrSk hkL)
  have repK' : IsRep (Gal K) S := SemistableCompatibility.CrystallineSymmetricLocal.rep_le repSk hkK
  have unrK' : AutomorphyLifting.UnrAe K S := unr_up unrSk hkK
  have repK := bK.1.mp repK'
  have unrK := bK.2.1.mp unrK'
  have cmL := cal.m L niceL p ι 3 {s} w (gen S) repL unrL
  have mtA' : RegularReciprocity.World.FrobeniusSatakeMatch (W := RegularReciprocity.W0) ι A' w (gen S) := ((cmL.2 hmt).2.2.2.1 K A' niceK hLK).mp hBC
  have infA' : ∀ j, RegularReciprocity.World.isobaricInfinityType (W := RegularReciprocity.W0) A' j = RegularReciprocity.World.isobaricInfinityType (W := RegularReciprocity.W0) {s} j :=
    laws.baseChangeInput L K niceL niceK hLK {s} A' hBC
  have algA' : RegularReciprocity.World.Alg (W := RegularReciprocity.W0) A' w := fun j z hz => by
    rw [infA'] at hz; exact DeRhamReciprocity.CharacterWeightRegularity.alg_of_wt hwt j z hz
  have regA' : RegularReciprocity.World.Reg (W := RegularReciprocity.W0) A' := fun j => by
    rw [infA']; exact DeRhamReciprocity.CharacterWeightRegularity.reg_of_wt hwt regS j
  have obj601 := (((cal.a K niceK).1 A').2.2.2.2.2.1 w algA').1
  have sgn : RegularReciprocity.IsConstantSignCharacter K 1 := ((T.brG p 3 K fK).2.2.1 fdK).2.1
  have cmK := cal.m K niceK p ι 3 A' w (gen S) repK unrK
  have ptr := polTr_of (CharactersWithLocalConditions.Gal_anti hkK) ι repK polarization_condition
  have polF := ((cmK.2 mtA').2.2.2.2.2.2.2.2.2 2 1 sgn (by norm_num) obj601 ptr).2
  have irrK := bK.2.2.1.mp (SemistableCompatibility.SymmetricSquarePolarisation.irrSym T fk fK hkK hr hb)
  obtain ⟨π', rfl⟩ := (T.win.cusp p ι True laws.gal K A' w niceK algA' regA' fun _ => ⟨1, sgn, polF⟩).2 3 (gen S)
    (by norm_num) repK unrK irrK mtA'
  have hrk : RegularReciprocity.W0.rk π' = 3 := by
    have := (cmK.2 mtA').1
    simpa [RegularReciprocity.World.rank] using this
  obtain ⟨π, hn, u, rfl⟩ := (T.brA laws p 3 ι K niceK).1 π' hrk
  obtain ⟨-, hsph', hinf', hcsd', hatt'⟩ := (T.brA laws p 3 ι K niceK).2 π hn u
  refine ⟨K, nK, π, fdK, hkK, ⟨(hcsd' fdK).2 polF, (hatt' w S).2 ⟨repK', unrK', mtA'⟩, regS, fun j => ?_⟩,
    fun P hP hp => ?_⟩
  · rw [hinf']
    have h1 := infA' (ι.toRingHom.comp j)
    rw [hwt j] at h1
    simpa [RegularReciprocity.World.isobaricInfinityType] using h1
  · have := (laws.bcx L K niceL niceK hLK {s} _ hBC P hP (fun x hx => by
      rw [Multiset.mem_singleton] at hx; subst hx; exact hsph P hP hp)).1
    exact (hsph' P).2 (this _ (Multiset.mem_singleton_self _))

end
end SemistableCompatibility.AutomorphyAscentChain
end
section

open scoped NumberField Matrix Classical Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula

namespace SemistableCompatibility
namespace PlacesOverPrime
noncomputable section
set_option linter.unusedSectionVars false

theorem mem_p {k : Fld} [NumberField k] {p : ℕ} {w : Pl k} (hw : w ∈ ovP k p) (v : UnitarySimilitudeShimura.Over k w) :
    (p : Zb) ∈ v.P := by
  have h : (p : 𝓞 k) ∈ w.asIdeal := hw
  rw [v.ov, Ideal.mem_comap, map_natCast] at h
  exact h

theorem same_over {k : Fld} [NumberField k] {w : Pl k} (v v' : UnitarySimilitudeShimura.Over k w) : Same k v.P v'.P := by
  have := v.max.isPrime; have := v'.max.isPrime
  exact CharactersWithLocalConditions.trans_primes k v.P v'.P (v.ov.symm.trans v'.ov)

theorem samePlace_maximalReal_trans {k : Fld} {P₀ P₁ P₂ : Ideal Zb} (h1 : Same k P₀ P₁) (h2 : Same (PolarisedDeformation.kp k) P₁ P₂) :
    Same (PolarisedDeformation.kp k) P₀ P₂ := by
  obtain ⟨g, hg, rfl⟩ := h1
  obtain ⟨g', hg', rfl⟩ := h2
  refine ⟨g' * g, (Gal (PolarisedDeformation.kp k)).mul_mem hg' (CharactersWithLocalConditions.Gal_anti inf_le_left hg), by rw [smul_smul]⟩

theorem absNorm_gt {k : Fld} [NumberField k] (w : Pl k) : 1 < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact w.isPrime.ne_top
  omega

theorem residueCard_eq_absNorm₂ {k : Fld} [NumberField k] (w : Pl k) : UnitarySimilitudeShimura.qw w = Ideal.absNorm w.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl

theorem one_lt_norm_residueCard {k : Fld} [NumberField k] (w : Pl k) : 1 < ‖((SymplecticTransfer.qv w : ℝ) : ℂ)‖ := by
  have := absNorm_gt w
  have h : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by exact_mod_cast this
  have e : SymplecticTransfer.qv w = (Ideal.absNorm w.asIdeal : ℝ) := rfl
  rw [Complex.norm_real, Real.norm_eq_abs, e, abs_of_pos (by linarith)]
  exact h

theorem hp_two {k : Fld} [NumberField k] [IsCMField k] (w : Pl k) (α : Fin 2 → ℂ) :
    NormalizedHeckePolynomial 2 w (Finset.univ.val.map α) = (X - C (((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (((2 : ℂ) - 1) / 2) * α 0)) *
      (X - C (((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (((2 : ℂ) - 1) / 2) * α 1)) := by
  simp [UnitaryTraceFormula.NormalizedHeckePolynomial, Fin.univ_val_map, List.ofFn_succ]

end
end PlacesOverPrime

theorem stN_of (hPA : RegularReciprocity.W0.PotentialAutomorphyPolarised .pcr) (T : DeRhamReciprocity.SharedTransferHypotheses) (hM : SemistableCompatibility.T.SphericalCrystallinePure) (hLS : SemistableCompatibility.T.SemistableLocalLaws) : SemistableCompatibility.T.StN := by
  intro k _ _ p _ ι w m a lam α r ε π hBf hMu hw hm hα hSt hAut hBig hPol hDr hSph v j hj R N hWD hN
  subst hN
  have hL := PadicHodge.local_admissibility_laws p
  have hW : PadicHodge.T.WeilDeligneProperties p := PadicHodge.weilDeligne_laws (p := p)
  have hT := PadicHodge.trans p
  have hLWD := (hLS p).2.1
  have hSym := (hLS p).2.2.2.2.2.1
  have hr := hSt.rep
  have hFd := hBf.fd
  have fk : FiniteDimensional ℚ k := inferInstance
  have hunr : AutomorphyLifting.UnrAe k r :=
    ((((T.brA T.win.laws p 2 ι k (DeRhamReciprocity.CharacterWeightRegularity.nice_of_fd T hFd)).2 π (by norm_num) hAut.conjSelfDual₂.1).2.2.2.2 1 r).1
      hAut.att).2.1
  have hIrr : Irr (Gal k) (gen r) :=
    (T.jd1 T.jd0 p 2 0 k r (DeRhamReciprocity.N.SeparationPolynomial.rankZeroRep p) fk hr (DeRhamReciprocity.N.SeparationPolynomial.isRep_rankZeroRep _) hBig).2.1 k le_rfl fk
  have hC0 : PadicHodge.Crys (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) := SemistableCompatibility.CrystallineSymmetricLocal.crys_w hW hWD ((hSt.sst v).1.2 j hj)
  have hcr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧
      ∀ j', PadicHodge.Ind j' P → PadicHodge.Crys (PadicHodge.localGaloisComap j' k' P) (PadicHodge.localPullbackRep j' r) := by
    intro P hP hp
    by_cases hS : ∃ v' : UnitarySimilitudeShimura.Over k w, Same (PolarisedDeformation.kp k) v'.P P
    · obtain ⟨v', hv'⟩ := hS
      exact ⟨k, le_rfl, fk, SemistableCompatibility.CrystallineSymmetricLocal.crys_near hL hT hFd.1 hr hPol hj hC0
        (PlacesOverPrime.samePlace_maximalReal_trans (PlacesOverPrime.same_over v v') hv')⟩
    · have hsph := hSph P hP v fun h => hS ⟨v, h⟩
      exact SemistableCompatibility.CrystallineSymmetricLocal.crys_far hT hW hL hr hP hp fun j' hj' =>
        hM p 2 ι k 1 (stW p m) r π (by norm_num) hFd hAut hIrr P hP hp hsph j' hj'
  have hpcr := SemistableCompatibility.CrystallineSymmetricLocal.symSq_potentiallyCrystalline_with_weights hSym hr hDr hcr
  have hrg := SemistableCompatibility.SymmetricWeightsRegular.regGeom T hr hunr hpcr
  have hii := SemistableCompatibility.SymmetricSquarePolarisation.irrInf T fk fk le_rfl hr hBig
  have hp0 := SemistableCompatibility.SymmetricSquarePolarisation.polarized_symSquareRep hPol
  obtain ⟨L, hL', hkL, s, w', hmt, hwt, hsph⟩ := SemistableCompatibility.SymmetricWeightsRegular.exists_potentially_automorphic_extension hPA ι hMu hrg hii hp0
  obtain ⟨K, nK, πK, fdK, hkK, autK, sphK⟩ := SemistableCompatibility.AutomorphyAscentChain.up_aut T ι hr hunr hBig hp0 hL' hkL s w' hmt hwt hsph
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  have hpv := PlacesOverPrime.mem_p hw v
  have hPure := hM p 3 ι K w' (SemistableCompatibility.SymmetricWeightsRegular.muSym p m) (SemistableCompatibility.SymmetricSquarePolarisation.symSquareRep r) πK (by norm_num) fdK autK
    (SemistableCompatibility.SymmetricSquarePolarisation.irrSym T fk fK hkK hr hBig) v.P v.max hpv (sphK v.P v.max hpv) j hj
  have hKk : PadicHodge.localGaloisComap j K v.P ≤ PadicHodge.localGaloisComap j k v.P := Subgroup.comap_mono (inf_le_inf_left _ (CharactersWithLocalConditions.Gal_anti hkK))
  obtain ⟨⟨f₀, hf₀⟩, hrd⟩ := EichlerShimuraIwahori.rDw p k w v hpv
  obtain ⟨-, g₀, hg₀, hdeg, -⟩ := hrd j hj f₀ hf₀
  have hf₀pos : 0 < f₀ := by
    rcases Nat.eq_zero_or_pos f₀ with h0 | h0
    · exfalso
      have := PlacesOverPrime.absNorm_gt w
      rw [← PlacesOverPrime.residueCard_eq_absNorm₂, hf₀, h0, pow_zero] at this
      exact lt_irrefl _ this
    · exact h0
  have hcp := (hSt.sst v).2 j hj f₀ hf₀ R 0 g₀ hWD hg₀ hdeg
  rw [PlacesOverPrime.hp_two] at hcp
  have hα0 : α 0 ≠ 0 := fun h => by
    have := hSt.cen
    rw [h, zero_mul, norm_zero] at this
    exact zero_ne_one this
  have hc : ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (((2 : ℂ) - 1) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h, -⟩
    have := PlacesOverPrime.one_lt_norm_residueCard w
    rw [h, norm_zero] at this
    exact absurd this (by norm_num)
  exact SemistableCompatibility.WeilDeligneEigenvalues.wd_false hLWD hL hSym ι hKk hWD hPure hg₀ hdeg hf₀pos hcp hc hα0 hα (PlacesOverPrime.one_lt_norm_residueCard w)

end SemistableCompatibility
end
section

open UnitaryTraceFormula

namespace SemistableCompatibility
theorem stF_holds (hPt : T.StPt) (hIrr : T.StIrr) (hGD : GaloisDefiniteAllForms) (hUI : UpIrr) (I : SpectralInputs) (hGW : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms)
    (hIL : NonPolarizableAndCovers.IwahoriRefinements) (hLD : T.LocalGlobalIwahoriDefinite) (hCW : FramedDeformation.CrystallineBox.CrystallineDefiniteBox) (hGeo : NonPolarizableAndCovers.GeoPol2) (hPA : RegularReciprocity.W0.PotentialAutomorphyPolarised .pcr)
    (hT : DeRhamReciprocity.SharedTransferHypotheses) (hM : T.SphericalCrystallinePure) (hLS : T.SemistableLocalLaws) : T.StF :=
  stF_of hPt (stGal_of hGD hUI I hIL hLD hCW fun p _ => PadicHodge.trans p) hIrr (stAut_of (matchingOfSplitPlaces_of hGW) hGeo I)
    (stN_of hPA hT hM hLS) hLS EichlerShimuraIwahori.rDw muDeg
end SemistableCompatibility
end
section

open Matrix

noncomputable section
namespace PhiModuleTheory.F.InvariantAveragingProjection

variable {H : Type} [Group H] [Fintype H] {n : Type} [Fintype n] [DecidableEq n]

def matrixRepInvariants (σ : H →* Matrix n n ℂ) : Submodule ℂ (n → ℂ) where
  carrier := {v | ∀ h, σ h *ᵥ v = v}
  add_mem' := by
    intro a b ha hb h
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.mulVec_add, ha h, hb h]
  zero_mem' := by intro h; simp
  smul_mem' := by
    intro c v hv h
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.mulVec_smul, hv h]

omit [Fintype H] in
lemma mem_matrixRepInvariants (σ : H →* Matrix n n ℂ) (v : n → ℂ) : v ∈ matrixRepInvariants σ ↔ ∀ h, σ h *ᵥ v = v := Iff.rfl

def avg (σ : H →* Matrix n n ℂ) : Matrix n n ℂ := (Fintype.card H : ℂ)⁻¹ • ∑ h, σ h

lemma mul_avg (σ : H →* Matrix n n ℂ) (g : H) : σ g * avg σ = avg σ := by
  unfold avg
  rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1
  simp_rw [← map_mul]
  exact Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _ (fun _ => rfl)

lemma isProj_avg (σ : H →* Matrix n n ℂ) :
    LinearMap.IsProj (matrixRepInvariants σ) (Matrix.toLin' (avg σ)) := by
  constructor
  · intro x g
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, mul_avg]
  · intro x hx
    rw [Matrix.toLin'_apply, avg, Matrix.smul_mulVec, Matrix.sum_mulVec]
    have : ∀ h ∈ (Finset.univ : Finset H), σ h *ᵥ x = x := fun h _ => hx h
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]

theorem card_mul_finrank (σ : H →* Matrix n n ℂ) :
    (Fintype.card H : ℂ) * (Module.finrank ℂ (matrixRepInvariants σ) : ℂ) = ∑ h, (σ h).trace := by
  have e := (isProj_avg σ).trace
  rw [Matrix.trace_toLin'_eq, avg, Matrix.trace_smul, Matrix.trace_sum] at e
  rw [← e, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

end PhiModuleTheory.F.InvariantAveragingProjection
end
end
section

open Matrix

noncomputable section
namespace PhiModuleTheory.F.PermutationTwistedTrace

variable {H : Type} [Group H] {X : Type} [Fintype X] [DecidableEq X] {ι : Type} [Fintype ι] [DecidableEq ι]

def twM (κ : H →* Equiv.Perm X) (ρ : H →* Matrix ι ι ℂ) (h : H) : Matrix (X × ι) (X × ι) ℂ :=
  fun p q => if p.1 = κ h q.1 then ρ h p.2 q.2 else 0

lemma permTwistMatrix_mulVec_apply (κ : H →* Equiv.Perm X) (ρ : H →* Matrix ι ι ℂ) (h : H) (v : X × ι → ℂ) (x : X) (i : ι) :
    (twM κ ρ h *ᵥ v) (x, i) = (ρ h *ᵥ fun j => v ((κ h).symm x, j)) i := by
  simp only [Matrix.mulVec, dotProduct, twM, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single ((κ h).symm x)]
  · simp
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro e
    apply hy
    rw [e]
    simp
  · simp

def tw (κ : H →* Equiv.Perm X) (ρ : H →* Matrix ι ι ℂ) : H →* Matrix (X × ι) (X × ι) ℂ where
  toFun := twM κ ρ
  map_one' := by
    ext p q
    simp only [twM, map_one, Equiv.Perm.coe_one, id_eq, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]
  map_mul' := by
    intro a b
    ext p q
    simp only [twM, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul, mul_zero,
      map_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [Finset.sum_eq_single (κ b q.1)]
    · by_cases h1 : p.1 = κ a (κ b q.1)
      · simp [h1]
      · simp [h1]
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro j _
      simp [hy]
    · simp

lemma tw_apply (κ : H →* Equiv.Perm X) (ρ : H →* Matrix ι ι ℂ) (h : H) : tw κ ρ h = twM κ ρ h := rfl

def fixedPointCount (κ : H →* Equiv.Perm X) (h : H) : ℕ := (Finset.univ.filter fun x => κ h x = x).card

lemma nfix_le_card (κ : H →* Equiv.Perm X) (h : H) : fixedPointCount κ h ≤ Fintype.card X := by
  unfold fixedPointCount
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])

lemma nfix_eq_card_of_forall_fixed (κ : H →* Equiv.Perm X) (h : H) (hh : ∀ x, κ h x = x) : fixedPointCount κ h = Fintype.card X := by
  unfold fixedPointCount
  rw [Finset.filter_true_of_mem (fun x _ => hh x), Finset.card_univ]

lemma trace_tw (κ : H →* Equiv.Perm X) (ρ : H →* Matrix ι ι ℂ) (h : H) :
    (tw κ ρ h).trace = (fixedPointCount κ h : ℂ) * (ρ h).trace := by
  show (∑ p : X × ι, twM κ ρ h p p) = _
  rw [Fintype.sum_prod_type]
  simp only [twM]
  have : ∀ x : X, (∑ i, if x = κ h x then ρ h i i else 0) = if κ h x = x then (ρ h).trace else 0 := by
    intro x
    by_cases e : κ h x = x
    · simp [e, Matrix.trace]
    · simp [e, Ne.symm e]
  rw [Finset.sum_congr rfl (fun x _ => this x), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, fixedPointCount]

lemma inv_apply (κ : H →* Equiv.Perm X) (ρ : H →* Matrix ι ι ℂ) {v : X × ι → ℂ}
    (hv : ∀ h, tw κ ρ h *ᵥ v = v) (h : H) (y : X) :
    (fun i => v (κ h y, i)) = ρ h *ᵥ fun j => v (y, j) := by
  funext i
  have e := congrFun (hv h) (κ h y, i)
  rw [tw_apply, permTwistMatrix_mulVec_apply] at e
  simpa using e.symm

end PhiModuleTheory.F.PermutationTwistedTrace
end
end
section

open Matrix

noncomputable section
namespace PhiModuleTheory.F.TraceRealPartBound

variable {H : Type} [Group H] [Fintype H] {X : Type} [Fintype X] [DecidableEq X]
  {ι : Type} [Fintype ι] [DecidableEq ι]

lemma re_bound (a : ℕ) (n : ℕ) (ha : a ≤ n) (t : ℂ) (c : ℝ) (ht : ‖t‖ ≤ c) :
    -(((n:ℝ) + 2) * |c|) ≤ (((a : ℂ) - 2) * t).re := by
  have e : ((a:ℂ) - 2) = (((a:ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
  have h1 := Complex.abs_re_le_norm (((a : ℂ) - 2) * t)
  rw [norm_mul, e, Complex.norm_real, Real.norm_eq_abs] at h1
  have ha' : (a:ℝ) ≤ n := by exact_mod_cast ha
  have ha0 : (0:ℝ) ≤ a := by positivity
  have h2 : |(a:ℝ) - 2| ≤ (n:ℝ) + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h3 : ‖t‖ ≤ |c| := ht.trans (le_abs_self c)
  have h4 : |(a:ℝ) - 2| * ‖t‖ ≤ ((n:ℝ) + 2) * |c| :=
    mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
  have h5 := neg_abs_le ((((a : ℂ) - 2) * t).re)
  rw [e] at h5 ⊢
  linarith

theorem key (κ : H →* Equiv.Perm X) (ρ : H →* Matrix ι ι ℂ) (Z : H → Prop) (c : H → ℝ)
    (hX : 3 ≤ Fintype.card X) (hZ1 : Z 1) (hZ : ∀ η, Z η → ρ η = 1 ∧ ∀ x, κ η x = x)
    (hc : ∀ η, ¬ Z η → ‖(ρ η).trace‖ ≤ c η)
    (hd : ∑ η, ((Fintype.card X : ℝ) + 2) * |c η| < Fintype.card ι) :
    2 * Module.finrank ℂ (InvariantAveragingProjection.matrixRepInvariants ρ) < Module.finrank ℂ (InvariantAveragingProjection.matrixRepInvariants (PermutationTwistedTrace.tw κ ρ)) := by
  classical
  have eA := InvariantAveragingProjection.card_mul_finrank (PermutationTwistedTrace.tw κ ρ)
  have eV := InvariantAveragingProjection.card_mul_finrank ρ
  simp_rw [PermutationTwistedTrace.trace_tw] at eA
  set fA := Module.finrank ℂ (InvariantAveragingProjection.matrixRepInvariants (PermutationTwistedTrace.tw κ ρ))
  set fV := Module.finrank ℂ (InvariantAveragingProjection.matrixRepInvariants ρ)
  set N := Fintype.card H
  set D := Fintype.card ι
  set n := Fintype.card X
  have hpt : ∀ η, (if η = 1 then (D:ℝ) else 0) - ((n:ℝ) + 2) * |c η| ≤
      (((PermutationTwistedTrace.fixedPointCount κ η : ℂ) - 2) * (ρ η).trace).re := by
    intro η
    by_cases hz : Z η
    · obtain ⟨h1, h2⟩ := hZ η hz
      rw [h1, PermutationTwistedTrace.nfix_eq_card_of_forall_fixed κ η h2, Matrix.trace_one]
      have h3 : (3:ℝ) ≤ n := by exact_mod_cast hX
      have hc0 : 0 ≤ ((n:ℝ) + 2) * |c η| := by positivity
      have e : (((n : ℂ) - 2) * ((Fintype.card ι : ℕ) : ℂ)).re = ((n:ℝ) - 2) * D := by simp [D]
      rw [e]
      have hD : (0:ℝ) ≤ D := by positivity
      split_ifs <;> nlinarith
    · have h1 : η ≠ 1 := fun e => hz (e ▸ hZ1)
      rw [if_neg h1, zero_sub]
      exact re_bound _ n (PermutationTwistedTrace.nfix_le_card κ η) _ _ (hc η hz)
  have hsum : (D:ℝ) - ∑ η, ((n:ℝ) + 2) * |c η| ≤
      (∑ η, ((PermutationTwistedTrace.fixedPointCount κ η : ℂ) - 2) * (ρ η).trace).re := by
    rw [Complex.re_sum]
    have h := Finset.sum_le_sum (fun η (_ : η ∈ (Finset.univ : Finset H)) => hpt η)
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq'] at h
    simpa using h
  have hS : (∑ η, ((PermutationTwistedTrace.fixedPointCount κ η : ℂ) - 2) * (ρ η).trace) = (N:ℂ) * fA - 2 * ((N:ℂ) * fV) := by
    rw [eA, eV, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun η _ => ?_)
    ring
  rw [hS] at hsum
  have hre : ((N:ℂ) * fA - 2 * ((N:ℂ) * fV)).re = (N:ℝ) * fA - 2 * ((N:ℝ) * fV) := by simp
  rw [hre] at hsum
  have hN : (0:ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hlt : (2 * fV : ℝ) < fA := by
    by_contra hcon
    replace hcon := not_lt.mp hcon
    nlinarith
  exact_mod_cast hlt

end PhiModuleTheory.F.TraceRealPartBound
end
end
section

noncomputable section
namespace PhiModuleTheory.F.DoubleCosetCounting

variable {G Γ : Type} [Group G] [Group Γ] (r : Γ →* G) (K I : Subgroup G)

def dcS : Setoid G where
  r g h := ∃ γ, ∃ k ∈ K, h = r γ * g * k
  iseqv := by
    refine ⟨fun g => ⟨1, 1, K.one_mem, by simp⟩, ?_, ?_⟩
    · rintro g h ⟨γ, k, hk, rfl⟩
      exact ⟨γ⁻¹, k⁻¹, K.inv_mem hk, by simp [mul_assoc]⟩
    · rintro g h l ⟨γ, k, hk, rfl⟩ ⟨δ, k', hk', rfl⟩
      exact ⟨δ * γ, k * k', K.mul_mem hk hk', by simp [mul_assoc]⟩

abbrev DoubleCosetQuotient := Quotient (dcS r K)

abbrev qc (g : G) : DoubleCosetQuotient r K := Quotient.mk (dcS r K) g

lemma dec (g : G) : ∃ γ : Γ, ∃ k : K, g = r γ * (qc r K g).out * k := by
  obtain ⟨γ, k, hk, e⟩ := Quotient.mk_out (s := dcS r K) g
  exact ⟨γ, ⟨k, hk⟩, e⟩

lemma qc_eq {g h : G} (γ : Γ) (k : G) (hk : k ∈ K) (e : h = r γ * g * k) : qc r K h = qc r K g :=
  Quotient.sound ⟨γ⁻¹, k⁻¹, K.inv_mem hk, by rw [e]; simp [mul_assoc]⟩

def LevelStabilizer₂ (t : G) : Subgroup Γ where
  carrier := {γ | t⁻¹ * r γ * t ∈ K}
  one_mem' := by simp [K.one_mem]
  mul_mem' := by
    intro a b ha hb
    have e : t⁻¹ * r (a * b) * t = (t⁻¹ * r a * t) * (t⁻¹ * r b * t) := by simp [mul_assoc]
    simp only [Set.mem_ofPred_eq] at *
    rw [e]
    exact K.mul_mem ha hb
  inv_mem' := by
    intro a ha
    have e : t⁻¹ * r a⁻¹ * t = (t⁻¹ * r a * t)⁻¹ := by simp [mul_assoc]
    simp only [Set.mem_ofPred_eq] at *
    rw [e]
    exact K.inv_mem ha

lemma mem_St (t : G) (γ : Γ) : γ ∈ LevelStabilizer₂ r K t ↔ t⁻¹ * r γ * t ∈ K := Iff.rfl

def kap (t : G) : LevelStabilizer₂ r K t →* K where
  toFun η := ⟨t⁻¹ * r η * t, η.2⟩
  map_one' := by ext; simp
  map_mul' := by intro a b; ext; simp [mul_assoc]

lemma kap_val (t : G) (η : LevelStabilizer₂ r K t) : ((kap r K t η : K) : G) = t⁻¹ * r η * t := rfl

abbrev SubgroupCosetSpace := K ⧸ I.subgroupOf K

abbrev xc (k : K) : SubgroupCosetSpace K I := QuotientGroup.mk k

def kX (t : G) : LevelStabilizer₂ r K t →* Equiv.Perm (SubgroupCosetSpace K I) := (MulAction.toPermHom K (SubgroupCosetSpace K I)).comp (kap r K t)

lemma kX_apply_xc_eq_xc_mul (t : G) (η : LevelStabilizer₂ r K t) (k : K) : kX r K I t η (xc K I k) = xc K I (kap r K t η * k) := rfl

lemma xc_eq_iff_inv_mul_mem (a b : K) : xc K I a = xc K I b ↔ ((a : G)⁻¹ * b) ∈ I := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp

section Sums
variable {K I}
variable {V : Type}

def fX (F : G → V) (hF : ∀ u ∈ I, ∀ g, F (g * u) = F g) (g : G) : SubgroupCosetSpace K I → V :=
  Quotient.lift (fun k : K => F (g * k)) (fun a b hab => by
    have h' : a⁻¹ * b ∈ I.subgroupOf K := QuotientGroup.leftRel_apply.mp hab
    rw [Subgroup.mem_subgroupOf] at h'
    have e : (b : G) = a * ((a⁻¹ * b : K) : G) := by simp
    rw [e, ← mul_assoc, hF _ h'])

lemma fX_apply_xc_eq_apply_mul (F : G → V) (hF : ∀ u ∈ I, ∀ g, F (g * u) = F g) (g : G) (k : K) :
    fX F hF g (xc K I k) = F (g * k) := rfl

lemma fX_mul_eq_fX_smul (F : G → V) (hF : ∀ u ∈ I, ∀ g, F (g * u) = F g) (g : G) (k : K) (z : SubgroupCosetSpace K I) :
    fX F hF (g * k) z = fX F hF g (k • z) := by
  induction z using QuotientGroup.induction_on with
  | H y =>
    show F (g * k * y) = F (g * ((k * y : K) : G))
    simp [mul_assoc]

variable {R : Finset G}

lemma exists_mem_transversal_xc_eq (hR1 : ∀ x ∈ R, x ∈ K) (hR2 : ∀ k ∈ K, ∃! x, x ∈ R ∧ x⁻¹ * k ∈ I) (k : K) :
    ∃ x, ∃ hx : x ∈ R, xc K I ⟨x, hR1 x hx⟩ = xc K I k := by
  obtain ⟨x, ⟨hx, hxk⟩, -⟩ := hR2 k k.2
  exact ⟨x, hx, (xc_eq_iff_inv_mul_mem K I _ _).mpr hxk⟩

lemma finX (hR1 : ∀ x ∈ R, x ∈ K) (hR2 : ∀ k ∈ K, ∃! x, x ∈ R ∧ x⁻¹ * k ∈ I) : Finite (SubgroupCosetSpace K I) := by
  refine Finite.of_surjective (fun x : R => xc K I ⟨x, hR1 _ x.2⟩) ?_
  intro z
  induction z using QuotientGroup.induction_on with
  | H k =>
    obtain ⟨x, hx, e⟩ := exists_mem_transversal_xc_eq hR1 hR2 k
    exact ⟨⟨x, hx⟩, e⟩

lemma sum_representatives_eq_sum_cosetSpace [AddCommMonoid V] [Fintype (SubgroupCosetSpace K I)] (hR1 : ∀ x ∈ R, x ∈ K)
    (hR2 : ∀ k ∈ K, ∃! x, x ∈ R ∧ x⁻¹ * k ∈ I)
    (F : G → V) (hF : ∀ u ∈ I, ∀ g, F (g * u) = F g) (g : G) :
    ∑ x ∈ R, F (g * x) = ∑ z : SubgroupCosetSpace K I, fX F hF g z := by
  refine Finset.sum_bij (fun x hx => xc K I ⟨x, hR1 x hx⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb e
    rw [xc_eq_iff_inv_mul_mem] at e
    exact (hR2 b (hR1 b hb)).unique ⟨ha, e⟩ ⟨hb, by simp [I.one_mem]⟩
  · intro z _
    induction z using QuotientGroup.induction_on with
    | H k => exact exists_mem_transversal_xc_eq hR1 hR2 k
  · intro x hx
    rfl

lemma card_X [Fintype (SubgroupCosetSpace K I)] (hR1 : ∀ x ∈ R, x ∈ K) (hR2 : ∀ k ∈ K, ∃! x, x ∈ R ∧ x⁻¹ * k ∈ I) :
    R.card = Fintype.card (SubgroupCosetSpace K I) := by
  have h := sum_representatives_eq_sum_cosetSpace (V := ℕ) hR1 hR2 (fun _ => 1) (fun _ _ _ => rfl) 1
  have e : ∀ z : SubgroupCosetSpace K I, fX (K := K) (fun _ : G => (1:ℕ)) (fun _ _ _ => rfl) 1 z = 1 := fun z => by
    induction z using QuotientGroup.induction_on with
    | H k => rfl
  rw [Finset.sum_congr rfl (fun z _ => e z)] at h
  simpa using h

lemma sum_representatives_mul_mem_eq [AddCommMonoid V] [Fintype (SubgroupCosetSpace K I)] (hR1 : ∀ x ∈ R, x ∈ K)
    (hR2 : ∀ k ∈ K, ∃! x, x ∈ R ∧ x⁻¹ * k ∈ I)
    (F : G → V) (hF : ∀ u ∈ I, ∀ g, F (g * u) = F g) (g k : G) (hk : k ∈ K) :
    ∑ x ∈ R, F (g * k * x) = ∑ x ∈ R, F (g * x) := by
  rw [sum_representatives_eq_sum_cosetSpace hR1 hR2 F hF, sum_representatives_eq_sum_cosetSpace hR1 hR2 F hF]
  have e : ∀ z, fX F hF (g * k) z = fX F hF g ((MulAction.toPerm (⟨k, hk⟩ : K)) z) :=
    fun z => fX_mul_eq_fX_smul F hF g ⟨k, hk⟩ z
  rw [Fintype.sum_congr _ _ e]
  exact Equiv.sum_comp _ _

end Sums

end PhiModuleTheory.F.DoubleCosetCounting
end
end
section

open Matrix PhiModuleTheory.F.DoubleCosetCounting

noncomputable section
namespace PhiModuleTheory.F.DoubleCosetExtension

variable {G Γ : Type} [Group G] [Group Γ] (r : Γ →* G) (K I : Subgroup G)
  {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Γ →* Matrix ι ι ℂ)

def dγ (g : G) : Γ := (dec r K g).choose
def dk (g : G) : K := (dec r K g).choose_spec.choose

lemma d_spec (g : G) : g = r (dγ r K g) * (qc r K g).out * dk r K g :=
  (dec r K g).choose_spec.choose_spec

def ext (a : DoubleCosetQuotient r K → SubgroupCosetSpace K I × ι → ℂ) (g : G) : ι → ℂ :=
  ρ (dγ r K g) *ᵥ fun i => a (qc r K g) (xc K I (dk r K g), i)

def IsInv (a : DoubleCosetQuotient r K → SubgroupCosetSpace K I × ι → ℂ) : Prop :=
  ∀ q : DoubleCosetQuotient r K, ∀ η : LevelStabilizer₂ r K q.out, ∀ y,
    (fun i => a q (kX r K I q.out η y, i)) = ρ η *ᵥ fun j => a q (y, j)

lemma ext_eq (a : DoubleCosetQuotient r K → SubgroupCosetSpace K I × ι → ℂ) (ha : IsInv r K I ρ a) (g : G) (q : DoubleCosetQuotient r K) (γ : Γ) (k : K)
    (hq : qc r K g = q) (e : g = r γ * q.out * k) :
    ext r K I ρ a g = ρ γ *ᵥ fun i => a q (xc K I k, i) := by
  subst hq
  have e0 := d_spec r K g
  have H1 : (qc r K g).out⁻¹ * r (γ⁻¹ * dγ r K g) * (qc r K g).out * (dk r K g : G) = k := by
    simp only [map_mul, map_inv]
    calc _ = (qc r K g).out⁻¹ * (r γ)⁻¹ * (r (dγ r K g) * (qc r K g).out * (dk r K g : G)) := by group
      _ = (qc r K g).out⁻¹ * (r γ)⁻¹ * (r γ * (qc r K g).out * k) := by rw [← e0, ← e]
      _ = k := by group
  have hη : γ⁻¹ * dγ r K g ∈ LevelStabilizer₂ r K (qc r K g).out := by
    rw [mem_St]
    have e2 : (qc r K g).out⁻¹ * r (γ⁻¹ * dγ r K g) * (qc r K g).out = (k : G) * (dk r K g : G)⁻¹ := by
      rw [← H1]; group
    rw [e2]
    exact K.mul_mem k.2 (K.inv_mem (dk r K g).2)
  have hk : kX r K I (qc r K g).out ⟨_, hη⟩ (xc K I (dk r K g)) = xc K I k := by
    rw [kX_apply_xc_eq_xc_mul]
    congr 1
    ext
    simp only [Subgroup.coe_mul, kap_val]
    exact H1
  have h := ha _ ⟨_, hη⟩ (xc K I (dk r K g))
  rw [hk] at h
  unfold ext
  rw [h, Matrix.mulVec_mulVec, ← map_mul]
  simp

lemma ext_mul (a : DoubleCosetQuotient r K → SubgroupCosetSpace K I × ι → ℂ) (ha : IsInv r K I ρ a) (δ : Γ) (g : G) :
    ext r K I ρ a (r δ * g) = ρ δ *ᵥ ext r K I ρ a g := by
  have e0 := d_spec r K g
  have hq : qc r K (r δ * g) = qc r K g := qc_eq r K δ 1 K.one_mem (by simp)
  have e1 : r δ * g = r (δ * dγ r K g) * (qc r K g).out * dk r K g := by
    rw [map_mul]
    calc r δ * g = r δ * (r (dγ r K g) * (qc r K g).out * dk r K g) := by rw [← e0]
      _ = _ := by simp [mul_assoc]
  rw [ext_eq r K I ρ a ha (r δ * g) (qc r K g) (δ * dγ r K g) (dk r K g) hq e1]
  unfold ext
  rw [Matrix.mulVec_mulVec, map_mul]

lemma ext_right (hIK : I ≤ K) (a : DoubleCosetQuotient r K → SubgroupCosetSpace K I × ι → ℂ) (ha : IsInv r K I ρ a) (u : G) (hu : u ∈ I)
    (g : G) : ext r K I ρ a (g * u) = ext r K I ρ a g := by
  have e0 := d_spec r K g
  have hq : qc r K (g * u) = qc r K g := qc_eq r K 1 u (hIK hu) (by simp)
  have e1 : g * u = r (dγ r K g) * (qc r K g).out * (dk r K g * ⟨u, hIK hu⟩ : K) := by
    calc g * u = (r (dγ r K g) * (qc r K g).out * dk r K g) * u := by rw [← e0]
      _ = _ := by simp [mul_assoc]
  rw [ext_eq r K I ρ a ha (g * u) (qc r K g) (dγ r K g) _ hq e1]
  unfold ext
  have e2 : xc K I (dk r K g * ⟨u, hIK hu⟩) = xc K I (dk r K g) := by
    rw [xc_eq_iff_inv_mul_mem]
    simpa using I.inv_mem hu
  rw [e2]

lemma ext_ne (a : DoubleCosetQuotient r K → SubgroupCosetSpace K I × ι → ℂ) (ha : IsInv r K I ρ a) (h : a ≠ 0) : ext r K I ρ a ≠ 0 := by
  intro hz
  apply h
  funext q p
  obtain ⟨x, i⟩ := p
  induction x using QuotientGroup.induction_on with
  | H k =>
    have hq : qc r K (q.out * k) = q := by
      rw [qc_eq r K (g := q.out) 1 k k.2 (by simp)]
      exact Quotient.out_eq q
    have e := ext_eq r K I ρ a ha (q.out * k) q 1 k hq (by simp)
    rw [hz] at e
    have e' := congrFun e i
    simp only [Pi.zero_apply, map_one, Matrix.one_mulVec] at e'
    exact e'.symm

lemma ext_add (a b : DoubleCosetQuotient r K → SubgroupCosetSpace K I × ι → ℂ) (g : G) :
    ext r K I ρ (a + b) g = ext r K I ρ a g + ext r K I ρ b g := by
  unfold ext
  rw [← Matrix.mulVec_add]
  rfl

lemma ext_smul (c : ℂ) (a : DoubleCosetQuotient r K → SubgroupCosetSpace K I × ι → ℂ) (g : G) :
    ext r K I ρ (c • a) g = c • ext r K I ρ a g := by
  unfold ext
  rw [← Matrix.mulVec_smul]
  rfl

end PhiModuleTheory.F.DoubleCosetExtension
end
end
section

open Matrix PhiModuleTheory.F.DoubleCosetCounting PhiModuleTheory.F.DoubleCosetExtension

noncomputable section
namespace PhiModuleTheory.F.InvariantSumVanishing

variable {G Γ : Type} [Group G] [Group Γ] (r : Γ →* G) (K I : Subgroup G)
  {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Γ →* Matrix ι ι ℂ)

section Gen
variable {K I}
variable {R : Finset G} [Fintype (SubgroupCosetSpace K I)]

lemma inv_of (hR1 : ∀ x ∈ R, x ∈ K) (hR2 : ∀ k ∈ K, ∃! x, x ∈ R ∧ x⁻¹ * k ∈ I)
    (F : G → ι → ℂ) (hF1 : ∀ δ g, F (r δ * g) = ρ δ *ᵥ F g) (hF2 : ∀ u ∈ I, ∀ g, F (g * u) = F g)
    (t : G) (η : LevelStabilizer₂ r K t) : ρ η *ᵥ ∑ x ∈ R, F (t * x) = ∑ x ∈ R, F (t * x) := by
  rw [Matrix.mulVec_sum]
  have e : ∀ x ∈ R, ρ η *ᵥ F (t * x) = F (t * (t⁻¹ * r η * t) * x) := by
    intro x _
    rw [← hF1]
    congr 1
    group
  rw [Finset.sum_congr rfl e]
  exact sum_representatives_mul_mem_eq hR1 hR2 F hF2 t _ η.2

lemma sum_zero (hR1 : ∀ x ∈ R, x ∈ K) (hR2 : ∀ k ∈ K, ∃! x, x ∈ R ∧ x⁻¹ * k ∈ I)
    (F : G → ι → ℂ) (hF1 : ∀ δ g, F (r δ * g) = ρ δ *ᵥ F g) (hF2 : ∀ u ∈ I, ∀ g, F (g * u) = F g)
    (h0 : ∀ q : DoubleCosetQuotient r K, ∑ x ∈ R, F (q.out * x) = 0) (g : G) : ∑ x ∈ R, F (g * x) = 0 := by
  have e0 := d_spec r K g
  have e : ∀ x ∈ R, F (g * x) = ρ (dγ r K g) *ᵥ F ((qc r K g).out * (dk r K g : G) * x) := by
    intro x _
    rw [← hF1]
    congr 1
    conv_lhs => rw [e0]
    simp [mul_assoc]
  rw [Finset.sum_congr rfl e, ← Matrix.mulVec_sum, sum_representatives_mul_mem_eq hR1 hR2 F hF2 _ _ (dk r K g).2, h0,
    Matrix.mulVec_zero]

end Gen

section Lin
variable [Fintype (SubgroupCosetSpace K I)] [DecidableEq (SubgroupCosetSpace K I)]

abbrev ρS (t : G) : LevelStabilizer₂ r K t →* Matrix ι ι ℂ := ρ.comp (LevelStabilizer₂ r K t).subtype

abbrev TwistedInvariantsAtDoubleCoset (q : DoubleCosetQuotient r K) : Submodule ℂ (SubgroupCosetSpace K I × ι → ℂ) :=
  InvariantAveragingProjection.matrixRepInvariants (PermutationTwistedTrace.tw (kX r K I q.out) (ρS r K ρ q.out))

abbrev InvariantsAtDoubleCoset (q : DoubleCosetQuotient r K) : Submodule ℂ (ι → ℂ) := InvariantAveragingProjection.matrixRepInvariants (ρS r K ρ q.out)

def twistedInvariantsCoe (a : ∀ q, TwistedInvariantsAtDoubleCoset r K I ρ q) : DoubleCosetQuotient r K → SubgroupCosetSpace K I × ι → ℂ := fun q => (a q : SubgroupCosetSpace K I × ι → ℂ)

lemma inv_coe (a : ∀ q, TwistedInvariantsAtDoubleCoset r K I ρ q) : IsInv r K I ρ (twistedInvariantsCoe r K I ρ a) := fun q η y =>
  PermutationTwistedTrace.inv_apply (kX r K I q.out) (ρS r K ρ q.out) (a q).2 η y

def doubleCosetExtensionLinear : (∀ q, TwistedInvariantsAtDoubleCoset r K I ρ q) →ₗ[ℂ] (G → ι → ℂ) where
  toFun a := ext r K I ρ (twistedInvariantsCoe r K I ρ a)
  map_add' a b := by funext g; exact ext_add r K I ρ _ _ g
  map_smul' c a := by funext g; exact ext_smul r K I ρ c _ g

lemma doubleCosetExtensionLinear_apply (a : ∀ q, TwistedInvariantsAtDoubleCoset r K I ρ q) (g : G) : doubleCosetExtensionLinear r K I ρ a g = ext r K I ρ (twistedInvariantsCoe r K I ρ a) g := rfl

variable (R : Finset G) (ω : G)

def c1 (q : DoubleCosetQuotient r K) : (∀ q, TwistedInvariantsAtDoubleCoset r K I ρ q) →ₗ[ℂ] (ι → ℂ) :=
  ∑ x ∈ R, (LinearMap.proj (R := ℂ) (φ := fun _ : G => ι → ℂ) (q.out * x)) ∘ₗ doubleCosetExtensionLinear r K I ρ

def c2 (q : DoubleCosetQuotient r K) : (∀ q, TwistedInvariantsAtDoubleCoset r K I ρ q) →ₗ[ℂ] (ι → ℂ) :=
  ∑ x ∈ R, (LinearMap.proj (R := ℂ) (φ := fun _ : G => ι → ℂ) (q.out * x * ω)) ∘ₗ doubleCosetExtensionLinear r K I ρ

lemma c1_apply (q : DoubleCosetQuotient r K) (a : ∀ q, TwistedInvariantsAtDoubleCoset r K I ρ q) :
    c1 r K I ρ R q a = ∑ x ∈ R, ext r K I ρ (twistedInvariantsCoe r K I ρ a) (q.out * x) := by
  simp [c1, LinearMap.sum_apply, doubleCosetExtensionLinear_apply]

lemma c2_apply (q : DoubleCosetQuotient r K) (a : ∀ q, TwistedInvariantsAtDoubleCoset r K I ρ q) :
    c2 r K I ρ R ω q a = ∑ x ∈ R, ext r K I ρ (twistedInvariantsCoe r K I ρ a) (q.out * x * ω) := by
  simp [c2, LinearMap.sum_apply, doubleCosetExtensionLinear_apply]

end Lin

end PhiModuleTheory.F.InvariantSumVanishing
end
end
section

open Matrix PhiModuleTheory.F.DoubleCosetCounting PhiModuleTheory.F.DoubleCosetExtension PhiModuleTheory.F.InvariantSumVanishing

noncomputable section
namespace PhiModuleTheory.F.InvariantFunctionExistence

variable {G Γ : Type} [Group G] [Group Γ] (r : Γ →* G) (K I : Subgroup G)
  {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Γ →* Matrix ι ι ℂ)
  [Fintype (SubgroupCosetSpace K I)] [DecidableEq (SubgroupCosetSpace K I)] (R : Finset G) (ω : G)

structure Hyp : Prop where
  le : I ≤ K
  r1 : ∀ x ∈ R, x ∈ K
  r2 : ∀ k ∈ K, ∃! x, x ∈ R ∧ x⁻¹ * k ∈ I
  nrm : ∀ k, k ∈ I ↔ ω⁻¹ * k * ω ∈ I

variable {K I R ω}

lemma ext_mulω (a : ∀ q, TwistedInvariantsAtDoubleCoset r K I ρ q) (δ : Γ) (g : G) :
    ext r K I ρ (twistedInvariantsCoe r K I ρ a) (r δ * g * ω) = ρ δ *ᵥ ext r K I ρ (twistedInvariantsCoe r K I ρ a) (g * ω) := by
  rw [mul_assoc]
  exact ext_mul r K I ρ _ (inv_coe r K I ρ a) δ _

lemma ext_rightω (h : Hyp K I R ω) (a : ∀ q, TwistedInvariantsAtDoubleCoset r K I ρ q) (u : G) (hu : u ∈ I) (g : G) :
    ext r K I ρ (twistedInvariantsCoe r K I ρ a) (g * u * ω) = ext r K I ρ (twistedInvariantsCoe r K I ρ a) (g * ω) := by
  have e : g * u * ω = g * ω * (ω⁻¹ * u * ω) := by group
  rw [e]
  exact ext_right r K I ρ h.le _ (inv_coe r K I ρ a) _ ((h.nrm u).mp hu) _

lemma mem1 (h : Hyp K I R ω) (q : DoubleCosetQuotient r K) (a : ∀ q, TwistedInvariantsAtDoubleCoset r K I ρ q) : c1 r K I ρ R q a ∈ InvariantsAtDoubleCoset r K ρ q := by
  rw [c1_apply]
  intro η
  exact inv_of r ρ h.r1 h.r2 _ (ext_mul r K I ρ _ (inv_coe r K I ρ a))
    (fun u hu g => ext_right r K I ρ h.le _ (inv_coe r K I ρ a) u hu g) q.out η

lemma mem2 (h : Hyp K I R ω) (q : DoubleCosetQuotient r K) (a : ∀ q, TwistedInvariantsAtDoubleCoset r K I ρ q) : c2 r K I ρ R ω q a ∈ InvariantsAtDoubleCoset r K ρ q := by
  rw [c2_apply]
  intro η
  exact inv_of r ρ h.r1 h.r2 (fun g => ext r K I ρ (twistedInvariantsCoe r K I ρ a) (g * ω)) (ext_mulω r ρ a)
    (fun u hu g => ext_rightω r ρ h a u hu g) q.out η

def TracePairToInvariants (h : Hyp K I R ω) : (∀ q, TwistedInvariantsAtDoubleCoset r K I ρ q) →ₗ[ℂ] (∀ q, InvariantsAtDoubleCoset r K ρ q) × (∀ q, InvariantsAtDoubleCoset r K ρ q) :=
  LinearMap.prod (LinearMap.pi fun q => (c1 r K I ρ R q).codRestrict (InvariantsAtDoubleCoset r K ρ q) (mem1 r ρ h q))
    (LinearMap.pi fun q => (c2 r K I ρ R ω q).codRestrict (InvariantsAtDoubleCoset r K ρ q) (mem2 r ρ h q))

theorem exists_F [Fintype (DoubleCosetQuotient r K)] (h : Hyp K I R ω)
    (hlt : Module.finrank ℂ ((∀ q, InvariantsAtDoubleCoset r K ρ q) × (∀ q, InvariantsAtDoubleCoset r K ρ q)) < Module.finrank ℂ (∀ q, TwistedInvariantsAtDoubleCoset r K I ρ q)) :
    ∃ F : G → ι → ℂ, F ≠ 0 ∧ (∀ γ g, F (r γ * g) = ρ γ *ᵥ F g) ∧ (∀ u ∈ I, ∀ g, F (g * u) = F g) ∧
      (∀ g, ∑ x ∈ R, F (g * x) = 0) ∧ ∀ g, ∑ x ∈ R, F (g * x * ω) = 0 := by
  obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  rw [LinearMap.mem_ker] at ha
  have h1 : ∀ q, c1 r K I ρ R q a = 0 := fun q => by
    have e : ((TracePairToInvariants r ρ h a).1 q : ι → ℂ) = 0 := by rw [ha]; rfl
    exact e
  have h2 : ∀ q, c2 r K I ρ R ω q a = 0 := fun q => by
    have e : ((TracePairToInvariants r ρ h a).2 q : ι → ℂ) = 0 := by rw [ha]; rfl
    exact e
  have hI := inv_coe r K I ρ a
  refine ⟨ext r K I ρ (twistedInvariantsCoe r K I ρ a), ext_ne r K I ρ _ hI ?_, ext_mul r K I ρ _ hI,
    fun u hu g => ext_right r K I ρ h.le _ hI u hu g, ?_, ?_⟩
  · intro hz
    apply hne
    funext q
    exact Subtype.ext (congrFun hz q)
  · exact sum_zero r ρ h.r1 h.r2 _ (ext_mul r K I ρ _ hI) (fun u hu g => ext_right r K I ρ h.le _ hI u hu g)
      (fun q => by rw [← c1_apply]; exact h1 q)
  · intro g
    exact sum_zero r ρ h.r1 h.r2 (fun g => ext r K I ρ (twistedInvariantsCoe r K I ρ a) (g * ω)) (ext_mulω r ρ a)
      (fun u hu g => ext_rightω r ρ h a u hu g) (fun q => by rw [← c2_apply]; exact h2 q) g

end PhiModuleTheory.F.InvariantFunctionExistence
end
end
section

open Matrix Filter PhiModuleTheory.F.DoubleCosetCounting PhiModuleTheory.F.InvariantSumVanishing

noncomputable section
namespace PhiModuleTheory.F

namespace FiniteQuotientTrivialAction

variable {G Γ : Type} [Group G] [Group Γ] (r : Γ →* G) (K I : Subgroup G)

lemma finite_doubleCosets_of_finset (T : Finset G) (hT : ∀ g, ∃ γ, ∃ t ∈ T, ∃ k ∈ K, g = r γ * t * k) : Finite (DoubleCosetQuotient r K) := by
  refine Finite.of_surjective (fun t : T => qc r K t) ?_
  intro q
  obtain ⟨γ, t, ht, k, hk, e⟩ := hT q.out
  refine ⟨⟨t, ht⟩, ?_⟩
  show qc r K t = q
  rw [← qc_eq r K γ k hk e]
  exact Quotient.out_eq q

lemma kX_eq_self_of_mem_center (t : G) (η : LevelStabilizer₂ r K t) (hc : r η ∈ Subgroup.center G) (hKI : r η ∈ K → r η ∈ I)
    (x : SubgroupCosetSpace K I) : kX r K I t η x = x := by
  have hc' : ∀ g, g * r η = r η * g := Subgroup.mem_center_iff.mp hc
  have e1 : t⁻¹ * r η * t = r η := by
    rw [mul_assoc, ← hc' t, ← mul_assoc, inv_mul_cancel, one_mul]
  have hK : r η ∈ K := by
    have h2 := η.2
    rw [mem_St, e1] at h2
    exact h2
  induction x using QuotientGroup.induction_on with
  | H k =>
    rw [kX_apply_xc_eq_xc_mul, xc_eq_iff_inv_mul_mem]
    simp only [Subgroup.coe_mul, kap_val, e1]
    have e2 : (r η * (k : G))⁻¹ * k = (r η)⁻¹ := by
      rw [← hc' k]
      group
    rw [e2]
    exact I.inv_mem (hKI hK)

end FiniteQuotientTrivialAction

open FiniteQuotientTrivialAction in
theorem dimN : NewFormsExistInLargeWeight := by
  intro G Γ _ _ r K I R T ω ι _ _ ρ hIK hTrv hR3 hω hT hfin hd halt
  classical
  have : Finite (SubgroupCosetSpace K I) := finX hTrv.1 hTrv.2
  let : Fintype (SubgroupCosetSpace K I) := Fintype.ofFinite _
  have : Finite (DoubleCosetQuotient r K) := finite_doubleCosets_of_finset r K T hT
  let : Fintype (DoubleCosetQuotient r K) := Fintype.ofFinite _
  let : ∀ t, Fintype (LevelStabilizer₂ r K t) := fun t => @Fintype.ofFinite _ (hfin t).to_subtype
  set cc : Γ → ℝ := fun γ => if h : ∃ c : ℝ, ∀ m, ‖(ρ m γ).trace‖ ≤ c then h.choose else 0 with hcc
  set C : ℝ := ∑ q : DoubleCosetQuotient r K, ∑ η : LevelStabilizer₂ r K q.out, ((Fintype.card (SubgroupCosetSpace K I) : ℝ) + 2) * |cc η| with hC
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hd (⌊C⌋₊ + 1))
  refine ⟨m₀, fun m hm => ?_⟩
  have hX3 : 3 ≤ Fintype.card (SubgroupCosetSpace K I) := (card_X hTrv.1 hTrv.2) ▸ hR3
  have hpt : ∀ q : DoubleCosetQuotient r K, 2 * Module.finrank ℂ (InvariantsAtDoubleCoset r K (ρ m) q) < Module.finrank ℂ (TwistedInvariantsAtDoubleCoset r K I (ρ m) q) := by
    intro q
    refine TraceRealPartBound.key (kX r K I q.out) (ρS r K (ρ m) q.out)
      (fun η => (∀ m, ρ m η = 1) ∧ r η ∈ Subgroup.center G ∧ (r η ∈ K → r η ∈ I)) (fun η => cc η)
      hX3 ⟨fun m => map_one _, by simp, fun _ => by simp [I.one_mem]⟩ ?_ ?_ ?_
    · intro η hz
      exact ⟨hz.1 m, kX_eq_self_of_mem_center r K I q.out η hz.2.1 hz.2.2⟩
    · intro η hz
      have hfo : IsOfFinOrder (η : Γ) := (LevelStabilizer₂ r K q.out).subtype.isOfFinOrder (isOfFinOrder_of_finite η)
      rcases halt η hfo with h1 | h2
      · exact absurd h1 hz
      · show ‖(ρ m η).trace‖ ≤ cc η
        rw [hcc]
        simp only [dif_pos h2]
        exact h2.choose_spec m
    · have hle : ∑ η : LevelStabilizer₂ r K q.out, ((Fintype.card (SubgroupCosetSpace K I) : ℝ) + 2) * |cc η| ≤ C :=
        Finset.single_le_sum (f := fun q : DoubleCosetQuotient r K => ∑ η : LevelStabilizer₂ r K q.out,
          ((Fintype.card (SubgroupCosetSpace K I) : ℝ) + 2) * |cc η|) (fun q _ => Finset.sum_nonneg (fun η _ => by positivity))
          (Finset.mem_univ q)
      have h1 : C < (⌊C⌋₊ + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one C
      have h2 : ((⌊C⌋₊ + 1 : ℕ) : ℝ) ≤ Fintype.card (ι m) := by exact_mod_cast hm₀ m hm
      linarith
  refine InvariantFunctionExistence.exists_F r (ρ m) (R := R) (ω := ω) ⟨hIK, hTrv.1, hTrv.2, hω⟩ ?_
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype, ← two_mul, Finset.mul_sum]
  exact Finset.sum_lt_sum_of_nonempty ⟨qc r K 1, Finset.mem_univ _⟩ (fun q _ => hpt q)

end PhiModuleTheory.F
end
end
section

namespace PhiModuleTheory.F
theorem stPtOf : SemistableCompatibility.T.StPtOf := fun h _ hl => stPt_of (newVectorSteinbergRefinement₂ h hl) (exN h dimN gl2HighestWeightCharacters) (extN h)
end PhiModuleTheory.F
end
section

namespace SemistableCompatibility.Main2
open RegularReciprocity (W0)
theorem matX : T.SphericalCrystallinePure := PhiModuleTheory.G.matOf DeRhamReciprocity.sharedTransferHypotheses_holds DeRhamReciprocity.chrX DeRhamReciprocity.AutomorphicTransferProperties.trA.2.2.1 Main0.locS EichlerShimuraIwahori.esW EichlerShimuraIwahori.wdW EichlerShimuraIwahori.r1T' EichlerShimuraIwahori.rDw
theorem laws : locSt.Laws := PhiModuleTheory.G.lawsOf Main0.locS matX
theorem stPt : T.StPt := PhiModuleTheory.F.stPtOf UnitaryTraceFormula.Top.in1 NonPolarizableAndCovers.iwahoriOperatorsMultiply_holds NonPolarizableAndCovers.iwLoc
theorem autS_of_localGlobalIwahoriDefinite (hL : T.LocalGlobalIwahoriDefinite) : T.AutS := automorphy_semistable_of_tower NonPolarizableAndCovers.towS NonPolarizableAndCovers.cuspFormPointExists_holds hL NonPolarizableAndCovers.iwLoc
theorem stF (hI : T.StIrr) (hL : T.LocalGlobalIwahoriDefinite) (pa : W0.PotentialAutomorphyPolarised .pcr) : T.StF :=
  stF_holds stPt hI UnitaryTraceFormula.Top.galDall UnitaryTraceFormula.Top.upIrr UnitaryTraceFormula.Top.in1 UnitaryTraceFormula.Top.galW NonPolarizableAndCovers.iwLoc hL FramedDeformation.CrystallineBox.crystallineDefiniteBox_holds (NonPolarizableAndCovers.geoPol2 pa) pa
    DeRhamReciprocity.sharedTransferHypotheses_holds matX Main0.locS
variable (hW : ∀ (p : ℕ) [Fact p.Prime], T.WeilDeligneOfPeriodMatrix p) (hT : T.SemistableGenericTangentBound) (hL : T.LocalGlobalIwahoriDefinite)
include hW hT hL
theorem liftX_semistable_of_pZeroC (hP : FramedDeformation.T.PZeroC) : DeRhamReciprocity.AutomorphyLiftingStatement₂ locSt True False :=
  liftOf2 DeRhamReciprocity.sharedTransferHypotheses_holds Main0.locS DeRhamReciprocity.iwPot (AutomorphyLifting.T.bfF DeRhamReciprocity.kFl) hP (Main1.semistableLimit_holds hW) (autS_of_localGlobalIwahoriDefinite hL) (Main1.semistableLinksAtPRefined_of_tangentBound hW hT)
theorem liftX_semistable_of_iwahoriSemistableGaloisRep (gal : W0.GaloisRepOfForms False) (hD : T.IwahoriSemistableGaloisRep) : DeRhamReciprocity.AutomorphyLiftingStatement₂ locSt False False :=
  liftOf1 DeRhamReciprocity.sharedTransferHypotheses_holds Main0.locS DeRhamReciprocity.iwPot (AutomorphyLifting.T.bfF DeRhamReciprocity.kFl) (NormFunctor.pOne gal) hD IntegralDuality.congruenceTorsionFree_holds₂ (Main1.algBox hW) (autS_of_localGlobalIwahoriDefinite hL)
    (Main1.semistableLinksAtPRefined_of_tangentBound hW hT) UnitaryTraceFormula.Top.galW
theorem pa0 (hP : FramedDeformation.T.PZeroC) (fil : DeRhamReciprocity.FilC .dR RegularReciprocity.clsPol locSt True) : W0.PotentialAutomorphyPolarised .dR ∧ W0.PotentialAutomorphyPolarised .pst :=
  have h : W0.PotentialAutomorphyAvoiding .dR RegularReciprocity.clsPol := DeRhamReciprocity.core .dR RegularReciprocity.clsPol locSt True laws DeRhamReciprocity.sharedTransferHypotheses_holds.win.laws.gal RegularReciprocity.clsUp0.1
    (fun hk => by cases hk) (liftX_semistable_of_pZeroC hW hT hL hP) fil
  ⟨h, potentialAutomorphyAvoiding_pst h⟩
theorem deRham_and_potentiallySemistable_cases (gal : W0.GaloisRepOfForms False) (hD : T.IwahoriSemistableGaloisRep) (fil : DeRhamReciprocity.FilC .dR RegularReciprocity.clsExt locSt False) :
    W0.PAe .dR ∧ W0.PAe .pst :=
  have h : W0.PotentialAutomorphyAvoiding .dR RegularReciprocity.clsExt := DeRhamReciprocity.core .dR RegularReciprocity.clsExt locSt False laws gal RegularReciprocity.clsUp0.2.2.2.1
    (fun hk => by cases hk) (liftX_semistable_of_iwahoriSemistableGaloisRep hW hT hL gal hD) fil
  ⟨h, potentialAutomorphyAvoiding_pst h⟩
end SemistableCompatibility.Main2
end
section

namespace SemistableCompatibility.FMain2
open RegularReciprocity (W0)
theorem stSat : T.StSat := stSat_of UnitaryTraceFormula.Top.in1 UnitaryTraceFormula.Top.up (ramanujanConjSelfDualAlmostEverywhere_of DeRhamReciprocity.sharedTransferHypotheses_holds) heckeAbs_of
theorem thetaX : T.ThetaX := thetaX_of DeRhamReciprocity.algebraicCharactersSplitOverP_holds DeRhamReciprocity.chPure Main2.matX DeRhamReciprocity.AutomorphicTransferProperties.trA.1 (AutomorphyLifting.T.tow DeRhamReciprocity.kFl PolarisedDeformation.H.imUp)
  fun p _ => ⟨PadicHodge.local_admissibility_laws p, PadicHodge.trans p⟩
theorem locSub2 : T.LocSub2 := locSub2_of Main0.locS (fun p _ => PadicHodge.local_admissibility_laws p) fun p _ => PadicHodge.weilDeligne_laws (p := p)
theorem stIrr : T.StIrr := stIrr_of characterStatementSplitPlacesSign_of stSat thetaX locSub2 Main0.locS fun l _ => EichlerShimuraIwahori.laws_holds (p := l)
theorem sepL0 : T.SeparationByMonodromyOrWeightGap := sepL DeRhamReciprocity.jd0 DeRhamReciprocity.sharedTransferHypotheses_holds.jd1 Main0.locS fun p _ => ⟨PadicHodge.local_admissibility_laws p, PadicHodge.weilDeligne_laws (p := p), PadicHodge.trans p⟩
theorem conjugation_statement_holds : T.CjX := cjX_of DeRhamReciprocity.sharedTransferHypotheses_holds
theorem steinberg_conjugation_holds : T.SteinbergConjugateBaseChange := steinbergConjugateBaseChange_of_hypotheses DeRhamReciprocity.sharedTransferHypotheses_holds
theorem stF_of_localGlobalIwahoriDefinite (hL : T.LocalGlobalIwahoriDefinite) (pa : W0.PotentialAutomorphyPolarised .pcr) : T.StF := Main2.stF stIrr hL pa
end SemistableCompatibility.FMain2
end
