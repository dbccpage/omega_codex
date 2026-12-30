import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.Statement
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.CohomologicalTriviality
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.DegreeShifting
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCase
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.FrobeniusTraces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PotentiallyCrystalline.FiniteHodgeTateWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.CrystallineLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.NumberFields.CMFields.CMChainDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.Ramanujan
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
section
open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.C

theorem phi_lifting_of_inputs (hP : ChangeOfWeight.T.LiftingWithWeightChange) (hA : SemistableCompatibility.T.CrystallineWeightChangeAtP) (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified) (hB : ChangeOfWeight.T.BcY) (h1 : NormFunctor.C.PreFld2)
    (h2 : NormFunctor.C.FldUp) (h3 : NormFunctor.C.GrEx) (h5 : NormFunctor.C.AutWtN) (h5' : NormFunctor.C.GramU) (h6 : NormFunctor.C.CrystallineBoxClosure)
    (hSL : NormFunctor.C.SemistableSeedAboveL) (hSu : NormFunctor.C.SeedPureOffS) (a1 : FramedDeformation.CrystallineBox.AlgBox) (a2 : FramedDeformation.T.BoxLaw) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses) (b5 : DeRhamReciprocity.PotentiallyCrystallineLaws) : NormFunctor.C.LiftPhiY := by
  intro p n _ ι K Y _ μ μ' R R' π' B₀ Z₀ lo hi rad Φ n1 fK mu av rep unr aut sphK cg span off pcr reg potCrystallineCharacter nb nb'
    pure fZ lohi radp hH
  obtain ⟨n', rfl⟩ : ∃ n', n = n' * 1 := ⟨n, (mul_one n).symm⟩
  have : FiniteDimensional ℚ K := fK.1.fd
  have irrK : Irr (Gal K) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements K R') (fun x hx => hx.1.1) span.2
  obtain ⟨repR', BA, hBA⟩ := aut.att
  obtain ⟨Cμ, hCμ⟩ := NormFunctor.HodgeTateWeightBound.mu_bdd rep pcr
  obtain ⟨Cμ', hCμ'⟩ := NormFunctor.HodgeTateWeightBound.mu_bdd repR' potCrystallineCharacter
  set A₀ : ℕ := Cμ + Cμ' + n' * 1 with hA₀
  have irrH : DeRhamReciprocity.IsIrreducibleOnCyclotomicTower K R' := top_le_iff.1 (span.2 ▸ Submodule.span_mono (Set.image_mono fun x hx => hx.1))
  obtain ⟨a, Y₃, av3, gram⟩ := h5' b2 p (n' * 1) K R' fK repR' irrH
  obtain ⟨q, hq0, hq⟩ := Nat.exists_infinite_primes (B₀.sup id + p + 1)
  obtain ⟨BR, hBR⟩ := unr
  set B : Finset ℕ := insert p (insert q
    ((Finset.range ((2 * (n' * 1) + 1) ^ 2 + 1)).filter Nat.Prime ∪ BR ∪ BA ∪ B₀)) with hBd
  have pB : p ∈ B := Finset.mem_insert_self _ _
  have smallB : ∀ x ≤ (2 * (n' * 1) + 1) ^ 2, x.Prime → x ∈ B := fun x hx px =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), px⟩)))))
  have qp : q ≠ p := by omega
  have qB₀ : q ∉ B₀ := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this; omega
  have B0B : B₀ ⊆ B := fun x hx => by simp [hBd, hx]
  have auxB : ∃ b ∈ B, b.Prime ∧ b ≠ p ∧ b ∉ B₀ := ⟨q, by simp [hBd], hq, qp, qB₀⟩
  have offR : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P R := fun P hP o =>
    hBR P hP fun q hq pr => o q (by simp [hBd, hq]) pr
  have offA : ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, Off B P → _ := fun P hP o =>
    hBA P hP fun q hq pr => o q (by simp [hBd, hq]) pr
  have := av.fin
  have := av3.fin
  obtain ⟨Y₁, av1, YY1, keep⟩ := b2 p K Bool (fun _ => n' * 1) (fun b => if b then R else R') (Y ⊔ Y₃) fK
    (fun b => by cases b <;> simpa using ‹_›) inferInstance
  obtain ⟨L, E₀, k₀, k₁, ext1, -, base, rk, decE, k₀le, k₀2, deck, k₁le, k₁rk, deck₁⟩ :=
    h1 K Y₁ B p ((n' * 1) ^ 2 + 14 + 2 * (n' * 1) + 2) Fact.out fK av1
  have fL : Fd L := ext1.fd
  have KL : K ≤ L := b3.2.2.2.1 K L Y₁ ext1
  have : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := @NumberField.mk _ _ inferInstance fL.1.fd
  have gLK : Gal L ≤ Gal K := NormFunctor.ConjugateBoxCondition.gal_anti KL
  have keepL : ∀ x ∈ Gal K, ∃ h ∈ Gal L, eps p h = eps p x ∧ R h = R x ∧ R' h = R' x := fun x hx => by
    obtain ⟨h, hh, he, -, hρ⟩ := keep L KL inferInstance ext1.disj x hx
    exact ⟨h, hh, he, by simpa using hρ true, by simpa using hρ false⟩
  have spanL := NormFunctor.ConjugateBoxCondition.span_of_forall_exists_eq keepL span
  obtain ⟨c, hc⟩ := NormFunctor.ConjugateBoxCondition.conj_ex
  obtain ⟨r, r', pr, offp, er, er', -, -, -, -⟩ := h3 p (n' * 1) L B R R' c (by omega) fL pB hc
    (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') (fun x hx => cg x (gLK hx)) spanL
    (fun P hP o => ⟨NormFunctor.ConjugateBoxCondition.unram_mono gLK (offR P hP o), NormFunctor.ConjugateBoxCondition.unram_mono gLK (offA P hP o).2.1⟩)
    (fun P hP hp => ⟨NormFunctor.ConjugateBoxCondition.monEq_mono gLK (off P hP hp).1, NormFunctor.ConjugateBoxCondition.generic_mono₂ fL.1.fd KL (off P hP hp).2⟩)
  set lo' : ℤ := min (lo A₀) (-A₀) with hlo'
  set hi' : ℤ := max (hi A₀) A₀ with hhi'
  have lohi' : lo' ≤ hi' := (min_le_left _ _).trans ((lohi A₀).trans (le_max_left _ _))
  have relR : ∀ X : Rep (n' * 1) (Ol p), DeRhamReciprocity.IsConnectedOverP X X := fun X P j _ _ _ => Relation.ReflTransGen.refl
  have weightsSymmetricTwistProductHyp := ((b5 p (n' * 1) K R R μ fK rep rep pcr pcr (relR R)).1 L KL fL).1
  have pcrL' := ((b5 p (n' * 1) K R' R' μ' fK repR' repR' potCrystallineCharacter potCrystallineCharacter (relR R')).1 L KL fL).1
  have bnd : ∀ j, ∀ x ∈ μ j + μ' j, lo' ≤ x ∧ x ≤ hi' := fun j x hx => by
    have hb : |x| ≤ (A₀ : ℤ) := by
      rcases Multiset.mem_add.1 hx with h | h
      · exact (hCμ j x h).trans (by rw [hA₀]; push_cast; omega)
      · exact (hCμ' j x h).trans (by rw [hA₀]; push_cast; omega)
    rw [abs_le] at hb
    exact ⟨(min_le_right _ _).trans hb.1, hb.2.trans (le_max_right _ _)⟩
  have atp := hA p n' L μ μ' R R' lo' hi' (by omega) inferInstance (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep)
    (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') weightsSymmetricTwistProductHyp pcrL' reg nb nb' bnd
  have := av1.fin
  obtain ⟨Y₂, av2, le2⟩ := b3.1 L (Y₁ ⊔ L) fL inferInstance
  have Y12 : Y₁ ≤ Y₂ := le_sup_left.trans le2
  obtain ⟨N, fN, hN⟩ := hSL p (n' * 1) ι K μ' R' fK repR' potCrystallineCharacter pure
  have fZN : FiniteDimensional ℚ ↥(Z₀ ⊔ N : Fld) := by
    have := fZ; have := fN; infer_instance
  have htμ : ChangeOfWeight.HodgeTateGaloisInvariant L μ := fun j g hg => NormFunctor.HodgeTateWeightBound.dep (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) weightsSymmetricTwistProductHyp j hg
  have htμ' : ChangeOfWeight.HodgeTateGaloisInvariant L μ' := fun j g hg => NormFunctor.HodgeTateWeightBound.dep (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') pcrL' j hg
  have gramA : ∀ L' : Fld, FieldTower₃ L L' → Fd L' → LinearlyDisjointFromGalois (kp L) (kp L') Y₂ → ChangeOfWeight.CyclotomicGramBound L' a R' :=
    fun L' tw fL' dj' => by
      have LL' : L ≤ L' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
      have KL' : K ≤ L' := KL.trans LL'
      have dK : LinearlyDisjointFromGalois K L' Y₁ := (b3.2.1 K L L' Y₁ Y₂ ext1
        (b3.2.2.1 L L' Y₂ fL tw (NormFunctor.ConjugateBoxCondition.disjoint_of_disjoint_realSubfield fL fL' LL' av2.le dj')) Y12).disj
      exact gram L' KL' fL'.1.fd (b3.2.2.2.2.1 K L' Y₃ Y₁ dK (le_sup_right.trans YY1))
  obtain ⟨L', _, π, wt, tw, fL', dj, att, wtπ, wtH, hΦ⟩ := hP p n' 1 ι L B 1 r r' R R' μ μ'
    (FramedDeformation.crystallineBoxCondition p (n' * 1) lo' hi') (fun A => NormFunctor.torBox p (n' * 1) (lo A) (hi A))
    (fun A => FramedDeformation.crystallineBoxCondition p (n' * 1) (lo A) (hi A)) False (rad a) A₀ Y₂ (Z₀ ⊔ N) E₀ Φ
    pr offp er er' (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) (a2 p _ lo' hi' lohi').1 atp reg aut.reg htμ htμ'
    (a2 p _ lo' hi' lohi').2.1 (a2 p _ lo' hi' lohi').2.2.1
    (fun k P σ j _ hj hb => by obtain ⟨-, M, d, -⟩ := hb; exact (d.2 j hj).1)
    (fun _ => ⟨fun k P σ j _ hj hb => hb.1.2 j hj, rfl⟩)
    (fun A k P σ j _ hj hb => by obtain ⟨-, M, d, -⟩ := hb; exact (d.2 j hj).1) av2.fin av2.gal fZN base.iq base.le
    (fun A => (h6 a1 a2 p _ (lo A) (hi A) (lo A) (hi A) (lohi A) le_rfl le_rfl).1)
    (fun δ ε hδ hε => radp a δ ε hδ hε)
    (fun A => ⟨(a2 p (n' * 1) (lo A) (hi A) (lohi A)).1, (a2 p (n' * 1) (lo A) (hi A) (lohi A)).2.1,
      (a2 p (n' * 1) (lo A) (hi A) (lohi A)).2.2.1⟩) ⟨a, gramA⟩
    (fun A L' tw f => (h6 a1 a2 p _ (lo A) (hi A) (lo A) (hi A) (lohi A) le_rfl le_rfl).2.2 (kp L') L' 1 f.1.fd
      inf_le_left)
    (fun L' tw f => (h6 a1 a2 p _ (lo A₀) (hi A₀) lo' hi' (lohi A₀) (min_le_left _ _) (le_max_left _ _)).2.2
      (kp L') L' 1 f.1.fd inf_le_left)
    n1 (fun z hz => KL (mu z hz)) ⟨k₁, k₁le, by nlinarith, deck₁⟩
    (fun j x hx => by have := hCμ j x hx; rw [hA₀]; push_cast; omega)
    (fun j x hx => by have := hCμ' j x hx; rw [hA₀]; push_cast; omega) (by
      intro L' _ _ tw fL' spanL' dj' splB
      have LL' : L ≤ L' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
      have KL' : K ≤ L' := KL.trans LL'
      have irrL' : Irr (Gal L') (gen R') :=
        FramedDeformation.IrreducibleOfSpan.irr_of_span (S := CyclotomicTowerGroup p L') (fun x hx => (Subgroup.mem_inf.1 hx).1) spanL'
      obtain ⟨π₂, aut2, sph2, -⟩ := hB p (n' * 1) ι K L' (hf (n' * 1)) μ' R' π' (by omega) fK fL' KL' aut irrL'
      obtain ⟨⟨wt, wtπ⟩, frob⟩ := h5 l3 p (n' * 1) ι μ' L' R' π₂ n1 aut2 irrL'
      set S : Finset (Pl L') := (NormFunctor.SphericalLevelExistence.finite_SB (L := L') B).toFinset with hSdef
      have hS : ∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S) := fun w P h => by
        rw [NormFunctor.SphericalLevelExistence.off_iff B h]; simp [hSdef]
      have sphB : ∀ P : Ideal Zb, P.IsMaximal → Off B P ∨ (p : Zb) ∈ P → Sph π₂ P :=
        fun P hP h => sph2 P hP (h.elim (fun o => (offA P hP o).1) (fun hp => sphK P hP hp))
      have fok := h2 L L' E₀ k₀ B p (n' * 1) S Fact.out pB smallB fL LL' fL' base (by omega) decE k₀le k₀2 deck hS
      have sphW : ∀ w ∉ S, (π₂.loc w).Sph := fun w hw => by
        obtain ⟨P, ov⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ w
        exact NormFunctor.SphericalLevelExistence.sph_at ov (sph2 P ov.1 (offA P ov.1 ((hS w P ov).2 hw)).1)
      have mat : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L' P R' (UnitaryTraceFormula.NormalizedHeckePolynomial (n' * 1) w (AutomorphicTensorProduct.sat (π₂.loc w))) :=
        fun w hw P ov => frob w P ov (((hS w P ov).2 hw) p pB Fact.out) (sphW w hw)
          (sphW _ (by simpa [hSdef, NormFunctor.SphericalLevelExistence.cP_mem_SB_iff] using hw))
      have gr := gramA L' tw fL' dj'
      have splZ : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z₀ :=
        fun P hP h => (splB P hP h).trans (inf_le_inf_left _ (NormFunctor.ConjugateBoxCondition.gal_anti le_sup_left))
      obtain ⟨J, good, fix, kgl, ds, hJΦ⟩ :=
        hH L' E₀ B π₂ wt S a KL' B0B pB auxB aut2 sphB wtπ irrL' splZ hS fok mat gr
      obtain ⟨E₃, fE₃, sp⟩ := hN L' KL' fL'.1.fd fun P hP hp g hg => by
        have h := splB P hP (fun o => o p pB Fact.out hp)
          (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, NormFunctor.ConjugateBoxCondition.gal_anti fL'.1.le (Subgroup.mem_inf.1 hg).2⟩)
        exact NormFunctor.ConjugateBoxCondition.gal_anti le_sup_right (Subgroup.mem_inf.1 h).2
      exact ⟨wt, π₂, J, S, ⟨wtπ, good, fix, NormFunctor.ConjugateBoxCondition.isRep_mono (NormFunctor.ConjugateBoxCondition.gal_anti KL') repR', mat⟩,
        NormFunctor.HodgeTateWeightBound.inf_of (by omega) aut2 wtπ, fok, (by
          refine (congrArg (fun J' => IsHyperspecialOutsideLevel p J' S) ?_).mpr good
          funext w; split_ifs with h; exacts [(kgl w h).symm, rfl]),
        hSu p (n' * 1) ι μ' L' R' π₂ S (by omega) aut2 (fun w hw => ⟨sphW w hw, mat w hw⟩), ⟨E₃, fE₃, sp⟩,
        fun τ i => (NormFunctor.HodgeTateWeightBound.wt_bound (by omega) aut2 wtπ hCμ' τ i).trans (by rw [hA₀]; push_cast; omega),
        fun w hw => (kgl w hw).trans (if_neg id).symm, hS, ds, fun _ _ π _ fixπ => hJΦ π fixπ⟩)
  have LL' : L ≤ L' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
  have e2 : DeRhamReciprocity.Ext L L' Y₂ := b3.2.2.1 L L' Y₂ fL tw (NormFunctor.ConjugateBoxCondition.disjoint_of_disjoint_realSubfield fL fL' LL' av2.le dj)
  have e3 := b3.2.1 K L L' Y₁ Y₂ ext1 e2 Y12
  exact ⟨L', inferInstance, π, wt, ⟨e3.fd, e3.chain, b3.2.2.2.2.1 K L' Y Y₁ e3.disj (le_sup_left.trans YY1)⟩,
    att, wtπ, wtH, hΦ⟩

theorem lifting_of_phi_lifting (h : NormFunctor.C.LiftPhiY) (hD : ChangeOfWeight.T.DegreeShiftingLocalGlobalWeight) (h4 : NormFunctor.C.LevEx) (h7 : NormFunctor.C.EndN) : DeRhamReciprocity.LiftingChangeOfWeightPure := by
  intro p n _ ι K Y _ μ μ' R R' π' n1 fK mu av rep unr aut sph cg span off pcr reg potCrystallineCharacter nb nb' pure
  obtain ⟨lo, hi, lohi, hD'⟩ := hD n n1
  obtain ⟨rad, radp, hDS⟩ := hD' p
  obtain ⟨L, _, π, wt, ext, att, wtπ, wtnu, sphL⟩ := h p n ι K Y μ μ' R R' π' ∅ ⊥ lo hi rad
    (fun L' _ π => DeRhamReciprocity.IsSphericalOverP p π) n1 fK mu av rep unr aut sph cg span off pcr reg potCrystallineCharacter nb nb' pure inferInstance lohi radp (by
      intro L' _ _ E₀ B π₁ wt S a KL' B0B pB auxB aut1 sphB wtπ1 irr1 locZ hS fok mat gram
      obtain ⟨q, qB, qp, qne, -⟩ := auxB
      obtain ⟨J, S', good, fix, hS', kgl, prin, sphAll⟩ := h4 L' n p ι (by omega) π₁ B pB ⟨q, qB, qp, qne⟩ sphB
      have SS : S' = S := Finset.ext fun w => by
        obtain ⟨P, ov⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ w
        exact not_iff_not.mp ((hS' w P ov).symm.trans (hS w P ov))
      subst SS
      exact ⟨J, good, fix, kgl, fun δ₀ hδ => hDS L' ι J S' E₀ R' a δ₀ fok
        (fun z hz => KL' (mu z (by rw [mul_comm, pow_mul, hz, one_pow]))) good kgl prin aut1.att.1
        (fun w hw P ov => (mat w hw P ov).1) gram hδ, fun π fixπ => sphAll π fixπ⟩)
  have : IsCMField L := LocallySymmetricDeRham.HeckeIwahoriComparison.cm_of ext.fd.1
  obtain ⟨e, π₀, aut0, sph0⟩ := h7 p n ι μ L R π wt (by omega) reg wtπ wtnu att
  exact ⟨L, inferInstance, e, π₀, ext, aut0, fun P hP hp => sph0 P hP (sphL P hP hp)⟩

end NormFunctor.C

end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
namespace SecondLiftingLemmas

theorem exists_j (p : ℕ) [Fact p.Prime] : Nonempty (Qb →+* Ql p) :=
  ⟨(IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Ql p)).toRingHom⟩

theorem sat_one {l m : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {μ : HodgeTateWeightFamily l} {L : Fld} [NumberField L] [IsCMField L]
    {R' : Rep m (Ol l)} {π' : Cusp L (Fin m)} (hm : 0 < m) (hA : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (AutomorphyLifting.E.hf m) μ R' π')
    (w : Pl L) (hs : (π'.loc w).Sph) : ∀ z ∈ AutomorphicTensorProduct.sat (π'.loc w), ‖z‖ = 1 := by
  obtain ⟨j⟩ := exists_j l
  have hc : ∃ φ, CyclicBaseChange.Cong 1 (CyclicBaseChange.exI φ (AutomorphicTensorProduct.cf π' hm)) := by
    refine ⟨PolarisedDeformation.rsC L (ι.toRingHom.comp j), fun a ha b hb => ?_⟩
    have e : CyclicBaseChange.exI (PolarisedDeformation.rsC L (ι.toRingHom.comp j)) (AutomorphicTensorProduct.cf π' hm) = (π'.inf (PolarisedDeformation.rsC L (ι.toRingHom.comp j))).map (·.re) := rfl
    rw [e, hA.inf j, Multiset.map_map] at ha hb
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hb
    refine ⟨y - x, ?_⟩
    simp
  exact (UnitaryTraceFormula.TwistInfinitesimalCharacter.mod_one CyclicBaseChange.Top.inn CyclicBaseChange.Top.pInf CyclicBaseChange.Top.exponentDictionary_holds (AutomorphicTensorProduct.cf π' hm) hA.uni hc).1 w hs

theorem seedPu : NormFunctor.C.SeedPureOffS := by
  intro l m _ ι μ L _ _ R' π' S hm hA hS w hw P φ ov hF α hα
  obtain ⟨hsph, hfr⟩ := hS w hw
  have hH := (hfr P ov).2 φ hF
  have hr : ((gen R' φ⁻¹).val.charpoly.map ι.toRingHom).IsRoot (ι α) := hα.map
  rw [hH] at hr
  simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, IsRoot, eval_multiset_prod, Multiset.map_map, Function.comp_apply, eval_sub, eval_X, eval_C] at hr
  obtain ⟨t, ht, h0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hr)
  have e : ι α = (SymplecticTransfer.qv w : ℂ) ^ (((m : ℂ) - 1) / 2) * t := sub_eq_zero.1 h0
  have q0 : (0 : ℝ) < SymplecticTransfer.qv w := by linarith [BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ w]
  rw [e, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0, sat_one hm hA w hsph t ht, mul_one,
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul q0.le]
  show SymplecticTransfer.qv w ^ _ = SymplecticTransfer.qv w ^ _
  congr 1
  rw [Nat.cast_sub hm]
  simp

end SecondLiftingLemmas
end NormFunctor
end
end
