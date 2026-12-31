import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.UnitaryBaseChange
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.FrobeniusFlagRoots
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Statements
import Gln.Reciprocity.RegularWeight.PadicGroups.ParahoricVectors.FixedVectors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.ChangeOfWeightLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.NonpolarisedIwahoriLifting
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.FrobeniusTraces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.DeRhamLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PreliminaryField.TotallyRealSubfield
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
open NormFunctor
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
namespace ParahoricSemistableLifting

theorem phi_of {p N : ℕ} [Fact p.Prime] {L L' : Fld} [NumberField L'] (R : Rep N (Ol p)) (P₀ : Ideal Zb)
    (hN : 0 < N) (row : Ideal Zb → SymplecticTransfer.Blocks N)
    (hrow : ∀ (j : Qb →+* Ql p) (k : Fld) J, PadicHodge.Ind j P₀ → L ≤ k → FiniteDimensional ℚ k →
      TyL J (PadicHodge.localGaloisComap j k P₀) (PadicHodge.localPullbackRep j R) → IsRowType (row P₀) J)
    (LL' : L ≤ L') (fL' : FiniteDimensional ℚ L') (π : Cusp L' (Fin N)) (hp : (p : Zb) ∈ P₀)
    (par : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (p : Zb) ∈ P →
      AutomorphicRepresentationsGL.Fixes (π.loc (PolarisedDeformation.pt L' P hP).v) (AutomorphicTensorProduct.Par _ (row P))) : SemistableCompatibility.Z.MonodromyLeType R P₀ L' π := by
  intro hP j J hj hJ k
  obtain ⟨lam, hs, hrk, hr, hsz⟩ := hrow j L' J hj LL' fL' hJ
  exact (NormFunctor.IwahoriParahoricFixedVectors.jordanTypePowerRank_le_of_parahoricFixed π P₀ hP hN lam hs ⟨hP, row P₀, hr, hsz, par P₀ hP hp⟩ k).trans (hrk k)

theorem core (hP : SemistableCompatibility.ParahoricLifting.T.PTwoCP) (hA : SemistableCompatibility.T.SemistableConditionsWithRows) (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified) (iwP : AutomorphyLifting.T.PotentiallyIwahoriLevel) (bsl : SemistableCompatibility.T.BoxSLaw)
    (algB : SemistableCompatibility.CrystallineLimits.AlgBox) (hB : ChangeOfWeight.T.BcY) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses)
    (p n₀ m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ μ' : HodgeTateWeightFamily p)
    (R R' : Rep (n₀ * m) (Ol p)) (π' : Cusp K (Fin (n₀ * m))) (P₀ : Ideal Zb) (hP₀ : P₀.IsMaximal)
    (hp₀ : (p : Zb) ∈ P₀) (lo hi : ℕ → ℤ) (lohi : ∀ A, lo A ≤ hi A)
    (rad : ℕ → ℝ → ℝ → ℝ) (radp : ∀ a δ₀ ε, 0 < δ₀ → 0 < ε → 0 < rad a δ₀ ε)
    (hDS : ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql p ≃+* ℂ) (J : LvJ L (n₀ * m)) (S : Finset (Pl L))
      (E₀ : Fld) (R' : Rep (n₀ * m) (Ol p)) (a : ℕ) (δ₀ : ℝ), AdmissibleFieldData p (n₀ * m) L E₀ S →
      (∀ z : Qb, z ^ p = 1 → z ∈ L) → IsHyperspecialOutsideLevel p J S →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → 2 * (n₀ * m) ≤ PerfectRingCohomology.deg p L P) →
      (∀ w ∈ UnitaryTraceFormula.ovP L p, J w = AutomorphicRepresentationsGL.Iw w (n₀ * m)) → IsPrincipalCongruenceLevel p J → IsRep (Gal L) R' →
      (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R') → ChangeOfWeight.CyclotomicGramBound L a R' → 0 < δ₀ →
      ChangeOfWeight.DegreeShiftingAllWeights ι J S E₀ (fun A => torBoxS p (n₀ * m) (lo A) (hi A)) R' δ₀ (rad a δ₀))
    (n1 : 1 < n₀ * m) (fK : Fd K) (mu : DeRhamReciprocity.ContainsTwoPRootsOfUnity p K) (fY : FiniteDimensional ℚ Y) (rep : IsRep (Gal K) R)
    (unr : AutomorphyLifting.UnrAe K R) (aut : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False K ι (hf (n₀ * m)) μ' R' π')
    (cg : ∀ g ∈ Gal K, red R g = red R' g) (span : DeRhamReciprocity.RegularElementsSpan₂ K R R')
    (off : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → DeRhamReciprocity.MonEq K P R R' ∧ DeRhamReciprocity.IsPotentiallyGenericAt K P R')
    (drR : DrW K μ R) (reg : DworkFamily.IsRegularHodgeTate (n₀ * m) μ) (drR' : DrW K μ' R')
    (pure : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
      ∃ H w, IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j R')) (stb : StBase R' R)
    (deg : ∀ L' : Fld, K ≤ L' → FiniteDimensional ℚ L' → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      2 * (n₀ * m) ≤ PerfectRingCohomology.deg p L' P)
    (hPure : ∀ (L : Fld) [NumberField L] [IsCMField L] (π : Cusp L (Fin (n₀ * m))) (S : Finset (Pl L)),
      DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (hf (n₀ * m)) μ' R' π → (∀ w ∉ S, (π.loc w).Sph) → (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → (p : Zb) ∉ P) →
      (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial (n₀ * m) w (AutomorphicTensorProduct.sat (π.loc w)))) → ChangeOfWeight.SeedPure ι L S R')
    (hSP : ∃ (Z' : Fld) (E₃ : Cf p), FiniteDimensional ℚ Z' ∧ FiniteDimensional ℚ_[p] E₃ ∧
      ∀ L' : Fld, K ≤ L' → FiniteDimensional ℚ L' →
        (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → AutomorphyLiftingStatement.loc L' P ≤ Gal Z') → ChangeOfWeight.IsSemistableInitialPoint L' R' True E₃) :
    ∃ (L : Fld) (_ : NumberField L) (π : Cusp L (Fin (n₀ * m))) (wt : (L →+* ℂ) → Fin (n₀ * m) → ℤ),
      DeRhamReciprocity.Ext K L Y ∧ IsAttachedHalfExponent π ι (hf (n₀ * m)) R ∧ π.Wt wt ∧ ChangeOfWeight.T.WeightMatchesHodgeTate ι L (hf (n₀ * m)) μ wt ∧ SemistableCompatibility.Z.MonodromyLeType R P₀ L π := by
  have : FiniteDimensional ℚ K := fK.1.fd
  have irrK : Irr (Gal K) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements K R') (fun x hx => hx.1.1) span.2
  obtain ⟨repR', BA, hBA⟩ := aut.att
  obtain ⟨Cμ, hCμ⟩ := DeRhamWeightBounds.mu_bdd rep drR
  obtain ⟨Cμ', hCμ'⟩ := DeRhamWeightBounds.mu_bdd repR' drR'
  set A₀ : ℕ := Cμ + Cμ' + n₀ * m with hA₀
  have irrH : DeRhamReciprocity.IsIrreducibleOnCyclotomicTower K R' := top_le_iff.1 (span.2 ▸ Submodule.span_mono (Set.image_mono fun x hx => hx.1))
  obtain ⟨a, Y₃, av3, gram⟩ := NormFunctor.C.gramU_holds b2 p (n₀ * m) K R' fK repR' irrH
  obtain ⟨BR, hBR⟩ := unr
  set B : Finset ℕ := insert p (insert (if p = 2 then 3 else 2)
    ((Finset.range ((2 * (n₀ * m) + 1) ^ 2 + 1)).filter Nat.Prime ∪ BR ∪ BA)) with hB'
  have pB : p ∈ B := Finset.mem_insert_self _ _
  have smallB : ∀ q ≤ (2 * (n₀ * m) + 1) ^ 2, q.Prime → q ∈ B := fun q hq pq =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), pq⟩))))
  have otherB : ∃ q ∈ B, q.Prime ∧ q ≠ p :=
    ⟨if p = 2 then 3 else 2, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      by split_ifs <;> norm_num, by split_ifs with h <;> omega⟩
  have offR : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P R := fun P hP o =>
    hBR P hP fun q hq pr => o q (by simp [hB', hq]) pr
  have offA : ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, Off B P → _ := fun P hP o =>
    hBA P hP fun q hq pr => o q (by simp [hB', hq]) pr
  have := av3.fin
  obtain ⟨Y₁, av1, YY1, keep⟩ := b2 p K Bool (fun _ => n₀ * m) (fun b => if b then R else R') (Y ⊔ Y₃) fK
    (fun b => by cases b <;> simpa using ‹_›) inferInstance
  obtain ⟨L, E₀, k₀, k₁, ext1, -, base, rk, decE, k₀le, k₀2, deck, k₁le, k₁rk, deck₁⟩ :=
    NormFunctor.C.preFld2M K Y₁ B p ((n₀ * m) ^ 2 + 14 + 2 * (n₀ * m) + 2) Fact.out fK av1
  have fL : Fd L := ext1.fd
  have KL : K ≤ L := b3.2.2.2.1 K L Y₁ ext1
  have : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := @NumberField.mk _ _ inferInstance fL.1.fd
  have gLK : Gal L ≤ Gal K := NormFunctor.ConjugateBoxCondition.gal_anti KL
  have keepL : ∀ x ∈ Gal K, ∃ h ∈ Gal L, eps p h = eps p x ∧ R h = R x ∧ R' h = R' x := fun x hx => by
    obtain ⟨h, hh, he, -, hρ⟩ := keep L KL inferInstance ext1.disj x hx
    exact ⟨h, hh, he, by simpa using hρ true, by simpa using hρ false⟩
  have spanL := NormFunctor.ConjugateBoxCondition.span_of_forall_exists_eq keepL span
  have irrL : Irr (Gal L) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements L R') (fun x hx => hx.1.1) spanL.2
  obtain ⟨πL, autL, sphL, -⟩ := hB p (n₀ * m) ι K L (hf (n₀ * m)) μ' R' π' (by omega) fK fL KL aut irrL
  obtain ⟨NL, fNL, hNL⟩ := iwP (n₀ * m) L πL (by omega) fL autL.uni
  obtain ⟨c, hc⟩ := NormFunctor.ConjugateBoxCondition.conj_ex
  obtain ⟨r, r', pr, offp, er, er', -, -, -, -⟩ := NormFunctor.C.grExM p (n₀ * m) L B R R' c (by omega) fL pB hc
    (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') (fun x hx => cg x (gLK hx)) spanL
    (fun P hP o => ⟨NormFunctor.ConjugateBoxCondition.unram_mono gLK (offR P hP o), NormFunctor.ConjugateBoxCondition.unram_mono gLK (offA P hP o).2.1⟩)
    (fun P hP hp => ⟨NormFunctor.ConjugateBoxCondition.monEq_mono gLK (off P hP hp).1, NormFunctor.ConjugateBoxCondition.generic_mono₂ fL.1.fd KL (off P hP hp).2⟩)
  have lohi₀ := lohi A₀
  set lo' : ℤ := min (lo A₀) (-A₀) with hlo'
  set hi' : ℤ := max (hi A₀) A₀ with hhi'
  have lohi' : lo' ≤ hi' := (min_le_left _ _).trans (lohi₀.trans (le_max_left _ _))
  have bnd : ∀ j, ∀ x ∈ μ j + μ' j, lo' ≤ x ∧ x ≤ hi' := fun j x hx => by
    have hb : |x| ≤ (A₀ : ℤ) := by
      rcases Multiset.mem_add.1 hx with h | h
      · exact (hCμ j x h).trans (by rw [hA₀]; push_cast; omega)
      · exact (hCμ' j x h).trans (by rw [hA₀]; push_cast; omega)
    rw [abs_le] at hb
    exact ⟨(min_le_right _ _).trans hb.1, hb.2.trans (le_max_right _ _)⟩
  obtain ⟨row, rinv, atp, hrow⟩ := hA p n₀ m ι L μ μ' R R' lo' hi' P₀ hP₀ hp₀ n1 inferInstance (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep)
    (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') (DeRhamWeightBounds.drW_of_le inferInstance KL drR) (DeRhamWeightBounds.drW_of_le inferInstance KL drR')
    pure stb bnd
  have := av1.fin
  obtain ⟨Y₂, av2, le2⟩ := b3.1 L (Y₁ ⊔ L) fL inferInstance
  have Y12 : Y₁ ≤ Y₂ := le_sup_left.trans le2
  have gramL : ∀ L' : Fld, FieldTower₃ L L' → Fd L' → LinearlyDisjointFromGalois (kp L) (kp L') Y₂ → ChangeOfWeight.CyclotomicGramBound L' a R' := fun L' tw fL' dj => by
    have LL' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
    have e2 : DeRhamReciprocity.Ext L L' Y₂ := b3.2.2.1 L L' Y₂ fL tw (NormFunctor.ConjugateBoxCondition.disjoint_of_disjoint_realSubfield fL fL' LL' av2.le dj)
    have e3 := b3.2.1 K L L' Y₁ Y₂ ext1 e2 Y12
    exact gram L' (KL.trans LL') fL'.1.fd (b3.2.2.2.2.1 K L' Y₃ Y₁ e3.disj (le_sup_right.trans YY1))
  obtain ⟨Z', E₃, fZ', fE₃, hE₃⟩ := hSP
  have := fNL
  have := fZ'
  have repL := NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep
  have repL' := NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR'
  have drL := DeRhamWeightBounds.drW_of_le inferInstance KL drR
  have drL' := DeRhamWeightBounds.drW_of_le inferInstance KL drR'
  have muL : ∀ z : Qb, z ^ p = 1 → z ∈ L := fun z hz => KL (mu z (by rw [mul_comm, pow_mul, hz, one_pow]))
  have closA := fun A => SemistableBoxClosure.closed_semistableBox algB p (n₀ * m) (lohi A) le_rfl le_rfl
  have clos0 := SemistableBoxClosure.closed_semistableBox algB p (n₀ * m) lohi₀ (min_le_left (lo A₀) (-A₀)) (le_max_left (hi A₀) A₀)
  obtain ⟨L', _, π, wt, tw, fL', dj, att, wtπ, wtH, hΦ⟩ := hP p n₀ m ι L B 1 r r' R R' μ μ'
    (semistableBox p (n₀ * m) lo' hi') (fun A => torBoxS p (n₀ * m) (lo A) (hi A))
    (fun A => semistableBox p (n₀ * m) (lo A) (hi A)) row (rad a) A₀ Y₂ (NL ⊔ Z') E₀ (fun L' _ π => SemistableCompatibility.Z.MonodromyLeType R P₀ L' π)
    pr offp er er' repL (SemistableBoxPlaceTransport.box_inv p _ lo' hi') rinv atp reg aut.reg (fun j g hg => DeRhamWeightBounds.dep repL drL j hg)
    (fun j g hg => DeRhamWeightBounds.dep repL' drL' j hg) (SemistableBoxPlaceTransport.box_tr p _ lo' hi') (bsl p _ lo' hi' lohi').2.2.1
    (fun k P σ j fk hj h => DeRhamWeightBounds.deRham_of_semistableBox hj h)
    (fun A k P σ j fk hj h => DeRhamWeightBounds.deRham_of_semistableBox hj h) av2.fin av2.gal inferInstance base.iq base.le
    (fun A => (closA A).1) (fun δ ε hδ hε => radp a δ ε hδ hε) (fun A => ⟨SemistableBoxPlaceTransport.box_inv p _ (lo A) (hi A), SemistableBoxPlaceTransport.box_tr p _ (lo A) (hi A),
      (bsl p _ (lo A) (hi A) (lohi A)).2.2.1⟩) ⟨a, gramL⟩
    (fun A L' tw f => (closA A).2.2 (kp L') L' 1 f.1.fd inf_le_left)
    (fun L' tw f => clos0.2.2 (kp L') L' 1 f.1.fd inf_le_left)
    n1 (fun z hz => KL (mu z hz)) ⟨k₁, k₁le, by linarith, deck₁⟩
    (fun j x hx => by have := hCμ j x hx; rw [hA₀]; push_cast; omega)
    (fun j x hx => by have := hCμ' j x hx; rw [hA₀]; push_cast; omega)
    (fun L' _ _ tw fL' spanL' dj' splB => by
      obtain ⟨wt', π', J, S, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := InitialHodgeTateWeights.seed (μ := μ) (A₀ := A₀) l3 ι fL n1 autL pB smallB otherB
          (fun P hP o => sphL P hP (offA P hP o).1) hNL base (by omega) decE k₀le k₀2 deck muL
          (fun L' h f => deg L' (KL.trans h) f) gramL hDS hCμ' (by omega) L' tw fL' spanL' dj' (NormFunctor.ConjugateBoxCondition.gal_anti le_sup_left) splB (hPure L')
          fun h => ⟨E₃, fE₃, hE₃ L' (KL.trans (FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw)) fL'.1.fd
            fun P hP hp => (h P hP hp).trans (NormFunctor.ConjugateBoxCondition.gal_anti le_sup_right)⟩
      exact ⟨wt', π', J, S, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun _ _ π₁ _ _ par =>
        phi_of R P₀ (by omega) row hrow (FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw) fL'.1.fd π₁ hp₀ par⟩)
  have LL' : L ≤ L' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
  have e2 : DeRhamReciprocity.Ext L L' Y₂ := b3.2.2.1 L L' Y₂ fL tw (NormFunctor.ConjugateBoxCondition.disjoint_of_disjoint_realSubfield fL fL' LL' av2.le dj)
  have e3 := b3.2.1 K L L' Y₁ Y₂ ext1 e2 Y12
  exact ⟨L', inferInstance, π, wt, ⟨e3.fd, e3.chain, b3.2.2.2.2.1 K L' Y Y₁ e3.disj (le_sup_left.trans YY1)⟩,
    att, wtπ, wtH, hΦ⟩

end ParahoricSemistableLifting
end SemistableCompatibility
