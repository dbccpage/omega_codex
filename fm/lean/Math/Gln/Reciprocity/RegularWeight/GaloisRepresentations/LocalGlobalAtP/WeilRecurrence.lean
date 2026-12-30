import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Statements02
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.NegativeDegreeTraces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.HeckePolynomials
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.MonodromyTraces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.InducedIrreducible
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace RegularReciprocity.SemisimpleCompatibilityAtP
open AutomorphyLifting.TrivialMonodromyCompatibility.WeilGroupTraceCharacter

def FrobeniusDegreeAtPlace : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Ideal Zb) (j : Qb →+* Ql p) (γ : DworkFamily.St.Γ p) (a b a1 b1 : ℕ),
  P.IsMaximal → DworkFamily.St.Ind j P → (∀ z : Zb, (DworkFamily.St.res j γ • z) ^ p ^ b1 - z ^ p ^ a1 ∈ P) → a + b1 = b + a1 → PadicHodge.Deg γ a b

def ResidueCardPrimePower : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] (P : Ideal Zb) (j : Qb →+* Ql l),
  P.IsMaximal → DworkFamily.St.Ind j P → ∃ f, GaloisComparison.qq k P = l ^ f

theorem lift_of (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) (hDZ : FrobeniusDegreeAtPlace) (wl : WeilDeligneTheory.T.Weil) (qp : ResidueCardPrimePower)
    {l m : ℕ} [Fact l.Prime] (π : AutomorphicRepresentationsGL.FC m) (P : Ideal Zb) (hP : P.IsMaximal) (j : Qb →+* Ql l) (hj : DworkFamily.St.Ind j P)
    (w : (π.pt P hP).W) : ∃ γ, γ ∈ DworkFamily.St.localGaloisSubgroup j π.k P ∧ DworkFamily.St.res j γ = w ∧ SemistableCompatibility.InWeilGroup γ := by
  obtain ⟨f, hf⟩ := qp l π.k P j hP hj
  have hD : (w : G) ∈ (π.pt P hP).D := (wl.le _).2 w.2
  obtain ⟨γ, hγ⟩ : (w : G) ∈ (PadicHodge.res j).range := ((hT l).range P j hj).symm ▸ hD.1
  have hγ' : DworkFamily.St.res j γ = w := hγ
  refine ⟨γ, ?_, hγ', ?_⟩
  · show DworkFamily.St.res j γ ∈ Dec P ⊓ Gal π.k
    rw [hγ']; exact hD
  · obtain ⟨n, hn⟩ := (wl.mem _ _).1 w.2
    obtain ⟨-, a, b, -, hz⟩ := hn
    refine ⟨f * a, f * b, hDZ l P j γ (f * a) (f * b) (f * a) (f * b) hP hj (fun z => ?_) (Nat.add_comm _ _)⟩
    have e := hz z
    rw [hγ']
    have hq : GaloisComparison.qq (π.pt P hP).k (π.pt P hP).P = l ^ f := hf
    rw [hq, ← pow_mul, ← pow_mul] at e
    exact e

theorem negativeDegreeRecurrence_of (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) (hW : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.WeilDeligneLaws p)
    (hDZ : FrobeniusDegreeAtPlace) (wl : WeilDeligneTheory.T.Weil) (qp : ResidueCardPrimePower) : NegativeDegreeRecurrence := by
  intro l m _ ι π r P hP j h R N hR hneg
  have hj : DworkFamily.St.Ind j P := h.2.2.2.2
  choose s hsL hsr hsW using lift_of hT hDZ wl qp π P hP j hj
  have inj : Function.Injective (DworkFamily.St.res j) := ((hT l).inj j).1
  have smul : ∀ a b : (π.pt P hP).W, s (a * b) = s a * s b := fun a b =>
    inj (by rw [map_mul, hsr, hsr, hsr]; rfl)
  have s1 : s 1 = 1 := inj (by rw [map_one, hsr]; rfl)
  obtain ⟨-, hunit, hmul, -, -⟩ := (hW l).str m _ _ R N hR
  have R1 : R 1 = 1 := by
    have e := hmul 1 (one_mem _) 1 (one_mem _) (s1 ▸ hsW 1) (s1 ▸ hsW 1)
    rw [mul_one] at e
    obtain ⟨u, hu⟩ := hunit 1 (one_mem _) (s1 ▸ hsW 1)
    have e2 : (u : Matrix (Fin m) (Fin m) (DworkFamily.St.PadicAlgClosure l)) * R (s 1) = u * 1 := by rw [mul_one, hu, s1]; exact e.symm
    rw [← s1]; exact (Units.mul_right_inj u).1 e2
  let x := π.pt P hP
  let A : x.W →* Mat m ℂ :=
    { toFun := fun w => (R (s w)).map ι.toRingHom
      map_one' := by simp only [s1, R1, Matrix.map_one _ (map_zero _) (map_one _)]
      map_mul' := fun a b => by
        simp only [smul a b, hmul _ (hsL a) _ (hsL b) (hsW a) (hsW b), Matrix.map_mul] }
  obtain ⟨V, hV⟩ := LocalCoefficients.Det.ex_wd (π.normalizedTwistParameter P hP) (AutomorphyLifting.TrivialMonodromyCompatibility.localParameterDimension_holds m π P hP h.1)
  have key := tr_all A V.ρ (fun w hw => by
    have e := hneg (s w) (hsL w) (by rw [hsr]; exact w.2) (by rw [hsr]; exact hw)
    unfold TrAt at e
    rw [hsr] at e
    have c := congrFun (WeilDeligneTheory.P.character_par V) (w : G)
    rw [hV, ch, subgroupExtendByZero_coe] at c
    show (((R (s w)).map ι.toRingHom)).trace = _
    rw [tr_map, ← c]; exact e)
  intro γ hγ hw
  have hs : s ⟨_, hw⟩ = γ := inj (by rw [hsr])
  have c := congrFun (WeilDeligneTheory.P.character_par V) (DworkFamily.St.res j γ)
  rw [hV, ch, subgroupExtendByZero_of_mem₂ _ hw] at c
  have k := key ⟨_, hw⟩
  unfold TrAt
  rw [c, ← k]
  show _ = (((R (s ⟨_, hw⟩)).map ι.toRingHom)).trace
  rw [tr_map, hs]; rfl

end RegularReciprocity.SemisimpleCompatibilityAtP
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace RegularReciprocity.SemisimpleCompatibilityAtP

def IndMem : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (P : Ideal Zb), DworkFamily.St.Ind j P → (l : Zb) ∈ P

def FinRes : Prop := ∀ (k : Fld) [FiniteDimensional ℚ k] (P : Ideal Zb) [P.IsMaximal], Finite (𝓞 k ⧸ P.under (𝓞 k))

theorem qPow_of (im : IndMem) (fr : FinRes) : ResidueCardPrimePower := by
  intro l _ k _ P j hP hj
  have hl := im l j P hj
  haveI := hP
  haveI : (P.under (𝓞 k)).IsMaximal := Ideal.IsMaximal.under (𝓞 k) P
  letI := Ideal.Quotient.field (P.under (𝓞 k))
  haveI := fr k P
  haveI := Fintype.ofFinite (𝓞 k ⧸ P.under (𝓞 k))
  have h0 : ((l : ℕ) : 𝓞 k ⧸ P.under (𝓞 k)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (P.under (𝓞 k))), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap, map_natCast]
    exact hl
  obtain ⟨n, hp, hc⟩ := FiniteField.card (𝓞 k ⧸ P.under (𝓞 k)) (ringChar (𝓞 k ⧸ P.under (𝓞 k)))
  have hd : ringChar (𝓞 k ⧸ P.under (𝓞 k)) ∣ l := (ringChar.spec _ l).1 h0
  have he : ringChar (𝓞 k ⧸ P.under (𝓞 k)) = l :=
    ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : l.Prime)).1 hd)
  refine ⟨n, ?_⟩
  unfold GaloisComparison.qq
  rw [Nat.card_eq_fintype_card, hc, he]

end RegularReciprocity.SemisimpleCompatibilityAtP
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace RegularReciprocity.SemisimpleCompatibilityAtP

def WeilDeligneTraceIdentity : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
  (hP : P.IsMaximal) (j : Qb →+* Ql l), Hyp l m ι π r P j →
  ∀ γ ∈ DworkFamily.St.localGaloisSubgroup j π.k P, DworkFamily.St.res j γ ∈ (π.pt P hP).W → deg π.k P (DworkFamily.St.res j γ) < 0 →
  ∃ (H : Subgroup (DworkFamily.St.Γ l)) (R' : DworkFamily.St.Γ l → Matrix (Fin m) (Fin m) (DworkFamily.St.PadicAlgClosure l)) (N' : Matrix (Fin m) (Fin m) (DworkFamily.St.PadicAlgClosure l)),
    IsOpen (H : Set (DworkFamily.St.Γ l)) ∧ H ≤ DworkFamily.St.localGaloisSubgroup j π.k P ∧ γ ∈ H ∧ PadicHodge.IsWeilDeligneRepOf H (DworkFamily.St.pullbackToLocalGalois j (gen r)) R' N' ∧
    TrAt ι π P hP j R' γ

theorem isWD_of_le_of_isOpen {l n : ℕ} [Fact l.Prime] {H0 H : Subgroup (DworkFamily.St.Γ l)} {ρ : DworkFamily.St.LocalGaloisMatrixFunction l n}
    {R : DworkFamily.St.Γ l → Matrix (Fin n) (Fin n) (DworkFamily.St.PadicAlgClosure l)} {N : Matrix (Fin n) (Fin n) (DworkFamily.St.PadicAlgClosure l)}
    (h : PadicHodge.IsWeilDeligneRepOf H0 ρ R N) (le : H ≤ H0) (o : IsOpen (H : Set (DworkFamily.St.Γ l))) : PadicHodge.IsWeilDeligneRepOf H ρ R N := by
  obtain ⟨⟨-, hm, hc⟩, H', W, o', -, hact, hN, hφ⟩ := h
  refine ⟨⟨o, fun a ha b hb => hm a (le ha) b (le hb), hc.mono le⟩, H' ⊓ H, W, ?_, inf_le_right,
    fun g hg => hact g hg.1, hN, fun g hg => hφ g (le hg)⟩
  rw [Subgroup.coe_inf]; exact o'.inter o

theorem tr_conj {n : ℕ} {E : Type} [Field E] (A B : Matrix (Fin n) (Fin n) E) (Y : GL (Fin n) E)
    (h : B * Y.val = Y.val * A) : B.trace = A.trace := by
  have e : B = Y.val * A * Y⁻¹.val := by
    rw [← h, mul_assoc, Units.mul_inv, mul_one]
  rw [e, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

theorem traceAtNegativeDegree_of (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) (hW : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.WeilDeligneLaws p)
    (hDZ : FrobeniusDegreeAtPlace) (wl : WeilDeligneTheory.T.Weil) (qp : ResidueCardPrimePower) (mw : WeilDeligneTraceIdentity) : TraceAtNegativeDegree := by
  intro l m _ ι π r P hP j h R N hR γ hγ hw hd
  obtain ⟨H, R', N', o, le, hγH, hR', tr⟩ := mw l m ι π r P hP j h γ hγ hw hd
  obtain ⟨Y, -, hY⟩ := (hW l).uq m H _ R N R' N' (isWD_of_le_of_isOpen hR le o) hR'
  obtain ⟨γ', -, e, hi⟩ := lift_of hT hDZ wl qp π P hP j h.2.2.2.2 ⟨_, hw⟩
  have ee : γ' = γ := ((hT l).inj j).1 e
  subst ee
  unfold TrAt at tr ⊢
  rw [← tr, tr_conj (R γ') (R' γ') Y (hY γ' hγH hi)]

end RegularReciprocity.SemisimpleCompatibilityAtP
end
end
section
open scoped NumberField Classical Pointwise
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SemisimpleCompatibilityAtP
open RegularReciprocity.RestrictedParameterSupport (plK ptK)

def ExistsCMFieldInverseFrobenius : Prop := ∀ (l m : ℕ) [Fact l.Prime] (π : AutomorphicRepresentationsGL.FC m) (P : Ideal Zb) (hP : P.IsMaximal) (j : Qb →+* Ql l),
  0 < m → RegularReciprocity.Nice π.k → DworkFamily.St.Ind j P → ∀ g ∈ (π.pt P hP).W, deg π.k P g < 0 →
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (hkK : π.k ≤ K), IsFrob K P g⁻¹ ∧
    plK K P hP ∈ UnitaryTraceFormula.ovP K l ∧ cP (plK K P hP) ≠ plK K P hP ∧
    (∀ Q : Ideal Zb, Q.IsMaximal → (∃ h ∈ RegularReciprocity.GalP K, Q = h • P) → 2 * m ≤ PerfectRingCohomology.deg l K Q) ∧
    SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt P hP) (ptK K P hP) 1 (π.normalizedTwistParameter P hP))) ∧
    ∀ c, St.IsComplexConjugationElement c → ∀ hc : (c • P).IsMaximal,
      SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt (c • P) hc) (ptK K (c • P) hc) 1 (π.normalizedTwistParameter (c • P) hc)))

def IwahoriMemberHypotheses {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K] [IsCMField K] (u : Pl K) (v : UnitarySimilitudeShimura.Over K u)
    (n : ℕ) (ρ : DworkFamily.St.Rep l n) (β : Fin n → Ql l) : Prop :=
  ∃ (f : AutomorphicRepresentationsGL.Cusp K (Fin n)) (hn : 0 < n) (hu : f.Unitary) (w : ℤ) (a a' : Fin n → ℂ), 2 ≤ n ∧
    World.Alg (W := W0) {RegularReciprocity.ofUnitaryCuspForm f hn hu} w ∧ World.Reg (W := W0) {RegularReciprocity.ofUnitaryCuspForm f hn hu} ∧ DworkFamily.St.IsRep K ρ ∧ St.IsSemisimpleOver K ρ ∧
    St.IsUnramifiedAlmostEverywhere K ρ ∧ World.FrobeniusSatakeMatch (W := W0) ι {RegularReciprocity.ofUnitaryCuspForm f hn hu} w ρ ∧ u ∈ UnitaryTraceFormula.ovP K l ∧ cP u ≠ u ∧ NonPolarizableAndCovers.HasIwahoriEigenvector (f.loc u) a ∧
    NonPolarizableAndCovers.HasIwahoriEigenvector (f.loc (cP u)) a' ∧ (∀ Q : Ideal Zb, Q.IsMaximal → (∃ g ∈ RegularReciprocity.GalP K, Q = g • v.P) → 2 * n ≤ PerfectRingCohomology.deg l K Q) ∧
    β = fun i => ι.symm ((Real.sqrt (SymplecticTransfer.qv u) : ℂ) ^ w * a i)

def AlgebraicCharacterHypotheses {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K] [IsCMField K] (u : Pl K) (v : UnitarySimilitudeShimura.Over K u)
    (ρ : DworkFamily.St.Rep l 1) (β : Fin 1 → Ql l) : Prop :=
  ∃ (f : AutomorphicRepresentationsGL.Cusp K (Fin 1)) (hu : f.Unitary) (w : ℤ) (a : Fin 1 → ℂ),
    World.Alg (W := W0) {RegularReciprocity.ofUnitaryCuspForm f one_pos hu} w ∧ DworkFamily.St.IsRep K ρ ∧ St.IsUnramifiedAlmostEverywhere K ρ ∧
    World.FrobeniusSatakeMatch (W := W0) ι {RegularReciprocity.ofUnitaryCuspForm f one_pos hu} w ρ ∧ u ∈ UnitaryTraceFormula.ovP K l ∧ NonPolarizableAndCovers.HasIwahoriEigenvector (f.loc u) a ∧
    β = fun i => ι.symm ((Real.sqrt (SymplecticTransfer.qv u) : ℂ) ^ w * a i)

def MemTr {l n : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) (K : Fld) (P : Ideal Zb) (ρ : DworkFamily.St.Rep l n) (β : Fin n → Ql l)
    (γ : DworkFamily.St.Γ l) : Prop :=
  ∃ R N, PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j ρ) R N ∧ (R γ).trace = ∑ i, β i

def BcP : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
  (hP : P.IsMaximal) (j : Qb →+* Ql l) (K : Fld) [NumberField K] [IsCMField K] (hkK : π.k ≤ K) (g : G),
  Hyp l m ι π r P j → g ∈ (π.pt P hP).W → IsFrob K P g⁻¹ → plK K P hP ∈ UnitaryTraceFormula.ovP K l → cP (plK K P hP) ≠ plK K P hP →
  (∀ Q : Ideal Zb, Q.IsMaximal → (∃ h ∈ RegularReciprocity.GalP K, Q = h • P) → 2 * m ≤ PerfectRingCohomology.deg l K Q) →
  SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt P hP) (ptK K P hP) 1 (π.normalizedTwistParameter P hP))) →
  (∀ c, St.IsComplexConjugationElement c → ∀ hc : (c • P).IsMaximal,
    SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP (π.pt (c • P) hc) (ptK K (c • P) hc) 1 (π.normalizedTwistParameter (c • P) hc)))) →
  ∃ (v : UnitarySimilitudeShimura.Over K (plK K P hP)) (I : Type) (_ : Fintype I) (N : I → ℕ) (σ : ∀ i, DworkFamily.St.Rep l (N i))
    (β : ∀ i, Fin (N i) → Ql l) (e : Fin m ≃ Σ i, Fin (N i)) (X : GL (Fin m) (Ql l)),
    v.P = P ∧ (∀ i, IwahoriMemberHypotheses ι K (plK K P hP) v (N i) (σ i) (β i) ∨
      ∃ h1 : N i = 1, AlgebraicCharacterHypotheses ι K (plK K P hP) v (h1 ▸ σ i) (h1 ▸ β i)) ∧
    (∀ h ∈ Gal K, X.val * (gen r h).val * X⁻¹.val =
      Matrix.reindex e.symm e.symm (Matrix.blockDiagonal' fun i => (σ i h).val)) ∧
    chP (π.pt P hP) (π.normalizedTwistParameter P hP) g = ∑ i, ∑ k, ι (β i k)

def FlagTr : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K] [IsCMField K] (u : Pl K)
  (v : UnitarySimilitudeShimura.Over K u) (n : ℕ) (ρ : DworkFamily.St.Rep l n) (β : Fin n → Ql l) (j : Qb →+* Ql l) (γ : DworkFamily.St.Γ l),
  IwahoriMemberHypotheses ι K u v n ρ β → DworkFamily.St.Ind j v.P → γ ∈ DworkFamily.St.localGaloisSubgroup j K v.P → IsFrob K v.P (DworkFamily.St.res j γ)⁻¹ →
  MemTr j K v.P ρ β γ

def RankOneMemberCase : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K] [IsCMField K] (u : Pl K)
  (v : UnitarySimilitudeShimura.Over K u) (ρ : DworkFamily.St.Rep l 1) (β : Fin 1 → Ql l) (j : Qb →+* Ql l) (γ : DworkFamily.St.Γ l),
  AlgebraicCharacterHypotheses ι K u v ρ β → DworkFamily.St.Ind j v.P → γ ∈ DworkFamily.St.localGaloisSubgroup j K v.P → IsFrob K v.P (DworkFamily.St.res j γ)⁻¹ →
  MemTr j K v.P ρ β γ

def WeilDeligneBlockSum : Prop := ∀ (l m : ℕ) [Fact l.Prime] (H : Subgroup (DworkFamily.St.Γ l)) (ρ : DworkFamily.St.LocalGaloisMatrixFunction l m) (I : Type) [Fintype I]
  (N : I → ℕ) (σ : ∀ i, DworkFamily.St.LocalGaloisMatrixFunction l (N i)) (e : Fin m ≃ Σ i, Fin (N i)) (X : GL (Fin m) (Ql l))
  (R : ∀ i, DworkFamily.St.Γ l → Matrix (Fin (N i)) (Fin (N i)) (Ql l)) (M : ∀ i, Matrix (Fin (N i)) (Fin (N i)) (Ql l)),
  PadicHodge.IsRepL H ρ → (∀ h ∈ H, X.val * (ρ h).val * X⁻¹.val = Matrix.reindex e.symm e.symm (Matrix.blockDiagonal' fun i => (σ i h).val)) →
  (∀ i, PadicHodge.IsWeilDeligneRepOf H (σ i) (R i) (M i)) → ∃ R' M', PadicHodge.IsWeilDeligneRepOf H ρ R' M' ∧ ∀ γ ∈ H, (R' γ).trace = ∑ i, (R i γ).trace

theorem memTr_cast {l n : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {K : Fld} {P : Ideal Zb} {γ : DworkFamily.St.Γ l} (h1 : n = 1)
    (σ : DworkFamily.St.Rep l n) (β : Fin n → Ql l) (h : MemTr j K P (h1 ▸ σ) (h1 ▸ β) γ) : MemTr j K P σ β γ := by
  subst h1; exact h

theorem weilDeligneTraceIdentity_of (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) (fp : ExistsCMFieldInverseFrobenius) (bp : BcP) (ft : FlagTr) (r1 : RankOneMemberCase)
    (sw : WeilDeligneBlockSum) : WeilDeligneTraceIdentity := by
  intro l m _ ι π r P hP j h γ hγ hw hd
  obtain ⟨K, nK, cK, hkK, hF, hov, hc, hdeg, hu1, hu2⟩ := fp l m π P hP j h.1 h.2.1 h.2.2.2.2 _ hw hd
  obtain ⟨v, I, fI, N, σ, β, e, X, hvP, hmem, hiso, hch⟩ :=
    bp l m ι π r P hP j K hkK _ h hw hF hov hc hdeg hu1 hu2
  have hj : DworkFamily.St.Ind j P := h.2.2.2.2
  have hγK : γ ∈ DworkFamily.St.localGaloisSubgroup j K P := ⟨hγ.1, by have h' := (Gal K).inv_mem hF.1; rw [inv_inv] at h'; exact h'⟩
  have hj' : DworkFamily.St.Ind j v.P := by rw [hvP]; exact hj
  have hγK' : γ ∈ DworkFamily.St.localGaloisSubgroup j K v.P := by rw [hvP]; exact hγK
  have hF' : IsFrob K v.P (DworkFamily.St.res j γ)⁻¹ := by rw [hvP]; exact hF
  have mt : ∀ i, MemTr j K P (σ i) (β i) γ := by
    intro i
    rcases hmem i with hi | ⟨h1, hi⟩
    · have e1 := ft l ι K (plK K P hP) v (N i) (σ i) (β i) j γ hi hj' hγK' hF'
      rw [hvP] at e1; exact e1
    · have e1 := r1 l ι K (plK K P hP) v _ _ j γ hi hj' hγK' hF'
      rw [hvP] at e1; exact memTr_cast h1 _ _ e1
  choose R M hR htr using mt
  have hkK' : Gal K ≤ Gal π.k := IntermediateField.fixingSubgroup_antitone hkK
  have hrep : IsRep (Gal π.k) r := h.2.2.2.1.1.1
  have hrl : IsRep (loc K P) r :=
    ⟨fun a ha b hb => hrep.1 a (hkK' ha.2) b (hkK' hb.2), hrep.2.mono fun g hg => hkK' hg.2⟩
  have hL : PadicHodge.IsRepL (PadicHodge.localGaloisComap j K P) (PadicHodge.localPullbackRep j r) := ((hT l).rep m P j K r hj inferInstance).1 hrl
  obtain ⟨R', M', hR', htr'⟩ := sw l m (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j (gen r)) I N (fun i => DworkFamily.St.pullbackToLocalGalois j (σ i)) e X
    R M hL (fun g hg => hiso _ hg.2) hR
  refine ⟨DworkFamily.St.localGaloisSubgroup j K P, R', M', ((hT l).op P j K hj inferInstance).1, fun g hg => ⟨hg.1, hkK' hg.2⟩, hγK, hR', ?_⟩
  unfold TrAt
  rw [htr' γ hγK, hch, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [htr i, map_sum]

end RegularReciprocity.SemisimpleCompatibilityAtP
end
end
section
open scoped NumberField Classical Pointwise Matrix TensorProduct
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SemisimpleCompatibilityAtP

section blk
variable {m : ℕ} {I : Type} {N : I → ℕ} (e : Fin m ≃ Σ i, Fin (N i))

def ReindexedBlockDiagonal₂ {α : Type} [Zero α] (F : ∀ i, Matrix (Fin (N i)) (Fin (N i)) α) : Matrix (Fin m) (Fin m) α :=
  Matrix.reindex e.symm e.symm (Matrix.blockDiagonal' F)

theorem reindexedBlockDiagonal_map {α β : Type} [Zero α] [Zero β] (F : ∀ i, Matrix (Fin (N i)) (Fin (N i)) α) (f : α → β) (hf : f 0 = 0) :
    (ReindexedBlockDiagonal₂ e F).map f = ReindexedBlockDiagonal₂ e fun i => (F i).map f := by
  simp only [ReindexedBlockDiagonal₂, Matrix.reindex_apply]
  rw [← Matrix.blockDiagonal'_map _ _ hf]; rfl

theorem reindexedBlockDiagonal_mul [Fintype I] {α : Type} [Semiring α] (F G : ∀ i, Matrix (Fin (N i)) (Fin (N i)) α) :
    ReindexedBlockDiagonal₂ e F * ReindexedBlockDiagonal₂ e G = ReindexedBlockDiagonal₂ e fun i => F i * G i := by
  simp only [ReindexedBlockDiagonal₂, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.blockDiagonal'_mul]

theorem reindexedBlockDiagonal_one {α : Type} [Semiring α] : ReindexedBlockDiagonal₂ e (fun i => (1 : Matrix (Fin (N i)) (Fin (N i)) α)) = 1 := by
  simp only [ReindexedBlockDiagonal₂, Matrix.reindex_apply]
  rw [show (fun _ => 1 : ∀ i, Matrix (Fin (N i)) (Fin (N i)) α) = 1 from rfl, Matrix.blockDiagonal'_one,
    Matrix.submatrix_one_equiv]

theorem reindexedBlockDiagonal_trace [Fintype I] {α : Type} [AddCommMonoid α] (F : ∀ i, Matrix (Fin (N i)) (Fin (N i)) α) :
    (ReindexedBlockDiagonal₂ e F).trace = ∑ i, (F i).trace := by
  rw [← Matrix.trace_blockDiagonal']
  simp only [ReindexedBlockDiagonal₂, Matrix.trace, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag]
  exact Equiv.sum_comp e.symm.symm (fun x => Matrix.blockDiagonal' F x x)

def BDu [Fintype I] {α : Type} [Semiring α] (U : ∀ i, GL (Fin (N i)) α) : GL (Fin m) α :=
  ⟨ReindexedBlockDiagonal₂ e fun i => (U i).val, ReindexedBlockDiagonal₂ e fun i => (U i)⁻¹.val, by rw [reindexedBlockDiagonal_mul]; simp [reindexedBlockDiagonal_one],
    by rw [reindexedBlockDiagonal_mul]; simp [reindexedBlockDiagonal_one]⟩

theorem blockDiagonalUnit_val [Fintype I] {α : Type} [Semiring α] (U : ∀ i, GL (Fin (N i)) α) : (BDu e U).val = ReindexedBlockDiagonal₂ e fun i => (U i).val := rfl

end blk

end RegularReciprocity.SemisimpleCompatibilityAtP
end
end
section
open scoped NumberField Classical Pointwise Matrix TensorProduct
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SemisimpleCompatibilityAtP

def WeilDeligneConjInvariant : Prop := ∀ (p n : ℕ) [Fact p.Prime] (H : Subgroup (DworkFamily.St.Γ p)) (ρ ρ' : DworkFamily.St.LocalGaloisMatrixFunction p n)
  (X : GL (Fin n) (DworkFamily.St.PadicAlgClosure p)), (∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) →
  ∀ (r : DworkFamily.St.Γ p → Matrix (Fin n) (Fin n) (DworkFamily.St.PadicAlgClosure p)) N, PadicHodge.IsWeilDeligneRepOf H ρ r N → PadicHodge.IsWeilDeligneRepOf H ρ' r N

theorem isRepL_conj' {p n : ℕ} [Fact p.Prime] {H : Subgroup (DworkFamily.St.Γ p)} {ρ ρ' : DworkFamily.St.LocalGaloisMatrixFunction p n}
    (X : GL (Fin n) (DworkFamily.St.PadicAlgClosure p)) (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) (ha : PadicHodge.IsRepL H ρ) : PadicHodge.IsRepL H ρ' := by
  obtain ⟨h0, h1, h2⟩ := ha
  refine ⟨h0, fun a ha b hb => ?_, ?_⟩
  · rw [h _ (H.mul_mem ha hb), h a ha, h b hb, h1 a ha b hb]; group
  · have : ContinuousOn (fun g => X.val * (ρ g).val * (X⁻¹).val) (H : Set (DworkFamily.St.Γ p)) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn h2
    refine this.congr fun g hg => ?_
    rw [h g hg]; rfl

theorem iterate_zeroHom_zero {A F : Type} [Zero A] [FunLike F A A] [ZeroHomClass F A A] (f : F) (b : ℕ) : (⇑f)^[b] 0 = 0 :=
  Function.iterate_fixed (map_zero f) b

theorem block_diagonal_weil_deligne {l m : ℕ} [Fact l.Prime] {H : Subgroup (DworkFamily.St.Γ l)} {I : Type} [Fintype I] {N : I → ℕ}
    (e : Fin m ≃ Σ i, Fin (N i)) (σ : ∀ i, DworkFamily.St.LocalGaloisMatrixFunction l (N i)) (ρ' : DworkFamily.St.LocalGaloisMatrixFunction l m)
    (hρ' : ∀ g ∈ H, (ρ' g).val = ReindexedBlockDiagonal₂ e fun i => (σ i g).val) (hL : PadicHodge.IsRepL H ρ')
    (R : ∀ i, DworkFamily.St.Γ l → Matrix (Fin (N i)) (Fin (N i)) (DworkFamily.St.PadicAlgClosure l))
    (M : ∀ i, Matrix (Fin (N i)) (Fin (N i)) (DworkFamily.St.PadicAlgClosure l)) (hR : ∀ i, PadicHodge.IsWeilDeligneRepOf H (σ i) (R i) (M i)) :
    PadicHodge.IsWeilDeligneRepOf H ρ' (fun g => ReindexedBlockDiagonal₂ e fun i => R i g) (ReindexedBlockDiagonal₂ e M) := by
  choose H' W hO hle hact hN hF using fun i => (hR i).2
  refine ⟨hL, (⨅ i, H' i) ⊓ H, BDu e W, ?_, inf_le_right, fun g hg => ?_, ?_, fun g hg a b hd => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]; exact (isOpen_iInter_of_finite hO).inter hL.1
  · have hgi : ∀ i, g ∈ H' i := fun i => Subgroup.mem_iInf.1 hg.1 i
    unfold PadicHodge.act
    rw [hρ' g hg.2, blockDiagonalUnit_val, reindexedBlockDiagonal_map _ _ _ (map_zero _), reindexedBlockDiagonal_map _ _ _ (map_zero _), reindexedBlockDiagonal_mul]
    congr 1; funext i
    exact hact i g (hgi i)
  · rw [blockDiagonalUnit_val, reindexedBlockDiagonal_map _ _ _ (map_zero _), reindexedBlockDiagonal_map _ _ _ (map_zero _), reindexedBlockDiagonal_mul]
    congr 1; funext i; exact hN i
  · have e1 := fun i => hF i g hg a b hd
    unfold PadicHodge.act at e1 ⊢
    rw [hρ' g hg, blockDiagonalUnit_val, reindexedBlockDiagonal_map _ _ _ (map_zero _), reindexedBlockDiagonal_map _ _ _ (map_zero _), reindexedBlockDiagonal_mul,
      reindexedBlockDiagonal_map _ _ _ (iterate_zeroHom_zero _ b), reindexedBlockDiagonal_map _ _ _ (iterate_zeroHom_zero _ a), reindexedBlockDiagonal_map _ _ _ (map_zero _), reindexedBlockDiagonal_mul]
    congr 1; funext i; exact e1 i

theorem weilDeligneBlockSum_of_conjInvariant (cw : WeilDeligneConjInvariant) : WeilDeligneBlockSum := by
  intro l m _ H ρ I _ N σ e X R M hL hiso hR
  let ρ' : DworkFamily.St.LocalGaloisMatrixFunction l m := fun g => BDu e fun i => σ i g
  have hconj : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹ := fun g hg =>
    Units.ext (by rw [Units.val_mul, Units.val_mul]; exact (hiso g hg).symm)
  have hw := block_diagonal_weil_deligne e σ ρ' (fun _ _ => rfl) (isRepL_conj' X hconj hL) R M hR
  have hw2 := cw l m H ρ' ρ X⁻¹ (fun g hg => by rw [hconj g hg, inv_inv]; group) _ _ hw
  exact ⟨_, _, hw2, fun γ hγ => reindexedBlockDiagonal_trace e _⟩

end RegularReciprocity.SemisimpleCompatibilityAtP
end
end
section
open scoped NumberField Classical Pointwise Matrix
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SemisimpleCompatibilityAtP

def HasWeilDeligneFlagProducts {p N : ℕ} [Fact p.Prime] (H : Subgroup (DworkFamily.St.Γ p)) (f : ℕ) (x : DworkFamily.St.LocalGaloisMatrixFunction p N) (α : Fin N → DworkFamily.St.PadicAlgClosure p) :
    Prop :=
  SemistableCompatibility.IsSemistableWithWeilDeligneFlag H f x fun i => ∏ l : Fin N, if l.val < i.val then α l else 1

def ForallIwahoriCuspForm (Φ : ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ) (n : ℕ) (w : ℤ)
    (ρ : DworkFamily.St.Rep p n) (u : AdelicSymplecticBasics.Pl F), UnitarySimilitudeShimura.Over F u → (Fin n → ℂ) → Prop) : Prop :=
  UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (n : ℕ) (f : AutomorphicRepresentationsGL.Cusp F (Fin n)) (hn : 0 < n) (hu : f.Unitary) (w : ℤ) (ρ : DworkFamily.St.Rep p n)
    (u : AdelicSymplecticBasics.Pl F) (v : UnitarySimilitudeShimura.Over F u) (a a' : Fin n → ℂ), 2 ≤ n → World.Alg (W := W0) {RegularReciprocity.ofUnitaryCuspForm f hn hu} w →
    World.Reg (W := W0) {RegularReciprocity.ofUnitaryCuspForm f hn hu} → DworkFamily.St.IsRep F ρ → St.IsSemisimpleOver F ρ → St.IsUnramifiedAlmostEverywhere F ρ →
    World.FrobeniusSatakeMatch (W := W0) ι {RegularReciprocity.ofUnitaryCuspForm f hn hu} w ρ → u ∈ UnitaryTraceFormula.ovP F p → cP u ≠ u → NonPolarizableAndCovers.HasIwahoriEigenvector (f.loc u) a →
    NonPolarizableAndCovers.HasIwahoriEigenvector (f.loc (cP u)) a' → (∀ Q : Ideal Zb, Q.IsMaximal → (∃ g ∈ RegularReciprocity.GalP F, Q = g • v.P) → 2 * n ≤ PerfectRingCohomology.deg p F Q) →
    Φ p F ι n w ρ u v a

def IwahoriWeilDeligneFlag : Prop := ForallIwahoriCuspForm fun p _ F _ _ ι n w ρ u v a => ∀ (j : Qb →+* Ql p) (f : ℕ), PadicHodge.Ind j v.P → UnitarySimilitudeShimura.qw u = p ^ f →
  HasWeilDeligneFlagProducts (DworkFamily.St.localGaloisSubgroup j F v.P) f (DworkFamily.St.pullbackToLocalGalois j ρ) fun i => ι.symm ((Real.sqrt (SymplecticTransfer.qv u) : ℂ) ^ w * a i)

theorem prod_succ {E : Type} [CommMonoid E] {n : ℕ} (β : Fin n → E) (i : Fin n) :
    (∏ l : Fin n, if l.val < i.val + 1 then β l else 1) = (∏ l : Fin n, if l.val < i.val then β l else 1) * β i := by
  have e : ∀ l : Fin n, (if l.val < i.val + 1 then β l else 1) =
      (if l.val < i.val then β l else 1) * (if l = i then β l else 1) := fun l => by
    by_cases h1 : l.val < i.val
    · have : l ≠ i := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      simp [h1, this, Nat.lt_succ_of_lt h1]
    · by_cases h2 : l = i
      · subst h2; simp
      · have : ¬ l.val < i.val + 1 := fun h => h2 (Fin.ext (by omega))
        simp [h1, h2, this]
  rw [Finset.prod_congr rfl fun l _ => e l, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i β]
  simp

theorem prod_ne {E : Type} [CommMonoidWithZero E] [NoZeroDivisors E] [Nontrivial E] {n : ℕ} (β : Fin n → E)
    (h : ∀ l, β l ≠ 0) (k : ℕ) : (∏ l : Fin n, if l.val < k then β l else 1) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => by split_ifs; exacts [h l, one_ne_zero]

theorem tr_flag {p n : ℕ} [Fact p.Prime] {H : Subgroup (DworkFamily.St.Γ p)} {f : ℕ} {ρ : DworkFamily.St.LocalGaloisMatrixFunction p n} {α : Fin n → DworkFamily.St.PadicAlgClosure p}
    (hα : ∀ i, α i ≠ 0) (h : HasWeilDeligneFlagProducts H f ρ α) {R : DworkFamily.St.Γ p → Matrix (Fin n) (Fin n) (DworkFamily.St.PadicAlgClosure p)} {N}
    (hR : PadicHodge.IsWeilDeligneRepOf H ρ R N) {γ : DworkFamily.St.Γ p} (hγ : γ ∈ H) (hd : PadicHodge.Deg γ 0 f) : (R γ).trace = ∑ i, α i := by
  obtain ⟨-, Y, hY, -⟩ := h.2 R N hR
  obtain ⟨-, hdiag⟩ := hY γ hγ hd
  have e : (R γ).trace = (Y⁻¹.val * R γ * Y.val).trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
  rw [e, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have d := hdiag i
  simp only [Fin.val_castSucc, Fin.val_succ] at d
  rw [prod_succ] at d
  exact mul_left_cancel₀ (prod_ne α hα i.val) d

end RegularReciprocity.SemisimpleCompatibilityAtP
end
end
section
open scoped NumberField Classical Pointwise Matrix
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SemisimpleCompatibilityAtP

theorem residueCard_pos₂ {K : Fld} [NumberField K] (u : Pl K) : 0 < SymplecticTransfer.qv u := by
  unfold SymplecticTransfer.qv
  exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 u.ne_bot))

theorem deg_frob (hDZ : FrobeniusDegreeAtPlace) {l : ℕ} [Fact l.Prime] {K : Fld} {P : Ideal Zb} (hP : P.IsMaximal) {j : Qb →+* Ql l}
    (hj : DworkFamily.St.Ind j P) {γ : DworkFamily.St.Γ l} {f : ℕ} (hq : GaloisComparison.qq K P = l ^ f) (hF : IsFrob K P (DworkFamily.St.res j γ)⁻¹) :
    PadicHodge.Deg γ 0 f := by
  refine hDZ l P j γ 0 f 0 f hP hj (fun z => ?_) (by simp)
  have e := hF.2 (DworkFamily.St.res j γ • z)
  have hq' : DworkFamily.St.qN K P = l ^ f := hq
  rw [inv_smul_smul] at e
  change z - (DworkFamily.St.res j γ • z) ^ DworkFamily.St.qN K P ∈ P at e
  rw [hq'] at e
  rw [pow_zero, pow_one]
  have := P.neg_mem_iff.2 e
  rwa [neg_sub] at this

theorem flagTr_of (iw : IwahoriWeilDeligneFlag) (hW : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.WeilDeligneLaws p) (hDZ : FrobeniusDegreeAtPlace) (qp : ResidueCardPrimePower) : FlagTr := by
  intro l _ ι K _ _ u v n ρ β j γ hi hj hγ hF
  obtain ⟨f, hn, hu, w, a, a', h2, hA, hR, hrep, hss, hun, hmt, hov, hc, he, he', hdg, hβ⟩ := hi
  obtain ⟨f0, hf0⟩ := qp l K v.P j v.max hj
  have hqw : UnitarySimilitudeShimura.qw u = l ^ f0 := by
    rw [← hf0]; unfold UnitarySimilitudeShimura.qw GaloisComparison.qq; rw [v.ov]
  have adm := iw K l ι n f hn hu w ρ u v a a' h2 hA hR hrep hss hun hmt hov hc he he' hdg j f0 hj hqw
  rw [← hβ] at adm
  obtain ⟨R, J, hRw⟩ := (hW l).ex n _ _ _ adm.1.1 le_rfl adm.1
  refine ⟨R, _, hRw, ?_⟩
  have hβ0 : ∀ i, β i ≠ 0 := fun i => by
    rw [hβ]
    refine (map_ne_zero ι.symm).2 (mul_ne_zero (zpow_ne_zero _ ?_) (he.1 i))
    exact_mod_cast (Real.sqrt_pos.2 (residueCard_pos₂ u)).ne'
  exact tr_flag hβ0 adm hRw hγ (deg_frob hDZ v.max hj hf0 hF)

end RegularReciprocity.SemisimpleCompatibilityAtP
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SemisimpleCompatibilityAtP

theorem localGlobalSemisimpleAtP₂_parts (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) (hW : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.WeilDeligneLaws p)
    (hDZ : FrobeniusDegreeAtPlace) (wl : WeilDeligneTheory.T.Weil) (im : IndMem) (fr : FinRes) (cw : WeilDeligneConjInvariant) (iw : IwahoriWeilDeligneFlag) (pf : PotentiallySemistableAtP) (fp : ExistsCMFieldInverseFrobenius)
    (bp : BcP) (r1 : RankOneMemberCase) : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimpleAtP₂ :=
  have qp := qPow_of im fr
  localGlobalSemisimpleAtP₂_of' (exP_of hT hW pf)
    (traceAtNegativeDegree_of hT hW hDZ wl qp (weilDeligneTraceIdentity_of hT fp bp (flagTr_of iw hW hDZ qp) r1 (weilDeligneBlockSum_of_conjInvariant cw)))
    (negativeDegreeRecurrence_of hT hW hDZ wl qp)

end RegularReciprocity.SemisimpleCompatibilityAtP
end
end
section
open scoped NumberField Polynomial Classical
open NumberField Polynomial Filter
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace IwahoriTwistBaseChange
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open BaseChangeMemberGaloisRep

theorem exists_twist_algebraic_galoisRep (GM : W0.GaloisRepOfForms False) (hB : W0.CuspFormBasicLaws) (LA : DworkFamily.T.StableLatticeExists₅) (hE : ExUnit) (hI : InfTw) (hH : UnitaryTwistExponentHalfIntegral)
    (hT : RegularAlgebraicPatching.TwAbsF) (K : Fld) [NumberField K] [IsCMField K] (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (N : ℕ)
    (Q : AutomorphicRepresentationsGL.Cusp K (Fin N)) (hN : 0 < N) (hQ : Q.IsRegularAlgebraic) :
    ∃ (U : AutomorphicRepresentationsGL.Cusp K (Fin N)) (hU : U.Unitary) (x : ℝ) (m : ℤ) (ρ : DworkFamily.St.Rep l N) (σ : Rep N (Ol l)),
      Q = U.twAbs (x : ℂ) ∧ (x : ℂ) = (m : ℂ) / 2 ∧ World.Alg (W := W0) {ofUnitaryCuspForm U hN hU} ((N : ℤ) - 1 - m) ∧
      World.Reg (W := W0) {ofUnitaryCuspForm U hN hU} ∧ DworkFamily.St.IsRep K ρ ∧ St.IsSemisimpleOver K ρ ∧ St.IsUnramifiedAlmostEverywhere K ρ ∧
      World.FrobeniusSatakeMatch (W := W0) ι {ofUnitaryCuspForm U hN hU} ((N : ℤ) - 1 - m) ρ ∧ IsRep (Gal K) σ ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen σ) ∧
      (∀ᶠ u in cofinite, ∀ v' : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P σ (UnitaryTraceFormula.NormalizedHeckePolynomial N u (AutomorphicTensorProduct.sat (Q.loc u)))) ∧
      ∀ g ∈ Gal K, (gen σ g).val.charpoly = (ρ g).val.charpoly := by
  have hK : St.IsTotallyRealOrCM K := Or.inr inferInstance
  obtain ⟨x, U, hU, rfl⟩ := hE K N Q hN
  obtain ⟨m, hm⟩ := hH K N U x hK hN hU hQ
  have hw : (x : ℂ) = (m : ℂ) / 2 := by
    have := congrArg (fun t : ℝ => (t : ℂ)) hm
    push_cast at this
    linear_combination this / 2
  obtain ⟨a, ha⟩ := hQ
  have alg : World.Alg (W := W0) {ofUnitaryCuspForm U hN hU} ((N : ℤ) - 1 - m) := by
    intro j z hz
    rw [inf_one] at hz
    have h2 : z + (x : ℂ) ∈ (U.twAbs x).inf (j.comp (algebraMap K Qb)) := by
      rw [hI]; exact Multiset.mem_map_of_mem _ hz
    rw [(ha _).2] at h2
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h2
    refine ⟨a (j.comp (algebraMap K Qb)) i + N - 1 - (i : ℕ), ?_⟩
    rw [AutomorphicRepresentationsGL.rhoB] at hi
    push_cast
    linear_combination -hi - hw
  have reg : World.Reg (W := W0) {ofUnitaryCuspForm U hN hU} := by
    intro j
    rw [inf_one]
    have h3 := (ha (j.comp (algebraMap K Qb))).2
    rw [hI] at h3
    exact Multiset.Nodup.of_map (· + (x : ℂ)) (h3 ▸ nodup_wt a _ (ha _).1)
  obtain ⟨ρ, hρ, hss, ⟨B1, hB1⟩, ⟨B2, hB2⟩⟩ :=
    GM K ⟨inferInstance, hK⟩ l ι (ofUnitaryCuspForm U hN hU) ((N : ℤ) - 1 - m) N rfl alg reg (fun h => h.elim)
  obtain ⟨-, ⟨B3, hB3⟩, -⟩ := hB K ⟨inferInstance, hK⟩ (ofUnitaryCuspForm U hN hU)
  obtain ⟨X, r, hr⟩ := LA l N K inferInstance ρ hρ
  have key : ∀ (u : Pl K) (v' : UnitarySimilitudeShimura.Over K u), Off (B1 ∪ B2 ∪ B3) v'.P →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v'.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N u (AutomorphicTensorProduct.sat ((U.twAbs x).loc u))) := by
    rintro u ⟨P', hP', ov⟩ o'
    have hv := RegularAlgebraicPatching.eq_placeUnderMaximalIdeal hP' ov
    subst hv
    have o1 : Off B1 P' := fun p hp => o' p (by simp [hp])
    have o2 : Off B2 P' := fun p hp => o' p (by simp [hp])
    have o3 : Off B3 P' := fun p hp => o' p (by simp [hp])
    have sph := sph_one U hN hU P' hP' (hB3 P' hP' o3)
    refine ⟨unram_conj hr P' (hB1 P' hP' o1), fun φ hφ => ?_⟩
    rw [charpoly_conj hr ((Gal K).inv_mem hφ.1), hB2 P' hP' o2 φ hφ, Polynomial.map_map]
    have hid : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id _ := by ext z; simp
    rw [hid, Polynomial.map_id, sat_one U hN hU P' hP', (hT K N U _ (x : ℂ) hN sph).2, hw,
      RegularAlgebraicPatching.hp_eq N m _ _ (RegularAlgebraicPatching.q_eq _)]
    have hq : (RamanujanSelberg.q (RegularAlgebraicPatching.placeUnderMaximalIdeal K P' hP') : ℝ) = (DworkFamily.St.qN K P' : ℝ) := by
      rw [RegularAlgebraicPatching.q_eq, SymplecticTransfer.qv]; exact_mod_cast TensorDualLaws.absNorm_place_eq_qN P' hP'
    rw [St.heckePoly, hq]
  exact ⟨U, hU, x, m, ρ, r, rfl, hw, alg, reg, hρ, hss, ⟨B1, hB1⟩, ⟨B2, hB2⟩, isRep_conj hr hρ, semisimple_gen_of_conj hr hss,
    LocalLanglandsCorrespondence.pg.ev_of_off (B := B1 ∪ B2 ∪ B3) fun P hP o v' => key _ v' (off_over hP o v'), fun g hg => charpoly_conj hr hg⟩

end IwahoriTwistBaseChange
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RankOneCompatibilityAtP

structure Deep : Prop where
  hk : ∀ {K : Fld} [NumberField K] (f : AutomorphicRepresentationsGL.Cusp K (Fin 1)), ∃ χ : AutomorphicRepresentationsGL.Hecke K, f = χ.cusp
  rc : ∀ {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (χ : AutomorphicRepresentationsGL.Hecke K) (a : (K →+* ℂ) → ℤ) (ι : Ql l ≃+* ℂ),
    LocalCoefficients.Alg χ a → ∃ ν, LocalCoefficients.IsRChar ι χ a ν
  wt : HeckeCharacterAttachment.DWt
  inf : HeckeCharacterAttachment.InfinityTypeMulAbs
  sph : ∀ {K : Fld} [NumberField K] (κ : AutomorphicRepresentationsGL.Hecke K) (v : Pl K), (κ.cusp.loc v).Sph →
    (∀ x : (Fv K v)ˣ, ‖x.val‖ = 1 → κ.loc v x = 1) ∧ AutomorphicTensorProduct.sat (κ.cusp.loc v) = {(κ.loc v (SymplecticTransfer.unif v) : ℂ)}
  sphAE : ∀ {K : Fld} [NumberField K] {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp K (Fin n)), ∀ᶠ u in Filter.cofinite, (π.loc u).Sph
  iwahoriRefinements₂ : NonPolarizableAndCovers.IwahoriRefinements
  core : ∀ {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) (χ : AutomorphicRepresentationsGL.Hecke K) a ν (P : Ideal Zb)
    (hP : P.IsMaximal) (j : Qb →+* Ql l), LocalCoefficients.IsRChar ι χ a ν → (l : Zb) ∈ P → PadicHodge.Ind j P →
    PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j K P) (PadicHodge.localPullbackRep j (r1 ν))
      (fun γ => subgroupExtendByZero₃ (fun w => (LocalCoefficients.Gal.wdOf ι (AutomorphicRepresentationsGL.ptk K P hP) (χ.loc _) (χ.loc_cont _)).ρ w) (PadicHodge.res j γ)) 0
  frob : ∀ {k : Fld} [NumberField k] (χ : AutomorphicRepresentationsGL.Hecke k) (P : Ideal Zb) (hP : P.IsMaximal) (w : Pl k)
    (e : w = (AutomorphicRepresentationsGL.ptk k P hP).v) (hu : ∀ u : (Fv k w)ˣ, ‖u.val‖ = 1 → χ.loc w u = 1) (g : (AutomorphicRepresentationsGL.ptk k P hP).W),
    deg k P g = -1 → χ.loc (AutomorphicRepresentationsGL.ptk k P hP).v (weilReciprocityMap (AutomorphicRepresentationsGL.ptk k P hP) g) = χ.loc w (SymplecticTransfer.unif w)
  dense : FDense
  card : ∀ {K : Fld} [NumberField K] [IsCMField K] {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (τ : K →+* ℂ),
    Multiset.card (π.inf τ) = n
  good : ∀ {K : Fld} [NumberField K] {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (v : Pl K), (π.loc v).Good
  maximalIdealProperty : ∀ {K : Fld} [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal),
    SymplecticTransfer.qv (WeilDeligneTheory.ptP K inferInstance P hP).v = (DworkFamily.St.qN K P : ℝ)

def tw {K : Fld} [NumberField K] (χ₀ : AutomorphicRepresentationsGL.Hecke K) (w : ℤ) : AutomorphicRepresentationsGL.Hecke K := χ₀.mul (AutomorphicRepresentationsGL.Hecke.abs K (-(w : ℂ) / 2))

theorem abs_val {K : Fld} [NumberField K] (v : Pl K) (x : (Fv K v)ˣ) (z : ℂ) :
    ((AutomorphicRepresentationsGL.Hecke.abs K z).loc v x : ℂ) = ((‖x.val‖ : ℝ) : ℂ) ^ z := by
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply]
  show ((AutomorphicRepresentationsGL.abI _ : ℝ) : ℂ) ^ z = _
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion]

theorem tw_val {K : Fld} [NumberField K] (χ₀ : AutomorphicRepresentationsGL.Hecke K) (w : ℤ) (v : Pl K) (x : (Fv K v)ˣ) :
    ((tw χ₀ w).loc v x : ℂ) = (χ₀.loc v x : ℂ) * ((‖x.val‖ : ℝ) : ℂ) ^ (-(w : ℂ) / 2) := by
  rw [← abs_val, AutomorphicRepresentationsGL.Hecke.loc_apply, AutomorphicRepresentationsGL.Hecke.loc_apply, AutomorphicRepresentationsGL.Hecke.loc_apply]
  rfl

theorem pow_half (q : ℝ) (hq : 0 < q) (w : ℤ) :
    ((q⁻¹ : ℝ) : ℂ) ^ (-(w : ℂ) / 2) = (Real.sqrt q : ℂ) ^ w := by
  have e1 : (-(w : ℂ) / 2) = ((-(w : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, ← Complex.ofReal_cpow (inv_nonneg.2 hq.le)]
  rw [← Complex.ofReal_zpow]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hq.le, Real.inv_rpow hq.le, ← Real.rpow_neg hq.le]
  congr 1; ring

theorem tw_loc {K : Fld} [NumberField K] (D : Deep) (χ₀ : AutomorphicRepresentationsGL.Hecke K) (w : ℤ) (v : Pl K) (hs : (χ₀.cusp.loc v).Sph) :
    (∀ x : (Fv K v)ˣ, ‖x.val‖ = 1 → (tw χ₀ w).loc v x = 1) ∧
    ∀ s, AutomorphicTensorProduct.sat (χ₀.cusp.loc v) = {s} → ((tw χ₀ w).loc v (SymplecticTransfer.unif v) : ℂ) = (Real.sqrt (SymplecticTransfer.qv v) : ℂ) ^ w * s := by
  obtain ⟨hu, hsat⟩ := D.sph χ₀ v hs
  refine ⟨fun x hx => Units.ext ?_, fun s e => ?_⟩
  · rw [tw_val, hu x hx, hx]; simp
  · rw [hsat, Multiset.singleton_inj] at e
    rw [tw_val, ← e, SymplecticTransfer.norm_unif, pow_half _ (SymplecticTransfer.residueCard_pos₃ v), mul_comm]

end RankOneCompatibilityAtP
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RankOneCompatibilityAtP

theorem alg_tw {K : Fld} [NumberField K] [IsCMField K] (D : Deep) (χ₀ : AutomorphicRepresentationsGL.Hecke K) (hu : χ₀.cusp.Unitary) (w : ℤ)
    (h : World.Alg (W := W0) {RegularReciprocity.ofUnitaryCuspForm χ₀.cusp one_pos hu} w) : ∃ a, LocalCoefficients.Alg (tw χ₀ w) a := by
  have ex : ∀ τ : K →+* ℂ, ∃ m : ℤ, χ₀.cusp.inf τ = {(w : ℂ) / 2 - m} := by
    intro τ
    obtain ⟨j, hj⟩ := GaloisAlmostEverywhereTransfer.ext_emb K τ
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 (D.card χ₀.cusp τ)
    have hm := h j z (by
      show z ∈ (({RegularReciprocity.ofUnitaryCuspForm χ₀.cusp one_pos hu} : W0.I K).map fun π => W0.inf π j).sum
      rw [Multiset.map_singleton, Multiset.sum_singleton]
      show z ∈ χ₀.cusp.inf (j.comp (algebraMap K Qb))
      rw [hj, hz]; exact Multiset.mem_singleton_self z)
    obtain ⟨m, rfl⟩ := hm
    exact ⟨m, hz⟩
  choose m hm using ex
  refine ⟨fun τ => m τ, D.wt (a := fun τ _ => m τ) fun τ => ⟨fun i j _ => le_of_eq (by rw [Subsingleton.elim i j]), ?_⟩⟩
  show (tw χ₀ w).cusp.inf τ = _
  rw [tw, D.inf, hm τ]
  simp [AutomorphicRepresentationsGL.rhoB]
  ring

end RankOneCompatibilityAtP
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RankOneCompatibilityAtP

theorem frob_ae {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (D : Deep) {ι : Ql l ≃+* ℂ} (χ₀ : AutomorphicRepresentationsGL.Hecke K) (w : ℤ)
    {a ν} (hν : LocalCoefficients.IsRChar ι (tw χ₀ w) a ν) (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (hs : (χ₀.cusp.loc (AutomorphicRepresentationsGL.ptk K P hP).v).Sph) (φ : G) (hF : CharactersWithLocalConditions.IsFrob K P φ) (s : ℂ)
    (hsat : AutomorphicTensorProduct.sat (χ₀.cusp.loc (AutomorphicRepresentationsGL.ptk K P hP).v) = {s}) :
    ((ν φ⁻¹ : Ol l) : Ql l) = ι.symm ((Real.sqrt (DworkFamily.St.qN K P) : ℂ) ^ w * s) := by
  have := hP
  have m : φ⁻¹ ∈ (AutomorphicRepresentationsGL.ptk K P hP).W := inv_mem (mem_weilGroup_of_isFrob hF)
  have dg : deg K P φ⁻¹ = -1 := by rw [deg_inv (mem_weilGroup_of_isFrob hF), deg_frob hF]
  have rc := hν.rc.2 P hP hl ⟨_, m⟩
  have fr := D.frob (tw χ₀ w) P hP _ rfl (tw_loc D χ₀ w _ hs).1 ⟨_, m⟩ dg
  have tv := (tw_loc D χ₀ w _ hs).2 s hsat
  have q : SymplecticTransfer.qv (AutomorphicRepresentationsGL.ptk K P hP).v = (DworkFamily.St.qN K P : ℝ) := D.maximalIdealProperty P hP
  apply ι.injective
  rw [ι.apply_symm_apply]
  refine (rc.trans (congrArg (fun x => ((x : ℂˣ) : ℂ)) fr)).trans (tv.trans ?_)
  congr 3

theorem uniq {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (D : Deep) {ι : Ql l ≃+* ℂ} (χ₀ : AutomorphicRepresentationsGL.Hecke K)
    (hu : χ₀.cusp.Unitary) (w : ℤ) {a ν} (hν : LocalCoefficients.IsRChar ι (tw χ₀ w) a ν) (ρ : DworkFamily.St.Rep l 1)
    (hrep : DworkFamily.St.IsRep K ρ) (hmt : World.FrobeniusSatakeMatch (W := W0) ι {RegularReciprocity.ofUnitaryCuspForm χ₀.cusp one_pos hu} w ρ) :
    ∀ g ∈ Gal K, (ρ g).val 0 0 = ((ν g : Ol l) : Ql l) := by
  refine D.dense l K (fun g => (ρ g).val 0 0) (fun g => ((ν g : Ol l) : Ql l)) inferInstance
    ((continuous_id.matrix_elem 0 0).comp_continuousOn hrep.2) hν.rc.1.2.2 ?_
  obtain ⟨B1, h1⟩ := hmt
  obtain ⟨B2, h2⟩ := TensorDualLaws.almostEvery_of_eventually_cofinite (D.sphAE χ₀.cusp)
    (q := fun P => ∀ hP : P.IsMaximal, (χ₀.cusp.loc (AutomorphicRepresentationsGL.ptk K P hP).v).Sph) (fun P hP h hP' => h)
  refine ⟨B1 ∪ B2 ∪ {l}, fun P hP o φ hφ => ?_⟩
  have o1 : DworkFamily.St.Off B1 P := fun p hp => o p (by simp [hp])
  have o2 : DworkFamily.St.Off B2 P := fun p hp => o p (by simp [hp])
  have hl : (l : Zb) ∉ P := o l (by simp) Fact.out
  have hs := h2 P hP o2 hP
  obtain ⟨-, hsat⟩ := D.sph χ₀ _ hs
  have cp := h1 P hP o1 φ hφ
  have e : World.satI (W := W0) {RegularReciprocity.ofUnitaryCuspForm χ₀.cusp one_pos hu} P = {(χ₀.loc _ (SymplecticTransfer.unif (AutomorphicRepresentationsGL.ptk K P hP).v) : ℂ)} := by
    rw [GaloisAlmostEverywhereTransfer.satake_singleton₂, TensorDualLaws.sat_eq _ P hP]; exact hsat
  rw [e] at cp
  simp only [Multiset.map_singleton, Multiset.prod_singleton] at cp
  have t := Matrix.trace_eq_neg_charpoly_coeff (ρ φ⁻¹).val
  rw [Matrix.trace_fin_one, cp] at t
  simp at t
  show (ρ φ⁻¹).val 0 0 = _
  rw [t, frob_ae D χ₀ w hν P hP hl hs φ hφ _ hsat]
  simp [map_mul, map_zpow₀]
  exact Or.inl rfl

end RankOneCompatibilityAtP
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RankOneCompatibilityAtP

theorem unlinked_rank_one {K : Fld} [NumberField K] (u : Pl K) (α : Fin 1 → ℂ) (h : ∀ i, α i ≠ 0) : SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv u) α := by
  intro i k e
  rw [Subsingleton.elim k i] at e
  have q1 : (SymplecticTransfer.qv u : ℂ) ≠ 1 := by exact_mod_cast (SymplecticTransfer.one_lt_residueCard₇ u).ne'
  apply q1
  have := h i
  field_simp at e
  exact e.symm

theorem rankOne_of_deep (D : Deep) : SemisimpleCompatibilityAtP.RankOneMemberCase := by
  intro l _ ι K _ _ u v ρ β j γ hC hj hγ hF
  obtain ⟨f, hu, w, a, halg, hrep, hunr, hmt, hov, hiw, hβ⟩ := hC
  obtain ⟨χ₀, rfl⟩ := D.hk f
  obtain ⟨a', halg'⟩ := alg_tw D χ₀ hu w halg
  obtain ⟨ν, hν⟩ := D.rc (tw χ₀ w) a' ι halg'
  have hl : (l : Zb) ∈ v.P := by
    have h1 : ((l : 𝓞 K)) ∈ Ideal.comap (algebraMap (𝓞 K) Zb) v.P := v.ov ▸ hov
    rwa [Ideal.mem_comap, map_natCast] at h1
  have hPu : u = (AutomorphicRepresentationsGL.ptk K v.P v.max).v :=
    IsDedekindDomain.HeightOneSpectrum.ext (v.ov.trans (AutomorphicRepresentationsGL.ptk K v.P v.max).ov.symm)
  have il := (D.iwahoriRefinements₂ K u 1 (χ₀.cusp.loc u) one_pos (D.good _ u)).2.2 a hiw
  have hsph : (χ₀.cusp.loc u).Sph := il.1 (unlinked_rank_one u a hiw.1)
  have hsat : AutomorphicTensorProduct.sat (χ₀.cusp.loc u) = {a 0} := by rw [il.2.1 hsph]; simp
  obtain ⟨hunr_u, hval⟩ := tw_loc D χ₀ w u hsph
  have hv := hval (a 0) hsat
  have wd := D.core ι (tw χ₀ w) a' ν v.P v.max j hν hl hj
  have := v.max
  have m : PadicHodge.res j γ ∈ (AutomorphicRepresentationsGL.ptk K v.P v.max).W := by
    have := inv_mem (mem_weilGroup_of_isFrob hF)
    rwa [inv_inv] at this
  have dg : deg K v.P (PadicHodge.res j γ) = -1 := by
    have := deg_inv (k := K) (P := v.P) (mem_weilGroup_of_isFrob hF)
    rw [inv_inv, deg_frob hF] at this
    exact this
  refine ⟨_, 0, WeilGroupConjugation.isWeilDeligne_conj 1 (fun g hg => ?_) wd, ?_⟩
  · rw [inv_one, one_mul, mul_one]
    apply Units.ext
    ext i k
    rw [Subsingleton.elim i 0, Subsingleton.elim k 0]
    show (ρ (DworkFamily.St.res j g)).val 0 0 = _
    rw [uniq D χ₀ hu w hν ρ hrep hmt _ hg.2]
    simp [PadicHodge.localPullbackRep, gen, TensorProductLifting.diagonalCharacters_val₂]
    rfl
  · rw [Matrix.trace_fin_one, Fin.sum_univ_one, hβ]
    show subgroupExtendByZero₃ (fun x => (LocalCoefficients.Gal.wdOf ι (AutomorphicRepresentationsGL.ptk K v.P v.max) ((tw χ₀ w).loc _) ((tw χ₀ w).loc_cont _)).ρ x)
      (PadicHodge.res j γ) 0 0 = _
    rw [subgroupExtendByZero_of_mem₂ _ m]
    refine (LocalCoefficients.Gal.wdOf_val ι _ _ _ _).trans ?_
    show ι.symm _ = ι.symm _
    congr 1
    have fr := D.frob (tw χ₀ w) v.P v.max u hPu hunr_u ⟨_, m⟩ dg
    exact (congrArg (fun x : ℂˣ => (x : ℂ)) fr).trans hv

end RankOneCompatibilityAtP
end RegularReciprocity
end
end
