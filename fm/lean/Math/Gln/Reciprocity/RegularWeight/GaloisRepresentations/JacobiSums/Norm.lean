import Gln.Reciprocity.RegularWeight.GaloisRepresentations.JacobiSums.TorusSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.PowerSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.StickelbergerCount
import Gln.Reciprocity.RegularWeight.Families.Monodromy.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.JacobiSums.TeichmullerCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.JacobiSums.GaloisTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.TraceIdentityImpossible
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.GaussSums
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Finset

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.JacobiSumNorm
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums DworkFamily.StickelbergerRootsOfUnity DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSum DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSumEvaluation

lemma bj_eq_neg_embeddingExponent (N n u : ℕ) (j : ZMod N) (k : Fin N) : bj N n u j k = -(DworkFamily.CyclotomicEmbeddingExponent.aa N n u (-j) k) := by
  simp only [bj, DworkFamily.CyclotomicEmbeddingExponent.aa]; ring

theorem skNorm_of (h1 : SkFin) : SkNorm := by
  intro N n u P Q j hpar hq hs hj
  have : Fact Q.Prime := ⟨hq⟩
  have hP : P.IsMaximal := hs.1
  have N3 : 3 ≤ N := hpar.three
  have N0 : 0 < N := by omega
  have : NeZero N := ⟨N0.ne'⟩
  have hp : (Q : Zb) ∈ P := by
    obtain ⟨r, f, hr, hrP, hQr⟩ := hs.2.2.2.2
    have f0 : f ≠ 0 := by rintro rfl; rw [pow_zero] at hQr; exact hq.one_lt.ne' hQr
    rw [hQr, Nat.cast_pow]; exact Ideal.pow_mem_of_mem P hrP f (Nat.pos_of_ne_zero f0)
  have hm : ¬ Q ∣ N := fun ⟨c, hc⟩ => hs.2.1 (by rw [hc, Nat.cast_mul]; exact P.mul_mem_right _ hp)
  have hd : N ∣ Q - 1 := (Nat.modEq_iff_dvd' hq.one_lt.le).1 hs.2.2.2.1.symm
  have hfq := (h1 N P Q hs).1
  have hsum : ∑ k, bj N n u j k = 0 := by
    simp only [bj_eq_neg_embeddingExponent, Finset.sum_neg_distrib, DworkFamily.FontaineMazurAllRanks.DworkStickelbergerCount.sum_aa_eq_zero₃ hpar, neg_zero]
  have jg := fun (s : ℕ) (a : Fin s → ZMod N) (hs2 : 2 ≤ s) (ha : ∑ i, a i = 0) =>
    DworkFamily.G.jg N s a P Q N0 hs2 hP hs.2.1 ⟨Q, 1, hq, hp, one_pos, (pow_one Q).symm⟩ hs.2.2.2.1 ha
  split_ifs with hA
  · have hb : ∀ k, bj N n u j k ≠ 0 := fun k => by
      rw [bj_eq_neg_embeddingExponent]; exact neg_ne_zero.2 (DworkFamily.FontaineMazurAllRanks.DworkStickelbergerCount.aa_ne_zero hpar (by rwa [neg_neg]) k)
    rw [TS_eq_TSg, TS_eq_TSg, torusJacobiSum_eq_mul_fermatTwistedCount hp hfq N0 hm hd N0 _ hb,
      torusJacobiSum_eq_mul_fermatTwistedCount hp hfq N0 hm hd N0 (-bj N n u j) (fun k => neg_ne_zero.2 (hb k)), neg_neg]
    have t := ((jg N (-bj N n u j) (by omega) (by simp only [Pi.neg_apply, Finset.sum_neg_distrib, hsum, neg_zero])).1
      (fun k => neg_ne_zero.2 (hb k))).1
    rw [neg_neg] at t
    rw [show ((Q : Qb) - 1) * fermatJacobiTwistedCount N N (-bj N n u j) P Q * (((Q : Qb) - 1) * fermatJacobiTwistedCount N N (bj N n u j) P Q) =
      ((Q : Qb) - 1) ^ 2 * (fermatJacobiTwistedCount N N (-bj N n u j) P Q * fermatJacobiTwistedCount N N (bj N n u j) P Q) by ring, t]
  · obtain ⟨s, rfl⟩ : ∃ s, N = s + 1 := ⟨N - 1, by omega⟩
    have hs1 : 0 < s := by omega
    obtain ⟨k0, hk0v⟩ : ∃ k0 : Fin (s + 1), ((k0.val : ℕ) : ZMod (s + 1)) = j :=
      ⟨⟨j.val, ZMod.val_lt j⟩, ZMod.natCast_zmod_val j⟩
    have hk0 : bj (s + 1) n u j k0 = 0 := by
      simp only [bj, lab, hk0v]
      rw [if_neg (by rintro (h | h); exacts [hj h, hA h]), sub_self]
    have hb : ∀ i, bj (s + 1) n u j (k0.succAbove i) ≠ 0 := fun i h => by
      have hne := Fin.succAbove_ne k0 i
      simp only [bj, lab, sub_eq_zero] at h
      split_ifs at h with hc
      · exact hj h
      · apply hne
        ext
        have e := congrArg ZMod.val (h.symm.trans hk0v.symm)
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (k0.succAbove i).isLt,
          Nat.mod_eq_of_lt k0.isLt] at e
    rw [TS_eq_TSg, TS_eq_TSg, torusJacobiSum_succ_of_exponent_zero hp hfq N0 hm hd hs1 _ k0 hk0 hb,
      torusJacobiSum_succ_of_exponent_zero hp hfq N0 hm hd hs1 _ k0 (by rw [Pi.neg_apply, hk0, neg_zero])
        (fun i => by rw [Pi.neg_apply]; exact neg_ne_zero.2 (hb i))]
    have eb : (fun i => (-bj (s + 1) n u j) (k0.succAbove i)) = -(fun i => bj (s + 1) n u j (k0.succAbove i)) :=
      funext fun i => rfl
    have hb' : ∀ i, (fun i => bj (s + 1) n u j (k0.succAbove i)) i ≠ 0 := hb
    rw [eb, neg_mul_neg, torusJacobiSum_eq_mul_fermatTwistedCount hp hfq N0 hm hd hs1 _ hb',
      torusJacobiSum_eq_mul_fermatTwistedCount hp hfq N0 hm hd hs1 (-(fun i => bj (s + 1) n u j (k0.succAbove i))) (fun i => neg_ne_zero.2 (hb' i)), neg_neg]
    have hs' : ∑ i, bj (s + 1) n u j (k0.succAbove i) = 0 := by
      have := hsum
      rwa [Fin.sum_univ_succAbove _ k0, hk0, zero_add] at this
    have t := ((jg s (-(fun i => bj (s + 1) n u j (k0.succAbove i))) (by omega)
      (by simp only [Pi.neg_apply, Finset.sum_neg_distrib, hs', neg_zero])).1 (fun i => neg_ne_zero.2 (hb' i))).1
    rw [neg_neg] at t
    rw [show s + 1 - 3 = s - 2 by omega]
    rw [show ((Q : Qb) - 1) * fermatJacobiTwistedCount (s + 1) s (-(fun i => bj (s + 1) n u j (k0.succAbove i))) P Q *
        (((Q : Qb) - 1) * fermatJacobiTwistedCount (s + 1) s (fun i => bj (s + 1) n u j (k0.succAbove i)) P Q) =
      ((Q : Qb) - 1) ^ 2 * (fermatJacobiTwistedCount (s + 1) s (-(fun i => bj (s + 1) n u j (k0.succAbove i))) P Q *
        fermatJacobiTwistedCount (s + 1) s (fun i => bj (s + 1) n u j (k0.succAbove i)) P Q) by ring, t]

end DeRhamReciprocity.MonodromyResidualImage.JacobiSumNorm
end
end
section

namespace DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums

theorem skNorm_holds : SkNorm := DeRhamReciprocity.MonodromyResidualImage.JacobiSumNorm.skNorm_of skFin_holds

end DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums

namespace DeRhamReciprocity.MonodromyResidualImage.TraceNontriviality

theorem trOdd_holds : TrOdd :=
  DeRhamReciprocity.MonodromyResidualImage.JacobiSumTraceEstimate.traceOdd_of_jacobi_sums DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums.skFin_holds DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums.skStd_holds DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums.skConj_holds
    DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums.skMove_holds DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums.skSplit_holds DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums.skFour_holds
    DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums.skNorm_holds DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums.skGal_holds DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums.skInt_holds

end DeRhamReciprocity.MonodromyResidualImage.TraceNontriviality

end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TraceNontriviality
namespace CyclotomicActionExistence

lemma exists_act {M a : ℕ} (hM : 0 < M) (ha : a.Coprime M) :
    ∃ g : G, ∀ z : Qb, z ^ M = 1 → g z = z ^ a := by
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero ((M : ℕ) : Qb) := ⟨Nat.cast_ne_zero.2 hM.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb M
  have hζa : IsPrimitiveRoot (ζ ^ a) M := hζ.pow_of_coprime a ha
  have hmin : minpoly ℚ (ζ ^ a) = minpoly ℚ ζ := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hM, ← Polynomial.cyclotomic_eq_minpoly_rat hζa hM]
  obtain ⟨g, hg⟩ := IsConjRoot.exists_algEquiv (K := ℚ) (L := Qb) (x := ζ ^ a) (y := ζ) hmin
  refine ⟨g, fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, hg, ← pow_mul, ← pow_mul, mul_comm]

end CyclotomicActionExistence

theorem trDir : TrDir := by
  intro N p B hp hN hpN
  have hcop : N.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN).symm
  obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hcop 1 (p - 1)
  have hc1 : a.Coprime N := by
    have := ha1.gcd_eq
    rw [Nat.Coprime, this]; simp
  have hc2 : a.Coprime p := by
    have := ha2.gcd_eq
    rw [Nat.Coprime, this]
    have hd : ¬ p ∣ p - 1 := fun h => by
      have := Nat.eq_zero_of_dvd_of_lt h (Nat.sub_lt hp.pos one_pos)
      have := hp.two_le; omega
    exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hd)
  have hNp : 0 < N * p := Nat.mul_pos hN hp.pos
  obtain ⟨g, hact⟩ := CyclotomicActionExistence.exists_act hNp (Nat.Coprime.mul_right hc1 hc2)
  have hgN : g ∈ Gal (cyc N) := mem_Gal_cyc.2 fun z hz => by
    rw [hact z (by rw [pow_mul, hz, one_pow]), pow_eq_pow_mod _ hz, ha1, ← pow_eq_pow_mod _ hz, pow_one]
  have fdN : FiniteDimensional ℚ (cyc N) := fd_cyc hN
  have finiteDimensionalRat : FiniteDimensional ℚ (cyc (N * p)) := fd_cyc hNp
  have hle : cyc N ≤ cyc (N * p) := IntermediateField.adjoin.mono _ _ _ fun z (hz : z ^ N = 1) =>
    show z ^ (N * p) = 1 by rw [pow_mul, hz, one_pow]
  let B' : Finset ℕ := B ∪ p.primeFactors ∪ N.primeFactors
  obtain ⟨P, hmax, hoff, hdec, -, φ, hφ, hg'⟩ := TotallyRealModularity.chebotarevDegreeOne_holds (cyc N) (cyc (N * p)) hle finiteDimensionalRat g hgN B'
  have hpr : P.IsPrime := hmax.isPrime
  have hpP : (p : Zb) ∉ P := DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank.notMem_of_off hp.ne_zero hpr fun q hq =>
    hoff q (by simp only [B', Finset.mem_union]; tauto)
  have hNP : (N : Zb) ∉ P := DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank.notMem_of_off hN.ne' hpr fun q hq =>
    hoff q (by simp only [B', Finset.mem_union]; tauto)
  have hoffB : AutomorphyLiftingStatement.Off B P := fun q hq => hoff q (by simp only [B', Finset.mem_union]; tauto)
  haveI := hmax
  obtain ⟨q, hq, hqP⟩ := exists_prime_under P
  have := nf (cyc N)
  have := nf (⊥ : Fld)
  have e1 : GaloisComparison.qq (cyc N) P = GaloisComparison.qq ⊥ P := PolarisedDeformation.mh1.residueCard_eq_of_split₂ bot_le hmax fun x hx => hdec hx.1
  have e2 : GaloisComparison.qq ⊥ P = q := card_bot hq hmax hqP
  have hqp : q ≠ p := by rintro rfl; exact hpP hqP
  refine ⟨P, hmax, hoffB, by rw [e1, e2]; exact hq, hpP, hNP, ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero ((p : ℕ) : Qb) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
  have hz : ζ ^ p = 1 := hζ.pow_eq_one
  have f1 : φ ζ = ζ ^ GaloisComparison.qq (cyc N) P :=
    LocalLiftingRing.B.pow_fix hmax hq hqP ((Nat.coprime_primes hp hq).2 hqp.symm) hz hφ.2
  have f2 : g ζ = ζ ^ a := hact ζ (by rw [mul_comm, pow_mul, hz, one_pow])
  have f3 : (φ⁻¹ * g) ζ = ζ := (mem_Gal_cyc.1 hg') ζ (by rw [mul_comm, pow_mul, hz, one_pow])
  have f4 : g ζ = φ ζ := by
    have := congrArg φ f3
    simpa using this
  rw [f1, f2] at f4
  rw [pow_eq_pow_mod a hz, pow_eq_pow_mod (GaloisComparison.qq (cyc N) P) hz] at f4
  have f5 : a ≡ GaloisComparison.qq (cyc N) P [MOD p] :=
    hζ.pow_inj (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos) f4
  have f6 : ((GaloisComparison.qq (cyc N) P : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).2 f5).symm.trans ((ZMod.natCast_eq_natCast_iff _ _ _).2 ha2)
  rw [f6, Nat.cast_sub hp.one_le]
  simp

end DeRhamReciprocity.MonodromyResidualImage.TraceNontriviality
end
end
section

namespace DeRhamReciprocity.MonodromyResidualImage

theorem monodromyNontrivialOdd_holds : MonodromyNontrivialOdd := TraceNontriviality.monodromyNontrivialOdd_of_traces TraceNontriviality.trC TraceNontriviality.trOdd_holds TraceNontriviality.trDir

theorem monodromyNontrivialSquarefree_of_trTwoL (ht : TwistingGaloisCharacter.TrTwoL) : MonodromyNontrivialSquarefree :=
  TraceNontriviality.monodromyNontrivialSquarefree_of TraceNontriviality.trC fun N n u _ j J B hpar hsq hnp norms_le_uniformBound hc hi => ht N n u j J B hpar hsq hnp norms_le_uniformBound hc hi

end DeRhamReciprocity.MonodromyResidualImage

end
section

open scoped Classical Pointwise Matrix commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FamilyDeterminant
open DworkFamily DworkFamily.Q.FermatFibreDeterminant DworkFamily.DeterminantClassAllRanks.FermatDeterminantAnyRank

theorem exists_pow_eq_det_red (N n u p f : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
    (L : Fld) (c : Qb) (par : IsDworkParameterAnyRank N n u) (hpN : ¬ p ∣ N) (hnN : Nat.Coprime n N) (hf : 0 < f)
    (hq : p ^ f ≡ 1 [MOD N]) (hev : Even n → 4 * n ^ 2 * (p - 1) ∣ p ^ f - 1) (fL : FiniteDimensional ℚ L)
    (hK : K0 N n u ≤ L) (hCM : PolarisedDeformation.CM (PolarisedDeformation.kp L) L) (hc : c ∈ PolarisedDeformation.kp L) (hc0 : c ≠ 0)
    (hs0 : ∀ s ∈ Gal (PolarisedDeformation.kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) :
    ∀ g ∈ Gal L, ∃ x : kl p, x ^ (p ^ f) = x ∧ x ^ n = (red (F.R c 0) g).val.det := by
  have hC := DworkFamily.DeterminantClassAllRanks.cyclotomicDetIsNthPower_of_chebotarev TotallyRealModularity.chebotarevDegreeOne_holds
  have hG := DworkFamily.DeterminantClassAllRanks.generator_det_isNthPower_of_gaussSum TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.DeterminantClassAllRanks.gaussSumFrobeniusFormula_holds
  intro g hg
  have hN1 : 1 < N := by have := par.three; omega
  have hN0 : 0 < N := by omega
  have h0N : (0 : Qb) ^ N ≠ 1 := by rw [zero_pow hN0.ne']; exact zero_ne_one
  set r := F.R 1 0 with hrd
  have fK := fd_K0 par
  have repK : IsRep (Gal (K0 N n u)) r := F.rep _ 1 0 fK le_rfl (one_mem _) (zero_mem _) one_ne_zero h0N
  have repL : IsRep (Gal L) r := F.rep L 1 0 fL hK (one_mem _) (zero_mem _) one_ne_zero h0N
  have hrK := DworkFamily.F.QuadraticStepLemmas.hom_red repK
  have hD : IsHom (Gal (K0 N n u)) (fun x => (red r x).val.det) := fun a ha b hb => by
    simp only [hrK a ha b hb, Units.val_mul, Matrix.det_mul]
  have D1 : (red r 1).val.det = 1 := by
    have h1 := hrK 1 (one_mem _) 1 (one_mem _)
    have : red r 1 = 1 := by simpa using h1
    rw [this]
    simp
  have gK : g ∈ Gal (K0 N n u) := Gal_anti hK hg
  have hdet : (red (F.R c 0) g).val.det = (red r g).val.det := by
    rw [red_det, det_c F par fL hK (hCM.le hc) hc0 hg, ← red_det]
  rcases Nat.even_or_odd n with he | ho
  ·
    obtain ⟨σ, σK, hσ, y, qy, ny⟩ := hG N n u p f j J F par hpN hnN hf hq (hev he)
    obtain ⟨a, ⟨i, -, rfl⟩, ha⟩ := DworkFamily.DworkGeometryAllRanks.k0a N n u par g gK
    have pK : σ ^ i ∈ Gal (K0 N n u) := pow_mem σK i
    have hi := DworkFamily.F.RootOfUnityExponent.actsOnRootsOfUnityByPow_pow hN1 hσ i
    have hh : (σ ^ i)⁻¹ * g ∈ Gal (cyc N) := mem_Gal_cyc.2 fun z hz => by
      have h1 := hi z hz
      have h2 := ha z hz
      rw [AlgEquiv.mul_apply, h2, ← h1, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    obtain ⟨y', -, q', n'⟩ := hC N n u p f j J F _ par hpN hf hq hev hh
    have Dp : ∀ k, (red r (σ ^ k)).val.det = (red r σ).val.det ^ k := fun k => by
      induction k with
      | zero => simpa using D1
      | succ k ih =>
        have h := hD _ (pow_mem σK k) _ σK
        rw [pow_succ]
        refine h.trans ?_
        show (red r (σ ^ k)).val.det * (red r σ).val.det = _
        rw [ih, pow_succ]
    have hg' : (red r g).val.det = (red r (σ ^ i)).val.det * (red r ((σ ^ i)⁻¹ * g)).val.det := by
      have := hD _ pK _ (mul_mem (inv_mem pK) gK)
      simp only [mul_inv_cancel_left] at this
      exact this
    refine ⟨y ^ i * y', ?_, ?_⟩
    · rw [mul_pow, q', pow_right_comm, qy]
    · rw [hdet, hg', Dp, mul_pow, n', pow_right_comm, ny]
  obtain ⟨s, hcs⟩ := DworkFamily.BrauerDescentCMFields.conj_ex
  have hs : s ∈ Gal (PolarisedDeformation.kp L) := DworkFamily.BrauerDescentCMFields.conj_mem hcs
  have hs' : s ∉ Gal L := hCM.cx s hcs
  have gF : g ∈ Gal (PolarisedDeformation.kp L) := Gal_anti hCM.le hg
  have hsg : s * g ∉ Gal L := fun h => hs' (by simpa using mul_mem h (inv_mem hg))
  have hconj : s * g * s⁻¹ ∈ Gal L :=
    hCM.two _ (mul_mem hs gF) _ (inv_mem hs) hsg (fun h => hs' (by simpa using inv_mem h))
  have cK : s * g * s⁻¹ ∈ Gal (K0 N n u) := Gal_anti hK hconj
  have polarization_condition := F.pol L 1 0 fL hK hCM (one_mem _) (zero_mem _) one_ne_zero h0N hs0
  have pd := pol_det polarization_condition repL.1 hs hs' hg hconj
  obtain ⟨eo, cn, he, hcn⟩ := exists_integral_eps_residue_eq_natCast (p := p) g
  have pO : eo ^ ((N - 2) * n) * (r (s * g * s⁻¹)).val.det * (r g).val.det = 1 := by
    apply Subtype.val_injective
    simpa [he] using pd
  have pk := congrArg (IsLocalRing.residue (Ol p)) pO
  rw [map_mul, map_mul, map_pow, map_one, hcn, ← red_det, ← red_det] at pk
  obtain ⟨a₁, ha₁⟩ := DworkFamily.F.CyclotomicInductionSwitch.ex_om' hN1 s
  obtain ⟨a₂, ha₂⟩ := DworkFamily.F.CyclotomicInductionSwitch.ex_om' hN1 g
  have hcomm : s * g * s⁻¹ * g⁻¹ ∈ Gal (cyc N) := by
    have := DworkFamily.F.Fr.comm_cyc ha₁ ha₂
    rwa [commutatorElement_def] at this
  have hpow : g ^ n ∈ Gal (cyc N) := pow_n par gK
  obtain ⟨y₁, -, q₁, n₁⟩ := hC N n u p f j J F _ par hpN hf hq hev hcomm
  obtain ⟨y₂, y₂0, q₂, n₂⟩ := hC N n u p f j J F _ par hpN hf hq hev hpow
  set d := (red r g).val.det with hd
  set a' := (red r (s * g * s⁻¹)).val.det with ha'
  have e1 : y₁ ^ n * d = a' := by
    have h1 := hD _ cK _ (inv_mem gK)
    have h2 := hD _ (inv_mem gK) _ gK
    simp only [inv_mul_cancel, D1] at h1 h2
    rw [n₁, h1, mul_assoc, ← h2, mul_one]
  have e2 : y₂ ^ n = d ^ n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := par.np.pos; omega⟩
    rw [n₂]
    exact DworkFamily.F.RootOfUnityExponent.hom_pow hD gK k
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ho.exists_bit1.imp fun _ h => h
  set v := (cn : kl p) ^ (N - 2) * y₁ with hv
  have e3 : v ^ n * d ^ 2 = 1 := by
    rw [hv, mul_pow, ← pow_mul, sq, ← mul_assoc, mul_assoc ((cn : kl p) ^ ((N - 2) * n)), e1]
    exact pk
  have qv : v ^ (p ^ f) = v := by
    rw [hv, mul_pow, q₁, pow_right_comm, nat_frob]
  refine ⟨y₂ * v ^ m, ?_, ?_⟩
  · rw [mul_pow, q₂, pow_right_comm, qv]
  · rw [hdet, mul_pow, e2, ← pow_mul, mul_comm m, pow_mul]
    calc d ^ n * (v ^ n) ^ m = d * ((v ^ n * d ^ 2) ^ m) := by
          rw [mul_pow, hm]
          ring
      _ = d := by rw [e3, one_pow, mul_one]

end DeRhamReciprocity.MonodromyResidualImage.FamilyDeterminant
end
end
