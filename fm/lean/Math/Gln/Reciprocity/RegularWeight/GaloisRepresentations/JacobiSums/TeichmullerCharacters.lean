import Gln.Reciprocity.RegularWeight.GaloisRepresentations.JacobiSums.OddTraceStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TwistedCountsIntegral
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ChoiceOfFields
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums
namespace TeichmullerCharacter
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums

attribute [local instance] Ideal.Quotient.field

lemma pow_succ_sub {K : Type*} [Monoid K] {M : ℕ} (hM : 1 < M) (x : K) : x ^ M = x ^ (M - 1) * x := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]

lemma fix_finite {P : Ideal Zb} [P.IsMaximal] {M : ℕ} (hM : 1 < M) :
    {x : Zb ⧸ P | x ^ M = x}.Finite := by
  refine (Finset.finite_toSet (insert 0 (FiniteSubfieldCharSum.rt (Zb ⧸ P) (M - 1)))).subset ?_
  intro x hx
  have hx' : x ^ M = x := hx
  by_cases h0 : x = 0
  · simp [h0]
  · refine Finset.mem_insert_of_mem ((FiniteSubfieldCharSum.mem_rootsFinset (by omega)).2 ?_)
    refine mul_right_cancel₀ h0 ?_
    rw [← pow_succ_sub hM, one_mul, hx']

lemma mem_finiteSubfield_iff_pow_eq {P : Ideal Zb} [P.IsMaximal] {M : ℕ} (hM : 1 < M) (x : Zb ⧸ P) :
    x ∈ fq P M ↔ x ^ M = x := by
  unfold fq
  rw [dif_pos (fix_finite hM), Set.Finite.mem_toFinset]
  rfl

lemma mem_finiteFieldUnits_iff {P : Ideal Zb} [P.IsMaximal] {M : ℕ} (hM : 1 < M) (x : Zb ⧸ P) :
    x ∈ residueFieldNonzeroElements P M ↔ x ^ (M - 1) = 1 := by
  unfold residueFieldNonzeroElements
  rw [Finset.mem_filter, mem_finiteSubfield_iff_pow_eq hM]
  constructor
  · rintro ⟨h1, h0⟩
    refine mul_right_cancel₀ h0 ?_
    rw [← pow_succ_sub hM, one_mul, h1]
  · intro h
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at h
      exact zero_ne_one h
    exact ⟨by rw [pow_succ_sub hM, h, one_mul], h0⟩

lemma mem_of_mem_residueFieldNonzeroElements {P : Ideal Zb} [P.IsMaximal] {Q : ℕ} (hQ : 1 < Q) {x : Zb ⧸ P} (hx : x ∈ residueFieldNonzeroElements P Q) :
    x ∈ FQx P Q := by
  unfold residueFieldNonzeroElements at hx
  rw [Finset.mem_filter, mem_finiteSubfield_iff_pow_eq hQ] at hx
  exact hx

lemma t_prod {ι k L : Type*} [Field k] [Field L] {m Q : ℕ} {t : k → L} (D : FiniteSubfieldCharSum.Dat m Q t)
    (f : ι → k) (s : Finset ι) : (∀ i ∈ s, f i ∈ FiniteSubfieldCharSum.rt k m) →
    (∏ i ∈ s, f i) ∈ FiniteSubfieldCharSum.rt k m ∧ t (∏ i ∈ s, f i) = ∏ i ∈ s, t (f i) := by
  refine Finset.induction_on s (fun _ => ⟨by simpa using D.one_mem, by simpa using D.t_one⟩) ?_
  intro a s ha ih h
  have h1 := h a (Finset.mem_insert_self a s)
  have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact ⟨D.mul_mem h1 ih'.1, by rw [D.tmul _ h1 _ ih'.1, ih'.2]⟩

theorem chr_mu : ChrMu := by
  intro N P Q c _ hs hc
  have := hs.1
  exact DworkFamily.M.TwistedCountIntegrality.chr_pow_m hs (mem_of_mem_residueFieldNonzeroElements hs.2.2.1 hc)

end TeichmullerCharacter

end DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums
namespace FibreSumCancellation
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums

attribute [local instance] Ideal.Quotient.field

lemma fib_sum {k L : Type*} [Field k] [Field L] {m Q : ℕ} {t : k → L} (D : FiniteSubfieldCharSum.Dat m Q t) {s : ℕ}
    (g : (Fin s → k) → L) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin s => FiniteSubfieldCharSum.rt k ((Q - 1) * m)), g (fun i => x i ^ m) =
      (m : L) ^ s * ∑ y ∈ Fintype.piFinset (fun _ : Fin s => FiniteSubfieldCharSum.rt k (Q - 1)), g y := by
  have hmap : ∀ x ∈ Fintype.piFinset (fun _ : Fin s => FiniteSubfieldCharSum.rt k ((Q - 1) * m)),
      (fun i => x i ^ m) ∈ Fintype.piFinset (fun _ : Fin s => FiniteSubfieldCharSum.rt k (Q - 1)) := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx ⊢
    exact fun i => D.R_pow (hx i)
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  have hf : (Fintype.piFinset (fun _ : Fin s => FiniteSubfieldCharSum.rt k ((Q - 1) * m))).filter
      (fun x => (fun i => x i ^ m) = y) =
      Fintype.piFinset (fun i => (FiniteSubfieldCharSum.rt k ((Q - 1) * m)).filter (fun x => x ^ m = y i)) := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, funext_iff]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [hf, Fintype.card_piFinset]
  rw [Fintype.mem_piFinset] at hy
  rw [Finset.prod_congr rfl fun i _ => D.fib (hy i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow]

lemma residueFieldNonzeroElements_eq_roots {P : Ideal Zb} [P.IsMaximal] {M : ℕ} (hM : 1 < M) :
    residueFieldNonzeroElements P M = FiniteSubfieldCharSum.rt (Zb ⧸ P) (M - 1) := by
  ext x
  rw [TeichmullerCharacter.mem_finiteFieldUnits_iff hM, FiniteSubfieldCharSum.mem_rootsFinset (by omega)]

lemma cancel (a b n S : Qb) (ha : a ≠ 0) : (a * b)⁻¹ * ((a * n) * S) = n * b⁻¹ * S := by
  rw [mul_inv, show a⁻¹ * b⁻¹ * (a * n * S) = (a⁻¹ * a) * (n * b⁻¹ * S) by ring, inv_mul_cancel₀ ha,
    one_mul]

end FibreSumCancellation
end DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums
namespace JacobiSummand
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums

attribute [local instance] Ideal.Quotient.field

def characterSumSummand (N n u : ℕ) (P : Ideal Zb) (Q : ℕ) (c : Zb ⧸ P) (y : Fin N → Zb ⧸ P) : Qb :=
  if (∑ k : Fin N, (if k.val = 0 then c else 1) * y k = 0 ∧ ∏ k, chr N P Q (y k) = 1) then
    (∏ k, chr N P Q (y k) ^ labelNat N n u k)⁻¹ else 0

lemma summand {N n u : ℕ} {P : Ideal Zb} [P.IsMaximal] {Q : ℕ} (c : Zb ⧸ P)
    (D : FiniteSubfieldCharSum.Dat N Q (tch N P)) (x : Fin N → Zb ⧸ P)
    (hx : x ∈ Fintype.piFinset (fun _ : Fin N => FiniteSubfieldCharSum.rt (Zb ⧸ P) ((Q - 1) * N))) :
    (if dw N c 0 x = 0 ∧ ∏ i, x i ^ (Q - 1) = 1 then (chi N n u P Q x)⁻¹ else 0) =
      characterSumSummand N n u P Q c (fun i => x i ^ N) := by
  rw [Fintype.mem_piFinset] at hx
  have hc : ∀ i, chr N P Q (x i ^ N) = tch N P (x i ^ (Q - 1)) := fun i => by
    unfold chr
    rw [← pow_mul, Nat.mul_div_cancel' D.dvd]
  have hdw : dw N c 0 x = ∑ k : Fin N, (if k.val = 0 then c else 1) * x k ^ N := by
    unfold dw
    simp
  have hR : ∀ i ∈ (Finset.univ : Finset (Fin N)), x i ^ (Q - 1) ∈ FiniteSubfieldCharSum.rt (Zb ⧸ P) N :=
    fun i _ => D.R_mem (hx i)
  have hT := TeichmullerCharacter.t_prod D (fun i => x i ^ (Q - 1)) Finset.univ hR
  have hiff : (∏ i, x i ^ (Q - 1) = 1) ↔ ∏ i, chr N P Q (x i ^ N) = 1 := by
    simp only [hc]
    rw [← hT.2]
    exact ⟨fun h => by rw [h, D.t_one], fun h => D.eqOneOfMapEqOne _ hT.1 h⟩
  unfold characterSumSummand chi
  simp only [hc]
  simp only [hc] at hiff
  exact if_congr (and_congr (by rw [hdw]) hiff) rfl rfl

end JacobiSummand

attribute [local instance] Ideal.Quotient.field

theorem torusCountAtZeroAsPowerSum_of (hTX : TorusCountInCoordinates) (hCH : RootsOfUnityProductOneCard) : TorusCountAtZeroAsPowerSum := by
  intro N n u P Q c hp hs
  have := hs.1
  have hN := hp.three
  have hQ := hs.2.2.1
  have D := DworkFamily.M.FiniteSubfieldCharSum.dat P (m := N) (by omega) hs
  have hM : 1 < (Q - 1) * N + 1 := by
    have : 0 < (Q - 1) * N := Nat.mul_pos (by omega) (by omega)
    omega
  have hTT : TT N P Q = Fintype.piFinset (fun _ : Fin N => DworkFamily.M.FiniteSubfieldCharSum.rt (Zb ⧸ P) ((Q - 1) * N)) := by
    unfold TT
    rw [FibreSumCancellation.residueFieldNonzeroElements_eq_roots hM, Nat.add_sub_cancel]
  rw [hTX N n u P Q c 0 hp hs, hTT, Finset.sum_congr rfl fun x hx => JacobiSummand.summand c D x hx,
    FibreSumCancellation.fib_sum D, FibreSumCancellation.residueFieldNonzeroElements_eq_roots hQ, TorusNormalisingFactor, hCH N P Q (by omega) hs, Nat.cast_pow,
    TeichmullerCharacter.pow_succ_sub (by omega : 1 < N) (N : Qb)]
  exact FibreSumCancellation.cancel _ _ _ _ (pow_ne_zero _ (by exact_mod_cast (by omega : N ≠ 0)))

end DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums
end
end
section

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums

theorem chrMu_holds : ChrMu := TeichmullerCharacter.chr_mu

theorem torusCountAtZeroAsPowerSum_holds (hTX : TorusCountInCoordinates) (hCH : RootsOfUnityProductOneCard) : TorusCountAtZeroAsPowerSum := torusCountAtZeroAsPowerSum_of hTX hCH

end DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums

end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.StandardPrimeDivisibility

theorem q_mem {N : ℕ} {P : Ideal Zb} (hq : (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P).Prime) :
    ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : ℕ) : Zb) ∈ P := by
  unfold GaloisComparison.qq at hq ⊢
  have hf : Finite (𝓞 (AutomorphyLiftingStatement.cyc N) ⧸ P.under (𝓞 (AutomorphyLiftingStatement.cyc N))) := Nat.finite_of_card_ne_zero hq.ne_zero
  have := Fintype.ofFinite (𝓞 (AutomorphyLiftingStatement.cyc N) ⧸ P.under (𝓞 (AutomorphyLiftingStatement.cyc N)))
  have h1 := Nat.cast_card_eq_zero (𝓞 (AutomorphyLiftingStatement.cyc N) ⧸ P.under (𝓞 (AutomorphyLiftingStatement.cyc N)))
  rw [← Nat.card_eq_fintype_card, ← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
    Ideal.under_def, Ideal.mem_comap, map_natCast] at h1
  exact h1

theorem dvd_of {N : ℕ} {P : Ideal Zb} (hN0 : 0 < N) (hP : P.IsMaximal) (hm : (N : Zb) ∉ P)
    (hq : (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P).Prime) : N ∣ GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P - 1 := by
  have : FiniteDimensional ℚ (AutomorphyLiftingStatement.cyc N) := AutomorphyLiftingStatement.fd_cyc hN0
  have : NumberField (AutomorphyLiftingStatement.cyc N) := CharactersWithLocalConditions.nf _
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob (AutomorphyLiftingStatement.cyc N) P
  set Q := GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P with hQ
  have : NeZero N := ⟨hN0.ne'⟩
  have : NeZero (N : Qb) := ⟨Nat.cast_ne_zero.2 hN0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  let z : Zb := ⟨ζ, DworkFamily.M.FiniteSubfieldCharSum.int_of_pow hN0 hζ.pow_eq_one⟩
  have hinj : Function.Injective (algebraMap Zb Qb) := RingOfIntegers.coe_injective
  have hz : IsPrimitiveRoot z N := IsPrimitiveRoot.of_map_of_injective (f := algebraMap Zb Qb) (hf := hinj) hζ
  have hfix : φ • z = z := RingOfIntegers.ext (DworkFamily.M.TwistedCountIntegrality.fix_root hφ.1 hζ.pow_eq_one)
  have h1 := hφ.2 z
  rw [hfix] at h1
  have h2 : Ideal.Quotient.mk P z = Ideal.Quotient.mk P (z ^ Q) := Ideal.Quotient.eq.2 h1
  have h3 : z = z ^ Q := DworkFamily.M.FiniteSubfieldCharSum.mk_inj P hm hz.pow_eq_one
    (by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]) h2
  have hq1 := hq.one_lt
  have h4 : z ^ (Q - 1) = 1 := by
    have hz0 : z ≠ 0 := hz.ne_zero hN0.ne'
    refine mul_left_cancel₀ hz0 ?_
    rw [← pow_succ', Nat.sub_add_cancel hq1.le, mul_one]
    exact h3.symm
  exact hz.dvd_of_pow_eq_one _ h4

theorem std_of (N : ℕ) (P : Ideal Zb) (hN : 0 < N) (hP : P.IsMaximal) (hm : (N : Zb) ∉ P)
    (hq : (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P).Prime) : DworkFamily.M.Std N P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) := by
  refine ⟨hP, hm, hq.one_lt, ?_, _, 1, hq, q_mem hq, (pow_one _).symm⟩
  exact ((Nat.modEq_iff_dvd' hq.one_lt.le).2 (dvd_of hN hP hm hq)).symm

end DeRhamReciprocity.MonodromyResidualImage.StandardPrimeDivisibility
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.PrimeTransport

theorem max_of (g : G) {P : Ideal Zb} (hP : P.IsMaximal) : (g • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)

theorem nat_of (g : G) (P : Ideal Zb) (x : ℕ) (h : (x : Zb) ∉ P) : (x : Zb) ∉ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : g⁻¹ • (x : Zb) = x := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) x
  rw [e]
  exact h

theorem conj_mem_gal_cyclotomic₃ (N : ℕ) (s : G) : ∀ x ∈ Gal (AutomorphyLiftingStatement.cyc N), s * x * s⁻¹ ∈ Gal (AutomorphyLiftingStatement.cyc N) := by
  intro x hx
  rw [AutomorphyLiftingStatement.mem_Gal_cyc] at hx ⊢
  intro z hz
  have e1 : (s⁻¹ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  have e2 : s (s⁻¹ z) = z := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hx _ e1, e2]

theorem cyc_zero : AutomorphyLiftingStatement.cyc 0 = ⊤ := by
  unfold AutomorphyLiftingStatement.cyc
  simp

theorem card_top (R : Ideal Zb) : Nat.card (𝓞 (⊤ : Fld) ⧸ R.under (𝓞 (⊤ : Fld))) = Nat.card (Zb ⧸ R) := by
  let f : 𝓞 (⊤ : Fld) →+* Zb ⧸ R := (Ideal.Quotient.mk R).comp (algebraMap (𝓞 (⊤ : Fld)) Zb)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := CharactersWithLocalConditions.exists_alg (k := ⊤) x (by simp)
    exact ⟨a, by show Ideal.Quotient.mk R (algebraMap (𝓞 (⊤ : Fld)) Zb a) = _; rw [ha]⟩
  have hker : RingHom.ker f = R.under (𝓞 (⊤ : Fld)) := by
    ext a
    rw [RingHom.mem_ker, Ideal.under_def, Ideal.mem_comap]
    simp only [f, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact Nat.card_congr ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hf)).toEquiv

theorem card_smul (g : G) (P : Ideal Zb) : Nat.card (Zb ⧸ g • P) = Nat.card (Zb ⧸ P) :=
  (Nat.card_congr (Ideal.quotientEquiv P (g • P) (MulSemiringAction.toRingEquiv G Zb g)
    (by rw [Ideal.pointwise_smul_def]; rfl)).toEquiv).symm

theorem qq_cyclotomic_smul (N : ℕ) (g : G) (P : Ideal Zb) (hP : P.IsMaximal) :
    GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) (g • P) = GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [cyc_zero]
    unfold GaloisComparison.qq
    rw [card_top, card_top, card_smul]
  · have : FiniteDimensional ℚ (AutomorphyLiftingStatement.cyc N) := AutomorphyLiftingStatement.fd_cyc hN
    have := hP
    refine DworkFamily.InitialDataFieldChoice.residueCard_smul_eq (conj_mem_gal_cyclotomic₃ N g) fun x hx => ?_
    simpa using conj_mem_gal_cyclotomic₃ N g⁻¹ x hx

theorem move_of (N : ℕ) (g : G) (P : Ideal Zb) (hP : P.IsMaximal) : (g • P).IsMaximal ∧
    GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) (g • P) = GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P ∧ ∀ x : ℕ, (x : Zb) ∉ P → (x : Zb) ∉ g • P :=
  ⟨max_of g hP, qq_cyclotomic_smul N g P hP, nat_of g P⟩

end DeRhamReciprocity.MonodromyResidualImage.PrimeTransport
end
end
section

namespace DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums

theorem skFin_holds : SkFin := fun N P Q hs => DeRhamReciprocity.MonodromyResidualImage.FiniteSubfieldAndRootInversion.fin_of N P Q hs

theorem skStd_holds : SkStd := fun N P hN hP hm hq => DeRhamReciprocity.MonodromyResidualImage.StandardPrimeDivisibility.std_of N P hN hP hm hq

theorem skConj_holds : SkConj := fun N hN => DeRhamReciprocity.MonodromyResidualImage.FiniteSubfieldAndRootInversion.conj_of N hN

theorem skMove_holds : SkMove := fun N g P hP => DeRhamReciprocity.MonodromyResidualImage.PrimeTransport.move_of N g P hP

end DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums

end
section

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums

theorem skSplit_holds : SkSplit :=
  DeRhamReciprocity.MonodromyResidualImage.PointCountFourierSplit.skSplit_of DeRhamReciprocity.MonodromyResidualImage.TorusCountInnerSum.torusSum_statement_holds DeRhamReciprocity.MonodromyResidualImage.DworkBoundaryCount.bd_holds DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums.fib_holds
    DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums.torusCharacterSumVanishes_holds

theorem skFour_holds : SkFour :=
  DeRhamReciprocity.MonodromyResidualImage.PointCountFourierSplit.skFour_of (DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums.torusCountAtZeroAsPowerSum_holds DeRhamReciprocity.MonodromyResidualImage.TorusCountInnerSum.torusSum_statement_holds DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums.cardH_holds)
    DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums.chrMu_holds (DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums.orth_holds skFin_holds) DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums.sub_holds

end DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums

end
end
