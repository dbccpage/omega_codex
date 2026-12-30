import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.PowerSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.EmbeddingsAndPrimes
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.SymmetricPairing
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
section
open Polynomial DworkFamily.St
noncomputable section
namespace RegularReciprocity.PowerSumMultiset

theorem psum (s t : Multiset ℂ) (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ N : ℕ, 0 < N → (s.map (· ^ N)).sum = (t.map (· ^ N)).sum) : s = t :=
  (DworkFamily.G.exp_repaired ℂ s t).1 (fun r hr => h r hr) (fun _ hx e => hs (e ▸ hx)) (fun _ hx e => ht (e ▸ hx))

section
variable {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : GL (Fin n) (Ql p))

def uu : GL (Fin n) ℂ :=
  Units.map (ι.toRingHom.mapMatrix : Matrix (Fin n) (Fin n) (Ql p) →+* Matrix (Fin n) (Fin n) ℂ).toMonoidHom M

lemma charpoly_uu_eq_map : (uu ι M).val.charpoly = M.val.charpoly.map ι.toRingHom := by
  exact Matrix.charpoly_map M.val ι.toRingHom

lemma trace_uu_zpow (N : ℤ) : ((uu ι M) ^ N).val.trace = ι (M ^ N).val.trace := by
  rw [uu, ← map_zpow]
  show ((M ^ N).val.map ι).trace = ι (M ^ N).val.trace
  simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]

theorem cpt (s : Multiset ℂ) (hs : 0 ∉ s) :
    (M.val.charpoly = ((s.map fun z => X - C z).prod).map ι.symm.toRingHom ↔
      ∀ N : ℕ, 0 < N → ι (M ^ N).val.trace = (s.map (· ^ N)).sum) ∧
    (M.val.charpoly = ((s.map fun z => X - C z).prod).map ι.symm.toRingHom →
      s.card = n ∧ ∀ N : ℤ, ι (M ^ N).val.trace = (s.map (· ^ N)).sum) := by
  have back : M.val.charpoly = ((uu ι M).val.charpoly).map ι.symm.toRingHom := by
    rw [charpoly_uu_eq_map, Polynomial.map_map]; simp
  have fw : M.val.charpoly = ((s.map fun z => X - C z).prod).map ι.symm.toRingHom →
      (uu ι M).val.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol s := fun h => by
    rw [charpoly_uu_eq_map, h, Polynomial.map_map]; simp [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol]
  have key : M.val.charpoly = ((s.map fun z => X - C z).prod).map ι.symm.toRingHom →
      s.card = n ∧ ∀ N : ℤ, ι (M ^ N).val.trace = (s.map (· ^ N)).sum := fun h => by
    have e := fw h
    refine ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_card e, fun N => ?_⟩
    rw [← trace_uu_zpow]; exact AutomorphicRepresentationsGL.GaloisRepresentationBasics.tr_zpow e N
  refine ⟨⟨fun h N _ => by simpa using (key h).2 N, fun h => ?_⟩, key⟩
  have e : (uu ι M).val.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (uu ι M).val.charpoly.roots :=
    (IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _)
  have h0 : 0 ∉ (uu ι M).val.charpoly.roots := fun hm => by
    have := (Matrix.isUnit_iff_isUnit_det _).1 (uu ι M).isUnit
    rw [Matrix.det_eq_prod_roots_charpoly, Multiset.prod_eq_zero hm] at this
    exact not_isUnit_zero this
  have hr : (uu ι M).val.charpoly.roots = s := psum _ _ h0 hs fun N hN => by
    have := AutomorphicRepresentationsGL.GaloisRepresentationBasics.tr_zpow e N
    rw [trace_uu_zpow] at this
    simp only [zpow_natCast] at this
    rw [← this, h N hN]
  rw [back, e, hr]; rfl
end

end RegularReciprocity.PowerSumMultiset
end
end
section
open scoped NumberField Pointwise
open NumberField DworkFamily.St
noncomputable section
namespace RegularReciprocity.PowerSumMultiset

lemma one_lt_residue_card_bot (P : Ideal Zb) (hP : P.IsMaximal) : 1 < qN ⊥ P := WeilDeligneTheory.one_lt_residueCard₁₃ ⊥ P

lemma rdeg {k : Fld} (hk : IsFiniteOverRat k) {P : Ideal Zb} (hP : P.IsMaximal) :
    qN k P = qN ⊥ P ^ resDeg k P ∧ 0 < resDeg k P := by
  obtain ⟨m, m0, e⟩ := DworkFamily.G.BaseFieldRootsOfUnity.exists_residueCard_eq_pow₂ (k := ⊥) (k' := k) bot_le P
  have : resDeg k P = m := by
    show Nat.log (qN ⊥ P) (qN k P) = m
    rw [show qN k P = qN ⊥ P ^ m from e, Nat.log_pow (one_lt_residue_card_bot P hP)]
  rw [this]; exact ⟨e, m0⟩

lemma frob_mk {k : Fld} {P : Ideal Zb} {f : AbsGaloisRat} (hf : IsFrob k P f) (j : ℕ) (x : Zb) :
    Ideal.Quotient.mk P (f ^ j • x) = Ideal.Quotient.mk P x ^ qN k P ^ j := CharactersWithLocalConditions.frob_pow hf j x

lemma frobenius_inv_mul_pow_mem_inertia {k K : Fld} (hK : IsFiniteOverRat K) {P : Ideal Zb} (hP : P.IsMaximal) {m : ℕ}
    (e : qN K P = qN k P ^ m) {f f' : AbsGaloisRat} (hf : IsFrob k P f) (hf' : IsFrob K P f') :
    f'⁻¹ * f ^ m ∈ Ine P := by
  have : NumberField K := CharactersWithLocalConditions.nf K
  have hD : f' ∈ CharactersWithLocalConditions.Dec P := CharactersWithLocalConditions.frob_Dec hf'
  refine CharactersWithLocalConditions.mem_Ine.2 fun x => ?_
  rw [← CharactersWithLocalConditions.smul_mem_iff_of_Dec hD, smul_sub, ← mul_smul, mul_inv_cancel_left, ← Ideal.Quotient.eq]
  have h1 := frob_mk hf' 1 x
  rw [pow_one, pow_one] at h1
  rw [frob_mk hf m x, ← e, h1]

lemma toTr {s : AbsGaloisRat} {k k' : Fld} (h : Moves s k k') : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr s k k' := fun g => by
  rw [show (s * g * s⁻¹ ∈ CharactersWithLocalConditions.Gal k') ↔ s⁻¹ * (s * g * s⁻¹) * s ∈ Gal k from h _,
    show s⁻¹ * (s * g * s⁻¹) * s = g by group]; rfl

lemma galBot (g : AbsGaloisRat) : g ∈ Gal (⊥ : Fld) := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
  obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes r

lemma trBot (s : AbsGaloisRat) : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr s ⊥ ⊥ := fun _ => iff_of_true (galBot _) (galBot _)

lemma dvd_of_mem {k : Fld} (hk : IsFiniteOverRat k) {P : Ideal Zb} (hP : P.IsMaximal) {f : AbsGaloisRat} (hf : IsFrob ⊥ P f)
    {N : ℕ} (hN : f ^ N ∈ Gal k) : resDeg k P ∣ N := by
  have : NumberField k := CharactersWithLocalConditions.nf k
  have := CharactersWithLocalConditions.under_max k P
  obtain ⟨e, -⟩ := rdeg hk hP
  refine (ArtinSatoTate.EmbeddingsAndPrimes.pow_mem_iff (P.under (𝓞 k)) (CharactersWithLocalConditions.under_ne_bot k P) (one_lt_residue_card_bot P hP) ?_ N).1 fun a => ?_
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact e
  · have fix : f ^ N • (algebraMap (𝓞 k) Zb a) = algebraMap (𝓞 k) Zb a :=
      RingOfIntegers.ext (CharactersWithLocalConditions.mem_Gal.1 hN _ (a : k).2)
    show algebraMap (𝓞 k) Zb (a ^ qN ⊥ P ^ N - a) ∈ P
    rw [map_sub, map_pow, ← Ideal.Quotient.eq, map_pow, ← frob_mk hf N, fix]

lemma ae_part {k : Fld} (hk : IsFiniteOverRat k) : AEv fun P => Ine P ≤ Gal k ∧ ∀ f, IsFrob ⊥ P f →
    IsFrob k P (f ^ resDeg k P) ∧ ∀ N : ℕ, f ^ N ∈ Gal k ↔ resDeg k P ∣ N := by
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_ram k hk
  refine ⟨B, fun P hP o => ⟨hB P hP o, fun f hf => ?_⟩⟩
  have hI := hB P hP o
  obtain ⟨e, -⟩ := rdeg hk hP
  have := hP
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob k P
  have h1 : φ⁻¹ * f ^ resDeg k P ∈ Ine P := frobenius_inv_mul_pow_mem_inertia hk hP e hf hφ
  have hr : f ^ resDeg k P ∈ Gal k := by
    have := mul_mem hφ.1 (hI h1); rwa [mul_inv_cancel_left] at this
  refine ⟨⟨hr, fun x => ?_⟩, fun N => ⟨dvd_of_mem hk hP hf, ?_⟩⟩
  · rw [← Ideal.Quotient.eq, frob_mk hf, map_pow, e]
  · rintro ⟨c, rfl⟩; rw [pow_mul]; exact pow_mem hr c

lemma exP (B : Finset ℕ) {q : Ideal Zb → Prop} (hB : ∀ P : Ideal Zb, P.IsMaximal → Off B P → q P) :
    ∃ P, P.IsMaximal ∧ q P := by
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (B.sup id + 1)
  obtain ⟨P, hP, hpP⟩ := AutomorphyLiftingStatement.exists_over hp
  refine ⟨P, hP, hB P hP fun p' hp' hp'' hm => ?_⟩
  have hne : p ≠ p' := fun h => by
    have := Finset.le_sup (f := id) hp'; subst h; simp at this; omega
  have hc : Nat.Coprime p p' := (Nat.coprime_primes hp hp'').2 hne
  have e := Nat.gcd_eq_gcd_ab p p'
  rw [hc.gcd_eq_one, Nat.cast_one] at e
  have e' : (1 : Zb) = (p : Zb) * (Nat.gcdA p p' : Zb) + (p' : Zb) * (Nat.gcdB p p' : Zb) := by
    exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ P.add_mem (P.mul_mem_right _ hpP) (P.mul_mem_right _ hm)))

theorem fFrob : ResidueDegreeFrobeniusLaws := by
  intro k hk
  refine ⟨fun P hP => ?_, ae_part hk, fun q hq => ?_⟩
  · obtain ⟨e, r0⟩ := rdeg hk hP
    have := hP
    refine ⟨one_lt_residue_card_bot P hP, e, r0, WeilDeligneTheory.ex_frob k P, fun K hK hkK => ?_, fun s k' hm => ?_,
      fun q _ hq => ⟨fun f hf => LocalLiftingRing.B.eps_frob hP hq hf, fun g hg => LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP hq hg⟩⟩
    · obtain ⟨m, m0, eK⟩ := DworkFamily.G.BaseFieldRootsOfUnity.exists_residueCard_eq_pow₂ hkK P
      obtain ⟨eK', -⟩ := rdeg hK hP
      have hrK : resDeg K P = resDeg k P * m := by
        have : qN ⊥ P ^ resDeg K P = qN ⊥ P ^ (resDeg k P * m) := by
          rw [← eK', pow_mul, ← e]; exact eK
        exact Nat.pow_right_injective (one_lt_residue_card_bot P hP) this
      refine ⟨⟨m, hrK⟩, fun f f' hf hf' => ?_⟩
      rw [hrK, Nat.mul_div_cancel_left _ r0]
      exact frobenius_inv_mul_pow_mem_inertia hK hP eK hf hf'
    · have ht := toTr hm
      refine ⟨WeilDeligneTheory.smul_max hP s, ht.qq P, (trBot s).qq P, fun f hf => ht.frob.2 ?_, fun g => AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff⟩
      show CharactersWithLocalConditions.IsFrob k P (s⁻¹ * (s * f * s⁻¹) * s)
      rw [show s⁻¹ * (s * f * s⁻¹) * s = f by group]; exact hf
  · obtain ⟨B, hB⟩ := hq
    exact ⟨exP B hB, ⟨B, fun P hP o s => hB _ (WeilDeligneTheory.smul_max hP s) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o)⟩⟩

end RegularReciprocity.PowerSumMultiset
end
end
section
open DworkFamily.St
noncomputable section
namespace RegularReciprocity

theorem fFrob : ResidueDegreeFrobeniusLaws := PowerSumMultiset.fFrob

theorem fDense : FDense := fun _ _ _ _ _ hk hu hu' e _ hg =>
  AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) hk hu hu' e hg

theorem aMs : AMs :=
  ⟨fun s t hs ht h => PowerSumMultiset.psum s t hs ht h, fun s s' t ht h => PowerSumMultiset.cancel s s' t ht h,
    fun _ _ _ ι M s hs => PowerSumMultiset.cpt ι M s hs⟩

end RegularReciprocity

end
end
