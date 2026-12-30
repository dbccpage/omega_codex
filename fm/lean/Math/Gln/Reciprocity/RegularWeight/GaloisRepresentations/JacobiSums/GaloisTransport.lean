import Gln.Reciprocity.RegularWeight.GaloisRepresentations.JacobiSums.OddTraceStatements
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.PowerSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.RootsOfUnitySums
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums.JacobiSumGaloisTransport
open DworkFamily DworkFamily.M

lemma fin_set (P : Ideal Zb) [P.IsMaximal] {Q : ℕ} (hQ : 1 < Q) :
    {x : Zb ⧸ P | x ^ Q = x}.Finite := by
  refine (Set.Finite.insert (0 : Zb ⧸ P) (Polynomial.nthRoots (Q - 1) (1 : Zb ⧸ P)).toFinset.finite_toSet).subset ?_
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  by_cases h0 : x = 0
  · exact Or.inl h0
  · right
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_nthRoots (by omega)]
    refine mul_left_cancel₀ h0 ?_
    rw [← pow_succ', Nat.sub_add_cancel hQ.le, mul_one]
    exact hx

lemma mem_finiteSubfield_iff (P : Ideal Zb) [P.IsMaximal] {Q : ℕ} (hQ : 1 < Q) (x : Zb ⧸ P) : x ∈ fq P Q ↔ x ^ Q = x := by
  unfold fq
  rw [dif_pos (fin_set P hQ)]
  simp

lemma mem_finiteFieldUnits (P : Ideal Zb) [P.IsMaximal] {Q : ℕ} (hQ : 1 < Q) (x : Zb ⧸ P) :
    x ∈ residueFieldNonzeroElements P Q ↔ x ^ Q = x ∧ x ≠ 0 := by
  unfold residueFieldNonzeroElements
  rw [Finset.mem_filter, mem_finiteSubfield_iff P hQ]

lemma inv_pow_val {N : ℕ} [NeZero N] {w : Qb} (hw : w ^ N = 1) (v : ZMod N) : w⁻¹ ^ v.val = w ^ (-v).val := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne N)] at hw
    exact zero_ne_one hw
  have hd : N ∣ v.val + (-v).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
  obtain ⟨k, hk⟩ := hd
  have h2 : w ^ (v.val + (-v).val) = 1 := by rw [hk, pow_mul, hw, one_pow]
  rw [pow_add] at h2
  rw [inv_pow, eq_comm, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ hw0), mul_comm]
  exact h2

lemma chr_smul {N : ℕ} {P : Ideal Zb} [P.IsMaximal] {Q : ℕ} (g : G) (hN0 : 0 < N) (hNP : (N : Zb) ∉ P)
    (hQ : 1 < Q) (hd : N ∣ Q - 1) (hg : ∀ z : Qb, z ^ N = 1 → g z = z⁻¹) {x : Zb ⧸ P} (hx : x ^ Q = x)
    (h0 : x ≠ 0) (v : ZMod N) :
    chr N P Q x ^ (-v).val = chr N (g • P) Q (DworkFamily.Q.FermatFibreDeterminant.eq P g x) ^ v.val := by
  haveI : NeZero N := ⟨hN0.ne'⟩
  have hx1 : x ^ (Q - 1) = 1 := by
    refine mul_left_cancel₀ h0 ?_
    rw [← pow_succ', Nat.sub_add_cancel hQ.le, mul_one]
    exact hx
  have h1 : (x ^ ((Q - 1) / N)) ^ N = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hd, hx1]
  obtain ⟨z, hz, -, ht⟩ := DworkFamily.G.TeichmullerCharacterLift.exists_root_of_unity_eq_teichmuller P hN0 h1
  have hw : (algebraMap Zb Qb z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  unfold chr
  rw [← map_pow, DworkFamily.Q.FermatFibreDeterminant.tch_smul_equivariant g hN0 hNP h1, ht, hg _ hw, inv_pow_val hw]

theorem gal (N : ℕ) (P : Ideal Zb) (Q : ℕ) (g : G) (b : Fin N → ZMod N) (hs : Std N P Q)
    (hg : ∀ z : Qb, z ^ N = 1 → g z = z⁻¹) : TorusJacobiSum₃ N (g • P) Q b = TorusJacobiSum₃ N P Q (-b) := by
  obtain ⟨hP, hNP, hQ, hmod, -⟩ := hs
  haveI := hP
  haveI hP' : (g • P).IsMaximal := DworkFamily.Q.FermatFibreDeterminant.max_smul g
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hNP (by simp))
  have hd : N ∣ Q - 1 := (Nat.modEq_iff_dvd' hQ.le).1 hmod.symm
  let E : (Fin N → Zb ⧸ P) ≃ (Fin N → Zb ⧸ g • P) :=
    Equiv.piCongrRight fun _ => (DworkFamily.Q.FermatFibreDeterminant.eq P g).toEquiv
  have Ei : ∀ (y : Fin N → Zb ⧸ P) k, E y k = DworkFamily.Q.FermatFibreDeterminant.eq P g (y k) := fun _ _ => rfl
  unfold TorusJacobiSum₃
  symm
  refine Finset.sum_equiv E (fun y => ?_) (fun y hy => ?_)
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_finiteFieldUnits P hQ, mem_finiteFieldUnits (g • P) hQ, Ei]
    simp only [← map_pow, (DworkFamily.Q.FermatFibreDeterminant.eq P g).injective.eq_iff, ← map_sum, ne_eq,
      map_eq_zero_iff _ (DworkFamily.Q.FermatFibreDeterminant.eq P g).injective]
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_finiteFieldUnits P hQ] at hy
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Pi.neg_apply, Ei]
    exact chr_smul g hN0 hNP hQ hd hg (hy.1 k).1 (hy.1 k).2 (b k)

end DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums.JacobiSumGaloisTransport
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums.JacobiSumIntegrality
open DworkFamily DworkFamily.M

lemma tch_mem_range_algebraMap (m : ℕ) (P : Ideal Zb) (x : Zb ⧸ P) : tch m P x ∈ (algebraMap Zb Qb).range := by
  unfold tch
  split_ifs with h
  · exact ⟨h.choose, rfl⟩
  · exact zero_mem _

lemma chr_in (m : ℕ) (P : Ideal Zb) (Q : ℕ) (x : Zb ⧸ P) : chr m P Q x ∈ (algebraMap Zb Qb).range :=
  tch_mem_range_algebraMap m P _

lemma torusJacobiSum_mem_range_algebraMap (N : ℕ) (P : Ideal Zb) (Q : ℕ) (b : Fin N → ZMod N) : TorusJacobiSum₃ N P Q b ∈ (algebraMap Zb Qb).range := by
  unfold TorusJacobiSum₃
  exact Subring.sum_mem _ fun y _ => Subring.prod_mem _ fun k _ => Subring.pow_mem _ (chr_in N P Q _) _

lemma chr_one {N : ℕ} {P : Ideal Zb} [P.IsMaximal] {Q : ℕ} (hNP : (N : Zb) ∉ P) {c : Zb ⧸ P}
    (h : c ^ ((Q - 1) / N) = 1) : chr N P Q c = 1 := by
  have := DworkFamily.M.FiniteSubfieldCharSum.teichmuller_mk_eq P hNP (z := 1) (one_pow _)
  rw [map_one] at this
  unfold chr
  rw [h, this]
  simp

def hf (K : Type) [Field K] (M : ℕ) : Finset (Fin (M + 1) → K) :=
  (Fintype.piFinset (fun _ : Fin (M + 1) => DworkFamily.M.RootsOfUnityCharSum.RootsOfUnityFinset₂ K (M + 1))).filter (fun ξ => ∏ k, ξ k = 1)

lemma h_eq (P : Ideal Zb) [P.IsMaximal] (M : ℕ) :
    {ξ : Fin (M + 1) → Zb ⧸ P | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1} =
      ((@hf (Zb ⧸ P) (Ideal.Quotient.field P) M : Finset _) : Set (Fin (M + 1) → Zb ⧸ P)) := by
  letI := Ideal.Quotient.field P
  ext ξ
  simp [hf, Polynomial.mem_nthRootsFinset (Nat.succ_pos M)]

lemma card_h (P : Ideal Zb) [P.IsMaximal] (M : ℕ) (hNP : ((M + 1 : ℕ) : Zb) ∉ P) :
    Nat.card {ξ : Fin (M + 1) → Zb ⧸ P | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1} = (M + 1) ^ M := by
  letI := Ideal.Quotient.field P
  haveI := DworkFamily.G.TeichmullerCharacterLift.algClosed_k P
  have hN : ((M + 1 : ℕ) : Zb ⧸ P) ≠ 0 := by
    intro h
    apply hNP
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact h
  rw [h_eq P M, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact DworkFamily.M.RootsOfUnityCharSum.card_Hf hN

lemma inv_in {u : Qb} {M : ℕ} (hu : u ^ (M + 1) = 1) (h : u ∈ (algebraMap Zb Qb).range) :
    u⁻¹ ∈ (algebraMap Zb Qb).range := by
  rw [inv_eq_of_mul_eq_one_right (a := u) (b := u ^ M) (by rw [← pow_succ', hu])]
  exact Subring.pow_mem _ h _

lemma cnt_in (N n u : ℕ) (P : Ideal Zb) (Q : ℕ) (c τ : Zb ⧸ P) (hs : Std N P Q) :
    (N : Qb) ^ (N - 1) * ((Q : Qb) - 1) * cnt N n u P c τ Q ∈ (algebraMap Zb Qb).range := by
  obtain ⟨hP, hNP, hQ, -, -⟩ := hs
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hNP (by simp))
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  unfold cnt twistedPointCount
  rw [card_h P M hNP, h_eq P M, finsum_mem_coe_finset]
  have hQ1 : (Q : Qb) - 1 ≠ 0 := by
    have : (Q : Qb) - 1 = ((Q - 1 : ℕ) : Qb) := by
      rw [Nat.cast_sub hQ.le]
      simp
    rw [this]
    exact Nat.cast_ne_zero.2 (by omega)
  have hc : ((((M + 1) ^ M : ℕ)) : Qb) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.succ_ne_zero M))
  have e : ((M + 1 : ℕ) : Qb) ^ (M + 1 - 1) * ((Q : Qb) - 1) = (((M + 1) ^ M : ℕ) : Qb) * ((Q : Qb) - 1) := by
    push_cast
    simp
  rw [e, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hc hQ1), one_mul]
  refine Subring.sum_mem _ fun ξ hξ => Subring.mul_mem _ ?_ (natCast_mem _ _)
  have hm : ξ ∈ {ξ : Fin (M + 1) → Zb ⧸ P | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1} := by
    rw [h_eq P M]
    exact hξ
  have ht1 : ∀ i, tch (M + 1) P (ξ i) ^ (M + 1) = 1 := fun i => by
    obtain ⟨z, hz, -, ht⟩ := DworkFamily.G.TeichmullerCharacterLift.exists_root_of_unity_eq_teichmuller P (Nat.succ_pos M) (hm.1 i)
    rw [ht, ← map_pow, hz, map_one]
  refine inv_in (M := M) ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (tch_mem_range_algebraMap _ _ _) _)
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => by rw [← pow_mul, mul_comm, pow_mul, ht1 i, one_pow]

theorem int_all : SkInt := by
  intro N n u P Q _ hs
  refine ⟨fun c τ => ?_, fun b => ?_, fun c => ?_, fun c h => ?_⟩
  · obtain ⟨z, hz⟩ := cnt_in N n u P Q c τ hs
    exact ⟨z, hz.symm⟩
  · obtain ⟨z, hz⟩ := torusJacobiSum_mem_range_algebraMap N P Q b
    exact ⟨z, hz.symm⟩
  · obtain ⟨z, hz⟩ := chr_in N P Q c
    exact ⟨z, hz.symm⟩
  · obtain ⟨hP, hNP, -⟩ := hs
    haveI := hP
    exact chr_one hNP h

end DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums.JacobiSumIntegrality
end
end
section

namespace DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums

theorem skGal_holds : SkGal := fun N P Q g b hs hg => JacobiSumGaloisTransport.gal N P Q g b hs hg

theorem skInt_holds : SkInt := JacobiSumIntegrality.int_all

end DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums

end
