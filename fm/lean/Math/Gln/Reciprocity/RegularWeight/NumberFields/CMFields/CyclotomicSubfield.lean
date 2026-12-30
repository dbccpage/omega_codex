import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.PrescribedNorm
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TraceDifference
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.AwayFromP
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.PlaneCubicPointCounts
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.OrdinaryFamily
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.BlockKroneckerRanks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.SortedMultisets
section

open scoped NumberField Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.CyclotomicSubfieldTransfer
open DeRhamReciprocity.F.CyclicCharacterIndex

lemma prime_in {K : Fld} (fd : FiniteDimensional ℚ K) {P : Ideal Zb} (hP : P.IsMaximal) :
    ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  have := hP
  have q := WeilDeligneTheory.F.q_mem (WeilDeligneTheory.ptP K fd P hP)
  have := fd
  have q2 : 1 < GaloisComparison.qq K P := WeilDeligneTheory.one_lt_residueCard₁₃ K P
  obtain ⟨p, hp, hpP⟩ := exists_prime_mem (P := P) (n := GaloisComparison.qq K P) (by omega) q
  exact ⟨p, Nat.prime_of_mem_primeFactors hp, hpP⟩

lemma lift_units (l : ℕ) [Fact l.Prime] (a : (ZMod l)ˣ) :
    ∃ u : ℤ_[l]ˣ, Units.map (PadicInt.toZMod (p := l)).toMonoidHom u = a := by
  have hloc : IsLocalHom (PadicInt.toZMod (p := l)) := ⟨fun x hx => by
    by_contra h
    have hm : x ∈ IsLocalRing.maximalIdeal ℤ_[l] := h
    rw [← PadicInt.ker_toZMod] at hm
    rw [RingHom.mem_ker.1 hm] at hx
    exact not_isUnit_zero hx⟩
  exact IsLocalRing.surjective_units_map_of_local_ringHom _ (ZMod.ringHom_surjective _) hloc a

theorem modCyclotomicCharacter_surjOn_Ine {l : ℕ} [Fact l.Prime] {P : Ideal Zb} (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P)
    (a : (ZMod l)ˣ) : ∃ g ∈ Ine P, modCyclotomicCharacter l g = a := by
  obtain ⟨u, hu⟩ := lift_units l a
  obtain ⟨g, hg, e⟩ := EllipticTateModule.ine.2.1 l P hP hlP u
  refine ⟨g, hg, ?_⟩
  rw [← hu, ← e]
  rfl

lemma psi_frob {l d : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (hlP : (l : Zb) ∉ P)
    {φ : G} (hφ : IsFrob F P φ) (h : ((Nat.card (𝓞 F ⧸ P.under (𝓞 F)) : ZMod l)) ^ d = 1) :
    modCyclotomicCharacterPow l d φ = 1 := by
  have e := modCyclotomicCharacter_frob (l := l) hP hlP hφ
  refine Units.ext ?_
  simp only [modCyclotomicCharacterPow, MonoidHom.coe_comp, Function.comp_apply, powMonoidHom_apply, Units.val_pow_eq_pow_val,
    Units.val_one]
  rw [e, h]

end DeRhamReciprocity.F.CyclotomicSubfieldTransfer

namespace DeRhamReciprocity.F
open DeRhamReciprocity.F.CyclicCharacterIndex DeRhamReciprocity.F.CyclotomicSubfieldTransfer

theorem exists_cyclotomic_subfield_of_degree : CyclicTotallyRealExtension₂ := by
  intro F L X q S hF hL hkp hq fX gX hS
  have fL : FiniteDimensional ℚ L := hL.1.fd
  have hFL : F ≤ L := hkp ▸ hL.1.le
  obtain ⟨l, hl, hbl, h2q, hSl, hs⟩ := SplitPrimeExistence.exists_l F L X q S hF fL fX hq hS
  have : Fact l.Prime := ⟨hl⟩
  have fF := hF.1
  have fc := fd_cyc (n := l) hl.pos
  have hqd : q ∣ l - 1 := dvd_trans (dvd_mul_left q 2) h2q
  set d := (l - 1) / q with hd
  have hqd' : q * d = l - 1 := Nat.mul_div_cancel' hqd
  obtain ⟨k, hk⟩ := h2q
  have hd2 : d = 2 * k := by
    rw [hd, hk, show 2 * q * k = q * (2 * k) by ring, Nat.mul_div_cancel_left _ hq.pos]
  have hev : Even d := ⟨k, by omega⟩
  have := hl.two_le
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, mul_zero] at hqd'; omega
    · exact h
  let K : Subgroup G := (modCyclotomicCharacterPow l d).ker ⊓ Gal F
  have hNK : Gal (F ⊔ cyc l) ≤ K := fun g hg =>
    ⟨psi_cyc ((mem_Gal_sup.1 hg).2), (mem_Gal_sup.1 hg).1⟩
  have hG : Gal (IntermediateField.fixedField K) = K := gal_fix hNK
  have hFLX : Gal (L ⊔ X) ≤ Gal F := Gal_anti (hFL.trans le_sup_left)
  obtain ⟨Pl, hPl, hlPl⟩ := exists_over hl
  have surj : ∀ u : (ZMod l)ˣ, ∃ g ∈ Gal (L ⊔ X), modCyclotomicCharacter l g = u := fun u => by
    obtain ⟨g, hg, e⟩ := modCyclotomicCharacter_surjOn_Ine hPl hlPl u
    exact ⟨g, hs Pl hPl hlPl (Ine_le_Dec Pl hg), e⟩
  have hinertiaTrivial : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P, modCyclotomicCharacterPow l d g = 1 := by
    intro P hP hlP g hg
    obtain ⟨p, hp, hpP⟩ := prime_in fF hP
    have hne : p ≠ l := fun e => hlP (e ▸ hpP)
    exact psi_cyc (unram_cyc hp hl hne P hP hpP hg)
  refine ⟨IntermediateField.fixedField K, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine tr_of_conj ?_ fun c hc => by
      rw [hG]; exact Subgroup.mem_inf.2 ⟨psi_conj hev hc, tr_conj hF hc⟩
    exact fd_le (K' := F ⊔ cyc l) (le_of_Gal (hNK.trans hG.symm.le))
  · refine ⟨le_of_Gal (by rw [hG]; exact inf_le_right), fun g hg h hh => ?_⟩
    rw [hG] at hh ⊢
    have hh' := Subgroup.mem_inf.1 hh
    refine Subgroup.mem_inf.2 ⟨?_, mul_mem (mul_mem hg hh'.2) (inv_mem hg)⟩
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 hh'.1, mul_one, mul_inv_cancel]
  · rw [hG]
    exact rel_index hqd' hd0 (Gal F) fun u => by
      obtain ⟨g, hg, e⟩ := surj u
      exact ⟨g, hFLX hg, e⟩
  · intro a ha b hb
    rw [hG]
    refine Subgroup.mem_inf.2 ⟨?_, mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)⟩
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm (modCyclotomicCharacterPow l d a),
      mul_inv_cancel, one_mul, mul_inv_cancel]
  · intro g hg
    obtain ⟨i, hi, e⟩ := surj (modCyclotomicCharacter l g)
    refine ⟨g * i⁻¹, ?_, ?_⟩
    · rw [hG]
      refine Subgroup.mem_inf.2 ⟨?_, mul_mem hg (inv_mem (hFLX hi))⟩
      rw [MonoidHom.mem_ker]
      simp [modCyclotomicCharacterPow, e]
    · have : (g * i⁻¹)⁻¹ * g = i := by group
      rw [this]
      exact Gal_anti le_sup_right hi
  · intro P hP g hg
    rw [hG]
    have hPm := hS P hP
    obtain ⟨hlP, hnq⟩ := hSl P hP
    have := CharactersWithLocalConditions.nf F
    have := hPm
    obtain ⟨φ, hφ⟩ := exists_frob F P
    obtain ⟨-, hdec⟩ := EllipticTateModule.ine.2.2.2 F (cyc l) P φ fF fc hPm hφ
    obtain ⟨m, i, h, hi, hh, rfl⟩ := hdec g hg
    refine Subgroup.mem_inf.2 ⟨?_, (Subgroup.mem_inf.1 hg).2⟩
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_pow, psi_frob hPm hlP hφ hnq,
      hinertiaTrivial P hPm hlP i (Subgroup.mem_inf.1 hi).1, psi_cyc hh]
    simp
  · intro P hP
    by_cases hlP : (l : Zb) ∈ P
    · left
      show AutomorphyLiftingStatement.loc (PolarisedDeformation.kp L) P ≤ Gal L
      rw [hkp]
      exact fun g hg => Gal_anti le_sup_left (hs P hP hlP (Subgroup.mem_inf.1 hg).1)
    · right
      intro g hg
      rw [hG]
      exact Subgroup.mem_inf.2 ⟨hinertiaTrivial P hP hlP g (Subgroup.mem_inf.1 hg).1, (Subgroup.mem_inf.1 hg).2⟩

end DeRhamReciprocity.F

end
end
section

namespace DeRhamReciprocity.F.WeightSeparationBound

theorem card_bind_of_card_eq_const (S : Multiset ℤ) (f : ℤ → Multiset ℤ) (e : ℕ) (h : ∀ x, (f x).card = e) :
    (S.bind f).card = S.card * e := by
  rw [Multiset.card_bind]
  simp [h]

theorem far_of (c x y : ℤ) (d : ℕ)
    (hnd : Multiset.Nodup (((Multiset.range (d + 1)).map fun v : ℕ => c + x + v) +
      (Multiset.range (d + 1)).map fun v : ℕ => c + y + v)) : (d : ℤ) < |y - x| := by
  have hdis := (Multiset.nodup_add.1 hnd).2.2
  by_contra hle
  push Not at hle
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonneg (by omega)] at hle
    have h1 : c + y ∈ (Multiset.range (d + 1)).map fun v : ℕ => c + x + v :=
      Multiset.mem_map.2 ⟨(y - x).toNat, Multiset.mem_range.2 (by omega), by omega⟩
    have h2 : c + y ∈ (Multiset.range (d + 1)).map fun v : ℕ => c + y + v :=
      Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 (by omega), by simp⟩
    exact Multiset.disjoint_left.1 hdis h1 h2
  · rw [abs_of_nonpos (by omega)] at hle
    have h1 : c + x ∈ (Multiset.range (d + 1)).map fun v : ℕ => c + x + v :=
      Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 (by omega), by simp⟩
    have h2 : c + x ∈ (Multiset.range (d + 1)).map fun v : ℕ => c + y + v :=
      Multiset.mem_map.2 ⟨(x - y).toNat, Multiset.mem_range.2 (by omega), by omega⟩
    exact Multiset.disjoint_left.1 hdis h1 h2

theorem pin (a b c : ℤ) (d : ℕ) (S : Multiset ℤ) (hd : (d : ℤ) + 1 = |b - a|)
    (hbox : ∀ x ∈ S, min a b ≤ x ∧ x ≤ max a b)
    (hnd : (S.bind fun x => (Multiset.range (d + 1)).map fun v : ℕ => c + x + v).Nodup)
    (hcard : (S.bind fun x => (Multiset.range (d + 1)).map fun v : ℕ => c + x + v).card = 2 * (d + 1)) :
    S = {a, b} := by
  have hc : S.card = 2 := by
    rw [card_bind_of_card_eq_const S _ (d + 1) (fun x => by simp)] at hcard
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) hcard
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 hc
  have hx := hbox x (by simp)
  have hy := hbox y (by simp)
  have hf : (d : ℤ) < |y - x| := by
    apply far_of c x y d
    rw [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind] at hnd
    exact hnd
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at hx hy
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ b - a)] at hd
    rcases le_total x y with hxy | hxy
    · rw [abs_of_nonneg (by omega)] at hf
      have : x = a := by omega
      have : y = b := by omega
      subst x y; rfl
    · rw [abs_of_nonpos (by omega)] at hf
      have : x = b := by omega
      have : y = a := by omega
      subst x y; exact Multiset.pair_comm _ _
  · rw [min_eq_right hab, max_eq_left hab] at hx hy
    rw [abs_of_nonpos (by omega : b - a ≤ 0)] at hd
    rcases le_total x y with hxy | hxy
    · rw [abs_of_nonneg (by omega)] at hf
      have : x = b := by omega
      have : y = a := by omega
      subst x y; exact Multiset.pair_comm _ _
    · rw [abs_of_nonpos (by omega)] at hf
      have : x = a := by omega
      have : y = b := by omega
      subst x y; rfl

end DeRhamReciprocity.F.WeightSeparationBound
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.TracelessMatricesKillingLine
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

variable {F : Type*} [Field F]

theorem mem_of_det_ne_zero_of_mem (S : Submodule F (Fin 2 → F)) {v w : Fin 2 → F} (hv : v ∈ S) (hw : w ∈ S)
    (hd : v 0 * w 1 - v 1 * w 0 ≠ 0) (z : Fin 2 → F) : z ∈ S := by
  have e : z = (v 0 * w 1 - v 1 * w 0)⁻¹ • ((z 0 * w 1 - z 1 * w 0) • v + (v 0 * z 1 - v 1 * z 0) • w) := by
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring
  rw [e]
  exact S.smul_mem _ (S.add_mem (S.smul_mem _ hv) (S.smul_mem _ hw))

theorem line_mem (S : Submodule F (Fin 2 → F)) {v u : Fin 2 → F} (hv : v ∈ S) (h0 : v ≠ 0)
    (hu : v 1 * u 0 - v 0 * u 1 = 0) : u ∈ S := by
  by_cases h : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      exact h0 (by ext i; fin_cases i <;> simp [h, h1])
    have e : u = (u 1 / v 1) • v := by
      ext i
      fin_cases i <;> simp
      · have hu0 : u 0 = 0 := by
          rw [h, zero_mul, sub_zero] at hu
          exact (mul_eq_zero.1 hu).resolve_left h1
        simp [hu0, h]
      · field_simp
    rw [e]
    exact S.smul_mem _ hv
  · have e : u = (u 0 / v 0) • v := by
      ext i
      fin_cases i <;> simp
      · field_simp
      · field_simp
        linear_combination -hu
    rw [e]
    exact S.smul_mem _ hv

theorem inv_mem (S : Submodule F (Fin 2 → F)) {v : Fin 2 → F} (hv : v ∈ S) (h0 : v ≠ 0) (hS : S ≠ ⊤)
    (A B : Matrix (Fin 2) (Fin 2) F) (hAB : A * B = 1) (hA : ∀ z ∈ S, A *ᵥ z ∈ S) {u : Fin 2 → F} (hu : u ∈ S) :
    B *ᵥ u ∈ S := by
  by_cases hd : v 0 * (B *ᵥ u) 1 - v 1 * (B *ᵥ u) 0 = 0
  · exact line_mem S hv h0 (by linear_combination -hd)
  · exfalso
    apply hS
    rw [eq_top_iff]
    intro z _
    have hz : z = A *ᵥ (B *ᵥ z) := by rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
    have hT : ∀ y, y ∈ Submodule.comap (Matrix.mulVecLin A) S := by
      refine mem_of_det_ne_zero_of_mem _ (v := v) (w := B *ᵥ u) (hA v hv) ?_ hd
      show A *ᵥ (B *ᵥ u) ∈ S
      rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
      exact hu
    rw [hz]
    exact hT (B *ᵥ z)

theorem ker_of (S : Submodule F (Fin 2 → F)) {v : Fin 2 → F} (hv : v ∈ S) (hS : S ≠ ⊤) :
    ∀ u ∈ S, v 1 * u 0 - v 0 * u 1 = 0 := by
  intro u hu
  by_contra hd
  apply hS
  rw [eq_top_iff]
  intro z _
  exact mem_of_det_ne_zero_of_mem S hv hu (fun h => hd (by linear_combination -h)) z

def tracelessKillingSubmodule (S : Submodule F (Fin 2 → F)) : Submodule F (Matrix (Fin 2) (Fin 2) F) where
  carrier := {X | X.trace = 0 ∧ (∀ z, X *ᵥ z ∈ S) ∧ ∀ z ∈ S, X *ᵥ z = 0}
  add_mem' := by
    rintro X Y ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨by rw [Matrix.trace_add, h1, k1, add_zero], fun z => ?_, fun z hz => ?_⟩
    · rw [Matrix.add_mulVec]
      exact S.add_mem (h2 z) (k2 z)
    · rw [Matrix.add_mulVec, h3 z hz, k3 z hz, add_zero]
  zero_mem' := ⟨Matrix.trace_zero _ _, fun z => by rw [Matrix.zero_mulVec]; exact S.zero_mem,
    fun z _ => Matrix.zero_mulVec z⟩
  smul_mem' := by
    rintro c X ⟨h1, h2, h3⟩
    refine ⟨by rw [Matrix.trace_smul, h1, smul_zero], fun z => ?_, fun z hz => ?_⟩
    · rw [Matrix.smul_mulVec]
      exact S.smul_mem c (h2 z)
    · rw [Matrix.smul_mulVec, h3 z hz, smul_zero]

theorem x0_mem (S : Submodule F (Fin 2 → F)) {v : Fin 2 → F} (hv : v ∈ S) (hS : S ≠ ⊤) :
    Matrix.vecMulVec v ![v 1, -v 0] ∈ tracelessKillingSubmodule S := by
  have e : ∀ z, Matrix.vecMulVec v ![v 1, -v 0] *ᵥ z = (v 1 * z 0 - v 0 * z 1) • v := by
    intro z
    ext i
    fin_cases i <;> simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Fin.sum_univ_two] <;> ring
  refine ⟨?_, fun z => ?_, fun z hz => ?_⟩
  · simp [Matrix.trace, Matrix.vecMulVec, Fin.sum_univ_two]
    ring
  · rw [e]
    exact S.smul_mem _ hv
  · rw [e, ker_of S hv hS z hz, zero_smul]

theorem stab (S : Submodule F (Fin 2 → F)) {v : Fin 2 → F} (hv : v ∈ S) (h0 : v ≠ 0) (hS : S ≠ ⊤)
    (A B : Matrix (Fin 2) (Fin 2) F) (hAB : A * B = 1) (hBA : B * A = 1) (hA : ∀ z ∈ S, A *ᵥ z ∈ S)
    (X : Matrix (Fin 2) (Fin 2) F) (hX : X ∈ tracelessKillingSubmodule S) : A * X * B ∈ tracelessKillingSubmodule S := by
  obtain ⟨h1, h2, h3⟩ := hX
  refine ⟨?_, fun z => ?_, fun z hz => ?_⟩
  · rw [Matrix.trace_mul_cycle, hBA, Matrix.one_mul, h1]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hA _ (h2 _)
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h3 _ (inv_mem S hv h0 hS A B hAB hA hz),
      Matrix.mulVec_zero]

theorem not_all (S : Submodule F (Fin 2 → F)) {v : Fin 2 → F} (hv : v ∈ S) (h0 : v ≠ 0)
    (hall : ∀ X : Matrix (Fin 2) (Fin 2) F, X.trace = 0 → X ∈ tracelessKillingSubmodule S) : False := by
  by_cases h1 : v 1 = 0
  · have h2 : v 0 ≠ 0 := by
      intro h2
      exact h0 (by ext i; fin_cases i <;> simp [h1, h2])
    have hm := (hall !![0, 0; 1, 0] (by simp [Matrix.trace, Fin.sum_univ_two])).2.2 v hv
    have := congrFun hm 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    exact h2 this
  · have hm := (hall !![0, 1; 0, 0] (by simp [Matrix.trace, Fin.sum_univ_two])).2.2 v hv
    have := congrFun hm 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    exact h1 this

theorem x0_ne (v : Fin 2 → F) (h0 : v ≠ 0) : Matrix.vecMulVec v ![v 1, -v 0] ≠ 0 := by
  intro h
  have a := congrFun (congrFun h 0) 1
  have b := congrFun (congrFun h 1) 0
  simp [Matrix.vecMulVec] at a b
  exact h0 (by ext i; fin_cases i <;> simp [a, b])

end DeRhamReciprocity.F.TracelessMatricesKillingLine

namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.TracelessMatricesKillingLine

theorem bigIrr_holds : BigIrr := by
  intro p _ K r hB V hV
  by_contra hne
  obtain ⟨hbot, htop⟩ : V ≠ ⊥ ∧ V ≠ ⊤ := by
    refine ⟨fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
  obtain ⟨v, hvV, hv0⟩ := (Submodule.ne_bot_iff V).1 hbot
  obtain ⟨-, N, hKN, -, hAd, -⟩ := hB
  rcases hAd (tracelessKillingSubmodule V) (fun X hX => hX.1) (fun g hg X hX => stab V hvV hv0 htop _ _ (Units.mul_inv _)
      (Units.inv_mul _) (fun z hz => hV g (IntermediateField.fixingSubgroup_antitone hKN hg) z hz) X hX)
    with h | h
  · have hm := x0_mem V hvV htop
    rw [h, Submodule.mem_bot] at hm
    exact x0_ne v hv0 hm
  · exact not_all V hvV hv0 h

end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.DeRhamWeightUniquenessBounds
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n : ℕ} [Fact p.Prime]

theorem dR_congr_of_eq_on_Ind {k : Fld} {P : Ideal Zb} {ρ : Rep n (Ol p)} {M M' : HodgeTateWeightFamily p} (d : PadicHodge.D.dR n p k P ρ M)
    (e : ∀ j, PadicHodge.Ind j P → M j = M' j) : PadicHodge.D.dR n p k P ρ M' :=
  ⟨d.1, fun j hj => e j hj ▸ d.2 j hj⟩

theorem deRham_weights_unique {k : Fld} {P : Ideal Zb} {ρ : Rep n (Ol p)} {M M' : HodgeTateWeightFamily p} (d : PadicHodge.D.dR n p k P ρ M)
    (d' : PadicHodge.D.dR n p k P ρ M') (j : Qb →+* Ql p) (hj : PadicHodge.Ind j P) : M j = M' j :=
  Multiset.ext.2 fun i => ((d.2 j hj).2 i).trans ((d'.2 j hj).2 i).symm

theorem box_of {a b x : ℤ} (h : (∃ y ∈ ({a, b} : Multiset ℤ), y ≤ x) ∧ ∃ y ∈ ({a, b} : Multiset ℤ), x ≤ y) :
    min a b ≤ x ∧ x ≤ max a b := by
  obtain ⟨⟨y, hy, h1⟩, ⟨z, hz, h2⟩⟩ := h
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy hz
  constructor
  · rcases hy with rfl | rfl
    · exact le_trans (min_le_left _ _) h1
    · exact le_trans (min_le_right _ _) h1
  · rcases hz with rfl | rfl
    · exact le_trans h2 (le_max_left _ _)
    · exact le_trans h2 (le_max_right _ _)

end DeRhamReciprocity.F.DeRhamWeightUniquenessBounds

namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.DeRhamWeightUniquenessBounds

theorem exactWeightsRankTwoAssembly_holds : ExactWeightsRankTwoAssembly := by
  intro hReg hBox hBI hFil hWt p _ ι M _ B₀ U U' a b Y E π πE hM hU hY hE hEp hs1 hs2 hnz hch P hP hpP
  have hsph : Sph π P := hY.sph P hP (fun h => hU P (Or.inl h) hpP)
  obtain ⟨hcr, M', hdR, hbx⟩ := hBox p 2 ι M (fun _ => {a, b}) Y π (by norm_num) hM hY.aut
    (hBI p M Y hY.big) P hP hpP hsph
  refine ⟨⟨M, le_rfl, hcr.1.1, hcr⟩, dR_congr_of_eq_on_Ind hdR fun j hj => ?_⟩
  have hab : a ≠ b := by
    have h := (Multiset.nodup_cons.1 (hY.aut.reg j).1).1
    intro e
    exact h (by simp [e])
  have h0 : 0 < |b - a| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hab))
  set d : ℕ := (|b - a| - 1).toNat with hdd
  have hd : (d : ℤ) + 1 = |b - a| := by
    rw [hdd, Int.toNat_of_nonneg (by omega)]
    ring
  have hdlt : (d : ℤ) < |b - a| := by omega
  obtain ⟨aθ, θ, χ, hθ⟩ := hch
  obtain ⟨D, N, k, eZ, eB, Z, B, Ψ, hk0, hk1, hN, hprd, hind, hrepB, haut, hsphB, polarization_condition, hspan, hgnr⟩ :=
    hFil p ι M B₀ U U' a b Y E π πE d aθ θ χ hM hU hdlt hY hE hs1 hs2 hnz hθ
  obtain ⟨ν, hν, hreg⟩ := hReg p N ι M _ B Ψ (by omega) hM haut hsphB polarization_condition hspan hgnr
  have hW := hWt p D N d M Y E aθ θ k eZ eB Z B P M' hk0 hk1 hprd hind hrepB hθ.pcr hEp hP hpP hdR
  have hνj : ν j = wtB aθ M' d j := deRham_weights_unique (hν P hP hpP).2 hW j hj
  have h1 : (wtB aθ M' d j).Nodup := hνj ▸ (hreg j).1
  have h2 : (wtB aθ M' d j).card = 2 * (d + 1) := hνj ▸ hN ▸ (hreg j).2
  exact WeightSeparationBound.pin a b (aθ j) d (M' j) hd (fun x hx => box_of (hbx j hj x hx)) h1 h2

theorem exactWeightsRankTwoBlock_of : BigAutomorphicHodgeTateRegular → CrystallineOverP₂ → TwistedSymPowerProductAutomorphic → HodgeTateWeightsTensorSymPower → ExactWeightsRankTwoBlock := fun hR hB hF hW => exactWeightsRankTwoAssembly_holds hR hB bigIrr_holds hF hW

end DeRhamReciprocity.F

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.RepresentativesOfTrivialExtension
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p : ℕ} [Fact p.Prime]

theorem map_univ_equiv {α β γ : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → γ) :
    (Finset.univ : Finset α).val.map (f ∘ e) = (Finset.univ : Finset β).val.map f := by
  rw [← Multiset.map_map, ← Finset.map_univ_equiv e]
  rfl

def eqv2 (d : ℕ) : (∀ t : Fin 2, Fin (![1, d] t + 1)) ≃ Fin 2 × Fin (d + 1) where
  toFun x := (x 0, x 1)
  invFun q t := match t with
    | 0 => q.1
    | 1 => q.2
  left_inv x := by funext t; fin_cases t <;> rfl
  right_inv _ := rfl

theorem range_map (d : ℕ) (g : ℕ → ℤ) :
    Multiset.map (fun v : Fin (d + 1) => g v.val) Finset.univ.val = (Multiset.range (d + 1)).map g := by
  rw [Fin.univ_val_map, List.ofFn_eq_map]
  show _ = Multiset.map g ↑(List.range (d + 1))
  rw [← List.map_coe_finRange_eq_range, Multiset.map_coe, List.map_map]
  rfl

theorem bind_two (f : Fin 2 → Multiset ℤ) : (Finset.univ : Finset (Fin 2)).val.bind f = f 0 + f 1 := by
  simp [Multiset.bind, Fin.univ_val_map, List.ofFn_succ]
  show Multiset.sum _ = _
  simp

theorem map_sprod {α β γ : Type} (s : Multiset α) (t : Multiset β) (f : α × β → γ) :
    (s ×ˢ t).map f = s.bind fun a => t.map fun b => f (a, b) := by
  show Multiset.map f (Multiset.bind s fun a => Multiset.map (Prod.mk a) t) = _
  rw [Multiset.map_bind]
  simp only [Multiset.map_map]
  rfl

theorem wt_eq (aθ : (Qb →+* Ql p) → ℤ) (a b : ℤ) (d : ℕ) (j : Qb →+* Ql p) :
    symPowerProductWeights₂ aθ ![fun _ => a, fun _ => 0] ![fun _ => b, fun _ => 1] ![1, d] j = wtB aθ (fun _ => {a, b}) d j := by
  unfold symPowerProductWeights₂ wtB
  rw [← map_univ_equiv (eqv2 d).symm, ← Finset.univ_product_univ, Finset.product_val, map_sprod, bind_two,
    Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind, ← range_map, ← range_map]
  congr 1 <;> congr 1 <;> funext v <;> simp [eqv2, Fin.sum_univ_two] <;> ring

theorem wt_nodup (aθ : (Qb →+* Ql p) → ℤ) (a b : ℤ) (d : ℕ) (hd : (d : ℤ) < |b - a|) (j : Qb →+* Ql p) :
    (wtB aθ (fun _ => {a, b}) d j).Nodup := by
  unfold wtB
  rw [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind, Multiset.nodup_add]
  refine ⟨(Multiset.nodup_range _).map fun x y h => by simpa using h,
    (Multiset.nodup_range _).map fun x y h => by simpa using h, ?_⟩
  rw [Multiset.disjoint_left]
  intro z hz hz'
  simp only [Multiset.mem_map, Multiset.mem_range] at hz hz'
  obtain ⟨v, hv, rfl⟩ := hz
  obtain ⟨v', hv', h⟩ := hz'
  rcases abs_cases (b - a) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega

theorem ind_one (ν : HodgeTateWeightFamily p) (j : Qb →+* Ql p) : inducedWeights (fun _ : Unit => (1 : G)) ν j = ν j := by
  simp only [inducedWeights, Finset.univ_unique, Finset.sum_singleton]
  rfl

omit [Fact p.Prime] in
theorem smul_p (g : G) {P : Ideal Zb} (h : (p : Zb) ∈ P) : (p : Zb) ∈ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p
  rw [this]
  exact h

theorem conjRep_one {m : ℕ} {A : Type} [CommRing A] (r : Rep m A) : cjR (1 : G) r = r := by
  funext g
  simp [cjR]

theorem galOver_self (M : Fld) : GalOver M M :=
  ⟨le_rfl, fun _ hg _ hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩

theorem rps_self_one (M : Fld) : IsCosetRepresentativeSystem M M (fun _ : Unit => (1 : G)) :=
  ⟨fun _ => one_mem _, fun g hg => ⟨(), by simpa using hg, fun _ _ => rfl⟩⟩

end DeRhamReciprocity.F.RepresentativesOfTrivialExtension
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem twistedSymPowerProductAutomorphic_holds (hC : FilCore) (hP : SymmetricPairingBlocksInduction) (hR : ProductAndInducedRepsExist) (hS : SymmetricPowerBlockAlgebra) (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) (hJ : JointDensityConjugation)
    (hT : JTa) : TwistedSymPowerProductAutomorphic := by
  intro p _ ι M _ B₀ U U' a b Y E π πE d aθ θ χ hFd hU hd hY hE sYE sEY hNZ hθ
  have fd : FiniteDimensional ℚ M := inferInstance
  let k : Fin 2 → ℕ := ![1, d]
  let Ys : Fin 2 → Rep 2 (Ol p) := ![Y, E]
  let σ : Unit → G := fun _ => (1 : G)
  let D := Fintype.card (∀ t, Fin (k t + 1))
  have hD : D = 2 * (d + 1) := by
    show Fintype.card _ = _
    rw [Fintype.card_pi]
    simp [Fin.prod_univ_two, k]
  let eZ : Fin D ≃ ∀ t, Fin (k t + 1) := (Fintype.equivFin _).symm
  let eB : Fin D ≃ Unit × Fin D := (Equiv.punitProd _).symm
  have hYrep : ∀ t, IsRep (Gal M) (Ys t) := Fin.forall_fin_two.2 ⟨hY.aut.att.1, hE.aut.att.1⟩
  have hθrep : IsRep (Gal M) (c1 θ) := hθ.aut.att.1
  have cosetRepresentatives := RepresentativesOfTrivialExtension.rps_self_one M
  have gal := RepresentativesOfTrivialExtension.galOver_self M
  obtain ⟨⟨Z, productStatement₂, hTotalCycleRep, B, hInd, hBrep⟩, -⟩ :=
    hR p 2 D D 1 M M Unit σ θ Ys k eZ eB (fun _ => 1) fd le_rfl fd cosetRepresentatives hθrep hYrep
  have hsep : ∀ (i i' : Unit) (t t' : Fin 2), (i, t) ≠ (i', t') →
      Sep M (cjR (σ i) (Ys t)) (cjR (σ i') (Ys t')) := by
    intro i i' t t' h
    obtain rfl : i = i' := Subsingleton.elim _ _
    have ht : t ≠ t' := fun e => h (e ▸ rfl)
    simp only [σ, RepresentativesOfTrivialExtension.conjRep_one]
    fin_cases t <;> fin_cases t' <;> first | exact absurd rfl ht | exact sYE | exact sEY
  have core : Core ι M M Unit σ 2 Ys ![π, πE] (fun _ => 1) ![fun _ => a, fun _ => 0] ![fun _ => b, fun _ => 1]
      θ χ d aθ :=
    { fdL := hFd
      fdM := hFd
      gal := gal
      gal' := ⟨inf_le_left, fun g hg x hx => PolarisedDeformation.mh1.conj_mem_gal_of_cm_kp hFd.1 hg hx⟩
      cosetRepresentatives := cosetRepresentatives
      cyc := fun g hg => ⟨1, BlockFamilyCore.PolynomialConjugateUniqueness.one_mem_cyclotomicTowerGal M, by simpa using hg⟩
      aut := Fin.forall_fin_two.2 ⟨hY.aut, hE.aut⟩
      big := Fin.forall_fin_two.2 ⟨hY.big, hE.big⟩
      sep := hsep
      autθ := hθ.aut
      pure := fun P hP hp => ⟨Fin.forall_fin_two.2 ⟨hY.pure P hP hp, hE.pure P hP hp⟩, hθ.pure P hP hp, by
        intro t t' h h'
        fin_cases t <;> fin_cases t' <;>
          first | rfl | exact (hNZ P hP hp h h').elim | exact (hNZ P hP hp h' h).elim⟩ }
  let μ : HodgeTateWeightFamily p := wtB aθ (fun _ => {a, b}) d
  have hμ : ∀ j, μ j = inducedWeights σ (symPowerProductWeights₂ aθ ![fun _ => a, fun _ => 0] ![fun _ => b, fun _ => 1] k) j ∧ (μ j).Nodup :=
    fun j => ⟨by rw [RepresentativesOfTrivialExtension.ind_one, RepresentativesOfTrivialExtension.wt_eq], RepresentativesOfTrivialExtension.wt_nodup aθ a b d hd j⟩
  have hSaturatedIdealPolarisation := (hP p 2 D D M M Unit σ Ys (fun _ => 1) θ d k eZ eB Z B 0 hFd hFd gal core.gal' cosetRepresentatives).1
    (Fin.forall_fin_two.2 ⟨hY.pol, hE.pol⟩) hθ.pol productStatement₂
  have hodd : ∃ t, ¬ 2 ∣ k t := ⟨0, by simp [k]⟩
  have hIrr := BlockFamilyCore.coIrr_holds hS p 2 D D M M Unit σ Ys θ k eZ eB Z B fd fd gal cosetRepresentatives core.cyc productStatement₂ hInd hBrep
    hTotalCycleRep hYrep hθrep hodd
    (JointDensityFamily.isJointlyZariskiDense_conjugates h0 h1 hJ cjL_holds fd σ Ys θ gal cosetRepresentatives (fun t => ⟨hYrep t, core.big t⟩) hθrep hsep)
  have hJT : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Unit → Multiset ℕ,
      HasJordanType M P B (∑ i, β i) ∧ ∀ i, HasJordanType M ((σ i)⁻¹ • P) Z (β i) := by
    intro P hP hp
    obtain ⟨β, hβ⟩ := (hT p).1 D M P Z fd hP hp (GaloisTranslatesOfPrimes.isRep_loc hTotalCycleRep)
    have hβ' : ∀ i : Unit, HasJordanType M ((σ i)⁻¹ • P) Z β := fun i => by simpa [σ] using hβ
    exact ⟨fun _ => β, (hT p).2.2.2.2.2.2 D D M M P Unit σ eB Z B (fun _ => β) fd fd gal hP hp cosetRepresentatives hInd hBrep
      hTotalCycleRep hβ', hβ'⟩
  obtain ⟨Ψ, haut, polarization_condition, hspan, -, -, hgnr, hsph⟩ := hC p 2 D D ι M M Unit σ Ys ![π, πE] (fun _ => 1)
    ![fun _ => a, fun _ => 0] ![fun _ => b, fun _ => 1] θ χ d aθ k eZ eB Z B B μ core productStatement₂ hInd hBrep hTotalCycleRep hSaturatedIdealPolarisation
    hodd hμ hBrep hIrr hJT
  have he : ((d : ℤ) + ∑ t, (k t : ℤ) * (fun _ => (1 : ℤ)) t) = AutomorphyLifting.E.hf D := by
    simp only [Fin.sum_univ_two, k, AutomorphyLifting.E.hf, hD]
    simp
    omega
  refine ⟨D, D, k, eZ, eB, Z, B, Ψ, rfl, rfl, hD, productStatement₂, hInd, hBrep, ?_, ?_, ?_, hspan, ?_⟩
  · rw [← he]; exact haut
  · intro P hP hpP
    refine hsph P hP fun g _ => ⟨inf_le_right, hθ.sph _ (GaloisTranslatesOfPrimes.smul_max g hP) (RepresentativesOfTrivialExtension.smul_p g hpP),
      Fin.forall_fin_two.2 ⟨hY.sph _ (GaloisTranslatesOfPrimes.smul_max g hP) fun hm => hU _ (Or.inl hm) (RepresentativesOfTrivialExtension.smul_p g hpP),
        hE.sph _ (GaloisTranslatesOfPrimes.smul_max g hP) fun hm => hU _ (Or.inr hm) (RepresentativesOfTrivialExtension.smul_p g hpP)⟩⟩
  · rw [← he]; exact polarization_condition
  · exact fun P hP hp => GenericityTrivialTensor.isPotentiallyGenericAt_of_isGenericAfterTensoring fd (hgnr P hP hp).2

end DeRhamReciprocity.F

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.PotentiallyCrystallineWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace SeparationUnderConjugation

theorem nonemptyEmb (p : ℕ) [Fact p.Prime] : Nonempty (Qb →+* Ql p) :=
  ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom⟩

theorem offEmpty (P : Ideal Zb) : Off ∅ P := fun q hq => by simp at hq

theorem block_of_change_primes {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {M : Fld} [NumberField M] {B₀ B₁ : Finset ℕ}
    {U : Set (Ideal Zb)} {w : ℤ} {a b : (Qb →+* Ql p) → ℤ} {Y : Rep 2 (Ol p)} {π : Cusp M (Fin 2)}
    (h : Blk ι M B₀ U w a b Y π) : Blk ι M B₁ U w a b Y π :=
  ⟨h.aut, h.big, h.pol, h.nz, h.sph, h.pure⟩

theorem dvEmpty (p : ℕ) (M : Fld) : IsSplitPlaceSetAwayFromEll p M ∅ :=
  ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩

theorem const_zero_ne_const_one {p : ℕ} [Fact p.Prime] (j₀ : Qb →+* Ql p) :
    (fun _ : Qb →+* Ql p => (0 : ℤ)) ≠ fun _ => 1 := fun h => by
  have := congrFun h j₀
  simp at this

theorem weightsAdmissible_zero_one {p : ℕ} [Fact p.Prime] (M : Fld) :
    AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun _ : Qb →+* Ql p => ({0, 1} : Multiset ℤ)) := by
  intro τ
  refine ⟨fun _ _ => rfl, fun _ _ _ => ?_⟩
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, sub_zero, sub_self]
  exact Multiset.cons_swap _ _ _

theorem sep_of_sep_conj {p : ℕ} [Fact p.Prime] {K : Fld} [FiniteDimensional ℚ K] {σ : G} {A A' : Rep 2 (Ol p)}
    (hσ : σ ∈ Gal K) (hA : IsRep (Gal K) A) (h : Sep K (cjR σ A) (cjR σ A')) : Sep K A A' := by
  have key : ∀ s : G, s ∈ Gal K → ∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K := fun s hs g =>
    ⟨fun hg => mul_mem (mul_mem (inv_mem hs) hg) hs, fun hg => by
      have := mul_mem (mul_mem hs hg) (inv_mem hs)
      rwa [show s * (s⁻¹ * g * s) * s⁻¹ = g by group] at this⟩
  have hc : ∀ X : Rep 2 (Ol p), cjR σ⁻¹ (cjR σ X) = X := fun X => by
    funext g
    simp only [cjR]
    congr 1
    group
  have hA1 := (DeRhamReciprocity.F.cjL_holds p 2 K σ A inferInstance (key σ hσ) hA).1
  have := (DeRhamReciprocity.F.cjL_holds p 2 K σ⁻¹ (cjR σ A) inferInstance (key _ (inv_mem hσ)) hA1).2.2
    (cjR σ A) rfl HEq.rfl (cjR σ A') h
  rwa [hc, hc] at this

theorem even_toNat_abs_sub_sub_one (x y : ℤ) (hs : x + y = 1) : Even (|y - x| - 1).toNat := by
  rcases abs_cases (y - x) with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]; exact ⟨(-x).toNat, by omega⟩
  · rw [h1]; exact ⟨(x - 1).toNat, by omega⟩

end SeparationUnderConjugation

open SeparationUnderConjugation in
theorem exactWeightsConstantAssembly_holds : ExactWeightsConstantAssembly := by
  intro hY hK hLZ hCx hBI hRX hCB hFC hCE hCh hDn p s _ ι L M _ _ I _ σ B₀ U an bn Y πY hFdL hMu hFdM hG1 hG2 hTwr hRps hspl hblk hUp hsep hsum hconst t
  obtain ⟨j₀⟩ := nonemptyEmb p
  obtain ⟨Yv, hAv, hMY⟩ := hK.1 L M hFdL inferInstance
  obtain ⟨L', _, _, σ', E, πn, πY', -, -, hFdM', -, hRps', -, -, hblk', hE, hsep'⟩ :=
    hY p s ι L M Yv I σ ∅ U (fun _ => 1) an bn Y πY ∅ (fun _ => 0) (fun _ => 1) hFdL hMu hFdM hG1 hG2 hTwr hRps
      (by simp) (fun P hP h => hspl P hP (h.resolve_left (fun hn => hn (offEmpty P))))
      (fun t => block_of_change_primes (hblk t)) hsep (dvEmpty p M) (fun P hP => absurd hP (by simp))
      (fun _ => Set.empty_disjoint _) (const_zero_ne_const_one j₀) (fun _ => by norm_num) (weightsAdmissible_zero_one M) hAv hMY
  obtain ⟨i₀, hi₀, -⟩ := hRps'.2 1 (one_mem _)
  have hσ : σ' i₀ ∈ Gal (M ⊔ L') := by
    have := inv_mem hi₀
    simpa using this
  have hs1 := hsep' i₀ i₀ (some t) none (by simp)
  have hs2 := hsep' i₀ i₀ none (some t) (by simp)
  have hSYE : Sep (M ⊔ L') (Y t) E := sep_of_sep_conj hσ (hblk' t).aut.att.1 hs1
  have hSEY : Sep (M ⊔ L') E (Y t) := sep_of_sep_conj hσ hE.aut.att.1 hs2
  have ha : an t = fun _ => an t j₀ := funext fun j => (hconst t j j₀).1
  have hb : bn t = fun _ => bn t j₀ := funext fun j => (hconst t j j₀).2
  have hYb : Blk ι (M ⊔ L') ∅ (U t) 1 (fun _ => an t j₀) (fun _ => bn t j₀) (Y t) (πY' t) := by
    have := hblk' t
    rwa [ha, hb] at this
  have hEpcr : IsPotCrystallineWithWeights (M ⊔ L') (fun _ => {0, 1}) E := hCE hRX hCB hFC p ι (M ⊔ L') ∅ E πn hFdM' hE
  have hNZ : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → InertiaImageInfinite (M ⊔ L') P (Y t) → InertiaImageInfinite (M ⊔ L') P E → False := by
    intro P hP hpP _ hnz
    have hU := ((hLZ p 2 ι (M ⊔ L') 1 _ E πn (by norm_num) hFdM' hE.aut (hBI p _ E hE.big) P hP hpP).1
      (by simp [AutomorphyLifting.E.hf]) (hE.sph P hP (by simp))).1
    obtain ⟨g, hg, hg1⟩ := hnz ⊥ inferInstance
    exact hg1 (hU g (Subgroup.mem_inf.mp hg).1)
  obtain ⟨aθ, θ, χ, hχ⟩ := hCh p ι (M ⊔ L') _ hFdM' (even_toNat_abs_sub_sub_one (an t j₀) (bn t j₀) (hsum t j₀))
  have hP' := hCx p ι (M ⊔ L') ∅ (U t) ∅ (an t j₀) (bn t j₀) (Y t) E (πY' t) πn hFdM'
    (fun P hP => hUp t P (by simpa using hP)) hYb hE hEpcr hSYE hSEY hNZ ⟨aθ, θ, χ, hχ⟩
  have hfin := hDn p 2 M (M ⊔ L') _ (Y t) le_sup_left inferInstance (hblk t).aut.att.1 hP'
  have hw : (fun j => ({an t j, bn t j} : Multiset ℤ)) = fun _ => {an t j₀, bn t j₀} := by
    funext j
    rw [(hconst t j j₀).1, (hconst t j j₀).2]
  rw [hw]
  exact hfin

end DeRhamReciprocity.F.PotentiallyCrystallineWeights
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.TrivialCharacterWeightsZeroOne
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p : ℕ} [Fact p.Prime]

def th1 : G → (Ol p)ˣ := fun _ => 1

theorem symMat_one {A : Type} [CommRing A] (x : Matrix (Fin 2) (Fin 2) A) : symMat 1 x = x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symMat, coeff_C, coeff_X]

def eZ1 : Fin 2 ≃ (Fin 1 → Fin 2) := (Equiv.funUnique (Fin 1) (Fin 2)).symm

def eB1 : Fin 2 ≃ Unit × Fin 2 := (Equiv.punitProd _).symm

theorem isProduct_trivialCharacter (M : Fld) (E : Rep 2 (Ol p)) :
    IsPrd (Gal M) (th1 (p := p)) (fun _ : Fin 1 => E) (fun _ => 1) eZ1 E := by
  intro g _ u v
  simp [th1, eZ1, symMat_one]

theorem ind_one (M : Fld) (E : Rep 2 (Ol p)) : IsInducedInBasis M M (fun _ : Unit => (1 : G)) eB1 E E := by
  intro g hg s t
  simp [hg, eB1]

theorem map_univ_eqv {α β γ : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → γ) :
    (Finset.univ : Finset α).val.map (f ∘ e) = (Finset.univ : Finset β).val.map f := by
  rw [← Multiset.map_map, ← Finset.map_univ_equiv e]
  rfl

theorem symmetricProductWeights_eq_zero_one (j : Qb →+* Ql p) :
    symPowerProductWeights₂ (fun _ => 0) (fun (_ : Fin 1) _ => 0) (fun _ _ => 1) (fun _ => 1) j = ({0, 1} : Multiset ℤ) := by
  unfold symPowerProductWeights₂
  rw [← map_univ_eqv eZ1]
  simp [eZ1, Fin.univ_val_map, List.ofFn_succ]
  rfl

theorem inducedWeights_unit_eq_zero_one (j : Qb →+* Ql p) :
    inducedWeights (fun _ : Unit => (1 : G)) (symPowerProductWeights₂ (fun _ => 0) (fun (_ : Fin 1) _ => 0) (fun _ _ => 1) (fun _ => 1)) j =
      ({0, 1} : Multiset ℤ) := by
  simp only [inducedWeights, Finset.univ_unique, Finset.sum_singleton]
  exact symmetricProductWeights_eq_zero_one _

theorem nodup01 : ({0, 1} : Multiset ℤ).Nodup := by decide

theorem eq_zero_one_of_nodup_card_two (S : Multiset ℤ) (hn : S.Nodup) (hc : S.card = 2) (hb : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1) :
    S = {0, 1} := by
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 hc
  have hx := hb x (by simp)
  have hy := hb y (by simp)
  have hxy : x ≠ y := by
    intro e
    subst e
    simp at hn
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
  · have : y = 1 := by omega
    subst this; rfl
  · have : y = 0 := by omega
    subst this; exact Multiset.pair_comm _ _

end DeRhamReciprocity.F.TrivialCharacterWeightsZeroOne
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.TrivialCharacterProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.TrivialCharacterWeightsZeroOne
variable {p : ℕ} [Fact p.Prime]

theorem rankOneRep_trivialCharacter : c1 (th1 (p := p)) = fun _ => 1 := by
  funext g
  apply Units.ext
  rw [TensorProductLifting.diagonalCharacters_val₂]
  simp [th1]

theorem isRep_trivialCharacter (H : Subgroup G) : IsRep H (c1 (th1 (p := p))) := by
  rw [rankOneRep_trivialCharacter]
  exact PolarisedDeformation.mt1.isRep_one H

theorem unramifiedAlmostEverywhere_trivialCharacter (M : Fld) : AutomorphyLifting.UnrAe M (c1 (th1 (p := p))) :=
  ⟨∅, fun P _ _ g _ => by rw [rankOneRep_trivialCharacter]⟩

theorem tracePolarised_trivialCharacter (M : Fld) : IsPolarisedOnTraces M 0 (c1 (th1 (p := p))) := by
  intro s _ _ g _
  rw [rankOneRep_trivialCharacter]
  simp [gen]

theorem isPotCrystallineWithWeights_th1 (M : Fld) (fd : FiniteDimensional ℚ M) : IsPotCrystallineWithWeights M (fun _ => {0}) (c1 (th1 (p := p))) := by
  intro P hP hp
  have h := TotallyRealModularity.OrdinaryLocalFamily.cris_c1 fd hP hp (isRep_trivialCharacter _) (fun _ _ => rfl)
  exact ⟨⟨M, le_rfl, h.1.1.1, h.1⟩, h.2⟩

end DeRhamReciprocity.F.TrivialCharacterProperties
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.PotentiallyCrystallineWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem hodgeTateWeightsZeroOne_holds (h0 : JointDensityDichotomy) (hCP : AlgebraicCharacterPure) : HodgeTateWeightsZeroOne := by
  intro hReg hBox hC p _ ι M _ B₀ E π hFd hE
  have fd : FiniteDimensional ℚ M := inferInstance
  let σ : Unit → G := fun _ => (1 : G)
  let Ys : Fin 1 → Rep 2 (Ol p) := fun _ => E
  let k : Fin 1 → ℕ := fun _ => 1
  have hMatrixUnit_operator_eq_sum_smul : IsRep (Gal M) E := hE.aut.att.1
  have hYrep : ∀ t, IsRep (Gal M) (Ys t) := fun _ => hMatrixUnit_operator_eq_sum_smul
  have hθrep := TrivialCharacterProperties.isRep_trivialCharacter (p := p) (Gal M)
  have cosetRepresentatives := RepresentativesOfTrivialExtension.rps_self_one M
  have gal := RepresentativesOfTrivialExtension.galOver_self M
  obtain ⟨hChW, hChA⟩ := hCP p ι M 0 (fun _ => 0) TrivialCharacterWeightsZeroOne.th1 hFd
  obtain ⟨χ, hχ⟩ := hChA hθrep (TrivialCharacterProperties.unramifiedAlmostEverywhere_trivialCharacter M) (TrivialCharacterProperties.isPotCrystallineWithWeights_th1 M fd) (TrivialCharacterProperties.tracePolarised_trivialCharacter M)
  have hsep : ∀ (i i' : Unit) (t t' : Fin 1), (i, t) ≠ (i', t') →
      Sep M (cjR (σ i) (Ys t)) (cjR (σ i') (Ys t')) := fun i i' t t' h => absurd (Subsingleton.elim _ _) h
  have core : Core ι M M Unit σ 1 Ys (fun _ => π) (fun _ => 1) (fun _ _ => 0) (fun _ _ => 1) TrivialCharacterWeightsZeroOne.th1 χ 0
      (fun _ => 0) :=
    { fdL := hFd
      fdM := hFd
      gal := gal
      gal' := ⟨inf_le_left, fun g hg x hx => PolarisedDeformation.mh1.conj_mem_gal_of_cm_kp hFd.1 hg hx⟩
      cosetRepresentatives := cosetRepresentatives
      cyc := fun g hg => ⟨1, BlockFamilyCore.PolynomialConjugateUniqueness.one_mem_cyclotomicTowerGal M, by simpa using hg⟩
      aut := fun _ => hE.aut
      big := fun _ => hE.big
      sep := hsep
      autθ := hχ
      pure := fun P hP hp => ⟨fun _ => hE.pure P hP hp, hChW χ hχ P hP hp, fun t t' _ _ => Subsingleton.elim t t'⟩ }
  have productStatement₂ := TrivialCharacterWeightsZeroOne.isProduct_trivialCharacter M E
  have hInd := TrivialCharacterWeightsZeroOne.ind_one M E
  have hSaturatedIdealPolarisation : IsSymmetricallyPolarised M (0 + ∑ t, (k t : ℤ) * (fun _ : Fin 1 => (1 : ℤ)) t) E := by simpa [k] using hE.pol
  have hodd : ∃ t, ¬ 2 ∣ k t := ⟨0, by simp [k]⟩
  have hμ : ∀ j, ({0, 1} : Multiset ℤ) = inducedWeights σ (symPowerProductWeights₂ (p := p) (fun _ => 0) (fun _ _ => 0) (fun _ _ => 1) k) j ∧
      ({0, 1} : Multiset ℤ).Nodup := fun j => ⟨(TrivialCharacterWeightsZeroOne.inducedWeights_unit_eq_zero_one j).symm, TrivialCharacterWeightsZeroOne.nodup01⟩
  have hIrr := BlockFamilyCore.coIrr_holds DeRhamReciprocity.F.symA_holds p 1 2 2 M M Unit σ Ys TrivialCharacterWeightsZeroOne.th1 k TrivialCharacterWeightsZeroOne.eZ1 TrivialCharacterWeightsZeroOne.eB1 E E
    fd fd gal cosetRepresentatives core.cyc productStatement₂ hInd hMatrixUnit_operator_eq_sum_smul hMatrixUnit_operator_eq_sum_smul hYrep hθrep hodd
    (JointDensityFamily.isJointlyZariskiDense_conjugates h0 JointDensityTwoBlocks.jointDensityByDimension_proof jointDensityConjugation_holds cjL_holds fd σ Ys TrivialCharacterWeightsZeroOne.th1 gal cosetRepresentatives
      (fun t => ⟨hYrep t, core.big t⟩) hθrep hsep)
  have hJT : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Unit → Multiset ℕ,
      HasJordanType M P E (∑ i, β i) ∧ ∀ i, HasJordanType M ((σ i)⁻¹ • P) E (β i) := by
    intro P hP hp
    obtain ⟨β, hβ⟩ := (jTa_holds p).1 2 M P E fd hP hp (GaloisTranslatesOfPrimes.isRep_loc hMatrixUnit_operator_eq_sum_smul)
    have hβ' : ∀ i : Unit, HasJordanType M ((σ i)⁻¹ • P) E β := fun i => by simpa [σ] using hβ
    exact ⟨fun _ => β, (jTa_holds p).2.2.2.2.2.2 2 2 M M P Unit σ TrivialCharacterWeightsZeroOne.eB1 E E (fun _ => β) fd fd gal hP hp cosetRepresentatives
      hInd hMatrixUnit_operator_eq_sum_smul hMatrixUnit_operator_eq_sum_smul hβ', hβ'⟩
  obtain ⟨-, -, -, hspan, -, -, hgnr, -⟩ := hC p 1 2 2 ι M M Unit σ Ys (fun _ => π) (fun _ => 1) (fun _ _ => 0)
    (fun _ _ => 1) TrivialCharacterWeightsZeroOne.th1 χ 0 (fun _ => 0) k TrivialCharacterWeightsZeroOne.eZ1 TrivialCharacterWeightsZeroOne.eB1 E E E (fun _ => {0, 1}) core productStatement₂ hInd hMatrixUnit_operator_eq_sum_smul
    hMatrixUnit_operator_eq_sum_smul hSaturatedIdealPolarisation hodd hμ hMatrixUnit_operator_eq_sum_smul hIrr hJT
  obtain ⟨ν, hν, hreg⟩ := hReg p 2 ι M (fun _ => {0, 1}) E π (by norm_num) hFd hE.aut
    (fun P hP _ => hE.sph P hP (Set.notMem_empty P)) hE.pol hspan
    (fun P hP hp => GenericityTrivialTensor.isPotentiallyGenericAt_of_isGenericAfterTensoring fd (hgnr P hP hp).2)
  intro P hP hpP
  have hsph : Sph π P := hE.sph P hP (Set.notMem_empty P)
  obtain ⟨hcr, M', hdR, hbx⟩ := hBox p 2 ι M (fun _ => {0, 1}) E π (by norm_num) hFd hE.aut
    (bigIrr_holds p M E hE.big) P hP hpP hsph
  refine ⟨⟨M, le_rfl, hcr.1.1, hcr⟩, DeRhamWeightUniquenessBounds.dR_congr_of_eq_on_Ind hdR fun j hj => ?_⟩
  have hνj : ν j = M' j := DeRhamWeightUniquenessBounds.deRham_weights_unique (hν P hP hpP).2 hdR j hj
  refine TrivialCharacterWeightsZeroOne.eq_zero_one_of_nodup_card_two (M' j) (hνj ▸ (hreg j).1) (hνj ▸ (hreg j).2) fun x hx => ?_
  have h := DeRhamWeightUniquenessBounds.box_of (a := 0) (b := 1) (hbx j hj x hx)
  simpa using h

end DeRhamReciprocity.F.PotentiallyCrystallineWeights

end
end
