import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.SplitPlaces
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.NilpotentExpLog
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
section

open scoped Matrix Classical Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting NumberField
set_option linter.unusedSectionVars false

noncomputable section
namespace DeRhamReciprocity.F.AlgebraicCharacterPurity.CharacterWithPrescribedNorm
open WeilDeligneTheory WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {F E₀ : Fld}

theorem eps_cc {k : Fld} {v} {c : G} (h : IsConjAt k v c) : eps l c = -1 := by
  obtain ⟨φ, -, h⟩ := h
  have : ((cyclotomicCharacter Qb l c.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) = -1 := by
    refine (PadicInt.ext_of_toZModPow).1 fun m => ?_
    rw [cyclotomicCharacter.toZModPow, map_neg, map_one]
    symm
    refine modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_
    have hz : (t : Qb) ^ l ^ m = 1 := by simpa using congrArg Units.val ((mem_rootsOfUnity _ _).1 ht)
    have l0 : l ^ m ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
    have : NeZero (l ^ m) := ⟨l0⟩
    have n1 : ‖φ t‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hz, map_one]) l0
    obtain ⟨d, hd⟩ : l ^ m ∣ (-1 : ZMod (l ^ m)).val + 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by simp)
    refine mul_right_cancel₀ t.ne_zero ?_
    rw [← pow_succ, hd, pow_mul, hz, one_pow]
    refine φ.injective ?_
    show φ (c t * t) = φ 1
    rw [map_mul, h, Complex.conj_mul', n1]; simp
  simp [eps, this]

theorem cyclotomicUnit_eq_of_isConjAt {k k' : Fld} {v v'} {c c' : G} (h : IsConjAt k v c) (h' : IsConjAt k' v' c') :
    integralCyclotomicCharacter₂ l c = integralCyclotomicCharacter₂ l c' := by
  have : ((integralCyclotomicCharacter₂ l c : Ol l) : Ql l) = ((integralCyclotomicCharacter₂ l c' : Ol l) : Ql l) := by
    rw [coe_integralCyclotomicCharacter, coe_integralCyclotomicCharacter, eps_cc h, eps_cc h']
  exact Units.ext (Subtype.ext this)

theorem exists_crystalline_character_conj_norm (h : CMCharacterExistence) (hX : T.Trans l) (hL : T.HodgeTateDeRhamProperties l) (hF : TR F) (hE : ImaginaryQuadratic E₀) {I : Type} [Finite I]
    (P : I → Ideal Zb) (ψ : I → G → (Ol l)ˣ) (e : ℤ)
    (hm : ∀ i, (P i).IsMaximal ∧ SplitAt (P i) F E₀) (hd : ∀ i i', Same F (P i) (P i') → i = i')
    (hl : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ i, Same F (P i) Q)
    (hψ : ∀ i, IsRep (AutomorphyLiftingStatement.loc (F ⊔ E₀) (P i)) (r1 (ψ i)) ∧
      ((l : Zb) ∈ P i → cris 1 l (F ⊔ E₀) (P i) (r1 (ψ i)))) :
    ∃ θ : G → (Ol l)ˣ, IsRep (Gal (F ⊔ E₀)) (r1 θ) ∧
      (∀ s ∈ Gal F, s ∉ Gal E₀ → ∀ g ∈ Gal (F ⊔ E₀),
        eps l g ^ e * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1) ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → cris 1 l (F ⊔ E₀) Q (r1 θ)) ∧
      ∀ i, ∀ g ∈ LocalInertiaGroup (F ⊔ E₀) (P i), θ g = ψ i g := by
  have fd := fd_sup hF.1 hE.fd
  obtain ⟨s, s1, s2⟩ := exists_cc hF hE
  let t : Bool → G := fun b => _root_.cond b s 1
  have t1 : ∀ b, t b ∈ Gal F := fun b => by cases b; exacts [one_mem _, s1]
  let P' : I × Bool → Ideal Zb := fun x => t x.2 • P x.1
  let ψ' : I × Bool → G → (Ol l)ˣ := fun x g =>
    _root_.cond x.2 (integralCyclotomicCharacter₂ l g ^ (-e) * (ψ x.1 (s⁻¹ * g * s))⁻¹) (ψ x.1 g)
  have key : ∀ x y, ∀ g ∈ Gal F, P' y = g • P' x →
      x.1 = y.1 ∧ (t y.2)⁻¹ * g * t x.2 ∈ AutomorphyLiftingStatement.loc (F ⊔ E₀) (P x.1) := fun x y g hg e => by
    have m := mul_mem (mul_mem (inv_mem (t1 y.2)) hg) (t1 x.2)
    have e' : P y.1 = ((t y.2)⁻¹ * g * t x.2) • P x.1 := by
      rw [mul_smul, mul_smul, eq_inv_smul_iff]; exact e
    have i := hd _ _ ⟨_, m, e'⟩
    have d : _ ∈ Dec (P x.1) := e'.symm.trans (by rw [i])
    exact ⟨i, d, mem_Gal_sup.2 ⟨m, (hm _).2 ⟨d, m⟩⟩⟩
  have all : ∀ i, ∀ g ∈ Gal F, ∃ b, Same (F ⊔ E₀) (P' (i, b)) (g • P i) := fun i g hg => by
    by_cases c : g ∈ Gal E₀
    · exact ⟨false, g, mem_Gal_sup.2 ⟨hg, c⟩, by simp [P', t]⟩
    · exact ⟨true, g * s⁻¹, mem_Gal_sup.2 ⟨mul_mem hg (inv_mem s1), by
        simpa using inv_mul_mem_gal_of_imaginaryQuadratic hE (mt inv_mem_iff.1 c) (mt inv_mem_iff.1 s2)⟩, by simp [P', t, mul_smul]⟩
  have cov : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ x, Same (F ⊔ E₀) (P' x) Q := fun Q a b => by
    obtain ⟨i, g, hg, rfl⟩ := hl Q a b
    exact (all i g hg).elim fun b hb => ⟨_, hb⟩
  have rp : ∀ x, TensorProductLifting.IsCh (AutomorphyLiftingStatement.loc (F ⊔ E₀) (P' x)) (ψ' x) := fun ⟨i, b⟩ => by
    cases b
    · simpa [P', t, ψ'] using isRep_rankOne_iff_isWeilCharacter.1 (hψ i).1
    · exact isWeilCharacter_mul (isWeilCharacter_zpow isWeilCharacter_integralCyclotomicCharacter _) (isWeilCharacter_inv (isWeilCharacter_conj (isRep_rankOne_iff_isWeilCharacter.1 (hψ i).1) s
        (fun g hg => ⟨mem_Dec_smul.1 hg.1, conj_mem_gal_sup_imaginaryQuadratic hE s1 hg.2⟩) fun _ _ => rfl))
  have cr : ∀ x, (l : Zb) ∈ P' x → cris 1 l (F ⊔ E₀) (P' x) (r1 (ψ' x)) := fun ⟨i, b⟩ hb => by
    have := (hψ i).2 (Same.nat (Same.symm ⟨_, t1 b, rfl⟩) hb)
    cases b
    · simpa [P', t, ψ'] using this
    · exact cris_tw hX hL (cris_inv hX hL (cris_conj hX hL this s fd (fun g hg => conj_mem_gal_sup_imaginaryQuadratic hE s1 hg.2)
        fun _ _ => rfl)) _
  obtain ⟨θ, a1, a2, a3⟩ := h l F (F ⊔ E₀) (I × Bool) P' (fun g => integralCyclotomicCharacter₂ l g ^ (-e)) ψ' hF le_sup_left
    (rel_two hF hE) (by have := (isCMField_sup_of_totallyReal_imaginaryQuadratic hF hE).2; have := nf (F ⊔ E₀); infer_instance)
    (fun x => max_smul (hm _).1 _) (fun ⟨i, b⟩ ⟨i', b'⟩ ⟨g, hg, e⟩ => by
      obtain ⟨rfl, c⟩ := key _ _ g (Gal_sup_le_left hg) e
      have c := Gal_sup_le_right c.2
      have hg := Gal_sup_le_right hg
      cases b <;> cases b' <;> simp [t, mul_mem_cancel_left hg, mul_mem_cancel_right hg, s2] at c ⊢) cov
    (fun x g hg => by
      obtain ⟨b, hb⟩ := all x.1 _ (mul_mem hg (t1 x.2))
      exact ⟨_, by simpa only [mul_smul] using hb⟩)
    (isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_zpow isWeilCharacter_integralCyclotomicCharacter _)) (fun x => isRep_rankOne_iff_isWeilCharacter.2 (rp x)) (fun ⟨i, b⟩ ⟨i', b'⟩ g hg hg' e x hx => by
      obtain ⟨rfl, c⟩ := key _ _ g hg e
      have hg' : g ∉ Gal E₀ := fun c => hg' (mem_Gal_sup.2 ⟨hg, c⟩)
      have c' := Gal_sup_le_right c.2
      have x1 : (t b)⁻¹ * x * t b ∈ AutomorphyLiftingStatement.loc (F ⊔ E₀) (P i) :=
        ⟨mem_Dec_smul.1 (Ine_le_Dec _ hx.1), conj_mem_gal_sup_imaginaryQuadratic hE (t1 b) hx.2⟩
      have k := hom_conj (isRep_rankOne_iff_isWeilCharacter.1 (hψ i).1).1 (inv_mem c) x1
      cases b <;> cases b'
      · simp [t, hg'] at c'
      · simp only [t, cond_true, cond_false, ψ'] at k ⊢
        rw [show s⁻¹ * (g * x * g⁻¹) * s = (s⁻¹ * g * 1)⁻¹⁻¹ * (1⁻¹ * x * 1) * (s⁻¹ * g * 1)⁻¹ by group, k]
        simp [mul_comm (ψ i x)]
      · simp only [t, cond_true, cond_false, ψ'] at k ⊢
        rw [← k, show g * x * g⁻¹ = (1⁻¹ * g * s)⁻¹⁻¹ * (s⁻¹ * x * s) * (1⁻¹ * g * s)⁻¹ by group]
        simp
      · exact absurd (by simpa [t, mul_assoc] using hE.conj s⁻¹ c') hg')
    (fun x hx j hj => hL.cris_dR _ _ _ ((cr x hx).2 j hj))
    (fun x g hg => by
      have m := mul_mem (mul_mem (inv_mem (t1 x.2)) hg.2) (t1 x.2)
      have := hE.conj (t x.2)⁻¹ ((hm x.1).2 ⟨mem_Dec_smul.1 (Ine_le_Dec _ hg.1), m⟩)
      exact mem_Gal_sup.2 ⟨hg.2, by simpa [mul_assoc] using this⟩)
    (fun v v' c c' a b => by rw [cyclotomicUnit_eq_of_isConjAt a b])
  refine ⟨θ, a1, fun s hs hs' g hg => ?_, fun Q a b => ?_, fun i g hg => a3 (i, false) g (by simpa [P', t])⟩
  · have := congrArg (fun x => (uq l x : Ql l)) (a2 s hs (fun c => hs' (Gal_sup_le_right c)) g hg)
    simp only [map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, coe_integralUnit_inclusion, coe_integralCyclotomicCharacter] at this
    rw [this, ← zpow_add₀ (eps_ne g)]; simp
  · obtain ⟨x, g, hg, rfl⟩ := cov Q a b
    have c := isRep_rankOne_iff_isWeilCharacter.1 a1
    exact cris_conj hX hL (crystalline_of_eq_on_inertia hX hL (cr x (Same.nat (Same.symm ⟨g, hg, rfl⟩) b))
      ⟨fun a ha b hb => c.1 a ha.2 b hb.2, c.2.mono fun _ h => h.2⟩ (a3 x)) g fd
      (fun y hy => mul_mem (mul_mem (inv_mem hg) hy.2) hg) fun y hy => (hom_conj c.1 hg hy.2).symm

end DeRhamReciprocity.F.AlgebraicCharacterPurity.CharacterWithPrescribedNorm
end
end
section

open scoped Matrix Classical Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting
set_option linter.unusedSectionVars false

noncomputable section
namespace DeRhamReciprocity.F.AlgebraicCharacterPurity.DeRhamCharacterTwist
open WeilDeligneTheory WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {k k' : Fld} {P : Ideal Zb}
variable (hX : T.Trans l) (hL : T.HodgeTateDeRhamProperties l)
include hX hL

theorem deRham_character_conj₂ {a a' : G → (Ol l)ˣ} {w : (Qb →+* Ql l) → ℤ} (h : PadicHodge.deRhamWithHodgeTateWeights 1 l k P (r1 a) fun j => {w j})
    (s : G) (hk : FiniteDimensional ℚ k') (hs : ∀ g ∈ AutomorphyLiftingStatement.loc k' (s • P), s⁻¹ * g * s ∈ Gal k)
    (e : ∀ g ∈ AutomorphyLiftingStatement.loc k' (s • P), a' g = a (s⁻¹ * g * s)) :
    PadicHodge.deRhamWithHodgeTateWeights 1 l k' (s • P) (r1 a') fun j => {w (j.comp (s : Qb →+* Qb))} := by
  have hs' : ∀ g ∈ AutomorphyLiftingStatement.loc k' (s • P), s⁻¹ * g * s ∈ AutomorphyLiftingStatement.loc k P := fun g hg =>
    ⟨mem_Dec_smul.1 hg.1, hs g hg⟩
  refine ⟨⟨hk, max_smul h.1.2.1 s, Same.nat (k := ⊥) ⟨s, Gal_bot s, rfl⟩ h.1.2.2.1,
    isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_conj (isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2) s hs' e)⟩, fun j hj => ?_⟩
  let j' : Qb →+* Ql l := j.comp (s : Qb →+* Qb)
  have hj' : Ind j' P := fun x => by
    rw [← Ideal.smul_mem_pointwise_smul_iff (a := s), hj]; rfl
  have r := S.res_conj (j := j) (j' := j') (g := s) fun _ => rfl
  have R := hL.res 1 (localGaloisComap j' k P) (localGaloisComap j k' (s • P)) (localPullbackRep j' (r1 a)) (localPullbackRep j (r1 a')) 1 1 (hX.op _ j k' hj hk).1 (fun g hg => by
      simp only [inv_one, one_mul, mul_one, localGaloisComap, Subgroup.mem_comap, r]; exact hs' _ hg) fun g hg => by
    ext x y
    simp only [inv_one, one_mul, mul_one, pullback_rankOne_val, r, e _ hg]
  have d := h.2 j' hj'
  refine ⟨R.2.2.1 d.1, ((R.2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ d.1)).2 1 _).1 ?_⟩
  rw [mul_one]; exact d.2

theorem dR_epsO_zpow_mul_inv {a : G → (Ol l)ˣ} {M : (Qb →+* Ql l) → ℤ} (h : PadicHodge.deRhamWithHodgeTateWeights 1 l k P (r1 a) fun j => {M j}) (e : ℤ) :
    PadicHodge.deRhamWithHodgeTateWeights 1 l k P (r1 fun g => integralCyclotomicCharacter₂ l g ^ (-e) * (a g)⁻¹) fun j => {e - M j} := by
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_mul (isWeilCharacter_zpow isWeilCharacter_integralCyclotomicCharacter _) (isWeilCharacter_inv (isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2)))⟩,
    fun j hj => ?_⟩
  have d := h.2 j hj
  have D := hL.dual 1 (localGaloisComap j k P) (localPullbackRep j (r1 a)) (localPullbackRep j (r1 fun g => (a g)⁻¹)) fun g _ => by
    rw [WeilDeligneTheory.A.pullback_diagonal_eq_diagonal, WeilDeligneTheory.A.pullback_diagonal_eq_diagonal]
    ext x y
    simp [dgL, Subsingleton.elim x y]
  have d1 := D.2.1 d.1
  have t1 := (D.2.2 (hL.hodgeTateOfDeRham _ _ _ d.1)).2 1 _ d.2
  have tw : ∀ g ∈ localGaloisComap j k P, (localPullbackRep j (r1 fun g => integralCyclotomicCharacter₂ l g ^ (-e) * (a g)⁻¹) g).val =
      ((epsL g ^ (-e) : (Qp l)ˣ) : Qp l) • (localPullbackRep j (r1 fun g => (a g)⁻¹) g).val := fun g _ => by
    ext x y
    simp [pullback_rankOne_val, coe_integralUnit_inclusion, coe_integralCyclotomicCharacter, hX.eps]
  have T := hL.twist 1 _ _ _ (-e) tw
  refine ⟨T.2.2.1 d1, ?_⟩
  have := PadicHodge.hasHT_of_epsL_zpow_twist hL (-e) tw t1
  simpa [sub_eq_add_neg, add_comm] using this

theorem dR_of_eqOn_II {a b : G → (Ol l)ˣ} {M : (Qb →+* Ql l) → Multiset ℤ} (h : PadicHodge.deRhamWithHodgeTateWeights 1 l k P (r1 b) M)
    (ha : TensorProductLifting.IsCh (AutomorphyLiftingStatement.loc k P) a) (e : ∀ g ∈ LocalInertiaGroup k P, a g = b g) : PadicHodge.deRhamWithHodgeTateWeights 1 l k P (r1 a) M := by
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, isRep_rankOne_iff_isWeilCharacter.2 ha⟩, fun j hj => ?_⟩
  have ra := (hX.rep 1 P j k _ hj h.1.1).1 (isRep_rankOne_iff_isWeilCharacter.2 ha)
  have rb := (hX.rep 1 P j k _ hj h.1.1).1 h.1.2.2.2
  have dj := h.2 j hj
  rw [PadicHodge.pullback_diagonal] at ra rb dj ⊢
  have u := PadicHodge.unr_tw hL ra rb fun g hg dg => by
    show Units.map _ _ = Units.map _ _
    rw [e _ ⟨(hX.ine P j g hj).2 dg, hg.2⟩]
  exact ⟨u.2.1 dj.1, (u.2.2 (hL.hodgeTateOfDeRham _ _ _ dj.1)).2 _ _ dj.2⟩

theorem cris_up {a : G → (Ol l)ˣ} (h : PadicHodge.cris 1 l k P (r1 a)) (le : k ≤ k') (hk : FiniteDimensional ℚ k') :
    PadicHodge.cris 1 l k' P (r1 a) := by
  have := cris_conj hX hL (a' := a) h 1 hk (fun g hg => by simpa using Gal_anti le hg.2) fun g _ => by simp
  simpa using this

end DeRhamReciprocity.F.AlgebraicCharacterPurity.DeRhamCharacterTwist
end
end
section

open scoped Matrix
open IsNilpotent hiding pow_succ

noncomputable section
namespace DeRhamReciprocity.F.ExponentialCharpolyNorm

variable {E : Type} [Field E] [CharZero E] {n : ℕ}

theorem exp_smul_mul {N : Matrix (Fin n) (Fin n) E} (hN : IsNilpotent N) (x y : E) :
    exp (x • N) * exp (y • N) = exp ((x + y) • N) := by
  rw [add_smul, exp_add_of_commute ((Commute.refl N).smul_left x |>.smul_right y) (hN.smul x) (hN.smul y)]

theorem charpoly_exp {R N : Matrix (Fin n) (Fin n) E} (hN : IsNilpotent N) {c : E} (hc : c ≠ 1)
    (c0 : c ≠ 0) (rel : R * N = c • (N * R)) (s : E) :
    (R * exp (s • N)).charpoly = R.charpoly := by
  have d0 : (1 - c⁻¹) ≠ 0 := by
    intro h; apply hc
    have : c⁻¹ = 1 := by linear_combination -h
    simpa using congrArg (·⁻¹) this
  set u : E := s / (1 - c⁻¹) with hu
  let U : (Matrix (Fin n) (Fin n) E)ˣ :=
    ⟨exp (u • N), exp ((-u) • N), by rw [exp_smul_mul hN, add_neg_cancel, zero_smul, exp_zero],
      by rw [exp_smul_mul hN, neg_add_cancel, zero_smul, exp_zero]⟩
  have semi : R * ((c⁻¹ * u) • N) = (u • N) * R := by
    rw [mul_smul_comm, rel, smul_smul, smul_mul_assoc]
    congr 1; field_simp
  have e1 : R * exp ((c⁻¹ * u) • N) = exp (u • N) * R := WeilDeligneTheory.exp_semi semi (hN.smul _) (hN.smul _)
  have sc : c⁻¹ * u + s + -u = 0 := by
    rw [hu]; field_simp; ring
  have key : (U : Matrix (Fin n) (Fin n) E) * (R * exp (s • N)) * ((U⁻¹ : (Matrix (Fin n) (Fin n) E)ˣ) :
      Matrix (Fin n) (Fin n) E) = R := by
    change exp (u • N) * (R * exp (s • N)) * exp ((-u) • N) = R
    rw [← mul_assoc, ← e1, mul_assoc, mul_assoc, exp_smul_mul hN, exp_smul_mul hN, ← add_assoc, sc,
      zero_smul, exp_zero, mul_one]
  have := Matrix.charpoly_units_conj U (R * exp (s • N))
  rw [← Matrix.coe_units_inv, key] at this
  exact this.symm

omit [CharZero E] in
theorem root_pow [IsAlgClosed E] {A B : Matrix (Fin n) (Fin n) E} {a b : ℕ} (hb : 0 < b) (h : A ^ a = B ^ b)
    {α : E} (hα : A.charpoly.IsRoot α) : ∃ β, B.charpoly.IsRoot β ∧ α ^ a = β ^ b := by
  have h1 : α ^ a ∈ spectrum E (A ^ a) :=
    spectrum.pow_image_subset A a ⟨α, Matrix.mem_spectrum_iff_isRoot_charpoly.2 hα, rfl⟩
  rw [h, spectrum.map_pow_of_pos B hb] at h1
  obtain ⟨β, hβ, e⟩ := h1
  exact ⟨β, Matrix.mem_spectrum_iff_isRoot_charpoly.1 hβ, e.symm⟩

theorem rpow_eq (qM : ℕ) (g : ℕ) (e : ℤ) (m : ℕ) :
    (((qM ^ g : ℕ) : ℝ) ^ (e : ℝ)) ^ m = (qM : ℝ) ^ ((g : ℤ) * e * m) := by
  rw [Real.rpow_intCast, ← zpow_natCast, ← zpow_mul, Nat.cast_pow, ← zpow_natCast (qM : ℝ) g, ← zpow_mul, mul_assoc]

theorem norm_transfer {F : Type} [NormedField F] {α β : F} {n f0 f qM Q0 QK : ℕ} (hn : 0 < n) (hf0 : 0 < f0)
    (h : α ^ (n * f0) = β ^ (n * f)) {e : ℤ} (hβ : ‖β‖ ^ 2 = (Q0 : ℝ) ^ (e : ℝ)) (h0 : Q0 = qM ^ f0)
    (hK : QK = qM ^ f) : ‖α‖ ^ 2 = (QK : ℝ) ^ (e : ℝ) := by
  have m0 : n * f0 ≠ 0 := (Nat.mul_pos hn hf0).ne'
  refine (pow_left_inj₀ (by positivity) (by positivity) m0).1 ?_
  rw [hK, rpow_eq, ← pow_mul, mul_comm 2, pow_mul, ← norm_pow, h, norm_pow, ← pow_mul, mul_comm, pow_mul, hβ, h0,
    rpow_eq]
  congr 1; push_cast; ring

end ExponentialCharpolyNorm
end DeRhamReciprocity.F
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison
open IsNilpotent hiding pow_succ

noncomputable section
namespace DeRhamReciprocity.F.InertiaWeilForm

variable {p : ℕ} [Fact p.Prime] {M : Fld} {Q : Ideal Zb} [FiniteDimensional ℚ M] [Q.IsMaximal]
  {n : ℕ} {r : G → WeilDeligneTheory.Mat n (Ql p)} {V : WeilDeligneTheory.WeilDeligneRep₂ M Q (Ql p) n} {F : G} {t : G → Ql p} {N1 : Fld}

theorem eq_exp_smul_monodromy_of_mem_inertia (hrw : ∀ (a : ℤ), ∀ σ ∈ WeilDeligneTheory.LocalInertiaGroup M Q, ∀ w : WeilDeligneTheory.WW M Q, (w : G) = F ^ a * σ →
      r w = V.ρ w * exp (t σ • V.N))
    (hN1 : ∀ g : WeilDeligneTheory.WW M Q, (g : G) ∈ WeilDeligneTheory.LocalInertiaGroup M Q → (g : G) ∈ Gal N1 → V.ρ g = 1)
    {σ : G} (hσ : σ ∈ WeilDeligneTheory.LocalInertiaGroup M Q) (hσN : σ ∈ Gal N1) : r σ = exp (t σ • V.N) := by
  have := hrw 0 σ hσ ⟨σ, WeilDeligneTheory.localInertiaGroup_le_weilGroup hσ⟩ (by simp)
  rw [this, hN1 ⟨σ, WeilDeligneTheory.localInertiaGroup_le_weilGroup hσ⟩ hσ hσN, one_mul]

theorem w_form (hF : IsFrob M Q F⁻¹) (hrw : ∀ (a : ℤ), ∀ σ ∈ WeilDeligneTheory.LocalInertiaGroup M Q, ∀ w : WeilDeligneTheory.WW M Q, (w : G) = F ^ a * σ →
      r w = V.ρ w * exp (t σ • V.N)) (w : WeilDeligneTheory.WW M Q) : ∃ s : Ql p, r w = V.ρ w * exp (s • V.N) := by
  have h := WeilDeligneTheory.frob_dec hF w.2
  refine ⟨_, hrw (-WeilDeligneTheory.deg M Q w) _ h w ?_⟩
  simp [zpow_neg, inv_zpow]

theorem tame (hF : IsFrob M Q F⁻¹) (hrw : ∀ (a : ℤ), ∀ σ ∈ WeilDeligneTheory.LocalInertiaGroup M Q, ∀ w : WeilDeligneTheory.WW M Q, (w : G) = F ^ a * σ →
      r w = V.ρ w * exp (t σ • V.N))
    (hN1 : ∀ g : WeilDeligneTheory.WW M Q, (g : G) ∈ WeilDeligneTheory.LocalInertiaGroup M Q → (g : G) ∈ Gal N1 → V.ρ g = 1)
    {φ : G} (hφ : φ ∈ WeilDeligneTheory.WW M Q) {f : ℕ} (hd : WeilDeligneTheory.deg M Q φ = f) {τ : G} (hτ : τ ∈ WeilDeligneTheory.LocalInertiaGroup M Q)
    (hτN : τ ∈ Gal N1) : r φ * r τ = r τ ^ (qq M Q ^ f) * r φ := by
  obtain ⟨s, hs⟩ := w_form hF hrw ⟨φ, hφ⟩
  have hs' : r φ = V.ρ ⟨φ, hφ⟩ * exp (s • V.N) := hs
  rw [eq_exp_smul_monodromy_of_mem_inertia hrw hN1 hτ hτN, hs']
  have rel := V.rel ⟨φ, hφ⟩
  have hd' : WeilDeligneTheory.deg M Q ((⟨φ, hφ⟩ : WeilDeligneTheory.WW M Q) : G) = f := hd
  rw [hd'] at rel
  have semi : V.ρ ⟨φ, hφ⟩ * (t τ • V.N) = ((qq M Q ^ f : ℕ) • (t τ • V.N)) * V.ρ ⟨φ, hφ⟩ := by
    rw [mul_smul_comm, rel, ← Nat.cast_smul_eq_nsmul (Ql p), smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul]
    congr 1
    simp [zpow_natCast, mul_comm]
  have e1 := WeilDeligneTheory.exp_semi semi (V.nil.smul _) ((V.nil.smul (t τ)).smul _)
  rw [mul_assoc, ExponentialCharpolyNorm.exp_smul_mul V.nil, add_comm, ← ExponentialCharpolyNorm.exp_smul_mul V.nil, ← mul_assoc, e1,
    ← WeilDeligneTheory.exp_nsmul (V.nil.smul _), mul_assoc]

theorem pow_rel [FiniteDimensional ℚ N1] (hN1 : ∀ g : WeilDeligneTheory.WW M Q, (g : G) ∈ WeilDeligneTheory.LocalInertiaGroup M Q → (g : G) ∈ Gal N1 → V.ρ g = 1)
    {z : WeilDeligneTheory.WW M Q} (hz : ∀ w, V.ρ z * V.ρ w = V.ρ w * V.ρ z) (w : WeilDeligneTheory.WW M Q) :
    ∃ a : ℕ, 0 < a ∧ (V.ρ.toHomUnits w) ^ (WeilDeligneTheory.deg M Q z * a) = (V.ρ.toHomUnits z) ^ (WeilDeligneTheory.deg M Q w * a) := by
  set x : WeilDeligneTheory.WW M Q := w ^ WeilDeligneTheory.deg M Q z * z ^ (-WeilDeligneTheory.deg M Q w) with hxd
  have hx : (x : G) ∈ WeilDeligneTheory.LocalInertiaGroup M Q := by
    rw [← WeilDeligneTheory.deg_eq_zero x.2]
    simp only [x, Subgroup.coe_mul, Subgroup.coe_zpow]
    rw [WeilDeligneTheory.deg_mul (zpow_mem w.2 _) (zpow_mem z.2 _), WeilDeligneTheory.deg_zpow w.2, WeilDeligneTheory.deg_zpow z.2]; ring
  obtain ⟨a, a0, ha⟩ := WeilDeligneTheory.exists_pow_Gal N1 (x : G)
  have h1 : V.ρ (x ^ a) = 1 := hN1 (x ^ a) (by simpa using pow_mem hx a) (by simpa using ha)
  refine ⟨a, a0, ?_⟩
  have hc : Commute (V.ρ.toHomUnits w) (V.ρ.toHomUnits z) := Units.ext (by simpa using (hz w).symm)
  have h2 : V.ρ.toHomUnits (x ^ a) = 1 := Units.ext (by simpa using h1)
  rw [map_pow, hxd, map_mul, map_zpow, map_zpow, (hc.zpow_zpow _ _).mul_pow, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, mul_eq_one_iff_eq_inv, ← zpow_neg] at h2
  rw [h2]; congr 1; ring

theorem exists_pow_mul_degree_eq [FiniteDimensional ℚ N1]
    (hN1 : ∀ g : WeilDeligneTheory.WW M Q, (g : G) ∈ WeilDeligneTheory.LocalInertiaGroup M Q → (g : G) ∈ Gal N1 → V.ρ g = 1)
    {z : WeilDeligneTheory.WW M Q} (hz0 : WeilDeligneTheory.deg M Q z ≠ 0) (hz : ∀ w, V.ρ z * V.ρ w = V.ρ w * V.ρ z)
    {w1 w2 : WeilDeligneTheory.WW M Q} {f f0 : ℕ} (h1 : WeilDeligneTheory.deg M Q w1 = f) (h2 : WeilDeligneTheory.deg M Q w2 = f0) :
    ∃ m : ℕ, 0 < m ∧ (V.ρ w1) ^ (m * f0) = (V.ρ w2) ^ (m * f) := by
  obtain ⟨a1, a10, e1⟩ := pow_rel hN1 hz w1
  obtain ⟨a2, a20, e2⟩ := pow_rel hN1 hz w2
  set E : ℤ := WeilDeligneTheory.deg M Q z * a1 * a2 with hE
  have E0 : E ≠ 0 := by rw [hE]; positivity
  have key : (V.ρ.toHomUnits w1) ^ (E * f0) = (V.ρ.toHomUnits w2) ^ (E * f) := by
    have L : (V.ρ.toHomUnits w1) ^ (E * f0) = (V.ρ.toHomUnits z) ^ (WeilDeligneTheory.deg M Q w1 * a1 * (a2 * f0)) := by
      rw [show E * f0 = (WeilDeligneTheory.deg M Q z * a1) * (a2 * f0) by rw [hE]; ring, zpow_mul, e1, ← zpow_mul]
    have R : (V.ρ.toHomUnits w2) ^ (E * f) = (V.ρ.toHomUnits z) ^ (WeilDeligneTheory.deg M Q w2 * a2 * (a1 * f)) := by
      rw [show E * f = (WeilDeligneTheory.deg M Q z * a2) * (a1 * f) by rw [hE]; ring, zpow_mul, e2, ← zpow_mul]
    rw [L, R, h1, h2]; congr 1; ring
  refine ⟨E.natAbs ^ 2, by positivity, ?_⟩
  have hm : ((E.natAbs ^ 2 : ℕ) : ℤ) = E * E := by rw [Nat.cast_pow, Int.natAbs_sq]; ring
  have k2 : (V.ρ.toHomUnits w1) ^ (((E.natAbs ^ 2 * f0 : ℕ)) : ℤ) =
      (V.ρ.toHomUnits w2) ^ (((E.natAbs ^ 2 * f : ℕ)) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, hm, show E * E * (f0 : ℤ) = E * f0 * E by ring,
      show E * E * (f : ℤ) = E * f * E by ring, zpow_mul, key, ← zpow_mul]
  rw [zpow_natCast, zpow_natCast] at k2
  have := congrArg Units.val k2
  simpa using this

end InertiaWeilForm
end DeRhamReciprocity.F
end
end
section

open scoped NumberField Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.CyclicCharacterIndex

def modCyclotomicCharacterPow (l d : ℕ) [Fact l.Prime] : G →* (ZMod l)ˣ := (powMonoidHom d).comp (modCyclotomicCharacter l)

lemma gal_fix {H : Subgroup G} {N : Fld} [FiniteDimensional ℚ N] (h : Gal N ≤ H) :
    Gal (IntermediateField.fixedField H) = H := by
  have ho : IsOpen (H : Set G) := Subgroup.isOpen_mono h (IntermediateField.fixingSubgroup_isOpen N)
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩

lemma le_of_Gal {k k' : Fld} (h : Gal k' ≤ Gal k) : k ≤ k' := by
  have e : IntermediateField.fixedField (Gal k') = k' :=
    InfiniteGalois.fixedField_fixingSubgroup k'
  intro x hx
  rw [← e]
  exact (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => mem_Gal.1 (h hf) x hx

lemma fd_le {K K' : Fld} (h : K ≤ K') [FiniteDimensional ℚ K'] : FiniteDimensional ℚ K :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

lemma tr_conj {k : Fld} (hk : TR k) {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : c ∈ Gal k := by
  obtain ⟨φ, hφ⟩ := hc
  refine mem_Gal.2 fun x hx => φ.injective ?_
  rw [hφ]
  have hr := hk.2.isReal (InfinitePlace.mk (φ.comp (algebraMap k Qb)))
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at hr
  have := RingHom.congr_fun hr ⟨x, hx⟩
  simpa [ComplexEmbedding.conjugate_coe_eq] using this

lemma tr_of_conj {L : Fld} (fd : FiniteDimensional ℚ L) (h : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ Gal L) : TR L := by
  have := CharactersWithLocalConditions.nf L
  refine ⟨fd, ⟨fun w => ?_⟩⟩
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb w.embedding
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hcL := h c ⟨φ, hc⟩
  refine RingHom.ext fun x => ?_
  rw [ComplexEmbedding.conjugate_coe_eq, ← hφ]
  rw [← hc, mem_Gal.1 hcL _ x.2]

lemma conj_root {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) {N : ℕ} (hN : 0 < N) {z : Qb} (hz : z ^ N = 1) : c z = z⁻¹ := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ, map_inv₀]
  have : ‖φ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := N) (by rw [← map_pow, hz, map_one]) hN.ne'
  exact (Complex.inv_eq_conj this).symm

lemma modCyclotomicCharacter_complexConj {p : ℕ} [Fact p.Prime] {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : (modCyclotomicCharacter p c : ZMod p) = -1 := by
  have pp : p.Prime := Fact.out
  have : (modCyclotomicCharacter p c : ZMod p) = ((p - 1 : ℕ) : ZMod p) := modCyclotomicCharacter_eq₂ fun z hz => by
    rw [conj_root hc pp.pos hz]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel pp.one_lt.le, hz])
  rw [this, Nat.cast_sub pp.one_lt.le]
  simp

variable {l d : ℕ} [Fact l.Prime]

lemma psi_conj (hd : Even d) {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : modCyclotomicCharacterPow l d c = 1 := by
  have : modCyclotomicCharacter l c = -1 := Units.ext (by rw [modCyclotomicCharacter_complexConj hc]; rfl)
  simp [modCyclotomicCharacterPow, this, hd.neg_one_pow]

lemma psi_cyc {g : G} (h : g ∈ Gal (cyc l)) : modCyclotomicCharacterPow l d g = 1 := by
  simp [modCyclotomicCharacterPow, modCyclotomicCharacter_one h]

lemma card_range {q : ℕ} (hq : q * d = l - 1) (hd : 0 < d) :
    Nat.card (powMonoidHom d : (ZMod l)ˣ →* (ZMod l)ˣ).range = q := by
  rw [IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime Fact.out, ← hq, Nat.gcd_eq_right (dvd_mul_left d q), Nat.mul_div_cancel _ hd]

lemma rel_index {q : ℕ} (hq : q * d = l - 1) (hd : 0 < d) (K : Subgroup G)
    (hK : ∀ u : (ZMod l)ˣ, ∃ g ∈ K, modCyclotomicCharacter l g = u) : ((modCyclotomicCharacterPow l d).ker ⊓ K).relIndex K = q := by
  have e : ((modCyclotomicCharacterPow l d).comp K.subtype).range = (powMonoidHom d : (ZMod l)ˣ →* (ZMod l)ˣ).range := by
    ext x
    simp only [MonoidHom.mem_range, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype]
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨modCyclotomicCharacter l g, rfl⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨g, hg, e⟩ := hK u
      exact ⟨⟨g, hg⟩, by simp [modCyclotomicCharacterPow, e]⟩
  rw [Subgroup.relIndex, Subgroup.inf_subgroupOf_right, Subgroup.subgroupOf, MonoidHom.comap_ker,
    Subgroup.index_ker, e, card_range hq hd]


end DeRhamReciprocity.F.CyclicCharacterIndex
end
end
section

open scoped NumberField Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.FrobeniusEulerCriterion

lemma frob_at {l : ℕ} (hl : l.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P ∧
    ∃ φ : G, IsFrob ⊥ P φ ∧ φ ∈ Dec P := by
  have := CharactersWithLocalConditions.nf (⊥ : Fld)
  obtain ⟨P, hP, hlP⟩ := exists_over hl
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob ⊥ P
  have h4 := (EllipticTateModule.ine.2.2.2 ⊥ ⊥ P φ inferInstance inferInstance hP hφ).1
  exact ⟨P, hP, hlP, φ, hφ, (Subgroup.mem_inf.1 h4).1⟩

lemma two_q_dvd {l q : ℕ} (hl : l.Prime) (hq : 0 < q) (hlq : 2 * q < l) {N : Fld}
    (hz : ∀ z : Qb, z ^ (2 * q) = 1 → z ∈ N) (hs : EllipticTateModule.SplC l N) : 2 * q ∣ l - 1 := by
  obtain ⟨P, hP, hlP, φ, hφ, hD⟩ := frob_at hl
  have hφN : φ ∈ Gal N := hs P hP hlP hD
  have : NeZero (2 * q) := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (2 * q)
  have e1 := EllipticTateModule.Se.frob_root hP hl hlP hφ (m := 2 * q)
    (fun h => by have := Nat.le_of_dvd (by omega) h; omega) hζ.pow_eq_one 1
  have e2 : φ ζ = ζ := mem_Gal.1 hφN ζ (hz ζ hζ.pow_eq_one)
  rw [pow_one, pow_one, e2] at e1
  have z0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have e3 : ζ ^ (l - 1) = 1 := by
    have : ζ ^ (l - 1) * ζ = 1 * ζ := by rw [← pow_succ, Nat.sub_add_cancel hl.one_le, ← e1, one_mul]
    exact mul_right_cancel₀ z0 this
  exact (hζ.pow_eq_one_iff_dvd _).1 e3

lemma euler {l q : ℕ} (hl : l.Prime) (hq : 0 < q) (hqd : q ∣ l - 1) {N : Fld} (n : ℕ) (hn0 : 0 < n)
    (hnl : n < l) (hα : ∀ a : Qb, a ^ q = n → a ∈ N) (hs : EllipticTateModule.SplC l N) :
    (n : ZMod l) ^ ((l - 1) / q) = 1 := by
  obtain ⟨P, hP, hlP, φ, hφ, hD⟩ := frob_at hl
  have hφN : φ ∈ Gal N := hs P hP hlP hD
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (n : Qb) hq
  let y : Zb := ⟨a, IsIntegral.of_pow hq (by rw [ha]; exact isIntegral_natCast n)⟩
  have hy : y ^ q = (n : Zb) := RingOfIntegers.ext (by
    push_cast
    exact ha)
  have fix : φ • y = y := RingOfIntegers.ext (mem_Gal.1 hφN a (hα a ha))
  have h1 := hφ.2 y
  rw [card_bot hl hP hlP, fix] at h1
  have nP : (n : Zb) ∉ P := fun h => by
    have := (int_mem hl hP hlP n).1 (by exact_mod_cast h)
    have := Int.le_of_dvd (by omega) this
    omega
  have yP : y ∉ P := fun h => nP (hy ▸ P.pow_mem_of_mem h q hq)
  have e0 : y - y ^ l = y * (1 - y ^ (l - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hl.one_le, pow_succ]
    ring
  rw [e0] at h1
  have h2 : 1 - y ^ (l - 1) ∈ P := (hP.isPrime.mem_or_mem h1).resolve_left yP
  have h3 : y ^ (l - 1) = (n : Zb) ^ ((l - 1) / q) := by
    rw [← hy, ← pow_mul, Nat.mul_div_cancel' hqd]
  have h4 : (((n : ℤ) ^ ((l - 1) / q) - 1 : ℤ) : Zb) ∈ P := by
    have := P.neg_mem_iff.2 h2
    push_cast
    rw [← h3]
    simpa using this
  have h5 := (int_mem hl hP hlP _).1 h4
  have h6 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 h5
  push_cast at h6
  exact sub_eq_zero.1 h6

end DeRhamReciprocity.F.FrobeniusEulerCriterion
end
end
section

open scoped NumberField Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.SplitPrimeExistence

lemma splitsCompletely_of_le {l : ℕ} {N N' : Fld} (h : N' ≤ N) (hs : EllipticTateModule.SplC l N) : EllipticTateModule.SplC l N' :=
  fun P a b => (hs P a b).trans (Gal_anti h)

lemma card_residueField_under_pos {F : Fld} (hF : TR F) {P : Ideal Zb} (hP : P.IsMaximal) :
    0 < Nat.card (𝓞 F ⧸ P.under (𝓞 F)) := by
  have := hF.1
  have := CharactersWithLocalConditions.nf F
  have := hP
  have : Finite (𝓞 F ⧸ P.under (𝓞 F)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot F P)
  exact Nat.card_pos

theorem exists_l (F L X : Fld) (q : ℕ) (S : Finset (Ideal Zb)) (hF : TR F) (fL : FiniteDimensional ℚ L)
    (fX : FiniteDimensional ℚ X) (hq : q.Prime) (hS : ∀ P ∈ S, P.IsMaximal) :
    ∃ l : ℕ, l.Prime ∧ 2 * q < l ∧ 2 * q ∣ l - 1 ∧
      (∀ P ∈ S, (l : Zb) ∉ P ∧ ((Nat.card (𝓞 F ⧸ P.under (𝓞 F)) : ZMod l) ^ ((l - 1) / q) = 1)) ∧
      EllipticTateModule.SplC l (L ⊔ X) := by
  classical
  set nq : Ideal Zb → ℕ := fun P => Nat.card (𝓞 F ⧸ P.under (𝓞 F)) with hnq
  have q0 := hq.pos
  let T : Set Qb := {z | z ^ (2 * q) = 1} ∪ {a | ∃ P ∈ S, a ^ q = nq P}
  have fT : T.Finite := by
    refine Set.Finite.union ?_ ?_
    · refine Set.Finite.subset (Polynomial.nthRoots (2 * q) (1 : Qb)).toFinset.finite_toSet fun z hz => ?_
      simpa [Polynomial.mem_nthRoots (by omega : 0 < 2 * q)] using hz
    · refine Set.Finite.subset (S.finite_toSet.biUnion fun P _ =>
        (Polynomial.nthRoots q (nq P : Qb)).toFinset.finite_toSet) fun z hz => ?_
      obtain ⟨P, hP, e⟩ := hz
      exact Set.mem_biUnion hP (by simpa [Polynomial.mem_nthRoots q0] using e)
  have : Finite T := fT
  let N0 : Fld := IntermediateField.adjoin ℚ T
  have f0 : FiniteDimensional ℚ N0 :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hT : ∀ x ∈ T, x ∈ N0 := fun x hx => IntermediateField.subset_adjoin ℚ T hx
  obtain ⟨c, hc⟩ := EllipticTateModule.Se.exists_split_prime_not_pow_dvd_sub_one (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (N0 ⊔ (L ⊔ X)) ∅ inferInstance
  obtain ⟨l, hl, hb, hs, -⟩ := hc (2 * q + ∑ P ∈ S, nq P)
  have hs0 : EllipticTateModule.SplC l N0 := splitsCompletely_of_le le_sup_left hs
  have h2 : 2 * q ∣ l - 1 := FrobeniusEulerCriterion.two_q_dvd hl q0 (by omega)
    (fun z hz => hT z (Or.inl hz)) hs0
  refine ⟨l, hl, by omega, h2, fun P hP => ?_, splitsCompletely_of_le le_sup_right hs⟩
  have hle : nq P ≤ ∑ P ∈ S, nq P := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hP
  have hlP : (l : Zb) ∉ P := fun h => by
    obtain ⟨f, hf, e⟩ := card_pow hF.1 (hS P hP) hl h
    have : l ≤ l ^ f := Nat.le_self_pow (by omega) l
    have : nq P = l ^ f := e
    omega
  refine ⟨hlP, FrobeniusEulerCriterion.euler hl q0 (dvd_trans (dvd_mul_left q 2) h2) (nq P) (card_residueField_under_pos hF (hS P hP))
    (by omega) (fun a ha => hT a (Or.inr ⟨P, hP, ha⟩)) hs0⟩

end DeRhamReciprocity.F.SplitPrimeExistence
end
end
