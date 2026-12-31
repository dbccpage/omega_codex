import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.TowerPrescribedCompletion
import Gln.Reciprocity.RegularWeight.AutomorphicForms.ChangeOfWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Transfer
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Steinberg
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace DeRhamReciprocity.W.CyclotomicResidueBound
open PolarisedDeformation PolarisedDeformation.th3 AutomorphyLifting AutomorphyLifting.PrescribedCompletionTower

lemma succ_le_residue_card_of_loc_le_gal_cyc {K : Fld} {P : Ideal Zb} (fd : FiniteDimensional ℚ K) (hP : P.IsMaximal) {r : ℕ} [NeZero r]
    (out : (r : Zb) ∉ P) (hl : loc K P ≤ Gal (cyc r)) : r + 1 ≤ GaloisComparison.qq K P := by
  have := hP
  have hq := WeilDeligneTheory.one_lt_residueCard₁₃ K P
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob K P
  have hin := hl (LocalLiftingRing.frob_loc fd hP hψ)
  have hv : ((ClassFieldsTheory.R.ep r ψ : (ZMod r)ˣ) : ZMod r) = GaloisComparison.qq K P := ClassFieldsTheory.R.modCyclotomicChar_frobenius out hψ
  have h := ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 hin
  rw [h, Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hv
  have h2 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ GaloisComparison.qq K P)).1 hv
  have h4 := Nat.le_of_dvd (by omega) h2
  omega

theorem exists_field_split_completely_over (hFl : PolarisedDeformation.K.Fl) {l : ℕ} (N : ℕ) {K X : Fld} (lp : l.Prime) (hK : Fd K)
    (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X) (B' : Finset ℕ) :
    ∃ K', FieldTower₃ K K' ∧ Fd K' ∧ LinearlyDisjointFromGalois K K' X ∧ IsDefiniteUnitaryBaseField l N K' ∧
      ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B' P → loc K P ≤ Gal K' := by
  have fK : FiniteDimensional ℚ K := hK.1.fd
  let B₀ : Finset ℕ := insert l (Finset.range ((N + 1) ^ 2 + 1) ∪ B')
  obtain ⟨p₀, hge, hp₀⟩ := Nat.exists_infinite_primes (l + (N + 1) ^ 2 + 2 + B'.sup id)
  obtain ⟨P₀, mP₀, hP₀⟩ := AutomorphyLiftingStatement.exists_over hp₀
  have := mP₀
  have hq := WeilDeligneTheory.one_lt_residueCard₁₃ K P₀
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = GaloisComparison.qq K P₀ ^ (N + 4) :=
    ⟨GaloisComparison.qq K P₀ ^ (N + 4) - 1, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))⟩
  have m0 : 0 < m := by
    have : GaloisComparison.qq K P₀ ≤ GaloisComparison.qq K P₀ ^ (N + 4) := Nat.le_self_pow (by omega) _
    omega
  have : NeZero m := ⟨m0.ne'⟩
  let S : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B₀ P}
  have offB : ∀ {P : Ideal Zb}, ¬ Off B₀ P → ¬ Off (insert p₀ B₀) P := fun h o =>
    h fun p hp pp a => o p (Finset.mem_insert_of_mem hp) pp a
  have nS : P₀ ∉ S := fun h => h.2 fun p hp pp a => by
    have e := prime_uniq mP₀ pp hp₀ a hP₀
    subst e
    simp only [B₀, Finset.mem_insert, Finset.mem_union, Finset.mem_range] at hp
    rcases hp with h1 | h1 | h1
    · omega
    · omega
    · have := Finset.le_sup (f := id) h1
      simp only [id] at this
      omega
  obtain ⟨K₁, hT, hF, hD1, hD2, hSp, hZl⟩ := mm1.enlarge2 hFl hK fX gX (fd_cyc m0) (mm1.galOver_cyc m)
    (S := S) (Z := {P₀}) (B := insert p₀ B₀) (fun P hP => ⟨hP.1, offB hP.2⟩)
    (fun P hP => by
      obtain rfl : P = P₀ := hP
      exact ⟨mP₀, fun o => o p₀ (Finset.mem_insert_self _ _) hp₀ hP₀⟩)
    (fun P hP g _ => ⟨LocalLiftingRing.smul_max g hP.1, fun o => hP.2 fun p hp pp a => o p hp pp (mh1.nat_mem_smul.2 a)⟩)
  have hloc := hZl P₀ rfl nS
  have le := hu.le_of_fieldTower₂ hT
  have f₁ : FiniteDimensional ℚ K₁ := hF.1.fd
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P₀
  have hφl : φ ∈ loc K P₀ := LocalLiftingRing.frob_loc fK mP₀ hφ
  have hd : φ ∈ Dec P₀ := (Subgroup.mem_inf.1 hφl).1
  have notin : ∀ j, 0 < j → j < N + 4 → φ ^ j ∉ Gal K₁ := fun j a b h =>
    frobenius_pow_notMem_gal_cyclotomic fK mP₀ a b hm hφ (hloc (Subgroup.mem_inf.2 ⟨pow_mem hd j, h⟩))
  have hSl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → P ∈ S := fun P hP hl =>
    ⟨hP, fun o => o l (Finset.mem_insert_self _ _) lp hl⟩
  have hSB : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B' P → P ∈ S := fun P hP o' =>
    ⟨hP, fun o => o' fun p hp pp a => o p (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp)) pp a⟩
  have locS : ∀ P ∈ S, loc K P ≤ Gal K₁ := fun P hP g hg => by
    rw [← (hSp P hP).2] at hg
    exact (Subgroup.mem_inf.1 hg).2
  refine ⟨K₁, hT, hF, hD2, ⟨hF, fun P hP hl => ⟨(hSp P (hSl P hP hl)).1, ?_⟩, fun P hP => ?_, ?_⟩,
    fun P hP o => locS P (hSB P hP o)⟩
  · have n1 : φ ∉ Gal K₁ := by simpa using notin 1 (by omega) (by omega)
    have n2 : φ * φ ∉ Gal K₁ := by simpa [pow_two] using notin 2 (by omega) (by omega)
    have n3 : φ * (φ * φ)⁻¹ ∉ Gal K₁ := fun h => n1 (by simpa using inv_mem h)
    have φK := hφ.1
    rcases not_same_smul_or_not_same_smul hK hF le (locS P (hSl P hP hl)) φK (mul_mem φK φK) n1 n2 n3 with a | a
    · exact ⟨_, LocalLiftingRing.smul_max _ hP, mh1.nat_mem_smul.2 hl, a⟩
    · exact ⟨_, LocalLiftingRing.smul_max _ hP, mh1.nat_mem_smul.2 hl, a⟩
  · by_cases hP' : P ∈ S
    · exact .inl (hSp P hP').1
    · refine .inr ?_
      have off : Off B₀ P := by
        by_contra o
        exact hP' ⟨hP, o⟩
      have := hP
      have h1 := WeilDeligneTheory.one_lt_residueCard₁₃ K₁ P
      have qin : (GaloisComparison.qq K₁ P : Zb) ∈ P := WeilDeligneTheory.F.q_mem (WeilDeligneTheory.ptP K₁ f₁ P hP)
      obtain ⟨p, pp, ple, pin⟩ := prime_in hP _ (by omega) qin
      by_contra hlt
      exact off p (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_range.2 (by omega)))) pp pin
  · exact fin_ge fK f₁ mP₀ hm hφ hd hloc

end DeRhamReciprocity.W.CyclotomicResidueBound
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace DeRhamReciprocity.W
open PolarisedDeformation

theorem auxiliaryTowerImplication_holds : AuxiliaryTowerImplication := by
  intro hFl l n d K N Y B B' lp hK fN hY hdis hlB hspl
  have fY : FiniteDimensional ℚ Y := hY.fin
  obtain ⟨K₁, hT1, hF1, hD1, hBf, hB1⟩ := CyclotomicResidueBound.exists_field_split_completely_over hFl n lp hK fY hY.gal B'
  have le1 := hu.le_of_fieldTower₂ hT1
  have f₁ : FiniteDimensional ℚ K₁ := hF1.1.fd
  obtain ⟨r, hr, rp⟩ := Nat.exists_infinite_primes (d + B.sup id + 1)
  have : NeZero r := ⟨rp.ne_zero⟩
  have fC : FiniteDimensional ℚ (cyc r) := fd_cyc rp.pos
  obtain ⟨N₀, fN₀, leN, nN⟩ := CharactersWithLocalConditions.exists_normal (N ⊔ cyc r)
  have gN : GalOver ⊥ N₀ := ⟨bot_le, fun g _ h hh => nN g h hh⟩
  have kle : kp K ≤ kp K₁ := hu.totally_real_subfield_mono le1
  have gX : GalOver (kp K₁) (Y ⊔ kp K₁) := AutomorphicTensorProduct.galOver_sup kle hY.gal
  have fK1 : FiniteDimensional ℚ (kp K₁) := by unfold kp; infer_instance
  have fX : FiniteDimensional ℚ (Y ⊔ kp K₁ : Fld) := inferInstance
  have offL : ∀ {P : Ideal Zb} {C D : Finset ℕ}, C ⊆ D → ¬ Off C P → ¬ Off D P := fun s h o =>
    h fun p hp => o p (s hp)
  have inv : ∀ (C : Finset ℕ) (P : Ideal Zb), P.IsMaximal ∧ ¬ Off C P → ∀ g : G,
      (g • P).IsMaximal ∧ ¬ Off C (g • P) := fun C P hP g =>
    ⟨LocalLiftingRing.smul_max g hP.1, fun o => hP.2 fun p hp pp a => o p hp pp (mh1.nat_mem_smul.2 a)⟩
  obtain ⟨K', hT, hF, hD, hS, hZ⟩ := AutomorphyLifting.PrescribedCompletionTower.exists_tower_enlarge_split hFl hF1 fX gX fN₀ gN
    (S := {P | P.IsMaximal ∧ ¬ Off B' P}) (Z := {P | P.IsMaximal ∧ ¬ Off B P}) (B := B ∪ B')
    (fun P hP => ⟨hP.1, offL Finset.subset_union_right hP.2⟩)
    (fun P hP => ⟨hP.1, offL Finset.subset_union_left hP.2⟩)
    (fun P hP g _ => inv _ P hP g) (fun P hP g _ => inv _ P hP g)
    (fun P hP hP' => by
      have o1 := hP.2
      have o2 := hP'.2
      simp only [Off, not_forall] at o1 o2
      obtain ⟨p, a, pp, b⟩ := o1
      obtain ⟨q, c, qq, e⟩ := o2
      have e' := AutomorphyLifting.PrescribedCompletionTower.prime_uniq hP.1 pp qq (not_not.1 b) (not_not.1 e)
      subst e'
      exact Finset.disjoint_left.1 hdis a c)
  have f' : FiniteDimensional ℚ K' := hF.1.fd
  refine ⟨K', Relation.ReflTransGen.trans hT1 hT, AutomorphyLifting.PrescribedCompletionTower.field_condition_of_tower hBf hT,
    mt1.disj_tr hD1 hD le_sup_left, fun P hP o => ?_, fun P hP o => ?_⟩
  · obtain ⟨a, b⟩ := hZ P ⟨hP, o⟩
    refine ⟨a, b.trans (Gal_anti (le_sup_left.trans leN)), fun K'' h2 f2 => ?_⟩
    have out : (r : Zb) ∉ P := fun h => by
      simp only [Off, not_forall] at o
      obtain ⟨p, a, pp, b⟩ := o
      have e := AutomorphyLifting.PrescribedCompletionTower.prime_uniq hP rp pp h (not_not.1 b)
      subst e
      have := Finset.le_sup (f := id) a
      simp only [id] at this
      omega
    have h1 := CyclotomicResidueBound.succ_le_residue_card_of_loc_le_gal_cyc f' hP out (b.trans (Gal_anti (le_sup_right.trans leN)))
    have h2 := AutomorphyLifting.PrescribedCompletionTower.qq_le_qq_of_field_le f2 h2 hP
    omega
  · intro g hg
    have h1 : g ∈ loc K₁ P := Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hB1 P hP o hg⟩
    rw [← (hS P ⟨hP, o⟩).2] at h1
    exact (Subgroup.mem_inf.1 h1).2

end DeRhamReciprocity.W

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.W
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def InertKummerStep : Prop := ∀ (ℓ : ℕ) (L Y : Fld) (S : Finset ℕ), ℓ.Prime → Fd L → (∀ z : Qb, z ^ ℓ = 1 → z ∈ L) → DeRhamReciprocity.IsAvoidField L Y →
  ℓ ∉ S → (∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P → Spl L P) →
  ∃ L', Step ℓ L L' ∧ LinearlyDisjointFromGalois L L' Y ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P →
    Ine P ⊓ Gal L ≤ Gal L' ∧ (∀ g ∈ Gal L, ∃ h ∈ Gal L', h⁻¹ * g ∈ loc L P) ∧ GaloisComparison.qq L' P = GaloisComparison.qq L P ^ ℓ
def CyclicStepTowerExistence : Prop := ∀ (ℓ a : ℕ) (L Y : Fld) (S : Finset ℕ), ℓ.Prime → Fd L → (∀ z : Qb, z ^ ℓ = 1 → z ∈ L) → DeRhamReciprocity.IsAvoidField L Y →
  ℓ ∉ S → (∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P → Spl L P) →
  ∃ L', FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois L L' Y ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P →
    Ine P ⊓ Gal L ≤ Gal L' ∧ (∀ g ∈ Gal L, ∃ h ∈ Gal L', h⁻¹ * g ∈ loc L P) ∧ GaloisComparison.qq L' P = GaloisComparison.qq L P ^ (ℓ ^ a)
def MuAdj : Prop := ∀ (L Y : Fld) (S : Finset ℕ), Fd L → DeRhamReciprocity.IsAvoidField L Y → ∃ (ℓ : ℕ) (L' : Fld), ℓ.Prime ∧ ℓ ∉ S ∧
  FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois L L' Y ∧ (∀ z : Qb, z ^ ℓ = 1 → z ∈ L') ∧
  ∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P → Ine P ⊓ Gal L ≤ Gal L'
def CycLoc : Prop := ∀ (p N : ℕ) (L : Fld) (P : Ideal Zb), p.Prime → FiniteDimensional ℚ L → P.IsMaximal → (p : Zb) ∉ P →
  p ^ N ∣ GaloisComparison.qq L P - 1 → loc L P ≤ Gal (cyc (p ^ N))
def ResidueCardIsPower : Prop := ∀ (L L' : Fld) (P : Ideal Zb), FiniteDimensional ℚ L' → L ≤ L' → P.IsMaximal →
  ∃ f : ℕ, 0 < f ∧ GaloisComparison.qq L' P = GaloisComparison.qq L P ^ f
def PowLem : Prop := ∀ (p q m a : ℕ), p.Prime → 0 < m → 1 ≤ q → p ^ m ∣ q - 1 → p ^ (m + a) ∣ q ^ (p ^ a) - 1

section
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
def WeightChangeIwahori : Prop := ∀ (l n k : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (r : Rep n (Ol l)) (U U₀ : Set (Ideal Zb)) (wt : (K →+* ℂ) → Fin n → ℤ), 0 < k → AutomorphyLifting.E.Rg π →
  AutomorphyLifting.IsDefiniteUnitaryBaseField l n K → _root_.TameTaylorWilesSystems.IsDominantConjSelfDualWeight wt → AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r → IsSplitPlaceSetAwayFromEll l K U → IsSplitPlaceSetAwayFromEll l K U₀ → Disjoint U U₀ →
  (∀ P ∈ U, HasIwahoriFixedVector π P ∧ loc K P ≤ Gal (cyc (l ^ (k + n)))) → (∀ P ∈ U₀, HasIwahoriFixedVector π P) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → n ≤ GaloisComparison.qq K P ∧ l ^ k ≤ GaloisComparison.qq K P) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → P ∉ U₀ → (l : Zb) ∉ P → Sph π P) →
  ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep n (Ol l)), DeRhamReciprocity.Near k K r ρ ∧ ∀ j, IsRep (Gal K) (ρ j) ∧ DeRhamReciprocity.Cong K (ρ j) r ∧
    (Irr (Gal K) (gen (ρ j)) → ∃ π₃ : AutomorphicRepresentationsGL.Cusp K (Fin n), IsUnitaryConjSelfDual π₃ ∧ π₃.Wt wt ∧ AutomorphyLifting.E.IsAttachedHalfExponent π₃ ι (AutomorphyLifting.E.hf n) (ρ j) ∧
      (∀ P : Ideal Zb, P.IsMaximal → ((P ∈ U ∨ (l : Zb) ∈ P) → ∃ X, IsUnlinkedPrincipalSeries π₃ P X) ∧
        (P ∉ U → P ∉ U₀ → (l : Zb) ∉ P → Sph π₃ P)) ∧ ∀ P ∈ U₀, HasIwahoriFixedVector π₃ P)
end

def InertTowerOfKummerStep : Prop := InertKummerStep → CyclicStepTowerExistence
def IwahoriWeightChangeAssembly : Prop := WeightChangeIwahori → TowerWithPrescribedCompletions → CyclicStepTowerExistence → MuAdj → CycLoc → ResidueCardIsPower → PowLem → WtC → PolarisedDeformation.K.Fl → PolarisedDeformation.K.Lo → PolarisedDeformation.K.Up →
  PolarisedDeformation.K.Kill → AutomorphyLifting.T.PotentiallyIwahoriLevel → AutomorphyLifting.T.BfF → AutomorphyLifting.E.At → DeRhamReciprocity.W2I
end DeRhamReciprocity.W
end
end
section

open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W.InertiaFixing

theorem mem_gal_cyclotomic_of_mem_inertia {P : Ideal Zb} (hP : P.IsMaximal) {r n : ℕ} (hr : r.Prime) (hrP : (r : Zb) ∈ P)
    (hn : n.Coprime r) {σ : G} (hσ : σ ∈ Ine P) : σ ∈ Gal (cyc n) :=
  mem_Gal_cyc.2 fun z hz => by
    have := LocalLiftingRing.B.pow_fix hP hr hrP hn hz (φ := σ) (a := 1) fun x => by
      rw [pow_one]; exact mem_Ine.1 hσ x
    rwa [pow_one] at this

end DeRhamReciprocity.W.InertiaFixing

namespace DeRhamReciprocity.W

theorem cycLoc_holds : CycLoc := by
  intro p N L P hp hL hP hpP hdvd
  have : NumberField L := nf L
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L P
  obtain ⟨r, hr, hrP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have cop : (p ^ N).Coprime r := Nat.Coprime.pow_left N (LocalLiftingRing.B.cop_l hpP hr hrP)
  have hq : 2 ≤ GaloisComparison.qq L P := TensorProductLifting.ST.two_le_residueCard_of_isMaximal hL hP
  intro g hg
  obtain ⟨a, σ, u, hσ, -, hu, rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hL hP hφ (cyc (p ^ N)) (fd_cyc (pow_pos hp.pos N)) g hg
  have hφc : φ ∈ Gal (cyc (p ^ N)) := mem_Gal_cyc.2 fun z hz => by
    have e := LocalLiftingRing.B.pow_fix hP hr hrP cop hz hφ.2
    rw [e]
    obtain ⟨c, hc⟩ := hdvd
    have : GaloisComparison.qq L P = (p ^ N) * c + 1 := by omega
    show z ^ GaloisComparison.qq L P = z
    rw [this, pow_succ, pow_mul, hz, one_pow, one_mul]
  exact mul_mem (mul_mem (InertiaFixing.mem_gal_cyclotomic_of_mem_inertia hP hr hrP cop hσ.1) (pow_mem hφc a)) hu

end DeRhamReciprocity.W
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W
namespace PowerCongruenceLifting

lemma pow_step (p : ℕ) (Q : ℤ) (k : ℕ) (hk : 1 ≤ k) (h : (p : ℤ) ^ k ∣ Q - 1) :
    (p : ℤ) ^ (k + 1) ∣ Q ^ p - 1 := by
  have h1 : (p : ℤ) ∣ Q - 1 := (dvd_pow_self _ (by omega)).trans h
  have hs : (p : ℤ) ∣ ∑ i ∈ Finset.range p, Q ^ i := by
    have e : ∑ i ∈ Finset.range p, Q ^ i = ∑ i ∈ Finset.range p, (Q ^ i - 1) + p := by
      rw [Finset.sum_sub_distrib]; simp
    rw [e]
    refine dvd_add (Finset.dvd_sum fun i _ => h1.trans ?_) dvd_rfl
    simpa using sub_dvd_pow_sub_pow Q 1 i
  rw [← geom_sum_mul, pow_succ, mul_comm]
  exact mul_dvd_mul hs h

lemma pow_int (p q m : ℕ) (hm : 0 < m) (h : (p : ℤ) ^ m ∣ (q : ℤ) - 1) :
    ∀ a : ℕ, (p : ℤ) ^ (m + a) ∣ (q : ℤ) ^ (p ^ a) - 1 := by
  intro a
  induction a with
  | zero => simpa using h
  | succ a ih =>
    have := pow_step p ((q : ℤ) ^ (p ^ a)) (m + a) (by omega) ih
    rw [← pow_mul, ← pow_succ] at this
    simpa [Nat.add_assoc] using this

end PowerCongruenceLifting

theorem powLem_holds : PowLem := by
  intro p q m a hp hm hq h
  have hq' : 1 ≤ q ^ (p ^ a) := Nat.one_le_pow _ _ hq
  have h0 : (p : ℤ) ^ m ∣ (q : ℤ) - 1 := by
    have := Int.natCast_dvd_natCast.2 h
    rwa [Nat.cast_sub hq, Nat.cast_pow, Nat.cast_one] at this
  have := PowerCongruenceLifting.pow_int p q m hm h0 a
  have e : ((q ^ (p ^ a) - 1 : ℕ) : ℤ) = (q : ℤ) ^ (p ^ a) - 1 := by
    rw [Nat.cast_sub hq', Nat.cast_pow, Nat.cast_one]
  rw [← e, ← Nat.cast_pow] at this
  exact Int.natCast_dvd_natCast.1 this

end DeRhamReciprocity.W
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W
namespace ResidueCardinalityPower
open PolarisedDeformation

lemma card_pow {F : Type} [CommRing F] [IsDomain F] (A B : Subring F) (h : A ≤ B) [Finite B] :
    ∃ f : ℕ, 0 < f ∧ Nat.card B = Nat.card A ^ f := by
  have : Finite A := Finite.of_injective (Subring.inclusion h) (Subring.inclusion_injective h)
  let _ : Fintype A := Fintype.ofFinite _
  let _ : Fintype B := Fintype.ofFinite _
  let fA : Field A := Fintype.fieldOfDomain A
  let _ : Algebra A B := (Subring.inclusion h).toAlgebra
  have : Module.Finite A B := Module.Finite.of_finite
  refine ⟨Module.finrank A B, Module.finrank_pos, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

end ResidueCardinalityPower

theorem residueCardIsPower_holds : ResidueCardIsPower := by
  intro L L' P fd le hP
  have := hP
  have h1 := WeilDeligneTheory.one_lt_residueCard₁₃ L' P
  rw [PolarisedDeformation.mh1.qq_eq_card_range_rf, PolarisedDeformation.mh1.qq_eq_card_range_rf]
  rw [PolarisedDeformation.mh1.qq_eq_card_range_rf] at h1
  have : Finite (PolarisedDeformation.mh1.rf L' P).range := Nat.finite_of_card_ne_zero (by omega)
  exact ResidueCardinalityPower.card_pow _ _ (PolarisedDeformation.mh1.residueMap_range_mono le)

end DeRhamReciprocity.W
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W
namespace DisjointLocalComposition
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

lemma disj_comp {L L₁ L₂ Y Y₁ : Fld} (hY : Y ≤ Y₁) (h1 : LinearlyDisjointFromGalois L L₁ Y) (h2 : LinearlyDisjointFromGalois L₁ L₂ Y₁) :
    LinearlyDisjointFromGalois L L₂ Y := by
  intro g hg
  obtain ⟨k₁, m₁, e₁⟩ := h1 g hg
  obtain ⟨k₂, m₂, e₂⟩ := h2 k₁ m₁
  refine ⟨k₂, m₂, ?_⟩
  have := mul_mem (Gal_anti hY e₂) e₁
  simpa [mul_assoc] using this

lemma loc_comp {L L₁ L₂ : Fld} {P : Ideal Zb} (le₁ : L ≤ L₁)
    (h1 : ∀ g ∈ Gal L, ∃ h ∈ Gal L₁, h⁻¹ * g ∈ loc L P)
    (h2 : ∀ g ∈ Gal L₁, ∃ h ∈ Gal L₂, h⁻¹ * g ∈ loc L₁ P) :
    ∀ g ∈ Gal L, ∃ h ∈ Gal L₂, h⁻¹ * g ∈ loc L P := by
  intro g hg
  obtain ⟨k₁, m₁, e₁⟩ := h1 g hg
  obtain ⟨k₂, m₂, e₂⟩ := h2 k₁ m₁
  refine ⟨k₂, m₂, ?_⟩
  have : k₂⁻¹ * k₁ * (k₁⁻¹ * g) ∈ loc L P := mul_mem (inf_le_inf_left _ (Gal_anti le₁) e₂) e₁
  rwa [mul_assoc, mul_inv_cancel_left] at this

end DisjointLocalComposition

theorem towi_holds : InertTowerOfKummerStep := by
  intro hK ℓ a L Y S hℓ hL hmu hY hS hspl
  induction a with
  | zero =>
    refine ⟨L, Relation.ReflTransGen.refl, hL, fun g hg => ⟨g, hg, ?_⟩, fun P _ _ =>
      ⟨inf_le_right, fun g hg => ⟨g, hg, ?_⟩, by simp⟩⟩
    · rw [inv_mul_cancel]; exact one_mem _
    · rw [inv_mul_cancel]; exact one_mem _
  | succ a ih =>
    obtain ⟨L₁, t₁, f₁, d₁, h₁⟩ := ih
    have le₁ := (PolarisedDeformation.ke.fieldTower_isUnramifiedCMField_and_le t₁ hL).2
    have := hY.fin
    have := f₁.1.fd
    obtain ⟨Y₁, fin₁, le₂, nrm⟩ := CharactersWithLocalConditions.exists_normal (Y ⊔ L₁)
    have av : DeRhamReciprocity.IsAvoidField L₁ Y₁ := ⟨fin₁, le_sup_right.trans le₂,
      ⟨(inf_le_left : PolarisedDeformation.kp L₁ ≤ L₁).trans (le_sup_right.trans le₂), fun g _ h hh => nrm g h hh⟩⟩
    obtain ⟨L₂, st, d₂, h₂⟩ := hK ℓ L₁ Y₁ S hℓ f₁ (fun z hz => le₁ (hmu z hz)) av hS
      (fun P hP hP' => PolarisedDeformation.ke.spl_of_tower t₁ f₁ (hspl P hP hP'))
    refine ⟨L₂, t₁.tail ⟨ℓ, st⟩, st.2.1, DisjointLocalComposition.disj_comp (le_sup_left.trans le₂) d₁ d₂,
      fun P hP hP' => ?_⟩
    obtain ⟨i₁, l₁, q₁⟩ := h₁ P hP hP'
    obtain ⟨i₂, l₂, q₂⟩ := h₂ P hP hP'
    refine ⟨fun x hx => i₂ (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hx).1, i₁ hx⟩),
      DisjointLocalComposition.loc_comp le₁ l₁ l₂, ?_⟩
    rw [q₂, q₁, ← pow_mul, pow_succ]

end DeRhamReciprocity.W
end
end
section

end
