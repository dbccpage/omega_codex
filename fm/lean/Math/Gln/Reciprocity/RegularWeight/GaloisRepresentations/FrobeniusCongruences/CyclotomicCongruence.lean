import Gln.Reciprocity.RegularWeight.NumberFields.Places.ComplexConjugation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.WildInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.NilpotentExpLog
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace SplittingCongruence
def FrAt (P : Ideal Zb) (ℓ : ℕ) (φ : G) : Prop := P.IsMaximal ∧ ℓ.Prime ∧ (ℓ : Zb) ∈ P ∧ IsFrob ⊥ P φ
def SplitT : Prop := ∀ (L N : Fld) [NumberField L] [IsCMField L], FiniteDimensional ℚ N → GalOver ⊥ N → L ≤ N →
  ∀ (P₀ P : Ideal Zb) (ℓ₀ ℓ : ℕ) (φ₀ φ : G), FrAt P₀ ℓ₀ φ₀ → FrAt P ℓ φ → Ine P ≤ Gal N → φ⁻¹ * φ₀ ∈ Gal N →
  MiddleDegreeVanishing.SplitsCompletelyIn L ℓ₀ → MiddleDegreeVanishing.SplitsCompletelyIn L ℓ
def FrobeniusCyclotomicCongruence : Prop := ∀ (l k : ℕ) (N : Fld), l.Prime → (∀ z : Qb, z ^ (l ^ k) = 1 → z ∈ N) →
  ∀ (P₀ P : Ideal Zb) (ℓ₀ ℓ : ℕ) (φ₀ φ : G), FrAt P₀ ℓ₀ φ₀ → FrAt P ℓ φ → ℓ₀ ≠ l → ℓ ≠ l → φ⁻¹ * φ₀ ∈ Gal N →
  (l : ℤ) ^ k ∣ (ℓ : ℤ) - ℓ₀
def Big : Prop := ∀ (L N : Fld) (n : ℕ), FiniteDimensional ℚ L → FiniteDimensional ℚ N → 0 < n →
  ∃ N' : Fld, FiniteDimensional ℚ N' ∧ GalOver ⊥ N' ∧ L ≤ N' ∧ N ≤ N' ∧ ∀ z : Qb, z ^ n = 1 → z ∈ N'
def ValueContinuousInFrobenius : Prop := ∀ (m A B' : ℕ) (iw : Prop) (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) (J : NormFunctor.LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) (R' : Rep m (Ol l))
  (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ) (θ : G → (Ol l)ˣ) (q₂ : Pl L) (l₂ : ℕ),
  WeightedShifting.GenericValueCongruence.Hyp m A iw L l ι wt J S E₀ R' π' cv θ q₂ l₂ → ∀ ℓ₀, WeightedShifting.GenericValueCongruence.Good l l₂ S q₂ ℓ₀ → ∀ k : ℕ,
  ∃ (N : Fld) (B₀ : Finset ℕ), FiniteDimensional ℚ N ∧
    ∀ (P₀ P : Ideal Zb) (ℓ : ℕ) (φ₀ φ : G), FrAt P₀ ℓ₀ φ₀ → FrAt P ℓ φ → ℓ ∉ B₀ → Ine P ≤ Gal N →
      φ⁻¹ * φ₀ ∈ Gal N → MiddleDegreeVanishing.SplitsCompletelyIn L ℓ → (l : ℤ) ^ k ∣ (ℓ : ℤ) - ℓ₀ →
      ‖WeightedShifting.GenericValueCongruence.val ι π' A B' cv ℓ - WeightedShifting.GenericValueCongruence.val ι π' A B' cv ℓ₀‖ ≤ ‖(l : Ql l)‖ ^ k
end SplittingCongruence
end AutomorphicCohomology
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace ResidueCharOverPrime
open SplittingCongruence
theorem res_char (P : Ideal Zb) (hP : P.IsMaximal) : ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : Zb) ∈ P := by
  have hm : (P.comap (algebraMap ℤ Zb)).IsMaximal := Ideal.IsMaximal.under ℤ P
  have hne : P.comap (algebraMap ℤ Zb) ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField
  obtain ⟨g, hg⟩ := (Submodule.IsPrincipal.principal (P.comap (algebraMap ℤ Zb)))
  have hg' : P.comap (algebraMap ℤ Zb) = Ideal.span {g} := hg
  have hpr : Prime g := (Ideal.span_singleton_prime (fun h => hne (by rw [hg', h]; simp))).1 (hg' ▸ hm.isPrime)
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.1 hpr, ?_⟩
  have : (g.natAbs : ℤ) ∈ P.comap (algebraMap ℤ Zb) := by
    rw [hg', Ideal.mem_span_singleton]; exact Int.dvd_natAbs.2 dvd_rfl
  simpa only [Ideal.mem_comap, algebraMap_int_eq, eq_intCast, Int.cast_natCast] using this
theorem over_prime (ℓ : ℕ) (hℓ : ℓ.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (ℓ : Zb) ∈ P := by
  have hm : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
    Ideal.IsPrime.isMaximal ((Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).2
      (Nat.prime_iff_prime_int.1 hℓ)) (by simpa using hℓ.ne_zero)
  obtain ⟨Q, hQ, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(ℓ : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (algebraMap ℤ Zb).injective_int]; exact bot_le)
  refine ⟨Q, hQ, ?_⟩
  have : (ℓ : ℤ) ∈ Q.comap (algebraMap ℤ Zb) := e ▸ Ideal.mem_span_singleton_self _
  simpa using this
theorem gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := IntermediateField.fixingSubgroup_antitone h
end ResidueCharOverPrime
theorem cong_of (hS : SplittingCongruence.SplitT) (hC : SplittingCongruence.FrobeniusCyclotomicCongruence) (hB : SplittingCongruence.Big) (hV : SplittingCongruence.ValueContinuousInFrobenius) : WeightedShifting.GenericValueCongruence.Cong := by
  unfold SplittingCongruence.SplitT SplittingCongruence.FrobeniusCyclotomicCongruence SplittingCongruence.Big SplittingCongruence.ValueContinuousInFrobenius at *
  intro m A B' iw L _ _ l _ ι wt J S E₀ R' π' cv θ q₂ l₂ hH ℓ₀ hG k bad
  have hl : l.Prime := Fact.out
  obtain ⟨N₁, B₀, fN₁, hN₁⟩ := hV m A B' iw L l ι wt J S E₀ R' π' cv θ q₂ l₂ hH ℓ₀ hG k
  obtain ⟨N, fN, gN, hLN, hN₁N, hμ⟩ := hB L N₁ (l ^ k) inferInstance fN₁ (pow_pos hl.pos k)
  have hℓ₀l : ℓ₀ ≠ l := fun h => hG.2.2.1 (h ▸ dvd_mul_right _ _)
  obtain ⟨P₀, hP₀m, hP₀⟩ := ResidueCharOverPrime.over_prime ℓ₀ hG.1
  have : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  obtain ⟨φ₀, hφ₀⟩ := @CharactersWithLocalConditions.exists_frob ⊥ _ P₀ hP₀m
  obtain ⟨P, hPm, hoff, -, hIne, φ, hφ, hrel⟩ := TotallyRealModularity.chebotarevDegreeOne_holds ⊥ N bot_le fN φ₀ hφ₀.1 (insert l (bad ∪ B₀))
  obtain ⟨ℓ, hℓ, hℓP⟩ := ResidueCharOverPrime.res_char P hPm
  have hnot : ℓ ∉ insert l (bad ∪ B₀) := fun h => hoff ℓ h hℓ hℓP
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hnot
  have F₀ : SplittingCongruence.FrAt P₀ ℓ₀ φ₀ := ⟨hP₀m, hG.1, hP₀, hφ₀⟩
  have F : SplittingCongruence.FrAt P ℓ φ := ⟨hPm, hℓ, hℓP, hφ⟩
  have hsp := hS L N fN gN hLN P₀ P ℓ₀ ℓ φ₀ φ F₀ F hIne hrel hG.2.1
  have hcy := hC l k N hl hμ P₀ P ℓ₀ ℓ φ₀ φ F₀ F hℓ₀l hnot.1 hrel
  exact ⟨ℓ, hℓ, hnot.2.1, hsp, hcy, hN₁ P₀ P ℓ φ₀ φ F₀ F hnot.2.2 (hIne.trans (ResidueCharOverPrime.gal_anti hN₁N))
    (ResidueCharOverPrime.gal_anti hN₁N hrel) hsp hcy⟩
end AutomorphicCohomology
end
end
section
open NumberField Polynomial
open CharactersWithLocalConditions
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CyclotomicExtensionRoots
def rootsOfUnitySet (n : ℕ) : Set Qb := (X ^ n - C (1 : ℚ)).rootSet Qb
theorem fd_cyc (n : ℕ) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (rootsOfUnitySet n)) := by
  unfold rootsOfUnitySet
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
theorem mem_cyc (n : ℕ) (hn : 0 < n) (z : Qb) (hz : z ^ n = 1) : z ∈ IntermediateField.adjoin ℚ (rootsOfUnitySet n) := by
  apply IntermediateField.subset_adjoin
  rw [rootsOfUnitySet, Polynomial.mem_rootSet]
  exact ⟨X_pow_sub_C_ne_zero hn 1, by simp [hz]⟩
theorem big : SplittingCongruence.Big := by
  intro L N n fL fN hn
  have := fd_cyc n
  obtain ⟨N', fN', hle, hnorm⟩ := CharactersWithLocalConditions.exists_normal (L ⊔ N ⊔ IntermediateField.adjoin ℚ (rootsOfUnitySet n))
  refine ⟨N', fN', ⟨bot_le, fun g _ h hh => hnorm g h hh⟩, le_trans (le_trans le_sup_left le_sup_left) hle,
    le_trans (le_trans le_sup_right le_sup_left) hle, fun z hz => hle ((le_sup_right : IntermediateField.adjoin ℚ (rootsOfUnitySet n) ≤ L ⊔ N ⊔ _) (mem_cyc n hn z hz))⟩
end CyclotomicExtensionRoots
end AutomorphicCohomology
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CyclotomicFrobenius
theorem not_mem (l k : ℕ) (hl : l.Prime) (Q : Ideal Zb) (p : ℕ) (hQ : Q.IsMaximal) (hp : p.Prime) (hpQ : (p : Zb) ∈ Q)
    (hne : p ≠ l) : ((l ^ k : ℕ) : Zb) ∉ Q := by
  intro hlk
  rw [Nat.cast_pow] at hlk
  exact hne (CharactersWithLocalConditions.prime_unique hQ.ne_top hp hl hpQ (hQ.isPrime.mem_of_pow_mem _ hlk))
theorem frob_eq (l k : ℕ) (hl : l.Prime) (ζ : Qb) (hz : ζ ^ (l ^ k) = 1) (Q : Ideal Zb) (p : ℕ) (φ : G)
    (F : SplittingCongruence.FrAt Q p φ) (hne : p ≠ l) : φ ζ = ζ ^ p := by
  have := F.1
  have e := WeilDeligneTheory.frob_root (k := ⊥) (hP := F.1) (not_mem l k hl Q p F.1 F.2.1 F.2.2.1 hne) hz F.2.2.2
  rw [e]
  congr 1
  exact AutomorphyLiftingStatement.card_bot F.2.1 F.1 F.2.2.1
theorem cyc : SplittingCongruence.FrobeniusCyclotomicCongruence := by
  unfold SplittingCongruence.FrobeniusCyclotomicCongruence
  intro l k N hl hμ P₀ P ℓ₀ ℓ φ₀ φ F₀ F h0 h1 hrel
  have : NeZero (l ^ k) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (l ^ k)
  have hz : ζ ^ (l ^ k) = 1 := hζ.pow_eq_one
  have h := (CharactersWithLocalConditions.mem_Gal.1 hrel) ζ (hμ ζ hz)
  have e : φ₀ ζ = φ ζ := by
    rw [AlgEquiv.mul_apply] at h
    have := congrArg φ h
    simpa [AlgEquiv.aut_inv] using this
  rw [frob_eq l k hl ζ hz P₀ ℓ₀ φ₀ F₀ h0, frob_eq l k hl ζ hz P ℓ φ F h1] at e
  have e2 := (WeilDeligneTheory.prim_pow_eq hζ (pow_ne_zero _ hl.ne_zero) ℓ₀ ℓ).1 e
  have e3 : ((ℓ₀ : ℤ) : ZMod (l ^ k)) = ((ℓ : ℤ) : ZMod (l ^ k)) := by simpa using e2
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e3
  exact_mod_cast this
end CyclotomicFrobenius
end AutomorphicCohomology
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace SplittingCongruence
def xv {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp L (Fin m))
    (w : Pl L) (i : ℕ) (b : Bool) : Ql l :=
  WeightedShifting.thP l ι m ∅ π' (WeightedShifting.tv l m ∅ w i b)
def ExistsTrivializingField : Prop := ∀ (m : ℕ) (L : Fld) [NumberField L] (l : ℕ) [Fact l.Prime] (R' : Rep m (Ol l)) (θ : G → (Ol l)ˣ) (k : ℕ),
  IsRep (Gal L) R' → (∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) →
  (∃ K' : Fld, FiniteDimensional ℚ K' ∧ ∀ g ∈ Gal L ⊓ Gal K', θ g = 1) →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ L ≤ N ∧ ∀ g ∈ Gal N, θ g = 1 ∧
    ∀ i j, ‖((AutomorphyLiftingStatement.gen R' g).val - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k
def SplitPlaceFrobeniusCongruence : Prop := ∀ (m : ℕ) (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (R' : Rep m (Ol l)) (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (S : Finset (Pl L)) (w w₀ : Pl L) (P P₀ : Ideal Zb) (φ φ₀ : G) (ℓ ℓ₀ k : ℕ),
  0 < m → IsRep (Gal L) R' → (∀ v ∉ S, (π'.loc v).Sph) →
  (∀ v ∉ S, ∀ Q, TameTaylorWilesSystems.Ov v Q → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L Q R' (UnitaryTraceFormula.NormalizedHeckePolynomial m v (AutomorphicTensorProduct.sat (π'.loc v)))) →
  w ∉ S → w₀ ∉ S → cP w ≠ w → cP w₀ ≠ w₀ → TameTaylorWilesSystems.Ov w P → TameTaylorWilesSystems.Ov w₀ P₀ → IsFrob L P φ → IsFrob L P₀ φ₀ →
  ℓ.Prime → ℓ₀.Prime → ℓ ≠ l → ℓ₀ ≠ l → Ideal.absNorm w.asIdeal = ℓ → Ideal.absNorm w₀.asIdeal = ℓ₀ →
  (l : ℤ) ^ k ∣ (ℓ : ℤ) - ℓ₀ →
  (∀ i j, ‖(AutomorphyLiftingStatement.gen R' φ⁻¹).val i j - (AutomorphyLiftingStatement.gen R' φ₀⁻¹).val i j‖ ≤ ‖(l : Ql l)‖ ^ k) →
  ∀ (i : ℕ) (b : Bool), ‖xv ι π' w i b - xv ι π' w₀ i b‖ ≤ ‖(l : Ql l)‖ ^ k ∧ ‖xv ι π' w i b‖ ≤ 1 ∧ ‖xv ι π' w₀ i b‖ ≤ 1
def ValueProductOverPlaces : Prop := ∀ (m A B' : ℕ) (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ) (ℓ ℓ₀ k : ℕ), 0 < m → ℓ.Prime → ℓ₀.Prime → ℓ ≠ l → ℓ₀ ≠ l →
  MiddleDegreeVanishing.SplitsCompletelyIn L ℓ → MiddleDegreeVanishing.SplitsCompletelyIn L ℓ₀ → (l : ℤ) ^ k ∣ (ℓ : ℤ) - ℓ₀ →
  ∀ e : {w : Pl L // (ℓ : 𝓞 L) ∈ w.asIdeal} ≃ {w : Pl L // (ℓ₀ : 𝓞 L) ∈ w.asIdeal},
  (∀ w h h', (e ⟨cP w, h'⟩).1 = cP (e ⟨w, h⟩).1) →
  (∀ w h (i : ℕ) (b : Bool), ‖xv ι π' w i b - xv ι π' (e ⟨w, h⟩).1 i b‖ ≤ ‖(l : Ql l)‖ ^ k ∧ ‖xv ι π' w i b‖ ≤ 1 ∧
    ‖xv ι π' (e ⟨w, h⟩).1 i b‖ ≤ 1) →
  (∀ w h, cv w = cv (e ⟨w, h⟩).1) →
  ‖WeightedShifting.GenericValueCongruence.val ι π' A B' cv ℓ - WeightedShifting.GenericValueCongruence.val ι π' A B' cv ℓ₀‖ ≤ ‖(l : Ql l)‖ ^ k
def ValTOf : Prop := ExistsTrivializingField → SplitPlaceFrobeniusCongruence → ValueProductOverPlaces → ValueContinuousInFrobenius
end SplittingCongruence
theorem SplittingCongruence.valueContinuousInFrobenius_of_congruence (hK : SplittingCongruence.ExistsTrivializingField) (hL : SplittingCongruence.SplitPlaceFrobeniusCongruence) (hA : SplittingCongruence.ValueProductOverPlaces) (hG : SplittingCongruence.ValTOf) :
    SplittingCongruence.ValueContinuousInFrobenius := hG hK hL hA
end AutomorphicCohomology
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Topology
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace KernelNearIdentity
theorem gen_one {m l : ℕ} [Fact l.Prime] (L : Fld) (R' : Rep m (Ol l)) (hR : IsHom (Gal L) R') :
    (AutomorphyLiftingStatement.gen R' 1).val = 1 := by
  have e := hR 1 (one_mem _) 1 (one_mem _)
  have e1 : R' 1 = 1 := by simpa using e
  simp [AutomorphyLiftingStatement.gen, e1]
theorem near_one (m l k : ℕ) [Fact l.Prime] :
    {M : Matrix (Fin m) (Fin m) (Ql l) | ∀ i j, ‖(M - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k} ∈ 𝓝 (1 : Matrix (Fin m) (Fin m) (Ql l)) := by
  have hl : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hr : 0 < ‖(l : Ql l)‖ ^ k := pow_pos (norm_pos_iff.2 hl) k
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  have hc : Continuous fun M : Matrix (Fin m) (Fin m) (Ql l) => (M - 1) i j :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_id.sub continuous_const))
  have h0 : ((1 : Matrix (Fin m) (Fin m) (Ql l)) - 1) i j = 0 := by simp
  have := (hc.tendsto 1).eventually (Metric.closedBall_mem_nhds _ hr)
  filter_upwards [this] with M hM
  rwa [h0, dist_zero_right] at hM
theorem ker_n : SplittingCongruence.ExistsTrivializingField := by
  unfold SplittingCongruence.ExistsTrivializingField
  intro m L _ l _ R' θ k hR hθ hK
  obtain ⟨K', fK', hK'⟩ := hK
  have hs : {M : Matrix (Fin m) (Fin m) (Ql l) | ∀ i j, ‖(M - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k} ∈
      𝓝 ((fun g => (AutomorphyLiftingStatement.gen R' g).val) 1) := by
    simp only [gen_one L R' hR.1]; exact near_one m l k
  obtain ⟨N, fN, hle, -, hN⟩ := WeilDeligneTheory.exists_small (H := Gal L) hR.2 hs (L ⊔ K')
  have h1 : Gal N ≤ Gal L := Gal_anti (le_sup_left.trans hle)
  have h2 : Gal N ≤ Gal K' := Gal_anti (le_sup_right.trans hle)
  exact ⟨N, fN, le_sup_left.trans hle, fun g hg => ⟨hK' g ⟨h1 hg, h2 hg⟩, hN g (h1 hg) hg⟩⟩
end KernelNearIdentity
end AutomorphicCohomology
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CharpolyCongruence
variable {l : ℕ} [Fact l.Prime]
theorem norm_add_le_max_padic (a b : Ql l) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max _ _
theorem cong_mul {ε : ℝ} {a b c d : Ql l} (hε : 0 ≤ ε) (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) (h1 : ‖a - b‖ ≤ ε)
    (h2 : ‖c - d‖ ≤ ε) : ‖a * c - b * d‖ ≤ ε := by
  have e : a * c - b * d = a * (c - d) + (a - b) * d := by ring
  rw [e]
  refine (norm_add_le_max_padic _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · exact (mul_le_mul ha h2 (norm_nonneg _) zero_le_one).trans (by simp)
  · exact (mul_le_mul h1 hd (norm_nonneg _) hε).trans (by simp)
theorem cong_inv {ε : ℝ} {u v : Ql l} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ‖u - v‖ ≤ ε) : ‖u⁻¹ - v⁻¹‖ ≤ ε := by
  have u0 : u ≠ 0 := by rintro rfl; simp at hu
  have v0 : v ≠ 0 := by rintro rfl; simp at hv
  have e : u⁻¹ - v⁻¹ = (v - u) * (u⁻¹ * v⁻¹) := by field_simp
  rw [e, norm_mul, norm_mul, norm_inv, norm_inv, hu, hv, norm_sub_rev]; simpa using h
theorem cong_pow {ε : ℝ} {a b : Ql l} (hε : 0 ≤ ε) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ ≤ ε) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ ε := by
  induction n with
  | zero => simpa using hε
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact cong_mul hε ha (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb) h ih
theorem mem_span (k : ℕ) (x : Ol l) :
    x ∈ Ideal.span {((l : Ol l)) ^ k} ↔ ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ k := by
  have hl : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    have hc := (DworkFamily.G.DworkRationalTraces.mem_integers_iff_norm_le_one₁₅ l (c : Ql l)).1 c.2
    push_cast
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) hc
  · intro h
    have hc : (x : Ql l) / (l : Ql l) ^ k ∈ Ol l := by
      rw [DworkFamily.G.DworkRationalTraces.mem_integers_iff_norm_le_one₁₅, norm_div, norm_pow]
      exact div_le_one_of_le₀ h (by positivity)
    refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
    push_cast
    field_simp
theorem norm_charpoly_coeff_sub_le {m k : ℕ} (M M₀ : Matrix (Fin m) (Fin m) (Ol l))
    (h : ∀ i j, ‖((M i j : Ql l)) - (M₀ i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ k) (n : ℕ) :
    ‖((M.charpoly.coeff n : Ol l) : Ql l) - (M₀.charpoly.coeff n : Ol l)‖ ≤ ‖(l : Ql l)‖ ^ k := by
  set I := Ideal.span {((l : Ol l)) ^ k}
  have e : M.map (Ideal.Quotient.mk I) = M₀.map (Ideal.Quotient.mk I) := by
    ext i j
    simp only [Matrix.map_apply]
    exact Ideal.Quotient.eq.2 ((mem_span k _).2 (by simpa using h i j))
  have e2 := congrArg (fun N => (Matrix.charpoly N).coeff n) e
  simp only [Matrix.charpoly_map, Polynomial.coeff_map] at e2
  have := (mem_span k _).1 (Ideal.Quotient.eq.1 e2)
  simpa using this
theorem nat_cong {k ℓ ℓ₀ : ℕ} (h : (l : ℤ) ^ k ∣ (ℓ : ℤ) - ℓ₀) : ‖(ℓ : Ql l) - ℓ₀‖ ≤ ‖(l : Ql l)‖ ^ k := by
  obtain ⟨t, ht⟩ := h
  have e : (ℓ : Ql l) - ℓ₀ = (l : Ql l) ^ k * (t : Ql l) := by
    have := congrArg (fun z : ℤ => (z : Ql l)) ht
    push_cast at this; exact this
  rw [e, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one _ _)
end CharpolyCongruence
end AutomorphicCohomology
end
end
