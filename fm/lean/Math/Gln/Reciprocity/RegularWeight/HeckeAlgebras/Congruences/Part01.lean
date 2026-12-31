import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.TranslatesAndDiamonds
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.TaylorWilesPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Congruences.LyingOver
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.AbstractCongruence
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionToGalois
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Congruences.FrobeniusTrace
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.BorderedDeterminant
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.FiniteFieldPowerResidues
section
open Polynomial
namespace AutomorphicCohomology
namespace NRCRlA
variable {R : Type*} [CommRing R]

theorem trace_pow_sub_eq {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Nontrivial R]
    (M : Matrix n n R) (Z : Matrix n' n' R) (h : M.charpoly = Z.charpoly) :
    ∀ k, (M ^ k).trace = (Z ^ k).trace := by
  have hd : Fintype.card n = Fintype.card n' := by
    rw [← Matrix.charpoly_natDegree_eq_dim M, ← Matrix.charpoly_natDegree_eq_dim Z, h]
  set d := Fintype.card n with hdd
  have hcd : M.charpoly.coeff d = 1 := by
    have := (Matrix.charpoly_monic M).leadingCoeff
    rwa [Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim] at this
  have hc0 : ∀ i, d < i → M.charpoly.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Matrix.charpoly_natDegree_eq_dim]; exact hi)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, Matrix.trace_one]; rw [← hdd, hd]
  by_cases hkd : k ≤ d
  · obtain ⟨L1, h1⟩ := WeightedShifting.NewtonIdentitiesCharpoly.newton_charpoly M (d - k)
    obtain ⟨L2, h2⟩ := WeightedShifting.NewtonIdentitiesCharpoly.newton_charpoly Z (d - k)
    have e1 := h1 (max (max L1 L2) k) (by omega)
    have e2 := h2 (max (max L1 L2) k) (by omega)
    rw [← h, ← hd] at e2
    rw [← hdd] at e1
    have e3 : ∑ i ∈ Finset.range (max (max L1 L2) k), M.charpoly.coeff (d - k + 1 + i) *
        ((M ^ (i + 1)).trace - (Z ^ (i + 1)).trace) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      linear_combination e1 - e2
    rw [Finset.sum_eq_single (k - 1)] at e3
    · rw [show d - k + 1 + (k - 1) = d by omega, hcd, one_mul, show k - 1 + 1 = k by omega] at e3
      exact sub_eq_zero.1 e3
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · rw [ih (i + 1) (by omega), sub_self, mul_zero]
      · rw [hc0 _ (by omega), zero_mul]
    · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
  · have cM := Matrix.aeval_self_charpoly M
    have cZ := Matrix.aeval_self_charpoly Z
    rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim] at cM cZ
    rw [← h, ← hd] at cZ
    have tM := congrArg (fun A => (M ^ (k - d) * A).trace) cM
    have tZ := congrArg (fun A => (Z ^ (k - d) * A).trace) cZ
    simp only [Finset.mul_sum, Matrix.mul_smul, ← pow_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_zero, Matrix.trace_zero] at tM tZ
    have e3 : ∑ i ∈ Finset.range (d + 1), M.charpoly.coeff i *
        ((M ^ (k - d + i)).trace - (Z ^ (k - d + i)).trace) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      linear_combination tM - tZ
    rw [Finset.sum_eq_single d] at e3
    · rw [hcd, one_mul, show k - d + d = k by omega] at e3
      exact sub_eq_zero.1 e3
    · intro i hi hne
      have : i < d := by have := Finset.mem_range.1 hi; omega
      rw [ih (k - d + i) (by omega), sub_self, mul_zero]
    · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn

theorem trace_pow_eq {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (M : Matrix n n R) (Z : Matrix n' n' R) (h : M.charpoly = Z.charpoly) (k : ℕ) :
    (M ^ k).trace = (Z ^ k).trace := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · exact trace_pow_sub_eq M Z h k

theorem trace_pow_of_charpoly {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    (M : Matrix n n R) (a : ι → R) (h : M.charpoly = ∏ s, (X - C (a s))) (k : ℕ) :
    (M ^ k).trace = ∑ s, a s ^ k := by
  rw [trace_pow_eq M (Matrix.diagonal a) (by rw [h, Matrix.charpoly_diagonal]) k, Matrix.diagonal_pow,
    Matrix.trace_diagonal]
  rfl

end NRCRlA
end AutomorphicCohomology
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open WeightedShifting
namespace NRCRjSt

def FldPt : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (N : ℕ)
  (S : Finset (Pl F)) (J : Type) [Fintype J] (Y : J → GPt p ι E₀ N S) (κ : Type) [Finite κ] (c : κ → Ol p),
  ∃ E'' : Cf p, FiniteDimensional ℚ_[p] E'' ∧ (∀ y, ∀ g ∈ Gal F, (AutomorphyLiftingStatement.gen (Y y).r g).val.trace ∈ E'') ∧
    ∀ k, (c k : Ql p) ∈ E''

def DFr {F : Fld} [NumberField F] [IsCMField F] (E₀ : Fld) (S : Finset (Pl F)) : Set G :=
  {d | ∃ (w : Pl F) (P : Ideal Zb) (φ : G), w ∉ S ∧ cP w ∉ S ∧ cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧ UnitarySimilitudeShimura.SplitE E₀ (cP w) ∧
    TameTaylorWilesSystems.Ov w P ∧ IsFrob F P φ ∧ d = φ⁻¹}

def DenseD : Prop := FrobAp → ∀ (F : Fld) [NumberField F] [IsCMField F] (E₀ : Fld) (S : Finset (Pl F)), UnitarySimilitudeShimura.Base F E₀ →
  DFr E₀ S ⊆ (Gal F : Set G) ∧ (Gal F : Set G) ⊆ closure (DFr E₀ S)

def TauR : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Fld) [NumberField F] [IsCMField F] (E₀ : Fld) (χ : G →* ℤ_[p]ˣ)
  (S : Finset (Pl F)) (K : ℕ) (E' : Cf p) (j : ℤ) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
  (κ : G → (FramedDeformation.Trc E' K)ˣ) (J : Type) [Fintype J] (f : J → G → Ol p) (τ : G → FramedDeformation.Trc E' K) (N : ℕ),
  FrobAp → UnitarySimilitudeShimura.Base F E₀ → IsCyc F χ → Trip F χ ρ ρ₂ κ → (∀ y, ContinuousOn (fun g => (f y g : Ql p)) (Gal F)) →
  (∀ g ∈ Gal F, ∀ g' ∈ Gal F, (∀ y, Cg p N (f y g) (f y g')) → τ g = τ g') →
  (∀ d ∈ DFr E₀ S, τ d = (ρ d).trace * (κ d ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) +
    (ρ₂ d).trace * (κ d ^ (-j) : (FramedDeformation.Trc E' K)ˣ)) →
  ∀ g ∈ Gal F, τ g = (ρ g).trace * (κ g ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) + (ρ₂ g).trace * (κ g ^ (-j) : (FramedDeformation.Trc E' K)ˣ)

def SatOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Fld) [NumberField F] [IsCMField F] (χ : G →* ℤ_[p]ˣ)
  (S : Finset (Pl F)) (K : ℕ) (E E' : Cf p) (hE : E ≤ E') (j : ℤ) (κ : G → (FramedDeformation.Trc E' K)ˣ)
  (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (w : Pl F) (hw : w ∉ S ∧ cP w ≠ w) (P : Ideal Zb) (φ : G)
  (h1 : 1 < 2 * m + 1), OkS p S → IsCyc F χ →
  (∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = sQ χ g) → IsIntegersAlgebraMap hE x → cP w ∉ S →
  TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
  x (SatakeCoefficientField.sE E m S j ((⟨w, hw.1, hw.2⟩, ⟨1, h1⟩) : UnitaryTraceFormula.Ix (2 * m) S)) =
    xv x w true 1 * (κ φ⁻¹ ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) + xv x (cP w) false 1 * (κ φ⁻¹ ^ (-j) : (FramedDeformation.Trc E' K)ˣ)

def ClearD : Prop := ∀ (R : Type) [CommRing R] (A B : Type) [Fintype B] (u : B → MvPolynomial A R)
  (Q : MvPolynomial (A ⊕ B) R), ∃ (n : ℕ) (P : MvPolynomial A R), ∀ (T : Type) [CommRing T] (e : MvPolynomial A R →+* T)
    (v : B → Tˣ), (∀ b, e (u b) = v b) →
    e P = eval₂ (e.comp C) (Sum.elim (fun a => e (X a)) fun b => (((v b)⁻¹ : Tˣ) : T)) Q * ∏ b, (v b : T) ^ n

end NRCRjSt
end AutomorphicCohomology
end
end
section
open MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace NRCRjC

theorem clearD : NRCRjSt.ClearD := by
  intro R _ A B _ u Q
  induction Q using MvPolynomial.induction_on with
  | C r => exact ⟨0, C r, fun T _ e v hv => by simp⟩
  | add Q₁ Q₂ h₁ h₂ =>
    obtain ⟨n₁, P₁, hP₁⟩ := h₁
    obtain ⟨n₂, P₂, hP₂⟩ := h₂
    refine ⟨n₁ + n₂, P₁ * (∏ b, u b ^ n₂) + P₂ * ∏ b, u b ^ n₁, fun T _ e v hv => ?_⟩
    rw [map_add, map_mul, map_mul, map_prod, map_prod, hP₁ T e v hv, hP₂ T e v hv, eval₂_add]
    simp only [map_pow, hv, pow_add, Finset.prod_mul_distrib]
    ring
  | mul_X Q₀ a h =>
    obtain ⟨n, P, hP⟩ := h
    cases a with
    | inl a =>
      refine ⟨n, P * X a, fun T _ e v hv => ?_⟩
      rw [map_mul, hP T e v hv, eval₂_mul, eval₂_X]
      simp only [Sum.elim_inl]
      ring
    | inr b =>
      refine ⟨n + 1, P * ∏ b' ∈ Finset.univ.erase b, u b', fun T _ e v hv => ?_⟩
      rw [map_mul, hP T e v hv, map_prod, eval₂_mul, eval₂_X]
      simp only [Sum.elim_inr, hv]
      have key : ∏ b', (v b' : T) ^ (n + 1) = (v b : T) * (∏ b' ∈ Finset.univ.erase b, (v b' : T)) *
          ∏ b', (v b' : T) ^ n := by
        have h1 : ∏ b', (v b' : T) ^ (n + 1) = (∏ b', (v b' : T) ^ n) * ∏ b', (v b' : T) := by
          rw [← Finset.prod_mul_distrib]; simp [pow_succ]
        rw [h1, ← Finset.mul_prod_erase _ (fun b' => (v b' : T)) (Finset.mem_univ b)]
        ring
      rw [key]
      have hu : (((v b)⁻¹ : Tˣ) : T) * (v b : T) = 1 := Units.inv_mul (v b)
      linear_combination (-(eval₂ (e.comp C) (Sum.elim (fun a => e (X a)) fun b => (((v b)⁻¹ : Tˣ) : T)) Q₀ *
        (∏ b' ∈ Finset.univ.erase b, (v b' : T)) * ∏ b', (v b' : T) ^ n)) * hu

lemma prod_le_zero {M : Type} [CommMonoid M] {m : ℕ} (t : Fin m → M) (a : Fin m) (ha : (a : ℕ) = 0) :
    ∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ a), t b = t a := by
  have : (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ a) = {a} := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
  rw [this, Finset.prod_singleton]

lemma prod_le_succ {M : Type} [CommMonoid M] {m : ℕ} (t : Fin m → M) (a : Fin m) (ha : 0 < (a : ℕ)) :
    ∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ a), t b =
      t a * ∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ (⟨(a : ℕ) - 1, by omega⟩ : Fin m)), t b := by
  have : (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ a) =
      insert a ((Finset.univ : Finset (Fin m)).filter (fun b => b ≤ (⟨(a : ℕ) - 1, by omega⟩ : Fin m))) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
  rw [this, Finset.prod_insert]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, not_le]
  omega

lemma tri (a : ℕ) : (a + 1) * a / 2 = a + a * (a - 1) / 2 := by
  rcases a with _ | n
  · simp
  · have h : (n + 1 + 1) * (n + 1) = (n + 1) * n + (n + 1) * 2 := by ring
    rw [h, Nat.add_mul_div_right _ _ two_pos, Nat.add_sub_cancel]
    ring

lemma trace_gen {m : ℕ} {p : ℕ} [Fact p.Prime] (r : Rep m (Ol p)) (g : CharactersWithLocalConditions.G) :
    (((r g).val.trace : Ol p) : Ql p) = (AutomorphyLiftingStatement.gen r g).val.trace := by
  simp [AutomorphyLiftingStatement.gen, Matrix.trace]

end NRCRjC
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open WeightedShifting
namespace NRCRjD
variable {F : _root_.CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

abbrev TWv (q m : ℕ) : Type := (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))

abbrev Wt (E₀ : _root_.CharactersWithLocalConditions.Fld) (S : Finset (_root_.AdelicSymplecticBasics.Pl F)) : Type := {w : _root_.AdelicSymplecticBasics.Pl F // w ∉ S ∧ _root_.UnitaryLift.cP w ∉ S ∧ _root_.UnitaryLift.cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧
  UnitarySimilitudeShimura.SplitE E₀ (_root_.UnitaryLift.cP w) ∧ ∃ (P : Ideal _root_.CharactersWithLocalConditions.Zb) (φ : _root_.CharactersWithLocalConditions.G), TameTaylorWilesSystems.Ov w P ∧ _root_.CharactersWithLocalConditions.IsFrob F P φ}

def toIx {E₀ : _root_.CharactersWithLocalConditions.Fld} {S : Finset (_root_.AdelicSymplecticBasics.Pl F)} (m : ℕ) (hm : 0 < m) (v : _root_.AutomorphicCohomology.NRCRjD.Wt E₀ S) : _root_.UnitaryTraceFormula.Ix (2 * m) S :=
  (⟨v.1, v.2.1, v.2.2.2.1⟩, ⟨1, by omega⟩)

def ixI {E₀ : _root_.CharactersWithLocalConditions.Fld} {S : Finset (_root_.AdelicSymplecticBasics.Pl F)} (m q : ℕ) (hm : 0 < m) : _root_.AutomorphicCohomology.NRCRjD.Wt E₀ S ⊕ TWv q m → _root_.UnitaryTraceFormula.Ix (2 * m) S ⊕ TWv q m :=
  _root_.Sum.map (toIx m hm) _root_.id

variable (E : Cf p) (m : ℕ) (hm : 0 < m) (S : Finset (_root_.AdelicSymplecticBasics.Pl F)) (j : ℤ) (E₀ : _root_.CharactersWithLocalConditions.Fld) (q : ℕ) (wq : Fin q → _root_.AdelicSymplecticBasics.Pl F)

def sig : _root_.AutomorphicCohomology.NRCRjD.Wt E₀ S ⊕ TWv q m → MvPolynomial (IxG m S ⊕ TWv q m) (OE E) :=
  _root_.Sum.elim (fun v => rename Sum.inl (_root_.AutomorphicCohomology.SatakeCoefficientField.sE E m S j (toIx m hm v)))
    (_root_.Sum.elim (fun z => _root_.MvPolynomial.X (_root_.Sum.inr (Sum.inl z)))
      (_root_.Sum.elim (fun z => _root_.MvPolynomial.C (_root_.AutomorphicCohomology.SatakeCoefficientField.qE E (wq z.1) ((((z.2 : ℕ) + 1) * m : ℕ) + j * (((z.2 : ℕ) + 1 : ℕ) : ℤ))) *
          _root_.MvPolynomial.X (_root_.Sum.inr (_root_.Sum.inr (Sum.inl z))))
        (fun z => _root_.MvPolynomial.C (_root_.AutomorphicCohomology.SatakeCoefficientField.qE E (wq z.1) ((((z.2 : ℕ) * m : ℕ) : ℤ) + j * ((z.2 : ℕ) : ℤ))) *
          _root_.MvPolynomial.X (_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr z))))))

lemma map_sig (Q' : MvPolynomial (_root_.AutomorphicCohomology.NRCRjD.Wt E₀ S ⊕ TWv q m) (OE E)) :
    (bind₁ (sig E m hm S j E₀ q wq) Q').map (integersInclusion E) =
      satakeTaylorWiles p m q S wq j (rename (ixI m q hm) (Q'.map (integersInclusion E))) := by
  have h : (_root_.MvPolynomial.map (integersInclusion E)).comp (bind₁ (sig E m hm S j E₀ q wq)).toRingHom =
      (satakeTaylorWiles p m q S wq j).toRingHom.comp ((rename (ixI (E₀ := E₀) m q hm)).toRingHom.comp (_root_.MvPolynomial.map (integersInclusion E))) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · rintro (v | z | z | z)
      · simp [sig, ixI, satakeTaylorWiles, map_rename, _root_.AutomorphicCohomology.SatakeCoefficientField.map_sE]
      · simp [sig, ixI, satakeTaylorWiles]
      · simp [sig, ixI, satakeTaylorWiles, _root_.AutomorphicCohomology.SatakeCoefficientField.integersInclusion_qE]
      · simp [sig, ixI, satakeTaylorWiles, _root_.AutomorphicCohomology.SatakeCoefficientField.integersInclusion_qE]
  exact congrArg (fun f => f Q') h

lemma sig_supp (i : _root_.AutomorphicCohomology.NRCRjD.Wt E₀ S ⊕ TWv q m) : sig E m hm S j E₀ q wq i ∈ supported (OE E) {s | SpQ E₀ s} := by
  have hC : ∀ o : OE E, (_root_.MvPolynomial.C o : MvPolynomial (IxG m S ⊕ TWv q m) (OE E)) ∈ supported (OE E) {s | SpQ E₀ s} :=
    fun o => by simpa using (supported (OE E) {s | SpQ E₀ s}).algebraMap_mem o
  rcases i with v | z | z | z
  · have h := _root_.AutomorphicCohomology.SatakeCoefficientField.satE_supp E m S j E₀ (_root_.MvPolynomial.X (⟨toIx m hm v, v.2.2.2.2.1, v.2.2.2.2.2.1⟩ : _root_.AutomorphicCohomology.SatakeCoefficientField.SpI m S E₀))
    rw [_root_.AutomorphicCohomology.SatakeCoefficientField.satE_X] at h
    rw [mem_supported]
    intro s hs
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hs)
    exact (mem_supported.1 h) hs'
  · exact (X_mem_supported).2 trivial
  · exact mul_mem (hC _) ((X_mem_supported).2 trivial)
  · exact mul_mem (hC _) ((X_mem_supported).2 trivial)

lemma bind_supp (Q' : MvPolynomial (_root_.AutomorphicCohomology.NRCRjD.Wt E₀ S ⊕ TWv q m) (OE E)) :
    bind₁ (sig E m hm S j E₀ q wq) Q' ∈ supported (OE E) {s | SpQ E₀ s} := by
  induction Q' using MvPolynomial.induction_on with
  | C o => rw [bind₁_C_right]; simpa using (supported (OE E) {s | SpQ E₀ s}).algebraMap_mem o
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P v hP => rw [map_mul, bind₁_X_right]; exact mul_mem hP (sig_supp E m hm S j E₀ q wq v)

lemma kill {ι : _root_.AutomorphyLiftingStatement.Ql p ≃+* ℂ} {Ew : ℕ} {φ τ : Fin q → _root_.CharactersWithLocalConditions.G} {J : Type} (Xq : J → TaylorWilesGaloisPoint p ι E₀ (2 * m) q m Ew S wq φ τ)
    {E' : Cf p} {K : ℕ} (x : MvPolynomial (IxG m S ⊕ TWv q m) (OE E) →+* _root_.FramedDeformation.Trc E' K)
    (hk : _root_.WeightedShifting.KillP (SpQ E₀) x ((vanishingIdealTaylorWiles Xq).map (satakeTaylorWiles p m q S wq j)))
    (Q' : MvPolynomial (_root_.AutomorphicCohomology.NRCRjD.Wt E₀ S ⊕ TWv q m) (OE E))
    (hQ : ∀ y, eval₂ (integersInclusion E) ((Xq y).evQ ∘ ixI m q hm) Q' = 0) :
    x (bind₁ (sig E m hm S j E₀ q wq) Q') = 0 := by
  refine hk _ (fun s hs => (mem_supported.1 (bind_supp E m hm S j E₀ q wq Q')) hs) ?_
  rw [map_sig]
  refine Ideal.mem_map_of_mem _ ?_
  simp only [vanishingIdealTaylorWiles, Ideal.mem_iInf, RingHom.mem_ker]
  intro y
  rw [eval_rename, eval_map]
  exact hQ y

end NRCRjD
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open WeightedShifting
namespace NRCRjE
variable {p : ℕ} [Fact p.Prime]

def zO (E : Cf p) : ℤ_[p] →+* OE E := ((algebraMap ℚ_[p] (Ql p)).comp PadicInt.Coe.ringHom).codRestrict _
  fun z => Subring.mem_inf.2 ⟨E.algebraMap_mem _, UnitarySimilitudeShimura.Cl.mem_Ol.2 (by
    change ‖algebraMap ℚ_[p] (Ql p) z‖ ≤ 1
    rw [norm_algebraMap']; exact PadicInt.norm_le_one _)⟩

lemma zO_coe (E : Cf p) (z : ℤ_[p]) : ((zO E z : OE E) : Ql p) = algebraMap ℤ_[p] (Ql p) z := rfl

lemma incO_zO {E E' : Cf p} (hE : E ≤ E') (z : ℤ_[p]) : NormFunctor.incO hE (zO E z) = zO E' z := Subtype.ext rfl

variable {F : Fld} [NumberField F] [IsCMField F]

lemma incO_qE {E E' : Cf p} (hE : E ≤ E') (w : Pl F) (n : ℤ) : NormFunctor.incO hE (SatakeCoefficientField.qE E w n) = SatakeCoefficientField.qE E' w n :=
  Subtype.ext rfl

lemma mk_qE1 {E' : Cf p} {K : ℕ} (w : Pl F) (hq : ((Ideal.absNorm w.asIdeal : ℕ) : FramedDeformation.Trc E' K) = 1) :
    NormFunctor.mkT E' K (SatakeCoefficientField.qE E' w 1) = 1 := by
  by_cases h : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : Ol p)
  · have : SatakeCoefficientField.qE E' w 1 = ((Ideal.absNorm w.asIdeal : ℕ) : OE E') := by
      apply Subtype.ext; simp [SatakeCoefficientField.qE, qu, h]
    rw [this, map_natCast, hq]
  · have : SatakeCoefficientField.qE E' w 1 = 1 := by
      apply Subtype.ext; simp [SatakeCoefficientField.qE, qu, h]
    rw [this, map_one]

lemma mk_qE {E' : Cf p} {K : ℕ} (w : Pl F) (hq : ((Ideal.absNorm w.asIdeal : ℕ) : FramedDeformation.Trc E' K) = 1) (n : ℤ) :
    NormFunctor.mkT E' K (SatakeCoefficientField.qE E' w n) = 1 := by
  have hmul : ∀ a b : ℤ, SatakeCoefficientField.qE E' w (a + b) = SatakeCoefficientField.qE E' w a * SatakeCoefficientField.qE E' w b := fun a b => by
    apply Subtype.ext; simp [SatakeCoefficientField.qE, zpow_add]
  have h0 : SatakeCoefficientField.qE E' w 0 = 1 := by apply Subtype.ext; simp [SatakeCoefficientField.qE]
  induction n using Int.induction_on with
  | zero => rw [h0, map_one]
  | succ k ih => rw [hmul, map_mul, ih, mk_qE1 w hq, one_mul]
  | pred k ih =>
    have := congrArg (NormFunctor.mkT E' K) (hmul (-(k : ℤ) - 1) 1)
    rw [show -(k : ℤ) - 1 + 1 = -k by ring, map_mul, ih, mk_qE1 w hq, mul_one] at this
    exact this.symm

lemma tel {M : Type} [CommRing M] {m : ℕ} (c : Mˣ) (t : Fin m → M) (a : Fin m) (ha : 0 < (a : ℕ)) :
    ((c ^ (((a : ℕ) : ℤ)) : Mˣ) : M) * (((c⁻¹ ^ (((a : ℕ) + 1) * (a : ℕ) / 2) : Mˣ) : M) *
      ∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ a), t b) =
    t a * (((c⁻¹ ^ ((((a : ℕ) - 1 : ℕ) + 1) * ((a : ℕ) - 1) / 2) : Mˣ) : M) *
      ∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ (⟨(a : ℕ) - 1, by omega⟩ : Fin m)), t b) := by
  rw [NRCRjC.prod_le_succ t a ha]
  have e : ((a : ℕ) + 1) * (a : ℕ) / 2 = (a : ℕ) + (((a : ℕ) - 1 : ℕ) + 1) * ((a : ℕ) - 1) / 2 := by
    rw [NRCRjC.tri, show ((a : ℕ) - 1 : ℕ) + 1 = (a : ℕ) by omega]
  rw [e, pow_add, zpow_natCast]
  have hc : ((c ^ (a : ℕ) : Mˣ) : M) * ((c⁻¹ ^ (a : ℕ) : Mˣ) : M) = 1 := by
    rw [← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
  simp only [Units.val_mul]
  linear_combination (t a * ((c⁻¹ ^ ((((a : ℕ) - 1 : ℕ) + 1) * ((a : ℕ) - 1) / 2) : Mˣ) : M) *
    ∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ (⟨(a : ℕ) - 1, by omega⟩ : Fin m)), t b) * hc

end NRCRjE
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open WeightedShifting
namespace NRCRjF
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

def sT (E : Cf p) (q m : ℕ) (wq : Fin q → Pl F) : ((Gal F) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) →
    MvPolynomial (((Gal F) ⊕ NRCRjD.TWv q m) ⊕ (Fin q × Fin m)) (OE E) :=
  Sum.elim (fun g => X (Sum.inl (Sum.inl g)))
    (Sum.elim (fun z => X (Sum.inl (Sum.inr (Sum.inl z))))
      (Sum.elim (fun z => if h : 0 < (z.2 : ℕ) then C (SatakeCoefficientField.qE E (wq z.1) ((z.2 : ℕ) : ℤ)) *
          X (Sum.inl (Sum.inr (Sum.inr (Sum.inl z)))) * X (Sum.inr (z.1, ⟨(z.2 : ℕ) - 1, by omega⟩))
        else X (Sum.inl (Sum.inr (Sum.inr (Sum.inl z)))))
        (fun z => X (Sum.inl (Sum.inr (Sum.inr (Sum.inr z)))))))

lemma evalQ1 (E : Cf p) (q m : ℕ) (wq : Fin q → Pl F) {T : Type} [CommRing T]
    (e : MvPolynomial ((Gal F) ⊕ NRCRjD.TWv q m) (OE E) →+* T) (vi : Fin q × Fin m → T)
    (Q : MvPolynomial ((Gal F) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) ℤ_[p]) :
    eval₂ (e.comp C) (Sum.elim (fun a => e (X a)) vi) (bind₁ (sT E q m wq) (Q.map (NRCRjE.zO E))) =
      eval₂ ((e.comp C).comp (NRCRjE.zO E)) (fun i => eval₂ (e.comp C) (Sum.elim (fun a => e (X a)) vi) (sT E q m wq i)) Q := by
  have h := eval₂Hom_bind₁ (e.comp C) (Sum.elim (fun a => e (X a)) vi) (sT E q m wq) (Q.map (NRCRjE.zO E))
  simp only [coe_eval₂Hom] at h
  rw [h, eval₂_map]

lemma exW {E₀ : Fld} {S : Finset (Pl F)} {d : G} (h : d ∈ NRCRjSt.DFr E₀ S) :
    ∃ (v : NRCRjD.Wt E₀ S) (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov v.1 P ∧ IsFrob F P φ ∧ d = φ⁻¹ := by
  obtain ⟨w, P, φ, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
  exact ⟨⟨w, h1, h2, h3, h4, h5, P, φ, h6, h7⟩, P, φ, h6, h7, rfl⟩

def vOf {E₀ : Fld} {S : Finset (Pl F)} (q m : ℕ) (w₀ : NRCRjD.Wt E₀ S) (d : G) : NRCRjD.Wt E₀ S ⊕ NRCRjD.TWv q m :=
  if h : d ∈ NRCRjSt.DFr E₀ S then Sum.inl (exW h).choose else Sum.inl w₀

lemma tval {M T : Type} [CommRing M] [CommRing T] (ψ : M →+* T) {m : ℕ} (c : Mˣ) (tt : Fin m → M) (a : Fin m)
    (ha : 0 < (a : ℕ)) (V : Tˣ) (hV : (V : T) = ψ (((c⁻¹ ^ ((((a : ℕ) - 1 : ℕ) + 1) * ((a : ℕ) - 1) / 2) : Mˣ) : M) *
      ∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ (⟨(a : ℕ) - 1, by omega⟩ : Fin m)), tt b)) :
    ψ ((c ^ (((a : ℕ) : ℤ)) : Mˣ) : M) * ψ (((c⁻¹ ^ (((a : ℕ) + 1) * (a : ℕ) / 2) : Mˣ) : M) *
      ∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ a), tt b) * ((V⁻¹ : Tˣ) : T) = ψ (tt a) := by
  rw [← map_mul, NRCRjE.tel c tt a ha, map_mul, ← hV, mul_assoc, Units.mul_inv, mul_one]

lemma tval0 {M : Type} [CommRing M] {m : ℕ} (c : Mˣ) (tt : Fin m → M) (a : Fin m) (ha : ¬ 0 < (a : ℕ)) :
    ((c⁻¹ ^ (((a : ℕ) + 1) * (a : ℕ) / 2) : Mˣ) : M) * ∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ a), tt b
      = tt a := by
  have h0 : (a : ℕ) = 0 := by omega
  rw [NRCRjC.prod_le_zero tt a h0, h0]; simp

end NRCRjF
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open WeightedShifting
namespace NRCRjG

theorem cyclotomicTwistDirectSum_of (hFl : NRCRjSt.FldPt) (hDn : NRCRjSt.DenseD) (hTa : NRCRjSt.TauR) (hSa : NRCRjSt.SatOne) : CyclotomicTwistDirectSumReduction := by
  intro hClo hFr p _ m F _ _ ι E₀ χ S q Ew wq φ τq K E E' hE x J _ Xq j ρ ρ₂ κ t δ b2 hm hB hfd hcyc hOk hwq hlin hkill
    htrip htrid htu hδ hU hb2 Q hQ u hu
  obtain ⟨w₀, P₀, φ₀, h01, h02, h03, h04, h05, h06, h07, -⟩ := hFr F E₀ F S 1 hB inferInstance (one_mem _)
  let W0 : NRCRjD.Wt E₀ S := ⟨w₀, h01, h02, h03, h04, h05, P₀, φ₀, h06, h07⟩
  let x' : MvPolynomial (NRCRjD.Wt E₀ S ⊕ NRCRjD.TWv q m) (OE E) →+* FramedDeformation.Trc E' K :=
    x.comp (bind₁ (NRCRjD.sig E m hm S j E₀ q wq)).toRingHom
  let b : J → NRCRjD.Wt E₀ S ⊕ NRCRjD.TWv q m → Ol p := fun y => (Xq y).evQ ∘ NRCRjD.ixI m q hm
  let f : J → G → Ol p := fun y g => ((Xq y).r g).val.trace
  let v := NRCRjF.vOf (E₀ := E₀) (S := S) q m W0
  obtain ⟨E'', hfd'', htr, hc⟩ := hFl p F ι E₀ (2 * m) S J (fun y => (Xq y).toGPt) (J × NRCRjD.TWv q m)
    (fun k => (Xq k.1).evQ (Sum.inr k.2))
  have hb : ∀ y i, (b y i : Ql p) ∈ E'' := by
    rintro y (w | k)
    · obtain ⟨P, φ', hP, hφ⟩ := w.2.2.2.2.2.2
      have h := HeckeEigenvalueFrobeniusTrace.trB (Xq y).toGPt (by omega : 0 < 2 * m) (w := w.1) ⟨w.2.1, w.2.2.2.1⟩ ⟨1, by omega⟩ rfl
        w.2.2.2.2.1 hP hφ
      show (((Xq y).b (NRCRjD.toIx m hm w) : Ol p) : Ql p) ∈ E''
      rw [show NRCRjD.toIx m hm w = ((⟨w.1, w.2.1, w.2.2.2.1⟩, ⟨1, by omega⟩) : UnitaryTraceFormula.Ix (2 * m) S) from rfl, h]
      exact htr y _ (inv_mem hφ.1)
    · exact hc (y, k)
  have hcont : ∀ y, ContinuousOn (fun g => (f y g : Ql p)) (Gal F) := fun y =>
    ((continuous_id.matrix_trace).comp_continuousOn (Xq y).at'.1.2).congr fun g _ => NRCRjC.trace_gen _ g
  obtain ⟨hDsub, hDcl⟩ := hDn hFr F E₀ S hB
  have hfb : ∀ y, ∀ d ∈ NRCRjSt.DFr E₀ S, f y d = b y (v d) := by
    intro y d hd
    have hv : v d = Sum.inl (NRCRjF.exW hd).choose := dif_pos hd
    obtain ⟨P, φ', hP, hφ, hd'⟩ := (NRCRjF.exW hd).choose_spec
    rw [hv]
    apply Subtype.ext
    have h := HeckeEigenvalueFrobeniusTrace.trB (Xq y).toGPt (by omega : 0 < 2 * m) (w := (NRCRjF.exW hd).choose.1)
      ⟨(NRCRjF.exW hd).choose.2.1, (NRCRjF.exW hd).choose.2.2.2.1⟩ ⟨1, by omega⟩ rfl (NRCRjF.exW hd).choose.2.2.2.2.1 hP hφ
    show (((Xq y).r d).val.trace : Ql p) = (((Xq y).b (NRCRjD.toIx m hm (NRCRjF.exW hd).choose) : Ol p) : Ql p)
    rw [NRCRjC.trace_gen]
    conv_lhs => rw [hd']
    exact h.symm
  have hxC : ∀ o, x' (C o) = NormFunctor.mkT E' K (NormFunctor.incO hE o) := fun o => by
    show x (bind₁ _ (C o)) = _
    rw [bind₁_C_right]; exact hlin o
  have hxk : ∀ Q' : MvPolynomial (NRCRjD.Wt E₀ S ⊕ NRCRjD.TWv q m) (OE E), (∀ y, eval₂ (integersInclusion E) (b y) Q' = 0) →
      x' Q' = 0 := fun Q' hQ' => NRCRjD.kill E m hm S j E₀ q wq Xq x hkill Q' hQ'
  obtain ⟨τ, hτD, ⟨N, hN⟩, hrel⟩ := hClo p E E' E'' hE K (NRCRjD.Wt E₀ S ⊕ NRCRjD.TWv q m) J (Gal F) b f
    (NRCRjSt.DFr E₀ S) v x' hfd hfd'' hb hcont hDsub hDcl hfb hxC hxk
  have hτR := hTa p m F E₀ χ S K E' j ρ ρ₂ κ J f τ N hFr hB hcyc htrip hcont hN (fun d hd => by
    obtain ⟨P, φ', hP, hφ, hd'⟩ := (NRCRjF.exW hd).choose_spec
    have hv : v d = Sum.inl (NRCRjF.exW hd).choose := dif_pos hd
    rw [hτD d hd, hv]
    have hw := (NRCRjF.exW hd).choose.2
    have hs := hSa p m F χ S K E E' hE j κ (x.comp (rename Sum.inl).toRingHom) (NRCRjF.exW hd).choose.1
      ⟨hw.1, hw.2.2.1⟩ P φ' (by omega) hOk hcyc htrip.hk (fun o => by
        show x (rename Sum.inl (C o)) = _
        rw [rename_C]; exact hlin o) hw.2.1 hP hφ
    have ht := htrid _ P φ' hw.1 hw.2.2.2.1 hP hφ
    show x (bind₁ _ (X (Sum.inl _))) = _
    rw [bind₁_X_right]
    conv_rhs => rw [hd']
    exact hs.trans ht)
  obtain ⟨n, P, hP⟩ := NRCRjC.clearD (OE E) ((Gal F) ⊕ NRCRjD.TWv q m) (Fin q × Fin m)
    (fun z => X (Sum.inr (Sum.inr (Sum.inl z)))) (bind₁ (NRCRjF.sT E q m wq) (Q.map (NRCRjE.zO E)))
  have hrel' := hrel (rename (Sum.map id Sum.inr) P) (by
    intro y
    rw [eval₂_rename]
    apply Subtype.ext
    simp only [ZeroMemClass.coe_zero]
    have hU1 : ∀ z : Fin q × Fin m, IsUnit ((((Xq y).evQ (Sum.inr (Sum.inr (Sum.inl z))) : Ol p) : Ql p)) := by
      intro z
      refine IsUnit.map (algebraMap (Ol p) (Ql p)) (IsUnit.mul (Units.isUnit _) ?_)
      exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun b _ => (Xq y).unit _)
    let ey : MvPolynomial ((Gal F) ⊕ NRCRjD.TWv q m) (OE E) →+* Ql p :=
      eval₂Hom ((algebraMap (Ol p) (Ql p)).comp (integersInclusion E))
        (fun a => ((Sum.elim (fun g : Gal F => f y g) (fun k => (Xq y).evQ (Sum.inr k)) a : Ol p) : Ql p))
    have h1 := hP (Ql p) ey (fun z => (hU1 z).unit) (fun z => by simp [ey])
    have h2 : ((eval₂ (integersInclusion E) (Sum.elim (fun g : Gal F => f y g) (b y) ∘ Sum.map id Sum.inr) P : Ol p) : Ql p) =
        ey P := by
      show algebraMap (Ol p) (Ql p) (eval₂ _ _ P) = _
      rw [hom_eval₂]
      simp only [ey, coe_eval₂Hom]
      congr 1
      funext a
      rcases a with g | k <;> rfl
    rw [h2, h1, NRCRjF.evalQ1]
    convert zero_mul _
    have h3 := hQ y
    rw [aeval_def] at h3
    convert h3 using 2
    · exact RingHom.ext fun z => by (try (simp only [ey, RingHom.comp_apply, coe_eval₂Hom, eval₂_C])); exact NRCRjE.zO_coe E z
    · funext i
      rcases i with g | z | z | z
      · simp [NRCRjF.sT, ey, f, NRCRjC.trace_gen]
      · simp [NRCRjF.sT, ey]; rfl
      · obtain ⟨i, a⟩ := z
        by_cases ha : 0 < (a : ℕ)
        · simp only [NRCRjF.sT, Sum.elim_inr, Sum.elim_inl, dif_pos ha, eval₂_mul, eval₂_C, eval₂_X, ey,
            RingHom.comp_apply, coe_eval₂Hom]
          exact NRCRjF.tval (algebraMap (Ol p) (Ql p)) (qu p (wq i)) (fun b => (Xq y).t (i, b)) a ha
            (hU1 (i, ⟨(a : ℕ) - 1, by omega⟩)).unit (by rw [IsUnit.unit_spec]; rfl)
        · simp only [NRCRjF.sT, Sum.elim_inr, Sum.elim_inl, dif_neg ha, eval₂_X, ey, coe_eval₂Hom]
          exact congrArg (fun o : Ol p => (o : Ql p)) (NRCRjF.tval0 (qu p (wq i)) (fun b => (Xq y).t (i, b)) a ha)
      · simp [NRCRjF.sT, ey]; rfl)
  rw [eval₂_rename] at hrel'
  have hunit : ∀ z : Fin q × Fin m, x' (X (Sum.inr (Sum.inr (Sum.inl z)))) =
      NormFunctor.mkT E' K (∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ z.2), t (z.1, b)) := by
    intro z
    show x (bind₁ _ (X _)) = _
    rw [bind₁_X_right]
    simp only [NRCRjD.sig, Sum.elim_inr, Sum.elim_inl]
    rw [map_mul, hlin, NRCRjE.incO_qE, NRCRjE.mk_qE _ (hwq _).2, one_mul, hU]
  have hunit' : ∀ z : Fin q × Fin m, IsUnit (x' (X (Sum.inr (Sum.inr (Sum.inl z))))) := fun z => by
    rw [hunit]
    exact IsUnit.map _ (Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun b _ => htu _))
  have hxq : ∀ (i : Fin q) (n : ℤ), x' (C (SatakeCoefficientField.qE E (wq i) n)) = 1 := fun i n => by
    rw [hxC, NRCRjE.incO_qE, NRCRjE.mk_qE _ (hwq _).2]
  let ex : MvPolynomial ((Gal F) ⊕ NRCRjD.TWv q m) (OE E) →+* FramedDeformation.Trc E' K :=
    eval₂Hom (x'.comp C) (Sum.elim (fun g : Gal F => τ g) (fun k => x' (X (Sum.inr k))))
  have h4 := hP (FramedDeformation.Trc E' K) ex (fun z => (hunit' z).unit) (fun z => by simp [ex])
  have h5 : ex P = 0 := by
    rw [← hrel']
    simp only [ex, coe_eval₂Hom]
    congr 1
    funext a
    rcases a with g | k <;> rfl
  rw [h5, NRCRjF.evalQ1] at h4
  have hpu : IsUnit (∏ b, ((((fun z => (hunit' z).unit) b) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) ^ n) :=
    Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun b _ => (Units.isUnit _).pow n)
  have h6 := (hpu.mul_left_eq_zero).1 h4.symm
  have h7 : NormFunctor.mkT E' K (eval₂ (NRCRjE.zO E') (Sum.elim (fun g : Gal F => u g) (Sum.elim δ (Sum.elim t b2))) Q) = 0 := by
    rw [← h6, hom_eval₂]
    congr 1
    · exact RingHom.ext fun z => by
        simp only [ex, RingHom.comp_apply, coe_eval₂Hom, eval₂_C]
        rw [hxC, NRCRjE.incO_zO]
    · funext i
      rcases i with g | z | z | z
      · simp only [Function.comp_apply, Sum.elim_inl, NRCRjF.sT, eval₂_X, ex, coe_eval₂Hom]
        rw [hτR _ g.2]; exact hu g
      · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, NRCRjF.sT, eval₂_X, ex, coe_eval₂Hom]
        show _ = x (bind₁ _ (X _))
        rw [bind₁_X_right]
        exact (hδ z).symm
      · obtain ⟨i, a⟩ := z
        by_cases ha : 0 < (a : ℕ)
        · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, NRCRjF.sT, dif_pos ha, eval₂_mul, eval₂_C,
            eval₂_X, ex, coe_eval₂Hom, RingHom.comp_apply, hxq, one_mul]
          rw [hunit (i, a)]
          have := NRCRjF.tval (NormFunctor.mkT E' K) (1 : (OE E')ˣ) (fun b => t (i, b)) a ha
            (hunit' (i, ⟨(a : ℕ) - 1, by omega⟩)).unit (by rw [IsUnit.unit_spec, hunit]; simp)
          simp only [one_zpow, inv_one, one_pow, Units.val_one, one_mul, map_one] at this
          convert this.symm using 3
        · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, NRCRjF.sT, dif_neg ha, eval₂_X, ex,
            coe_eval₂Hom, hunit]
          have := NRCRjF.tval0 (1 : (OE E')ˣ) (fun b => t (i, b)) a ha
          simp only [inv_one, one_pow, Units.val_one, one_mul] at this
          rw [this]
      · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, NRCRjF.sT, eval₂_X, ex, coe_eval₂Hom]
        show _ = x (bind₁ _ (X _))
        rw [bind₁_X_right]
        simp only [NRCRjD.sig, Sum.elim_inr]
        rw [map_mul, hlin, NRCRjE.incO_qE, NRCRjE.mk_qE _ (hwq _).2, one_mul, hb2]
  have h8 := (NormFunctor.CoefficientInclusionUnipotent.mk_eq_zero).1 h7
  show ‖_ - 0‖ ≤ _
  rw [sub_zero]
  convert h8 using 2
  rw [aeval_def]
  change _ = (OE E').subtype (eval₂ _ _ Q)
  rw [hom_eval₂]
  congr 1
  all_goals first | (funext i; rcases i with g | z | z | z <;> rfl) |
    exact (RingHom.ext fun z => (NRCRjE.zO_coe E' z).symm)

end NRCRjG
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace NRCRkSt
def LGqA : Prop := WeightedShifting.CyclotomicTwistDirectSum → WeightedShifting.NewtonPowerSumsCharpolyWithLoss → ∀ (p : ℕ) [Fact p.Prime] (m cΞ a : ℕ), 0 < m → ∃ Lq : ℕ, ∀ (F : _root_.CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F]
  (ι : _root_.AutomorphyLiftingStatement.Ql p ≃+* ℂ) (E₀ : _root_.CharactersWithLocalConditions.Fld) (χ : _root_.CharactersWithLocalConditions.G →* ℤ_[p]ˣ) (S : Finset (_root_.AdelicSymplecticBasics.Pl F)) (q Ew : ℕ) (w : Fin q → _root_.AdelicSymplecticBasics.Pl F) (φ τ : Fin q → _root_.CharactersWithLocalConditions.G)
  (Pq : Fin q → Ideal _root_.CharactersWithLocalConditions.Zb) (c : _root_.CharactersWithLocalConditions.G) (K : ℕ) (E E' : Cf p) (hE : E ≤ E')
  (x : MvPolynomial (IxG m S ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) (OE E) →+* _root_.FramedDeformation.Trc E' K)
  (J : Type) [Fintype J] (Xq : J → TaylorWilesGaloisPoint p ι E₀ (2 * m) q m Ew S w φ τ) (j : ℤ)
  (ρ ρ₂ : _root_.CharactersWithLocalConditions.G → Matrix (Fin m) (Fin m) (_root_.FramedDeformation.Trc E' K)) (κ : _root_.CharactersWithLocalConditions.G → (_root_.FramedDeformation.Trc E' K)ˣ) (t δ : Fin q × Fin m → OE E')
  (b2 : Fin q × Fin (m + 1) → OE E'),
  UnitarySimilitudeShimura.Base F E₀ → FiniteDimensional ℚ_[p] E → IsCyc F χ → OkS p S → AutomorphicRepresentationsGL.IsCx c → (∀ g ∈ _root_.CharactersWithLocalConditions.Gal F, c * g * c ∈ _root_.CharactersWithLocalConditions.Gal F) →
  (∀ i, (p : 𝓞 F) ∉ (w i).asIdeal ∧ TameTaylorWilesSystems.Ov (w i) (Pq i) ∧ _root_.CharactersWithLocalConditions.IsFrob F (Pq i) (φ i) ∧ τ i ∈ _root_.CharactersWithLocalConditions.Ine (Pq i) ⊓ _root_.CharactersWithLocalConditions.Gal F ∧
    (Ideal.absNorm (w i).asIdeal : _root_.FramedDeformation.Trc E' K) = 1) →
  IsIntegersAlgebraMap hE x → _root_.WeightedShifting.KillP (SpQ E₀) x ((vanishingIdealTaylorWiles Xq).map (satakeTaylorWiles p m q S w j)) → Trip F χ ρ ρ₂ κ →
  TrId E₀ S (fun v => _root_.WeightedShifting.xv (x.comp (rename Sum.inl).toRingHom) v true 1) (fun v => _root_.WeightedShifting.xv (x.comp (rename Sum.inl).toRingHom) (_root_.UnitaryLift.cP v) false 1)
    ρ ρ₂ κ j → TwistedPairSpanContainsPrimePow F a ρ ρ₂ κ j →
  (∀ z, IsUnit (t z)) → (∀ z, x (_root_.MvPolynomial.X (_root_.Sum.inr (Sum.inl z))) = NormFunctor.mkT E' K (δ z)) →
  (∀ z : Fin q × Fin m, x (_root_.MvPolynomial.X (_root_.Sum.inr (_root_.Sum.inr (Sum.inl z)))) =
    NormFunctor.mkT E' K (∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ z.2), t (z.1, b))) →
  (∀ z, x (_root_.MvPolynomial.X (_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr z)))) = NormFunctor.mkT E' K (b2 z)) →
  (∀ i, ‖(p : _root_.AutomorphyLiftingStatement.Ql p)‖ ^ cΞ ≤ ‖((xiQ (fun _ => (1 : OE E')) t i * crossQ Ew (fun _ => (1 : (OE E')ˣ)) t b2 i : OE E') : _root_.AutomorphyLiftingStatement.Ql p)‖) →
  (∀ i, ∃ A B : Polynomial (_root_.FramedDeformation.Trc E' K), A * (∏ s, (_root_.Polynomial.X - _root_.Polynomial.C (NormFunctor.mkT E' K (t (i, s))))) +
    B * (ρ₂ (φ i)⁻¹).charpoly = 1) →
  (∀ i, ∃ A B : Polynomial (_root_.FramedDeformation.Trc E' K), A * (∏ s, (_root_.Polynomial.C (NormFunctor.mkT E' K (t (i, s))) * _root_.Polynomial.X - 1)) +
    B * (ρ (c * (φ i)⁻¹ * c)).charpoly = 1) →
  ∀ L : ℕ, Lq ≤ L → ∀ i,
    (ρ (φ i)⁻¹).charpoly.map (truncationReduction₂ E' (_root_.Nat.sub_le K L)) =
      ∏ s, (_root_.Polynomial.X - _root_.Polynomial.C (NormFunctor.mkT E' (K - L) (t (i, s))))
def LGqB : Prop := WeightedShifting.CyclotomicTwistDirectSum → WeightedShifting.NewtonPowerSumsCharpolyWithLoss → ∀ (p : ℕ) [Fact p.Prime] (m cΞ a : ℕ), 0 < m → ∃ Lq : ℕ, ∀ (F : _root_.CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F]
  (ι : _root_.AutomorphyLiftingStatement.Ql p ≃+* ℂ) (E₀ : _root_.CharactersWithLocalConditions.Fld) (χ : _root_.CharactersWithLocalConditions.G →* ℤ_[p]ˣ) (S : Finset (_root_.AdelicSymplecticBasics.Pl F)) (q Ew : ℕ) (w : Fin q → _root_.AdelicSymplecticBasics.Pl F) (φ τ : Fin q → _root_.CharactersWithLocalConditions.G)
  (Pq : Fin q → Ideal _root_.CharactersWithLocalConditions.Zb) (c : _root_.CharactersWithLocalConditions.G) (K : ℕ) (E E' : Cf p) (hE : E ≤ E')
  (x : MvPolynomial (IxG m S ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) (OE E) →+* _root_.FramedDeformation.Trc E' K)
  (J : Type) [Fintype J] (Xq : J → TaylorWilesGaloisPoint p ι E₀ (2 * m) q m Ew S w φ τ) (j : ℤ)
  (ρ ρ₂ : _root_.CharactersWithLocalConditions.G → Matrix (Fin m) (Fin m) (_root_.FramedDeformation.Trc E' K)) (κ : _root_.CharactersWithLocalConditions.G → (_root_.FramedDeformation.Trc E' K)ˣ) (t δ : Fin q × Fin m → OE E')
  (b2 : Fin q × Fin (m + 1) → OE E'),
  UnitarySimilitudeShimura.Base F E₀ → FiniteDimensional ℚ_[p] E → IsCyc F χ → OkS p S → AutomorphicRepresentationsGL.IsCx c → (∀ g ∈ _root_.CharactersWithLocalConditions.Gal F, c * g * c ∈ _root_.CharactersWithLocalConditions.Gal F) →
  (∀ i, (p : 𝓞 F) ∉ (w i).asIdeal ∧ TameTaylorWilesSystems.Ov (w i) (Pq i) ∧ _root_.CharactersWithLocalConditions.IsFrob F (Pq i) (φ i) ∧ τ i ∈ _root_.CharactersWithLocalConditions.Ine (Pq i) ⊓ _root_.CharactersWithLocalConditions.Gal F ∧
    (Ideal.absNorm (w i).asIdeal : _root_.FramedDeformation.Trc E' K) = 1) →
  IsIntegersAlgebraMap hE x → _root_.WeightedShifting.KillP (SpQ E₀) x ((vanishingIdealTaylorWiles Xq).map (satakeTaylorWiles p m q S w j)) → Trip F χ ρ ρ₂ κ →
  TrId E₀ S (fun v => _root_.WeightedShifting.xv (x.comp (rename Sum.inl).toRingHom) v true 1) (fun v => _root_.WeightedShifting.xv (x.comp (rename Sum.inl).toRingHom) (_root_.UnitaryLift.cP v) false 1)
    ρ ρ₂ κ j → TwistedPairSpanContainsPrimePow F a ρ ρ₂ κ j →
  (∀ z, IsUnit (t z)) → (∀ z, x (_root_.MvPolynomial.X (_root_.Sum.inr (Sum.inl z))) = NormFunctor.mkT E' K (δ z)) →
  (∀ z : Fin q × Fin m, x (_root_.MvPolynomial.X (_root_.Sum.inr (_root_.Sum.inr (Sum.inl z)))) =
    NormFunctor.mkT E' K (∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ z.2), t (z.1, b))) →
  (∀ z, x (_root_.MvPolynomial.X (_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr z)))) = NormFunctor.mkT E' K (b2 z)) →
  (∀ i, ‖(p : _root_.AutomorphyLiftingStatement.Ql p)‖ ^ cΞ ≤ ‖((xiQ (fun _ => (1 : OE E')) t i * crossQ Ew (fun _ => (1 : (OE E')ˣ)) t b2 i : OE E') : _root_.AutomorphyLiftingStatement.Ql p)‖) →
  (∀ i, ∃ A B : Polynomial (_root_.FramedDeformation.Trc E' K), A * (∏ s, (_root_.Polynomial.X - _root_.Polynomial.C (NormFunctor.mkT E' K (t (i, s))))) +
    B * (ρ₂ (φ i)⁻¹).charpoly = 1) →
  (∀ i, ∃ A B : Polynomial (_root_.FramedDeformation.Trc E' K), A * (∏ s, (_root_.Polynomial.C (NormFunctor.mkT E' K (t (i, s))) * _root_.Polynomial.X - 1)) +
    B * (ρ (c * (φ i)⁻¹ * c)).charpoly = 1) →
  ∀ L : ℕ, Lq ≤ L → ∀ i,
    (∀ k : ℕ, truncationReduction₂ E' (_root_.Nat.sub_le K L) (ρ (τ i) * ρ (φ i)⁻¹ ^ k).trace = ∑ s, NormFunctor.mkT E' (K - L) (δ (i, s) * t (i, s) ^ k))
def LGqC : Prop := WeightedShifting.CyclotomicTwistDirectSum → WeightedShifting.NewtonPowerSumsCharpolyWithLoss → ∀ (p : ℕ) [Fact p.Prime] (m cΞ a : ℕ), 0 < m → ∃ Lq : ℕ, ∀ (F : _root_.CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F]
  (ι : _root_.AutomorphyLiftingStatement.Ql p ≃+* ℂ) (E₀ : _root_.CharactersWithLocalConditions.Fld) (χ : _root_.CharactersWithLocalConditions.G →* ℤ_[p]ˣ) (S : Finset (_root_.AdelicSymplecticBasics.Pl F)) (q Ew : ℕ) (w : Fin q → _root_.AdelicSymplecticBasics.Pl F) (φ τ : Fin q → _root_.CharactersWithLocalConditions.G)
  (Pq : Fin q → Ideal _root_.CharactersWithLocalConditions.Zb) (c : _root_.CharactersWithLocalConditions.G) (K : ℕ) (E E' : Cf p) (hE : E ≤ E')
  (x : MvPolynomial (IxG m S ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) (OE E) →+* _root_.FramedDeformation.Trc E' K)
  (J : Type) [Fintype J] (Xq : J → TaylorWilesGaloisPoint p ι E₀ (2 * m) q m Ew S w φ τ) (j : ℤ)
  (ρ ρ₂ : _root_.CharactersWithLocalConditions.G → Matrix (Fin m) (Fin m) (_root_.FramedDeformation.Trc E' K)) (κ : _root_.CharactersWithLocalConditions.G → (_root_.FramedDeformation.Trc E' K)ˣ) (t δ : Fin q × Fin m → OE E')
  (b2 : Fin q × Fin (m + 1) → OE E'),
  UnitarySimilitudeShimura.Base F E₀ → FiniteDimensional ℚ_[p] E → IsCyc F χ → OkS p S → AutomorphicRepresentationsGL.IsCx c → (∀ g ∈ _root_.CharactersWithLocalConditions.Gal F, c * g * c ∈ _root_.CharactersWithLocalConditions.Gal F) →
  (∀ i, (p : 𝓞 F) ∉ (w i).asIdeal ∧ TameTaylorWilesSystems.Ov (w i) (Pq i) ∧ _root_.CharactersWithLocalConditions.IsFrob F (Pq i) (φ i) ∧ τ i ∈ _root_.CharactersWithLocalConditions.Ine (Pq i) ⊓ _root_.CharactersWithLocalConditions.Gal F ∧
    (Ideal.absNorm (w i).asIdeal : _root_.FramedDeformation.Trc E' K) = 1) →
  IsIntegersAlgebraMap hE x → _root_.WeightedShifting.KillP (SpQ E₀) x ((vanishingIdealTaylorWiles Xq).map (satakeTaylorWiles p m q S w j)) → Trip F χ ρ ρ₂ κ →
  TrId E₀ S (fun v => _root_.WeightedShifting.xv (x.comp (rename Sum.inl).toRingHom) v true 1) (fun v => _root_.WeightedShifting.xv (x.comp (rename Sum.inl).toRingHom) (_root_.UnitaryLift.cP v) false 1)
    ρ ρ₂ κ j → TwistedPairSpanContainsPrimePow F a ρ ρ₂ κ j →
  (∀ z, IsUnit (t z)) → (∀ z, x (_root_.MvPolynomial.X (_root_.Sum.inr (Sum.inl z))) = NormFunctor.mkT E' K (δ z)) →
  (∀ z : Fin q × Fin m, x (_root_.MvPolynomial.X (_root_.Sum.inr (_root_.Sum.inr (Sum.inl z)))) =
    NormFunctor.mkT E' K (∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ z.2), t (z.1, b))) →
  (∀ z, x (_root_.MvPolynomial.X (_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr z)))) = NormFunctor.mkT E' K (b2 z)) →
  (∀ i, ‖(p : _root_.AutomorphyLiftingStatement.Ql p)‖ ^ cΞ ≤ ‖((xiQ (fun _ => (1 : OE E')) t i * crossQ Ew (fun _ => (1 : (OE E')ˣ)) t b2 i : OE E') : _root_.AutomorphyLiftingStatement.Ql p)‖) →
  (∀ i, ∃ A B : Polynomial (_root_.FramedDeformation.Trc E' K), A * (∏ s, (_root_.Polynomial.X - _root_.Polynomial.C (NormFunctor.mkT E' K (t (i, s))))) +
    B * (ρ₂ (φ i)⁻¹).charpoly = 1) →
  (∀ i, ∃ A B : Polynomial (_root_.FramedDeformation.Trc E' K), A * (∏ s, (_root_.Polynomial.C (NormFunctor.mkT E' K (t (i, s))) * _root_.Polynomial.X - 1)) +
    B * (ρ (c * (φ i)⁻¹ * c)).charpoly = 1) →
  ∀ L : ℕ, Lq ≤ L → ∀ i,
    (∀ h ∈ _root_.CharactersWithLocalConditions.Ine (Pq i) ⊓ _root_.CharactersWithLocalConditions.Gal F, (ρ₂ h).map (truncationReduction₂ E' (_root_.Nat.sub_le K L)) = 1 ∧ (ρ (c * h * c)).map (truncationReduction₂ E' (_root_.Nat.sub_le K L)) = 1)
def LGqD : Prop := WeightedShifting.CyclotomicTwistDirectSum → WeightedShifting.NewtonPowerSumsCharpolyWithLoss → ∀ (p : ℕ) [Fact p.Prime] (m cΞ a : ℕ), 0 < m → ∃ Lq : ℕ, ∀ (F : _root_.CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F]
  (ι : _root_.AutomorphyLiftingStatement.Ql p ≃+* ℂ) (E₀ : _root_.CharactersWithLocalConditions.Fld) (χ : _root_.CharactersWithLocalConditions.G →* ℤ_[p]ˣ) (S : Finset (_root_.AdelicSymplecticBasics.Pl F)) (q Ew : ℕ) (w : Fin q → _root_.AdelicSymplecticBasics.Pl F) (φ τ : Fin q → _root_.CharactersWithLocalConditions.G)
  (Pq : Fin q → Ideal _root_.CharactersWithLocalConditions.Zb) (c : _root_.CharactersWithLocalConditions.G) (K : ℕ) (E E' : Cf p) (hE : E ≤ E')
  (x : MvPolynomial (IxG m S ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) (OE E) →+* _root_.FramedDeformation.Trc E' K)
  (J : Type) [Fintype J] (Xq : J → TaylorWilesGaloisPoint p ι E₀ (2 * m) q m Ew S w φ τ) (j : ℤ)
  (ρ ρ₂ : _root_.CharactersWithLocalConditions.G → Matrix (Fin m) (Fin m) (_root_.FramedDeformation.Trc E' K)) (κ : _root_.CharactersWithLocalConditions.G → (_root_.FramedDeformation.Trc E' K)ˣ) (t δ : Fin q × Fin m → OE E')
  (b2 : Fin q × Fin (m + 1) → OE E'),
  UnitarySimilitudeShimura.Base F E₀ → FiniteDimensional ℚ_[p] E → IsCyc F χ → OkS p S → AutomorphicRepresentationsGL.IsCx c → (∀ g ∈ _root_.CharactersWithLocalConditions.Gal F, c * g * c ∈ _root_.CharactersWithLocalConditions.Gal F) →
  (∀ i, (p : 𝓞 F) ∉ (w i).asIdeal ∧ TameTaylorWilesSystems.Ov (w i) (Pq i) ∧ _root_.CharactersWithLocalConditions.IsFrob F (Pq i) (φ i) ∧ τ i ∈ _root_.CharactersWithLocalConditions.Ine (Pq i) ⊓ _root_.CharactersWithLocalConditions.Gal F ∧
    (Ideal.absNorm (w i).asIdeal : _root_.FramedDeformation.Trc E' K) = 1) →
  IsIntegersAlgebraMap hE x → _root_.WeightedShifting.KillP (SpQ E₀) x ((vanishingIdealTaylorWiles Xq).map (satakeTaylorWiles p m q S w j)) → Trip F χ ρ ρ₂ κ →
  TrId E₀ S (fun v => _root_.WeightedShifting.xv (x.comp (rename Sum.inl).toRingHom) v true 1) (fun v => _root_.WeightedShifting.xv (x.comp (rename Sum.inl).toRingHom) (_root_.UnitaryLift.cP v) false 1)
    ρ ρ₂ κ j → TwistedPairSpanContainsPrimePow F a ρ ρ₂ κ j →
  (∀ z, IsUnit (t z)) → (∀ z, x (_root_.MvPolynomial.X (_root_.Sum.inr (Sum.inl z))) = NormFunctor.mkT E' K (δ z)) →
  (∀ z : Fin q × Fin m, x (_root_.MvPolynomial.X (_root_.Sum.inr (_root_.Sum.inr (Sum.inl z)))) =
    NormFunctor.mkT E' K (∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ z.2), t (z.1, b))) →
  (∀ z, x (_root_.MvPolynomial.X (_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr z)))) = NormFunctor.mkT E' K (b2 z)) →
  (∀ i, ‖(p : _root_.AutomorphyLiftingStatement.Ql p)‖ ^ cΞ ≤ ‖((xiQ (fun _ => (1 : OE E')) t i * crossQ Ew (fun _ => (1 : (OE E')ˣ)) t b2 i : OE E') : _root_.AutomorphyLiftingStatement.Ql p)‖) →
  (∀ i, ∃ A B : Polynomial (_root_.FramedDeformation.Trc E' K), A * (∏ s, (_root_.Polynomial.X - _root_.Polynomial.C (NormFunctor.mkT E' K (t (i, s))))) +
    B * (ρ₂ (φ i)⁻¹).charpoly = 1) →
  (∀ i, ∃ A B : Polynomial (_root_.FramedDeformation.Trc E' K), A * (∏ s, (_root_.Polynomial.C (NormFunctor.mkT E' K (t (i, s))) * _root_.Polynomial.X - 1)) +
    B * (ρ (c * (φ i)⁻¹ * c)).charpoly = 1) →
  ∀ L : ℕ, Lq ≤ L → ∀ i,
    (ρ (c * (φ i)⁻¹ * c)).charpoly.map (truncationReduction₂ E' (_root_.Nat.sub_le K L)) =
      ∑ k : Fin (m + 1), _root_.Polynomial.C ((-1) ^ (k : ℕ) * NormFunctor.mkT E' (K - L) (b2 (i, k))) * _root_.Polynomial.X ^ (m - k)
def GenT : Prop := WeightedShifting.CyclotomicTwistDirectSum → ∀ (p : ℕ) [Fact p.Prime] (m cΞ a : ℕ), 0 < m → ∀ (F : _root_.CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F]
  (ι : _root_.AutomorphyLiftingStatement.Ql p ≃+* ℂ) (E₀ : _root_.CharactersWithLocalConditions.Fld) (χ : _root_.CharactersWithLocalConditions.G →* ℤ_[p]ˣ) (S : Finset (_root_.AdelicSymplecticBasics.Pl F)) (q Ew : ℕ) (w : Fin q → _root_.AdelicSymplecticBasics.Pl F) (φ τ : Fin q → _root_.CharactersWithLocalConditions.G)
  (Pq : Fin q → Ideal _root_.CharactersWithLocalConditions.Zb) (c : _root_.CharactersWithLocalConditions.G) (K : ℕ) (E E' : Cf p) (hE : E ≤ E')
  (x : MvPolynomial (IxG m S ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) (OE E) →+* _root_.FramedDeformation.Trc E' K)
  (J : Type) [Fintype J] (Xq : J → TaylorWilesGaloisPoint p ι E₀ (2 * m) q m Ew S w φ τ) (j : ℤ)
  (ρ ρ₂ : _root_.CharactersWithLocalConditions.G → Matrix (Fin m) (Fin m) (_root_.FramedDeformation.Trc E' K)) (κ : _root_.CharactersWithLocalConditions.G → (_root_.FramedDeformation.Trc E' K)ˣ) (t δ : Fin q × Fin m → OE E')
  (b2 : Fin q × Fin (m + 1) → OE E'),
  UnitarySimilitudeShimura.Base F E₀ → FiniteDimensional ℚ_[p] E → IsCyc F χ → OkS p S → AutomorphicRepresentationsGL.IsCx c → (∀ g ∈ _root_.CharactersWithLocalConditions.Gal F, c * g * c ∈ _root_.CharactersWithLocalConditions.Gal F) →
  (∀ i, (p : 𝓞 F) ∉ (w i).asIdeal ∧ TameTaylorWilesSystems.Ov (w i) (Pq i) ∧ _root_.CharactersWithLocalConditions.IsFrob F (Pq i) (φ i) ∧ τ i ∈ _root_.CharactersWithLocalConditions.Ine (Pq i) ⊓ _root_.CharactersWithLocalConditions.Gal F ∧
    (Ideal.absNorm (w i).asIdeal : _root_.FramedDeformation.Trc E' K) = 1) →
  IsIntegersAlgebraMap hE x → _root_.WeightedShifting.KillP (SpQ E₀) x ((vanishingIdealTaylorWiles Xq).map (satakeTaylorWiles p m q S w j)) → Trip F χ ρ ρ₂ κ →
  TrId E₀ S (fun v => _root_.WeightedShifting.xv (x.comp (rename Sum.inl).toRingHom) v true 1) (fun v => _root_.WeightedShifting.xv (x.comp (rename Sum.inl).toRingHom) (_root_.UnitaryLift.cP v) false 1)
    ρ ρ₂ κ j → TwistedPairSpanContainsPrimePow F a ρ ρ₂ κ j →
  (∀ z, IsUnit (t z)) → (∀ z, x (_root_.MvPolynomial.X (_root_.Sum.inr (Sum.inl z))) = NormFunctor.mkT E' K (δ z)) →
  (∀ z : Fin q × Fin m, x (_root_.MvPolynomial.X (_root_.Sum.inr (_root_.Sum.inr (Sum.inl z)))) =
    NormFunctor.mkT E' K (∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ z.2), t (z.1, b))) →
  (∀ z, x (_root_.MvPolynomial.X (_root_.Sum.inr (_root_.Sum.inr (_root_.Sum.inr z)))) = NormFunctor.mkT E' K (b2 z)) →
  (∀ i, ‖(p : _root_.AutomorphyLiftingStatement.Ql p)‖ ^ cΞ ≤ ‖((xiQ (fun _ => (1 : OE E')) t i * crossQ Ew (fun _ => (1 : (OE E')ˣ)) t b2 i : OE E') : _root_.AutomorphyLiftingStatement.Ql p)‖) →
  (∀ i, ∃ A B : Polynomial (_root_.FramedDeformation.Trc E' K), A * (∏ s, (_root_.Polynomial.X - _root_.Polynomial.C (NormFunctor.mkT E' K (t (i, s))))) +
    B * (ρ₂ (φ i)⁻¹).charpoly = 1) →
  (∀ i, ∃ A B : Polynomial (_root_.FramedDeformation.Trc E' K), A * (∏ s, (_root_.Polynomial.C (NormFunctor.mkT E' K (t (i, s))) * _root_.Polynomial.X - 1)) +
    B * (ρ (c * (φ i)⁻¹ * c)).charpoly = 1) →
  ∀ i, ∀ Q : MvPolynomial (_root_.CharactersWithLocalConditions.Gal F ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) ℤ_[p],
    (∀ y, xiQ (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ol p)) (Xq y).t i ≠ 0 →
      crossQ Ew (fun i => qu p (w i)) (Xq y).t (Xq y).b2 i ≠ 0 →
      aeval (_root_.Sum.elim (fun g : _root_.CharactersWithLocalConditions.Gal F => (_root_.AutomorphyLiftingStatement.gen (Xq y).r g).val.trace) (_root_.Sum.elim (fun z => (((Xq y).δ z : Ol p) : _root_.AutomorphyLiftingStatement.Ql p))
      (_root_.Sum.elim (fun z => (((Xq y).t z : Ol p) : _root_.AutomorphyLiftingStatement.Ql p)) fun z => (((Xq y).b2 z : Ol p) : _root_.AutomorphyLiftingStatement.Ql p)))) Q = 0) →
    ∀ u : _root_.CharactersWithLocalConditions.Gal F → OE E', (∀ g : _root_.CharactersWithLocalConditions.Gal F, NormFunctor.mkT E' K (u g) = (ρ g).trace * (κ g ^ ((m : ℤ) + j) : (_root_.FramedDeformation.Trc E' K)ˣ) +
      (ρ₂ g).trace * (κ g ^ (-j) : (_root_.FramedDeformation.Trc E' K)ˣ)) →
    _root_.WeightedShifting.Cg p (K - cΞ) (aeval (_root_.Sum.elim (fun g => (u g : _root_.AutomorphyLiftingStatement.Ql p)) (_root_.Sum.elim (fun z => (δ z : _root_.AutomorphyLiftingStatement.Ql p))
      (_root_.Sum.elim (fun z => (t z : _root_.AutomorphyLiftingStatement.Ql p)) fun z => (b2 z : _root_.AutomorphyLiftingStatement.Ql p)))) Q) 0
def NewtZ : Prop := ∀ n l : ℕ, ∃ N : MvPolynomial ℕ ℤ, ∀ (A : Type) [CommRing A] (M : Matrix (Fin n) (Fin n) A),
  (n.factorial : A) * M.charpoly.coeff l = aeval (fun k => (M ^ k).trace) N
theorem localGlobalTaylorWilesReduction_of (hA : LGqA) (hB : LGqB) (hC : LGqC) (hD : LGqD) : WeightedShifting.LocalGlobalTaylorWilesReduction := by
  intro hT hN p _ m cΞ a hm
  obtain ⟨L1, h1⟩ := hA hT hN p m cΞ a hm
  obtain ⟨L2, h2⟩ := hB hT hN p m cΞ a hm
  obtain ⟨L3, h3⟩ := hC hT hN p m cΞ a hm
  obtain ⟨L4, h4⟩ := hD hT hN p m cΞ a hm
  refine ⟨max (max L1 L2) (max L3 L4), ?_⟩
  intro F _ _ ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J _ Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 i
  exact ⟨h1 F ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 _ (by omega) i, h2 F ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 _ (by omega) i,
    h3 F ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 _ (by omega) i, h4 F ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 _ (by omega) i⟩
end NRCRkSt
end AutomorphicCohomology
end
end
section
open Polynomial Matrix
noncomputable section
namespace AutomorphicCohomology
namespace NRCRkN

def gN : ℕ → MvPolynomial ℕ ℤ
  | 0 => 1
  | d + 1 => -∑ i : Fin (d + 1), ((d.descFactorial i : ℕ) : MvPolynomial ℕ ℤ) * gN (d - i) * MvPolynomial.X ((i : ℕ) + 1)
decreasing_by all_goals omega

theorem gN_succ (d : ℕ) : gN (d + 1) =
    -∑ i : Fin (d + 1), ((d.descFactorial i : ℕ) : MvPolynomial ℕ ℤ) * gN (d - i) * MvPolynomial.X ((i : ℕ) + 1) := by
  rw [gN]

variable {A : Type} [CommRing A]

theorem newton_fin {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (d : ℕ) (hd : d + 1 ≤ n) :
    ((d + 1 : ℕ) : A) * M.charpoly.coeff (n - (d + 1)) +
      ∑ i ∈ Finset.range (d + 1), M.charpoly.coeff (n - (d + 1) + 1 + i) * (M ^ (i + 1)).trace = 0 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  obtain ⟨L0, h0⟩ := WeightedShifting.NewtonIdentitiesCharpoly.newton_charpoly M (n - (d + 1))
  have h := h0 (max L0 (d + 1)) (le_max_left _ _)
  have hs : ∑ i ∈ Finset.range (max L0 (d + 1)), M.charpoly.coeff (n - (d + 1) + 1 + i) * (M ^ (i + 1)).trace =
      ∑ i ∈ Finset.range (d + 1), M.charpoly.coeff (n - (d + 1) + 1 + i) * (M ^ (i + 1)).trace := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.2 (le_max_right _ _))
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [WeightedShifting.NewtonFactorialCoefficients.coeff_big M (by omega), zero_mul]
  rw [hs, Fintype.card_fin] at h
  have hc : ((n : A) - ((n - (d + 1) : ℕ) : A)) = ((d + 1 : ℕ) : A) := by
    rw [sub_eq_iff_eq_add, ← Nat.cast_add]; congr 1; omega
  rw [hc] at h
  exact h

theorem key {n : ℕ} (M : Matrix (Fin n) (Fin n) A) : ∀ d, d ≤ n →
    ((d.factorial : ℕ) : A) * M.charpoly.coeff (n - d) = MvPolynomial.aeval (fun k => (M ^ k).trace) (gN d) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intro d _; exact Subsingleton.elim _ _
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd
  cases d with
  | zero => rw [gN, map_one, Nat.sub_zero, WeightedShifting.NewtonFactorialCoefficients.coeff_top]; simp
  | succ d =>
    have hN := newton_fin M d hd
    rw [gN_succ, map_neg, map_sum]
    simp only [map_mul, map_natCast, MvPolynomial.aeval_X]
    have hi : ∀ i : Fin (d + 1), ((d.descFactorial i : ℕ) : A) * MvPolynomial.aeval (fun k => (M ^ k).trace) (gN (d - i)) *
        (M ^ ((i : ℕ) + 1)).trace = ((d.factorial : ℕ) : A) *
          (M.charpoly.coeff (n - (d + 1) + 1 + (i : ℕ)) * (M ^ ((i : ℕ) + 1)).trace) := by
      intro i
      have hid : (i : ℕ) ≤ d := by omega
      rw [← ih (d - i) (by omega) (by omega)]
      have e : n - (d - i) = n - (d + 1) + 1 + (i : ℕ) := by omega
      rw [e, ← Nat.factorial_mul_descFactorial hid]
      push_cast; ring
    rw [Finset.sum_congr rfl (fun i _ => hi i), ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => M.charpoly.coeff (n - (d + 1) + 1 + i) * (M ^ (i + 1)).trace) (d + 1),
      Nat.factorial_succ]
    push_cast at hN ⊢
    linear_combination ((d.factorial : ℕ) : A) * hN

end NRCRkN

theorem NRCRkN.newtZ_holds : NRCRkSt.NewtZ := by
  intro n l
  by_cases hl : l ≤ n
  · refine ⟨((n.descFactorial l : ℕ) : MvPolynomial ℕ ℤ) * NRCRkN.gN (n - l), ?_⟩
    intro A _ M
    rw [map_mul, map_natCast, ← NRCRkN.key M (n - l) (by omega)]
    have e : n - (n - l) = l := by omega
    rw [e, ← Nat.factorial_mul_descFactorial hl]
    push_cast; ring
  · refine ⟨0, fun A _ M => ?_⟩
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    rw [WeightedShifting.NewtonFactorialCoefficients.coeff_big M (by omega)]; simp

end AutomorphicCohomology
end
end
section
open Polynomial
noncomputable section
namespace AutomorphicCohomology
namespace NRCRkA

def nwt (n l : ℕ) : MvPolynomial ℕ ℤ := Classical.choose (NRCRkN.newtZ_holds n l)

theorem nwt_spec (n l : ℕ) {A : Type} [CommRing A] (M : Matrix (Fin n) (Fin n) A) :
    (n.factorial : A) * M.charpoly.coeff l = MvPolynomial.aeval (fun k => (M ^ k).trace) (nwt n l) :=
  Classical.choose_spec (NRCRkN.newtZ_holds n l) A M

theorem hom_eq {S : Type} [CommRing S] (g : MvPolynomial ℕ ℤ →+* S) (P : MvPolynomial ℕ ℤ) :
    g P = MvPolynomial.aeval (fun k => g (MvPolynomial.X k)) P := by
  have h : g = (MvPolynomial.aeval (fun k => g (MvPolynomial.X k)) : MvPolynomial ℕ ℤ →ₐ[ℤ] S).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int (g.comp MvPolynomial.C)
        ((MvPolynomial.aeval (fun k => g (MvPolynomial.X k)) : MvPolynomial ℕ ℤ →ₐ[ℤ] S).toRingHom.comp MvPolynomial.C)) r
    · intro i; simp
  exact congrArg (fun u : MvPolynomial ℕ ℤ →+* S => u P) h

variable {V : Type}

def cpol (n : ℕ) (tr : ℕ → V) : Polynomial (MvPolynomial V ℤ) :=
  ∑ l ∈ Finset.range (n + 1), C (MvPolynomial.rename tr (nwt n l)) * X ^ l

def prodLinearPow {m : ℕ} (tv : Fin m → V) : Polynomial (MvPolynomial V ℤ) := ∏ s, (X - C (MvPolynomial.X (tv s)))

def remQ (n : ℕ) (tr : ℕ → V) {m : ℕ} (tv : Fin m → V) (l : ℕ) : MvPolynomial V ℤ := (cpol n tr %ₘ prodLinearPow tv).coeff l

theorem prodLinearPow_monic {m : ℕ} (tv : Fin m → V) : (prodLinearPow tv).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem map_prodLinearPow {S : Type} [CommRing S] (f : MvPolynomial V ℤ →+* S) {m : ℕ} (tv : Fin m → V) :
    (prodLinearPow tv).map f = ∏ s, (X - C (f (MvPolynomial.X (tv s)))) := by
  simp [prodLinearPow, Polynomial.map_prod]

theorem map_cpol {S : Type} [CommRing S] (f : MvPolynomial V ℤ →+* S) (n : ℕ) (tr : ℕ → V)
    (M : Matrix (Fin n) (Fin n) S) (h : ∀ k, f (MvPolynomial.X (tr k)) = (M ^ k).trace) :
    (cpol n tr).map f = C (n.factorial : S) * M.charpoly := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  ext l
  rw [coeff_C_mul, cpol, Polynomial.map_sum, finsetSum_coeff]
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hl
  · rw [nwt_spec n l M]
    have e := hom_eq (f.comp (MvPolynomial.rename tr).toRingHom) (nwt n l)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X, h] at e
    exact e
  · rw [Finset.mem_range, not_lt] at hl
    rw [WeightedShifting.NewtonFactorialCoefficients.coeff_big M (by omega), mul_zero]

theorem map_remQ {S : Type} [CommRing S] (f : MvPolynomial V ℤ →+* S) (n : ℕ) (tr : ℕ → V) {m : ℕ} (tv : Fin m → V)
    (l : ℕ) : f (remQ n tr tv l) = (((cpol n tr).map f) %ₘ ((prodLinearPow tv).map f)).coeff l := by
  rw [remQ, ← coeff_map, Polynomial.map_modByMonic f (prodLinearPow_monic tv)]

end NRCRkA
end AutomorphicCohomology
end
end
section
open Polynomial Matrix
noncomputable section
namespace AutomorphicCohomology
namespace NRCRkC
variable {A : Type} [CommRing A] {m : ℕ}

def bd (X Y : Matrix (Fin m) (Fin m) A) : Matrix (Fin (m + m)) (Fin (m + m)) A :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X 0 0 Y)

theorem fromBlocks_pow (X Y : Matrix (Fin m) (Fin m) A) (k : ℕ) :
    (Matrix.fromBlocks X 0 0 Y) ^ k = Matrix.fromBlocks (X ^ k) 0 0 (Y ^ k) := by
  induction k with
  | zero => simp [Matrix.fromBlocks_one]
  | succ k ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]

theorem bd_pow (X Y : Matrix (Fin m) (Fin m) A) (k : ℕ) : bd X Y ^ k = bd (X ^ k) (Y ^ k) := by
  unfold bd
  rw [← fromBlocks_pow]
  simp only [Matrix.reindex_apply]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ, Matrix.submatrix_mul_equiv]

theorem bd_trace (X Y : Matrix (Fin m) (Fin m) A) : (bd X Y).trace = X.trace + Y.trace := by
  unfold bd Matrix.trace
  rw [← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type, Matrix.diag]

theorem bd_trace_pow (X Y : Matrix (Fin m) (Fin m) A) (k : ℕ) :
    (bd X Y ^ k).trace = (X ^ k).trace + (Y ^ k).trace := by
  rw [bd_pow, bd_trace]

theorem bd_charpoly (X Y : Matrix (Fin m) (Fin m) A) : (bd X Y).charpoly = X.charpoly * Y.charpoly := by
  unfold bd
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]


variable {V : Type}

theorem hom_eqV {S : Type} [CommRing S] (g : MvPolynomial V ℤ →+* S) (P : MvPolynomial V ℤ) :
    g P = MvPolynomial.aeval (fun k => g (MvPolynomial.X k)) P := by
  have h : g = (MvPolynomial.aeval (fun k => g (MvPolynomial.X k)) : MvPolynomial V ℤ →ₐ[ℤ] S).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int (g.comp MvPolynomial.C)
        ((MvPolynomial.aeval (fun k => g (MvPolynomial.X k)) : MvPolynomial V ℤ →ₐ[ℤ] S).toRingHom.comp MvPolynomial.C)) r
    · intro i; simp
  exact congrArg (fun u : MvPolynomial V ℤ →+* S => u P) h

theorem memb {S : Type} [CommRing S] {n : ℕ} (tr : ℕ → V) (tv : Fin m → V) (v : V → S) (M : Matrix (Fin n) (Fin n) S)
    (htr : ∀ k, v (tr k) = (M ^ k).trace) (hdvd : ∏ s, (X - C (v (tv s))) ∣ M.charpoly) (l : ℕ) :
    MvPolynomial.aeval v (NRCRkA.remQ n tr tv l) = 0 := by
  have h := NRCRkA.map_remQ (MvPolynomial.aeval v : MvPolynomial V ℤ →ₐ[ℤ] S).toRingHom n tr tv l
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [h, NRCRkA.map_cpol _ n tr M (by simpa using htr), NRCRkA.map_prodLinearPow]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
  rw [(modByMonic_eq_zero_iff_dvd (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _))).2
    (dvd_mul_of_dvd_right hdvd _), coeff_zero]

theorem remdvd {S : Type} [CommRing S] {n : ℕ} (tr : ℕ → V) (tv : Fin m → V) (f : MvPolynomial V ℤ →+* S)
    (M : Matrix (Fin n) (Fin n) S) (htr : ∀ k, f (MvPolynomial.X (tr k)) = (M ^ k).trace)
    (h0 : ∀ l, f (NRCRkA.remQ n tr tv l) = 0) :
    ∏ s, (X - C (f (MvPolynomial.X (tv s)))) ∣ C (n.factorial : S) * M.charpoly := by
  rw [← NRCRkA.map_cpol f n tr M htr, ← NRCRkA.map_prodLinearPow]
  apply (modByMonic_eq_zero_iff_dvd ((NRCRkA.prodLinearPow_monic tv).map f)).1
  ext l
  rw [← NRCRkA.map_remQ, h0, coeff_zero]

end NRCRkC
end AutomorphicCohomology
end
end
section
open NumberField Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace NRCRkB
variable {p : ℕ} [Fact p.Prime]

theorem rdK_mk (E' : Cf p) {K' K : ℕ} (h : K' ≤ K) (z : OE E') : truncationReduction₂ E' h (NormFunctor.mkT E' K z) = NormFunctor.mkT E' K' z := rfl

theorem rdK_comp (E' : Cf p) {K1 K2 K3 : ℕ} (h1 : K1 ≤ K2) (h2 : K2 ≤ K3) (x : FramedDeformation.Trc E' K3) :
    truncationReduction₂ E' h1 (truncationReduction₂ E' h2 x) = truncationReduction₂ E' (h1.trans h2) x := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem rdK_comp_hom (E' : Cf p) {K1 K2 K3 : ℕ} (h1 : K1 ≤ K2) (h2 : K2 ≤ K3) :
    (truncationReduction₂ E' h1).comp (truncationReduction₂ E' h2) = truncationReduction₂ E' (h1.trans h2) :=
  RingHom.ext (rdK_comp E' h1 h2)

theorem p_pow_zero (E' : Cf p) (K : ℕ) : ((p : FramedDeformation.Trc E' K)) ^ K = 0 := by
  rw [← map_natCast (NormFunctor.mkT E' K), ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

theorem fact_cancel (E' : Cf p) (K n : ℕ) (z : OE E') (h : (n.factorial : FramedDeformation.Trc E' K) * NormFunctor.mkT E' K z = 0) :
    NormFunctor.mkT E' (K - n.factorial.factorization p) z = 0 := by
  have hpu : Nat.Coprime p (n.factorial / p ^ n.factorial.factorization p) :=
    Nat.coprime_ordCompl (Fact.out) (Nat.factorial_ne_zero n)
  have hfu : p ^ n.factorial.factorization p * (n.factorial / p ^ n.factorial.factorization p) = n.factorial :=
    Nat.ordProj_mul_ordCompl_eq_self _ _
  have hcop : IsCoprime ((n.factorial / p ^ n.factorial.factorization p : ℕ) : ℤ) (((p ^ K : ℕ)) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_right K hpu.symm)
  have hU : IsUnit ((n.factorial / p ^ n.factorial.factorization p : ℕ) : FramedDeformation.Trc E' K) := by
    have h2 := hcop.map (Int.castRingHom (FramedDeformation.Trc E' K))
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_pow, Int.cast_pow] at h2
    rw [p_pow_zero] at h2
    exact isCoprime_zero_right.1 h2
  apply WeightedShifting.PadicScalarCancellation.cancel_p
  rw [← hfu, Nat.cast_mul, Nat.cast_pow] at h
  obtain ⟨v, hv⟩ := hU
  have e : (p : FramedDeformation.Trc E' K) ^ n.factorial.factorization p * NormFunctor.mkT E' K z =
      (p : FramedDeformation.Trc E' K) ^ n.factorial.factorization p * (v : FramedDeformation.Trc E' K) * NormFunctor.mkT E' K z * ((v⁻¹ : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) := by
    calc _ = (p : FramedDeformation.Trc E' K) ^ n.factorial.factorization p * NormFunctor.mkT E' K z * ((v : FramedDeformation.Trc E' K) * ((v⁻¹ : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K)) := by
          rw [Units.mul_inv, mul_one]
      _ = _ := by ring
  rw [e, hv, h, zero_mul]

theorem poly_cancel (E' : Cf p) (K n : ℕ) (P : Polynomial (FramedDeformation.Trc E' K)) (h : C (n.factorial : FramedDeformation.Trc E' K) * P = 0) :
    P.map (truncationReduction₂ E' (Nat.sub_le K (n.factorial.factorization p))) = 0 := by
  ext l
  rw [coeff_map, coeff_zero]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (P.coeff l)
  have h2 := congrArg (fun Q => Polynomial.coeff Q l) h
  simp only [coeff_C_mul, coeff_zero] at h2
  rw [← hz] at h2 ⊢
  exact fact_cancel E' K n z h2

theorem kap_one (E' : Cf p) {K : ℕ} (χ : G →* ℤ_[p]ˣ) (κ : G → (FramedDeformation.Trc E' K)ˣ)
    (hk : ∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = sQ χ g) (g : G) (N : ℕ)
    (hN : ((χ g : ℤ_[p]ˣ) : ℤ_[p]) = N) (h1 : (N : FramedDeformation.Trc E' K) = 1) : κ g = 1 := by
  obtain ⟨o, ho, ho'⟩ := hk g
  have e : o = (N : OE E') := by
    apply Subtype.ext
    rw [ho']
    simp [sQ, hN]
  ext
  rw [ho, e, map_natCast, h1, Units.val_one]

theorem hom_pow {M : Type} [Monoid M] {H : Subgroup G} {r : G → M} (hr : IsHom H r) (h1 : r 1 = 1) {g : G} (hg : g ∈ H)
    (k : ℕ) : r (g ^ k) = r g ^ k := by
  induction k with
  | zero => simp [h1]
  | succ k ih => rw [pow_succ, hr _ (H.pow_mem hg k) _ hg, ih, pow_succ]

end NRCRkB
end AutomorphicCohomology
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace NRCRkD

theorem trace_map' {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (f : A →+* B) (M : Matrix (Fin n) (Fin n) A) :
    (M.map f).trace = f M.trace := by
  simp [Matrix.trace, map_sum]

theorem hom_one {l N : ℕ} [Fact l.Prime] {H : Subgroup G} {r : AutomorphyLiftingStatement.Rep N (Ol l)} (hr : IsHom H r) : r 1 = 1 := by
  have h := hr 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  calc r 1 = (r 1)⁻¹ * (r 1 * r 1) := by rw [inv_mul_cancel_left]
    _ = 1 := by rw [← h, inv_mul_cancel]

theorem conv {p : ℕ} [Fact p.Prime] {V S : Type} [CommRing S] [Algebra ℤ_[p] S] (v : V → S) (Q : MvPolynomial V ℤ) :
    MvPolynomial.aeval v (MvPolynomial.map (Int.castRingHom ℤ_[p]) Q) = MvPolynomial.aeval v Q := by
  rw [← algebraMap_int_eq]
  exact MvPolynomial.aeval_map_algebraMap ℤ_[p] v Q

end NRCRkD

set_option maxHeartbeats 1000000 in
theorem NRCRkD.lGqA_of (hG : NRCRkSt.GenT) : NRCRkSt.LGqA := by
  intro hT hN p _ m cΞ a hm
  refine ⟨cΞ + (2 * m).factorial.factorization p, ?_⟩
  intro F _ _ ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J _ Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
    H15 H16 H17 H18 H19 L hL i
  obtain ⟨hpw, hov, hfr, -, hno⟩ := H7 i
  have hg : (φ i)⁻¹ ∈ Gal F := inv_mem hfr.1
  have hcyc := H3.frob (w i) (Pq i) (φ i) hpw hov hfr
  have hkap : ∀ k : ℕ, κ ((φ i)⁻¹ ^ k) = 1 := fun k => NRCRkB.kap_one E' χ κ H10.hk _ (Ideal.absNorm (w i).asIdeal ^ k)
      (by rw [map_pow, Units.val_pow_eq_pow_val, hcyc]; push_cast; rfl) (by push_cast; rw [hno, one_pow])
  have hρ : ∀ k : ℕ, ρ ((φ i)⁻¹ ^ k) = ρ (φ i)⁻¹ ^ k := NRCRkB.hom_pow H10.h1.1 H10.h1.2.1 hg
  have hρ₂ : ∀ k : ℕ, ρ₂ ((φ i)⁻¹ ^ k) = ρ₂ (φ i)⁻¹ ^ k := NRCRkB.hom_pow H10.h2.1 H10.h2.2.1 hg
  choose u hu using fun g : Gal F => Ideal.Quotient.mk_surjective ((ρ g).trace * ((κ g ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) :
    FramedDeformation.Trc E' K) + (ρ₂ g).trace * ((κ g ^ (-j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K))
  let tr : ℕ → (Gal F ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) :=
    fun k => Sum.inl ⟨(φ i)⁻¹ ^ k, pow_mem hg k⟩
  let tv : Fin m → (Gal F ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) :=
    fun s => Sum.inr (Sum.inr (Sum.inl (i, s)))
  let uv : (Gal F ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) → OE E' :=
    Sum.elim u (Sum.elim δ (Sum.elim t b2))
  have hQ : ∀ l, NormFunctor.mkT E' (K - cΞ) (MvPolynomial.aeval uv (NRCRkA.remQ (2 * m) tr tv l)) = 0 := by
    intro l
    have hC := hG hT p m cΞ a hm F ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8 H9
      H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 i (MvPolynomial.map (Int.castRingHom ℤ_[p]) (NRCRkA.remQ (2 * m) tr tv l))
      (fun y hxi hcr => by
        rw [NRCRkD.conv]
        obtain ⟨β, hcp, -⟩ := (Xq y).shape i hxi hcr
        have hr := (Xq y).at'.1.1
        refine NRCRkC.memb tr tv _ (AutomorphyLiftingStatement.gen (Xq y).r (φ i)⁻¹).val ?_ ?_ l
        swap
        · rw [hcp]; exact dvd_mul_right _ _
        intro k
        have e : (Xq y).r ((φ i)⁻¹ ^ k) = (Xq y).r (φ i)⁻¹ ^ k := NRCRkB.hom_pow hr (NRCRkD.hom_one hr) hg k
        change (AutomorphyLiftingStatement.gen (Xq y).r ((φ i)⁻¹ ^ k)).val.trace = ((AutomorphyLiftingStatement.gen (Xq y).r (φ i)⁻¹).val ^ k).trace
        rw [AutomorphyLiftingStatement.gen, AutomorphyLiftingStatement.gen, e, map_pow, Units.val_pow_eq_pow_val])
      u hu
    apply WeightedShifting.PadicScalarCancellation.mk_zero
    unfold Cg at hC
    rw [sub_zero, NRCRkD.conv] at hC
    have e2 := NRCRkC.hom_eqV ((OE E').subtype.comp (MvPolynomial.aeval uv : _ →ₐ[ℤ] OE E').toRingHom)
      (NRCRkA.remQ (2 * m) tr tv l)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Subring.coe_subtype] at e2
    rw [e2]
    convert hC using 4
    funext z
    rcases z with z | z | z | z <;> rfl
  let fT : MvPolynomial (Gal F ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) ℤ →+* FramedDeformation.Trc E' (K - cΞ) :=
    (NormFunctor.mkT E' (K - cΞ)).comp (MvPolynomial.aeval uv : _ →ₐ[ℤ] OE E').toRingHom
  have h0 : ∀ l, fT (NRCRkA.remQ (m + m) tr tv l) = 0 := by
    intro l; have h := hQ l; rw [two_mul] at h; exact h
  have htr : ∀ k, fT (MvPolynomial.X (tr k)) = (NRCRkC.bd ((ρ (φ i)⁻¹).map (truncationReduction₂ E' (Nat.sub_le K cΞ)))
      ((ρ₂ (φ i)⁻¹).map (truncationReduction₂ E' (Nat.sub_le K cΞ))) ^ k).trace := by
    intro k
    rw [NRCRkC.bd_trace_pow, ← Matrix.map_pow, ← Matrix.map_pow, NRCRkD.trace_map', NRCRkD.trace_map']
    simp only [fT, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    change NormFunctor.mkT E' (K - cΞ) (u ⟨(φ i)⁻¹ ^ k, pow_mem hg k⟩) = _
    rw [← NRCRkB.rdK_mk E' (Nat.sub_le K cΞ), show NormFunctor.mkT E' K (u ⟨(φ i)⁻¹ ^ k, pow_mem hg k⟩) = _ from hu _]
    simp only [hkap k, hρ k, hρ₂ k, one_zpow, Units.val_one, mul_one, map_add]
  have hfv : ∀ s, fT (MvPolynomial.X (tv s)) = NormFunctor.mkT E' (K - cΞ) (t (i, s)) := fun s => by
    simp [fT, tv, uv]
  have hdv := NRCRkC.remdvd tr tv fT _ htr h0
  simp only [hfv, NRCRkC.bd_charpoly] at hdv
  obtain ⟨Qd, hQd⟩ := hdv
  obtain ⟨A0, B0, hAB⟩ := H18 i
  have hb : A0.map (truncationReduction₂ E' (Nat.sub_le K cΞ)) * ∏ s, (X - C (NormFunctor.mkT E' (K - cΞ) (t (i, s)))) +
      B0.map (truncationReduction₂ E' (Nat.sub_le K cΞ)) * ((ρ₂ (φ i)⁻¹).map (truncationReduction₂ E' (Nat.sub_le K cΞ))).charpoly = 1 := by
    have h := congrArg (Polynomial.map (truncationReduction₂ E' (Nat.sub_le K cΞ))) hAB
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_prod, Matrix.charpoly_map, NRCRkB.rdK_mk] using h
  have key : C (((m + m).factorial : ℕ) : FramedDeformation.Trc E' (K - cΞ)) * (((ρ (φ i)⁻¹).map (truncationReduction₂ E' (Nat.sub_le K cΞ))).charpoly -
      ∏ s, (X - C (NormFunctor.mkT E' (K - cΞ) (t (i, s))))) = 0 := by
    rcases subsingleton_or_nontrivial (FramedDeformation.Trc E' (K - cΞ)) with hS | hS
    · exact Subsingleton.elim _ _
    have hPm : (∏ s, (X - C (NormFunctor.mkT E' (K - cΞ) (t (i, s))))).Monic :=
      monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    have hn : (∏ s, (X - C (NormFunctor.mkT E' (K - cΞ) (t (i, s))))).natDegree = m := by
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]; simp
    have h := WeightedShifting.MonicFactorCharpoly.cp_eq ((ρ (φ i)⁻¹).map (truncationReduction₂ E' (Nat.sub_le K cΞ))) _
      ((ρ₂ (φ i)⁻¹).map (truncationReduction₂ E' (Nat.sub_le K cΞ))).charpoly Qd _ _ (((m + m).factorial : ℕ) : FramedDeformation.Trc E' (K - cΞ)) hPm hn
      (by rw [hQd, mul_comm]) hb
    rw [mul_sub, h, sub_self]
  have h0' := NRCRkB.poly_cancel E' (K - cΞ) (m + m) _ key
  rw [Polynomial.map_sub, sub_eq_zero] at h0'
  have hD : (m + m).factorial.factorization p = (2 * m).factorial.factorization p := by rw [two_mul]
  have hle : K - L ≤ K - cΞ - (m + m).factorial.factorization p := by omega
  calc (ρ (φ i)⁻¹).charpoly.map (truncationReduction₂ E' (Nat.sub_le K L))
      = ((((ρ (φ i)⁻¹).map (truncationReduction₂ E' (Nat.sub_le K cΞ))).charpoly).map
          (truncationReduction₂ E' (Nat.sub_le (K - cΞ) ((m + m).factorial.factorization p)))).map (truncationReduction₂ E' hle) := by
        rw [Matrix.charpoly_map, Polynomial.map_map, Polynomial.map_map, NRCRkB.rdK_comp_hom, NRCRkB.rdK_comp_hom]
    _ = ((∏ s, (X - C (NormFunctor.mkT E' (K - cΞ) (t (i, s))))).map
          (truncationReduction₂ E' (Nat.sub_le (K - cΞ) ((m + m).factorial.factorization p)))).map (truncationReduction₂ E' hle) := by rw [h0']
    _ = _ := by simp [Polynomial.map_prod, NRCRkB.rdK_mk]

end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology

theorem lGqC_holds (hG : NRCRkSt.GenT) : NRCRkSt.LGqC := by
  intro hT hN p _ m cΞ a hm
  refine ⟨cΞ + a, ?_⟩
  intro F _ _ ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J _ Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
    H14 H15 H16 H17 H18 H19 L hL i h hh
  have hGT := hG hT p m cΞ a hm F ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8
    H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 i
  obtain ⟨hpw, hOv, hFr, hτ, hq⟩ := H7 i
  have hhI : h ∈ Ine (Pq i) := (Subgroup.mem_inf.1 hh).1
  have hhG : h ∈ Gal F := (Subgroup.mem_inf.1 hh).2
  have hφ : φ i ∈ Gal F := hFr.1
  have hκ := PairingTraceRelation.kap_mul H10.hk
  have hκ1 : κ 1 = 1 := PairingTraceRelation.kap_one H10.hk 1 1 (by simp) (by simp)
  have hpP : (p : Zb) ∉ Pq i := by
    intro hm'
    apply hpw
    rw [← hOv.2]
    show _ ∈ Ideal.comap _ _
    rw [Ideal.mem_comap, map_natCast]
    exact hm'
  have hχh : χ h = 1 := H3.unr (Pq i) hOv.1 hpP h hhI
  have hκh : κ h = 1 := PairingTraceRelation.kap_one H10.hk h 1 (by simp [hχh]) (by simp)
  have hχφ := H3.frob (w i) (Pq i) (φ i) hpw hOv hFr
  have hκφ : κ (φ i)⁻¹ = 1 := PairingTraceRelation.kap_one H10.hk _ _ hχφ hq
  have hκchc : κ (c * h * c) = 1 := PairingTraceRelation.kap_one H10.hk _ 1 (by simp [H3.cx c H5, hχh]) (by simp)
  have hκcφc : κ (c * (φ i)⁻¹ * c) = 1 := PairingTraceRelation.kap_one H10.hk _ _ (by rw [H3.cx c H5]; exact hχφ) hq
  have hGT' := fun Q (hQ : ∀ y, (xiQ (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ol p)) (Xq y).t i ≠ 0 ∧
      crossQ Ew (fun i => qu p (w i)) (Xq y).t (Xq y).b2 i ≠ 0) → _) => hGT Q (fun y h1 h2 => hQ y ⟨h1, h2⟩)
  have hRY : ∀ y, AutomorphyLiftingStatement.IsHom (Gal F) (fun g => (AutomorphyLiftingStatement.gen (Xq y).r g).val) := fun y => PairingTraceRelation.gen_hom (Xq y).at'.1.1
  have hRY1 : ∀ y, (AutomorphyLiftingStatement.gen (Xq y).r 1).val = 1 := fun y => PairingTraceRelation.gen_one (Xq y).at'.1.1
  constructor
  ·
    have hcore := TruncatedTraceHom.core (N := 2 * m) hL ρ ρ₂ κ j H10.h1.1 H10.h1.2.1 H10.h2.1 H10.h2.2.1 hκ hκ1 H12
      _ (fun y g => (AutomorphyLiftingStatement.gen (Xq y).r g).val) hRY hRY1 _ _ hGT' ⟨h, hhG⟩ ⟨(φ i)⁻¹, inv_mem hφ⟩ hκh hκφ
      (∏ s : Fin m, (Polynomial.X - Polynomial.C (X (Sum.inr (Sum.inr (Sum.inl (i, s)))))))
      (∏ s : Fin m, (Polynomial.X - Polynomial.C (t (i, s))))
      (fun u => by simp [Polynomial.map_prod])
      (fun y hy => by
        obtain ⟨β, -, -, -, h4, -⟩ := (Xq y).shape i hy.1 hy.2
        have e : (∏ s : Fin m, (Polynomial.X - Polynomial.C (X (Sum.inr (Sum.inr (Sum.inl (i, s)))) :
            MvPolynomial (Gal F ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) ℤ_[p]))).map
            (aeval (Sum.elim (fun g : Gal F => (AutomorphyLiftingStatement.gen (Xq y).r g).val.trace)
              (Sum.elim (fun z => (((Xq y).δ z : Ol p) : Ql p)) (Sum.elim (fun z => (((Xq y).t z : Ol p) : Ql p))
                fun z => (((Xq y).b2 z : Ol p) : Ql p))))).toRingHom =
            ∏ s : Fin m, (Polynomial.X - Polynomial.C (((Xq y).t (i, s) : Ol p) : Ql p)) := by
          simp [Polynomial.map_prod]
        rw [e]
        exact h4 (Pq i) hOv hFr h hh)
    obtain ⟨A, B, hb⟩ := H18 i
    have e : (∏ s : Fin m, (Polynomial.X - Polynomial.C (t (i, s)))).map (NormFunctor.mkT E' K) =
        ∏ s : Fin m, (Polynomial.X - Polynomial.C (NormFunctor.mkT E' K (t (i, s)))) := by
      simp [Polynomial.map_prod]
    rw [e] at hcore
    exact IntegralBezoutMap.bezout_map _ _ _ _ _ _ hb hcore.2
  ·
    have hcore := TruncatedTraceHom.core (N := 2 * m) hL ρ ρ₂ κ j H10.h1.1 H10.h1.2.1 H10.h2.1 H10.h2.2.1 hκ hκ1 H12
      _ (fun y g => (AutomorphyLiftingStatement.gen (Xq y).r g).val) hRY hRY1 _ _ hGT' ⟨c * h * c, H6 h hhG⟩
      ⟨c * (φ i)⁻¹ * c, H6 _ (inv_mem hφ)⟩ hκchc hκcφc
      (∏ s : Fin m, (Polynomial.C (X (Sum.inr (Sum.inr (Sum.inl (i, s))))) * Polynomial.X -
        Polynomial.C (C (((Ideal.absNorm (w i).asIdeal : ℕ) : ℤ_[p]) ^ (2 * m - 1)))))
      (∏ s : Fin m, (Polynomial.C (t (i, s)) * Polynomial.X -
        Polynomial.C (((Ideal.absNorm (w i).asIdeal : ℕ) : OE E') ^ (2 * m - 1))))
      (fun u => by simp [Polynomial.map_prod])
      (fun y hy => by
        obtain ⟨β, -, -, -, -, h5⟩ := (Xq y).shape i hy.1 hy.2
        have e : (∏ s : Fin m, (Polynomial.C (X (Sum.inr (Sum.inr (Sum.inl (i, s))))) * Polynomial.X -
            Polynomial.C (C (((Ideal.absNorm (w i).asIdeal : ℕ) : ℤ_[p]) ^ (2 * m - 1))) :
            Polynomial (MvPolynomial (Gal F ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) ℤ_[p]))).map
            (aeval (Sum.elim (fun g : Gal F => (AutomorphyLiftingStatement.gen (Xq y).r g).val.trace)
              (Sum.elim (fun z => (((Xq y).δ z : Ol p) : Ql p)) (Sum.elim (fun z => (((Xq y).t z : Ol p) : Ql p))
                fun z => (((Xq y).b2 z : Ol p) : Ql p))))).toRingHom =
            ∏ s : Fin m, (Polynomial.C (((Xq y).t (i, s) : Ol p) : Ql p) * Polynomial.X -
              Polynomial.C ((Ideal.absNorm (w i).asIdeal : Ql p) ^ (2 * m - 1))) := by
          simp [Polynomial.map_prod]
        rw [e]
        exact h5 (Pq i) hOv hFr c H5 h hh)
    obtain ⟨A, B, hb⟩ := H19 i
    have e : (∏ s : Fin m, (Polynomial.C (t (i, s)) * Polynomial.X -
        Polynomial.C (((Ideal.absNorm (w i).asIdeal : ℕ) : OE E') ^ (2 * m - 1)))).map (NormFunctor.mkT E' K) =
        ∏ s : Fin m, (Polynomial.C (NormFunctor.mkT E' K (t (i, s))) * Polynomial.X - 1) := by
      have hq' : ((Ideal.absNorm (w i).asIdeal : ℕ) : Polynomial (FramedDeformation.Trc E' K)) = 1 := by
        rw [← map_natCast Polynomial.C, hq, map_one]
      simp [Polynomial.map_prod, hq']
    rw [e] at hcore
    exact IntegralBezoutMap.bezout_map _ _ _ _ _ _ hb hcore.1

end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace NRCRlB

theorem hom_pow {M : Type} [Monoid M] {H : Subgroup G} {f : G → M} (hf : IsHom H f) (h1 : f 1 = 1) {g : G}
    (hg : g ∈ H) : ∀ k : ℕ, f (g ^ k) = f g ^ k
  | 0 => by simpa using h1
  | k + 1 => by rw [pow_succ, hf _ (pow_mem hg k) _ hg, hom_pow hf h1 hg k, pow_succ]

theorem rep_one {N p : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep N (Ol p)} (hr : IsHom H r) : r 1 = 1 := by
  have h := hr 1 H.one_mem 1 H.one_mem
  rw [one_mul] at h
  exact mul_left_cancel (a := r 1) (by rw [mul_one]; exact h.symm)

theorem gen_hom {N p : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep N (Ol p)} (hr : IsHom H r) :
    IsHom H (AutomorphyLiftingStatement.gen r) := fun a ha b hb => by
  simp only [AutomorphyLiftingStatement.gen]; rw [hr a ha b hb, map_mul]

theorem gen_one {N p : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep N (Ol p)} (hr : IsHom H r) :
    AutomorphyLiftingStatement.gen r 1 = 1 := by
  simp only [AutomorphyLiftingStatement.gen]; rw [rep_one hr, map_one]

theorem char0 {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld}
    {N q m Ew : ℕ} {S : Finset (Pl F)} {w : Fin q → Pl F} {φ τ : Fin q → G} (y : TaylorWilesGaloisPoint p ι E₀ N q m Ew S w φ τ)
    (i : Fin q) (k : ℕ) (hφ : φ i ∈ Gal F) (hτ : τ i ∈ Gal F)
    (hx : xiQ (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ol p)) y.t i ≠ 0)
    (hc : crossQ Ew (fun i => qu p (w i)) y.t y.b2 i ≠ 0) :
    (AutomorphyLiftingStatement.gen y.r (τ i * (φ i)⁻¹ ^ k)).val.trace - (AutomorphyLiftingStatement.gen y.r ((φ i)⁻¹ ^ k)).val.trace -
      ∑ s, (((y.δ (i, s) : Ol p) : Ql p) - 1) * ((y.t (i, s) : Ol p) : Ql p) ^ k = 0 := by
  obtain ⟨β, hcp, htr, -⟩ := y.shape i hx hc
  have hr : IsHom (Gal F) y.r := y.at'.1.1
  have hg := gen_hom hr
  have h1 := gen_one hr
  have hφi : (φ i)⁻¹ ∈ Gal F := inv_mem hφ
  have e1 : (AutomorphyLiftingStatement.gen y.r (τ i * (φ i)⁻¹ ^ k)).val =
      (AutomorphyLiftingStatement.gen y.r (τ i)).val * (AutomorphyLiftingStatement.gen y.r (φ i)⁻¹).val ^ k := by
    rw [hg _ hτ _ (pow_mem hφi k), hom_pow hg h1 hφi k, Units.val_mul, Units.val_pow_eq_pow_val]
  have e0 : (AutomorphyLiftingStatement.gen y.r ((φ i)⁻¹ ^ k)).val = (AutomorphyLiftingStatement.gen y.r (φ i)⁻¹).val ^ k := by
    rw [hom_pow hg h1 hφi k, Units.val_pow_eq_pow_val]
  have hcp' : (AutomorphyLiftingStatement.gen y.r (φ i)⁻¹).val.charpoly = ∏ s : Fin m ⊕ Fin (N - m),
      (Polynomial.X - Polynomial.C (Sum.elim (fun s => ((y.t (i, s) : Ol p) : Ql p))
        (fun s => ((β s : Ol p) : Ql p)) s)) := by
    rw [Fintype.prod_sum_type, hcp]; rfl
  rw [e1, e0, htr k, NRCRlA.trace_pow_of_charpoly _ _ hcp' k, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, sub_mul, one_mul, Finset.sum_sub_distrib]
  push_cast
  ring

theorem kap_eq {F : Fld} {p : ℕ} [Fact p.Prime] {m K : ℕ} {E' : Cf p} {χ : G →* ℤ_[p]ˣ}
    {ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)} {κ : G → (FramedDeformation.Trc E' K)ˣ} (hT : Trip F χ ρ ρ₂ κ) (g : G)
    (n : ℕ) (hg : ((χ g : ℤ_[p]ˣ) : ℤ_[p]) = n) (hn : (n : FramedDeformation.Trc E' K) = 1) : κ g = 1 := by
  obtain ⟨o, h1, h2⟩ := hT.hk g
  have ho : o = (n : OE E') := Subtype.ext (by rw [h2]; simp [WeightedShifting.sQ, hg])
  exact Units.ext (by rw [h1, ho, map_natCast, hn, Units.val_one])

theorem tr_map {A B : Type} [CommRing A] [CommRing B] {m : ℕ} (f : A →+* B) (M : Matrix (Fin m) (Fin m) A) :
    f M.trace = (f.mapMatrix M).trace := by
  simp [Matrix.trace, map_sum]

end NRCRlB
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace NRCRlMain

theorem lGqB_of (hG : NRCRkSt.GenT) (hA : NRCRkSt.LGqA) (hC : NRCRkSt.LGqC) : NRCRkSt.LGqB := by
  intro hT hN p _ m cΞ a hm
  obtain ⟨LA, hLA⟩ := hA hT hN p m cΞ a hm
  obtain ⟨LC, hLC⟩ := hC hT hN p m cΞ a hm
  refine ⟨max (max LA LC) cΞ, ?_⟩
  intro F _ _ ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J _ Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
    H13 H14 H15 H16 H17 H18 H19 L hL i k
  have hAi := hLA F ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
    H12 H13 H14 H15 H16 H17 H18 H19 L (by omega) i
  have hCi := hLC F ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
    H12 H13 H14 H15 H16 H17 H18 H19 L (by omega) i
  obtain ⟨hpw, hOv, hFr, hτm, hnm⟩ := H7 i
  have hφ : φ i ∈ Gal F := hFr.1
  have hτ : τ i ∈ Gal F := (Subgroup.mem_inf.1 hτm).2
  have hφi : (φ i)⁻¹ ∈ Gal F := inv_mem hφ
  let g1 : Gal F := ⟨τ i * (φ i)⁻¹ ^ k, mul_mem hτ (pow_mem hφi k)⟩
  let g0 : Gal F := ⟨(φ i)⁻¹ ^ k, pow_mem hφi k⟩
  let Q : MvPolynomial (Gal F ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) ℤ_[p] :=
    X (Sum.inl g1) - X (Sum.inl g0) - ∑ s : Fin m, (X (Sum.inr (Sum.inl (i, s))) - 1) *
      X (Sum.inr (Sum.inr (Sum.inl (i, s)))) ^ k
  let u : Gal F → OE E' := fun g => Classical.choose (Ideal.Quotient.mk_surjective (I := Ideal.span {((p : OE E') ^ K)})
    ((ρ g).trace * ((κ g ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) +
      (ρ₂ g).trace * ((κ g ^ (-j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K)))
  have hu : ∀ g : Gal F, NormFunctor.mkT E' K (u g) = (ρ g).trace * (κ g ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) +
      (ρ₂ g).trace * (κ g ^ (-j) : (FramedDeformation.Trc E' K)ˣ) := fun g =>
    Classical.choose_spec (Ideal.Quotient.mk_surjective _)
  have hQ : ∀ y, xiQ (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ol p)) (Xq y).t i ≠ 0 →
      crossQ Ew (fun i => qu p (w i)) (Xq y).t (Xq y).b2 i ≠ 0 →
      aeval (Sum.elim (fun g : Gal F => (AutomorphyLiftingStatement.gen (Xq y).r g).val.trace) (Sum.elim (fun z => (((Xq y).δ z : Ol p) : Ql p))
      (Sum.elim (fun z => (((Xq y).t z : Ol p) : Ql p)) fun z => (((Xq y).b2 z : Ol p) : Ql p)))) Q = 0 := by
    intro y hx hc
    simp only [Q, map_sub, map_sum, map_mul, map_pow, aeval_X, map_one, Sum.elim_inl, Sum.elim_inr]
    exact NRCRlB.char0 (Xq y) i k hφ hτ hx hc
  have hGi := hG hT p m cΞ a hm F ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8
    H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 i Q hQ u hu
  have hg1 : (g1 : G) = τ i * (φ i)⁻¹ ^ k := rfl
  have hg0 : (g0 : G) = (φ i)⁻¹ ^ k := rfl
  have hχφ : ((χ (φ i)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = (Ideal.absNorm (w i).asIdeal : ℕ) := H3.frob (w i) (Pq i) (φ i) hpw hOv hFr
  have hpP : (p : Zb) ∉ Pq i := by
    intro h; apply hpw
    have : (p : 𝓞 F) ∈ Ideal.comap (algebraMap (𝓞 F) Zb) (Pq i) := by
      rw [Ideal.mem_comap, map_natCast]; exact h
    rwa [← Ideal.under_def, hOv.2] at this
  have hχτ : χ (τ i) = 1 := H3.unr (Pq i) hOv.1 hpP (τ i) (Subgroup.mem_inf.1 hτm).1
  have hnk : (((Ideal.absNorm (w i).asIdeal) ^ k : ℕ) : FramedDeformation.Trc E' K) = 1 := by rw [Nat.cast_pow, hnm, one_pow]
  have hk1 : κ (τ i * (φ i)⁻¹ ^ k) = 1 := NRCRlB.kap_eq H10 _ _ (by
    rw [map_mul, map_pow, hχτ, one_mul, Units.val_pow_eq_pow_val, hχφ, Nat.cast_pow]) hnk
  have hk0 : κ ((φ i)⁻¹ ^ k) = 1 := NRCRlB.kap_eq H10 _ _ (by
    rw [map_pow, Units.val_pow_eq_pow_val, hχφ, Nat.cast_pow]) hnk
  have hρ := H10.h1
  have hρ₂ := H10.h2
  have e1 : ρ (τ i * (φ i)⁻¹ ^ k) = ρ (τ i) * ρ (φ i)⁻¹ ^ k := by
    rw [hρ.1 _ hτ _ (pow_mem hφi k), NRCRlB.hom_pow hρ.1 hρ.2.1 hφi k]
  have e2 : ρ₂ (τ i * (φ i)⁻¹ ^ k) = ρ₂ (τ i) * ρ₂ (φ i)⁻¹ ^ k := by
    rw [hρ₂.1 _ hτ _ (pow_mem hφi k), NRCRlB.hom_pow hρ₂.1 hρ₂.2.1 hφi k]
  have e3 : ρ ((φ i)⁻¹ ^ k) = ρ (φ i)⁻¹ ^ k := NRCRlB.hom_pow hρ.1 hρ.2.1 hφi k
  have e4 : ρ₂ ((φ i)⁻¹ ^ k) = ρ₂ (φ i)⁻¹ ^ k := NRCRlB.hom_pow hρ₂.1 hρ₂.2.1 hφi k
  let o : OE E' := u g1 - u g0 - ∑ s : Fin m, (δ (i, s) - 1) * t (i, s) ^ k
  have hno : ‖((o : OE E') : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ (K - cΞ) := by
    simp only [WeightedShifting.Cg, Q, map_sub, map_sum, map_mul, map_pow, aeval_X, map_one, Sum.elim_inl, Sum.elim_inr,
      sub_zero] at hGi
    simpa [o] using hGi
  have hmk : NormFunctor.mkT E' (K - L) o = 0 := by
    show Ideal.Quotient.mk _ o = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    apply LocalLiftingRing.dvd_of_norm
    · push_cast; exact pow_ne_zero _ LocalLiftingRing.l_ne
    · push_cast; rw [norm_pow]
      exact hno.trans (pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le (by omega))
  have hfm : ∀ z, truncationReduction₂ E' (Nat.sub_le K L) (NormFunctor.mkT E' K z) = NormFunctor.mkT E' (K - L) z := fun z =>
    Ideal.Quotient.factor_mk _ _
  have hval : NormFunctor.mkT E' K o = (ρ (τ i) * ρ (φ i)⁻¹ ^ k).trace + (ρ₂ (τ i) * ρ₂ (φ i)⁻¹ ^ k).trace -
      ((ρ (φ i)⁻¹ ^ k).trace + (ρ₂ (φ i)⁻¹ ^ k).trace) -
      ∑ s, (NormFunctor.mkT E' K (δ (i, s)) - 1) * NormFunctor.mkT E' K (t (i, s)) ^ k := by
    simp only [o, map_sub, map_sum, map_mul, map_pow, map_one, hu, hg1, hg0, hk1, hk0, one_zpow, Units.val_one,
      mul_one, e1, e2, e3, e4]
  have key := congrArg (truncationReduction₂ E' (Nat.sub_le K L)) hval
  rw [hfm, hmk] at key
  have hC1 : (truncationReduction₂ E' (Nat.sub_le K L)).mapMatrix (ρ₂ (τ i)) = 1 := (hCi _ hτm).1
  have hA1 : ((truncationReduction₂ E' (Nat.sub_le K L)).mapMatrix (ρ (φ i)⁻¹)).charpoly =
      ∏ s, (Polynomial.X - Polynomial.C (NormFunctor.mkT E' (K - L) (t (i, s)))) := by
    rw [RingHom.mapMatrix_apply, Matrix.charpoly_map, hAi]
  simp only [map_sub, map_add, map_sum, map_mul, map_pow, map_one, hfm, NRCRlB.tr_map (truncationReduction₂ E' (Nat.sub_le K L))]
    at key ⊢
  rw [hC1, one_mul, NRCRlA.trace_pow_of_charpoly _ _ hA1 k] at key
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib] at key
  linear_combination -key

end NRCRlMain
end AutomorphicCohomology
end
end
