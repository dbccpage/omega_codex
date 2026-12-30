import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.ProductLift
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CoboundaryAntisymmetrisation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.BocksteinCupProduct
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GeneralLinearFaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviProjection
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.CellFiltration
section
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ExtendedWeightFiltration
open WeightedDegreeShifting

theorem filt {S ΓP ΓM : Type} [CommRing S] [Group ΓP] [Group ΓM] (π : ΓP →* ΓM) (p k s : ℕ) {d dM : ℕ}
    (V : ΓP →* Matrix (Fin d) (Fin d) S) (WM' : ΓM →* Matrix (Fin dM) (Fin dM) S) (κ : Matrix (Fin dM) (Fin d) S)
    (dd : ΓP) (ew : ℕ → S) (Fl : ℕ → Submodule S (Fin d → quotientByPow S p k))
    (h1 : ∀ γ, κ * V γ = WM' (π γ) * κ) (hW : IsStableFiltrationModPrimePow π p k V dd Fl ew) (h0 : Fl 0 = ⊥)
    (h6 : ∀ v, v ∈ Fl s ↔ κ.map (algebraMap S (quotientByPow S p k)) *ᵥ v = 0) :
    ∃ F : ℕ → Submodule S (Fin d → quotientByPow S p k), F 0 = ⊥ ∧ F (s + 1) = ⊤ ∧ Monotone F ∧
      (∀ i γ, ∀ v ∈ F i, wRep p k d V γ v ∈ F i) ∧
      (∀ i γ, π γ = 1 → ∀ v ∈ F (i + 1), wRep p k d V γ v - v ∈ F i) := by
  refine ⟨fun n => if n ≤ s then Fl n else ⊤, by simp [h0], by simp, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases hb : b ≤ s
    · have ha : a ≤ s := le_trans hab hb
      simp only [ha, hb, if_true]
      exact hW.mono hab
    · simp only [hb, if_false]
      exact le_top
  · intro i γ v hv
    by_cases hi : i ≤ s
    · simp only [hi, if_true] at hv ⊢
      exact hW.stab i γ v hv
    · simp only [hi, if_false] at hv ⊢
      exact Submodule.mem_top
  · intro i γ hγ v hv
    by_cases hi : i + 1 ≤ s
    · have hi' : i ≤ s := by omega
      simp only [hi, hi', if_true] at hv ⊢
      exact hW.triv i γ hγ v hv
    · by_cases hs : i = s
      · subst hs
        simp only [le_refl, if_true]
        rw [h6, Matrix.mulVec_sub]
        have e : κ.map (algebraMap S (quotientByPow S p k)) * (V γ).map (algebraMap S (quotientByPow S p k)) =
            κ.map (algebraMap S (quotientByPow S p k)) := by
          rw [← Matrix.map_mul, h1, hγ, map_one, Matrix.one_mul]
        show κ.map (algebraMap S (quotientByPow S p k)) *ᵥ ((V γ).map (algebraMap S (quotientByPow S p k)) *ᵥ v) - _ = 0
        rw [Matrix.mulVec_mulVec, e, sub_self]
      · have hi' : ¬ i ≤ s := by omega
        simp only [hi', if_false]
        exact Submodule.mem_top

end ExtendedWeightFiltration
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (headProd IsCoc IsCob)
open AutomorphicCohomology (coefficientModule coefficientRepresentation)
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace KappaBilinearScalars
open WeightedDegreeShifting CoordinateCupCocycleModPow

variable {S T 𝔐 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝔐] {KM : Subgroup 𝔐}
  (aM : (ArithmeticGroupCohomology.Level.triv S KM).Act T) (p k : ℕ) {d dM : ℕ}

def kap (κ : Matrix (Fin dM) (Fin d) S) : ArithmeticGroupCohomology.Fn aM (Fin d → quotientByPow S p k) →ₗ[T] ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k) :=
  ReductionKernelSection₂.fnLin aM ((Matrix.mulVecLin (κ.map (algebraMap S (quotientByPow S p k)))).restrictScalars S)

theorem kap_bil (κ : Matrix (Fin dM) (Fin d) S) (X : Matrix (Fin d) (Fin dM) (quotientByPow S p k))
    (F : ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k)) :
    kap aM p k κ (bil aM p k d dM X F) = bil aM p k dM dM (κ.map (algebraMap S (quotientByPow S p k)) * X) F :=
  ArithmeticGroupCohomology.Fn.ext fun g => by
    show κ.map (algebraMap S (quotientByPow S p k)) *ᵥ (X *ᵥ F.val g) = (κ.map (algebraMap S (quotientByPow S p k)) * X) *ᵥ F.val g
    rw [Matrix.mulVec_mulVec]

theorem kap_eqv {ΓP ΓM : Type} [Group ΓP] [Group ΓM] (π : ΓP →* ΓM) (ιM : ΓM →* 𝔐) (V : ΓP →* Matrix (Fin d) (Fin d) S)
    (WM' : ΓM →* Matrix (Fin dM) (Fin dM) S) (κ : Matrix (Fin dM) (Fin d) S) (h1 : ∀ γ, κ * V γ = WM' (π γ) * κ)
    (γ : ΓP) (F : ArithmeticGroupCohomology.Fn aM (Fin d → quotientByPow S p k)) :
    kap aM p k κ (coefficientRepresentation aM (wRep p k d V) (ιM.comp π) γ F) = coefficientRepresentation aM (wRep p k dM WM') ιM (π γ) (kap aM p k κ F) :=
  ArithmeticGroupCohomology.Fn.ext fun g => by
    show κ.map (algebraMap S (quotientByPow S p k)) *ᵥ ((V γ).map (algebraMap S (quotientByPow S p k)) *ᵥ F.val ((ιM (π γ))⁻¹ * g)) =
      (WM' (π γ)).map (algebraMap S (quotientByPow S p k)) *ᵥ (κ.map (algebraMap S (quotientByPow S p k)) *ᵥ F.val ((ιM (π γ))⁻¹ * g))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, h1]

theorem nsmul_val {N : Type} [AddCommGroup N] [Module S N] (m : ℕ) (F : ArithmeticGroupCohomology.Fn aM N) (g : 𝔐) :
    (m • F).val g = m • F.val g := by
  induction m with
  | zero => simp only [zero_smul]; rfl
  | succ m ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl

theorem residue_scalar_smul_val (c : ZMod (p ^ k)) (F : ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k)) (g : 𝔐) :
    (ResidueScalarsMonomialCocycle.residueScalar T (p ^ k) c • F).val g = zmodResidue S p k c • F.val g := by
  rw [ResidueScalarsMonomialCocycle.residueScalar, Nat.cast_smul_eq_nsmul, nsmul_val, zmodResidue, Nat.cast_smul_eq_nsmul]

theorem algebraMap_smul_fn_val {N : Type} [AddCommGroup N] [Module S N] (s : S) (F : ArithmeticGroupCohomology.Fn aM N) (g : 𝔐) :
    (algebraMap S T s • F).val g = s • F.val g := by
  rw [algebraMap_smul]; rfl

theorem bil_scal (c : quotientByPow S p k) (F : ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k)) (g : 𝔐) :
    (bil aM p k dM dM (c • (1 : Matrix (Fin dM) (Fin dM) (quotientByPow S p k))) F).val g = c • F.val g := by
  rw [bil_val, Matrix.smul_mulVec, Matrix.one_mulVec]

end KappaBilinearScalars
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (headProd IsCoc IsCob)
open AutomorphicCohomology (coefficientModule coefficientRepresentation)
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CupAlphaFormula
open WeightedDegreeShifting CoordinateCupCocycleModPow BilinearCupProduct₂ KappaBilinearScalars

variable {S T ΓP ΓM 𝔐 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ΓP] [Group ΓM] [Group 𝔐]
  {KM : Subgroup 𝔐} (aM : (ArithmeticGroupCohomology.Level.triv S KM).Act T) (π : ΓP →* ΓM) (ιM : ΓM →* 𝔐) (p k : ℕ) {d dM : ℕ}

theorem hp_one {n : ℕ} (γ : Fin (1 + n) → ΓP) : headProd γ 1 = γ ⟨0, by omega⟩ :=
  (ResidueScalarsMonomialCocycle.headProd_split (show 1 + n = n + 1 by omega) γ 0).trans (by rw [ResidueScalarsMonomialCocycle.headProd_zero, mul_one]; rfl)

theorem hp_tail {n m : ℕ} (γ : Fin (1 + n) → ΓP) (hm : m ≤ n) :
    headProd γ (1 + m) = γ ⟨0, by omega⟩ * headProd (fun i : Fin n => γ ⟨1 + i.val, by omega⟩) m := by
  rw [show 1 + m = m + 1 by omega, ResidueScalarsMonomialCocycle.headProd_split (show 1 + n = n + 1 by omega) γ m]
  congr 2
  funext i
  exact congrArg γ (Fin.ext (by simp; omega))

theorem hp_tail' {N n m m' : ℕ} (hN : N = 1 + n) (hm' : m' = 1 + m) (γ : Fin N → ΓP) (hm : m ≤ n) :
    headProd γ m' = γ ⟨0, by omega⟩ * headProd (fun i : Fin n => γ ⟨1 + i.val, by omega⟩) m := by
  subst hN hm'
  exact hp_tail γ hm

theorem twistedTranslationRep_val {N : Type} [AddCommGroup N] [Module S N] (ρ : Representation S ΓM N) (γ : ΓM) (F : ArithmeticGroupCohomology.Fn aM N)
    (g : 𝔐) : (coefficientRepresentation aM ρ ιM γ F).val g = ρ γ (F.val ((ιM γ)⁻¹ * g)) := rfl

theorem wRep_mv {n : ℕ} (W : ΓM →* Matrix (Fin n) (Fin n) S) (x : ΓM) (v : Fin n → quotientByPow S p k) :
    wRep p k n W x v = (W x).map (algebraMap S (quotientByPow S p k)) *ᵥ v := rfl

theorem formula (R Ra b q : ℕ) (hR : Ra < R) (y : ΓP → Fin R → ZMod (p ^ k))
    (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (V : ΓP →* Matrix (Fin d) (Fin d) S)
    (WM WM' : ΓM →* Matrix (Fin dM) (Fin dM) S) (κ : Matrix (Fin dM) (Fin d) S) (h1 : ∀ γ, κ * V γ = WM' (π γ) * κ)
    (h7 : ∀ x v, wRep p k dM WM' x v = (A x).det.val • wRep p k dM WM x v) (Lm : S)
    (ω : (Fin Ra → ΓP) → Matrix (Fin d) (Fin dM) (quotientByPow S p k))
    (hω : ∀ δ, κ.map (algebraMap S (quotientByPow S p k)) * ω δ =
      (algebraMap S (quotientByPow S p k) Lm * zmodResidue S p k (determinantCochain π y A (lastCoordinates R Ra hR.le) δ)) • 1)
    (e : Fin b → Fin R) (z : (Fin q → ΓM) → ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k)) [NeZero (p ^ k)]
    (γ : Fin (1 + Ra + b + q) → ΓP) :
    kap aM p k κ ((y (γ ⟨0, by omega⟩) ⟨0, by omega⟩).val • coefficientRepresentation aM (wRep p k d V) (ιM.comp π) (γ ⟨0, by omega⟩)
      (cupInflation aM π ιM p k WM (cupWithCoordinateCochain p k ω (fun δ => zmodResidue S p k (mono y e δ))) z
        (fun i : Fin (Ra + b + q) => γ ⟨1 + i.val, by omega⟩))) =
    ResidueScalarsMonomialCocycle.residueScalar T (p ^ k) (y (γ ⟨0, by omega⟩) ⟨0, by omega⟩ * (A (π (γ ⟨0, by omega⟩))).det *
      determinantCochain π y A (lastCoordinates R Ra hR.le) (fun i => γ ⟨1 + i.val, by omega⟩) *
      mono y e (fun i => γ ⟨1 + Ra + i.val, by omega⟩)) •
      coefficientRepresentation aM (wRep p k dM WM) ιM (π (headProd γ (1 + Ra + b)))
        ((algebraMap S T Lm • z) fun i => π (γ (Fin.natAdd (1 + Ra + b) i))) := by
  rw [map_nsmul, kap_eqv aM p k π ιM V WM' κ h1, cupInflation_apply, kap_bil, cupWithCoordinateCochain_apply, Matrix.mul_smul, hω, smul_smul]
  refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
  rw [nsmul_val, residue_scalar_smul_val, twistedTranslationRep_val, twistedTranslationRep_val, h7, bil_scal, twistedTranslationRep_val, Pi.smul_apply, algebraMap_smul_fn_val,
    wRep_mv, wRep_mv, wRep_mv, hp_tail' (show 1 + Ra + b + q = 1 + (Ra + b + q) by omega)
      (show 1 + Ra + b = 1 + (Ra + b) by omega) γ (show Ra + b ≤ Ra + b + q by omega),
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← map_mul, ← map_mul, map_mul π, map_mul ιM,
    mul_inv_rev, mul_assoc, ← Nat.cast_smul_eq_nsmul (quotientByPow S p k), ← Nat.cast_smul_eq_nsmul (quotientByPow S p k),
    ← algebraMap_smul (quotientByPow S p k) Lm, Matrix.mulVec_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  · simp only [Fin.val_castAdd, Fin.val_natAdd, ← Nat.add_assoc]
    rw [zres_map_mul, zres_map_mul, zres_map_mul]
    simp only [zmodResidue]
    ring
  · rw [mul_assoc]
    congr 3
    funext i
    exact congrArg (fun t => π (γ t)) (Fin.ext (by simp; omega))

end CupAlphaFormula
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (headProd IsCoc IsCob)
open AutomorphicCohomology (coefficientModule coefficientRepresentation)
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CupAlphaCoboundary
open WeightedDegreeShifting CoordinateCupCocycleModPow BilinearCupProduct₂ KappaBilinearScalars CupAlphaFormula

def eB (R b : ℕ) (h : b + 1 ≤ R) : Fin b → Fin R := fun j => ⟨j.val + 1, by have := j.isLt; omega⟩

theorem cob_cast {Λ G A : Type} [CommRing Λ] [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A)
    {n m : ℕ} (h : n = m) (f : (Fin n → G) → A) (hf : ArithmeticGroupCohomology.LerayHirschCup.Cob ρ n f) :
    ArithmeticGroupCohomology.LerayHirschCup.Cob ρ m (fun γ => f fun i => γ (Fin.cast h i)) := by
  subst h
  simpa using hf

theorem pi_zero_of_cob {Λ G : Type} [CommRing Λ] [Group G] (M : Rep.{0} Λ G) (q : ℕ) (w : cocycles M q)
    (h : IsCob M q (iCocycles M q w)) : (groupCohomology.π M q).hom w = 0 := by
  cases q with
  | zero =>
    have e : w = 0 := (ModuleCat.mono_iff_injective (iCocycles M 0)).1 inferInstance (by rw [map_zero]; exact h)
    rw [e, map_zero]
  | succ q =>
    obtain ⟨β, hβ⟩ := h
    exact ArithmeticGroupCohomology.LerayHirschCup.pi_eq_zero M q w β hβ

theorem notin_last {R Ra : ℕ} (hR : Ra ≤ R) (i : Fin R) (h : i ∉ Set.range (lastCoordinates R Ra hR)) : i.val < R - Ra := by
  by_contra hc
  exact h ⟨⟨i.val - (R - Ra), by omega⟩, Fin.ext (by simp [lastCoordinates]; omega)⟩

theorem step3 (hCT : CupInjT) {S T ΓP ΓM 𝔐 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ΓP] [Group ΓM]
    [Group 𝔐] {KM : Subgroup 𝔐} (aM : (ArithmeticGroupCohomology.Level.triv S KM).Act T) (π : ΓP →* ΓM) (ιM : ΓM →* 𝔐) (p k R Ra b q : ℕ)
    {d dM : ℕ} (hp : p.Prime) (hk : 0 < k) (hR : Ra < R) (hb : b + 1 ≤ R - Ra)
    (y : ΓP → Fin R → ZMod (p ^ k)) (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k)))
    (hsurj : Function.Surjective π) (hy : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h))
    (hA : ∀ x a b, (a.val < R - Ra ∨ b.val < R - Ra) → A x a b = if a = b then 1 else 0)
    (hHasMonomialCohomologyBasis : HasMonomialCohomologyBasis (ZMod (p ^ k)) π.ker y)
    (V : ΓP →* Matrix (Fin d) (Fin d) S) (WM WM' : ΓM →* Matrix (Fin dM) (Fin dM) S) (κ : Matrix (Fin dM) (Fin d) S)
    (h1 : ∀ γ, κ * V γ = WM' (π γ) * κ) (h7 : ∀ x v, wRep p k dM WM' x v = (A x).det.val • wRep p k dM WM x v)
    (Lm : S) (ω : (Fin Ra → ΓP) → Matrix (Fin d) (Fin dM) (quotientByPow S p k))
    (hω : ∀ δ, κ.map (algebraMap S (quotientByPow S p k)) * ω δ =
      (algebraMap S (quotientByPow S p k) Lm * zmodResidue S p k (determinantCochain π y A (lastCoordinates R Ra hR.le) δ)) • 1)
    (lamP : ΓP →* Multiplicative (ZMod (p ^ k))) (hlam : ∀ γ, Multiplicative.toAdd (lamP γ) = y γ ⟨0, by omega⟩)
    (zc : cocycles (coefficientModule aM (wRep p k dM WM) ιM) q)
    (hcob : IsCob (coefficientModule aM (wRep p k d V) (ιM.comp π)) (1 + (Ra + b + q)) (fun γ =>
      lamCupV (coefficientModule aM (wRep p k d V) (ιM.comp π)) p k lamP (fun j => γ (Fin.castAdd (Ra + b + q) j))
        ((coefficientModule aM (wRep p k d V) (ιM.comp π)).ρ (headProd γ 1)
          (cupInflation aM π ιM p k WM (cupWithCoordinateCochain p k ω (fun δ => zmodResidue S p k (mono y (eB R b (by omega)) δ)))
            (iCocycles _ q zc) (fun i => γ (Fin.natAdd 1 i)))))) :
    algebraMap S T ((Ra.factorial : S) ^ 2 * Lm) • (groupCohomology.π (coefficientModule aM (wRep p k dM WM) ιM) q).hom zc = 0 := by
  have h1k : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.one_lt
  have : NeZero (p ^ k) := ⟨by omega⟩
  have hc1 := ArithmeticGroupCohomology.LerayHirschCup.cob_map (coefficientModule aM (wRep p k d V) (ιM.comp π)).ρ
    (Rep.res π (coefficientModule aM (wRep p k dM WM') ιM)).ρ (kap aM p k κ)
    (fun g a => kap_eqv aM p k π ιM V WM' κ h1 g a) _ _ ((ArithmeticGroupCohomology.LerayHirschCup.isCob_iff _ _ _).1 hcob)
  have hc2 := cob_cast _ (show 1 + (Ra + b + q) = 1 + Ra + b + q by omega) _ hc1
  have finj : Function.Injective (lastCoordinates R Ra hR.le) := fun u v h => Fin.ext (by
    have := congrArg Fin.val h; simp [lastCoordinates] at this; omega)
  have einj : Function.Injective (eB R b (show b + 1 ≤ R by omega)) := fun u v h => Fin.ext (by
    have := congrArg Fin.val h; simp [eB] at this; omega)
  have h0f : (⟨0, by omega⟩ : Fin R) ∉ Set.range (lastCoordinates R Ra hR.le) := by
    rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [lastCoordinates] at this; omega
  have h0e : (⟨0, by omega⟩ : Fin R) ∉ Set.range (eB R b (show b + 1 ≤ R by omega)) := by
    rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [eB] at this
  have hdisj : Disjoint (Set.range (lastCoordinates R Ra hR.le)) (Set.range (eB R b (show b + 1 ≤ R by omega))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have := congrArg Fin.val hj; simp [lastCoordinates, eB] at this; omega
  have hA' : ∀ x i i', (i ∉ Set.range (lastCoordinates R Ra hR.le) ∨ i' ∉ Set.range (lastCoordinates R Ra hR.le)) →
      A x i i' = if i = i' then 1 else 0 := fun x i i' h =>
    hA x i i' (h.imp (notin_last hR.le i) (notin_last hR.le i'))
  have hVia : Via (ResidueScalarsMonomialCocycle.residueScalar T (p ^ k)) (coefficientModule aM (wRep p k dM WM) ιM).V :=
    ResidueScalarsMonomialCocycle.via h1k (fun F => BocksteinCupClass.kill aM F)
  have hj : ∀ x (v : (coefficientModule aM (wRep p k dM WM) ιM).V), (coefficientModule aM (wRep p k dM WM') ιM).ρ x
      (LinearEquiv.refl T _ v) = ResidueScalarsMonomialCocycle.residueScalar T (p ^ k) (A x).det • LinearEquiv.refl T _
        ((coefficientModule aM (wRep p k dM WM) ιM).ρ x v) := fun x v => ArithmeticGroupCohomology.Fn.ext fun g => by
    rw [LinearEquiv.refl_apply, LinearEquiv.refl_apply, residue_scalar_smul_val]
    show wRep p k dM WM' x (v.val ((ιM x)⁻¹ * g)) = _ • wRep p k dM WM x (v.val ((ιM x)⁻¹ * g))
    rw [h7, zmodResidue, Nat.cast_smul_eq_nsmul]
  have hz : IsCoc (coefficientModule aM (wRep p k dM WM) ιM) q
      (algebraMap S T Lm • iCocycles (coefficientModule aM (wRep p k dM WM) ιM) q zc) := by
    have h0 : IsCoc (coefficientModule aM (wRep p k dM WM) ιM) q (iCocycles (coefficientModule aM (wRep p k dM WM) ιM) q zc) :=
      ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle _ q zc
    unfold IsCoc at h0 ⊢
    rw [map_smul, h0, smul_zero]
  have hCI := hCT T (ZMod (p ^ k)) ΓP ΓM π R Ra b q y A ⟨0, by omega⟩ (lastCoordinates R Ra hR.le) (eB R b (by omega))
    (ResidueScalarsMonomialCocycle.residueScalar T (p ^ k)) (coefficientModule aM (wRep p k dM WM) ιM) (coefficientModule aM (wRep p k dM WM') ιM) (LinearEquiv.refl T _)
    hsurj finj einj h0f h0e hdisj hy hA' hHasMonomialCohomologyBasis hVia hj _ hz ((ArithmeticGroupCohomology.LerayHirschCup.isCob_iff _ _ _).2 (by
      convert hc2 using 1
      funext γ
      simp only [lamCupV, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, LinearEquiv.refl_apply]
      have hh : 1 + (Ra + b + q) = 1 + Ra + b + q := by omega
      have e1 : (fun i : Fin (Ra + b + q) => γ (Fin.cast hh (Fin.natAdd 1 i))) =
          fun i => γ ⟨1 + i.val, by omega⟩ := funext fun i => congrArg γ (Fin.ext (by simp))
      have e2 : headProd (fun i : Fin (1 + (Ra + b + q)) => γ (Fin.cast hh i)) 1 = γ ⟨0, by omega⟩ :=
        (hp_one _).trans (congrArg γ (Fin.ext rfl))
      have e3 : γ (Fin.cast hh (Fin.castAdd (Ra + b + q) 0)) = γ ⟨0, by omega⟩ := congrArg γ (Fin.ext rfl)
      rw [e1, e2, e3, hlam]
      exact (formula aM π ιM p k R Ra b q hR y A V WM WM' κ h1 h7 Lm ω hω (eB R b (by omega))
        (iCocycles _ q zc) γ).symm))
  have e : (Ra.factorial ^ 2) • (algebraMap S T Lm • iCocycles (coefficientModule aM (wRep p k dM WM) ιM) q zc) =
      iCocycles (coefficientModule aM (wRep p k dM WM) ιM) q (algebraMap S T ((Ra.factorial : S) ^ 2 * Lm) • zc) := by
    rw [map_smul, map_mul, mul_smul, map_pow, map_natCast, ← Nat.cast_smul_eq_nsmul T, Nat.cast_pow]
  rw [e] at hCI
  have h9 := pi_zero_of_cob _ q _ hCI
  rwa [map_smul] at h9

end CupAlphaCoboundary
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (headProd IsCoc IsCob)
open AutomorphicCohomology (coefficientModule coefficientRepresentation)
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CupAlphaConclusion
open WeightedDegreeShifting CoordinateCupCocycleModPow BilinearCupProduct₂ BilinearAlphaExistence CupAlphaCoboundary

theorem cob_of_pi' {Λ G : Type} [CommRing Λ] [Group G] (M : Rep.{0} Λ G) (m : ℕ) (hm : 0 < m) (z : cocycles M m)
    (h : (groupCohomology.π M m).hom z = 0) : IsCob M m (iCocycles M m z) := by
  cases m with
  | zero => omega
  | succ m => exact ArithmeticGroupCohomology.LerayHirschCup.cob_of_pi M m z h

theorem cupAlpha_of (hCmp : UnipotentCoefficientComparison) (hN1 : IntegralDuality.InteriorMapNaturality) (hN3 : IntegralDuality.InteriorCupNaturality) (hCT : CupInjT) (hAlt : AltCoh) : CupAlpha := by
  intro S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM _ _ _ _ _ _ _ _ _ _ _ _ i π ιu ιP ιM j pr K au o aM p k R Ra D d y A lam dd uI Wu
    𝒜P 𝒜M m a' hWD hm ha'o dM s WM WM' κ e₀ Fl h1 h2 h3 h4 h5 h6 h7 hR Lm ω hωc hωe q hq1 hq2
  obtain ⟨b, rfl⟩ : ∃ b, D = Ra + b + q + 1 := ⟨D - 1 - Ra - q, by omega⟩
  have hb : b + 1 ≤ R - Ra := by omega
  have hp := hWD.prime
  have hk := hWD.pos
  have h1k : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.one_lt
  have : NeZero (p ^ k) := ⟨by omega⟩
  have hpk : ((p : ZMod (p ^ k))) ^ k = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hHasMonomialCohomologyBasis := hAlt ΓP (ZMod (p ^ k)) p k R π.ker y hp hpk hWD.par.hasLatticeOfIndexPrimeTo₂
  have he : ∀ jj, (eB R b (by omega) jj).val < R - Ra := fun jj => by simp [eB]; omega
  have hΩ := isCoc_cupWithCoordinateCochain p k π (Wu.comp i) WM ω hωc (fun δ => zmodResidue S p k (mono y (eB R b (by omega)) δ))
    (fun g => MonomialCochainCocycle.dG_zres_mono_eq_zero π p k R Ra b hk hp y A hWD.crossedHomMul hWD.blk (eB R b (by omega)) he g)
  obtain ⟨α₀, hα₀, hα₀I⟩ := alpha0_ex aM π ιM p k (Wu.comp i) WM hN3 𝒜P 𝒜M m hm (q := q) _ hΩ
  obtain ⟨F, hF0, hFs, hFm, hFst, hFtr⟩ := ExtendedWeightFiltration.filt π p k s (Wu.comp i) WM' κ dd _ Fl h1 h4 h5 h6
  have vS : Via (ResidueScalarsMonomialCocycle.residueScalar S (p ^ k)) (Fin d → quotientByPow S p k) :=
    ResidueScalarsMonomialCocycle.via h1k (fun v => funext fun ii => ResidueScalarsMonomialCocycle.kill_quot S p k (v ii))
  obtain ⟨u, -, hu⟩ := hCmp S T (ZMod (p ^ k)) ΓP ΓM 𝔓 𝔐 (Fin d → quotientByPow S p k) ιP ιM π pr (K.comap j) p k R (s + 1) y
    (ResidueScalarsMonomialCocycle.residueScalar S (p ^ k)) a' aM (wRep p k d (Wu.comp i)) F hp hpk vS hWD.par
    (fun t => by rw [ha'o]; exact hWD.opM t) hF0 hFs hFm hFst hFtr
  obtain ⟨eN, heN⟩ := hu (Ra + b + q)
  refine ⟨eN.toLinearMap ∘ₗ α₀, fun x hx => ?_, fun lc hlc x hx0 => ?_⟩
  · exact hN1 ΓP ΓP YP YP T T 𝒜P 𝒜P (coefficientModule aM (wRep p k d (Wu.comp i)) (ιM.comp π)) _
      (IntegralDuality.Mor.ofLe (𝒜 := 𝒜P) (ℬ := IntegralDuality.InvariantDownwardFamily.emp) (𝒜' := 𝒜P) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ h => h) fun _ _ h => h)
      u.hom.toLinearMap.toAddMonoidHom (Ra + b + q) eN.toLinearMap.toAddMonoidHom
      (fun γ v => Rep.hom_comm_apply u γ v) heN _ (hα₀I x hx)
  · obtain ⟨zc, rfl⟩ := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj _ q x
    obtain ⟨z', hz', hα₀z⟩ := hα₀ zc
    obtain ⟨z3, hz3, heNz'⟩ := heN z'
    obtain ⟨z6, hz6, hlz⟩ := hlc z3
    obtain ⟨lc2, hlc2⟩ := BocksteinCupClass.alpha_ex aM (ιM.comp π) hp hk (Wu.comp i) (lam.comp i) (Ra + b + q)
    obtain ⟨z8, hz8, -⟩ := hlc2 z'
    obtain ⟨eN', heN'⟩ := hu (1 + (Ra + b + q))
    obtain ⟨z9, hz9, heNz8⟩ := heN' z8
    have h6z : (groupCohomology.π _ _).hom z6 = 0 := by
      rw [← hlz]
      erw [← heNz', ← hα₀z]
      exact hx0
    have h69 : z9 = z6 := ResidueScalarsMonomialCocycle.cocycles_eq _ z9 z6 (fun γ => by
      erw [hz9 γ, hz6 γ, hz8, hz3]
      simp only [lamCupV, MonoidHom.id_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply,
        LinearMap.toAddMonoidHom_coe, map_nsmul]
      erw [Rep.hom_comm_apply u]
      rfl)
    have h8 : (groupCohomology.π _ _).hom z8 = 0 := by
      apply eN'.injective
      rw [map_zero]
      erw [heNz8, h69]
      exact h6z
    have hcob := cob_of_pi' _ _ (by omega) z8 h8
    exact step3 hCT aM π ιM p k R Ra b q hp hk hR hb y A hWD.par.surj.1 hWD.crossedHomMul hWD.blk hHasMonomialCohomologyBasis (Wu.comp i) WM WM' κ h1
      h7 Lm ω hωe (lam.comp i) (fun γ => hWD.lam0 γ) zc (by
        convert hcob using 1
        funext γ
        rw [hz8 γ, hz']
        rfl)

end CupAlphaConclusion
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ prodGL localComponentGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriLevelMembership
open AutomorphicCohomology.CongruenceLevelIdempotent AutomorphicCohomology.SphericalLevelStatements WeightedShifting.LocalHeckeOperators WeightedShifting.CongruenceLevelNeat WeightedShifting.IntermediateLevelNeat
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}
theorem isLev_inf {J₁ J₂ : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))} (h₁ : IsLev J₁) (h₂ : IsLev J₂) :
    IsLev (J₁ ⊓ J₂) := by
  refine ⟨fun w => ⟨(h₁.1 w).1.inter (h₂.1 w).1, inf_le_left.trans (h₁.1 w).2⟩, (h₁.2.union h₂.2).subset fun w hw => ?_⟩
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  apply hw
  show J₁ w ⊓ J₂ w = _
  rw [h.1, h.2, inf_idem]
theorem mem_iwahoriLevel_iff (p : ℕ) [Fact p.Prime] {S : Finset (Pl F)} {v : Pl F} {g : GLa F n} :
    g ∈ (UnitaryCusps.Face.iwahoriPairLevel p n S v).K ↔ ∀ w, w ∉ S → localComponentGL w g ∈ UnitaryCusps.Face.iwahoriAtConjugatePair v n w := by
  show g ∈ prodGL _ ↔ _
  rw [mem_prod]
  refine ⟨fun h w hw => by simpa [hw] using h w, fun h w => ?_⟩
  by_cases hw : w ∈ S
  · simp [hw]
  · simpa [hw] using h w hw
theorem mem_integralLevel_iff (Λ : Type) [CommRing Λ] {S : Finset (Pl F)} {g : GLa F n} :
    g ∈ (sphericalLevelOverRing Λ n S).K ↔ ∀ w, w ∉ S → localComponentGL w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  show g ∈ prodGL _ ↔ _
  rw [mem_prod]
  refine ⟨fun h w hw => by simpa [hw] using h w, fun h w => ?_⟩
  by_cases hw : w ∈ S
  · simp [hw]
  · simpa [hw] using h w hw
end IwahoriLevelMembership
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ prodGL localComponentGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriLevelIntersection
open AutomorphicCohomology.CongruenceLevelIdempotent AutomorphicCohomology.SphericalLevelStatements WeightedShifting.LocalHeckeOperators WeightedShifting.CongruenceLevelNeat WeightedShifting.IntermediateLevelNeat WeightedShifting.IwahoriLevelMembership
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}
theorem jIw_le (v w : Pl F) : UnitaryCusps.Face.iwahoriAtConjugatePair v n w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  unfold UnitaryCusps.Face.iwahoriAtConjugatePair
  split_ifs
  · exact UnitaryCusps.IwahoriOpenLevel.iwahori_le_integralGL₁₁ w n
  · exact le_rfl
def levelInfIwahori (p : ℕ) [Fact p.Prime] (v : Pl F) (e : GLa F n →* GLa F n) (S : Finset (Pl F)) (m M : Pl F → ℕ)
    (Γ : Subgroup (GLq F n)) (hΓ : ∀ γ ∈ Γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (principalLevelAtPlaces n S m)) : Subgroup (GLa F n) :=
  levK e S m M Γ hΓ ⊓ (UnitaryCusps.Face.iwahoriPairLevel p n S v).K
variable (p : ℕ) [Fact p.Prime] {v : Pl F} {e : GLa F n →* GLa F n} {S : Finset (Pl F)} {m M : Pl F → ℕ}
  {Γ : Subgroup (GLq F n)} {hΓ : ∀ γ ∈ Γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (principalLevelAtPlaces n S m)}
theorem projection_mem_iwahoriLevel (he : ∀ g w, localComponentGL w (e g) = if w ∈ S then localComponentGL w g else 1) (g : GLa F n) :
    e g ∈ (UnitaryCusps.Face.iwahoriPairLevel p n S v).K :=
  (mem_iwahoriLevel_iff p).2 fun w hw => by rw [he, if_neg hw]; exact one_mem _
theorem cmp_off (he : ∀ g w, localComponentGL w (e g) = if w ∈ S then localComponentGL w g else 1) (g : GLa F n) (w : Pl F) (hw : w ∉ S) :
    localComponentGL w ((e g)⁻¹ * g) = localComponentGL w g := by
  rw [map_mul, map_inv, he, if_neg hw, inv_one, one_mul]
theorem sPart_levelInfIwahori (he : ∀ g w, localComponentGL w (e g) = if w ∈ S then localComponentGL w g else 1)
    (sp : IntegralDuality.SPartProjection (rationalToAdelicGL₅ F n) (levK e S m M Γ hΓ) (sphericalLevelOverRing (Ol p) n S).K Γ e) :
    IntegralDuality.SPartProjection (rationalToAdelicGL₅ F n) (levelInfIwahori p v e S m M Γ hΓ) (UnitaryCusps.Face.iwahoriPairLevel p n S v).K Γ e := by
  refine ⟨sp.idem, sp.comm, fun k hk => ⟨sp.eK k hk.1, projection_mem_iwahoriLevel p he k⟩, fun g => ?_, fun γ => ?_⟩
  · constructor
    · intro h
      refine ⟨(sp.memP g).1 ((mem_integralLevel_iff _).2 fun w hw => jIw_le v w ((mem_iwahoriLevel_iff p).1 h w hw)),
        (mem_iwahoriLevel_iff p).2 fun w hw => ?_⟩
      rw [cmp_off he g w hw]
      exact (mem_iwahoriLevel_iff p).1 h w hw
    · intro h
      refine (mem_iwahoriLevel_iff p).2 fun w hw => ?_
      rw [← cmp_off he g w hw]
      exact (mem_iwahoriLevel_iff p).1 h.2 w hw
  · rw [sp.memG γ]
    exact ⟨fun h => ⟨h, projection_mem_iwahoriLevel p he _⟩, fun h => h.1⟩
theorem levGL_levelInfIwahori (h : m ≤ M) (heM : ∀ k ∈ prodGL (principalLevelAtPlaces n S M), e k ∈ prodGL (principalLevelAtPlaces n S M)) :
    IntegralDuality.IsGeneralLinearLevel (levelInfIwahori p v e S m M Γ hΓ) := by
  refine ⟨inf_le_left.trans (levGL_levK_of_le (Γ := Γ) (hΓ := hΓ) h heM).1, principalLevelAtPlaces n S M ⊓ UnitaryCusps.Face.iwahoriAtConjugatePair v n,
    isLev_inf (isLev S M) (UnitaryCusps.IwahoriOpenLevel.jIw_lev v n), fun k hk => ?_⟩
  have hk' : ∀ w, localComponentGL w k ∈ principalLevelAtPlaces n S M w ∧ localComponentGL w k ∈ UnitaryCusps.Face.iwahoriAtConjugatePair v n w :=
    fun w => Subgroup.mem_inf.1 (mem_prod.1 hk w)
  have h1 : k ∈ prodGL (principalLevelAtPlaces n S M) := mem_prod.2 fun w => (hk' w).1
  exact ⟨⟨prod_congruenceLevel_anti S h h1, 1, one_mem _, by simpa using heM k h1⟩, (mem_iwahoriLevel_iff p).2 fun w _ => (hk' w).2⟩
theorem neat_levelInfIwahori (hN : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) (prodGL (principalLevelAtPlaces n S m))) : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) (levelInfIwahori p v e S m M Γ hΓ) :=
  fun g γ h hf => hN g γ (levK_le h.1) hf
end IwahoriLevelIntersection
end WeightedShifting
end
end
