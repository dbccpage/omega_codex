import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.AdmissibleSublattice
import Gln.Reciprocity.RegularWeight.Lattices.IntegralStructures.LatticesOverPID
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.IntegralFrobeniusEigenvalues
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Integrality
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Points
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.IdempotentInvariants
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.ModuleForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
noncomputable section
namespace SemistableCompatibility.CrystallineLimits.SublatticePrimePowerUnit
open FramedDeformation.CrystallineBox.LatticeBasisArtinRees
variable (p : ℕ) [Fact p.Prime]

theorem padicInt_p_pow_ne_zero₂ (k : ℕ) : (p : ℤ_[p]) ^ k ≠ 0 :=
  pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem map_coeffToPolynomialPeriods_galoisAction {m n : Type} (g : Γ p) (T : Matrix m n ℤ_[p]) :
    (T.map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p])).map (SemistableCompatibility.galoisActionPolynomial ℤ_[p] g) = T.map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p]) := by
  refine Matrix.ext fun i j => ?_
  show SemistableCompatibility.galoisActionPolynomial ℤ_[p] g (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p] (T i j)) = SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p] (T i j)
  exact (SemistableCompatibility.gSp_C g _).trans (congrArg Polynomial.C (g_aB g _))

theorem pS_unit (k : ℕ) : IsUnit ((p : SemistableCompatibility.SemistablePeriodRing₂ p ℤ_[p]) ^ k) := by
  have := ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow k).map (Polynomial.C : BmaxPlusWithCoefficients p ℤ_[p] →+* SemistableCompatibility.SemistablePeriodRing₂ p ℤ_[p])
  simpa using this

theorem core : SubLat p := by
  rintro n h k H σ L ⟨P, Q, hP, hPQ⟩ hk hst
  obtain ⟨X, Y, hXY, hYX, hL⟩ := lat_basis (padicInt_p_pow_ne_zero₂ p k) L hk
  have hd := det_ne (padicInt_p_pow_ne_zero₂ p k) hXY
  have key : ∀ g ∈ H, ∃ g' : GL (Fin n) ℤ_[p], (σ g).val * X = X * g'.val := fun g hg => by
    obtain ⟨M', N', e1, e2, e3⟩ := stab_gl hd hL (M := (σ g).val) (N := (σ g)⁻¹.val)
      (by simp) (by simp) (fun x hx => (hst g hg x hx).1) (fun x hx => (hst g hg x hx).2)
    exact ⟨⟨M', N', e2, e3⟩, e1⟩
  choose! f hf using key
  refine ⟨X, Y, f, ?_, hf, hXY, hYX, hL⟩
  have hY : ∀ g ∈ H, (f g).val * Y = Y * (σ g).val := fun g hg => by
    have e : (p : ℤ_[p]) ^ k • ((f g).val * Y) = (p : ℤ_[p]) ^ k • (Y * (σ g).val) := by
      calc (p : ℤ_[p]) ^ k • ((f g).val * Y) = (Y * X) * ((f g).val * Y) := by
            rw [hYX, Matrix.smul_mul, Matrix.one_mul]
        _ = Y * (X * (f g).val) * Y := by simp only [Matrix.mul_assoc]
        _ = Y * (σ g).val * (X * Y) := by rw [← hf g hg]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hXY]; simp
    exact smul_right_injective _ (padicInt_p_pow_ne_zero₂ p k) e
  obtain ⟨v, hv⟩ := pS_unit p k
  refine ⟨Y.map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p]) * P, ((↑v⁻¹ : SemistableCompatibility.SemistablePeriodRing₂ p ℤ_[p])) • (Q * X.map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p])), fun g hg => ?_, ?_⟩
  · rw [Matrix.map_mul, map_coeffToPolynomialPeriods_galoisAction, ← Matrix.mul_assoc, ← Matrix.map_mul, hY g hg, Matrix.map_mul,
      Matrix.mul_assoc, hP g hg]
  · rw [Matrix.mul_smul]
    have : Y.map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p]) * P * (Q * X.map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p])) =
        SemistableCompatibility.tSp p ℤ_[p] ^ h • ((p : SemistableCompatibility.SemistablePeriodRing₂ p ℤ_[p]) ^ k • (1 : Matrix (Fin n) (Fin n) _)) := by
      calc _ = Y.map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p]) * (P * Q) * X.map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p]) := by simp only [Matrix.mul_assoc]
        _ = SemistableCompatibility.tSp p ℤ_[p] ^ h • (Y * X).map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p]) := by
          rw [hPQ, Matrix.map_mul]; simp
        _ = _ := by
          rw [hYX]; congr 1
          ext i j
          simp [Matrix.one_apply, Matrix.map_apply]
          split_ifs <;> simp
    rw [this, smul_comm, smul_smul]
    rw [← hv, smul_smul, mul_assoc, Units.inv_mul, mul_one]
end SemistableCompatibility.CrystallineLimits.SublatticePrimePowerUnit
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
noncomputable section
namespace SemistableCompatibility.CrystallineLimits.LatticeDirectSumRelation
section blk
variable {S T : Type} [CommRing S] [CommRing T] {J : Type} [Fintype J] {n : J → ℕ} {s : ℕ}

def Rel (I : ∀ j, Matrix (Fin s) (Fin (n j)) S) (E : ∀ j, Matrix (Fin (n j)) (Fin s) S) : Prop :=
  (∀ j, E j * I j = 1) ∧ (∀ i j, i ≠ j → E i * I j = 0) ∧ ∑ j, I j * E j = 1

def blk (I : ∀ j, Matrix (Fin s) (Fin (n j)) S) (E : ∀ j, Matrix (Fin (n j)) (Fin s) S)
    (F : ∀ j, Matrix (Fin (n j)) (Fin (n j)) S) : Matrix (Fin s) (Fin s) S := ∑ j, I j * F j * E j

variable {I : ∀ j, Matrix (Fin s) (Fin (n j)) S} {E : ∀ j, Matrix (Fin (n j)) (Fin s) S}

theorem blk_I (h : Rel I E) (F) (j : J) : blk I E F * I j = I j * F j := by
  classical
  rw [blk, Matrix.sum_mul, Finset.sum_eq_single j]
  · rw [Matrix.mul_assoc, h.1, Matrix.mul_one]
  · intro i _ hi
    rw [Matrix.mul_assoc, h.2.1 i j hi, Matrix.mul_zero]
  · simp

theorem E_blk (h : Rel I E) (F) (j : J) : E j * blk I E F = F j * E j := by
  classical
  rw [blk, Matrix.mul_sum, Finset.sum_eq_single j]
  · simp only [← Matrix.mul_assoc]; rw [h.1, Matrix.one_mul]
  · intro i _ hi
    simp only [← Matrix.mul_assoc]; rw [h.2.1 j i hi.symm, Matrix.zero_mul, Matrix.zero_mul]
  · simp

theorem blk_mul (h : Rel I E) (F G) : blk I E F * blk I E G = blk I E fun j => F j * G j := by
  conv_lhs => rw [blk.eq_1 I E G, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, blk_I h, Matrix.mul_assoc (I j)]

theorem blk_one (h : Rel I E) : blk I E (fun _ => 1) = 1 := by
  simpa [blk] using h.2.2

theorem blk_smul (c : S) (F) : blk I E (fun j => c • F j) = c • blk I E F := by
  simp [blk, Finset.smul_sum]

theorem blk_map (f : S →+* T) (F) : (blk I E F).map f =
    blk (fun j => (I j).map f) (fun j => (E j).map f) fun j => (F j).map f := by
  ext a b
  simp [blk, Matrix.sum_apply, Matrix.map_apply, Matrix.mul_apply, map_sum]

theorem rel_map (h : Rel I E) (f : S →+* T) : Rel (fun j => (I j).map f) (fun j => (E j).map f) := by
  classical
  refine ⟨fun j => ?_, fun i j hij => ?_, ?_⟩
  · rw [← Matrix.map_mul, h.1, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, h.2.1 i j hij]; ext a b; simp
  · have := congrArg (fun Z => Z.map f) h.2.2
    simp only [Matrix.map_one _ (map_zero f) (map_one f)] at this
    rw [← this]
    ext a b
    simp [Matrix.sum_apply, Matrix.map_apply, Matrix.mul_apply, map_sum]

theorem exists_rel (S : Type) [CommRing S] (J : Type) [Fintype J] (n : J → ℕ) :
    ∃ (s : ℕ) (I : ∀ j, Matrix (Fin s) (Fin (n j)) S) (E : ∀ j, Matrix (Fin (n j)) (Fin s) S), Rel I E := by
  classical
  let e := Fintype.equivFin (Σ j, Fin (n j))
  let O : Matrix (Σ j, Fin (n j)) (Σ j, Fin (n j)) S := 1
  let κ : ∀ j, Fin (n j) → Σ j, Fin (n j) := fun j b => ⟨j, b⟩
  refine ⟨_, fun j => O.submatrix e.symm (κ j), fun j => O.submatrix (κ j) e.symm, ?_⟩
  have h : ∀ i j, O.submatrix (κ i) e.symm * O.submatrix e.symm (κ j) =
      O.submatrix (κ i) (κ j) := fun i j => by
    rw [Matrix.submatrix_mul_equiv]; simp [O]
  refine ⟨fun j => ?_, fun i j hij => ?_, ?_⟩
  · rw [h]; exact Matrix.submatrix_one _ fun a b e => by simpa [κ] using e
  · rw [h]; ext a b
    simp [O, κ, Matrix.one_apply, hij]
  · ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.submatrix_apply, κ]
    calc _ = (O * O) (e.symm a) (e.symm b) := by rw [Matrix.mul_apply, Fintype.sum_sigma]
      _ = _ := by simp [O, Matrix.one_apply]
end blk

variable (p : ℕ) [Fact p.Prime]

theorem core : AdmissibleLatticeFiniteSum p := by
  intro J _ n h H σ ha
  obtain ⟨s, I, E, hr⟩ := exists_rel ℤ_[p] J n
  have hrB := rel_map hr (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p])
  have hrG : ∀ g, (fun j => ((I j).map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p])).map (SemistableCompatibility.galoisActionPolynomial ℤ_[p] g)) = fun j => (I j).map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p]) :=
    fun g => funext fun j => SublatticePrimePowerUnit.map_coeffToPolynomialPeriods_galoisAction p g _
  have hrG' : ∀ g, (fun j => ((E j).map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p])).map (SemistableCompatibility.galoisActionPolynomial ℤ_[p] g)) = fun j => (E j).map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p]) :=
    fun g => funext fun j => SublatticePrimePowerUnit.map_coeffToPolynomialPeriods_galoisAction p g _
  choose P Q hP hPQ using ha
  let τ : Γ p → GL (Fin s) ℤ_[p] := fun g => ⟨blk I E fun j => (σ j g).val, blk I E fun j => (σ j g)⁻¹.val,
    by rw [blk_mul hr]; simpa using blk_one hr, by rw [blk_mul hr]; simpa using blk_one hr⟩
  refine ⟨s, τ, I, E, ⟨blk (fun j => (I j).map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p])) (fun j => (E j).map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p])) P,
    blk (fun j => (I j).map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p])) (fun j => (E j).map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p])) Q, fun g hg => ?_, ?_⟩, fun j g => blk_I hr _ j,
    fun j g => E_blk hr _ j, hr.1, hr.2.1, hr.2.2⟩
  · change (blk I E fun j => (σ j g).val).map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p]) * (blk (fun j => (I j).map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p])) (fun j => (E j).map (SemistableCompatibility.coeffToPolynomialPeriods p ℤ_[p])) P).map (SemistableCompatibility.galoisActionPolynomial ℤ_[p] g) = _
    rw [blk_map, blk_map, hrG, hrG', blk_mul hrB]
    exact congrArg _ (funext fun j => hP j g hg)
  · rw [blk_mul hrB]
    simp only [hPQ]
    rw [blk_smul, blk_one hrB]
end SemistableCompatibility.CrystallineLimits.LatticeDirectSumRelation
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
noncomputable section
namespace SemistableCompatibility.CrystallineLimits.SublatticeFamilyDivisibility
open FramedDeformation.CrystallineBox.LatticeBasisArtinRees FramedDeformation.CrystallineBox.MatrixDivisibilityLattice
section fam
variable {R : Type} [CommRing R] {G : Type} {a b : ℕ}

def fam (f : G → Matrix (Fin a) (Fin b) R) : (G →₀ (Fin b → R)) →ₗ[R] (Fin a → R) :=
  Finsupp.lsum R fun g => (f g).mulVecLin

theorem fam_apply (f : G → Matrix (Fin a) (Fin b) R) (c) : fam f c = c.sum fun g x => f g *ᵥ x := rfl

theorem fam_single (f : G → Matrix (Fin a) (Fin b) R) (g x) : fam f (Finsupp.single g x) = f g *ᵥ x := by
  simp [fam]

theorem mul_fam {d : ℕ} (A : Matrix (Fin d) (Fin a) R) (f : G → Matrix (Fin a) (Fin b) R) (c) :
    A *ᵥ fam f c = fam (fun g => A * f g) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, Matrix.mulVec_add, hx, hy]
  | single g x => rw [fam_single, fam_single, Matrix.mulVec_mulVec]

theorem sup_ind {Z : Type} [AddCommGroup Z] [Module R Z] (Θ : (G →₀ (Fin b → R)) →ₗ[R] Z)
    (Λ' : Submodule R Z) (D : Set G) (h : ∀ e ∈ D, ∀ x, Θ (Finsupp.single e x) ∈ Λ') {c}
    (hc : c ∈ Finsupp.supported (Fin b → R) R D) : Θ c ∈ Λ' := by
  have hc' := (Finsupp.mem_supported _ _).1 hc
  rw [← c.sum_single, map_finsuppSum]
  exact Submodule.sum_mem _ fun e he => h e (hc' he) _
end fam

variable {p : ℕ} [Fact p.Prime]

theorem hom_one {n : ℕ} {H : Subgroup (Γ p)} {τ : Γ p → GL (Fin n) ℤ_[p]} (h : BreuilKisin.Hom H τ) : τ 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  simpa using this

theorem hom_inv {n : ℕ} {H : Subgroup (Γ p)} {τ : Γ p → GL (Fin n) ℤ_[p]} (h : BreuilKisin.Hom H τ) {g} (hg : g ∈ H) :
    τ g⁻¹ = (τ g)⁻¹ := by
  have := h g⁻¹ (H.inv_mem hg) g hg
  rw [inv_mul_cancel, hom_one h] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem matrixDvd_pow_of_le {a b : Type} {L M : ℕ} {X : Matrix a b ℤ_[p]} (h : DvdMatrix ((p : ℤ_[p]) ^ L) X) (e : M ≤ L) :
    DvdMatrix ((p : ℤ_[p]) ^ M) X := fun i j => (pow_dvd_pow _ e).trans (h i j)

variable (p)

theorem core : TorsionLiuRationalReduction p := by
  intro _ _ hSub hSum N h m H ρ J _ n σ U D hρ hσ hD hden hrel
  classical
  obtain ⟨s, τ, I, E, hadm, h1, h2, h3, h4, h5⟩ := hSum J n h H σ fun j => (hσ j).2
  have hτ : ∀ g, (τ g).val = ∑ j, I j * (σ j g).val * E j := fun g => by
    calc (τ g).val = (τ g).val * ∑ j, I j * E j := by rw [h5, Matrix.mul_one]
      _ = _ := by
        rw [Matrix.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [← Matrix.mul_assoc, h1]
  have hom : BreuilKisin.Hom H τ := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, hτ (x * y)]
    calc ∑ j, I j * (σ j (x * y)).val * E j = ∑ j, (τ x).val * (τ y).val * (I j * E j) :=
          Finset.sum_congr rfl fun j _ => by
            have e : (τ x).val * (τ y).val * I j = I j * (σ j x).val * (σ j y).val := by
              rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h1]
            rw [(hσ j).1 x hx y hy, Units.val_mul, ← Matrix.mul_assoc (I j), ← e]
            simp only [Matrix.mul_assoc]
      _ = (τ x).val * (τ y).val * ∑ j, I j * E j := by rw [Matrix.mul_sum]
      _ = _ := by rw [h5, Matrix.mul_one])
  let U' : Matrix (Fin s) (Fin N) ℤ_[p] := ∑ j, I j * U j
  have hEU : ∀ j, E j * U' = U j := fun j => by
    simp only [U']
    rw [Matrix.mul_sum, Finset.sum_eq_single j]
    · rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
    · intro i _ hi
      rw [← Matrix.mul_assoc, h4 j i hi.symm, Matrix.zero_mul]
    · simp
  let F := Finsupp.supported (Fin N → ℤ_[p]) ℤ_[p] D
  let Φ := fam fun g => (τ g).val * U'
  let Ψ := fam fun g => (ρ g).val
  obtain ⟨M, hM⟩ := artin_rees_principal (F.map Φ) (p : ℤ_[p]) m
  have hAR : ∀ c ∈ F, ∀ w, Φ c = (p : ℤ_[p]) ^ M • w → ∃ c' ∈ F, Φ c = (p : ℤ_[p]) ^ m • Φ c' := by
    intro c hc w e
    obtain ⟨a', ⟨c', hc', rfl⟩, e2⟩ := hM _ (Submodule.mem_map_of_mem hc) w e
    exact ⟨c', hc', e2⟩
  have hrelF : ∀ c ∈ F, Φ c = 0 → ∃ v, Ψ c = (p : ℤ_[p]) ^ m • v := by
    intro c hc e
    have hs : ∀ g ∈ c.support, g ∈ D := fun g hg => (Finsupp.mem_supported _ _).1 hc hg
    have := hrel c hs fun j => by
      have e2 : E j *ᵥ Φ c = 0 := by rw [e, Matrix.mulVec_zero]
      simp only [Φ] at e2
      rw [mul_fam, show (fun g => E j * ((τ g).val * U')) = fun g => (σ j g).val * U j from
        funext fun g => by rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc, hEU], fam_apply] at e2
      simp only [Matrix.mulVec_mulVec]
      exact e2
    choose v hv using this
    exact ⟨v, funext hv⟩
  let Λ := Lam F Φ Ψ ((p : ℤ_[p]) ^ M) ((p : ℤ_[p]) ^ m)
  have hnear : ∀ g ∈ H, ∀ x, ((τ g).val *ᵥ (U' *ᵥ x), (ρ g).val *ᵥ x) ∈ Λ := by
    intro g hg x
    obtain ⟨e, he, d1, d2⟩ := hden g hg (max M m)
    have d3 : DvdMatrix ((p : ℤ_[p]) ^ (max M m)) ((τ g).val - (τ e).val) := by
      rw [hτ, hτ, ← Finset.sum_sub_distrib]
      refine DvdMatrix.sum fun j _ => ?_
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      exact ((d2 j).mul_l _).mul_r _
    obtain ⟨Z1, z1⟩ := (matrixDvd_pow_of_le d3 (le_max_left _ _)).ex
    obtain ⟨Z2, z2⟩ := (matrixDvd_pow_of_le d1 (le_max_right _ _)).ex
    have hF : Finsupp.single e x ∈ F := Finsupp.single_mem_supported _ _ he
    have e1 : ((τ g).val *ᵥ (U' *ᵥ x), (ρ g).val *ᵥ x) = (Φ (Finsupp.single e x), Ψ (Finsupp.single e x)) +
        ((p : ℤ_[p]) ^ M • (Z1 *ᵥ (U' *ᵥ x)), 0) + (0, (p : ℤ_[p]) ^ m • (Z2 *ᵥ x)) := by
      have t1 : (τ g).val = (τ e).val + (p : ℤ_[p]) ^ M • Z1 := by rw [← z1]; abel
      have t2 : (ρ g).val = (ρ e).val + (p : ℤ_[p]) ^ m • Z2 := by rw [← z2]; abel
      simp only [Φ, Ψ, fam_single]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, add_zero]
        rw [t1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
      · simp only [Prod.snd_add, add_zero]
        rw [t2, Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [e1]
    exact Submodule.add_mem _ (Submodule.add_mem _ (gen_mem hF) (left_mem _)) (right_mem _)
  have hst : ∀ g ∈ H, ∀ z ∈ Λ, ((τ g).val *ᵥ z.1, (ρ g).val *ᵥ z.2) ∈ Λ := by
    intro g hg z hz
    refine lam_stable (τ g).val.mulVecLin (ρ g).val.mulVecLin (fun c hc => ?_) hz
    refine sup_ind (((τ g).val.mulVecLin.prodMap (ρ g).val.mulVecLin).comp (Φ.prod Ψ)) Λ D
      (fun e he x => ?_) hc
    have := hnear (g * e) (H.mul_mem hg (hD he)) x
    rw [hom g hg e (hD he), hρ g hg e (hD he), Units.val_mul, Units.val_mul] at this
    simpa [Φ, Ψ, fam_single, Matrix.mulVec_mulVec, Matrix.mul_assoc] using this
  have hone : ∀ x, (U' *ᵥ x, x) ∈ Λ := fun x => by
    have := hnear 1 H.one_mem x
    rwa [hom_one hom, hom_one hρ, Units.val_one, Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec] at this
  let L : Submodule ℤ_[p] (Fin s → ℤ_[p]) := Λ.map (LinearMap.fst ℤ_[p] _ _)
  have memL : ∀ x, x ∈ L ↔ ∃ y, (x, y) ∈ Λ := fun x => by
    constructor
    · rintro ⟨⟨x', y⟩, hz, rfl⟩
      exact ⟨y, hz⟩
    · rintro ⟨y, hy⟩
      exact ⟨(x, y), hy, rfl⟩
  obtain ⟨X, Y, σ', adm, hc, hXY, hYX, hL⟩ := hSub s h M H τ L hadm (fun x => (memL _).2 ⟨0, left_mem x⟩)
    (fun g hg x hx => by
      obtain ⟨y, hy⟩ := (memL x).1 hx
      refine ⟨(memL _).2 ⟨(ρ g).val *ᵥ y, hst g hg _ hy⟩, (memL _).2 ⟨(ρ g⁻¹).val *ᵥ y, ?_⟩⟩
      rw [← hom_inv hom hg]
      exact hst g⁻¹ (H.inv_mem hg) _ hy)
  obtain ⟨G, hG⟩ := exists_G (Λ := Λ) (X := X) fun a => (memL _).1 ((hL _).2 ⟨a, rfl⟩)
  obtain ⟨Z, hZ⟩ := cols X (fun j i => U' i j) fun j => by
    obtain ⟨a, ha⟩ := (hL _).1 ((memL _).2 ⟨_, hone (Pi.single j 1)⟩)
    exact ⟨a, by rw [← ha]; ext i; simp⟩
  have eZ : U' = X * Z := by ext i j; rw [hZ]
  have hz : ∀ y, (0, y) ∈ Λ → ∃ v, y = (p : ℤ_[p]) ^ m • v := fun y hy => lam_zero hrelF hAR hy
  exact ⟨s, σ', G, Z, adm, fun g hg i j => dvd_intertwine_sub_of_stable hz hG (hc g hg) (hst g hg) i j,
    fun i j => dvd_mul_sub_one_of_mem_lattice hz hG hone eZ i j⟩
end SemistableCompatibility.CrystallineLimits.SublatticeFamilyDivisibility
end
end
section
namespace SemistableCompatibility.CrystallineLimits
theorem subLat_holds (p : ℕ) [Fact p.Prime] : SubLat p := SublatticePrimePowerUnit.core p
theorem sumZ_holds (p : ℕ) [Fact p.Prime] : AdmissibleLatticeFiniteSum p := LatticeDirectSumRelation.core p
theorem torsionLiuRationalReduction_holds (p : ℕ) [Fact p.Prime] : TorsionLiuRationalReduction p := SublatticeFamilyDivisibility.core p
end SemistableCompatibility.CrystallineLimits
end
section
open scoped Matrix Classical
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.CrystallineLimits.AdmissibleLatticeRankBasis
variable {p : ℕ} [Fact p.Prime]

def rkB (n0 n1 : ℕ) : Bool → ℕ
  | false => n0
  | true => n1
def boolLatticeFamily {n0 n1 : ℕ} (σ0 : Γ p → GL (Fin n0) ℤ_[p]) (σ1 : Γ p → GL (Fin n1) ℤ_[p]) :
    ∀ b, Γ p → GL (Fin (rkB n0 n1 b)) ℤ_[p]
  | false => σ0
  | true => σ1

theorem two (hS : AdmissibleLatticeFiniteSum p) {n0 n1 h : ℕ} {H : Subgroup (Γ p)} {σ0 : Γ p → GL (Fin n0) ℤ_[p]}
    {σ1 : Γ p → GL (Fin n1) ℤ_[p]} (a0 : IsSemistableBoundedWeights H σ0 h) (a1 : IsSemistableBoundedWeights H σ1 h) :
    ∃ (s : ℕ) (τ : Γ p → GL (Fin s) ℤ_[p]) (I0 : Matrix (Fin s) (Fin n0) ℤ_[p])
      (I1 : Matrix (Fin s) (Fin n1) ℤ_[p]) (R0 : Matrix (Fin n0) (Fin s) ℤ_[p])
      (R1 : Matrix (Fin n1) (Fin s) ℤ_[p]), IsSemistableBoundedWeights H τ h ∧
      (∀ g, R0 * (τ g).val = (σ0 g).val * R0) ∧ (∀ g, R1 * (τ g).val = (σ1 g).val * R1) ∧
      R0 * I0 = 1 ∧ R1 * I1 = 1 ∧ R0 * I1 = 0 ∧ R1 * I0 = 0 := by
  obtain ⟨s, τ, I, R, ad, _, c2, c3, c4, _⟩ := hS Bool (rkB n0 n1) h H (boolLatticeFamily σ0 σ1)
    (fun b => by cases b; exacts [a0, a1])
  exact ⟨s, τ, I false, I true, R false, R true, ad, c2 false, c2 true, c3 false, c3 true,
    c4 false true (by simp), c4 true false (by simp)⟩

section lat
variable {a b : Type} [Fintype a] [Fintype b]

def lat (c : ℤ_[p]) (A : Matrix a b ℤ_[p]) : Submodule ℤ_[p] (b → ℤ_[p]) where
  carrier := {z | ∀ i, c ∣ (A *ᵥ z) i}
  add_mem' := fun {x y} hx hy i => by rw [Matrix.mulVec_add]; exact dvd_add (hx i) (hy i)
  zero_mem' := fun i => by simp
  smul_mem' := fun r x hx i => by rw [Matrix.mulVec_smul]; simpa using (hx i).mul_left r

theorem dvd_mulVec_of_matrixDvd {c : ℤ_[p]} {B : Matrix a b ℤ_[p]} (h : DvdMatrix c B) (z : b → ℤ_[p]) (i : a) :
    c ∣ (B *ᵥ z) i := Finset.dvd_sum fun k _ => (h i k).mul_right _

theorem matrixDvd_neg {c : ℤ_[p]} {B : Matrix a b ℤ_[p]} (h : DvdMatrix c B) : DvdMatrix c (-B) := fun i j => by
  simpa using h i j

theorem matrixDvd_pow_of_succ {k : ℕ} {B : Matrix a b ℤ_[p]} (h : DvdMatrix ((p : ℤ_[p]) ^ (k + 1)) B) :
    DvdMatrix ((p : ℤ_[p]) ^ k) B := fun i j => (pow_dvd_pow _ (Nat.le_succ k)).trans (h i j)

theorem top_mem (k : ℕ) (A : Matrix a b ℤ_[p]) (x : b → ℤ_[p]) :
    (p : ℤ_[p]) ^ k • x ∈ lat ((p : ℤ_[p]) ^ k) A := fun i => by
  rw [Matrix.mulVec_smul]; simp

theorem stab {c : ℤ_[p]} {A : Matrix a b ℤ_[p]} {P : Matrix a a ℤ_[p]} {Q : Matrix b b ℤ_[p]}
    (h : DvdMatrix c (P * A - A * Q)) {z : b → ℤ_[p]} (hz : z ∈ lat c A) : Q *ᵥ z ∈ lat c A := fun i => by
  have e : A *ᵥ (Q *ᵥ z) = P *ᵥ (A *ᵥ z) - (P * A - A * Q) *ᵥ z := by
    simp [Matrix.mulVec_mulVec, Matrix.sub_mulVec]
  rw [e, Pi.sub_apply]
  exact dvd_sub (Finset.dvd_sum fun k _ => (hz k).mul_left _) (dvd_mulVec_of_matrixDvd h z i)

theorem matrixDvd_inv_mul_sub {n m : ℕ} {c : ℤ_[p]} {A : Matrix (Fin n) (Fin m) ℤ_[p]} (P : GL (Fin n) ℤ_[p])
    (Q : GL (Fin m) ℤ_[p]) (h : DvdMatrix c (P.val * A - A * Q.val)) :
    DvdMatrix c (P⁻¹.val * A - A * Q⁻¹.val) := by
  have a1 : P⁻¹.val * P.val = 1 := P.inv_mul
  have a2 : Q.val * Q⁻¹.val = 1 := Q.mul_inv
  have e : P⁻¹.val * A - A * Q⁻¹.val = -(P⁻¹.val * (P.val * A - A * Q.val) * Q⁻¹.val) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc _ P.val A, a1, Matrix.one_mul,
      ← Matrix.mul_assoc _ A Q.val, Matrix.mul_assoc _ Q.val, a2, Matrix.mul_one, neg_sub]
  rw [e]
  exact matrixDvd_neg ((h.mul_l _).mul_r _)

theorem lift {X : Matrix b b ℤ_[p]} {L : Submodule ℤ_[p] (b → ℤ_[p])}
    (h : ∀ x, x ∈ L ↔ ∃ y, x = X *ᵥ y) {M : Matrix b a ℤ_[p]} (hM : ∀ j, (fun i => M i j) ∈ L) :
    ∃ Z : Matrix b a ℤ_[p], M = X * Z := by
  choose y hy using fun j => (h _).1 (hM j)
  exact ⟨Matrix.of fun i j => y j i, Matrix.ext fun i j => congrFun (hy j) i⟩

theorem col_mem {c : ℤ_[p]} {A : Matrix a b ℤ_[p]} {o : Type} [Fintype o]
    {Z : Matrix b o ℤ_[p]} (h : DvdMatrix c (A * Z)) (j : o) : (fun i => Z i j) ∈ lat c A := fun i => by
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h i j

theorem matrixDvd_mul_of_lattice {c : ℤ_[p]} {A : Matrix a b ℤ_[p]} {X : Matrix b b ℤ_[p]}
    (h : ∀ x, x ∈ lat c A ↔ ∃ y, x = X *ᵥ y) : DvdMatrix c (A * X) := fun i j => by
  have : (fun k => X k j) ∈ lat c A := (h _).2 ⟨Pi.single j 1, by ext k; simp⟩
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this i
end lat

section sys
variable {N : ℕ}

structure InverseSystemLevel (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin N) ℤ_[p]) (h k : ℕ) where
  rk : ℕ
  rep : Γ p → GL (Fin rk) ℤ_[p]
  Gm : Matrix (Fin N) (Fin rk) ℤ_[p]
  Um : Matrix (Fin rk) (Fin N) ℤ_[p]
  adm : IsSemistableBoundedWeights H rep h
  eqv : ∀ g ∈ H, DvdMatrix ((p : ℤ_[p]) ^ k) ((ρ g).val * Gm - Gm * (rep g).val)
  uni : DvdMatrix ((p : ℤ_[p]) ^ k) (Gm * Um - 1)

variable {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin N) ℤ_[p]} {h k : ℕ}

theorem step (hL : SubLat p) (hS : AdmissibleLatticeFiniteSum p) (a : InverseSystemLevel H ρ h k) (b : InverseSystemLevel H ρ h (k + 1)) :
    ∃ (c : InverseSystemLevel H ρ h (k + 1)) (T : Matrix (Fin a.rk) (Fin c.rk) ℤ_[p]),
      (∀ g ∈ H, T * (c.rep g).val = (a.rep g).val * T) ∧ T * c.Um = a.Um ∧
      DvdMatrix ((p : ℤ_[p]) ^ k) (c.Gm - a.Gm * T) := by
  obtain ⟨s, τ, I0, I1, R0, R1, ad, r0, r1, e0, e1, z01, z10⟩ := two hS a.adm b.adm
  let A : Matrix (Fin N) (Fin s) ℤ_[p] := a.Gm * R0 - b.Gm * R1
  have hA : ∀ g ∈ H, DvdMatrix ((p : ℤ_[p]) ^ k) ((ρ g).val * A - A * (τ g).val) := fun g hg => by
    have e : (ρ g).val * A - A * (τ g).val = ((ρ g).val * a.Gm - a.Gm * (a.rep g).val) * R0 -
        ((ρ g).val * b.Gm - b.Gm * (b.rep g).val) * R1 := by
      simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, r0 g, r1 g]
      abel
    rw [e]
    exact ((a.eqv g hg).mul_r _).sub ((matrixDvd_pow_of_succ (b.eqv g hg)).mul_r _)
  obtain ⟨X, Y, σ', ad', c1, c2, c3, c4⟩ := hL s h k H τ (lat ((p : ℤ_[p]) ^ k) A) ad
    (top_mem k A) fun g hg x hx => ⟨stab (hA g hg) hx, stab (matrixDvd_inv_mul_sub _ _ (hA g hg)) hx⟩
  have hAX := matrixDvd_mul_of_lattice c4
  let Mc : Matrix (Fin s) (Fin N) ℤ_[p] := I0 * a.Um + I1 * b.Um
  have m0 : R0 * Mc = a.Um := by
    simp only [Mc, Matrix.mul_add, ← Matrix.mul_assoc, e0, z01, Matrix.one_mul, Matrix.zero_mul,
      add_zero]
  have m1 : R1 * Mc = b.Um := by
    simp only [Mc, Matrix.mul_add, ← Matrix.mul_assoc, e1, z10, Matrix.one_mul, Matrix.zero_mul,
      zero_add]
  have hM : DvdMatrix ((p : ℤ_[p]) ^ k) (A * Mc) := by
    have e : A * Mc = (a.Gm * a.Um - 1) - (b.Gm * b.Um - 1) := by
      simp only [A, Matrix.sub_mul, Matrix.mul_assoc, m0, m1]
      abel
    rw [e]
    exact a.uni.sub (matrixDvd_pow_of_succ b.uni)
  obtain ⟨Z, hZ⟩ := lift c4 (col_mem hM)
  refine ⟨⟨s, σ', b.Gm * R1 * X, Z, ad', fun g hg => ?_, ?_⟩, R0 * X, fun g hg => ?_, ?_, ?_⟩
  · have q : R1 * ((τ g).val * X) = (b.rep g).val * (R1 * X) := by
      rw [← Matrix.mul_assoc, r1, Matrix.mul_assoc]
    have e : (ρ g).val * (b.Gm * R1 * X) - b.Gm * R1 * X * (σ' g).val =
        ((ρ g).val * b.Gm - b.Gm * (b.rep g).val) * (R1 * X) := by
      rw [Matrix.sub_mul]
      simp only [Matrix.mul_assoc, ← c1 g hg, q]
    rw [e]
    exact (b.eqv g hg).mul_r _
  · have e : b.Gm * R1 * X * Z = b.Gm * b.Um := by
      rw [Matrix.mul_assoc, ← hZ, Matrix.mul_assoc, m1]
    show DvdMatrix _ (b.Gm * R1 * X * Z - 1)
    rw [e]
    exact b.uni
  · show R0 * X * (σ' g).val = (a.rep g).val * (R0 * X)
    rw [Matrix.mul_assoc, ← c1 g hg, ← Matrix.mul_assoc, r0, Matrix.mul_assoc]
  · show R0 * X * Z = a.Um
    rw [Matrix.mul_assoc, ← hZ, m0]
  · show DvdMatrix _ (b.Gm * R1 * X - a.Gm * (R0 * X))
    have e : b.Gm * R1 * X - a.Gm * (R0 * X) = -(A * X) := by
      simp only [A, Matrix.sub_mul, Matrix.mul_assoc, neg_sub]
    rw [e]
    exact matrixDvd_neg hAX

theorem nonempty_level_of_quotient (q : IsQuotientOfAdmissibleLattice₂ p H ρ h k) : Nonempty (InverseSystemLevel H ρ h k) := by
  obtain ⟨n, σ, G, U, ad, e, u⟩ := q
  exact ⟨⟨n, σ, G, U, ad, e, u⟩⟩

theorem admissible_of_forall_quotient (hL0 : SemistableCompatibility.T.SemistableLimitOverPadicInt p) (hL : SubLat p) (hS : AdmissibleLatticeFiniteSum p) (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K]
    (ρ : Γ p → GL (Fin N) ℤ_[p]) (h : ℕ) (q : ∀ m, IsQuotientOfAdmissibleLattice₂ p K.fixingSubgroup ρ h m) :
    IsSpannedByInvariantPeriods K.fixingSubgroup ρ h := by
  have ne := fun m => nonempty_level_of_quotient (q m)
  have st : ∀ k (a : InverseSystemLevel K.fixingSubgroup ρ h k), _ := fun k a => step hL hS a (ne (k + 1)).some
  choose nx T t1 t2 g1 using st
  let sq : ∀ k, InverseSystemLevel K.fixingSubgroup ρ h k := fun k => Nat.rec (ne 0).some nx k
  obtain ⟨d, P, Q, c, hP, hPQ, -⟩ := hL0 K h N N (fun g => (ρ g).val) 1 (fun k => (sq k).rk)
    (fun k => (sq k).rep) (fun k => (sq k).Um) (fun k => (sq k).Gm) (fun k => T k (sq k))
    (fun k => (sq k).adm) (fun k g hg => t1 k _ g hg) (fun k => t2 k _) (fun k => g1 k _)
    (fun k => (sq k).eqv) fun k => by
      have := matrixDvd_neg (sq k).uni
      rwa [neg_sub] at this
  exact ⟨d, P, Q, hP, by simpa [Matrix.map_one] using hPQ⟩
end sys
end SemistableCompatibility.CrystallineLimits.AdmissibleLatticeRankBasis
end
end
section
open scoped Matrix Classical
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.CrystallineLimits.AdmissibleLatticeDualQuotient
open SemistableCompatibility.CrystallineLimits.AdmissibleLatticeRankBasis
variable {p : ℕ} [Fact p.Prime]

theorem dual_quo (hO : SemistableCompatibility.T.PeriodFormalOperations p) (hL : SubLat p) {N : ℕ} (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin N) ℤ_[p]) (h m : ℕ)
    (q : IsQuotientOfAdmissibleLattice₂ p H ρ h m) : IsQuotientOfAdmissibleLattice₂ p H (dualCyclotomicTwist h ρ) h m := by
  obtain ⟨n, σ, G, U, ad, eq, un⟩ := q
  have hc : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨X, Y, σ', ad', c1, c2, c3, c4⟩ := hL n h m H σ (lat ((p : ℤ_[p]) ^ m) G) ad
    (top_mem m G) fun g hg x hx => ⟨stab (eq g hg) hx, stab (matrixDvd_inv_mul_sub _ _ (eq g hg)) hx⟩
  obtain ⟨Wm, hW⟩ := (matrixDvd_mul_of_lattice c4).ex
  have hWY : Wm * Y = G := smul_cancel hc (by
    rw [← Matrix.smul_mul, ← hW, Matrix.mul_assoc, c2, Matrix.mul_smul, Matrix.mul_one])
  have hY : ∀ g ∈ H, Y * (σ g).val = (σ' g).val * Y := fun g hg => smul_cancel hc (by
    have e : Y * (σ g).val * (X * Y) = Y * X * (σ' g).val * Y := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc Y, c1 g hg, ← Matrix.mul_assoc Y]
    rw [c2, c3, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul] at e
    exact e)
  have hD : ∀ g ∈ H, DvdMatrix ((p : ℤ_[p]) ^ m) ((σ' g).val * (Y * U) - Y * U * (ρ g).val) := fun g hg => by
    have e : G * ((σ g).val * U - U * (ρ g).val) = -(((ρ g).val * G - G * (σ g).val) * U) +
        ((ρ g).val * (G * U - 1) - (G * U - 1) * (ρ g).val) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
      abel
    have d : DvdMatrix ((p : ℤ_[p]) ^ m) (G * ((σ g).val * U - U * (ρ g).val)) := by
      rw [e]
      exact (matrixDvd_neg ((eq g hg).mul_r _)).add ((un.mul_l _).sub (un.mul_r _))
    obtain ⟨Z, hZ⟩ := lift c4 (col_mem d)
    have e2 : (σ' g).val * (Y * U) - Y * U * (ρ g).val = (p : ℤ_[p]) ^ m • Z := by
      have e3 : (σ' g).val * (Y * U) - Y * U * (ρ g).val = Y * ((σ g).val * U - U * (ρ g).val) := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc Y (σ g).val, hY g hg]
        simp only [Matrix.mul_assoc]
      rw [e3, hZ, ← Matrix.mul_assoc, c3, Matrix.smul_mul, Matrix.one_mul]
    rw [e2]
    exact DvdMatrix.of_smul Z
  refine ⟨n, dualCyclotomicTwist h σ', (Y * U)ᵀ, Wmᵀ, hO.dual ℤ_[p] n h H σ' ((fn p) ℤ_[p] isFiniteFlatAlgebra_padicInt_self).1 ad',
    fun g hg => ?_, ?_⟩
  · have tv : ∀ {k : ℕ} (r : Γ p → GL (Fin k) ℤ_[p]), (dualCyclotomicTwist h r g).val =
        algebraMap ℤ_[p] ℤ_[p] (cyclotomicCharacter (Qp p) p g.toRingEquiv ^ (-(h : ℤ))).val •
          ((r g)⁻¹.val)ᵀ := fun r => by
      rw [dualCyclotomicTwist, BreuilKisin.GaloisInvariantsOfPeriods.tw_val]
      rfl
    have d := matrixDvd_neg (matrixDvd_inv_mul_sub (σ' g) (ρ g) (hD g hg))
    rw [tv, tv, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← Matrix.transpose_mul,
      ← Matrix.transpose_mul, ← Matrix.transpose_sub, ← neg_sub]
    exact DvdMatrix.smul (fun i j => by simpa using d j i) _
  · rw [← Matrix.transpose_mul, ← Matrix.mul_assoc, hWY]
    have e : (G * U)ᵀ - 1 = (G * U - 1)ᵀ := by simp
    rw [e]
    exact fun i j => un j i
end SemistableCompatibility.CrystallineLimits.AdmissibleLatticeDualQuotient
end
end
section
open scoped Matrix Classical
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.CrystallineLimits

theorem torsionLiuIntegralReduction_holds (p : ℕ) [Fact p.Prime] : TorsionLiuIntegralReduction p := fun hI hO hL0 hSq hL hS N h H ρ ho q => by
  obtain ⟨K, fd, rfl⟩ := (PadicHodge.trans p).fixed H ho
  exact hSq ℤ_[p] N h _ ρ isFiniteFlatAlgebra_padicInt_self inferInstance ho
    (AdmissibleLatticeRankBasis.admissible_of_forall_quotient hL0 hL hS K ρ h q)
    (AdmissibleLatticeRankBasis.admissible_of_forall_quotient hL0 hL hS K _ h fun m => AdmissibleLatticeDualQuotient.dual_quo hO hL _ ρ h m (q m))
end SemistableCompatibility.CrystallineLimits
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.CrystallineLimits.LatticeQuotientNormDivisibility
variable {p : ℕ} [Fact p.Prime]

theorem toL_val_apply {n : ℕ} {E : PadicCoeffField p} (ρ : Γ p → GL (Fin n) (OE E)) (g : Γ p) (i j : Fin n) :
    (toL ρ g).val i j = (((ρ g).val i j : OE E) : Qp p) := rfl

theorem dvd_of_norm {E : PadicCoeffField p} (y : OE E) (k : ℕ) (hy : ‖(y : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ k) :
    (p : OE E) ^ k ∣ y := by
  have hp : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpk : 0 < ‖(p : Qp p)‖ ^ k := pow_pos (norm_pos_iff.2 hp) k
  refine ⟨⟨(y : Qp p) / (p : Qp p) ^ k, ⟨?_, ?_⟩⟩, Subtype.ext ?_⟩
  · exact div_mem y.2.1 (pow_mem (IntermediateField.natCast_mem E p) k)
  · rw [norm_div, norm_pow]; exact div_le_one_of_le₀ hy hpk.le
  · simp [mul_div_cancel₀ _ (pow_ne_zero k hp)]

theorem norm_algebraMap_padicInt₂ (a : ℤ_[p]) : ‖algebraMap ℤ_[p] (Qp p) a‖ = ‖a‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]; exact (PadicAlgCl.norm_extends p _).trans (by simp)

theorem norm_p_lt : ‖(p : Qp p)‖ < 1 := by
  have := norm_algebraMap_padicInt₂ (p := p) p
  rw [map_natCast] at this
  rw [this, PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem restrictScalarsMatrix_mulVec {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (a : Matrix (Fin n) (Fin n) A) (y : Fin (n * d) → ℤ_[p]) :
    rM e a *ᵥ y = (bb n e).equivFun (a *ᵥ (bb n e).equivFun.symm y) := by
  have h := LinearMap.toMatrix_mulVec_repr (bb n e) (bb n e) ((Matrix.toLin' a).restrictScalars ℤ_[p])
    ((bb n e).equivFun.symm y)
  rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] at h
  rw [rM, h, Module.Basis.equivFun_apply]; rfl

theorem matrixDvd_restrictScalarsMatrix_sub {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (a b : Matrix (Fin n) (Fin n) A) (k : ℕ) (h : ∀ i j, (p : A) ^ k ∣ a i j - b i j) :
    DvdMatrix ((p : ℤ_[p]) ^ k) (rM e a - rM e b) := by
  refine dvdMatrix_toMatrix_sub (bb n e) (bb n e) ((Matrix.toLin' a).restrictScalars ℤ_[p])
    ((Matrix.toLin' b).restrictScalars ℤ_[p]) k fun v i => ?_
  simp only [LinearMap.restrictScalars_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    ← Finset.sum_sub_distrib, ← sub_mul]
  exact Finset.dvd_sum fun l _ => (h i l).mul_right _

theorem ev_near {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) {g0 : Γ p} (hg : g0 ∈ H)
    (r : ℝ) (hr : 0 < r) : ∀ᶠ x in nhds g0, x ∈ H ∧ ∀ i j, ‖(ρ g0).val i j - (ρ x).val i j‖ ≤ r := by
  have hc : ContinuousAt (fun g => (ρ g).val) g0 := hρ.2.2.continuousAt (hρ.1.mem_nhds hg)
  refine Filter.Eventually.and (hρ.1.mem_nhds hg) ?_
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  have hij : ContinuousAt (fun g => (ρ g).val i j) g0 :=
    (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hc)
  filter_upwards [hij.eventually (Metric.closedBall_mem_nhds ((ρ g0).val i j) hr)] with x hx
  rw [dist_eq_norm] at hx
  rwa [norm_sub_rev]

theorem eventually_matrixDvd_restrictScalarsMatrix_sub {E : PadicCoeffField p} {n d : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {ρ' : Γ p → GL (Fin n) (OE E)}
    (hρ : IsRepL H ρ) (he : ∀ g ∈ H, toL ρ' g = ρ g) (e : Module.Basis (Fin d) ℤ_[p] (OE E)) {g0 : Γ p}
    (hg : g0 ∈ H) (k : ℕ) :
    ∀ᶠ x in nhds g0, x ∈ H ∧ DvdMatrix ((p : ℤ_[p]) ^ k) (rM e (ρ' g0).val - rM e (ρ' x).val) := by
  have hp : 0 < ‖(p : Qp p)‖ ^ k :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) k
  filter_upwards [ev_near hρ hg _ hp] with x hx
  refine ⟨hx.1, matrixDvd_restrictScalarsMatrix_sub e _ _ k fun i j => dvd_of_norm _ k ?_⟩
  have h := hx.2 i j
  rw [← he x hx.1, ← he g0 hg, toL_val_apply, toL_val_apply] at h
  simpa using h

theorem gl_ext {n : ℕ} {E : PadicCoeffField p} {X Y : GL (Fin n) (OE E)}
    (h : Matrix.GeneralLinearGroup.map (OE E).val.toRingHom X = Matrix.GeneralLinearGroup.map (OE E).val.toRingHom Y) :
    X = Y :=
  Units.ext (Matrix.ext fun i j => Subtype.ext (congrArg (fun M : GL (Fin n) (Qp p) => M.val i j) h))

theorem hom_of {n : ℕ} {E : PadicCoeffField p} {H : Subgroup (Γ p)} {ρ : LRep p n} {ρ' : Γ p → GL (Fin n) (OE E)}
    (hρ : IsRepL H ρ) (he : ∀ g ∈ H, toL ρ' g = ρ g) : BreuilKisin.Hom H ρ' := fun a ha b hb => gl_ext (by
  have e1 : ∀ g ∈ H, Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ' g) = ρ g := he
  rw [map_mul, e1 _ (H.mul_mem ha hb), e1 a ha, e1 b hb, hρ.2.1 a ha b hb])

theorem hom0 {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    {H : Subgroup (Γ p)} {ρ' : Γ p → GL (Fin n) A} {ρ₀ : Γ p → GL (Fin (n * d)) ℤ_[p]}
    (h0 : ∀ g, (ρ₀ g).val = rM e (ρ' g).val) (h : BreuilKisin.Hom H ρ') : BreuilKisin.Hom H ρ₀ := fun a ha b hb =>
  Units.ext (by rw [Units.val_mul, h0, h0, h0, h a ha b hb, Units.val_mul, restrictScalarsMatrix_mul₂])

def latticeBasisMatrix₂ {E : PadicCoeffField p} {d : ℕ} (N : ℕ) (e : Module.Basis (Fin d) ℤ_[p] (OE E)) : Matrix (Fin N) (Fin (N * d)) (Qp p) :=
  Matrix.of fun i c => ((bb N e c i : OE E) : Qp p)

theorem coe_sum_smul {E : PadicCoeffField p} {ι : Type} [Fintype ι] (a : ι → ℤ_[p]) (v : ι → OE E) :
    ((∑ c, a c • v c : OE E) : Qp p) = ∑ c, algebraMap ℤ_[p] (Qp p) (a c) * (v c : Qp p) := by
  simp [Algebra.smul_def]

theorem qM_mul_restrictScalarsMatrix {E : PadicCoeffField p} {N d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E)) (a : Matrix (Fin N) (Fin N) (OE E)) :
    latticeBasisMatrix₂ N e * (rM e a).map (algebraMap ℤ_[p] (Qp p)) = a.map (fun y => (y : Qp p)) * latticeBasisMatrix₂ N e := by
  ext i c
  have h1 := congrArg (fun v : Fin N → OE E => ((v i : OE E) : Qp p)) ((bb N e).sum_repr (a *ᵥ bb N e c))
  simp only [Finset.sum_apply, Pi.smul_apply] at h1
  rw [coe_sum_smul] at h1
  simp only [Matrix.mul_apply, Matrix.map_apply, latticeBasisMatrix₂, Matrix.of_apply, rM, LinearMap.toMatrix_apply,
    LinearMap.restrictScalars_apply, Matrix.toLin'_apply]
  rw [Finset.sum_congr rfl fun c' _ => mul_comm _ _, h1, Matrix.mulVec, dotProduct]
  simp

theorem qM_mul_uM_eq_one {E : PadicCoeffField p} {N d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E)) :
    latticeBasisMatrix₂ N e * (uM e N).map (algebraMap ℤ_[p] (Qp p)) = 1 := by
  ext i j
  have h1 := congrArg (fun v : Fin N → OE E => ((v i : OE E) : Qp p))
    ((bb N e).sum_repr (((Algebra.linearMap ℤ_[p] (OE E)).compLeft (Fin N)) (Pi.basisFun ℤ_[p] (Fin N) j)))
  simp only [Finset.sum_apply, Pi.smul_apply] at h1
  rw [coe_sum_smul] at h1
  simp only [Matrix.mul_apply, Matrix.map_apply, latticeBasisMatrix₂, Matrix.of_apply, uM, LinearMap.toMatrix_apply]
  rw [Finset.sum_congr rfl fun c' _ => mul_comm _ _, h1]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

end SemistableCompatibility.CrystallineLimits.LatticeQuotientNormDivisibility
end
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PadicHodge

namespace SemistableCompatibility.CrystallineLimits.WeightBoxEquivalence
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem wt_of_box {lo hi : ℤ} {k : Fld} {P : Ideal Zb} {r : Rep N (Ol p)} {j : Qb →+* Ql p}
    (hj : Ind j P) (h : IsSemistableWeightsInRange N lo hi k P r) :
    SWt (localGaloisComap j k P) (localPullbackRep j r) (Set.Icc lo hi) := by
  obtain ⟨c, M, m, hM⟩ := h
  refine ⟨c.2 j hj, fun γ i hi' => ?_⟩
  have e := m.ht hj γ i
  have : i ∈ M ((γ : Qp p →+* Qp p).comp j) := by
    rw [← Multiset.count_ne_zero, e]; exact hi'
  exact hM _ (Ind.gal hj γ) i this

theorem box_of_wt (hN : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) {lo hi : ℤ} {k : Fld} {P : Ideal Zb}
    {r : Rep N (Ol p)} {j : Qb →+* Ql p} (a : LocalLiftingRing.At p k P) (hj : Ind j P)
    (h : SWt (localGaloisComap j k P) (localPullbackRep j r) (Set.Icc lo hi)) : IsSemistableWeightsInRange N lo hi k P r :=
  (SemistableCompatibility.SemistableBoxLocal.semistableBox_iff_weights_mem_Icc (PadicHodge.local_admissibility_laws p) (hN p) a hj r).2 h
end SemistableCompatibility.CrystallineLimits.WeightBoxEquivalence
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PadicHodge

noncomputable section
namespace SemistableCompatibility.CrystallineLimits.BoxOfQuotient
variable {p : ℕ} [Fact p.Prime] {N n s : ℕ} {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql p}

theorem inducing_res (j : Qb →+* Ql p) : Topology.IsInducing (res j) :=
  (((PadicHodge.trans p).inj j).2.1.isClosedEmbedding ((PadicHodge.trans p).inj j).1).isInducing

theorem dense_pre (hj : Ind j P) {D : Set G} (hD : D ⊆ AutomorphyLiftingStatement.loc k P)
    (hc : (AutomorphyLiftingStatement.loc k P : Set G) ⊆ closure D) :
    (localGaloisComap j k P : Set (Γ p)) ⊆ closure (res j ⁻¹' D) := by
  intro g hg
  rw [(inducing_res j).closure_eq_preimage_closure_image,
    Set.image_preimage_eq_of_subset]
  · exact hc hg
  · intro x hx
    have := (hD hx).1
    rw [← (PadicHodge.trans p).range P j hj] at this
    exact this

def padicIntToClosureIntegers : ℤ_[p] →+* Ol p :=
  RingHom.codRestrict (algebraMap ℤ_[p] (Ql p)) (Ol p) fun y => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    have : algebraMap ℤ_[p] (Ql p) y = algebraMap ℚ_[p] (Ql p) (y : ℚ_[p]) := rfl
    rw [this, PadicAlgCl.norm_extends]; exact y.2)

def co (n : ℕ) : (Fin n → Ol p) →+ (Fin n → Ql p) where
  toFun v a := (v a : Ql p)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem co_inj : Function.Injective (co (p := p) n) := fun _ _ h =>
  funext fun a => Subtype.ext (congrFun h a)

theorem norm_co (v : Fin n → Ol p) (a : Fin n) : ‖co n v a‖ ≤ 1 := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (v a).2

theorem int_pull (H : Subgroup (Γ p)) (σ : Rep n (Ol p)) : IsIntegralRepOn H (localPullbackRep j σ) :=
  fun g _ a b => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 ((σ (res j g)).val a b).2

theorem co_smul (y : ℤ_[p]) (v : Fin n → Ol p) : co n (padicIntToClosureIntegers y • v) = y • co n v := by
  funext a
  change algebraMap ℤ_[p] (Ql p) y * (v a : Ql p) = _
  rw [Pi.smul_apply, Algebra.smul_def]; rfl

theorem co_mulVec (A : Matrix (Fin n) (Fin N) (Ol p)) (v : Fin N → Ol p) :
    co n (A *ᵥ v) = (A.map (algebraMap (Ol p) (Ql p))) *ᵥ co N v := by
  funext a
  exact RingHom.map_mulVec (algebraMap (Ol p) (Ql p)) A v a

def cm (j : Qb →+* Ql p) (x : Fin s → Fin N → Ol p) (c : Γ p →₀ (Fin s → ℤ_[p])) :
    G →₀ (Fin N → Ol p) :=
  Finsupp.mapDomain (res j) (c.mapRange (fun y => ∑ i, padicIntToClosureIntegers (y i) • x i) (by simp))

theorem cm_support (x : Fin s → Fin N → Ol p) (c : Γ p →₀ (Fin s → ℤ_[p])) {D : Set G}
    (h : ∀ g ∈ c.support, g ∈ res j ⁻¹' D) : ∀ g ∈ (cm j x c).support, g ∈ D := by
  intro g hg
  obtain ⟨g', h1, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
  exact h g' (Finsupp.support_mapRange h1)

theorem cm_sum (x : Fin s → Fin N → Ol p) (c : Γ p →₀ (Fin s → ℤ_[p])) (τ : Rep n (Ol p))
    (V : Matrix (Fin n) (Fin N) (Ol p)) :
    co n ((cm j x c).sum fun g v => (τ g).val *ᵥ (V *ᵥ v)) =
      c.sum fun g y => (localPullbackRep j τ g).val *ᵥ ∑ i, y i • co n (V *ᵥ x i) := by
  rw [cm, Finsupp.sum_mapDomain_index (by simp) (by simp [Matrix.mulVec_add]),
    Finsupp.sum_mapRange_index (by simp), Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [co_mulVec]
  refine congrArg _ ?_
  rw [Matrix.mulVec_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, co_smul]

theorem pow_le_norm {d : Ql p} (hd : d ≠ 0) : ∃ e : ℕ, ‖(p : Ql p)‖ ^ e ≤ ‖d‖ := by
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hd) (LocalLiftingRing.B.norm_p (p := p))
  exact ⟨e, he.le⟩

theorem norm_cancel {d S : Ql p} {m e : ℕ} (hd : d ≠ 0) (he : ‖(p : Ql p)‖ ^ e ≤ ‖d‖)
    (h : ‖d * S‖ ≤ ‖(p : Ql p)‖ ^ (m + e)) : ‖S‖ ≤ ‖(p : Ql p)‖ ^ m := by
  rw [norm_mul, pow_add] at h
  have h2 : ‖(p : Ql p)‖ ^ m * ‖(p : Ql p)‖ ^ e ≤ ‖(p : Ql p)‖ ^ m * ‖d‖ :=
    mul_le_mul_of_nonneg_left he (by positivity)
  have h3 : ‖d‖ * ‖S‖ ≤ ‖d‖ * ‖(p : Ql p)‖ ^ m := by linarith [mul_comm ‖d‖ (‖(p : Ql p)‖ ^ m)]
  exact le_of_mul_le_mul_left h3 (norm_pos_iff.2 hd)

theorem box_of_quot (hT : ∀ (p : ℕ) [Fact p.Prime], TorsionLiu p) (hN : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) {lo hi : ℤ} {r : Rep N (Ol p)}
    (hle : lo ≤ hi) (a : LocalLiftingRing.At p k P) (hr : IsRep (AutomorphyLiftingStatement.loc k P) r) (hj : Ind j P)
    (h : ∀ (m s : ℕ) (x : Fin s → Fin N → Qp p), (∀ i a, ‖x i a‖ ≤ 1) →
      ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, LRep p (n j)) (u : ∀ j, Fin s → Fin (n j) → Qp p)
        (D : Set (Γ p)), D ⊆ localGaloisComap j k P ∧ (localGaloisComap j k P : Set (Γ p)) ⊆ closure D ∧
        (∀ i, SWt (localGaloisComap j k P) (σ i) (Set.Icc lo hi) ∧ IsIntegralRepOn (localGaloisComap j k P) (σ i) ∧ ∀ i' a, ‖u i i' a‖ ≤ 1) ∧
        ∀ c : Γ p →₀ (Fin s → ℤ_[p]), (∀ g ∈ c.support, g ∈ D) →
          (∀ i, (c.sum fun g y => (σ i g).val *ᵥ ∑ l, y l • u i l) = 0) →
          ∀ a, ‖(c.sum fun g y => (localPullbackRep j r g).val *ᵥ ∑ l, y l • x l) a‖ ≤ ‖(p : Qp p)‖ ^ m) :
    IsSemistableWeightsInRange N lo hi k P r :=
  WeightBoxEquivalence.box_of_wt hN a hj (hT p N lo hi _ _ hle (((PadicHodge.trans p).rep N P j k r hj a.1).1 hr)
    (int_pull _ r) h)
end SemistableCompatibility.CrystallineLimits.BoxOfQuotient
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PadicHodge

noncomputable section
namespace SemistableCompatibility.CrystallineLimits.AlgebraicBoxModule
open BoxOfQuotient
variable {p : ℕ} [Fact p.Prime] {N n s : ℕ} {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql p}

theorem modBox (hT : ∀ (p : ℕ) [Fact p.Prime], TorsionLiu p) (hN : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) : ModBox := by
  intro p _ N lo hi k P r d hle a hr hd h
  obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P a.2.1 a.2.2
  have hd' : (d : Ql p) ≠ 0 := fun e => hd (Subtype.ext e)
  refine box_of_quot hT hN hle a hr hj fun m s x hx => ?_
  obtain ⟨e, he⟩ := pow_le_norm hd'
  obtain ⟨J, _, n, σ, U, D, hD, hc, hb, hrel⟩ := h (m + e)
  let x' : Fin s → Fin N → Ol p := fun i a => ⟨x i a, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (hx i a)⟩
  refine ⟨J, inferInstance, n, fun i => localPullbackRep j (σ i), fun i l => co _ (U i *ᵥ x' l), res j ⁻¹' D,
    fun g hg => hD hg, dense_pre hj hD hc,
    fun i => ⟨WeightBoxEquivalence.wt_of_box hj (hb i), int_pull _ _, fun l a => norm_co _ _⟩, fun c hc' hz t => ?_⟩
  obtain ⟨w, hw⟩ := hrel (cm j x' c) (cm_support x' c hc')
    (fun i => co_inj (by rw [cm_sum]; exact (hz i).trans (map_zero _).symm)) t
  have e1 := congrFun (cm_sum (j := j) x' c r 1) t
  simp only [Matrix.one_mulVec] at e1
  have e2 : (fun l => co N (x' l)) = x := rfl
  have e3 : (c.sum fun g y => (localPullbackRep j r g).val *ᵥ ∑ l, y l • x l) t =
      (((cm j x' c).sum fun g v => (r g).val *ᵥ v) t : Ol p) := e1.symm
  rw [e3]
  refine norm_cancel hd' he ?_
  have e4 := congrArg (Subtype.val) hw
  have e5 : (d : Ql p) * (((cm j x' c).sum fun g v => (r g).val *ᵥ v) t : Ol p) =
      (p : Ql p) ^ (m + e) * (w : Ql p) := by simpa using e4
  rw [e5, norm_mul, ← norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 w.2)

def cz (j : Qb →+* Ql p) (c : Γ p →₀ (Fin s → ℤ_[p])) (l : Fin s) : G →₀ ℤ_[p] :=
  Finsupp.mapDomain (res j) (c.mapRange (fun y => y l) rfl)

theorem mem_of_mem_support_cz (c : Γ p →₀ (Fin s → ℤ_[p])) (l : Fin s) {D : Set G}
    (h : ∀ g ∈ c.support, g ∈ res j ⁻¹' D) : ∀ g ∈ (cz j c l).support, g ∈ D := by
  intro g hg
  obtain ⟨g', h1, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
  exact h g' (Finsupp.support_mapRange h1)

theorem sum_cz_smul_eq (c : Γ p →₀ (Fin s → ℤ_[p])) (l : Fin s) (τ : Rep n (Ol p)) :
    ((cz j c l).sum fun g a => a • (gen τ g).val) = c.sum fun g y => y l • (localPullbackRep j τ g).val := by
  rw [cz, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul]),
    Finsupp.sum_mapRange_index (by simp)]
  rfl

theorem sum_mv {ι : Type} (S : Finset ι) (f : ι → Matrix (Fin n) (Fin N) (Ql p)) (v : Fin N → Ql p) :
    (∑ i ∈ S, f i) *ᵥ v = ∑ i ∈ S, f i *ᵥ v := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

theorem expand (c : Γ p →₀ (Fin s → ℤ_[p])) (ρ : Γ p → Matrix (Fin n) (Fin N) (Ql p))
    (x : Fin s → Fin N → Ql p) :
    (c.sum fun g y => ρ g *ᵥ ∑ l, y l • x l) = ∑ l, (c.sum fun g y => y l • ρ g) *ᵥ x l := by
  simp only [Finsupp.sum, sum_mv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mulVec_smul, Matrix.smul_mulVec]

theorem u_sum (y : Fin s → ℤ_[p]) (l : Fin s) (b : Fin n) :
    (∑ l', y l' • (if l' = l then (Pi.single b 1 : Fin n → Ql p) else 0)) = y l • Pi.single b 1 := by
  simp [smul_ite]

theorem algBox (hT : ∀ (p : ℕ) [Fact p.Prime], TorsionLiu p) (hN : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) : AlgBox := by
  intro p _ N lo hi k P r d hle a hr hd h
  obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P a.2.1 a.2.2
  refine box_of_quot hT hN hle a hr hj fun m s x hx => ?_
  obtain ⟨e, he⟩ := pow_le_norm hd
  obtain ⟨J, _, n, σ, D, hD, hc, hb, hrel⟩ := h (m + e)
  refine ⟨Σ i : J, Fin s × Fin (n i), inferInstance, fun q => n q.1, fun q => localPullbackRep j (σ q.1),
    fun q l => if l = q.2.1 then Pi.single q.2.2 1 else 0, res j ⁻¹' D,
    fun g hg => hD hg, dense_pre hj hD hc,
    fun q => ⟨WeightBoxEquivalence.wt_of_box hj (hb q.1), int_pull _ _, fun l t => ?_⟩, fun c hc' hz t => ?_⟩
  · dsimp only
    split_ifs
    · by_cases e' : t = q.2.2
      · subst e'; simp
      · simp [Pi.single_eq_of_ne e']
    · simp
  have W : ∀ l a b, ‖(c.sum fun g y => y l • (localPullbackRep j r g).val) a b‖ ≤ ‖(p : Ql p)‖ ^ m := by
    intro l a b
    refine norm_cancel hd he ?_
    have hz' : ∀ i, (c.sum fun g y => y l • (localPullbackRep j (σ i) g).val) = 0 := by
      intro i
      ext a' b'
      have := congrFun (hz ⟨i, l, b'⟩) a'
      simp only [u_sum, Matrix.mulVec_smul, Matrix.mulVec_single_one] at this
      simpa [Finsupp.sum, Matrix.sum_apply, Finset.sum_apply] using this
    have := hrel (cz j c l) (mem_of_mem_support_cz c l hc') (fun i => by rw [sum_cz_smul_eq]; exact hz' i) a b
    rw [sum_cz_smul_eq] at this
    simpa [Small] using this
  have hC : (0 : ℝ) ≤ ‖(p : Ql p)‖ ^ m := by positivity
  rw [expand c (fun g => (localPullbackRep j r g).val) x, Finset.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun l _ => ?_
  rw [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun b _ => ?_
  rw [norm_mul]
  simpa using mul_le_mul (W l t b) (hx l b) (norm_nonneg _) hC
end SemistableCompatibility.CrystallineLimits.AlgebraicBoxModule
end
end
section
namespace SemistableCompatibility.CrystallineLimits
theorem boxCW_holds : PlaceLocalWeightRangeComparison := fun p _ hN _ _ _ _ _ r a _ _ hj =>
  SemistableCompatibility.SemistableBoxLocal.semistableBox_iff_weights_mem_Icc (PadicHodge.local_admissibility_laws p) hN a hj r
theorem modularBoxImplication_holds : ModularBoxImplication := fun hT hN _ => ⟨AlgebraicBoxModule.modBox hT hN, AlgebraicBoxModule.algBox hT hN⟩
end SemistableCompatibility.CrystallineLimits
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLifting.X
noncomputable section
namespace SemistableCompatibility.CrystallineLimits.PointBoxOfAlgebraic
open FramedDeformation.CrystallineBox.TraceLatticeStep

theorem pointBox_of_algebraicBox (A : AlgBox) (T : FramedDeformation.CrystallineBox.TracesToMatrices) : PtBox := by
  intro p _ N lo hi k P r d hlo hAt hrep hd0 hd1 h
  refine A p N lo hi k P r (d ^ 2) hlo hAt hrep (pow_ne_zero _ hd0) fun m => ?_
  obtain ⟨Δ, _, J, _, n, R, ρ, σ, D, hD, hcl, hbox, hx, h0, hmul, hspan, htr⟩ := h m
  refine ⟨J, inferInstance, n, σ, D, hD, hcl, hbox, fun c hcD hcσ => ?_⟩
  have ex : ∀ g, ∃ x : Δ, g ∈ D → (∀ j, R j x = (gen (σ j) g).val) ∧ Small m (ρ x - (gen r g).val) := fun g => by
    by_cases hg : g ∈ D
    · obtain ⟨x, hx⟩ := hx g hg
      exact ⟨x, fun _ => hx⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose x hx' using ex
  have map : ∀ {K : ℕ} (M : Δ → Matrix (Fin K) (Fin K) (Ql p)),
      ((Finsupp.mapDomain x c).sum fun y a => a • M y) = c.sum fun g a => a • M (x g) := fun M =>
    Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  have h1 := T p N m Δ J n R ρ d hd1 h0 hmul hspan htr (Finsupp.mapDomain x c) fun j => by
    rw [map (R j), ← hcσ j]
    exact Finsupp.sum_congr fun g hg => by rw [((hx' g (hcD g hg)).1 j)]
  rw [map ρ] at h1
  have B0 : (0 : ℝ) ≤ ‖(p : Ql p)‖ ^ m := by positivity
  intro i j
  have e : (d ^ 2 • c.sum fun g a => a • (gen r g).val) i j =
      (d ^ 2 • c.sum fun g a => a • ρ (x g)) i j +
        -(d ^ 2 * c.sum fun g a => a • (ρ (x g) - (gen r g).val) i j) := by
    simp only [Finsupp.sum, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul,
      smul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 i j) ?_)
  rw [norm_neg, norm_mul, norm_pow]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hd1)).trans
    (sum_le _ _ B0 fun g hg => ?_)
  exact (smul_le _ _).trans ((hx' g (hcD g hg)).2 i j)

end SemistableCompatibility.CrystallineLimits.PointBoxOfAlgebraic
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLifting.X
noncomputable section
namespace SemistableCompatibility.CrystallineLimits.CrystallineLimitOfAlgebraic
open FramedDeformation.CrystallineBox.TraceLatticeStep HilbertGaloisRepresentation.A.PolynomialEvaluation
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem lt_one : ‖(l : Ql l)‖ < 1 := by
  have h : ‖(algebraMap ℚ_[l] (Ql l)) (l : ℚ_[l])‖ = ‖(l : ℚ_[l])‖ := norm_algebraMap' _ _
  rw [map_natCast] at h
  rw [h, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

def oz (a : ℤ_[l]) : Ol l :=
  ⟨algebraMap ℤ_[l] (Ql l) a, UnitarySimilitudeShimura.Cl.mem_Ol.2 (by
    simpa [Algebra.smul_def] using smul_le a (1 : Ql l))⟩

def var (H : Set G) (g : G) : MvPolynomial H (Ol l) :=
  if h : g ∈ H then MvPolynomial.X ⟨g, h⟩ else 0

def lin (H : Set G) (c : G →₀ ℤ_[l]) (x : G) : MvPolynomial H (Ol l) :=
  c.sum fun g a => MvPolynomial.C (oz a) * var H (x * g)

theorem ev_lin {H : Subgroup G} (ρ : Rep N (Ol l)) (hρ : IsHom H ρ) (c : G →₀ ℤ_[l])
    (hc : ∀ g ∈ c.support, g ∈ H) {x : G} (hx : x ∈ H) :
    ev H ρ (lin H c x) = ((gen ρ x).val * c.sum fun g a => a • (gen ρ g).val).trace := by
  rw [tr_sum, lin, Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hxg : x * g ∈ (H : Set G) := H.mul_mem hx (hc g hg)
  have e : (gen ρ x).val * (gen ρ g).val = (gen ρ (x * g)).val := by
    rw [hρ.gen x hx g (hc g hg)]; rfl
  rw [map_mul, ev_C, var, dif_pos hxg, ev_X, e, TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr, Algebra.smul_def]
  rfl

theorem crystallineSemisimpleLimit_of_algebraicBox (A : AlgBox) (T : FramedDeformation.CrystallineBox.TQs) : CrystallineSemisimpleLimit := by
  intro l _ N lo hi k _ P r hlo hP hl hrep hss hlim
  obtain ⟨s, C, hs, hC, hB⟩ := T l N (Gal k) (gen r) hrep.1.gen hss
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hC) (lt_one (l := l))
  have hsub : loc k P ≤ Gal k := inf_le_right
  refine A l N lo hi k P r ((l : Ql l) ^ a) hlo ⟨inferInstance, hP, hl⟩ (hrep.mono hsub)
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)) fun m => ?_
  obtain ⟨J, _, ρ, D, hD, hcl, hρ, h⟩ := hlim m
  obtain ⟨ε, ε0, hε⟩ := rel_of hD hcl (fun j => (hρ j).1) hrep h
  refine ⟨J, inferInstance, fun _ => N, ρ, (loc k P : Set G), subset_rfl, subset_closure,
    fun j => (hρ j).2, fun c hc hj => ?_⟩
  have hc' : ∀ g ∈ c.support, g ∈ Gal k := fun g hg => hsub (hc g hg)
  have hX : (c.sum fun g a => a • (gen r g).val) ∈
      Submodule.span (Ql l) ((fun g => (gen r g).val) '' (Gal k : Set G)) :=
    Submodule.sum_mem _ fun g hg => Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span ⟨g, hc' g hg, rfl⟩)
  intro i j
  have hb := hB _ hX (‖(l : Ql l)‖ ^ m) (by positivity) (fun x hx => by
    rw [← ev_lin r hrep.1 c hc' (hs x hx)]
    refine hε _ fun j => ?_
    have e0 : (c.sum fun g a => a • (gen (ρ j) g).val) = 0 := hj j
    rw [ev_lin (ρ j) (hρ j).1.1 c hc' (hs x hx), e0]
    simpa using ε0) i j
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  have B0 : (0 : ℝ) ≤ ‖(l : Ql l)‖ ^ m := by positivity
  have h1 : ‖(l : Ql l)‖ ^ a * C ≤ 1 := by
    have := mul_lt_mul_of_pos_right ha hC
    rw [inv_mul_cancel₀ hC.ne'] at this
    exact this.le
  calc _ ≤ ‖(l : Ql l)‖ ^ a * (C * ‖(l : Ql l)‖ ^ m) := by gcongr
    _ = (‖(l : Ql l)‖ ^ a * C) * ‖(l : Ql l)‖ ^ m := by ring
    _ ≤ _ := mul_le_of_le_one_left B0 h1

end SemistableCompatibility.CrystallineLimits.CrystallineLimitOfAlgebraic
end
end
section
namespace SemistableCompatibility.CrystallineLimits
theorem pointBoxImplication_holds : PointBoxImplication := PointBoxOfAlgebraic.pointBox_of_algebraicBox
theorem crystallineLimitImplication_holds : CrystallineLimitImplication₂ := CrystallineLimitOfAlgebraic.crystallineSemisimpleLimit_of_algebraicBox
end SemistableCompatibility.CrystallineLimits
end
