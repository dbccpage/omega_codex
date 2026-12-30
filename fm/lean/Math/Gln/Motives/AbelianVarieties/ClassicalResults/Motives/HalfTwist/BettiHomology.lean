import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.SchemeStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.TateModuleCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomomorphismLatticeLinear
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.WeilPairingComparison
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Uniformisation
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.ComplexTorusLattice
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.BettiHomologyLattice
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LieAlgebra

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory AlgebraicGeometry MonObj Matrix NumberField
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange Coord Tate GaloisGroup specAlong)
open VersalFamily (AV Unif sp cpt)

namespace HtBetti
variable {g : ℕ}

def reindexMatrix (g : ℕ) : Matrix (HomologyBasisIndex g) (Fin (g + g)) ℚ := (1 : SquareMatrix₁₄ (g + g) ℚ).submatrix finSumFinEquiv (Equiv.refl _)
def ofSymplecticIndex (g : ℕ) : Matrix (Fin (g + g)) (HomologyBasisIndex g) ℚ := (1 : SquareMatrix₁₄ (g + g) ℚ).submatrix (Equiv.refl _) finSumFinEquiv

theorem rat_one (k : Type) [Field k] {n : Type} [DecidableEq n] : rat k (1 : Matrix n n ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem rat_mul (k : Type) [Field k] [CharZero k] {l m n : Type} [Fintype m] (a : Matrix l m ℚ) (b : Matrix m n ℚ) :
    rat k (a * b) = rat k a * rat k b := Matrix.map_mul (f := Rat.castHom k)

theorem rat_int (k : Type) [Field k] {m n : Type} (f : Matrix m n ℤ) : rat k (intMat ℚ f) = intMat k f :=
  Matrix.ext fun _ _ => Rat.cast_intCast _

theorem ofSymplecticIndex_mulVec (k : Type) [Field k] (a : HomologyBasisIndex g → k) : rat k (ofSymplecticIndex g) *ᵥ a = a ∘ finSumFinEquiv.symm := by
  have e : rat k (ofSymplecticIndex g) = (rat k (1 : SquareMatrix₁₄ (g + g) ℚ)).submatrix (Equiv.refl _) finSumFinEquiv := rfl
  rw [e, rat_one, submatrix_mulVec_equiv, one_mulVec]
  rfl

theorem ofSymplecticIndex_mul_toIx : ofSymplecticIndex g * reindexMatrix g = 1 := by
  rw [ofSymplecticIndex, reindexMatrix, submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv]

theorem toIx_mul_ofSymplecticIndex : reindexMatrix g * ofSymplecticIndex g = 1 := by
  rw [ofSymplecticIndex, reindexMatrix, submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv]

theorem cpt_eq {M : Type} [Group M] (S : Coord 2 (g + g) M) (a : HomologyBasisIndex g → ℚ_[2]) : cpt S a = S.p (.ofAdd (rat ℚ_[2] (ofSymplecticIndex g) *ᵥ a)) := by
  rw [ofSymplecticIndex_mulVec]
  rfl

theorem cpt_toIx_mulVec {M : Type} [Group M] (S : Coord 2 (g + g) M) (x : Fin (g + g) → ℚ_[2]) : cpt S (rat ℚ_[2] (reindexMatrix g) *ᵥ x) = S.p (.ofAdd x) := by
  rw [cpt_eq, mulVec_mulVec, ← rat_mul, ofSymplecticIndex_mul_toIx, rat_one, one_mulVec]

theorem exists_complexStructure_matrix (Ω : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] VersalFamily.E g) : ∃ j : Mx g ℝ, ∀ a, Ω (j *ᵥ a) = Complex.I • Ω a :=
  ⟨LinearMap.toMatrix' (Ω.symm.toLinearMap ∘ₗ (Complex.I • LinearMap.id : VersalFamily.E g →ₗ[ℂ] VersalFamily.E g).restrictScalars ℝ ∘ₗ Ω.toLinearMap), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact Ω.apply_symm_apply _⟩

theorem int_vec (k : Type) [Field k] (f : Mx g ℤ) (m : ℕ) (a : HomologyBasisIndex g → ℤ) : intMat k f *ᵥ vec k (m, a) = vec k (m, f *ᵥ a) := by
  funext i
  simp only [vec, mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]

theorem cpt_ind {Y : AV ℂ} {u : Unif Y g} {S : Coord 2 (g + g) Y.Pt} (hS : ∀ a, cpt S (vec ℚ_[2] a) = upt u (vec ℝ a)) {φ : Y.X ⟶ Y.X}
    {f : Mx g ℤ} (h : Ind u u φ f) (x : HomologyBasisIndex g → ℚ_[2]) : cpt S (intMat ℚ_[2] f *ᵥ x) = cpt S x ≫ φ := by
  have := h.1
  obtain ⟨F, hF⟩ := VersalFamily.TateModuleCoords.exists_matrix S S (MonoidHom.mk' (· ≫ φ) fun a b => MonObj.mul_comp a b φ)
  have e : (intMat ℤ_[2] f).map ((↑) : ℤ_[2] → ℚ_[2]) = intMat ℚ_[2] f := Matrix.ext fun _ _ => PadicInt.coe_intCast _
  have hf : F = intMat ℤ_[2] f := VersalFamily.TateModuleCoords.matrix_unique S _ _ fun a m => by
    have ev : (fun i => (a i : ℚ_[2]) / ((2 : ℕ) : ℚ_[2]) ^ m) = vec ℚ_[2] (m, a) := rfl
    rw [ev, hF, e, int_vec, hS, hS, ← int_vec]
    exact (h.2 _).symm
  rw [← e, ← hf]
  exact hF x

theorem exists_gen {K : Type} [Field K] [NumberField K] (τ : K →+* ℂ) : ∃ c : Finset ℂ, ∀ σ ∈ fix (c : Set ℂ), ∀ x, σ (τ x) = τ x := by
  classical
  let b := Module.finBasis ℚ K
  refine ⟨Finset.univ.image fun i => τ (b i), fun σ hσ x => ?_⟩
  have h : (((σ : ℂ →+* ℂ).comp τ).toRatAlgHom.toLinearMap) = τ.toRatAlgHom.toLinearMap := b.ext fun i =>
    (mem_fixingSubgroup_iff _).1 hσ (τ (b i)) (by simp)
  exact LinearMap.congr_fun h x

end HtBetti

open HtBetti in
theorem stBetti (hG : StGal) (hL : LieAlgebraIsAnalyticRep) : StBetti := by
  intro K _ _ κ A
  obtain ⟨g, hsm, -⟩ := MainClauses.AbelianCuspForms.dimension K A
  obtain ⟨B, pr, hB, hBs⟩ := MainClauses.AbelianCuspForms.base_change.1 K ℂ (κ.comp (algebraMap K (AlgebraicClosure K))) A.X
  have hd := hBs g hsm
  obtain ⟨u₀⟩ := AppellHumbert₂.UnifAux.nonempty (AppellHumbert₂.abelianVarietyOf B hd)
  obtain ⟨u⟩ : Nonempty (Unif B g) := ⟨AppellHumbert₂.Bridge.toPeriodUniformisation u₀⟩
  obtain ⟨j₀, hj⟩ := exists_complexStructure_matrix u.period
  have : Smooth A.X.hom := SmoothOfRelativeDimension.smooth g _
  let M : Model B := ⟨K, κ.comp (algebraMap K _), ⟨A.X⟩, isCommMonObj_of_isProper_of_geometricallyIntegral A.X, pr, hB, exists_gen _⟩
  have hbb : rat ℝ (reindexMatrix g) * rat ℝ (ofSymplecticIndex g) = 1 := by rw [← rat_mul, toIx_mul_ofSymplecticIndex, rat_one]
  let T : Tor (rat ℝ (ofSymplecticIndex g) * j₀ * rat ℝ (reindexMatrix g)) := ⟨B, g, hd, u, M, reindexMatrix g, ofSymplecticIndex g, ofSymplecticIndex_mul_toIx, toIx_mul_ofSymplecticIndex, fun a => by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hbb, Matrix.one_mul, ← mulVec_mulVec, hj]⟩
  obtain ⟨S, hS, hgal⟩ : ∃ S : Coord 2 (g + g) B.Pt, (∀ a, cpt S (vec ℚ_[2] a) = upt u (vec ℝ a)) ∧ ∀ σ w,
      (∀ x, M.Conj σ (cpt S x) (cpt S ((rat ℚ_[2] (reindexMatrix g) * w * rat ℚ_[2] (ofSymplecticIndex g)) *ᵥ x))) → T.Gal σ w :=
    (hG _ _ T).imp fun _ h => ⟨h.1, fun σ w => (h.2.1 σ w).2⟩
  obtain ⟨hpts, hex, hmon⟩ := MainClauses.AbelianCuspForms.base_hom K ℂ _ A.X A.X B.X B.X pr pr hB hB
  obtain ⟨E, hE⟩ := hpts ℂ (algebraMap ℂ ℂ)
  obtain ⟨em, hinj, hem, htor⟩ := MainClauses.AbelianCuspForms.torsion_points MainClauses.AbelianCuspForms.count MainClauses.AbelianCuspForms.dimension K ℂ κ A
  let E' : B.Pt ≃* (specAlong (κ.comp (algebraMap K (AlgebraicClosure K))) ⟶ A.X) := E
  have hE' : ∀ y : B.Pt, (E' y).left = y.left ≫ pr := hE
  have hA' : ∀ y y' : A.BarPt, sp κ ≫ y.left = sp κ ≫ y'.left → y = y' := fun y y' h =>
    hinj (Over.OverMorphism.ext ((hem y).trans (h.trans (hem y').symm)))
  obtain ⟨q, hq⟩ := MainClauses.AbelianCuspForms.BettiHomologyLattice.exists_factor em hinj (E'.toMonoidHom.comp S.p) fun x => by
    obtain ⟨m, hx⟩ := (S.range (S.p x)).1 ⟨x, rfl⟩
    refine htor _ (2 ^ m) (by positivity) ?_
    change E' (S.p x) ^ 2 ^ m = 1
    rw [← map_pow, hx, map_one]
  have hq' : ∀ x, em (q x) = E' (S.p x) := hq
  have hql : ∀ x, sp κ ≫ (q x).left = (S.p x).left ≫ pr := fun x => by
    rw [← hem, hq', hE']
  let S' : Coord 2 (g + g) A.BarPt := ⟨q, fun x => by rw [← S.ker, ← map_eq_one_iff em hinj, hq', map_eq_one_iff E' E'.injective], fun y => by
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨m, hx⟩ := (S.range (S.p x)).1 ⟨x, rfl⟩
      exact ⟨m, hinj (by rw [map_pow, hq', ← map_pow, hx, map_one, map_one])⟩
    · rintro ⟨m, hy⟩
      obtain ⟨x, hx⟩ := (S.range (E'.symm (em y))).2 ⟨m, by rw [← map_pow, ← map_pow, hy, map_one, map_one]⟩
      exact ⟨x, hinj (by rw [hq', hx, E'.apply_symm_apply])⟩⟩
  obtain ⟨ρ, -, hρ⟩ := MainClauses.AbelianCuspForms.galois K 2 (g + g) A S'
  have hρ' : ∀ δ x, (q (.ofAdd ((ρ δ).val *ᵥ x))).left = sp (δ : AlgebraicClosure K →+* AlgebraicClosure K) ≫ (q (.ofAdd x)).left := hρ
  have hend : ∀ φ : A.X ⟶ A.X, ∃ r : SquareMatrix₁₄ (g + g) ℚ, IsMonHom φ → Commute (rat ℝ (ofSymplecticIndex g) * j₀ * rat ℝ (reindexMatrix g)) (rat ℝ r) ∧
      (∀ x, q (.ofAdd (rat ℚ_[2] r *ᵥ x)) = q (.ofAdd x) ≫ φ) ∧
      LieTr A (κ.comp (algebraMap K _)) φ (complexTrace₂ (rat ℝ (ofSymplecticIndex g) * j₀ * rat ℝ (reindexMatrix g)) r) := by
    intro φ
    by_cases hφ : IsMonHom φ
    · obtain ⟨φ', hφ', -⟩ := hex φ
      have hm := (hmon φ φ' hφ').1 hφ
      obtain ⟨f, L, hf, hLe⟩ := VersalFamily.linear g g B B u u φ' hd hd hm
      have hI : Ind u u φ' f := ⟨hm, fun a => by rw [upt, upt, ← hf, hLe]⟩
      have hc : j₀ * intMat ℝ f = intMat ℝ f * j₀ := toLin'.injective (LinearMap.ext fun a => u.period.injective (by
        rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, hj, ← hf, ← hf, hj, map_smul]))
      refine ⟨ofSymplecticIndex g * intMat ℚ f * reindexMatrix g, fun _ => ⟨?_, fun x => hA' _ _ ?_, fun n 𝔇 D hD => ?_⟩⟩
      · have hx : ∀ y : Matrix (HomologyBasisIndex g) (Fin (g + g)) ℝ, rat ℝ (reindexMatrix g) * (rat ℝ (ofSymplecticIndex g) * y) = y := fun y => by
          rw [← Matrix.mul_assoc, hbb, Matrix.one_mul]
        rw [rat_mul, rat_mul, rat_int, commute_iff_eq]
        simp only [Matrix.mul_assoc, hx]
        rw [← Matrix.mul_assoc j₀, hc, Matrix.mul_assoc]
      · rw [hql, rat_mul, rat_mul, rat_int, ← mulVec_mulVec, ← mulVec_mulVec, ← cpt_eq, cpt_ind hS hI, cpt_toIx_mulVec, Over.comp_left,
          Over.comp_left, Category.assoc, hφ', ← Category.assoc, ← hql, Category.assoc]
      · obtain ⟨𝔈, h𝔈⟩ := MainClauses.AbelianCuspForms.lie_base K ℂ _ A.X B.X pr n 𝔇 hB
        exact (AddMonoidHom.map_trace _ D).trans (hL _ _ T φ' f hI n 𝔈 _ (h𝔈 φ φ' D hφ' hD))
    · exact ⟨0, fun h => absurd h hφ⟩
  choose r hr using hend
  refine ⟨⟨⟨g + g, ρ, q, S'.ker, S'.range, hρ⟩, _, T, r, hr, fun σ δ h => hgal σ _ fun x => ?_⟩⟩
  have hκ : (σ : ℂ →+* ℂ).comp κ = κ.comp (δ : AlgebraicClosure K →+* AlgebraicClosure K) := RingHom.ext h
  change (cpt S ((rat ℚ_[2] (reindexMatrix g) * (ρ δ).val * rat ℚ_[2] (ofSymplecticIndex g)) *ᵥ x)).left ≫ pr = sp (σ : ℂ →+* ℂ) ≫ (cpt S x).left ≫ pr
  rw [← mulVec_mulVec, ← mulVec_mulVec, cpt_toIx_mulVec, cpt_eq, ← hql, ← hql, hρ', ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hκ]

end AbelianMotives.ClassicalResults₂.HalfTwist₂
