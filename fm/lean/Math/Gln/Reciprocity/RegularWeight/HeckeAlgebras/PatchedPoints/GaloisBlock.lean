import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.PatchedGaloisPoint
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.UltrametricPerturbation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.A.PatchedPointBlock
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

def blk (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (hr : Rank.r = m) (a : ℕ → G) : Matrix (Fin Rank.r) (Fin Rank.r) (Ql l) :=
  Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((Z.r a).toBlocks₁₁).map ψ)

theorem galLe (hD : D.Ok) : Gal D.L ≤ Gal D.F := by
  intro g hg
  exact IntermediateField.fixingSubgroup_antitone hD.cm.le hg

theorem seq_mem_gal_base_of_mem_gal (hD : D.Ok) {a : ℕ → G} (ha : IsSequenceInSubgroup (Gal D.L) a) : IsSequenceInSubgroup (Gal D.F) a := fun n => galLe hD (ha n)

theorem toBlocks11_mul_of_toBlocks12_eq_zero {R : Type} [CommRing R] (X Y : BlockMatrix₃ m R) (hX : X.toBlocks₁₂ = 0) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ := by
  rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y, Matrix.fromBlocks_multiply]
  simp [Matrix.toBlocks_fromBlocks₁₁, hX]

theorem map_mul' (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (X Y : Matrix (Fin m) (Fin m) Z.R.R) :
    (X * Y).map ψ = X.map ψ * Y.map ψ := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

theorem blk_mul (hD : D.Ok) (Z : PatchedRingCoordinates D q k) {U : Ultrafilter ℕ} (hZ : Z.A U) (ψ : Pt Z.R) (hr : Rank.r = m)
    {a b : ℕ → G} (ha : IsSequenceInSubgroup (Gal D.L) a) (hb : IsSequenceInSubgroup (Gal D.L) b) : blk Z ψ hr (a * b) = blk Z ψ hr a * blk Z ψ hr b := by
  unfold blk
  rw [hZ.mul a b (seq_mem_gal_base_of_mem_gal hD ha) (seq_mem_gal_base_of_mem_gal hD hb), toBlocks11_mul_of_toBlocks12_eq_zero _ _ (hZ.ev a ha).1, map_mul' Z ψ]
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem blk_one (Z : PatchedRingCoordinates D q k) {U : Ultrafilter ℕ} (hZ : Z.A U) (ψ : Pt Z.R) (hr : Rank.r = m) :
    blk Z ψ hr 1 = 1 := by
  unfold blk
  rw [hZ.one]
  ext i j
  by_cases h : i = j <;> simp [Matrix.reindex_apply, Matrix.toBlocks₁₁, Matrix.one_apply, h]


theorem sequence_inv_mem_subgroup₂ {H : Subgroup G} {a : ℕ → G} (ha : IsSequenceInSubgroup H a) : IsSequenceInSubgroup H a⁻¹ := fun n => H.inv_mem (ha n)

theorem sequence_mul_mem_subgroup₂ {H : Subgroup G} {a b : ℕ → G} (ha : IsSequenceInSubgroup H a) (hb : IsSequenceInSubgroup H b) : IsSequenceInSubgroup H (a * b) :=
  fun n => H.mul_mem (ha n) (hb n)

theorem pointRep_val_eq_block (hD : D.Ok) (Z : PatchedRingCoordinates D q k) {U : Ultrafilter ℕ} (hZ : Z.A U) (ψ : Pt Z.R) (hr : Rank.r = m)
    {a : ℕ → G} (ha : IsSequenceInSubgroup (Gal D.L) a) : (ReciprocityAssembly.A.rhoP Z ψ hr a).val = blk Z ψ hr a := by
  have h1 : blk Z ψ hr a * blk Z ψ hr a⁻¹ = 1 := by
    rw [← blk_mul hD Z hZ ψ hr ha (sequence_inv_mem_subgroup₂ ha), mul_inv_cancel, blk_one Z hZ ψ hr]
  have hu : IsUnit (blk Z ψ hr a).det := Matrix.isUnit_det_of_right_inverse h1
  unfold blk at hu
  unfold ReciprocityAssembly.A.rhoP
  simp only []
  rw [dif_pos hu]
  rfl

theorem pointRep_mul (hD : D.Ok) (Z : PatchedRingCoordinates D q k) {U : Ultrafilter ℕ} (hZ : Z.A U) (ψ : Pt Z.R) (hr : Rank.r = m)
    {a b : ℕ → G} (ha : IsSequenceInSubgroup (Gal D.L) a) (hb : IsSequenceInSubgroup (Gal D.L) b) :
    ReciprocityAssembly.A.rhoP Z ψ hr (a * b) = ReciprocityAssembly.A.rhoP Z ψ hr a * ReciprocityAssembly.A.rhoP Z ψ hr b := by
  apply Units.ext
  rw [Units.val_mul, pointRep_val_eq_block hD Z hZ ψ hr (sequence_mul_mem_subgroup₂ ha hb), pointRep_val_eq_block hD Z hZ ψ hr ha, pointRep_val_eq_block hD Z hZ ψ hr hb,
    blk_mul hD Z hZ ψ hr ha hb]

end ReciprocityAssembly.A.PatchedPointBlock
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation
open scoped Classical

noncomputable section
namespace ReciprocityAssembly.A.IntegralMatrixNorm
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

def HasEntriesNormLeOne (A : Matrix (Fin N) (Fin N) (Ql l)) : Prop := ∀ s t, ‖A s t‖ ≤ 1

theorem eps_nn (K : ℕ) : 0 ≤ ‖(l : Ql l)‖ ^ K := by positivity

theorem eps_le (K : ℕ) : ‖(l : Ql l)‖ ^ K ≤ 1 := pow_le_one₀ (norm_nonneg _) LocalLiftingRing.norm_l.le

theorem norm_add_le_of_le_ultrametric₅ {x y : Ql l} {e : ℝ} (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ e) : ‖x + y‖ ≤ e :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_sum_le_of_le_ultrametric₂ {ι : Type} (s : Finset ι) (f : ι → Ql l) {e : ℝ} (he : 0 ≤ e) (h : ∀ i, ‖f i‖ ≤ e) :
    ‖∑ i ∈ s, f i‖ ≤ e :=
  Finset.sum_induction f (fun x => ‖x‖ ≤ e) (fun _ _ ha hb => norm_add_le_of_le_ultrametric₅ ha hb) (by simpa using he) (fun i _ => h i)

theorem small_add {K : ℕ} {A B : Matrix (Fin N) (Fin N) (Ql l)} (hA : FramedDeformation.CrystallineBox.Small K A) (hB : FramedDeformation.CrystallineBox.Small K B) :
    FramedDeformation.CrystallineBox.Small K (A + B) := fun s t => by
  rw [Matrix.add_apply]; exact norm_add_le_of_le_ultrametric₅ (hA s t) (hB s t)

theorem small_symm {K : ℕ} {A B : Matrix (Fin N) (Fin N) (Ql l)} (h : FramedDeformation.CrystallineBox.Small K (A - B)) :
    FramedDeformation.CrystallineBox.Small K (B - A) := fun s t => by
  rw [Matrix.sub_apply, norm_sub_rev, ← Matrix.sub_apply]; exact h s t

theorem small_trans {K : ℕ} {A B C : Matrix (Fin N) (Fin N) (Ql l)} (h1 : FramedDeformation.CrystallineBox.Small K (A - B))
    (h2 : FramedDeformation.CrystallineBox.Small K (B - C)) : FramedDeformation.CrystallineBox.Small K (A - C) := by
  have : A - C = (A - B) + (B - C) := by abel
  rw [this]; exact small_add h1 h2

theorem small_mul_right {K : ℕ} {A B : Matrix (Fin N) (Fin N) (Ql l)} (hA : FramedDeformation.CrystallineBox.Small K A) (hB : HasEntriesNormLeOne B) :
    FramedDeformation.CrystallineBox.Small K (A * B) := fun s t => by
  rw [Matrix.mul_apply]
  refine norm_sum_le_of_le_ultrametric₂ _ _ (eps_nn K) fun k => ?_
  rw [norm_mul]
  calc ‖A s k‖ * ‖B k t‖ ≤ ‖(l : Ql l)‖ ^ K * 1 := mul_le_mul (hA s k) (hB k t) (norm_nonneg _) (eps_nn K)
    _ = _ := mul_one _

theorem matrix_map_coe_sub (A B : Matrix (Fin N) (Fin N) (Ol l)) :
    ((A - B).map ((↑) : Ol l → Ql l)) = A.map (↑) - B.map (↑) := by
  ext i j; simp

theorem int_of_small {A B : Matrix (Fin N) (Fin N) (Ql l)} (hB : HasEntriesNormLeOne B) (h : FramedDeformation.CrystallineBox.Small 0 (A - B)) : HasEntriesNormLeOne A :=
  fun s t => by
  have : A s t = B s t + (A - B) s t := by rw [Matrix.sub_apply]; ring
  rw [this]; exact norm_add_le_of_le_ultrametric₅ (hB s t) ((h s t).trans (eps_le 0))

theorem int_norm {x : Ql l} : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← PadicAlgCl.valuation_coe]; exact_mod_cast Iff.rfl

theorem int_map (A : Matrix (Fin N) (Fin N) (Ol l)) : HasEntriesNormLeOne (A.map ((↑) : Ol l → Ql l)) := fun s t => by
  rw [Matrix.map_apply]; exact int_norm.1 (A s t).2

end ReciprocityAssembly.A.IntegralMatrixNorm
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open scoped Classical

noncomputable section
namespace ReciprocityAssembly.A.IntegralConjugationApproximation
open ReciprocityAssembly.A.IntegralMatrixNorm
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem int_of_app {L : Fld} {U : Ultrafilter ℕ} {r : (ℕ → G) → GL (Fin N) (Ql l)}
    {ρ : ℕ → G → Matrix (Fin N) (Fin N) (Ol l)} {a : ℕ → G}
    (happ : ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small 0 ((ρ n (a n)).map (↑) - (r a).val : Matrix _ _ (Ql l))) :
    HasEntriesNormLeOne (r a).val := by
  obtain ⟨n, hn⟩ := happ.exists
  exact int_of_small (int_map _) (small_symm hn)

theorem conj_ev {L : Fld} {U : Ultrafilter ℕ} {r : (ℕ → G) → GL (Fin N) (Ql l)}
    (hmul : ∀ a b, IsSequenceInSubgroup (Gal L) a → IsSequenceInSubgroup (Gal L) b → r (a * b) = r a * r b)
    (hint : ∀ a, IsSequenceInSubgroup (Gal L) a → HasEntriesNormLeOne (r a).val) {K : ℕ} {ρ : ℕ → G → Matrix (Fin N) (Fin N) (Ol l)}
    (happ : ∀ a, IsSequenceInSubgroup (Gal L) a → ∀ᶠ n in (U : Filter ℕ),
      FramedDeformation.CrystallineBox.Small K ((ρ n (a n)).map (↑) - (r a).val : Matrix _ _ (Ql l)))
    (I : ℕ → Set G) (hI : ∀ n, I n ⊆ Gal L)
    (hloc : ∀ᶠ n in (U : Filter ℕ), ∀ g ∈ Gal L, ∀ h ∈ I n,
      FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) :
    ∀ᶠ n in (U : Filter ℕ), ∀ g ∈ Gal L, ∀ σ ∈ Gal L, ∀ h ∈ I n,
      FramedDeformation.CrystallineBox.Small K ((ρ n (g * (σ * h * σ⁻¹)) - ρ n g).map (↑) : Matrix _ _ (Ql l)) := by
  by_contra hb
  have hB := Ultrafilter.eventually_not.2 hb
  have hw : ∀ n, ∃ g σ h : G, g ∈ Gal L ∧ σ ∈ Gal L ∧ h ∈ Gal L ∧
      (¬ (∀ g ∈ Gal L, ∀ σ ∈ Gal L, ∀ h ∈ I n,
        FramedDeformation.CrystallineBox.Small K ((ρ n (g * (σ * h * σ⁻¹)) - ρ n g).map (↑) : Matrix _ _ (Ql l))) →
        h ∈ I n ∧ ¬ FramedDeformation.CrystallineBox.Small K ((ρ n (g * (σ * h * σ⁻¹)) - ρ n g).map (↑) : Matrix _ _ (Ql l))) := by
    intro n
    by_cases hn : ∀ g ∈ Gal L, ∀ σ ∈ Gal L, ∀ h ∈ I n,
        FramedDeformation.CrystallineBox.Small K ((ρ n (g * (σ * h * σ⁻¹)) - ρ n g).map (↑) : Matrix _ _ (Ql l))
    · exact ⟨1, 1, 1, one_mem _, one_mem _, one_mem _, fun h => absurd hn h⟩
    · have hn' := hn
      push Not at hn'
      obtain ⟨g, hg, σ, hσ, h, hh, hs⟩ := hn'
      exact ⟨g, σ, h, hg, hσ, hI n hh, fun _ => ⟨hh, hs⟩⟩
  choose g σ h hg hσ hh hbad using hw
  have hg' : IsSequenceInSubgroup (Gal L) g := hg
  have hσ' : IsSequenceInSubgroup (Gal L) σ := hσ
  have hh' : IsSequenceInSubgroup (Gal L) h := hh
  have hσi : IsSequenceInSubgroup (Gal L) σ⁻¹ := fun n => (Gal L).inv_mem (hσ n)
  have ha2 : IsSequenceInSubgroup (Gal L) (g * σ) := fun n => (Gal L).mul_mem (hg n) (hσ n)
  have ha1 : IsSequenceInSubgroup (Gal L) (g * σ * h) := fun n => (Gal L).mul_mem (ha2 n) (hh n)
  have ha3 : IsSequenceInSubgroup (Gal L) (g * (σ * h * σ⁻¹)) :=
    fun n => (Gal L).mul_mem (hg n) ((Gal L).mul_mem ((Gal L).mul_mem (hσ n) (hh n)) (hσi n))
  obtain ⟨n, h1, h2, h3, h4, hl, hn⟩ :=
    ((happ _ ha1).and ((happ _ ha2).and ((happ _ ha3).and ((happ _ hg').and (hloc.and hB))))).exists
  obtain ⟨hin, hns⟩ := hbad n hn
  have hl' := hl (g n * σ n) (ha2 n) (h n) hin
  rw [matrix_map_coe_sub] at hl'
  have D1 : FramedDeformation.CrystallineBox.Small K ((r (g * σ * h)).val - (r (g * σ)).val) :=
    small_trans (small_symm h1) (small_trans hl' h2)
  have e3 : (r (g * (σ * h * σ⁻¹))).val = (r (g * σ * h)).val * (r σ⁻¹).val := by
    rw [← Units.val_mul, ← hmul _ _ ha1 hσi]
    congr 2
  have e4 : (r g).val = (r (g * σ)).val * (r σ⁻¹).val := by
    rw [← Units.val_mul, ← hmul _ _ ha2 hσi, mul_inv_cancel_right]
  have D2 : FramedDeformation.CrystallineBox.Small K ((r (g * (σ * h * σ⁻¹))).val - (r g).val) := by
    rw [e3, e4, ← Matrix.sub_mul]
    exact small_mul_right D1 (hint _ hσi)
  apply hns
  rw [matrix_map_coe_sub]
  exact small_trans h3 (small_trans D2 (small_symm h4))

end ReciprocityAssembly.A.IntegralConjugationApproximation
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.A.BlockRestrictionDetPerturbation
def ResOf : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (m q : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] [IsCMField D.L] (R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l))
  (hr : Rank.r = m) (S : Finset (AdelicSymplecticBasics.Pl D.L)) (wq : ℕ → Fin q → AdelicSymplecticBasics.Pl D.L) (Q : ℕ → TaylorWilesPrimes q) (c : G),
  D.Ok → AutomorphicRepresentationsGL.IsCx c → (∀ n, (Q n).Ok l n D.F D.L D.T) → (∀ n i, TameTaylorWilesSystems.Ov (wq n i) ((Q n).P i)) →
  (∀ n (w : AdelicSymplecticBasics.Pl D.L) (P : Ideal Zb), w ∉ S → (∀ i, w ≠ wq n i ∧ w ≠ UnitaryLift.cP (wq n i)) → TameTaylorWilesSystems.Ov w P →
    P.IsMaximal ∧ GreenbergWilesCohomology.Out D.F D.T P ∧ ∀ i, ¬ Same D.F ((Q n).P i) P) →
  (∀ g ∈ Gal D.L, (AutomorphyLiftingStatement.gen R' g).val = Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((D.R' g).toBlocks₁₁).map ((↑) : OE E → Ql l))) →
  AutomorphyLiftingStatement.IsRep (Gal D.L) R' ∧ ∀ (w : AdelicSymplecticBasics.Pl D.L) P, w ∉ S → TameTaylorWilesSystems.Ov w P → AutomorphyLiftingStatement.Unram D.L P R'
end ReciprocityAssembly.A.BlockRestrictionDetPerturbation
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section

namespace ReciprocityAssembly.A.BlockRestrictionDetPerturbation
def DetClose : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι (Ql l)) (ε : ℝ),
  0 ≤ ε → ε < 1 → (∀ i j, ‖A i j‖ ≤ 1) → (∀ i j, ‖B i j - A i j‖ ≤ ε) → ‖B.det - A.det‖ ≤ ε
def LimEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l), FiniteDimensional ℚ_[l] E → ∀ (U : Ultrafilter ℕ) (u : ℕ → OE E),
  ∃ x, IsUltrafilterLimit U u x
def FrobRel : Prop := ∀ (k : Fld) [NumberField k] (P P' : Ideal Zb) (φ φ' : G), P.IsMaximal → P'.IsMaximal →
  P.under (𝓞 k) = P'.under (𝓞 k) → IsFrob k P φ → IsFrob k P' φ' →
  ∃ g ∈ Gal k, ∃ h ∈ Ine P ⊓ Gal k, φ' = g * (h * φ) * g⁻¹
end ReciprocityAssembly.A.BlockRestrictionDetPerturbation
end
end
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter

noncomputable section
namespace ReciprocityAssembly.A.BlockRestrictionDetPerturbation

theorem detClose_holds : DetClose := by
  intro l _ ι _ _ A B ε e0 e1 hA hB
  exact UltrametricDetPerturbation.det_close A B ε e0 e1 hA hB

theorem limEx_holds : LimEx := by
  intro l _ E fd U u
  obtain ⟨x, hx, hle⟩ := (LocalLiftingRing.isCompact_coefficientRing fd).ultrafilter_le_nhds (U.map fun n => (u n : Ql l))
    (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      exact Filter.univ_mem' fun n => (u n).2)
  refine ⟨⟨x, hx⟩, ?_⟩
  rw [Ultrafilter.coe_map] at hle
  exact hle

theorem frobRel_holds : FrobRel := by
  intro k _ P P' φ φ' hP hP' hu hφ hφ'
  obtain ⟨g, hg, rfl⟩ := CharactersWithLocalConditions.trans_primes k P P' hu
  have h1 := ClassFieldsTheory.A.frob_conj hφ' hg
  rw [inv_smul_smul] at h1
  refine ⟨g, hg, g⁻¹ * φ' * g * φ⁻¹, ⟨?_, ?_⟩, by group⟩
  · show ∀ x : Zb, (g⁻¹ * φ' * g * φ⁻¹) • x - x ∈ P
    intro x
    have a := h1.2 (φ⁻¹ • x)
    have b := hφ.2 (φ⁻¹ • x)
    rw [smul_inv_smul] at b
    rw [mul_smul]
    convert P.sub_mem a b using 1
    ring
  · exact (Gal k).mul_mem h1.1 ((Gal k).inv_mem hφ.1)

end ReciprocityAssembly.A.BlockRestrictionDetPerturbation

end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.A.PatchedBlockIrreducible
open ReciprocityAssembly.A.PatchedPointBlock
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

theorem ultra_lt {x y s : Ql l} {ε : ℝ} (h1 : ‖x - s‖ ≤ ε) (e1 : ε < 1) (h2 : ‖y - s‖ < 1) : ‖x - y‖ < 1 := by
  have h := IsUltrametricDist.norm_add_le_max (x - s) (s - y)
  rw [show x - s + (s - y) = x - y by ring, norm_sub_rev s y] at h
  exact lt_of_le_of_lt h (max_lt (lt_of_le_of_lt h1 e1) h2)

def unc (r : ℕ) : Matrix (Fin r) (Fin r) (Ql l) ≃ₗ[Ql l] (Fin r × Fin r → Ql l) where
  toFun M p := M p.1 p.2
  invFun v i j := v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable (U : Ultrafilter ℕ) (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (hr : Rank.r = m) (R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l)) (ε : ℝ)

theorem int_gen (hRR : ∀ g ∈ Gal D.L, (AutomorphyLiftingStatement.gen R' g).val =
      Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((D.R' g).toBlocks₁₁).map ((↑) : OE E → Ql l)))
    {g : G} (hg : g ∈ Gal D.L) (a b : Fin Rank.r) : ‖(AutomorphyLiftingStatement.gen R' g).val a b‖ ≤ 1 := by
  rw [hRR g hg]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, Matrix.toBlocks₁₁, Matrix.of_apply]
  exact LocalLiftingRing.nle _

theorem close_const (hD : D.Ok) (hZ : Z.A U)
    (hRR : ∀ g ∈ Gal D.L, (AutomorphyLiftingStatement.gen R' g).val =
      Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((D.R' g).toBlocks₁₁).map ((↑) : OE E → Ql l)))
    (hcl : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s → ‖ψ (Z.r γ i j) - s‖ ≤ ε)
    {g : G} (hg : g ∈ Gal D.L) (a b : Fin Rank.r) :
    ‖(ReciprocityAssembly.A.rhoP Z ψ hr (fun _ => g)).val a b - (AutomorphyLiftingStatement.gen R' g).val a b‖ ≤ ε := by
  have hc : IsSequenceInSubgroup (Gal D.L) (fun _ => g) := fun _ => hg
  rw [pointRep_val_eq_block hD Z hZ ψ hr hc, hRR g hg]
  unfold blk
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, Matrix.toBlocks₁₁, Matrix.of_apply]
  exact hcl _ (seq_mem_gal_base_of_mem_gal hD hc) _ _ _ tendsto_const_nhds

theorem irr_of (hD : D.Ok) (hZ : Z.A U)
    (hRR : ∀ g ∈ Gal D.L, (AutomorphyLiftingStatement.gen R' g).val =
      Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((D.R' g).toBlocks₁₁).map ((↑) : OE E → Ql l)))
    (hcl : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s → ‖ψ (Z.r γ i j) - s‖ ≤ ε)
    (e0 : 0 ≤ ε) (e1 : ε < 1)
    (hb : ∃ g : Fin Rank.r × Fin Rank.r → G, (∀ p, g p ∈ Gal D.L) ∧
      ε < ‖(Matrix.of fun (p p' : Fin Rank.r × Fin Rank.r) => (AutomorphyLiftingStatement.gen R' (g p)).val p'.1 p'.2).det‖) :
    Submodule.span (Ql l) ((fun γ => (ReciprocityAssembly.A.rhoP Z ψ hr γ).val) '' {γ | IsGaloisSequence D.L γ}) = ⊤ := by
  obtain ⟨g, hg, hdet⟩ := hb
  set A := Matrix.of fun (p p' : Fin Rank.r × Fin Rank.r) => (AutomorphyLiftingStatement.gen R' (g p)).val p'.1 p'.2
  set B := Matrix.of fun (p p' : Fin Rank.r × Fin Rank.r) => (ReciprocityAssembly.A.rhoP Z ψ hr (fun _ => g p)).val p'.1 p'.2
  have hc := ReciprocityAssembly.A.BlockRestrictionDetPerturbation.detClose_holds l (Fin Rank.r × Fin Rank.r) A B ε e0 e1
    (fun p p' => int_gen hr R' hRR (hg p) _ _) (fun p p' => close_const U Z ψ hr R' ε hD hZ hRR hcl (hg p) _ _)
  have hB : B.det ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg] at hc
    linarith
  have hli : LinearIndependent (Ql l) B.row :=
    Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 hB))
  have hli2 : LinearIndependent (Ql l) (fun p => (ReciprocityAssembly.A.rhoP Z ψ hr (fun _ => g p)).val) := by
    have := hli.map' (unc Rank.r).symm.toLinearMap (LinearEquiv.ker _)
    have e : (fun p => (ReciprocityAssembly.A.rhoP Z ψ hr (fun _ => g p)).val) = (unc Rank.r).symm ∘ B.row := by
      funext p
      rfl
    rw [e]
    exact this
  have htop := hli2.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_matrix])
  rw [eq_top_iff, ← htop]
  apply Submodule.span_mono
  rintro _ ⟨p, rfl⟩
  exact ⟨fun _ => g p, fun n => hg p, rfl⟩

theorem eventually_norm_rhoP_sub_gen_lt_one (hD : D.Ok) (hZ : Z.A U)
    (hRR : ∀ g ∈ Gal D.L, (AutomorphyLiftingStatement.gen R' g).val =
      Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((D.R' g).toBlocks₁₁).map ((↑) : OE E → Ql l)))
    (hcl : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s → ‖ψ (Z.r γ i j) - s‖ ≤ ε)
    (e1 : ε < 1) : ∀ γ, IsGaloisSequence D.L γ → ∀ᶠ n in (U : Filter ℕ), ∀ a b,
      ‖(ReciprocityAssembly.A.rhoP Z ψ hr γ).val a b - (AutomorphyLiftingStatement.gen R' (γ n)).val a b‖ < 1 := by
  intro γ hγ
  have hγ' : IsSequenceInSubgroup (Gal D.L) γ := hγ
  refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
  obtain ⟨s, hs⟩ := ReciprocityAssembly.A.BlockRestrictionDetPerturbation.limEx_holds l E hD.fd U
    (fun n => D.R' (γ n) (Sum.inl ((finCongr hr.symm).symm a)) (Sum.inl ((finCongr hr.symm).symm b)))
  have h1 := hcl γ (seq_mem_gal_base_of_mem_gal hD hγ') _ _ s hs
  have h2 : ∀ᶠ n in (U : Filter ℕ), ‖((D.R' (γ n) (Sum.inl ((finCongr hr.symm).symm a))
      (Sum.inl ((finCongr hr.symm).symm b)) : OE E) : Ql l) - (s : Ql l)‖ < 1 :=
    ((Metric.tendsto_nhds.1 hs) 1 one_pos).mono fun n hn => by rwa [dist_eq_norm] at hn
  filter_upwards [h2] with n hn
  rw [pointRep_val_eq_block hD Z hZ ψ hr hγ', hRR (γ n) (hγ n)]
  unfold blk
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, Matrix.toBlocks₁₁, Matrix.of_apply] at h1 hn ⊢
  exact ultra_lt h1 e1 hn

end ReciprocityAssembly.A.PatchedBlockIrreducible
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.A.PatchedBlockUnramified
open ReciprocityAssembly.A.PatchedPointBlock
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

theorem small_zero {x : Ql l} (h : ∀ K : ℕ, ‖x‖ ≤ ‖(l : Ql l)‖ ^ K) : x = 0 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (LocalLiftingRing.norm_l (l := l))
  have : ‖x‖ ≤ 0 := ge_of_tendsto ht (Filter.Eventually.of_forall h)
  exact norm_eq_zero.1 (le_antisymm this (norm_nonneg _))

theorem three {x y A B : Ql l} {c : ℝ} (h1 : ‖A - B‖ ≤ c) (h2 : ‖A - x‖ ≤ c) (h3 : ‖B - y‖ ≤ c) : ‖x - y‖ ≤ c := by
  have e : x - y = (A - B) + (x - A) + (B - y) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h3)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rwa [norm_sub_rev]))

theorem pointRep_one (hD : D.Ok) (Z : PatchedRingCoordinates D q k) {U : Ultrafilter ℕ} (hZ : Z.A U) (ψ : Pt Z.R) (hr : Rank.r = m) :
    ReciprocityAssembly.A.rhoP Z ψ hr 1 = 1 := by
  apply Units.ext
  rw [pointRep_val_eq_block hD Z hZ ψ hr (a := 1) (fun n => (Gal D.L).one_mem), blk_one Z hZ ψ hr]
  rfl

theorem pointRep_inv (hD : D.Ok) (Z : PatchedRingCoordinates D q k) {U : Ultrafilter ℕ} (hZ : Z.A U) (ψ : Pt Z.R) (hr : Rank.r = m)
    {a : ℕ → G} (ha : IsSequenceInSubgroup (Gal D.L) a) : ReciprocityAssembly.A.rhoP Z ψ hr a⁻¹ = (ReciprocityAssembly.A.rhoP Z ψ hr a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← pointRep_mul hD Z hZ ψ hr ha (sequence_inv_mem_subgroup₂ ha), mul_inv_cancel, pointRep_one hD Z hZ ψ hr]

theorem unr_eq (U : Ultrafilter ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (hr : Rank.r = m) (hD : D.Ok)
    (hZ : Z.A U) (hint : ∀ K : ℕ, ∃ ρ : ℕ → G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l),
      (∀ᶠ n in (U : Filter ℕ),
        (∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal D.L, ∀ h ∈ Gal D.L ⊓ Gal M,
          FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
        ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → (∀ i, ¬ Same D.F ((Q n).P i) P) → ∀ g ∈ Gal D.L,
          ∀ h ∈ Ine P ⊓ Gal D.L, FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
      ∀ a, IsSequenceInSubgroup (Gal D.L) a → ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small K ((ρ n (a n)).map (↑) -
        Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((Z.r a).toBlocks₁₁).map ψ) : Matrix _ _ (Ql l)))
    {a h : ℕ → G} {P : ℕ → Ideal Zb} (ha : IsSequenceInSubgroup (Gal D.L) a)
    (hP : ∀ n, (P n).IsMaximal ∧ GreenbergWilesCohomology.Out D.F D.T (P n) ∧ ∀ i, ¬ Same D.F ((Q n).P i) (P n))
    (hh : ∀ n, h n ∈ Ine (P n) ⊓ Gal D.L) : ReciprocityAssembly.A.rhoP Z ψ hr (a * h) = ReciprocityAssembly.A.rhoP Z ψ hr a := by
  have hh' : IsSequenceInSubgroup (Gal D.L) h := fun n => (hh n).2
  apply Units.ext
  rw [pointRep_val_eq_block hD Z hZ ψ hr (sequence_mul_mem_subgroup₂ ha hh'), pointRep_val_eq_block hD Z hZ ψ hr ha]
  ext i j
  rw [← sub_eq_zero]
  apply small_zero
  intro K
  obtain ⟨ρ, hev, hap⟩ := hint K
  obtain ⟨n, hn1, hn2, hn3⟩ := (hev.and ((hap _ (sequence_mul_mem_subgroup₂ ha hh')).and (hap a ha))).exists
  have e1 : ‖((ρ n (a n * h n)).map (fun x : Ol l => (x : Ql l))) i j - ((ρ n (a n)).map (fun x : Ol l => (x : Ql l))) i j‖
      ≤ ‖(l : Ql l)‖ ^ K := hn1.2 (P n) (hP n).1 (hP n).2.1 (hP n).2.2 (a n) (ha n) (h n) (hh n) i j
  have e2 : ‖((ρ n (a n * h n)).map (fun x : Ol l => (x : Ql l))) i j - blk Z ψ hr (a * h) i j‖ ≤ ‖(l : Ql l)‖ ^ K :=
    hn2 i j
  have e3 : ‖((ρ n (a n)).map (fun x : Ol l => (x : Ql l))) i j - blk Z ψ hr a i j‖ ≤ ‖(l : Ql l)‖ ^ K := hn3 i j
  exact three e1 e2 e3

end ReciprocityAssembly.A.PatchedBlockUnramified
end
end
