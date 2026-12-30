import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.IntegralLimitHomomorphism
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.TameCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.PlaceRepresentatives
import Mathlib.FieldTheory.Normal.Closure
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.SplitPlacesChebotarev
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalKummerFiniteness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.UltralimitUniformity
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.EquivariantCochainMaps
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.DeterminantFromTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.TaylorTraceConstruction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LimitRepresentation
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.MonomialModuleExistence
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ResidueFields.NullIdeal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.PointAtConstants
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.CyclotomicSquareCharacter
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.UltrafilterLemmas
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.HeckePolynomialWeights
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine IsFrob)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical Pointwise Matrix

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace SmoothUnramifiedCharacter
open T LimitRepCharacterStatements LimitCharacterMultiplicative
section
variable {l : ℕ} [Fact l.Prime]

theorem pow_close {x y : Ql l} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (m : ℕ) : ‖x ^ m - y ^ m‖ ≤ ‖x - y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : x ^ (m + 1) - y ^ (m + 1) = x ^ m * (x - y) + (x ^ m - y ^ m) * y := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx))
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans ih

theorem mul_close {c₁ c₂ x₁ x₂ : Ql l} {ε : ℝ} (h₁ : ‖c₁‖ ≤ 1) (h₂ : ‖x₂‖ ≤ 1) (hc : ‖c₁ - c₂‖ ≤ ε)
    (hx : ‖x₁ - x₂‖ ≤ ε) : ‖c₁ * x₁ - c₂ * x₂‖ ≤ ε := by
  have e : c₁ * x₁ - c₂ * x₂ = c₁ * (x₁ - x₂) + (c₁ - c₂) * x₂ := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans hx
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) h₂).trans hc

theorem hom_one {L : Fld} {χ : G → (Ol l)ˣ} (h : AutomorphyLiftingStatement.IsHom (Gal L) χ) : χ 1 = 1 := by
  have e := h 1 (Gal L).one_mem 1 (Gal L).one_mem
  rw [mul_one] at e
  exact (mul_eq_left.1 e.symm)

theorem mem_inertia_iff₂ {P : Ideal Zb} {h : G} : h ∈ Ine P ↔ ∀ x : Zb, h • x - x ∈ P := Iff.rfl

theorem conj_mem_inertia_smul₂ {Q : Ideal Zb} {k : G} (σ : G) (hk : k ∈ Ine Q) : σ * k * σ⁻¹ ∈ Ine (σ • Q) := by
  rw [mem_inertia_iff₂] at hk ⊢
  intro x
  have e : (σ * k * σ⁻¹) • x - x = σ • (k • (σ⁻¹ • x) - σ⁻¹ • x) := by
    rw [smul_sub, mul_smul, mul_smul, smul_inv_smul]
  rw [e]
  exact Ideal.smul_mem_pointwise_smul _ _ _ (hk _)

theorem max_smul {Q : Ideal Zb} (hQ : Q.IsMaximal) (σ : G) : (σ • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_def]
  exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb σ)

theorem frob_mul {L : Fld} {P : Ideal Zb} {φ h : G} (hφ : IsFrob L P φ) (hh : h ∈ Ine P ⊓ Gal L) :
    IsFrob L P (h * φ) := by
  refine ⟨(Gal L).mul_mem hh.2 hφ.1, fun x => ?_⟩
  have e : (h * φ) • x - x ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) =
      (h • (φ • x) - φ • x) + (φ • x - x ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L))) := by
    rw [mul_smul]; ring
  rw [e]
  exact P.add_mem ((mem_inertia_iff₂.1 hh.1) _) (hφ.2 x)

theorem chi_smooth {L : Fld} {χ : G → (Ol l)ˣ} (hh : AutomorphyLiftingStatement.IsHom (Gal L) χ)
    (hc : ContinuousOn (fun g => (((χ g : (Ol l)ˣ) : Ol l) : Ql l)) (Gal L)) (K : ℕ) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ h ∈ Gal L ⊓ Gal M, ‖(((χ h : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have hl : (0 : ℝ) < ‖(l : Ql l)‖ ^ K :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) _
  have hb : Metric.closedBall (1 : Ql l) (‖(l : Ql l)‖ ^ K) ∈
      nhds ((fun g => (((χ g : (Ol l)ˣ) : Ol l) : Ql l)) 1) := by
    simp only [hom_one hh, Units.val_one, OneMemClass.coe_one]
    exact Metric.closedBall_mem_nhds _ hl
  obtain ⟨u, hu, h1u, hsub⟩ := mem_nhdsWithin.1 (hc 1 (Gal L).one_mem hb)
  obtain ⟨E, hE, hEu⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb u).1 (hu.mem_nhds h1u)
  refine ⟨E, hE, fun h hh' => ?_⟩
  have := hsub ⟨hEu hh'.2, hh'.1⟩
  simpa [Metric.mem_closedBall, dist_eq_norm] using this

theorem chi_unr {L : Fld} [NumberField L] {χ : G → (Ol l)ˣ} (hh : AutomorphyLiftingStatement.IsHom (Gal L) χ)
    (hf : ∀ (w : AdelicSymplecticBasics.Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → FrAt w φ → ((χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal)
    {w : AdelicSymplecticBasics.Pl L} {P : Ideal Zb} (hw : w ∉ UnitaryTraceFormula.ovP L l) (ov : TameTaylorWilesSystems.Ov w P) {h : G} (hI : h ∈ Ine P ⊓ Gal L) :
    χ h = 1 := by
  obtain ⟨φ, hφ⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := L) P ov.1
  have e1 := hf w φ hw ⟨P, ov, hφ⟩
  have e2 := hf w (h * φ) hw ⟨P, ov, frob_mul hφ hI⟩
  have hφi : φ⁻¹ ∈ Gal L := (Gal L).inv_mem hφ.1
  have hhi : h⁻¹ ∈ Gal L := (Gal L).inv_mem hI.2
  have e3 : χ (h * φ)⁻¹ = χ φ⁻¹ * χ h⁻¹ := by rw [mul_inv_rev]; exact hh _ hφi _ hhi
  have e4 : χ h⁻¹ = 1 := by
    have e : χ (h * φ)⁻¹ = χ φ⁻¹ := Units.ext (e2.trans e1.symm)
    rw [e3] at e
    exact mul_eq_left.1 e
  have e5 := hh h hI.2 h⁻¹ hhi
  rw [mul_inv_cancel, hom_one hh, e4, mul_one] at e5
  exact e5.symm

theorem liesOver_smul₂ {L : Fld} [NumberField L] {w : TameTaylorWilesSystems.Pl L} {Q : Ideal Zb} {g : G} (hg : g ∈ Gal L) (ov : TameTaylorWilesSystems.Ov w Q) :
    TameTaylorWilesSystems.Ov w (g • Q) := DerivedPatching.PlaceRepresentatives₂.over_place_of_same ov ⟨g, hg, rfl⟩

theorem nat_mem {L : Fld} [NumberField L] {w : TameTaylorWilesSystems.Pl L} {Q : Ideal Zb} (ov : TameTaylorWilesSystems.Ov w Q) (N : ℕ) :
    (N : 𝓞 L) ∈ w.asIdeal ↔ (N : Zb) ∈ Q := by
  rw [← ov.2, Ideal.under_def, Ideal.mem_comap, map_natCast]

theorem smul_nat (σ : G) (N : ℕ) : σ • (N : Zb) = N :=
  map_natCast (MulSemiringAction.toRingHom G Zb σ) N

theorem norm_cl {M : Fld} (hM : FiniteDimensional ℚ M) : ∃ N : Fld, FiniteDimensional ℚ N ∧ Gal N ≤ Gal M ∧
    ∀ σ : G, ∀ h ∈ Gal N, σ * h * σ⁻¹ ∈ Gal N := by
  have := hM
  have : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  refine ⟨IntermediateField.normalClosure ℚ M Qb, inferInstance,
    IntermediateField.fixingSubgroup_antitone (IntermediateField.le_normalClosure M), fun σ h hh => ?_⟩
  have hN : Normal ℚ (IntermediateField.normalClosure ℚ M Qb) := normalClosure.normal ℚ M Qb
  have e := IntermediateField.normal_iff_forall_map_eq'.mp hN σ
  show σ * h * σ⁻¹ ∈ (IntermediateField.normalClosure ℚ M Qb).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  rw [← e] at hx
  obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 hx
  have hy' := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh y hy
  simp [AlgEquiv.mul_apply, hy']

section
variable (l) {L : Fld} [NumberField L]
def primeMulNormProd (T : Finset (AdelicSymplecticBasics.Pl L)) : ℕ := l * ∏ w ∈ T, Ideal.absNorm w.asIdeal

theorem primeMulNormProd_ne_zero (T : Finset (AdelicSymplecticBasics.Pl L)) : primeMulNormProd l T ≠ 0 := by
  refine mul_ne_zero (Fact.out : l.Prime).ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => ?_)
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact w.ne_bot

theorem fin_mem (N : ℕ) (hN : N ≠ 0) : {v : AdelicSymplecticBasics.Pl L | (N : 𝓞 L) ∈ v.asIdeal}.Finite := by
  have hI : Ideal.span {(N : 𝓞 L)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hN
  refine (Ideal.finite_factors hI).subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq] at hv ⊢
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hv

def placesDividingNormProd (T : Finset (AdelicSymplecticBasics.Pl L)) : Finset (AdelicSymplecticBasics.Pl L) := (fin_mem (primeMulNormProd l T) (primeMulNormProd_ne_zero l T)).toFinset
end

section
variable {L : Fld} [NumberField L] {T : Finset (AdelicSymplecticBasics.Pl L)}
theorem mem_placesDividingNormProd {v : AdelicSymplecticBasics.Pl L} : v ∈ placesDividingNormProd l T ↔ (primeMulNormProd l T : 𝓞 L) ∈ v.asIdeal := Set.Finite.mem_toFinset _

theorem mem_placesDividingNormProd_of_mem {w : AdelicSymplecticBasics.Pl L} (hw : w ∈ T) : w ∈ placesDividingNormProd l T := by
  rw [mem_placesDividingNormProd, primeMulNormProd, ← Finset.mul_prod_erase T _ hw, mul_left_comm, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem w.asIdeal)

theorem not_mem_placesOver_of_not_mem {w : AdelicSymplecticBasics.Pl L} (hw : w ∉ placesDividingNormProd l T) : w ∉ UnitaryTraceFormula.ovP L l := fun h => hw (by
  rw [mem_placesDividingNormProd, primeMulNormProd, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ h)

theorem conj_not_mem_of_not_mem {w w' : AdelicSymplecticBasics.Pl L} {P : Ideal Zb} (σ : G) (hw : w ∉ placesDividingNormProd l T) (ov : TameTaylorWilesSystems.Ov w P)
    (ov' : TameTaylorWilesSystems.Ov w' (σ • P)) : w' ∉ T := fun hT => hw (by
  rw [mem_placesDividingNormProd, nat_mem ov]
  have h := (nat_mem ov' _).1 (mem_placesDividingNormProd.1 (mem_placesDividingNormProd_of_mem (l := l) hT))
  rwa [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_nat] at h)
end

section
variable {K : ℕ}
theorem small_blk {r : ℕ} {A A' D D' : Matrix (Fin r) (Fin r) (Ql l)} (hA : FramedDeformation.CrystallineBox.Small K (A - A'))
    (hD : FramedDeformation.CrystallineBox.Small K (D - D')) :
    FramedDeformation.CrystallineBox.Small K (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 D) -
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A' 0 0 D')) := by
  intro i j
  rw [Matrix.sub_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
  generalize finSumFinEquiv.symm i = i'
  generalize finSumFinEquiv.symm j = j'
  have h0 : ‖(0 : Ql l) - 0‖ ≤ ‖(l : Ql l)‖ ^ K := by rw [sub_zero, norm_zero]; positivity
  rcases i' with i' | i' <;> rcases j' with j' | j' <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  · have h := hA i' j'; rwa [Matrix.sub_apply] at h
  · exact h0
  · exact h0
  · have h := hD i' j'; rwa [Matrix.sub_apply] at h

theorem small_T {ι κ : Type} {X Y : Matrix ι κ (Ql l)} (h : FramedDeformation.CrystallineBox.Small K (X - Y)) : FramedDeformation.CrystallineBox.Small K (Xᵀ - Yᵀ) :=
  fun i j => by
    have h' := h j i
    rwa [Matrix.sub_apply] at h' ⊢

theorem small_pair {ι κ : Type} {c₁ c₂ : Ql l} {X₁ X₂ : Matrix ι κ (Ql l)} (h₁ : ‖c₁‖ ≤ 1) (h₂ : ∀ i j, ‖X₂ i j‖ ≤ 1)
    (hc : ‖c₁ - c₂‖ ≤ ‖(l : Ql l)‖ ^ K) (hX : FramedDeformation.CrystallineBox.Small K (X₁ - X₂)) : FramedDeformation.CrystallineBox.Small K (c₁ • X₁ - c₂ • X₂) :=
  fun i j => by
    have h := hX i j
    rw [Matrix.sub_apply] at h
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_close h₁ (h₂ i j) hc h
end

theorem map_blk {r : ℕ} (a b : Ol l) (A D : Matrix (Fin r) (Fin r) (Ol l)) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (a • A) 0 0 (b • D))).map ((↑) : Ol l → Ql l) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks ((a : Ql l) • A.map (↑)) 0 0 ((b : Ql l) • D.map (↑))) := by
  ext i j
  rw [Matrix.map_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
  generalize finSumFinEquiv.symm i = i'
  generalize finSumFinEquiv.symm j = j'
  rcases i' with i' | i' <;> rcases j' with j' | j' <;> simp

theorem matrix_map_coe_sub₂ {ι κ : Type} (X Y : Matrix ι κ (Ol l)) :
    (X - Y).map ((↑) : Ol l → Ql l) = X.map (↑) - Y.map (↑) := by
  ext i j; simp
end

variable {l : ℕ} [Fact l.Prime] [Rank] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {𝒢 : PointGaloisData Z}

def characterValue (𝒢 : PointGaloisData Z) (g : G) : Ql l := (((𝒢.χ g : (Ol l)ˣ) : Ol l) : Ql l)

def appr (𝒢 : PointGaloisData Z) (P : ℕ → G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l)) (n : ℕ) (g : G) :
    Matrix (Fin (Rank.r + Rank.r)) (Fin (Rank.r + Rank.r)) (Ol l) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks
    ((((𝒢.χ g : (Ol l)ˣ) : Ol l) ^ Rank.r) • P n g) 0 0
    ((((𝒢.χ g : (Ol l)ˣ) : Ol l) ^ (Rank.r - 1)) • (P n (𝒢.cx * g⁻¹ * 𝒢.cx⁻¹))ᵀ))

theorem appr_map (P : ℕ → G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l)) (n : ℕ) (g : G) :
    (appr 𝒢 P n g).map ((↑) : Ol l → Ql l) = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks
      (characterValue 𝒢 g ^ Rank.r • (P n g).map (↑)) 0 0
      (characterValue 𝒢 g ^ (Rank.r - 1) • ((P n (𝒢.cx * g⁻¹ * 𝒢.cx⁻¹)).map (↑))ᵀ)) := by
  rw [appr, map_blk, Matrix.transpose_map]
  push_cast
  rfl

theorem entM {ι κ : Type} (X : Matrix ι κ (Ol l)) (i : ι) (j : κ) : ‖X.map ((↑) : Ol l → Ql l) i j‖ ≤ 1 :=
  LocalGlobalTorsion.T.IwahoriTameCharacter₂.norm_coe_integer_le_one₂ _

theorem norm_characterValue_le_one (g : G) : ‖characterValue 𝒢 g‖ ≤ 1 := LocalGlobalTorsion.T.IwahoriTameCharacter₂.norm_coe_integer_le_one₂ _

theorem pow_step {a b : Ql l} {ε : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖b - 1‖ ≤ ε) (m : ℕ) :
    ‖(a * b) ^ m - a ^ m‖ ≤ ε := by
  have e : (a * b) ^ m - a ^ m = a ^ m * (b ^ m - 1 ^ m) := by ring
  rw [e, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans
    ((pow_close hb (by simp) m).trans h)

theorem characterValue_mul₂ (hOk : 𝒢.Ok) {g h : G} (hg : g ∈ Gal L) (hh : h ∈ Gal L) : characterValue 𝒢 (g * h) = characterValue 𝒢 g * characterValue 𝒢 h := by
  simp only [characterValue]
  rw [hOk.chi.1 g hg h hh]
  push_cast
  rfl

theorem step (hOk : 𝒢.Ok) (P : ℕ → G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l)) {K n : ℕ} {g h : G}
    (hg : g ∈ Gal L) (hh : h ∈ Gal L) (hχ : ‖characterValue 𝒢 h - 1‖ ≤ ‖(l : Ql l)‖ ^ K)
    (h1 : FramedDeformation.CrystallineBox.Small K ((P n (g * h) - P n g).map ((↑) : Ol l → Ql l)))
    (h2 : FramedDeformation.CrystallineBox.Small K ((P n (𝒢.cx * (g * h)⁻¹ * 𝒢.cx⁻¹) - P n (𝒢.cx * g⁻¹ * 𝒢.cx⁻¹)).map ((↑) : Ol l → Ql l))) :
    FramedDeformation.CrystallineBox.Small K ((appr 𝒢 P n (g * h) - appr 𝒢 P n g).map ((↑) : Ol l → Ql l)) := by
  rw [matrix_map_coe_sub₂] at h1 h2
  rw [matrix_map_coe_sub₂, appr_map, appr_map]
  have hc := fun m => (characterValue_mul₂ hOk hg hh ▸ pow_step (norm_characterValue_le_one (𝒢 := 𝒢) g) (norm_characterValue_le_one h) hχ m :
    ‖characterValue 𝒢 (g * h) ^ m - characterValue 𝒢 g ^ m‖ ≤ ‖(l : Ql l)‖ ^ K)
  exact small_blk (small_pair (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_characterValue_le_one _)) (entM _) (hc _) h1)
    (small_pair (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_characterValue_le_one _)) (fun i j => entM _ j i) (hc _) (small_T h2))

theorem clause1 (hOk : 𝒢.Ok) (P : ℕ → G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l)) {K n : ℕ}
    (hs : ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal M,
      FramedDeformation.CrystallineBox.Small K ((P n (g * h) - P n g).map ((↑) : Ol l → Ql l)))
    {Mχ : Fld} (hMχ : FiniteDimensional ℚ Mχ) (hχs : ∀ h ∈ Gal L ⊓ Gal Mχ, ‖characterValue 𝒢 h - 1‖ ≤ ‖(l : Ql l)‖ ^ K) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal M,
      FramedDeformation.CrystallineBox.Small K ((appr 𝒢 P n (g * h) - appr 𝒢 P n g).map ((↑) : Ol l → Ql l)) := by
  obtain ⟨M, hM, hs⟩ := hs
  obtain ⟨N, hN, hNM, hnor⟩ := norm_cl hM
  have := hN
  have := hMχ
  refine ⟨N ⊔ Mχ, inferInstance, fun g hg h hh => ?_⟩
  have h1 : h ∈ Gal N := IntermediateField.fixingSubgroup_antitone le_sup_left hh.2
  have h2 : h ∈ Gal Mχ := IntermediateField.fixingSubgroup_antitone le_sup_right hh.2
  have hg' : 𝒢.cx * g⁻¹ * 𝒢.cx⁻¹ ∈ Gal L := complexConj_conj_mem_gal hOk.base.2.2.2 L ((Gal L).inv_mem hg)
  have hk : 𝒢.cx * h⁻¹ * 𝒢.cx⁻¹ ∈ Gal L := complexConj_conj_mem_gal hOk.base.2.2.2 L ((Gal L).inv_mem hh.1)
  have hkN : 𝒢.cx * h⁻¹ * 𝒢.cx⁻¹ ∈ Gal N := hnor _ _ ((Gal N).inv_mem h1)
  have e : 𝒢.cx * (g * h)⁻¹ * 𝒢.cx⁻¹ = (𝒢.cx * g⁻¹ * 𝒢.cx⁻¹) *
      ((𝒢.cx * g⁻¹ * 𝒢.cx⁻¹)⁻¹ * (𝒢.cx * h⁻¹ * 𝒢.cx⁻¹) * (𝒢.cx * g⁻¹ * 𝒢.cx⁻¹)⁻¹⁻¹) := by group
  refine step hOk P hg hh.1 (hχs h ⟨hh.1, h2⟩) (hs g hg h ⟨hh.1, hNM h1⟩) ?_
  rw [e]
  refine hs _ hg' _ ⟨(Gal L).mul_mem ((Gal L).mul_mem ((Gal L).inv_mem hg') hk) ?_, hNM (hnor _ _ hkN)⟩
  rw [inv_inv]
  exact hg'

theorem clauseU (hOk : 𝒢.Ok) (P : ℕ → G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l)) {K n : ℕ}
    (hu : ∀ (w : AdelicSymplecticBasics.Pl L) P₀, w ∉ (F.PlacesWithAuxiliary n : Set (AdelicSymplecticBasics.Pl L)) → TameTaylorWilesSystems.Ov w P₀ → ∀ g ∈ Gal L, ∀ h ∈ Ine P₀ ⊓ Gal L,
      FramedDeformation.CrystallineBox.Small K ((P n (g * h) - P n g).map ((↑) : Ol l → Ql l))) :
    ∀ (w : AdelicSymplecticBasics.Pl L) P₀, w ∉ (placesDividingNormProd l (F.PlacesWithAuxiliary n) : Set (AdelicSymplecticBasics.Pl L)) → TameTaylorWilesSystems.Ov w P₀ → ∀ g ∈ Gal L,
      ∀ h ∈ Ine P₀ ⊓ Gal L, FramedDeformation.CrystallineBox.Small K ((appr 𝒢 P n (g * h) - appr 𝒢 P n g).map ((↑) : Ol l → Ql l)) := by
  intro w P₀ hw ov g hg h hI
  have hw1 : w ∉ placesDividingNormProd l (F.PlacesWithAuxiliary n) := hw
  have hχ : 𝒢.χ h = 1 := chi_unr hOk.chi.1 hOk.chi.2.2 (not_mem_placesOver_of_not_mem hw1) ov hI
  have hχ' : ‖characterValue 𝒢 h - 1‖ ≤ ‖(l : Ql l)‖ ^ K := by
    simp only [characterValue, hχ, Units.val_one, OneMemClass.coe_one, sub_self, norm_zero]
    positivity
  obtain ⟨w', ov'⟩ := DerivedPatching.PlaceRepresentatives₂.exists_place_under₅ (F := L) (max_smul ov.1 𝒢.cx)
  have hg' : 𝒢.cx * g⁻¹ * 𝒢.cx⁻¹ ∈ Gal L := complexConj_conj_mem_gal hOk.base.2.2.2 L ((Gal L).inv_mem hg)
  have hk : 𝒢.cx * h⁻¹ * 𝒢.cx⁻¹ ∈ Gal L := complexConj_conj_mem_gal hOk.base.2.2.2 L ((Gal L).inv_mem hI.2)
  have hkI : 𝒢.cx * h⁻¹ * 𝒢.cx⁻¹ ∈ Ine (𝒢.cx • P₀) := conj_mem_inertia_smul₂ 𝒢.cx ((Ine P₀).inv_mem hI.1)
  have hw' : w' ∉ F.PlacesWithAuxiliary n := conj_not_mem_of_not_mem 𝒢.cx hw1 ov ov'
  have ov'' := liesOver_smul₂ ((Gal L).inv_mem hg') ov'
  have e : 𝒢.cx * (g * h)⁻¹ * 𝒢.cx⁻¹ = (𝒢.cx * g⁻¹ * 𝒢.cx⁻¹) *
      ((𝒢.cx * g⁻¹ * 𝒢.cx⁻¹)⁻¹ * (𝒢.cx * h⁻¹ * 𝒢.cx⁻¹) * (𝒢.cx * g⁻¹ * 𝒢.cx⁻¹)⁻¹⁻¹) := by group
  refine step hOk P hg hI.2 hχ' (hu w P₀ (fun hm => hw1 (mem_placesDividingNormProd_of_mem hm)) ov g hg h hI) ?_
  rw [e]
  refine hu w' _ hw' ov'' _ hg' _ ⟨conj_mem_inertia_smul₂ _ hkI, (Gal L).mul_mem ((Gal L).mul_mem ((Gal L).inv_mem hg') hk) ?_⟩
  rw [inv_inv]
  exact hg'

theorem clause3 (hOk : 𝒢.Ok) (P : ℕ → G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l)) {K : ℕ}
    (hP3 : ∀ a, (∀ n, a n ∈ Gal L) → ∀ᶠ n in (U : Filter ℕ),
      FramedDeformation.CrystallineBox.Small K ((P n (a n)).map ((↑) : Ol l → Ql l) - (𝒢.ρ a).val)) :
    ∀ a, (∀ n, a n ∈ Gal L) → ∀ᶠ n in (U : Filter ℕ),
      FramedDeformation.CrystallineBox.Small K ((appr 𝒢 P n (a n)).map ((↑) : Ol l → Ql l) - (R0 𝒢 a).val) := by
  intro a ha
  have hb : ∀ n, 𝒢.cx * (a n)⁻¹ * 𝒢.cx⁻¹ ∈ Gal L := fun n => complexConj_conj_mem_gal hOk.base.2.2.2 L ((Gal L).inv_mem (ha n))
  obtain ⟨E', -, hE'⟩ := hOk.seq.fin
  have eb : (𝒢.ρ fun n => 𝒢.cx * a n * 𝒢.cx⁻¹)⁻¹ = 𝒢.ρ fun n => 𝒢.cx * (a n)⁻¹ * 𝒢.cx⁻¹ := by
    rw [SequenceRepInverseIntegrality.r_inv hOk.seq.mul (isGaloisSequence_conj hOk ha)]
    congr 1
  have ht := hOk.chU a ha
  have hU : ‖(𝒢.χU a : Ql l)‖ ≤ 1 := le_of_tendsto ht.norm (Eventually.of_forall fun n => LocalGlobalTorsion.T.IwahoriTameCharacter₂.norm_coe_integer_le_one₂ _)
  have hε : (0 : ℝ) < ‖(l : Ql l)‖ ^ K :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) _
  filter_upwards [hP3 a ha, hP3 _ hb, ht (Metric.closedBall_mem_nhds _ hε)] with n h1 h2 h3
  have h3' : ‖characterValue 𝒢 (a n) - 𝒢.χU a‖ ≤ ‖(l : Ql l)‖ ^ K := by
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at h3
    exact h3
  have hp := fun m => (Units.val_pow_eq_pow_val (𝒢.χU a) m).symm ▸ (pow_close (norm_characterValue_le_one (a n)) hU m).trans h3'
  rw [R0_val, appr_map]
  unfold PointGaloisData.r₀
  rw [eb]
  exact small_blk
    (small_pair (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_characterValue_le_one _))
      (fun i j => (LocalLiftingRing.mem_coefficientRing_iff.1 (hE' a ha i j)).2) (hp _) h1)
    (small_pair (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_characterValue_le_one _))
      (fun i j => (LocalLiftingRing.mem_coefficientRing_iff.1 (hE' _ hb j i)).2) (hp _) (small_T h2))
end SmoothUnramifiedCharacter

theorem RIntOf_holds : LimitRepCharacterStatements.RIntOf := by
  intro hPr hRay _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 hOk
  refine ⟨fun n => SmoothUnramifiedCharacter.placesDividingNormProd l (F.PlacesWithAuxiliary n), fun K => ?_⟩
  obtain ⟨P, hP1, hP3⟩ := hOk.seq.int K
  obtain ⟨Mχ, hMχ, hχs⟩ := SmoothUnramifiedCharacter.chi_smooth hOk.chi.1 hOk.chi.2.1 K
  exact ⟨SmoothUnramifiedCharacter.appr 𝒢 P, hP1.mono fun n hn => ⟨SmoothUnramifiedCharacter.clause1 hOk P hn.1 hMχ hχs, SmoothUnramifiedCharacter.clauseU hOk P hn.2⟩,
    SmoothUnramifiedCharacter.clause3 hOk P hP3⟩
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace LimitRepSemisimplicity
open T LimitRepCharacterStatements

section Lin
open Matrix
section Lat
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α]

theorem le_or_top (P : α → Prop) (hinf : ∀ a b, P a → P b → P (a ⊓ b)) (hsup : ∀ a b, P a → P b → P (a ⊔ b))
    {A B : α} (hAB : IsCompl A B) (hA : P A) (hB : P B) (irA : ∀ X, P X → X ≤ A → X = ⊥ ∨ X = A)
    {W : α} (hW : P W) : W ≤ B ∨ W ⊔ B = ⊤ := by
  rcases irA _ (hinf _ _ (hsup _ _ hW hB) hA) inf_le_right with h | h
  · left
    have key : (B ⊔ A) ⊓ (W ⊔ B) = B ⊔ A ⊓ (W ⊔ B) := sup_inf_assoc_of_le A le_sup_right
    rw [inf_comm A, h, sup_bot_eq, sup_comm, hAB.sup_eq_top, top_inf_eq] at key
    exact le_sup_left.trans key.le
  · right
    apply eq_top_iff.mpr
    rw [← hAB.sup_eq_top]
    exact sup_le (h ▸ inf_le_left) le_sup_right

theorem exists_compl (P : α → Prop) (hinf : ∀ a b, P a → P b → P (a ⊓ b)) (hsup : ∀ a b, P a → P b → P (a ⊔ b))
    (hbot : P ⊥) (htop : P ⊤) {A B : α} (hAB : IsCompl A B) (hA : P A) (hB : P B)
    (irA : ∀ X, P X → X ≤ A → X = ⊥ ∨ X = A) (irB : ∀ X, P X → X ≤ B → X = ⊥ ∨ X = B)
    (W : α) (hW : P W) : ∃ W', P W' ∧ IsCompl W W' := by
  by_cases h1 : W ⊓ A = ⊥
  · rcases le_or_top P hinf hsup hAB.symm hB hA irB hW with h | h
    · have hW0 : W = ⊥ := by rw [← h1]; exact (inf_eq_left.mpr h).symm
      exact ⟨⊤, htop, hW0 ▸ isCompl_bot_top⟩
    · exact ⟨A, hA, ⟨disjoint_iff.mpr h1, codisjoint_iff.mpr h⟩⟩
  · have hAW : A ≤ W := by
      rcases irA _ (hinf _ _ hW hA) inf_le_right with h | h
      · exact absurd h h1
      · exact h ▸ inf_le_left
    by_cases h2 : W ⊓ B = ⊥
    · rcases le_or_top P hinf hsup hAB hA hB irA hW with h | h
      · exfalso; apply h1
        apply le_bot_iff.mp
        rw [← hAB.inf_eq_bot, inf_comm A]
        exact inf_le_inf_right _ h
      · exact ⟨B, hB, ⟨disjoint_iff.mpr h2, codisjoint_iff.mpr h⟩⟩
    · have hBW : B ≤ W := by
        rcases irB _ (hinf _ _ hW hB) inf_le_right with h | h
        · exact absurd h h2
        · exact h ▸ inf_le_left
      have hWt : W = ⊤ := by
        apply eq_top_iff.mpr; rw [← hAB.sup_eq_top]; exact sup_le hAW hBW
      exact ⟨⊥, hbot, hWt ▸ isCompl_top_bot⟩
end Lat

section Blk
variable {K : Type*} [Field K] {n : ℕ} {m : Type*} [Fintype m] (e : Fin n ⊕ Fin n ≃ m)

def twoBlockDiagonal (P Q : Matrix (Fin n) (Fin n) K) : Matrix m m K := reindex e e (fromBlocks P 0 0 Q)

theorem twoBlockDiagonal_mulVec_inl (P Q : Matrix (Fin n) (Fin n) K) (v : m → K) (i : Fin n) :
    (twoBlockDiagonal e P Q *ᵥ v) (e (Sum.inl i)) = (P *ᵥ fun j => v (e (Sum.inl j))) i := by
  simp only [twoBlockDiagonal, mulVec, dotProduct, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp e]
  simp [Fintype.sum_sum_type]

theorem twoBlockDiagonal_mulVec_inr (P Q : Matrix (Fin n) (Fin n) K) (v : m → K) (i : Fin n) :
    (twoBlockDiagonal e P Q *ᵥ v) (e (Sum.inr i)) = (Q *ᵥ fun j => v (e (Sum.inr j))) i := by
  simp only [twoBlockDiagonal, mulVec, dotProduct, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp e]
  simp [Fintype.sum_sum_type]


def firstBlockSubmodule : Submodule K (m → K) := LinearMap.ker (LinearMap.funLeft K K (fun i : Fin n => e (Sum.inr i)))
def secondBlockSubmodule : Submodule K (m → K) := LinearMap.ker (LinearMap.funLeft K K (fun i : Fin n => e (Sum.inl i)))

theorem mem_firstBlockSubmodule {v : m → K} : v ∈ firstBlockSubmodule e ↔ ∀ i, v (e (Sum.inr i)) = 0 := by
  simp [firstBlockSubmodule, funext_iff, LinearMap.funLeft_apply]

theorem mem_secondBlockSubmodule {v : m → K} : v ∈ secondBlockSubmodule e ↔ ∀ i, v (e (Sum.inl i)) = 0 := by
  simp [secondBlockSubmodule, funext_iff, LinearMap.funLeft_apply]

theorem compl_AB : IsCompl (firstBlockSubmodule (K := K) e) (secondBlockSubmodule e) := by
  refine ⟨Submodule.disjoint_def.mpr fun v hA hB => ?_, codisjoint_iff.mpr (eq_top_iff.mpr fun v _ => ?_)⟩
  · rw [mem_firstBlockSubmodule] at hA; rw [mem_secondBlockSubmodule] at hB
    funext j; obtain ⟨s, rfl⟩ := e.surjective j
    cases s with
    | inl i => exact hB i
    | inr i => exact hA i
  · let vA : m → K := fun j => Sum.elim (fun _ => v j) (fun _ => 0) (e.symm j)
    refine Submodule.mem_sup.mpr ⟨vA, ?_, v - vA, ?_, add_sub_cancel vA v⟩
    · rw [mem_firstBlockSubmodule]; intro i; simp [vA]
    · rw [mem_secondBlockSubmodule]; intro i; simp [vA]

def eSwap : Fin n ⊕ Fin n ≃ m := (Equiv.sumComm _ _).trans e

theorem secondBlockSubmodule_eq : secondBlockSubmodule (K := K) e = firstBlockSubmodule (eSwap e) := by
  ext v; simp [mem_firstBlockSubmodule, mem_secondBlockSubmodule, eSwap]

theorem twoBlockDiagonal_swap (P Q : Matrix (Fin n) (Fin n) K) : twoBlockDiagonal e P Q = twoBlockDiagonal (eSwap e) Q P := by
  ext a b
  simp only [twoBlockDiagonal, reindex_apply, submatrix_apply, eSwap, Equiv.symm_trans_apply, Equiv.sumComm_symm, Equiv.sumComm_apply]
  generalize e.symm a = s; generalize e.symm b = t
  cases s <;> cases t <;> simp

section Irr
variable {ι : Type*} (f g : ι → Matrix (Fin n) (Fin n) K)

theorem irr_A (hf : Submodule.span K (Set.range f) = ⊤) (X : Submodule K (m → K))
    (hX : ∀ i, ∀ v ∈ X, twoBlockDiagonal e (f i) (g i) *ᵥ v ∈ X) (hXA : X ≤ firstBlockSubmodule e) : X = ⊥ ∨ X = firstBlockSubmodule e := by
  by_cases h0 : X = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hvA := (mem_firstBlockSubmodule e).mp (hXA hv)
  obtain ⟨k, hk⟩ : ∃ k, v (e (Sum.inl k)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv0; funext j; obtain ⟨s, rfl⟩ := e.surjective j
    cases s with
    | inl i => exact hcon i
    | inr i => exact hvA i
  set x : Fin n → K := fun j => v (e (Sum.inl j)) with hx
  let Φ : Matrix (Fin n) (Fin n) K →ₗ[K] (m → K) :=
    { toFun := fun P j => Sum.elim (P *ᵥ x) 0 (e.symm j)
      map_add' := fun P Q => by
        funext j; simp only [Pi.add_apply]; generalize e.symm j = s
        cases s <;> simp [Matrix.add_mulVec]
      map_smul' := fun c P => by
        funext j; simp only [Pi.smul_apply, RingHom.id_apply]; generalize e.symm j = s
        cases s <;> simp [Matrix.smul_mulVec] }
  have hΦ : ∀ P, Φ P = fun j => Sum.elim (P *ᵥ x) 0 (e.symm j) := fun _ => rfl
  have hz : (fun j => v (e (Sum.inr j))) = 0 := funext hvA
  have hfi : ∀ i, Φ (f i) = twoBlockDiagonal e (f i) (g i) *ᵥ v := by
    intro i; funext j; obtain ⟨s, rfl⟩ := e.surjective j
    cases s with
    | inl a => rw [hΦ, twoBlockDiagonal_mulVec_inl]; simp [hx]
    | inr a => rw [hΦ, twoBlockDiagonal_mulVec_inr, hz]; simp
  have hT : Submodule.span K (Set.range f) ≤ X.comap Φ := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    show Φ (f i) ∈ X
    rw [hfi]; exact hX i v hv
  rw [hf] at hT
  refine le_antisymm hXA fun w hw => ?_
  have hwA := (mem_firstBlockSubmodule e).mp hw
  let P : Matrix (Fin n) (Fin n) K := fun a b => if b = k then w (e (Sum.inl a)) / x k else 0
  have hP : P *ᵥ x = fun a => w (e (Sum.inl a)) := by
    funext a
    simp only [P, mulVec, dotProduct, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact div_mul_cancel₀ _ hk
  have hPw : Φ P = w := by
    funext j; obtain ⟨s, rfl⟩ := e.surjective j
    cases s with
    | inl a => rw [hΦ, hP]; simp
    | inr a => rw [hΦ]; simp [hwA a]
  rw [← hPw]
  exact hT (Submodule.mem_top)

theorem irr_B (hg : Submodule.span K (Set.range g) = ⊤) (X : Submodule K (m → K))
    (hX : ∀ i, ∀ v ∈ X, twoBlockDiagonal e (f i) (g i) *ᵥ v ∈ X) (hXB : X ≤ secondBlockSubmodule e) : X = ⊥ ∨ X = secondBlockSubmodule e := by
  rw [secondBlockSubmodule_eq] at hXB ⊢
  refine irr_A (eSwap e) g f hg X (fun i v hv => ?_) hXB
  rw [← twoBlockDiagonal_swap]; exact hX i v hv

theorem exists_stable_isCompl_twoBlockDiagonal (hf : Submodule.span K (Set.range f) = ⊤) (hg : Submodule.span K (Set.range g) = ⊤)
    (V : Submodule K (m → K)) (hV : ∀ i, ∀ v ∈ V, twoBlockDiagonal e (f i) (g i) *ᵥ v ∈ V) :
    ∃ V' : Submodule K (m → K), (∀ i, ∀ v ∈ V', twoBlockDiagonal e (f i) (g i) *ᵥ v ∈ V') ∧ IsCompl V V' := by
  let Pr : Submodule K (m → K) → Prop := fun W => ∀ i, ∀ v ∈ W, twoBlockDiagonal e (f i) (g i) *ᵥ v ∈ W
  have hinf : ∀ a b, Pr a → Pr b → Pr (a ⊓ b) := fun a b ha hb i v hv =>
    ⟨ha i v hv.1, hb i v hv.2⟩
  have hsup : ∀ a b, Pr a → Pr b → Pr (a ⊔ b) := by
    intro a b ha hb i v hv
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    rw [Matrix.mulVec_add]; exact Submodule.add_mem_sup (ha i y hy) (hb i z hz)
  have hbot : Pr ⊥ := by
    intro i v hv; rw [Submodule.mem_bot] at hv ⊢; subst hv; exact Matrix.mulVec_zero _
  have htop : Pr ⊤ := fun _ _ _ => Submodule.mem_top
  have hA : Pr (firstBlockSubmodule e) := by
    intro i v hv; rw [mem_firstBlockSubmodule] at hv ⊢; intro a
    rw [twoBlockDiagonal_mulVec_inr, show (fun j => v (e (Sum.inr j))) = 0 from funext hv, Matrix.mulVec_zero]; rfl
  have hB : Pr (secondBlockSubmodule e) := by
    intro i v hv; rw [mem_secondBlockSubmodule] at hv ⊢; intro a
    rw [twoBlockDiagonal_mulVec_inl, show (fun j => v (e (Sum.inl j))) = 0 from funext hv, Matrix.mulVec_zero]; rfl
  exact exists_compl Pr hinf hsup hbot htop (compl_AB e) hA hB (fun X hX hXA => irr_A e f g hf X hX hXA)
    (fun X hX hXB => irr_B e f g hg X hX hXB) V hV
end Irr
end Blk
end Lin


theorem complexConj_inv_conj_mem_gal {k : Fld} [NumberField k] [IsCMField k] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {g : G}
    (hg : g ∈ Gal k) : c⁻¹ * g * c ∈ Gal k := by
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (AutomorphicRepresentationsGL.La.complexConjugation_sq hc)
  rw [hci]
  simp only [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro y hy
  have cm : c y ∈ k := by rw [← AutomorphicRepresentationsGL.La.cc_eq hc ⟨y, hy⟩]; exact SetLike.coe_mem _
  have cc : c (c y) = y := by
    have := DFunLike.congr_fun (AutomorphicRepresentationsGL.La.complexConjugation_sq hc) y; simpa using this
  simp only [AlgEquiv.mul_apply]
  rw [hg _ cm, cc]

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}

theorem rho_one (𝒢 : PointGaloisData Z) (h : 𝒢.Ok) : 𝒢.ρ 1 = 1 := by
  have h1 : IsGaloisSequence L (1 : ℕ → G) := fun n => Subgroup.one_mem _
  have := h.seq.mul 1 1 h1 h1
  rw [mul_one] at this
  exact mul_eq_left.mp this.symm

theorem rho_inv (𝒢 : PointGaloisData Z) (h : 𝒢.Ok) {b : ℕ → G} (hb : IsGaloisSequence L b) : (𝒢.ρ fun n => (b n)⁻¹)⁻¹ = 𝒢.ρ b := by
  have hbi : IsGaloisSequence L (fun n => (b n)⁻¹) := fun n => Subgroup.inv_mem _ (hb n)
  have hm := h.seq.mul b (fun n => (b n)⁻¹) hb hbi
  have hb1 : (b * fun n => (b n)⁻¹) = 1 := funext fun n => by simp
  rw [hb1, rho_one 𝒢 h] at hm
  rw [eq_inv_of_mul_eq_one_right hm.symm, inv_inv]

theorem r0_det (𝒢 : PointGaloisData Z) (γ : ℕ → G) : (𝒢.r₀ γ).det ≠ 0 := by
  simp only [PointGaloisData.r₀, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (Matrix.isUnits_det_units _).ne_zero)
    (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (Matrix.isUnits_det_units _).ne_zero)

theorem R0_val (𝒢 : PointGaloisData Z) (γ : ℕ → G) : (R0 𝒢 γ).val = 𝒢.r₀ γ := by
  rw [R0, dif_pos (r0_det 𝒢 γ)]; rfl

theorem isSemisimpleOnSequences_point (𝒢 : PointGaloisData Z) (h : 𝒢.Ok) : IsSemisimpleOnSequences L (R0 𝒢) := by
  intro V hV
  let f : {γ : ℕ → G // IsGaloisSequence L γ} → Matrix (Fin Rank.r) (Fin Rank.r) (Ql l) := fun a =>
    ((𝒢.χU a.1 ^ Rank.r : (Ql l)ˣ) : Ql l) • (𝒢.ρ a.1).val
  let g : {γ : ℕ → G // IsGaloisSequence L γ} → Matrix (Fin Rank.r) (Fin Rank.r) (Ql l) := fun a =>
    ((𝒢.χU a.1 ^ (Rank.r - 1) : (Ql l)ˣ) : Ql l) • ((𝒢.ρ fun n => 𝒢.cx * a.1 n * 𝒢.cx⁻¹)⁻¹).val.transpose
  have hM : ∀ a : {γ : ℕ → G // IsGaloisSequence L γ}, (R0 𝒢 a.1).val = twoBlockDiagonal finSumFinEquiv (f a) (g a) := fun a => by
    rw [R0_val]; rfl
  have hf : Submodule.span (Ql l) (Set.range f) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← h.irr, Submodule.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    have e1 : (𝒢.ρ γ).val = (((𝒢.χU γ ^ Rank.r : (Ql l)ˣ)⁻¹ : (Ql l)ˣ) : Ql l) • f ⟨γ, hγ⟩ := by
      simp only [f, smul_smul, Units.inv_mul, one_smul]
    show (𝒢.ρ γ).val ∈ _
    rw [e1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨γ, hγ⟩, rfl⟩)
  have hc : AutomorphicRepresentationsGL.IsCx 𝒢.cx := h.base.2.2.2
  have hg : Submodule.span (Ql l) (Set.range g) = ⊤ := by
    apply eq_top_iff.mpr
    have key : Submodule.map (Matrix.transposeLinearEquiv (Fin Rank.r) (Fin Rank.r) (Ql l) (Ql l)).toLinearMap ⊤ = ⊤ := by
      rw [Submodule.map_top]; exact LinearEquiv.range _
    rw [← key, ← h.irr, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    let a : {γ : ℕ → G // IsGaloisSequence L γ} := ⟨fun n => 𝒢.cx⁻¹ * (γ n)⁻¹ * 𝒢.cx, fun n => complexConj_inv_conj_mem_gal hc (Subgroup.inv_mem _ (hγ n))⟩
    have hfun : (fun n => 𝒢.cx * a.1 n * 𝒢.cx⁻¹) = fun n => (γ n)⁻¹ := funext fun n => by simp [a, mul_assoc]
    have e1 : (𝒢.ρ γ).val.transpose = (((𝒢.χU a.1 ^ (Rank.r - 1) : (Ql l)ˣ)⁻¹ : (Ql l)ˣ) : Ql l) • g a := by
      simp only [g, smul_smul, Units.inv_mul, one_smul]
      rw [hfun, rho_inv 𝒢 h hγ]
    show (𝒢.ρ γ).val.transpose ∈ _
    rw [e1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨V', h1, h2⟩ := exists_stable_isCompl_twoBlockDiagonal finSumFinEquiv f g hf hg V (fun a v hv => by rw [← hM]; exact hV a.1 a.2 v hv)
  exact ⟨V', fun a ha v hv => by rw [hM ⟨a, ha⟩]; exact h1 _ v hv, h2⟩
end

end LimitRepSemisimplicity

theorem limitRep_semisimple_holds : LimitRepCharacterStatements.SemisimpleOnSequencesStatement := by
  intro _ l _ E L _ _ q U _ _ F Z _ _ _ 𝒢 h𝒢
  exact LimitRepSemisimplicity.isSemisimpleOnSequences_point 𝒢 h𝒢

end Classicality
end
end
section

namespace Classicality
namespace UnitTorsionInputs
theorem uLim : T.GaloisUltralimitExists := uLim_holds WeightedShifting.taylorZ_holds locFin_holds uLimInt_holds uLimLoc_holds
theorem pointFactorsThroughUltrafilter_holds : BoundaryPointStatements.PointFactorsThroughUltrafilter := CentralScalarLimit.pointFactorsThroughUltrafilter_of twLaw_holds (monoEx_holds monoA_holds)
theorem a2LimOf (hM : T.CuspFormRepAtSphericalPlace) (hD : EichlerShimuraIwahori.RDw) : T.A2LimOf :=
  a2LimOf_holds hM uLim hD a2Emb_holds uZeroEqOneAtPoint_holds (a2PtsOf'_holds ApZ_holds placesOverPrimeInLevel_holds (ApVal_holds ApZ_holds))
    (limitRepresentationOfRayClass_holds (PointReducibility.limitRepFrobeniusTraces_holds pointFactorsThroughUltrafilter_holds) PointReducibility.comparisonCharacterOfRayClass_holds RIntOf_holds limitRep_semisimple_holds)
theorem a2Lim (hM : T.CuspFormRepAtSphericalPlace) (hD : EichlerShimuraIwahori.RDw) (hU : T.UCusp) (hL : ∀ (p : ℕ) [Fact p.Prime], T.LocPer p ∧ PhiModuleTheory.T.ConjugatesConvergeOfTraces p) : T.LimitPointsOfSidonDirection :=
  a2LimOf hM hD curve hU galU hL sidonMultisetUnique_holds seqLim_holds refinedPointConjStable_holds prinEx_holds rayF
end UnitTorsionInputs
end Classicality
end
