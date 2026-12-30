import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionToGalois
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

open AutomorphyLiftingStatement (Ql)

noncomputable section
namespace FramedDeformation
namespace ElementarySymmetricUltrametric

theorem esymm_eq {K : Type} [Field K] [IsAlgClosed K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (i : ℕ) (hi : i ≤ m) :
    (Classicality.eig A).esymm i = (-1) ^ i * A.charpoly.coeff (m - i) := by
  have hc := Polynomial.coeff_eq_esymm_roots_of_card (p := A.charpoly) IsAlgClosed.card_roots_eq_natDegree
    (k := m - i) (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
  rw [hc, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, (Matrix.charpoly_monic A).leadingCoeff, one_mul,
    show m - (m - i) = i by omega, Classicality.eig, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
theorem norm_pow_mul_sub_pow_mul_le {l : ℕ} [Fact l.Prime] (N : ℕ) (a : ℕ) (c χ o y : Ql l) (ε : ℝ) (hc : (N : Ql l) = c)
    (ho : ‖o - y‖ ≤ ε) (h1 : dist (c ^ a * y) (χ ^ a * y) < ε) : ‖(N : Ql l) ^ a * o - χ ^ a * y‖ ≤ ε := by
  have e1 : (N : Ql l) ^ a * o - χ ^ a * y = (N : Ql l) ^ a * (o - y) + (c ^ a * y - χ ^ a * y) := by rw [← hc]; ring
  rw [e1]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one _ N))).trans ho
  · rw [← dist_eq_norm]; exact h1.le
end ElementarySymmetricUltrametric
end FramedDeformation
end
end
section

open ChangeOfWeight Filter MvPolynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace BoundaryAnnihilationPlaces
open Classicality

section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]

theorem killsAllFiniteCohomology_ev (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (j : ℕ) (b : ∀ n, R n)
    (h : ∀ a : FiniteCoefficientModule A P.Δ, ∀ᶠ n in (U : Filter ℕ), (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A a.X) = ⊥ →
      ∀ x : ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j, (C (b n) : MvPolynomial σ (R n)) • x = 0) :
    KillsAllFiniteCohomology 𝒳 P 𝒜 ℬ j b := by
  intro M hM i
  obtain ⟨k, hk⟩ := hM i
  filter_upwards [𝒳.lim.eventually (eventually_ge_atTop k), h (M.q i)] with n hn hn2
  refine hn2 ?_
  rw [eq_bot_iff]
  intro v hv
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro x hx w _
    obtain ⟨w', hw'⟩ := Submodule.Quotient.mk_surjective (M.F i) w
    have h0 : x • (Submodule.Quotient.mk w' : M.X ⧸ M.F i) = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hk x (Ideal.pow_le_pow_right hn hx) w'
    rw [Submodule.mem_bot, ← hw']
    exact h0
  · intro x y hx hy
    rw [Submodule.mem_bot] at hx hy ⊢
    rw [hx, hy, add_zero]
end

open NumberField
open scoped Classical
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  (F : UnitaryHeckeFrame l E L q U)

theorem subset_levelPlaces (n : ℕ) : F.S ⊆ F.PlacesWithAuxiliary n := by
  intro w hw
  simp only [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces, Finset.mem_union]
  exact Or.inl (Or.inl hw)

theorem place_mem_levelPlaces (n : ℕ) (i : Fin q) : F.Λ.w n i ∈ F.PlacesWithAuxiliary n := by
  simp only [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨i, rfl⟩)

theorem cP_w_mem_Sn (n : ℕ) (i : Fin q) : cP (F.Λ.w n i) ∈ F.PlacesWithAuxiliary n := by
  simp only [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨i, rfl⟩

theorem doubledPlace_mem_levelPlaces (hd : IsDbl F.Λ F.Λ₂) (n : ℕ) (a : Fin (q + q)) : F.Λ₂.w n a ∈ F.PlacesWithAuxiliary n := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a
  · obtain ⟨h, -⟩ := hd.fst n i
    rw [← h]; exact place_mem_levelPlaces F n i
  · obtain ⟨h, -⟩ := hd.snd n i
    rw [← h]; exact cP_w_mem_Sn F n i
end
end BoundaryAnnihilationPlaces
end FramedDeformation
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace BoundaryAnnihilation₂
open Classicality Classicality.BoundaryPointStatements

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] (F : UnitaryHeckeFrame l E L q U)

theorem l_mem (hF : F.Ok) : ((l : ℕ) : OE E) ∈ F.I := by
  have h := (IsDiscreteValuationRing.irreducible_iff_uniformizer F.ϖ).mp hF.coefficientConditions.irr
  rw [UnitaryHeckeFrame.I, ← h]
  exact hF.coefficientConditions.pm

theorem exists_ix2_eq (hF : F.Ok) (n : ℕ) (x : WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) : ∃ i, F.ix₂ n i = (x.1.1, x.2.1.val, x.2.2) := by
  refine hF.all₂ n x.1.1 x.2.1.val x.2.2 (fun h => x.1.2.1 (BoundaryAnnihilationPlaces.subset_levelPlaces F n h)) x.1.2.2 (fun a h => ?_)
    (Nat.lt_succ_iff.mp x.2.1.isLt)
  exact x.1.2.1 (h ▸ BoundaryAnnihilationPlaces.doubledPlace_mem_levelPlaces F hF.dbl n a)

def eIx (hF : F.Ok) (n : ℕ) (x : WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) : F.𝒬₂.I n := Classical.choose (exists_ix2_eq F hF n x)

theorem eIx_isE (hF : F.Ok) : IsIndexCompatible F (eIx F hF) := fun n x => Classical.choose_spec (exists_ix2_eq F hF n x)
end

theorem bdKill (hA : T.BdAnn) : BdKill := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢
  obtain ⟨N, hN⟩ := hA Rank.r (q + q) (dB (L := L))
  refine ⟨N, eIx F hF, eIx_isE F hF, fun t ht j => ?_⟩
  have hN' := hN L Rank.r l (q + q) 1 U F.Λ₂ F.𝒬₂ F.J F.S F.ix₂ (OE E) (OE E) (F.Lc.dbl.G Rank.r) (IxG F.Lc.V Rank.r)
    F.I (fun _ => F.ϖ) Z.c₂ Z.Pk₂ F.PG F.Gl.jG (by have := hF.two; omega) hF.generalLinearData hF.lev.good hF.generalLinearAtP₂
    (fun _ => Ideal.subset_span rfl) (l_mem F hF) rfl rfl le_rfl E F.PlacesWithAuxiliary (eIx F hF) hF.fd (eIx_isE F hF)
    (fun n => ⟨BoundaryAnnihilationPlaces.subset_levelPlaces F n, BoundaryAnnihilationPlaces.doubledPlace_mem_levelPlaces F hF.dbl n⟩)
  have hI : Z.Pk₂.𝒟.I = F.I := Z.Pk₂.hD.I.trans (Z.Pk₂.hE.I.trans Z.Pk₂.hC.I)
  have hk : Z.Pk₂.𝒟.κ = F.Λ₂.κ := Z.Pk₂.hD.κ.trans (Z.Pk₂.hE.κ.trans Z.Pk₂.hC.κ)
  apply BoundaryAnnihilationPlaces.killsAllFiniteCohomology_ev
  intro a
  obtain ⟨k₀, mm₀, hka⟩ := hN' a
  filter_upwards [ht k₀ mm₀] with n hn hκ x
  obtain ⟨k, hk0, mm, hmm, hmm1, Ac, hAc, hann⟩ := hn
  rw [hI, hk] at hκ
  exact hka n hκ k hk0 mm hmm hmm1 Ac hAc (t n) hann j x
end BoundaryAnnihilation₂
end FramedDeformation
end
end
section

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace Classicality
theorem boundary_annihilated_of_annihilators (hA : T.BdAnn) : BoundaryPointStatements.BdKill := FramedDeformation.BoundaryAnnihilation₂.bdKill hA
end Classicality

end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace BoundaryPointStatements₂
open Classicality Classicality.BoundaryPointStatements
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}
def tE (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n) (n : ℕ) (t : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E)) :
    F.𝒬₂.WeylInvariantLevelRing F.I n :=
  F.𝒬₂.tW F.I n (MvPolynomial.eval₂
    (MvPolynomial.C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) (OE E)))) (fun x => MvPolynomial.X (e n x)) t)
def yP (Z : TwistedFamilyData F) (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n)
    (b : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E)) : Ql l :=
  Z.ζ (cR _ fun n => tE e n (b n))
theorem annihilatorElement_eq_card_mul_pow (N : ℕ) (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n) (t : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E))
    (n : ℕ) : cB F N e t n = (Fintype.card (NormFunctor.WQ (q + q) Rank.r) : F.𝒬₂.WeylInvariantLevelRing F.I n) * tE e n (t n) ^ N := rfl
def red (E : Cf l) {K K' : ℕ} (h : K' ≤ K) : FramedDeformation.Trc E K →+* FramedDeformation.Trc E K' :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h))
def ApproximatesPoint (Kn : ℕ → ℕ) (x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E (Kn n))
    (y : (∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E)) → Ql l) : Prop :=
  (∀ n o, x n (MvPolynomial.C o) = NormFunctor.mkT E (Kn n) (NormFunctor.incO le_rfl o)) ∧
  ∀ b K, ∀ᶠ n in (U : Filter ℕ), ∃ o : OE E, ‖(o : Ql l) - y b‖ ≤ ‖(l : Ql l)‖ ^ K ∧ x n (b n) = NormFunctor.mkT E (Kn n) o
def GoodPrimeCondition (j₀ : ℤ) (cg : ℕ) (Kn : ℕ → ℕ) (x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E (Kn n)) : Prop :=
  ∀ᶠ n in (U : Filter ℕ), ∀ bad : Finset ℕ, ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ MiddleDegreeVanishing.SplitsCompletelyIn L ℓ ∧ ∀ j : ℤ, j₀ - Rank.r ≤ j → j ≤ j₀ + 2 * Rank.r + 1 →
    ∃ g : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E), g.map (WeightedShifting.integersInclusion E) = WeightedShifting.siegelSatake l Rank.r (F.PlacesWithAuxiliary n) j (WeightedShifting.gen l (2 * Rank.r) (F.PlacesWithAuxiliary n) ℓ) ∧
      ∃ o : OE E, Ideal.Quotient.mk _ o = x n g ∧ ‖(l : Ql l)‖ ^ cg ≤ ‖(o : Ql l)‖
end
end BoundaryPointStatements₂
end FramedDeformation
namespace FramedDeformation
namespace BoundaryPointStatements₂
open Classicality Classicality.BoundaryPointStatements
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}
def BoundaryPointHeckeCondition (𝒢 : PointGaloisData Z) (Kn : ℕ → ℕ) (x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E (Kn n)) : Prop :=
  ∀ (w : ℕ → Pl L) (hw : ∀ n, w n ∈ WeightedShifting.ComparisonPlaces₃ l 𝒢.c 𝒢.E₀ (F.PlacesWithAuxiliary n)) (P : ℕ → Ideal CharactersWithLocalConditions.Zb) (φ : ℕ → G),
    (∀ n, TameTaylorWilesSystems.Ov (w n) (P n) ∧ CharactersWithLocalConditions.IsFrob L (P n) (φ n)) →
    ∀ (i : Fin (Rank.r + 1)), 0 < (i : ℕ) → ∀ K : ℕ, ∀ᶠ n in (U : Filter ℕ), ∃ o : OE E,
      Ideal.Quotient.mk _ o = x n (MvPolynomial.X (⟨w n, (hw n).1, (hw n).2.1⟩, i, true)) ∧
      ‖((Ideal.absNorm (w n).asIdeal : ℕ) : Ql l) ^ ((i : ℕ) * ((i : ℕ) - 1) / 2) * (o : Ql l) -
        (-1) ^ (i : ℕ) * ((𝒢.ρ fun n => (φ n)⁻¹).val).charpoly.coeff (Rank.r - i)‖ ≤ ‖(l : Ql l)‖ ^ K
def FaceAnnihilationData (Kn Kn' : ℕ → ℕ) (h : ∀ n, Kn' n ≤ Kn n)
    (x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E (Kn n)) : Prop :=
  ∃ (k : ℕ → ℕ) (mm : ℕ → Pl L → ℕ) (A : ∀ n, (WeightedShifting.hyperspecialAwayLevel l Rank.r (F.PlacesWithAuxiliary n)).Act (WeightedShifting.HeckeRingGLAwayS l Rank.r (F.PlacesWithAuxiliary n))),
    Tendsto k (U : Filter ℕ) atTop ∧ (∀ n, ∀ w ∈ UnitaryTraceFormula.ovP L l, k n * Module.finrank ℚ L ≤ mm n w) ∧
    (∀ n, ∀ v ∉ UnitaryTraceFormula.ovP L l, mm n (cP v) = mm n v) ∧ (∀ n, WeightedShifting.IsSphG l (A n)) ∧
    ∀ᶠ n in (U : Filter ℕ), ∃ σ : Finset ℕ, σ.Nonempty ∧ (∀ j ∈ σ, 0 < j ∧ j < Rank.r) ∧ ∃ q' ≤ dB (L := L),
      WeightedShifting.KillsContractedIdeal (m := Rank.r) (S := F.PlacesWithAuxiliary n) ((red E (h n)).comp (x n))
        (Module.annihilator (WeightedShifting.HeckeRingGLAwayS l Rank.r (F.PlacesWithAuxiliary n)) (WeightedShifting.HeckeCohomologyGL l (A n) (WeightedShifting.cong Rank.r (F.PlacesWithAuxiliary n) (mm n) ⊓ AutomorphicCohomology.standardParabolic L Rank.r σ) (k n) q'))
end
end BoundaryPointStatements₂
namespace BoundaryPointStatements₂
open Classicality Classicality.BoundaryPointStatements
def InternalPointsExist : Prop := Classicality.T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n, IsIndexCompatible F e →
  ∃ (j₀ : ℤ) (cg : ℕ), ∀ K : ℕ, ∃ x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E K,
    ApproximatesPoint (U := U) (fun _ => K) x (yP Z e) ∧ GoodPrimeCondition (U := U) j₀ cg (fun _ => K) x
def HkC : Prop := Classicality.T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n, IsIndexCompatible F e →
  ∀ (Kn : ℕ → ℕ) x, Tendsto Kn (U : Filter ℕ) atTop → ApproximatesPoint (U := U) Kn x (yP Z e) → BoundaryPointHeckeCondition 𝒢 Kn x
def FaceAnnihilationByCompactness : Prop := Classicality.T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (N : ℕ) (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n), IsIndexCompatible F e →
  (∀ t, DeepAnn F t → Z.ζ (cR _ (cB F N e t)) = 0) →
  ∀ (Kn : ℕ → ℕ) x, Tendsto Kn (U : Filter ℕ) atTop → ApproximatesPoint (U := U) Kn x (yP Z e) →
    ∃ (Kn' : ℕ → ℕ) (h : ∀ n, Kn' n ≤ Kn n), Tendsto Kn' (U : Filter ℕ) atTop ∧ FaceAnnihilationData (U := U) Kn Kn' h x
def SqS : Prop := Classicality.T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 =>
  ∀ n, (∀ w ∈ F.PlacesWithAuxiliary n, cP w ≠ w ∧ cP w ∈ F.PlacesWithAuxiliary n) ∧ UnitaryTraceFormula.ovP L l ⊆ F.PlacesWithAuxiliary n
def DepthConstantLarge : Prop := Classicality.T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => WeightedShifting.IsLargePrimeExponent L l 𝒢.c ((2 * Rank.r) ^ 2)
def RepresentationIsInternal : Prop := Classicality.T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 =>
  ∀ K : ℕ, ∃ (ρn : ℕ → G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l)) (M : ℕ → Fld), (∀ n, FiniteDimensional ℚ (M n)) ∧
    (∀ᶠ n in (U : Filter ℕ), ∀ g ∈ Gal L, ∀ g' ∈ Gal L, g⁻¹ * g' ∈ Gal (M n) →
      ∀ i i', ‖(((ρn n g i i' : Ol l) : Ql l) - ((ρn n g' i i' : Ol l) : Ql l))‖ ≤ ‖(l : Ql l)‖ ^ K) ∧
    ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal L) → ∀ᶠ n in (U : Filter ℕ), ∀ i i',
      ‖((ρn n (γ n) i i' : Ol l) : Ql l) - (𝒢.ρ γ).val i i'‖ ≤ ‖(l : Ql l)‖ ^ K
def Diag : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (F : UnitaryHeckeFrame l E L q U) (y : (∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E)) → Ql l) (j₀ : ℤ) (cg : ℕ),
  (U : Filter ℕ) ≤ cofinite → (∀ K : ℕ, ∃ x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E K,
    ApproximatesPoint (U := U) (fun _ => K) x y ∧ GoodPrimeCondition (U := U) j₀ cg (fun _ => K) x) →
  ∃ (Kn : ℕ → ℕ) (x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E (Kn n)),
    Tendsto Kn (U : Filter ℕ) atTop ∧ ApproximatesPoint (U := U) Kn x y ∧ GoodPrimeCondition (U := U) j₀ cg Kn x
end BoundaryPointStatements₂
end FramedDeformation
namespace FramedDeformation
namespace BoundaryPointStatements₂
open Classicality Classicality.BoundaryPointStatements
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}
theorem red_mk {K K' : ℕ} (h : K' ≤ K) (o : OE E) : red E h (NormFunctor.mkT E K o) = NormFunctor.mkT E K' o := rfl
theorem approximatesPoint_reduction {Kn Kn' : ℕ → ℕ} (h : ∀ n, Kn' n ≤ Kn n) {x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E (Kn n)}
    {y : (∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E)) → Ql l} (hx : ApproximatesPoint (U := U) Kn x y) :
    ApproximatesPoint (U := U) Kn' (fun n => (red E (h n)).comp (x n)) y := by
  refine ⟨fun n o => ?_, fun b K => (hx.2 b K).mono fun n ⟨o, ho, he⟩ => ⟨o, ho, ?_⟩⟩
  · simp only [RingHom.comp_apply, hx.1 n o, red_mk]
  · simp only [RingHom.comp_apply, he, red_mk]
theorem ell_red {Kn Kn' : ℕ → ℕ} (h : ∀ n, Kn' n ≤ Kn n) {x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E (Kn n)}
    {j₀ : ℤ} {cg : ℕ} (hx : GoodPrimeCondition (U := U) j₀ cg Kn x) : GoodPrimeCondition (U := U) j₀ cg Kn' (fun n => (red E (h n)).comp (x n)) := by
  refine hx.mono fun n hn bad => ?_
  obtain ⟨ℓ, h1, h2, h3, h4⟩ := hn bad
  refine ⟨ℓ, h1, h2, h3, fun j hj hj' => ?_⟩
  obtain ⟨g, hg, o, ho, hn⟩ := h4 j hj hj'
  exact ⟨g, hg, o, by rw [RingHom.comp_apply, ← ho]; rfl, hn⟩
end
theorem bdPt_of (hA : InternalPointsExist) (hH : HkC) (hK : FaceAnnihilationByCompactness) (hS : SqS) (hB : DepthConstantLarge) (hI : RepresentationIsInternal) (hD : Diag) (hP : WeightedShifting.SymmetricBoundaryPoint) :
    BdPt := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hBd 𝒢 h𝒢 N e he
  by_contra hc
  push Not at hc
  obtain ⟨j₀, cg, hx⟩ := hA l E L q U F Z hF hZ hBd 𝒢 h𝒢 e he
  obtain ⟨Kn, x, hKn, hax, hell⟩ := hD l E L q U F (yP Z e) j₀ cg hF.cof hx
  obtain ⟨Kn', hle, hKn', k, mm, A, hk, hmm, hsy, hA', hkill⟩ := hK l E L q U F Z hF hZ hBd 𝒢 h𝒢 N e he hc Kn x hKn hax
  have hax' := approximatesPoint_reduction hle hax
  have hell' := ell_red hle hell
  have hhk := hH l E L q U F Z hF hZ hBd 𝒢 h𝒢 e he Kn' _ hKn' hax'
  have hSS := hS l E L q U F Z hF hZ hBd 𝒢 h𝒢
  exact hP Rank.r (dB (L := L)) L l 𝒢.ι 𝒢.E₀ 𝒢.c cg j₀ F.PlacesWithAuxiliary U E E le_rfl Kn' k mm A _ (fun γ => (𝒢.ρ γ).val)
    (by have := hF.two; omega) h𝒢.base.1 (hB l E L q U F Z hF hZ hBd 𝒢 h𝒢) hF.fd h𝒢.base.2.1
    (fun n => (hSS n).1) (fun n => (hSS n).2) hmm hsy hA' hF.cof hKn' hk hax'.1 hkill hell'
    (fun γ γ' hγ hγ' => by rw [h𝒢.seq.mul γ γ' hγ hγ', Units.val_mul]) h𝒢.irr
    (hI l E L q U F Z hF hZ hBd 𝒢 h𝒢) hhk
end BoundaryPointStatements₂
end FramedDeformation
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation
namespace DiagonalPrecisionReduction
open Classicality FramedDeformation.BoundaryPointStatements₂
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
theorem red_id (K : ℕ) : red E (le_refl K) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext; ext o; rfl
theorem red_red {a b c : ℕ} (h1 : b ≤ a) (h2 : c ≤ b) : (red E h2).comp (red E h1) = red E (h2.trans h1) := by
  apply Ideal.Quotient.ringHom_ext; ext o; rfl
theorem norm_l_le : ‖(l : Ql l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
theorem mk_eq {K K' : ℕ} (hK : K ≤ K') {o o' : OE E} {a : Ql l} (h : ‖(o : Ql l) - a‖ ≤ ‖(l : Ql l)‖ ^ K')
    (h' : ‖(o' : Ql l) - a‖ ≤ ‖(l : Ql l)‖ ^ K) : NormFunctor.mkT E K o = NormFunctor.mkT E K o' := by
  rw [NormFunctor.mkT, Ideal.Quotient.eq, NormFunctor.CoefficientInclusionUnipotent.mem_span_pow]
  have hK' : ‖(l : Ql l)‖ ^ K' ≤ ‖(l : Ql l)‖ ^ K := pow_le_pow_of_le_one (norm_nonneg _) norm_l_le hK
  have e : ((o - o' : OE E) : Ql l) = ((o : Ql l) - a) + (a - (o' : Ql l)) := by push_cast; ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.trans hK') (by rw [norm_sub_rev]; exact h'))
theorem near_of_mk {K : ℕ} {o o' : OE E} {a : Ql l} (he : NormFunctor.mkT E K o = NormFunctor.mkT E K o')
    (h' : ‖(o' : Ql l) - a‖ ≤ ‖(l : Ql l)‖ ^ K) : ‖(o : Ql l) - a‖ ≤ ‖(l : Ql l)‖ ^ K := by
  rw [NormFunctor.mkT, Ideal.Quotient.eq, NormFunctor.CoefficientInclusionUnipotent.mem_span_pow] at he
  have e : (o : Ql l) - a = ((o - o' : OE E) : Ql l) + ((o' : Ql l) - a) := by push_cast; ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le he h')
end
end DiagonalPrecisionReduction
end FramedDeformation
namespace FramedDeformation
namespace DiagonalPrecisionReduction
open Classicality FramedDeformation.BoundaryPointStatements₂
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}
abbrev LevelPolynomialRing (F : UnitaryHeckeFrame l E L q U) (n : ℕ) : Type := MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E)
theorem compat {y : (∀ n, LevelPolynomialRing F n) → Ql l} {X : ∀ K n, LevelPolynomialRing F n →+* FramedDeformation.Trc E K}
    (hX : ∀ K, BoundaryPointStatements₂.ApproximatesPoint (U := U) (fun _ => K) (X K) y) (K : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), (red E (Nat.le_succ K)).comp (X (K + 1) n) = X K n := by
  by_contra h
  rw [← Ultrafilter.eventually_not] at h
  have hb : ∀ n, ∃ b : LevelPolynomialRing F n, ¬ (red E (Nat.le_succ K)).comp (X (K + 1) n) = X K n →
      (red E (Nat.le_succ K)).comp (X (K + 1) n) b ≠ X K n b := by
    intro n
    by_cases hn : (red E (Nat.le_succ K)).comp (X (K + 1) n) = X K n
    · exact ⟨0, fun h => (h hn).elim⟩
    · obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 hn
      exact ⟨b, fun _ => hb⟩
  choose b hb using hb
  obtain ⟨n, hn, ⟨o, ho, he⟩, ⟨o', ho', he'⟩⟩ := (h.and (((hX (K + 1)).2 b (K + 1)).and ((hX K).2 b K))).exists
  apply hb n hn
  rw [RingHom.comp_apply, he, he', red_mk]
  exact mk_eq (Nat.le_succ K) ho ho'
def Gd (X : ∀ K n, LevelPolynomialRing F n →+* FramedDeformation.Trc E K) (K n : ℕ) : Prop :=
  ∀ j < K, (red E (Nat.le_succ j)).comp (X (j + 1) n) = X j n
theorem eventually_isCompatibleUpTo {y : (∀ n, LevelPolynomialRing F n) → Ql l} {X : ∀ K n, LevelPolynomialRing F n →+* FramedDeformation.Trc E K}
    (hX : ∀ K, BoundaryPointStatements₂.ApproximatesPoint (U := U) (fun _ => K) (X K) y) (K : ℕ) : ∀ᶠ n in (U : Filter ℕ), Gd X K n := by
  induction K with
  | zero => exact Filter.Eventually.of_forall fun n j hj => absurd hj (Nat.not_lt_zero _)
  | succ K ih =>
    filter_upwards [ih, compat hX K] with n h1 h2 j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact h1 j hj
    · subst hj; exact h2
theorem reduction_comp_eq_of_compatible {X : ∀ K n, LevelPolynomialRing F n →+* FramedDeformation.Trc E K} {n : ℕ} :
    ∀ M, Gd X M n → ∀ K (h : K ≤ M), (red E h).comp (X M n) = X K n := by
  intro M
  induction M with
  | zero =>
    intro _ K h
    obtain rfl := Nat.le_zero.1 h; rw [red_id]; rfl
  | succ M ih =>
    intro hM K h
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · have hM' : Gd X M n := fun j hj => hM j (Nat.lt_succ_of_lt hj)
      rw [← ih hM' K (Nat.le_of_lt_succ h'), ← hM M (Nat.lt_succ_self M), ← RingHom.comp_assoc, red_red]
    · subst h'; rw [red_id]; rfl
end
end DiagonalPrecisionReduction
end FramedDeformation
namespace FramedDeformation
namespace DiagonalPrecisionReduction
open Classicality FramedDeformation.BoundaryPointStatements₂
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}
def ElA (j₀ : ℤ) (cg : ℕ) {K : ℕ} (x : ∀ n, LevelPolynomialRing F n →+* FramedDeformation.Trc E K) (n : ℕ) : Prop :=
  ∀ bad : Finset ℕ, ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ MiddleDegreeVanishing.SplitsCompletelyIn L ℓ ∧ ∀ j : ℤ, j₀ - Rank.r ≤ j → j ≤ j₀ + 2 * Rank.r + 1 →
    ∃ g : LevelPolynomialRing F n, g.map (WeightedShifting.integersInclusion E) = WeightedShifting.siegelSatake l Rank.r (F.PlacesWithAuxiliary n) j (WeightedShifting.gen l (2 * Rank.r) (F.PlacesWithAuxiliary n) ℓ) ∧
      ∃ o : OE E, Ideal.Quotient.mk _ o = x n g ∧ ‖(l : Ql l)‖ ^ cg ≤ ‖(o : Ql l)‖
end
theorem diag_holds : Diag := by
  intro Rk l _ E L _ _ q U F y j₀ cg hU hx
  choose X hX using hx
  let P : ℕ → ℕ → Prop := fun K n => Gd X K n ∧ ElA j₀ cg (X K) n
  have hP : ∀ K, ∀ᶠ n in (U : Filter ℕ), P K n := fun K => (eventually_isCompatibleUpTo (fun K => (hX K).1) K).and (hX K).2
  have hge : ∀ K, ∀ᶠ n in (U : Filter ℕ), K ≤ n := fun K =>
    hU (Filter.eventually_cofinite.2 ((Set.finite_lt_nat K).subset fun n hn => Nat.lt_of_not_le hn))
  let Kn : ℕ → ℕ := fun n => Nat.findGreatest (fun K => P K n) n
  have hspec : ∀ K n, P K n → K ≤ n → K ≤ Kn n ∧ P (Kn n) n := fun K n h hn =>
    ⟨Nat.le_findGreatest hn h, Nat.findGreatest_spec (P := fun K => P K n) hn h⟩
  refine ⟨Kn, fun n => X (Kn n) n, ?_, ⟨fun n o => (hX (Kn n)).1.1 n o, fun b K => ?_⟩, ?_⟩
  · rw [Filter.tendsto_atTop]
    intro K
    filter_upwards [hP K, hge K] with n h1 h2 using (hspec K n h1 h2).1
  · filter_upwards [hP K, hge K, (hX K).1.2 b K] with n h1 h2 h3
    obtain ⟨o, ho, he⟩ := h3
    obtain ⟨hK, hPn⟩ := hspec K n h1 h2
    obtain ⟨o', ho'⟩ := Ideal.Quotient.mk_surjective (X (Kn n) n (b n))
    refine ⟨o', ?_, ho'.symm⟩
    have hr := congrArg (fun f => f (b n)) (reduction_comp_eq_of_compatible (Kn n) hPn.1 K hK)
    simp only [RingHom.comp_apply] at hr
    rw [← ho', he] at hr
    exact near_of_mk (o := o') (o' := o) hr ho
  · filter_upwards [hP 1, hge 1] with n h1 h2 using (hspec 1 n h1 h2).2.2
end DiagonalPrecisionReduction
end FramedDeformation
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace BoundaryPointStatements₂
open Classicality Classicality.BoundaryPointStatements
theorem sqS_holds : SqS := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hBd 𝒢 h𝒢 n
  obtain ⟨S₀, hS₀, hSh⟩ := hF.lev.shp
  have hne : ∀ i, cP (F.Λ.w n i) ≠ F.Λ.w n i := fun i h => by
    obtain ⟨x, hx, -, hx'⟩ := h𝒢.spq n i
    exact hx' (by rw [show AutomorphyLiftingStatement.conjPlace L (F.Λ.w n i) = F.Λ.w n i from h]; exact hx)
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · simp only [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
    rcases hw with (hw | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨(hSh.split w hw).1, Or.inl (Or.inl (hSh.split w hw).2)⟩
    · exact ⟨hne i, Or.inr ⟨i, rfl⟩⟩
    · refine ⟨fun h => hne i ?_, Or.inl (Or.inr ⟨i, (UnitaryLift.conjPlace_conjPlace₆ _).symm⟩)⟩
      rw [UnitaryLift.conjPlace_conjPlace₆] at h
      exact h.symm
  · simp only [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    exact Or.inl (Or.inl (hF.lev.good.ell w hw))
end BoundaryPointStatements₂
end FramedDeformation
namespace FramedDeformation
namespace BoundaryPointStatements₂
open Classicality Classicality.BoundaryPointStatements
theorem representationIsInternal_holds : RepresentationIsInternal := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hBd 𝒢 h𝒢 K
  obtain ⟨ρ, h1, h2⟩ := h𝒢.seq.int K
  let P : ℕ → Fld → Prop := fun n M => FiniteDimensional ℚ M ∧ ∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal M,
    FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))
  let M : ℕ → Fld := fun n => if h : ∃ M, P n M then h.choose else ⊥
  have hM : ∀ n, (∃ M, P n M) → P n (M n) := fun n h => by simp only [M, dif_pos h]; exact h.choose_spec
  refine ⟨ρ, M, fun n => ?_, h1.mono fun n hn => ?_, fun γ hγ => (h2 γ hγ).mono fun n hn i i' => ?_⟩
  · by_cases h : ∃ M, P n M
    · exact (hM n h).1
    · have e : M n = ⊥ := dif_neg h
      rw [e]; infer_instance
  · obtain ⟨hP, -⟩ := hn
    intro g hg g' hg' hgg i i'
    have hh : g⁻¹ * g' ∈ Gal L ⊓ Gal (M n) := ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hg', hgg⟩
    have := (hM n hP).2 g hg _ hh i i'
    rw [mul_inv_cancel_left] at this
    simp only [Matrix.map_apply, Matrix.sub_apply] at this
    rw [norm_sub_rev]
    exact_mod_cast this
  · have := hn i i'
    simp only [Matrix.map_apply, Matrix.sub_apply] at this
    exact this
end BoundaryPointStatements₂
end FramedDeformation
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace BoundaryPointStatements₂
open Classicality Classicality.BoundaryPointStatements
theorem hkC_holds : HkC := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hBd 𝒢 h𝒢 e he Kn x hKn hax w hw P φ hPφ i hi K
  have hOv := fun n => (FramedDeformation.BoundaryPointStatements₂.sqS_holds l E L q U F Z hF hZ hBd 𝒢 h𝒢 n).2
  let b : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) :=
    fun n => MvPolynomial.X (⟨w n, (hw n).1, (hw n).2.1⟩, i, true)
  have hfr : ∀ n, FrAt (w n) (φ n) := fun n => ⟨P n, hPφ n⟩
  have hk := h𝒢.hk w φ (i : ℕ) true (fun n => e n (⟨w n, (hw n).1, (hw n).2.1⟩, i, true))
    (fun n => ⟨hw n, hfr n, he n _⟩)
  have hζ : yP Z e b = Z.ζ (fun n => F.tG n (MvPolynomial.X (e n (⟨w n, (hw n).1, (hw n).2.1⟩, i, true)))) := by
    simp only [yP, tE, b, MvPolynomial.eval₂_X]; rfl
  have hrhs : (-1) ^ (i : ℕ) * ((𝒢.ρ fun n => (φ n)⁻¹).val).charpoly.coeff (Rank.r - i) =
      (𝒢.χU (fun n => (φ n)⁻¹) : Ql l) ^ ((i : ℕ) * ((i : ℕ) - 1) / 2) * yP Z e b := by
    rw [hζ, hk, ← FramedDeformation.ElementarySymmetricUltrametric.esymm_eq _ _ (Nat.lt_succ_iff.1 i.isLt)]
    simp
  have hN : ∀ n, ((Ideal.absNorm (w n).asIdeal : ℕ) : Ql l) = (((𝒢.χ (φ n)⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) := by
    intro n
    rw [h𝒢.chi.2.2 (w n) (φ n) (fun h => (hw n).1 (by simpa using hOv n h)) (hfr n)]
    simp
  have hconv := h𝒢.chU (fun n => (φ n)⁻¹) (fun n => inv_mem (hPφ n).2.1)
  have hT := (hconv.pow ((i : ℕ) * ((i : ℕ) - 1) / 2)).mul_const (yP Z e b)
  have hpos : (0 : ℝ) < ‖(l : Ql l)‖ ^ K :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) K
  filter_upwards [Metric.tendsto_nhds.1 hT _ hpos, hax.2 b K] with n h1 h2
  obtain ⟨o, ho, hxo⟩ := h2
  refine ⟨o, hxo.symm, ?_⟩
  rw [hrhs]
  exact FramedDeformation.ElementarySymmetricUltrametric.norm_pow_mul_sub_pow_mul_le _ _ _ _ _ _ _ (hN n) ho h1
end BoundaryPointStatements₂
end FramedDeformation
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace QuotientPowerVanishing
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem mk_zero_iff (K : ℕ) (o : OE E) : NormFunctor.mkT E K o = 0 ↔ ‖(o : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have ha : (((l : OE E) ^ K : OE E) : Ql l) = (l : Ql l) ^ K := by simp
  show Ideal.Quotient.mk _ o = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · intro h
    have := LocalLiftingRing.norm_of_dvd h
    rwa [ha, norm_pow] at this
  · intro h
    exact LocalLiftingRing.dvd_of_norm (by rw [ha]; exact pow_ne_zero _ LocalLiftingRing.l_ne) (by rwa [ha, norm_pow])

theorem mk_eq {K : ℕ} {o o' : OE E} (h : NormFunctor.mkT E K o = NormFunctor.mkT E K o') :
    ‖(o : Ql l) - o'‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have := (mk_zero_iff K (o - o')).1 (by rw [map_sub, h, sub_self])
  simpa using this

theorem prod_big {ι : Type} (Φ : Finset ι) (K : ℕ) (o : ι → OE E)
    (h : ∀ f ∈ Φ, ¬ ‖(o f : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K) :
    ‖(l : Ql l)‖ ^ (Φ.card * K + 1) < ‖((∏ f ∈ Φ, o f : OE E) : Ql l)‖ := by
  have h0 : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 LocalLiftingRing.l_ne
  have h1 : ‖(l : Ql l)‖ < 1 := LocalLiftingRing.norm_l
  have hc : ((∏ f ∈ Φ, o f : OE E) : Ql l) = ∏ f ∈ Φ, (o f : Ql l) := map_prod (OE E).subtype _ _
  have hp : ‖(l : Ql l)‖ ^ (Φ.card * K) ≤ ‖((∏ f ∈ Φ, o f : OE E) : Ql l)‖ := by
    rw [hc, norm_prod, mul_comm, pow_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _) fun f hf => (not_le.1 (h f hf)).le
  refine lt_of_lt_of_le ?_ hp
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos h0 _) h1

theorem ex_pow_zero (N : ℕ) (y : Ql l) (c : ℕ) (hc : c ≠ 0) (h : (c : Ql l) * y ^ N = 0) : y = 0 :=
  pow_eq_zero_iff'.1 ((mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hc)) |>.1
end
end QuotientPowerVanishing
end FramedDeformation
end
end
