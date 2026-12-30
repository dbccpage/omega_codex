import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.FrobeniusElements
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.TwistingCharacter.CMNormExistence
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.PrimeTransport
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.UltrafilterLemmas
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.ChebotarevPrime
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.MonomialModuleExistence
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

noncomputable section
namespace NearbyCycles.BlockProductTopSymmetric
open Classicality Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.FrobeniusSeparation Classicality.AuxiliaryPlaceNormLimit

variable {l : ℕ} [Fact l.Prime]

theorem prod_blk {E : Cf l} {q m : ℕ} (τ τc : PlaceRankIndex q m → (OE E)ˣ) (θ₀ θ₁ : Fin q → (OE E)ˣ) (i : Fin q) :
    ∏ a ∈ firstBlock m, (((blockRootsAtQ τ τc θ₀ θ₁ (i, a) : (OE E)ˣ) : OE E) : Ql l) =
      ((θ₀ i : OE E) : Ql l) ^ m * ∏ a : Fin m, ((τ (i, a) : OE E) : Ql l) := by
  rw [firstBlock, Finset.prod_image (fun a _ b _ h => by
    simp only [posB, Bool.false_eq_true, ite_false, Fin.mk.injEq] at h; exact Fin.ext h)]
  rw [show ((θ₀ i : OE E) : Ql l) ^ m * ∏ a : Fin m, ((τ (i, a) : OE E) : Ql l) =
      ∏ a : Fin m, (((θ₀ i : OE E) : Ql l) * ((τ (i, a) : OE E) : Ql l)) by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  refine Finset.prod_congr rfl fun a _ => ?_
  have ha : (posB m false a).val < m := by simp [posB]
  simp only [blockRootsAtQ, dif_pos ha]
  simp [posB]

theorem esymm_top_eq_prod₂ {R : Type} [CommRing R] {m : ℕ} (t : Fin m → R) : NormFunctor.elementarySymmetricValue t m = ∏ a, t a := by
  unfold NormFunctor.elementarySymmetricValue
  have h := Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]; simp

end NearbyCycles.BlockProductTopSymmetric

open Classicality Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.FrobeniusSeparation Classicality.AuxiliaryPlaceNormLimit NearbyCycles.BlockProductTopSymmetric

theorem Classicality.TwistedGaloisDataStatements.twistedGaloisData_det : Classicality.TwistedGaloisDataStatements.TwistedDeterminantCompatibility := by
  intro _ l _ E L _ _ q U _ Λ 𝒬 X J S ix 𝒢 Θ N₀ M j τ τc θ₀ θ₁ hU hGL hZ hΘ h𝒢 hθ i φ hφ
  have hth : (thU U Θ.θ (fun n => (φ n)⁻¹) : Ql l) = ((θ₀ i : OE E) : Ql l) := by
    have e : ∀ n, Θ.θ (φ n)⁻¹ = Θ.θ (φ 0)⁻¹ := fun n =>
      Units.ext (Subtype.ext ((hθ n i (φ n) (hφ n)).1.symm.trans (hθ 0 i (φ 0) (hφ 0)).1))
    obtain ⟨n, hn⟩ := (eventually_eq_ultraTheta_of_exists U Θ.θ (fun n => (φ n)⁻¹) ⟨_, Eventually.of_forall e⟩).exists
    rw [← hn]; exact (hθ n i (φ n) (hφ n)).1.symm
  have hchi : 𝒢.χU (fun n => (φ n)⁻¹) = 1 := by
    have h1 := h𝒢.chU (fun n => (φ n)⁻¹) (fun n => inv_mem (frob_gal (hφ n)))
    have h2 : (fun n => (((𝒢.χ ((fun n => (φ n)⁻¹) n) : (Ol l)ˣ) : Ol l) : Ql l)) =
        fun n => ((Ideal.absNorm (Λ.w n i).asIdeal : ℕ) : Ql l) := by
      funext n
      have := congrArg (fun x : Ol l => (x : Ql l)) (h𝒢.chi.2.2 (Λ.w n i) (φ n) (hGL.off n i).1 (hφ n))
      simpa using this
    rw [h2] at h1
    exact Units.ext (by simpa using tendsto_nhds_unique h1 (norm_Q Λ hU i))
  have hcU : (cU 𝒢 Θ j (fun n => (φ n)⁻¹) : Ql l) = ((θ₀ i : OE E) : Ql l) := by
    rw [cU, hchi, one_zpow, mul_one, hth]
  have hdet : (ultraTwistedRep 𝒢 Θ j fun n => (φ n)⁻¹).val.det =
      ((θ₀ i : OE E) : Ql l) ^ Rank.r * (𝒢.ρ fun n => (φ n)⁻¹).val.det := by
    rw [ultraTwistedRep, scalarGL_mul_val, Matrix.det_smul, Fintype.card_fin, hcU]
  choose y hy using fun n => exists_invariant_esymm 𝒬 X.I n i Rank.r
  have hζ : X.ζ (cR _ y) = ∏ a : Fin Rank.r, ((τ (i, a) : OE E) : Ql l) := by
    rw [← esymm_top_eq_prod₂]; exact hZ.rt i Rank.r y hy
  have hd := h𝒢.det i φ y fun n => ⟨hφ n, hy n⟩
  rw [hζ] at hd
  rw [prod_blk, hdet, ← mul_sub, norm_mul, norm_pow, norm_subfieldIntegers_unit, one_pow, one_mul]
  exact hd
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb Zb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical Pointwise

noncomputable section
namespace NearbyCycles.ConstantSequenceCharacter
open Classicality Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.UnramifiedTwistCharacter Classicality.FrobeniusSeparation

theorem conj_loc {c : G} (L : Fld) [NumberField L] [IsCMField L] (hc : AutomorphicRepresentationsGL.IsCx c) {P : Ideal Zb} {g : G}
    (hg : g ∈ AutomorphyLiftingStatement.loc L P) : c * g * c⁻¹ ∈ AutomorphyLiftingStatement.loc L (c • P) := by
  rw [AutomorphyLiftingStatement.loc, Subgroup.mem_inf] at hg ⊢
  refine ⟨?_, conj_mem_gal_of_complexConj hc L hg.2⟩
  have h1 : g • P = P := MulAction.mem_stabilizer_iff.1 hg.1
  refine MulAction.mem_stabilizer_iff.2 ?_
  rw [mul_smul, mul_smul, inv_smul_smul, h1]

theorem max_smul (c : G) {P : Ideal Zb} (hP : P.IsMaximal) : (c • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb c)

theorem l_smul (l : ℕ) (c : G) {P : Ideal Zb} (hl : ((l : ℕ) : Zb) ∈ P) : ((l : ℕ) : Zb) ∈ c • P := by
  have := Ideal.smul_mem_pointwise_smul c _ _ hl
  have h2 : c • ((l : ℕ) : Zb) = ((l : ℕ) : Zb) :=
    map_natCast (MulSemiringAction.toRingHom G Zb c) l
  rwa [h2] at this

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}

theorem l_mem [IsDiscreteValuationRing (OE E)] {X : GLmLevelInput l E L Λ 𝒬} {J : LvJ L Rank.r} (hX : X.Ok J) (𝒢 : GaloisInput X) :
    ((l : ℕ) : Zb) ∈ 𝒢.V₀.P := by
  have h1 : X.pv X.v₀ ∈ UnitaryTraceFormula.ovP L l := (hX.loc.mem (X.pv X.v₀)).2 ⟨X.v₀, Or.inl rfl⟩
  have h2 : ((l : ℕ) : 𝓞 L) ∈ (X.pv X.v₀).asIdeal := h1
  rw [𝒢.V₀.ov, Ideal.mem_comap, map_natCast] at h2
  exact h2

theorem chiU_const₂ {X : GLmLevelInput l E L Λ 𝒬} {𝒢 : GaloisInput X} {S : Finset (Pl L)} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
    {Θ : ThD l L Rank.r} {N₀ : ℕ} (h : 𝒢.Ok S ix Θ N₀) {g : G} (hg : g ∈ Gal L) :
    (𝒢.χU (fun _ => g) : Ql l) = ((𝒢.χ g : Ol l) : Ql l) :=
  tendsto_nhds_unique (h.chU _ fun _ => hg) tendsto_const_nhds

end

end NearbyCycles.ConstantSequenceCharacter
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb Zb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical Pointwise

noncomputable section
namespace NearbyCycles.LimitRepEquality
open Classicality Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.UnramifiedTwistCharacter Classicality.FrobeniusSeparation NearbyCycles.ConstantSequenceCharacter

theorem r0_eq [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r)
  (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (𝒢 : GaloisInput X) (Θ : ThD l L Rank.r) (N₀ : ℕ) (M : Fld) (j : ℤ)
  (S' : Finset (Pl L)) (J' : LvJ L Rank.r) (Jt : AutomorphicCohomology.LocalLevelFamily L) (Λ₂ : AuxiliaryLocalData L l (q + q) U) (𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S' Jt))
  (𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)) (twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ) (ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool)
  (Pt : HeckeMonoidDatum (IwahoriModel.VH.UUq L) (X.Lc.G (2 * Rank.r)) (IxU Rank.r)) (Z : TwistedFamilyData (X.fr S' J' Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt))
  (τ₂ : PlaceRankIndex q (2 * Rank.r) → (OE E)ˣ) (η' : Fin q → OE E) (f : ℕ) (em : PadicHodge.Γ l → X.Lc.Emb) (T : Finset (PadicHodge.Γ l))
  (hX : X.Ok J) (hΘ : Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx) (h : 𝒢.Ok S ix Θ N₀) (g : G) (hg : g ∈ AutomorphyLiftingStatement.loc L 𝒢.V₀.P) :
    (twistedGaloisData Z 𝒢 Θ N₀ j τ₂ η' f em T).r₀ (fun _ => g) = 𝒢.rj j g := by
  have hgL : g ∈ Gal L := (Subgroup.mem_inf.1 hg).2
  have hc := h.base.2.2.2
  have hg' := conj_loc L hc hg
  have hgL' : 𝒢.cx * g * 𝒢.cx⁻¹ ∈ Gal L := conj_mem_gal_of_complexConj hc L hgL
  have hP := 𝒢.V₀.max
  have hl := l_mem hX 𝒢
  have hθ : Θ.θ g = 1 := hΘ.atl _ hP hl g hg
  have hθ' : Θ.θ (𝒢.cx * g * 𝒢.cx⁻¹) = 1 := hΘ.atl _ (max_smul _ hP) (l_smul l _ hl) _ hg'
  have e1 : 𝒢.χ 1 = 1 := by
    have := chi_mul 𝒢 h 1 1
    rw [one_mul] at this
    exact mul_eq_left.1 this.symm
  have e2 : 𝒢.χ (𝒢.cx * g * 𝒢.cx⁻¹) = 𝒢.χ g := by
    rw [chi_mul 𝒢 h, chi_mul 𝒢 h, mul_comm (𝒢.χ 𝒢.cx), mul_assoc, ← chi_mul 𝒢 h, mul_inv_cancel, e1, mul_one]
  have hχ : (𝒢.χU (fun _ => g) : Ql l) = ((𝒢.χ g : Ol l) : Ql l) := chiU_const₂ h hgL
  have hχ' : (𝒢.χU (fun _ => 𝒢.cx * g * 𝒢.cx⁻¹) : Ql l) = ((𝒢.χ g : Ol l) : Ql l) := by
    rw [chiU_const₂ h hgL', e2]
  have hinv : ∀ (c : (Ql l)ˣ) (A : GL (Fin Rank.r) (Ql l)), (scG Rank.r c * A)⁻¹ = scG Rank.r c⁻¹ * A⁻¹ := by
    intro c A
    rw [mul_inv_rev, scalarGL_comm c⁻¹ A⁻¹]
    congr 1
  have h1 : ((1 : (Ol l)ˣ) : Ol l) = 1 := Units.val_one
  unfold PointGaloisData.r₀ GaloisInput.rj
  congr 2
  · show ((𝒢.χU (fun _ => g) ^ Rank.r : (Ql l)ˣ) : Ql l) • (ultraTwistedRep 𝒢 Θ j (fun _ => g)).val = _
    rw [ultraTwistedRep, scalarGL_mul_val, smul_smul, cU, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_zpow_eq_zpow_val,
      ultraTheta_const, hθ, hχ, zpow_val, h1]
    congr 1
    rw [OneMemClass.coe_one, one_mul, zpow_add₀ (unit_ne _), zpow_natCast]
  · show ((𝒢.χU (fun _ => g) ^ (Rank.r - 1) : (Ql l)ˣ) : Ql l) •
        ((ultraTwistedRep 𝒢 Θ j (fun _ => 𝒢.cx * g * 𝒢.cx⁻¹))⁻¹).val.transpose = _
    rw [ultraTwistedRep, hinv, scalarGL_mul_val, Matrix.transpose_smul, smul_smul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, cU,
      Units.val_mul, Units.val_zpow_eq_zpow_val, ultraTheta_const, hθ', hχ', hχ, zpow_val, h1]
    rcases Nat.eq_zero_or_pos Rank.r with hr | hr
    · ext a
      exact absurd a.2 (by omega)
    congr 1
    rw [OneMemClass.coe_one, one_mul, ← zpow_natCast, Nat.cast_sub hr, Nat.cast_one, ← zpow_neg,
      ← zpow_add₀ (unit_ne _)]
    congr 1

end NearbyCycles.LimitRepEquality

theorem Classicality.TwistedGaloisDataStatements.twisted_r0_const_eq_rj : Classicality.TwistedGaloisDataStatements.R0P := by
  intro _ l _ E L _ _ q U _ Λ 𝒬 X J S ix 𝒢 Θ N₀ M j S' J' Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt Z τ₂ η' f em T hX _ hΘ h g hg
  exact NearbyCycles.LimitRepEquality.r0_eq l E L q U Λ 𝒬 X J S ix 𝒢 Θ N₀ M j S' J' Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt Z τ₂ η' f em T hX hΘ h g hg
end
end
section

open AutomorphyLiftingStatement (Ql)

noncomputable section
namespace NearbyCycles.TriangularExponentEquality

theorem tri_mul (n : ℕ) : n * (n - 1) / 2 * 2 = n * (n - 1) :=
  Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd

theorem triangular_add_triangular_eq (r k : ℕ) (hk : k ≤ r) :
    k * (k - 1) / 2 + r * (r - 1) / 2 = (r - k) * (r - k - 1) / 2 + (r - 1) * k := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
  rw [add_mul, add_mul, tri_mul, tri_mul, tri_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  rcases k with _ | k
  · simp
  rcases m with _ | m
  · simp; ring
  simp only [Nat.succ_add_sub_one, Nat.add_one_sub_one]
  ring

end NearbyCycles.TriangularExponentEquality

namespace Classicality.TwistedGaloisDataStatements

theorem twistedHeckeValueIdentity_holds : Classicality.TwistedGaloisDataStatements.TwistedHeckeValueIdentity := by
  intro l _ r k A c χ zk vk vr vrk hr hk hdet hz hv hvr hvrk hrk0
  have hcard : Multiset.card (Classicality.eig A) = r := Classicality.ScalarMatrixEigenvalues.card_roots_charpoly₂ A
  have hprod : (Classicality.eig A).prod = A.det := (Matrix.det_eq_prod_roots_charpoly A).symm
  have hne : ∀ x ∈ Classicality.eig A, x ≠ 0 := by
    intro x hx h0
    apply hdet
    rw [← hprod]
    exact Multiset.prod_eq_zero (h0 ▸ hx)
  have her : (Classicality.eig A).esymm r = (Classicality.eig A).prod := by
    have h1 : ∀ s : Multiset (Ql l), s.esymm (Multiset.card s) = s.prod := fun s => by
      rw [Multiset.esymm]; simp
    calc (Classicality.eig A).esymm r = (Classicality.eig A).esymm (Multiset.card (Classicality.eig A)) := by rw [hcard]
      _ = _ := h1 _
  have hc0 : (c : Ql l) ≠ 0 := c.ne_zero
  have hχ0 : (χ : Ql l) ≠ 0 := χ.ne_zero
  have hsm : Classicality.eig ((c : Ql l) • A) = (Classicality.eig A).map ((c : Ql l) * ·) :=
    Classicality.ScalarMatrixEigenvalues.eig_smul A (c : Ql l) hc0
  have hmap : ((Classicality.eig A).map ((c : Ql l) * ·)).map (fun x => (χ : Ql l) ^ (r - 1) / x) =
      (Classicality.eig A).map (fun x => ((χ : Ql l) ^ (r - 1) / c) / x) := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro x _
    simp only [Function.comp]
    rw [div_div]
  rw [hsm, hmap, Classicality.ScalarMatrixEigenvalues.esymm_inv _ hne _ k (by rw [hcard]; exact hk), hcard, ← her, ← hvr]
  have hE : (Classicality.eig A).esymm (r - k) = (χ : Ql l) ^ ((r - k) * (r - k - 1) / 2) * vrk := by
    rcases Nat.eq_zero_or_pos (r - k) with h | h
    · rw [h, hrk0 h]; simp [Multiset.esymm]
    · exact (hvrk h).symm
  have hvr0 : vr ≠ 0 := by
    intro h0
    apply hdet
    rw [← hprod, ← her, ← hvr, h0, mul_zero]
  rw [hE, hz, ← hv, zpow_neg, zpow_natCast]
  have hx := NearbyCycles.TriangularExponentEquality.triangular_add_triangular_eq r k hk
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ hχ0) hvr0), div_pow, ← pow_mul]
  calc _ = ((c : Ql l) ^ k)⁻¹ * vk * vr * (χ : Ql l) ^ (k * (k - 1) / 2 + r * (r - 1) / 2) := by
        rw [pow_add]; ring
    _ = _ := by rw [hx, pow_add]; ring

end Classicality.TwistedGaloisDataStatements

end
end
section

open ChangeOfWeight Filter Topology NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality.GaloisDataExistence
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.UnramifiedTwistCharacter Classicality.IntegralCharacterApproximation Classicality.TwistedRepMultiplicativity Classicality.TwistedRepFiniteCoefficients Classicality.TwistedRepSequence Classicality.FrobeniusSeparation Classicality.HeckeValueConvergence Classicality.HeckeEigenvalueField
  Classicality.TwistedConditionAtEll

theorem galEx_of (hL : T.TwLaw) (hM : CentralScalarLimit.MonoEx) (hE : T.EllEx) (hO : T.OpRel) (hR0 : TwistedGaloisDataStatements.R0P) : T.GalEx := by
  intro l q _
  obtain ⟨n₀, hn₀⟩ := hO l q
  refine ⟨n₀, ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 X J S ix hslow hr hX hgld hgood hSc hΛ hix 𝒢 Θ N₀ M j τ τc S' J' χ χp θ₀ θ₁ Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex
    ix₂ Pt Z η' f em T hUc hw hB hτ hΘ h hC hF hZ hR hqf hEm
  have hop := hn₀ E L U Λ 𝒬 X J S ix hslow hr hX hgld hgood hSc hΛ hix
  have hS : S ⊆ S' := hC.sub.1
  have hl' : ∀ w ∈ UnitaryTraceFormula.ovP L l, w ∈ S' := hC.lev.1.ell
  have hq2 : Θ.q₂ ∈ S' := hC.sub.2.2.2
  have hZU := fun b hb => CentralScalarLimit.zeta_eq_zero_of_eventually_eq_zero hZ hL (hM l E L q U _ Z hF hZ) b hb
  refine ⟨twistedGaloisData Z 𝒢 Θ N₀ j (blockRootsAtQ τ τc θ₀ θ₁) η' f em T, ?_, rfl, rfl, rfl, rfl, rfl,
    hR0 l E L q U Λ 𝒬 X J S ix 𝒢 Θ N₀ M j S' J' Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt Z (blockRootsAtQ τ τc θ₀ θ₁) η' f em T hX hgood hΘ h⟩
  refine
    { base := h.base
      iw := hR.iw
      nea := hR.nea
      spl := fun w hw' => (hC.sub.2.1 w hw').2.2
      spq := h.spl.2
      chi := chi_frobenius_inv_eq_absNorm 𝒢.χ h.chi
      chU := h.chU
      big := h.big
      seq := ultraTwistedRep_sequenceRep 𝒢 h hΘ j _ fun n w hw' => ?_
      irr := span_ultraTwistedRep_eq_top 𝒢 h j
      hk := twisted_hecke_compatibility 𝒢 h hΘ hZ hZU hC hR hl' hS hB hr (fun n i => (hF.generalLinearData.ops n i).2.2.2.1)
        (fun w i hi => (hop w 0 i i i).1 true hi) (fun w k i i' i'' hh => (hop w k i i' i'').2.1 hh) TwistedGaloisDataStatements.twistedHeckeValueIdentity_holds
      ell := ell_field hE 𝒢 h hΘ j hUc hw (fun w hw' => hgood.ell w hw') _
      res := ⟨UnramifiedTwistCharacter.characterTwistedRep_isRep 𝒢 j h, UnramifiedTwistCharacter.characterTwistedRep_unramified_of_subset 𝒢 j h hΘ hS hl', fun γ hγ => IntegralCharacterApproximation.eventually_norm_rho2_sub_lt_one 𝒢 j h hΘ γ hγ⟩
      th := theta_unramified_away_and_ramified_at hΘ
      q2 := ⟨q2_off hΘ, hΘ.pl.1, hq2, fun u hu => by
        show u ∈ J' (cP Θ.q₂); rw [hC.lev.2.2.2]; exact sc_integralGLSubgroup u hu⟩
      sep := twisted_tau_separation 𝒢 h hΘ τ τc θ₀ θ₁ hC.atQ hτ
      det := TwistedGaloisDataStatements.twistedGaloisData_det l E L q U Λ 𝒬 X J S ix 𝒢 Θ N₀ M j τ τc θ₀ θ₁ hUc hgld hB hΘ h hC.atQ
      tau := hR.tau
      fam := hR.fam
      uu := fun a => by rw [hR.vU a]; exact mul_ne_zero (coe_subfieldIntegers_unit_ne_zero _) (h.uu a)
      loc := ⟨h.loc, hqf, hEm⟩ }
  change w ∉ (WeightedShifting.addTaylorWilesPlaces S' (Λ.w n) : Set (Pl L)) at hw'
  have hw1 : w ∉ S' := fun h' => hw' (by simp only [Finset.mem_coe, WeightedShifting.addTaylorWilesPlaces, Finset.mem_union]; exact Or.inl (Or.inl h'))
  refine ⟨⟨fun h' => hw1 (hS h'), fun i h' => hw' ?_⟩, fun h' => hw1 (hl' w h'), fun h' => hw1 (h' ▸ hq2)⟩
  simp only [Finset.mem_coe, WeightedShifting.addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inr ⟨i, Finset.mem_univ _, h'.symm⟩)

end Classicality.GaloisDataExistence

theorem Classicality.galExOf_holds (hL : Classicality.T.TwLaw) (hM : Classicality.CentralScalarLimit.MonoEx) : Classicality.T.GalExOf := fun hE hO =>
  Classicality.GaloisDataExistence.galEx_of hL hM hE hO Classicality.TwistedGaloisDataStatements.twisted_r0_const_eq_rj
end
end
section

namespace Classicality
namespace UnitTorsionInputs
theorem galEx : T.GalEx := galExOf_holds twLaw_holds (monoEx_holds monoA_holds) auxiliary_primes_ell_exist opRel_holds
theorem a2Per_of_existsFrame (h1 : T.ZInBig) (h2 : T.ExistsFrame) (h3 : T.A2Core) : T.SiegelStratumConclusion :=
  a2PerOf_holds h1 h2 h3 twEx_holds dirEx_holds embEx_holds gTr_holds galEx
end UnitTorsionInputs
end Classicality
end
