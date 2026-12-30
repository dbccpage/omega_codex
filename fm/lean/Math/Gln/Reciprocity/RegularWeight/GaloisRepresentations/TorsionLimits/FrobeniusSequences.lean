import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.SequenceEigenvalues
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.RayRelation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ResidueFields.NullIdeal
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.PrincipalValues
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FrobeniusSequenceUnitNorms
open T UnitTorsionStatements SatakeSubmultiset ResidualPigeonholeDefs ResidueOfIntegralElements EigenvalueNormOne₂

theorem complexConj_conj_mem_gal₂ {L : Fld} [NumberField L] [IsCMField L] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {g : G} (hg : g ∈ Gal L) :
    c * g * c⁻¹ ∈ Gal L := by
  obtain ⟨φ, hφ⟩ := hc
  have hcc : ∀ z, c (c z) = z := fun z => φ.injective (by rw [hφ, hφ, Complex.conj_conj])
  have hci : ∀ z, c⁻¹ z = c z := fun z => by
    apply c.injective
    rw [hcc]
    exact c.apply_symm_apply z
  have hL : ∀ x ∈ L, c x ∈ L := fun x hx => by
    have h := IsCMField.complexEmbedding_complexConj L (φ.comp L.val.toRingHom) ⟨x, hx⟩
    have h2 : c x = ((IsCMField.complexConj L ⟨x, hx⟩ : L) : Qb) := φ.injective (by
      rw [hφ]
      exact h.symm)
    rw [h2]
    exact (IsCMField.complexConj L ⟨x, hx⟩).2
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro x hx
  show c (g (c⁻¹ x)) = x
  rw [hci, hg _ (hL x hx), hcc]

theorem frobeniusEigenvaluesNormOne_holds : FrobeniusEigenvaluesNormOne := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 w φ hw
  have hφ : ∀ n, φ n ∈ Gal L := fun n => by
    obtain ⟨P, -, hP⟩ := (hw n).2
    exact hP.1
  obtain ⟨E', -, hfin⟩ := h𝒢.seq.fin
  have ent : ∀ a : ℕ → G, (∀ n, a n ∈ Gal L) → ∀ i j, ‖(𝒢.ρ a).val i j‖ ≤ 1 := fun a ha i j => by
    have h := hfin a ha i j
    simp only [LocalLiftingRing.OE, Subring.mem_inf] at h
    exact mem_integers_iff_norm_le_one₆.mp h.2
  have h1 : 𝒢.ρ 1 = 1 := by
    have h := h𝒢.seq.mul 1 1 (fun n => (Gal L).one_mem) (fun n => (Gal L).one_mem)
    rw [mul_one] at h
    exact mul_left_cancel (a := 𝒢.ρ 1) (by rw [mul_one]; exact h.symm)
  have eigs : ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal L) → ∀ x ∈ eig (𝒢.ρ γ).val, ‖x‖ = 1 := fun γ hγ => by
    have hinv : ∀ n, γ⁻¹ n ∈ Gal L := fun n => (Gal L).inv_mem (hγ n)
    have hm : 𝒢.ρ γ * 𝒢.ρ γ⁻¹ = 1 := by rw [← h𝒢.seq.mul γ γ⁻¹ hγ hinv, mul_inv_cancel, h1]
    exact eig_norm_one _ _ (ent γ hγ) (ent γ⁻¹ hinv) (by rw [← Units.val_mul, hm, Units.val_one])
  have g1 : ∀ n, (φ n)⁻¹ ∈ Gal L := fun n => (Gal L).inv_mem (hφ n)
  refine ⟨?_, eigs _ g1, eigs _ fun n => complexConj_conj_mem_gal₂ h𝒢.base.2.2.2 (g1 n)⟩
  have ht := (h𝒢.chU (fun n => (φ n)⁻¹) g1).norm
  have hc : ∀ n, ‖(((𝒢.χ (φ n)⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)‖ = 1 := fun n => (isUnit_iff _).mp (𝒢.χ (φ n)⁻¹).isUnit
  simp only [hc] at ht
  exact (tendsto_nhds_unique tendsto_const_nhds ht).symm

end FrobeniusSequenceUnitNorms
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace RepresentationCharacterCloseness
open T SatakeSubmultiset TwistCharacterCondition

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}

theorem gen_entry (R : AutomorphyLiftingStatement.Rep Rank.r (Ol l)) (g : G) (a b : Fin Rank.r) :
    (AutomorphyLiftingStatement.gen R g).val a b = (((R g).val a b : Ol l) : Ql l) := rfl

theorem norm_add_add_lt_one₂ {x y z : Ql l} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) : ‖x + y + z‖ < 1 :=
  add_lt (add_lt hx hy) hz

theorem norm_coe_integer_le_one₇ (x : Ol l) : ‖(x : Ql l)‖ ≤ 1 := ResidueOfIntegralElements.mem_integers_iff_norm_le_one₆.1 x.2

theorem step (θ' : G → (Ol l)ˣ) (R : AutomorphyLiftingStatement.Rep Rank.r (Ol l)) {g g' k : G} {t : Ql l} (ht : ‖t‖ ≤ 1)
    (hθ : t * (((θ' g' : (Ol l)ˣ) : Ol l) : Ql l) = (((θ' g : (Ol l)ˣ) : Ol l) : Ql l))
    (hR : R g' = R k * R g) (hk : ∀ a b, ‖(AutomorphyLiftingStatement.gen R k).val a b - (1 : Matrix (Fin Rank.r) (Fin Rank.r) (Ql l)) a b‖ < 1)
    (a b : Fin Rank.r) :
    ‖t * ((((θ' g' : (Ol l)ˣ) : Ol l) : Ql l) * (AutomorphyLiftingStatement.gen R g').val a b) -
      (((θ' g : (Ol l)ˣ) : Ol l) : Ql l) * (AutomorphyLiftingStatement.gen R g).val a b‖ < 1 := by
  rw [← mul_assoc, hθ, ← mul_sub]
  refine mul_lt (norm_coe_integer_le_one₇ _) ?_
  rw [gen_entry, gen_entry, hR, Units.val_mul]
  exact res_mul _ _ (fun i j => hk i j) a b

theorem elem {M : Type} [Group M] {r : G → M} (hr : AutomorphyLiftingStatement.IsHom (Gal L) r) {g x h : G} (hg : g ∈ Gal L) (hx : x ∈ Gal L)
    (hh : h ∈ Gal L) (h1 : r x = 1) (e : ℕ) : r (g * x ^ e * h)⁻¹ = r h⁻¹ * r g⁻¹ := by
  rw [hom_three hr hg hx hh, hom_inv hr hx, h1, inv_one, one_pow, mul_one]

theorem rho_close (𝒢 : PointGaloisData Z) (h𝒢 : 𝒢.Ok) {γ γ' : ℕ → G} (hγ : IsGaloisSequence L γ) (hγ' : IsGaloisSequence L γ') {t : Ql l} (ht : ‖t‖ ≤ 1)
    (hs : ∀ n a b, ‖t * ((((𝒢.θ (γ' n) : (Ol l)ˣ) : Ol l) : Ql l) * (AutomorphyLiftingStatement.gen 𝒢.R₁ (γ' n)).val a b) -
      (((𝒢.θ (γ n) : (Ol l)ˣ) : Ol l) : Ql l) * (AutomorphyLiftingStatement.gen 𝒢.R₁ (γ n)).val a b‖ < 1) :
    ∀ a b, ‖t * (𝒢.ρ γ').val a b - (𝒢.ρ γ).val a b‖ < 1 := by
  intro a b
  obtain ⟨n, h1, h2⟩ := ((h𝒢.res.2.2 γ hγ).and (h𝒢.res.2.2 γ' hγ')).exists
  have e : t * (𝒢.ρ γ').val a b - (𝒢.ρ γ).val a b =
      t * ((𝒢.ρ γ').val a b - (((𝒢.θ (γ' n) : (Ol l)ˣ) : Ol l) : Ql l) * (AutomorphyLiftingStatement.gen 𝒢.R₁ (γ' n)).val a b) +
      (t * ((((𝒢.θ (γ' n) : (Ol l)ˣ) : Ol l) : Ql l) * (AutomorphyLiftingStatement.gen 𝒢.R₁ (γ' n)).val a b) -
        (((𝒢.θ (γ n) : (Ol l)ˣ) : Ol l) : Ql l) * (AutomorphyLiftingStatement.gen 𝒢.R₁ (γ n)).val a b) +
      -((𝒢.ρ γ).val a b - (((𝒢.θ (γ n) : (Ol l)ˣ) : Ol l) : Ql l) * (AutomorphyLiftingStatement.gen 𝒢.R₁ (γ n)).val a b) := by ring
  rw [e]
  refine norm_add_add_lt_one₂ (mul_lt ht (h2 a b)) (hs n a b) ?_
  rw [norm_neg]; exact h1 a b

theorem chi_close (𝒢 : PointGaloisData Z) (h𝒢 : 𝒢.Ok) {γ γ' : ℕ → G} (hγ : IsGaloisSequence L γ) (hγ' : IsGaloisSequence L γ')
    (hn : ∀ n, ‖(((𝒢.χ (γ' n) : (Ol l)ˣ) : Ol l) : Ql l) - (((𝒢.χ (γ n) : (Ol l)ˣ) : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (𝒢.c + 1)) :
    ‖(𝒢.χU γ' : Ql l) - 𝒢.χU γ‖ < 1 := by
  have T := ((h𝒢.chU γ' hγ').sub (h𝒢.chU γ hγ)).norm
  have := le_of_tendsto' T hn
  exact lt_of_le_of_lt this (pow_lt_one₀ (norm_nonneg _) norm_l_lt (Nat.succ_ne_zero _))

end
end RepresentationCharacterCloseness
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace ConjugationCharacterStep
open T SatakeSubmultiset PlaceIndexingDefs TwistCharacterCondition RepresentationCharacterCloseness

theorem conj_eq (c φ x h : G) (e : ℕ) : c * (φ * x ^ e * h)⁻¹ * c⁻¹ = (c * φ * c⁻¹ * (c * x * c⁻¹) ^ e * (c * h * c⁻¹))⁻¹ := by
  rw [conj_pow]; group

theorem conj_inv (c φ : G) : c * φ⁻¹ * c⁻¹ = (c * φ * c⁻¹)⁻¹ := by group

theorem coe_ne {l : ℕ} [Fact l.Prime] {u : (Ol l)ˣ} (h : u ≠ 1) : (((u : Ol l) : Ql l)) ≠ 1 := by
  intro h'
  apply h
  ext
  rw [h']
  simp

theorem unit_norm {l : ℕ} [Fact l.Prime] (u : (Ol l)ˣ) : ‖(((u : Ol l) : Ql l))‖ = 1 :=
  (ResidueOfIntegralElements.isUnit_iff _).1 u.isUnit

theorem zeta_cancel {l : ℕ} [Fact l.Prime] (u v : (Ol l)ˣ) (e : ℕ) :
    (((u : Ol l) : Ql l)) ^ e * (((1 * u⁻¹ ^ e * v : (Ol l)ˣ) : Ol l) : Ql l) = (((v : Ol l) : Ql l)) := by
  have h : u ^ e * (1 * u⁻¹ ^ e * v) = v := by group
  conv_rhs => rw [← h]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, one_mul]
  push_cast
  ring

theorem chi_step {l : ℕ} [Fact l.Prime] {c : ℕ} {a b : (Ol l)ˣ}
    (h : ‖(((a * b⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ ≤ ‖(l : Ql l)‖ ^ (c + 1)) :
    ‖(((a : Ol l) : Ql l)) - (((b : Ol l) : Ql l))‖ ≤ ‖(l : Ql l)‖ ^ (c + 1) := by
  have ha : (((a : Ol l) : Ql l)) = (((b : Ol l) : Ql l)) * (((a * b⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) := by
    conv_lhs => rw [show a = b * (a * b⁻¹) by rw [mul_comm a b⁻¹, mul_inv_cancel_left]]
    simp only [Units.val_mul]
    push_cast
    ring
  rw [ha, ← mul_sub_one, norm_mul, unit_norm, one_mul]
  exact h

theorem not_mem_modulus_of_not_mem_Sn [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {U : Ultrafilter ℕ} {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} (𝒢 : PointGaloisData Z) {n : ℕ} {w : Pl L} (h : w ∉ F.PlacesWithAuxiliary n) :
    w ∉ modulusPlaces 𝒢 := fun hT => h (by
  unfold UnitaryHeckeFrame.PlacesWithAuxiliary WeightedShifting.addTaylorWilesPlaces
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_of_mem_erase hT)))

end ConjugationCharacterStep
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TwistChoiceExistence
open T SatakeSubmultiset PlaceIndexingDefs TwistCharacterCondition RepresentationCharacterCloseness ConjugationCharacterStep

theorem twChoice_of (hX : SxX) (hM : SxM) (hO : PlacesOverPrimeMemSn) (hI : PlacesHaveRankIndex) (hPE : T.PrincipalSplitPrimeExists) (hRF : T.RayClassFieldExists) :
    TwistChoiceDefs.TwChoice := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 d w φ hw
  obtain ⟨x, hxL, ⟨P, hP, hxI⟩, hθx, hχx, hRx, hRy, hζ⟩ := hX l E L q U F Z hF hZ hB 𝒢 h𝒢
  obtain ⟨M, hMf, hMp⟩ := hM l E L q U F Z hF hZ hB 𝒢 h𝒢
  have hcx := h𝒢.base.2.2.2
  have hO := hO l E L q U F Z hF hZ hB 𝒢 h𝒢
  have hI := hI l E L q U F Z hF hZ hB 𝒢 h𝒢
  have hyL : 𝒢.cx * x * 𝒢.cx⁻¹ ∈ Gal L := FrobeniusSequenceUnitNorms.complexConj_conj_mem_gal₂ hcx hxL
  have hφL : ∀ n, φ n ∈ Gal L := fun n => by obtain ⟨P, -, hP⟩ := (hw n).2; exact hP.1
  have hWn : ∀ n, w n ∉ F.PlacesWithAuxiliary n ∧ cP (w n) ≠ w n ∧ UnitarySimilitudeShimura.SplitE 𝒢.E₀ (w n) ∧
      ¬ l ^ (𝒢.c + 1) ∣ Ideal.absNorm (w n).asIdeal ^ 2 - 1 := fun n => (hw n).1
  refine ⟨(((𝒢.θ (𝒢.cx * x * 𝒢.cx⁻¹) : (Ol l)ˣ) : Ol l) : Ql l), ?_, coe_ne hζ, fun e => ?_⟩
  · have := congrArg (fun t : (Ol l)ˣ => (((t : Ol l) : Ql l))) (h𝒢.th.2.2.2.2.2.2.1 _ hyL)
    simpa using this
  have hC := (hPE hRF L 𝒢.E₀ h𝒢.base.1).1
  have hN : ∀ n, ∃ N, IsRay (modulusPlaces 𝒢) (d n) N := fun n => hRF L (modulusPlaces 𝒢) (d n)
  choose N hN using hN
  have hxN : ∀ n, x ∈ Gal (N n) := fun n => (hN n).2.1 (cP 𝒢.q₂) P (by simp [modulusPlaces]) hP ⟨hxI, hxL⟩
  have := hMf
  have hc : ∀ n, ∃ w' φ' h, w' ∉ F.PlacesWithAuxiliary n ∧ cP w' ≠ w' ∧ UnitarySimilitudeShimura.SplitE 𝒢.E₀ w' ∧ FrAt w' φ' ∧ h ∈ Gal L ∧ h ∈ Gal M ∧
      h ∈ Gal (N n) ∧ φ' = φ n * x ^ e * h := fun n => by
    have := (hN n).1
    exact RayRelationFrobeniusChoice.choose_in hC (F.PlacesWithAuxiliary n) (mul_mem (hφL n) (pow_mem hxL e)) M (N n)
  choose w' φ' h hZ' hc' hs' hF' hhL hhM hhN hφ' using hc
  have hφ'L : ∀ n, φ' n ∈ Gal L := fun n => by obtain ⟨P, -, hP⟩ := hF' n; exact hP.1
  have hMh : ∀ n, _ := fun n => hMp (h n)⁻¹ (inv_mem (hhL n)) (inv_mem (hhM n))
  have hχn : ∀ n, ‖(((𝒢.χ (φ' n)⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) - (((𝒢.χ (φ n)⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)‖ ≤
      ‖(l : Ql l)‖ ^ (𝒢.c + 1) := fun n => by
    have e1 : 𝒢.χ (φ' n)⁻¹ = 𝒢.χ (h n)⁻¹ * 𝒢.χ (φ n)⁻¹ := by
      rw [hφ' n]; exact elem h𝒢.chi.1 (hφL n) hxL (hhL n) hχx e
    apply chi_step
    have e2 : 𝒢.χ (φ' n)⁻¹ * (𝒢.χ (φ n)⁻¹)⁻¹ = 𝒢.χ (h n)⁻¹ := by rw [e1, mul_inv_cancel_right]
    rw [e2]; exact (hMh n).2.2.1
  have one_le : ∀ (k : ℕ) (u : (Ol l)ˣ), (k : Ql l) = (((u : Ol l) : Ql l)) → 1 ≤ k := fun k u hk => by
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    have := unit_norm u
    rw [← hk, h0] at this
    simp at this
  have hW' : ∀ n, w' n ∈ 𝒢.W n := fun n => by
    refine ⟨hZ' n, hc' n, hs' n, ?_⟩
    have h1 := h𝒢.chi.2.2 (w n) (φ n) (hO n (w n) (hWn n).1) (hw n).2
    have h2 := h𝒢.chi.2.2 (w' n) (φ' n) (hO n (w' n) (hZ' n)) (hF' n)
    have k1 : ((Ideal.absNorm (w n).asIdeal : ℕ) : Ql l) = (((𝒢.χ (φ n)⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) := by
      rw [h1]; simp
    have k2 : ((Ideal.absNorm (w' n).asIdeal : ℕ) : Ql l) = (((𝒢.χ (φ' n)⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) := by
      rw [h2]; simp
    exact w_cond (norm_coe_integer_le_one₇ _) (norm_coe_integer_le_one₇ _) k1 k2 (one_le _ _ k1) (one_le _ _ k2) (by rw [norm_sub_rev]; exact hχn n)
      (hWn n).2.2.2
  choose i' hi' using fun n => hI n (w' n) (hW' n)
  have hγ : ∀ n, ∃ γ : Lˣ, IsPrincipalWithDivisor (modulusPlaces 𝒢) (d n) 1 (Finsupp.single (w' n) 1 - Finsupp.single (w n) 1) γ := fun n => by
    refine RayRelationFrobeniusChoice.ray_pair (hN n) ⟨not_mem_modulus_of_not_mem_Sn 𝒢 (hWn n).1, (hw n).2⟩ ⟨not_mem_modulus_of_not_mem_Sn 𝒢 (hZ' n), hF' n⟩ ?_
    have := (hN n).2.2.2.1 (φ n) (hφL n) (x ^ e * h n)
      (Subgroup.mem_inf.2 ⟨mul_mem (pow_mem hxL e) (hhL n), mul_mem (pow_mem (hxN n) e) (hhN n)⟩)
    rw [hφ' n]; simpa [mul_assoc] using this
  choose γ hγ using hγ
  refine ⟨w', φ', i', γ, fun n => ⟨hW' n, hF' n, hi' n⟩, hγ, ?_, ?_, ?_⟩
  · exact chi_close 𝒢 h𝒢 (γ := fun n => (φ n)⁻¹) (γ' := fun n => (φ' n)⁻¹) (fun n => inv_mem (hφL n))
      (fun n => inv_mem (hφ'L n)) hχn
  · have := rho_close 𝒢 h𝒢 (γ := fun n => (φ n)⁻¹) (γ' := fun n => (φ' n)⁻¹) (fun n => inv_mem (hφL n))
      (fun n => inv_mem (hφ'L n)) (t := 1) (by simp) (fun n a b => step 𝒢.θ 𝒢.R₁ (k := (h n)⁻¹) (by simp)
        (by rw [one_mul, hφ' n, elem h𝒢.th.2.2.2.2.1 (hφL n) hxL (hhL n) hθx e, (hMh n).1, one_mul])
        (by rw [hφ' n]; exact elem h𝒢.res.1.1 (hφL n) hxL (hhL n) hRx e) (hMh n).2.2.2.2.1 a b)
    simpa using this
  · have hψ : ∀ n, 𝒢.cx * φ n * 𝒢.cx⁻¹ ∈ Gal L := fun n => FrobeniusSequenceUnitNorms.complexConj_conj_mem_gal₂ hcx (hφL n)
    have hk : ∀ n, 𝒢.cx * h n * 𝒢.cx⁻¹ ∈ Gal L := fun n => FrobeniusSequenceUnitNorms.complexConj_conj_mem_gal₂ hcx (hhL n)
    have hθ' : ∀ n, 𝒢.θ (𝒢.cx * (φ' n)⁻¹ * 𝒢.cx⁻¹) =
        1 * (𝒢.θ (𝒢.cx * x * 𝒢.cx⁻¹))⁻¹ ^ e * 𝒢.θ (𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹) := fun n => by
      rw [hφ' n, conj_eq, hom_three h𝒢.th.2.2.2.2.1 (hψ n) hyL (hk n), hom_inv h𝒢.th.2.2.2.2.1 hyL, ← conj_inv,
        ← conj_inv, (hMh n).2.1]
    have hR' : ∀ n, 𝒢.R₁ (𝒢.cx * (φ' n)⁻¹ * 𝒢.cx⁻¹) = 𝒢.R₁ (𝒢.cx * (h n)⁻¹ * 𝒢.cx⁻¹) * 𝒢.R₁ (𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹) :=
      fun n => by
        rw [hφ' n, conj_eq, elem h𝒢.res.1.1 (hψ n) hyL (hk n) hRy e, ← conj_inv, ← conj_inv]
    exact rho_close 𝒢 h𝒢 (γ := fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹) (γ' := fun n => 𝒢.cx * (φ' n)⁻¹ * 𝒢.cx⁻¹)
      (fun n => FrobeniusSequenceUnitNorms.complexConj_conj_mem_gal₂ hcx (inv_mem (hφL n))) (fun n => FrobeniusSequenceUnitNorms.complexConj_conj_mem_gal₂ hcx (inv_mem (hφ'L n)))
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_coe_integer_le_one₇ _))
      (fun n a b => step 𝒢.θ 𝒢.R₁ (k := 𝒢.cx * (h n)⁻¹ * 𝒢.cx⁻¹) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_coe_integer_le_one₇ _))
        (by rw [hθ' n]; exact zeta_cancel _ _ e) (hR' n) (hMh n).2.2.2.2.2 a b)

end TwistChoiceExistence
end Classicality
end
end
section

noncomputable section
namespace Classicality

theorem twChoice_holds (hX : PlaceIndexingDefs.SxX) (hM : PlaceIndexingDefs.SxM) (hO : PlaceIndexingDefs.PlacesOverPrimeMemSn) (hI : PlaceIndexingDefs.PlacesHaveRankIndex)
    (hPE : T.PrincipalSplitPrimeExists) (hRF : T.RayClassFieldExists) : TwistChoiceDefs.TwChoice :=
  TwistChoiceExistence.twChoice_of hX hM hO hI hPE hRF

end Classicality

end
end
section

open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality
namespace PlaceOutsideAuxiliarySet

theorem notLam {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ}
    {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U} (hd : IsDbl Λ Λ₂) (S : Finset (Pl L)) (n : ℕ) (w : Pl L)
    (hw : w ∉ WeightedShifting.addTaylorWilesPlaces S (Λ.w n)) (a : Fin (q + q)) : w ≠ Λ₂.w n a := by
  intro h
  apply hw
  refine Fin.addCases (fun i h => ?_) (fun i h => ?_) a h
  · obtain ⟨e, -⟩ := hd.fst n i
    rw [h, ← e]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · obtain ⟨e, -⟩ := hd.snd n i
    rw [h, ← e]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

end PlaceOutsideAuxiliarySet

theorem placesOverPrimeMemSn_holds : PlaceIndexingDefs.PlacesOverPrimeMemSn := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 n w hw hl
  exact hw ((placesOverPrimeInLevel_holds l E L q U F Z hF hZ hB 𝒢 h𝒢).1 n hl)

theorem placesHaveRankIndex_holds : PlaceIndexingDefs.PlacesHaveRankIndex := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 n w hw
  obtain ⟨hwS, hcw, -, -⟩ := hw
  have hS : w ∉ F.S := fun h => hwS (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  exact hF.all₂ n w Rank.r true hS hcw (PlaceOutsideAuxiliarySet.notLam hF.dbl F.S n w hwS) le_rfl

end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (rationalToAdelicGL₅ prodGL localComponentGL localToAdelicGL)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace AuxiliaryPlaceUniformizer
open T UnitTorsionStatements CentralUnitDefs SatakeSubmultiset ScalarNearOneLevel LocalComponentDiagonalMembership
section
set_option linter.unusedSectionVars false
variable {L : Fld} [NumberField L] [IsCMField L]
theorem n1 {v : Pl L} (P : Fv L v) (h : ‖P - 1‖ < 1) : ‖P‖ = 1 := by
  have h1 : ‖(1 : Fv L v)‖ ≠ ‖P - 1‖ := by rw [norm_one]; exact ne_of_gt h
  have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1
  rw [add_sub_cancel, norm_one] at h2
  rw [h2]; exact max_eq_left h.le
theorem unif_lt (v : Pl L) : ‖(SymplecticTransfer.unif v : Fv L v)‖ < 1 := by
  rw [SymplecticTransfer.norm_unif]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v)
theorem norm_at {T : Finset (Pl L)} {e : Pl L → ℕ} {d : Pl L →₀ ℤ} {γ : Lˣ} (h : IsPrincipalWithDivisor T e 1 d γ) (v : Pl L)
    (hv : v ∈ T → 1 ≤ e v ∧ d v = 0) : ‖algebraMap L (Fv L v) γ‖ = ‖(SymplecticTransfer.unif v : Fv L v)‖ ^ d v := by
  by_cases hT : v ∈ T
  · obtain ⟨h1, h0⟩ := hv hT
    rw [h0, zpow_zero]
    have := h.1 v hT
    rw [Pi.one_apply, inv_one, Units.val_one, mul_one] at this
    exact n1 _ (this.trans_lt (pow_lt_one₀ (norm_nonneg _) (unif_lt v) (by omega)))
  · exact h.2 v hT
theorem norm_mul_inv_unif_pow_eq_one {v : Pl L} (π : (Fv L v)ˣ) (hπ : ‖(π : Fv L v)‖ = ‖(SymplecticTransfer.unif v : Fv L v)‖) (γ : Lˣ) (a : ℤ)
    (h : ‖algebraMap L (Fv L v) γ‖ = ‖(SymplecticTransfer.unif v : Fv L v)‖ ^ a) :
    ‖((Units.map (algebraMap L (Fv L v)).toMonoidHom γ * (π ^ a)⁻¹ : (Fv L v)ˣ) : Fv L v)‖ = 1 := by
  rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, Units.val_zpow_eq_zpow_val, norm_zpow, hπ]
  show ‖algebraMap L (Fv L v) γ‖ * _ = 1
  rw [h]; exact mul_inv_cancel₀ (zpow_ne_zero _ (norm_ne_zero_iff.2 (SymplecticTransfer.unif v).ne_zero))
theorem norm_pi {v : Pl L} {π : (Fv L v)ˣ} (h : TameTaylorWilesSystems.Unif π) : ‖(π : Fv L v)‖ = ‖(SymplecticTransfer.unif v : Fv L v)‖ := by
  rw [SymplecticTransfer.norm_of_val v h, SymplecticTransfer.norm_unif, zpow_neg_one]
end
section
set_option linter.unusedSectionVars false
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {𝒢 : PointGaloisData Z}
theorem double_place_mem_Sn (hD : IsDbl F.Λ F.Λ₂) (n : ℕ) (i : Fin (q + q)) : F.Λ₂.w n i ∈ F.PlacesWithAuxiliary n := by
  induction i using Fin.addCases with
  | left a =>
    obtain ⟨h, -⟩ := hD.fst n a
    rw [← h]; simp [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces]
  | right a =>
    obtain ⟨h, -⟩ := hD.snd n a
    rw [← h]; simp [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces]
theorem jAt [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (h𝒢 : 𝒢.Ok) {ex : Pl L → ℕ}
    (hnear : ∀ v (u : (Fv L v)ˣ), ‖u.val - 1‖ ≤ ‖(SymplecticTransfer.unif v).val‖ ^ ex v → Matrix.GeneralLinearGroup.scalar (Fin Rank.r) u ∈ F.J v)
    {e : Pl L → ℕ} (he : ∀ v, v ∉ UnitaryTraceFormula.ovP L l → e v = ex v + 1) {d : Pl L →₀ ℤ} {γ : Lˣ} (hP : IsPrincipalWithDivisor (modulusPlaces 𝒢) e 1 d γ)
    (v : Pl L) (hv : v ∉ UnitaryTraceFormula.ovP L l) (h0 : v ∈ F.S → d v = 0) :
    Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (Units.map (algebraMap L (Fv L v)).toMonoidHom γ * (SymplecticTransfer.unif v ^ d v)⁻¹) ∈ F.J v := by
  by_cases hS : v ∈ F.S
  · rw [h0 hS, zpow_zero, inv_one, mul_one]
    by_cases hq : v = cP 𝒢.q₂
    · subst hq
      apply h𝒢.q2.2.2.2
      refine ⟨algebraMap L _ (γ : L), ?_, rfl⟩
      have := hP.2 (cP 𝒢.q₂) (by simp [modulusPlaces])
      rwa [h0 hS, zpow_zero] at this
    · have hT : v ∈ modulusPlaces 𝒢 := Finset.mem_erase.2 ⟨hq, hS⟩
      apply hnear
      have := hP.1 v hT
      rw [Pi.one_apply, inv_one, Units.val_one, mul_one, he v hv] at this
      exact this.trans (pow_le_pow_of_le_one (norm_nonneg _) (unif_lt v).le (Nat.le_succ _))
  · rw [hF.lev.good.off v hS]
    apply sc_K
    have hT : v ∉ modulusPlaces 𝒢 := fun h => hS (Finset.mem_of_mem_erase h)
    exact norm_mul_inv_unif_pow_eq_one _ rfl γ (d v) (hP.2 v hT)
end
end AuxiliaryPlaceUniformizer
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (rationalToAdelicGL₅ prodGL localComponentGL localToAdelicGL)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriComponentLimit
open T UnitTorsionStatements CentralUnitDefs SatakeSubmultiset ScalarUnitMatrixComponents AuxiliaryPlaceUniformizer
section
set_option linter.unusedSectionVars false
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)}
def yb (pv : Lc.V → Pl L) (v : Lc.V) (b : Bool) (γ : Lˣ) : Fv L (pv v) :=
  algebraMap L _ (if b then star ((γ⁻¹ : Lˣ) : L) else (γ : L))
theorem jG_ratGL_scE_eq_scalar_yb (𝒢 : Glob Lc pv κ) (γ : Lˣ) (v : Lc.V) (b : Bool) :
    (𝒢.jG (rationalToAdelicGL₅ L Rank.r (scE γ)) (v, b)).val = Matrix.scalar (Fin Rank.r) ((κ v).symm (yb pv v b γ)) := by
  cases b
  · exact jG_ratGL_scE_false 𝒢 γ v
  · refine Matrix.ext fun i j => ?_
    apply (κ v).injective
    rw [UnitaryCusps.SiegelParabolicBlockCalculus.map_leviComponent_true_apply, inv_rat, cmp_val, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp only [if_true, RingEquiv.apply_symm_apply]
      exact AutomorphicCohomology.IntegralHermitianFactorization.cL_alg (UnitaryLift.conjPlace_conjPlace₆ (pv v)) ((γ⁻¹ : Lˣ) : L)
    · have h' : ¬ j.rev = i.rev := fun h'' => h (Fin.rev_inj.1 h'').symm
      rw [if_neg h, if_neg h', map_zero, map_zero]
theorem localComponent_inv₃ (v : Lc.V) (b : Bool) (γ : Lˣ) : yb pv v b γ⁻¹ = (yb pv v b γ)⁻¹ := by
  unfold yb; cases b <;> simp [map_inv₀]
theorem norm_yb_sub_one_le {T : Finset (Pl L)} {e : Pl L → ℕ} {d : Pl L →₀ ℤ} {γ : Lˣ} (hP : IsPrincipalWithDivisor T e 1 d γ) (v : Lc.V) (N : ℕ)
    (h1 : pv v ∈ T) (h2 : cP (pv v) ∈ T) (he1 : e (pv v) = N) (he2 : e (cP (pv v)) = N) (hN : 1 ≤ N) (b : Bool) :
    ‖yb pv v b γ - 1‖ ≤ ‖(SymplecticTransfer.unif (pv v) : Fv L (pv v))‖ ^ N := by
  have key : ∀ w ∈ T, e w = N → ‖algebraMap L (Fv L w) γ - 1‖ ≤ ‖(SymplecticTransfer.unif w : Fv L w)‖ ^ N := fun w hw hew => by
    have := hP.1 w hw
    rwa [Pi.one_apply, inv_one, Units.val_one, mul_one, hew] at this
  cases b
  · exact key _ h1 he1
  · have hc := AutomorphicCohomology.IntegralHermitianFactorization.cL_alg (UnitaryLift.conjPlace_conjPlace₆ (pv v)) ((γ⁻¹ : Lˣ) : L)
    have hy : yb pv v true γ - 1 = UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ (pv v)) (algebraMap L (Fv L (cP (pv v))) ((γ⁻¹ : Lˣ) : L) - 1) := by
      rw [map_sub, map_one]; unfold yb; rw [if_pos rfl]; exact congrArg (· - 1) hc.symm
    have hk := key _ h2 he2
    have hg1 : ‖algebraMap L (Fv L (cP (pv v))) (γ : L)‖ = 1 :=
      n1 _ (hk.trans_lt (pow_lt_one₀ (norm_nonneg _) (unif_lt _) (by omega)))
    have h0 : algebraMap L (Fv L (cP (pv v))) (γ : L) ≠ 0 := by rw [← norm_ne_zero_iff, hg1]; exact one_ne_zero
    have hi : algebraMap L (Fv L (cP (pv v))) ((γ⁻¹ : Lˣ) : L) - 1 =
        (algebraMap L (Fv L (cP (pv v))) (γ : L))⁻¹ * -(algebraMap L (Fv L (cP (pv v))) (γ : L) - 1) := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, mul_neg, mul_sub, inv_mul_cancel₀ h0, mul_one, neg_sub]
    rw [hy, UnitaryLift.norm_cL, hi, norm_mul, norm_inv, hg1, inv_one, one_mul, norm_neg, SymplecticTransfer.norm_unif, ← UnitaryLift.residueCard_conjPlace₅, ← SymplecticTransfer.norm_unif]
    exact hk
end
section
set_option linter.unusedSectionVars false
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}
theorem exA : ∃ A : ℕ, 1 ≤ A ∧ ∀ v : F.Lc.V, ‖(SymplecticTransfer.unif (F.pv v) : Fv L (F.pv v))‖ ^ A ≤ ‖F.κ v (F.Lc.ϖ v)‖ := by
  have h : ∀ v : F.Lc.V, ∃ a : ℕ, ‖(SymplecticTransfer.unif (F.pv v) : Fv L (F.pv v))‖ ^ a < ‖F.κ v (F.Lc.ϖ v)‖ := fun v =>
    exists_pow_lt_of_lt_one (norm_pos_iff.2 ((map_ne_zero _).2 (Units.ne_zero _))) (unif_lt _)
  choose a ha using h
  refine ⟨1 + ∑ v, a v, by omega, fun v => le_trans (pow_le_pow_of_le_one (norm_nonneg _) (unif_lt _).le ?_) (ha v).le⟩
  have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  omega
theorem symm_mem_integers_of_norm_le_one [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (v : F.Lc.V) (y : Fv L (F.pv v)) (hy : ‖y‖ ≤ 1) :
    (F.κ v).symm y ∈ F.Lc.Ov v :=
  (hF.loc.int v _).2 (by rw [RingEquiv.apply_symm_apply]; exact Valued.toNormedField.norm_le_one_iff.1 hy)
theorem val_ι [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (γ : Lˣ) (v : F.Lc.dbl.V) :
    (F.PG.ι (scE γ) v).val = Matrix.scalar (Fin Rank.r) ((F.κ v.1).symm (yb F.pv v.1 v.2 γ)) := by
  rw [hF.generalLinearAtP₂.iot]; exact jG_ratGL_scE_eq_scalar_yb F.Gl γ v.1 v.2
theorem scalar_mem_level_of_norm_eq_one [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (γ : Lˣ) (h : ∀ (v : F.Lc.V) b, ‖yb F.pv v b γ‖ = 1) :
    F.PG.ι (scE γ) ∈ F.PG.K := by
  rw [hF.kg.1]
  apply Subgroup.subset_closure
  have hinv : (F.PG.ι (scE γ))⁻¹ = F.PG.ι (scE γ⁻¹) := by
    rw [← map_inv]; congr 1
  intro v i j
  have hv : ((F.PG.ι (scE γ) v)⁻¹).val = Matrix.scalar (Fin Rank.r) ((F.κ v.1).symm (yb F.pv v.1 v.2 γ⁻¹)) := by
    rw [← val_ι hF γ⁻¹ v, ← hinv]; rfl
  rw [hv, val_ι hF γ v, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  refine ⟨?_, ?_, fun hji => ?_⟩
  · split_ifs
    · exact symm_mem_integers_of_norm_le_one hF _ _ (h _ _).le
    · exact zero_mem _
  · split_ifs
    · exact symm_mem_integers_of_norm_le_one hF _ _ (by rw [localComponent_inv₃, norm_inv, h, inv_one])
    · exact zero_mem _
  · rw [if_neg (ne_of_gt hji), zero_mul]; exact zero_mem _
theorem lim_of [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (A : ℕ)
    (hAk : ∀ v : F.Lc.V, ‖(SymplecticTransfer.unif (F.pv v) : Fv L (F.pv v))‖ ^ A ≤ ‖F.κ v (F.Lc.ϖ v)‖) (γ : ℕ → Lˣ)
    (hnr : ∀ n (v : F.Lc.V) b, ‖yb F.pv v b (γ n) - 1‖ ≤ ‖(SymplecticTransfer.unif (F.pv v) : Fv L (F.pv v))‖ ^ (A * (n + 1))) :
    ScLim U (fun n => F.PG.ι (scE (γ n))) 1 := by
  refine ⟨fun n v => (F.κ v.1).symm (yb F.pv v.1 v.2 (γ n)), fun n v => val_ι hF (γ n) v, fun k => ?_⟩
  have hk : ∀ᶠ n in (U : Filter ℕ), k ≤ n := hF.cof (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop k)
  filter_upwards [hk] with n hn
  rintro ⟨v, b⟩
  have hp : 0 < ‖F.κ v (F.Lc.ϖ v)‖ := norm_pos_iff.2 ((map_ne_zero _).2 (Units.ne_zero _))
  refine (hF.loc.int v _).2 (Valued.toNormedField.norm_le_one_iff.1 ?_)
  simp only [map_mul, map_sub, RingEquiv.apply_symm_apply, Pi.one_apply, Units.val_one, map_one, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, map_pow, map_inv₀, norm_mul, norm_pow, norm_inv]
  rw [inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos hp k)]
  calc _ ≤ ‖(SymplecticTransfer.unif (F.pv v) : Fv L (F.pv v))‖ ^ (A * (n + 1)) := hnr n v b
    _ ≤ ‖(SymplecticTransfer.unif (F.pv v) : Fv L (F.pv v))‖ ^ (A * k) := pow_le_pow_of_le_one (norm_nonneg _) (unif_lt _).le (by nlinarith)
    _ = (‖(SymplecticTransfer.unif (F.pv v) : Fv L (F.pv v))‖ ^ A) ^ k := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (hAk v) k
end
end IwahoriComponentLimit
end Classicality
end
end
