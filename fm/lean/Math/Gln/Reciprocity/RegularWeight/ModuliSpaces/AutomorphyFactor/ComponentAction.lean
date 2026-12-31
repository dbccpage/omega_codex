import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CoverContext
import Gln.Reciprocity.RegularWeight.RealGroups.UnitaryDomain.HolomorphicUniformisation
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.HolomorphicSections
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabiliserUnit
import Gln.Functoriality.SmallRank.Analysis.SeveralComplexVariables.SchwarzPick
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.MajorantPositivity
import Gln.Reciprocity.RegularWeight.RealGroups.UnitaryDomain.BorelElements
import Gln.Functoriality.SmallRank.Lattices.Minkowski.CovolumeNoShortVectors
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.ChartData
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open _root_.IwahoriModel
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
open _root_.UnitaryCusps
open _root_.UniformisedCompactification (Cor)
theorem changeFrame_one {F : Type} [Field F] [NumberField F] [IsCMField F] (Z : UnitaryCusps.InfiniteFrame F) : UnitaryCusps.changeFrame₂ Z (fun _ => 1) = Z := by funext w; simp [UnitaryCusps.changeFrame₂]
theorem detProd_one_ne_zero {F : Type} [Field F] [NumberField F] [IsCMField F] : UnitaryCusps.placeDetProduct (fun _ => (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : UnitaryCusps.PlacewiseMatrix F) ≠ 0 := by simp [UnitaryCusps.placeDetProduct]
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i i' : IwahoriModel.SG.Lev c.D}
  {R : Type} [CommRing R] [Algebra R ℂ] {s₀ : 𝓞 c.k →+* R}
theorem groupEquiv_val_inv (δ : c.D.G) : (c.eG δ⁻¹).1 = ((c.eG δ).1)⁻¹ := by rw [map_inv]; rfl
theorem groupEquiv_val_mul (δ δ' : c.D.G) : (c.eG (δ * δ')).1 = (c.eG δ).1 * (c.eG δ').1 := by rw [map_mul]; rfl
theorem gam_le {J : Type} {xj : J → GUa F} {Δ : Type} [Group Δ] {π : i.K →* Δ} (hπ : Function.Surjective π)
    (hKK : i'.K ≤ i.K) {Γ : J → Subgroup (GL (UnitaryLift.EvenUnitaryIndex Rank.r) F)}
    (hΓ : ∀ j (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F), γ ∈ Γ j ↔ γ ∈ GUq F ∧ ∃ k ∈ Kof c i, rationalToAdelicGL₂ γ * (xj j).1 = (xj j).1 * k.1)
    (m : ComponentIndex xj π) (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F)
    (h : γ ∈ GUq F ∧ ∃ k ∈ Kof c i', rationalToAdelicGL₂ γ * (xRep xj hπ m).1 = (xRep xj hπ m).1 * k.1) : γ ∈ Γ m.1 := by
  obtain ⟨hγ, k, ⟨k1, hk1, rfl⟩, he⟩ := h
  obtain ⟨kk, hkk, hkke⟩ := eKh_mem c i (kapRep xj hπ m * ⟨k1, hKK hk1⟩ * (kapRep xj hπ m)⁻¹)
  refine (hΓ m.1 γ).2 ⟨hγ, kk, hkk, ?_⟩
  rw [xRep_val] at he
  have e2 : rationalToAdelicGL₂ γ = (xj m.1).1 * levelToAdelicMatrix c i (kapRep xj hπ m) * (c.eG.toMonoidHom k1).1 * (levelToAdelicMatrix c i (kapRep xj hπ m))⁻¹ *
      (xj m.1).1⁻¹ := by rw [← he]; group
  rw [hkke, map_mul, map_mul, map_inv, e2, show levelToAdelicMatrix c i ⟨k1, hKK hk1⟩ = (c.eG.toMonoidHom k1).1 from rfl]
  group

theorem act_clause (ui : UnIff) (us : UniformisationSurjective) (en : IwahoriModel.SG.Entry) (lc : IwahoriModel.SG.LevelStructureCalculus)
    (hsC : (algebraMap R ℂ).comp s₀ = c.sC) (hψ : Function.Injective (algebraMap R ℂ)) (hok' : i'.Ok s₀)
    {S : IwahoriModel.SG.Sh i s₀} {S' : IwahoriModel.SG.Sh i' s₀}
    {ω : UnitaryShimuraModels.Coc S.X} {l : ℕ} {cor : UniformisedCompactification.Cor l S.f ω} (e : cor.Y ≅ S'.X) {π : i.K →* cor.Δ}
    (hπ : Function.Surjective π) (hker : ∀ x, π x = 1 ↔ x.1 ∈ i'.K) (hKK : i'.K ≤ i.K) {δ : c.D.G}
    (hKδ : ∀ k ∈ i'.K, δ⁻¹ * k * δ ∈ i.K)
    (hσ : ∀ x : i.K, IwahoriModel.SG.HeckePointDescription S' S' (x.1⁻¹) (e.inv ≫ cor.σ (π x) ≫ e.hom))
    (hΔ' : ∀ x : i.K, δ⁻¹ * x.1 * δ ∈ i.K → π x ∈ cor.Δ')
    {XC : EtaleCohomologyTheory.SmallScheme₂} {fC : XC ⟶ Sp ℂ} {b : XC ⟶ S.X} (u : UnitaryCusps.Unif F fC ω b) (xj : u.J → GUa F) (j : u.J)
    (hΓ : ∀ j (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F), γ ∈ u.Γ j ↔ γ ∈ GUq F ∧ ∃ k ∈ Kof c i, rationalToAdelicGL₂ γ * (xj j).1 = (xj j).1 * k.1)
    {g' a : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} {one : Fin Rank.r} (hδ : (c.eG δ).1 = ((xj j).1)⁻¹ * rationalToAdelicGL₂ a⁻¹ * (xj j).1)
    (hcusp : ∀ γ ∈ u.Γ j, (∀ v, γ.val *ᵥ v ∈ UnitaryCusps.cuspSubspace g' one ↔ v ∈ UnitaryCusps.cuspSubspace g' one) →
      ∃ k ∈ Kof c i, rationalToAdelicGL₂ (a * γ * a⁻¹) * (xj j).1 = (xj j).1 * k.1)
    {YC : EtaleCohomologyTheory.SmallScheme₂} {gC : YC ⟶ Sp ℂ} (b' : YC ⟶ cor.Y) (u' : UnitaryCusps.Unif F gC ω (b' ≫ cor.p₁))
    (eJ : u'.J ≃ ComponentIndex xj π)
    (hpt' : ∀ m Z, UnitaryCusps.IsNeg Z → IsUniformisedPoint c S' (algebraMap R ℂ) Z (xRep xj hπ (eJ m)) (u'.π m Z ≫ b' ≫ e.hom))
    (hΓ' : ∀ m (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F), γ ∈ u'.Γ m ↔
      γ ∈ GUq F ∧ ∃ k ∈ Kof c i', rationalToAdelicGL₂ γ * (xRep xj hπ (eJ m)).1 = (xRep xj hπ (eJ m)).1 * k.1) :
    ∀ d : cor.Δ, (∃ m, m ≠ eJ.symm ⟨j, Quotient.mk _ 1⟩ ∧ ∃ γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F, UnitaryCusps.IsUni γ ∧ ∀ Z, UnitaryCusps.IsNeg Z →
        u'.π (eJ.symm ⟨j, Quotient.mk _ 1⟩) Z ≫ b' ≫ cor.σ d = u'.π m (UnitaryCusps.actF γ.val Z) ≫ b') ∨
      ∃ γ ∈ u.Γ j, (∀ Z, UnitaryCusps.IsNeg Z → u'.π (eJ.symm ⟨j, Quotient.mk _ 1⟩) Z ≫ b' ≫ cor.σ d =
          u'.π (eJ.symm ⟨j, Quotient.mk _ 1⟩) (UnitaryCusps.actF γ.val Z) ≫ b') ∧
        ((∃ γ' ∈ u'.Γ (eJ.symm ⟨j, Quotient.mk _ 1⟩), ∀ v, (γ' * γ).val *ᵥ v ∈ UnitaryCusps.cuspSubspace g' one ↔
          v ∈ UnitaryCusps.cuspSubspace g' one) → d ∈ cor.Δ') := by
  intro d
  obtain ⟨k0, rfl⟩ := hπ d
  obtain ⟨m, hm1, h1, hh1, t, ht, hk0⟩ := decomp xj hπ hker j k0⁻¹
  obtain ⟨γ1, hγ1, e1⟩ := (mem_levelRationalStabilizer xj).1 hh1
  have hγΓ : γ1 ∈ u.Γ j := by
    obtain ⟨kk, hkk, hkke⟩ := eKh_mem c i h1
    refine (hΓ j γ1).2 ⟨hγ1, kk, hkk, ?_⟩
    rw [hkke, e1]; group
  have hinv : γ1⁻¹ ∈ u.Γ j := inv_mem hγΓ
  have huni : UnitaryCusps.IsUni γ1⁻¹ := (u.ari j).uni _ hinv
  have hx1 : xRep xj hπ (eJ (eJ.symm ⟨j, Quotient.mk _ 1⟩)) = xj j := by rw [Equiv.apply_symm_apply, xRep_mk_one]
  have hpoint : ∀ Z, UnitaryCusps.IsNeg Z → u'.π (eJ.symm ⟨j, Quotient.mk _ 1⟩) Z ≫ b' ≫ cor.σ (π k0) =
      u'.π (eJ.symm m) (UnitaryCusps.actF γ1⁻¹.val Z) ≫ b' := by
    intro Z hZ
    rw [← cancel_mono e.hom]
    have hZ1 := UnitaryCusps.SectionsAsForms.neg_act huni hZ
    have A := img_pt ui us en hsC hψ (hσ k0) hZ (hpt' (eJ.symm ⟨j, Quotient.mk _ 1⟩) Z hZ)
    have B := hpt' (eJ.symm m) _ hZ1
    rw [Equiv.apply_symm_apply] at B
    have E := same_pt ui lc hsC hok' hZ hZ1 A B γ1⁻¹ (inv_mem hγ1) (fun _ => 1) detProd_one_ne_zero (changeFrame_one _).symm
      ⟨t.1⁻¹, inv_mem ht⟩ ?_
    · simpa using E
    rw [xRep_val, hx1, hm1, Subgroup.coe_mul, show (c.eG k0.1⁻¹).1 = levelToAdelicMatrix c i k0⁻¹ from rfl, hk0, map_mul, map_mul,
      show levelToAdelicMatrix c i' ⟨t.1⁻¹, inv_mem ht⟩ = (levelToAdelicMatrix c i t)⁻¹ from groupEquiv_val_inv _,
      show rationalToAdelicGL₂ γ1⁻¹ = (rationalToAdelicGL₂ γ1)⁻¹ from map_inv _ _, e1]
    group
  by_cases hm : eJ.symm m = eJ.symm ⟨j, Quotient.mk _ 1⟩
  · right
    refine ⟨γ1⁻¹, hinv, fun Z hZ => by rw [hpoint Z hZ, hm], ?_⟩
    rintro ⟨γ', hγ', hcus⟩
    have hmm : m = ⟨j, Quotient.mk _ 1⟩ := eJ.symm.injective hm
    have hkap : kapRep xj hπ m = 1 := by rw [hmm, kap_one]
    rw [hkap, mul_one] at hk0
    have hγ'Γ : γ' ∈ u.Γ j := by
      have := gam_le hπ hKK hΓ _ γ' ((hΓ' _ γ').1 hγ')
      rwa [Equiv.apply_symm_apply] at this
    obtain ⟨k, ⟨k2, hk2, rfl⟩, hke⟩ := hcusp _ (mul_mem hγ'Γ hinv) hcus
    obtain ⟨-, k', ⟨k'1, hk'1, rfl⟩, he'⟩ := (hΓ' _ γ').1 hγ'
    rw [hx1] at he'
    have hw : δ⁻¹ * (k'1 * t.1 * k0.1) * δ = k2 := by
      apply c.eG.injective; apply Subtype.ext
      have E2 : (c.eG k'1).1 = ((xj j).1)⁻¹ * rationalToAdelicGL₂ γ' * (xj j).1 := by
        rw [mul_assoc ((xj j).1)⁻¹, he', inv_mul_cancel_left]; rfl
      have E3 : (c.eG k2).1 = ((xj j).1)⁻¹ * rationalToAdelicGL₂ (a * (γ' * γ1⁻¹) * a⁻¹) * (xj j).1 := by
        rw [mul_assoc ((xj j).1)⁻¹, hke, inv_mul_cancel_left]; rfl
      have E4 : (c.eG t.1).1 = (levelToAdelicMatrix c i h1)⁻¹ * ((c.eG k0.1).1)⁻¹ := by
        rw [← groupEquiv_val_inv, show (c.eG k0.1⁻¹).1 = levelToAdelicMatrix c i k0⁻¹ from rfl, hk0, map_mul]; group; rfl
      have E5 : levelToAdelicMatrix c i h1 = ((xj j).1)⁻¹ * rationalToAdelicGL₂ γ1 * (xj j).1 := by rw [e1]; group
      rw [groupEquiv_val_mul, groupEquiv_val_mul, groupEquiv_val_mul, groupEquiv_val_mul, groupEquiv_val_inv, E2, E3, E4, E5, hδ]
      simp only [map_mul, map_inv]
      group
    have h3 : δ⁻¹ * k0.1 * δ = (δ⁻¹ * (k'1 * t.1)⁻¹ * δ) * (δ⁻¹ * (k'1 * t.1 * k0.1) * δ) := by group
    refine hΔ' k0 ?_
    rw [h3, hw]
    exact mul_mem (hKδ _ (inv_mem (mul_mem hk'1 ht))) hk2
  · left
    exact ⟨eJ.symm m, hm, γ1⁻¹, huni, hpoint⟩
end IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Limits
open _root_.IwahoriModel
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open UnitaryShimuraModels (evalAt)
noncomputable section
namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
open _root_.UniformisedCompactification (Cor)
def PhiUniq : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F)
  (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) (i : IwahoriModel.SG.Lev c.D) (R : Type) [CommRing R] [IsDedekindDomain R]
  [Algebra R ℂ] (s₀ : 𝓞 c.k →+* R) (S : IwahoriModel.SG.Sh i s₀) (ω : UnitaryShimuraModels.Coc S.X) (o : IwahoriModel.SG.HodgeBundleLieFrames S ω) (a : ω.I)
  (y : Sp ℂ ⟶ S.X) (Z : UnitaryCusps.InfiniteFrame F) (x x' : GUa F) (φ φ' : ℂ), UnitaryLift.Unr F → Function.Injective s₀ →
  Function.Injective (algebraMap R ℂ) → (algebraMap R ℂ).comp s₀ = c.sC → i.Ok s₀ → UnitaryCusps.IsNeg Z →
  ⊤ ≤ y ⁻¹ᵁ ω.U a → IsUniformisedPoint c S (algebraMap R ℂ) Z x y → IsUniformisedPoint c S (algebraMap R ℂ) Z x' y →
  (∃ k ∈ Kof c i, x'.1 = x.1 * k.1) → PhiAt c ε o a y Z x φ → PhiAt c ε o a y Z x' φ' → φ = φ'
def ThetaCl : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i i' : IwahoriModel.SG.Lev c.D)
  (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℂ] (s₀ : 𝓞 c.k →+* R) (S : IwahoriModel.SG.Sh i s₀)
  (S' : IwahoriModel.SG.Sh i' s₀) (ω : UnitaryShimuraModels.Coc S.X) (o : IwahoriModel.SG.HodgeBundleLieFrames S ω) (Y : EtaleCohomologyTheory.SmallScheme₂) (e : Y ≅ S'.X) (p₁ p₂ : Y ⟶ S.X)
  (θ : ∀ a a', Γ(Y, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ) (δ : c.D.G) (x : GUa F) (A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F)
  (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) (yZ : UnitaryCusps.InfiniteFrame F → (Sp ℂ ⟶ Y)) (φ : ω.I → UnitaryCusps.InfiniteFrame F → ℂ),
  UnitaryLift.Unr F → Function.Injective s₀ → Function.Injective (algebraMap R ℂ) → (algebraMap R ℂ).comp s₀ = c.sC →
  i.Ok s₀ → i'.Ok s₀ → IwahoriModel.SG.HeckePointDescription S S' 1 (e.inv ≫ p₁) → IwahoriModel.SG.HeckePointDescription S S' δ (e.inv ≫ p₂) →
  IwahoriModel.SG.ThetaDet o p₁ p₂ θ → IwahoriModel.SG.ThetaRel S' o e p₁ p₂ θ δ → UnitaryCusps.IsUni A →
  (c.eG δ).1 = x.1⁻¹ * rationalToAdelicGL₂ A⁻¹ * x.1 →
  (∀ Z, UnitaryCusps.IsNeg Z → IsUniformisedPoint c S' (algebraMap R ℂ) Z x (yZ Z ≫ e.hom)) →
  (∀ a Z, UnitaryCusps.IsNeg Z → PhiAt c ε o a (yZ Z ≫ p₁) Z x (φ a Z)) →
  (∀ a Z, UnitaryCusps.IsNeg Z → ¬ (⊤ ≤ (yZ Z ≫ p₁) ⁻¹ᵁ ω.U a) → φ a Z = 0) →
  (∀ a Z, UnitaryCusps.IsNeg Z → PhiAt c ε o a (yZ Z ≫ p₂) (UnitaryCusps.actF A.val Z) x (φ a (UnitaryCusps.actF A.val Z))) →
  ∃ κ : ℂ, κ ≠ 0 ∧ ∀ a a' Z (h : ⊤ ≤ (yZ Z) ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')), UnitaryCusps.IsNeg Z →
    φ a Z = κ * evalAt _ _ h (θ a a' : Γ(Y, _)) * φ a' (UnitaryCusps.actF A.val Z)
end IwahoriModel.UnitaryUniformisation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open _root_.IwahoriModel
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open UnitaryShimuraModels (evalAt)
noncomputable section
namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
def frameCoframeDeterminant {F : Type} [Field F] [NumberField F] [IsCMField F] {n : ℕ} (ε : Fin n ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r)
    (Z : UnitaryCusps.InfiniteFrame F) (v : Fin n → InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) : ℂ :=
  (∏ w, ((Z w).toRows₂).det) * (Matrix.of fun r r' => coFr Z (v r) (ε r')).det
def actV {F : Type} [Field F] [NumberField F] [IsCMField F] (A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (m : ℂ)
    (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ :=
  fun w => m • ((A.val.map w.embedding) *ᵥ v w)
def CoFrLin : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (n : ℕ)
  (ε : Fin n ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) (Z : UnitaryCusps.InfiniteFrame F) (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin n → ℂ))
  (u : Fin n → Fin n → ℂ) (N : Matrix (Fin n) (Fin n) ℂ), UnitaryCusps.IsNeg Z →
  (∀ z, jR (fun w => FrameComplexStructure₂ Z w *ᵥ z w) = -(I • jR z)) →
  (Matrix.of fun r r' => coFr Z (jR.symm (∑ l, N l r • u l)) (ε r')).det =
    N.det * (Matrix.of fun r r' => coFr Z (jR.symm (u r)) (ε r')).det
def CoFrAct : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (n : ℕ)
  (ε : Fin n ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) (Z : UnitaryCusps.InfiniteFrame F) (A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (m : ℝ)
  (v : Fin n → InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ), UnitaryCusps.IsNeg Z → UnitaryCusps.IsUni A →
  frameCoframeDeterminant ε (UnitaryCusps.actF A.val Z) (fun r => actV A (m : ℂ) (v r)) =
    (m : ℂ) ^ n * (∏ w : InfinitePlace F, (A.val.map w.embedding).det) * frameCoframeDeterminant ε Z v
def ThetaLift : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i i' : IwahoriModel.SG.Lev c.D)
  (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℂ] (s₀ : 𝓞 c.k →+* R) (S : IwahoriModel.SG.Sh i s₀)
  (S' : IwahoriModel.SG.Sh i' s₀) (ω : UnitaryShimuraModels.Coc S.X) (o : IwahoriModel.SG.HodgeBundleLieFrames S ω) (Y : EtaleCohomologyTheory.SmallScheme₂) (e : Y ≅ S'.X) (p₁ p₂ : Y ⟶ S.X)
  (θ : ∀ a a', Γ(Y, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ) (δ : c.D.G) (x : GUa F) (A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F)
  (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) (yZ : UnitaryCusps.InfiniteFrame F → (Sp ℂ ⟶ Y)) (φ : ω.I → UnitaryCusps.InfiniteFrame F → ℂ),
  UnitaryLift.Unr F → Function.Injective s₀ → Function.Injective (algebraMap R ℂ) → (algebraMap R ℂ).comp s₀ = c.sC →
  i.Ok s₀ → i'.Ok s₀ → IwahoriModel.SG.HeckePointDescription S S' 1 (e.inv ≫ p₁) → IwahoriModel.SG.HeckePointDescription S S' δ (e.inv ≫ p₂) →
  IwahoriModel.SG.ThetaDet o p₁ p₂ θ → IwahoriModel.SG.ThetaRel S' o e p₁ p₂ θ δ → UnitaryCusps.IsUni A →
  (c.eG δ).1 = x.1⁻¹ * rationalToAdelicGL₂ A⁻¹ * x.1 →
  (∀ Z, UnitaryCusps.IsNeg Z → IsUniformisedPoint c S' (algebraMap R ℂ) Z x (yZ Z ≫ e.hom)) →
  (∀ a Z, UnitaryCusps.IsNeg Z → PhiAt c ε o a (yZ Z ≫ p₁) Z x (φ a Z)) →
  (∀ a Z, UnitaryCusps.IsNeg Z → ¬ (⊤ ≤ (yZ Z ≫ p₁) ⁻¹ᵁ ω.U a) → φ a Z = 0) →
  (∀ a Z, UnitaryCusps.IsNeg Z → PhiAt c ε o a (yZ Z ≫ p₂) (UnitaryCusps.actF A.val Z) x (φ a (UnitaryCusps.actF A.val Z))) →
  ∃ m : ℕ, 0 < m ∧ ∀ a a' Z (h : ⊤ ≤ (yZ Z) ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')), UnitaryCusps.IsNeg Z →
    ∃ (jR₁ jR₂ : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)) (u₁ u₂ : Fin c.D.g → Fin c.D.g → ℂ)
      (N : Matrix (Fin c.D.g) (Fin c.D.g) ℂ), (∀ z, jR₂ (fun w => FrameComplexStructure₂ (UnitaryCusps.actF A.val Z) w *ᵥ z w) = -(I • jR₂ z)) ∧
      φ a Z = frameCoframeDeterminant ε Z (fun r => jR₁.symm (u₁ r)) ∧
      φ a' (UnitaryCusps.actF A.val Z) = frameCoframeDeterminant ε (UnitaryCusps.actF A.val Z) (fun r => jR₂.symm (u₂ r)) ∧
      evalAt _ _ h (θ a a' : Γ(Y, _)) = N.det ∧
      ∀ r, jR₂.symm (∑ l, N l r • u₂ l) = actV A (m : ℂ) (jR₁.symm (u₁ r))
theorem thetaCl (tl : ThetaLift) (cl : CoFrLin) (ca : CoFrAct) : ThetaCl := by
  intro F _ _ _ c i i' R _ _ _ s₀ S S' ω o Y e p₁ p₂ θ δ x A ε yZ φ hU hs₀ hψ hsC hok hok' hk1 hk2 hθ hθr ha hδ
    hpt hφ1 hφ0 hφ2
  obtain ⟨m, hm, H⟩ := tl F c i i' R s₀ S S' ω o Y e p₁ p₂ θ δ x A ε yZ φ hU hs₀ hψ hsC hok hok' hk1 hk2 hθ hθr ha
    hδ hpt hφ1 hφ0 hφ2
  have hdet : (∏ w : InfinitePlace F, (A.val.map w.embedding).det) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun w _ => ?_
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).2 (A.isUnit.map Matrix.detMonoidHom).ne_zero
  have hm' : ((m : ℝ) : ℂ) ^ c.D.g ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm.ne')
  refine ⟨(((m : ℝ) : ℂ) ^ c.D.g * ∏ w : InfinitePlace F, (A.val.map w.embedding).det)⁻¹, inv_ne_zero (mul_ne_zero hm' hdet),
    fun a a' Z h hZ => ?_⟩
  obtain ⟨jR₁, jR₂, u₁, u₂, N, hJ2, e1, e2, eθ, eL⟩ := H a a' Z h hZ
  have hZa := UnitaryCusps.SectionsAsForms.neg_act ha hZ
  have E1 := cl F c.D.g ε (UnitaryCusps.actF A.val Z) jR₂ u₂ N hZa hJ2
  have E2 := ca F c.D.g ε Z A m (fun r => jR₁.symm (u₁ r)) hZ ha
  simp only [eL] at E1
  rw [eθ, e2, e1]
  have hc : ((m : ℝ) : ℂ) = (m : ℂ) := by push_cast; rfl
  have hm2 : (m : ℂ) ^ c.D.g ≠ 0 := by rw [← hc]; exact hm'
  unfold frameCoframeDeterminant at E2 ⊢
  simp only [hc] at E2 ⊢
  rw [E1] at E2
  field_simp
  linear_combination (-1 : ℂ) * E2
end IwahoriModel.UnitaryUniformisation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open _root_.IwahoriModel
noncomputable section
namespace IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
open _root_.UnitaryCusps
def pMat (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ) : Matrix (Fin Rank.r) BlockIndex₅ ℂ := fromCols 1 (-(z.toRows₁ * z.toRows₂⁻¹))
def qMat (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ) : Matrix (Fin Rank.r) BlockIndex₅ ℂ := zᵀ * Sfm ℂ
theorem pMat_vec (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ) (v : BlockIndex₅ → ℂ) : pMat z *ᵥ v =
    (fun s => v (Sum.inl s)) - (z.toRows₁ * z.toRows₂⁻¹) *ᵥ fun s => v (Sum.inr s) := by
  rw [pMat, fromCols_mulVec, one_mulVec, neg_mulVec, sub_eq_add_neg]; rfl
theorem qMat_vec (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ) (v : BlockIndex₅ → ℂ) : qMat z *ᵥ star v = zᵀ *ᵥ (Sfm ℂ *ᵥ star v) := by
  rw [qMat, mulVec_mulVec]
theorem pMat_z {z : Matrix BlockIndex₅ (Fin Rank.r) ℂ} (h : IsUnit z.toRows₂.det) : pMat z * z = 0 := by
  conv_lhs => rw [show pMat z * z = pMat z * fromRows z.toRows₁ z.toRows₂ by rw [fromRows_toRows]]
  rw [pMat, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul _ h,
    Matrix.mul_one, add_neg_cancel]
theorem pMat_J {z : Matrix BlockIndex₅ (Fin Rank.r) ℂ} (h : IsUnit z.toRows₂.det) : pMat z * UnIff.planeComplexStructure z = (-I) • pMat z := by
  have e : pMat z * UnIff.frameOrthogonalProjection z = 0 := by
    rw [UnIff.frameOrthogonalProjection, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pMat_z h]; simp
  rw [UnIff.planeComplexStructure, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, e, Matrix.mul_one]
  simp
theorem z_proj {z : Matrix BlockIndex₅ (Fin Rank.r) ℂ} (hN : IsUnit (zᴴ * Sfm ℂ * z).det) :
    zᴴ * Sfm ℂ * UnIff.frameOrthogonalProjection z = zᴴ * Sfm ℂ := by
  rw [UnIff.frameOrthogonalProjection]
  calc _ = (zᴴ * Sfm ℂ * z) * (zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv _ hN, Matrix.one_mul]
theorem map_star_S : (Sfm ℂ).map (starRingEnd ℂ) = Sfm ℂ := by
  ext a b; rcases a with a | a <;> rcases b with b | b <;> simp [Sfm, Matrix.one_apply] <;> split_ifs <;> simp
theorem q_proj {z : Matrix BlockIndex₅ (Fin Rank.r) ℂ} (hN : IsUnit (zᴴ * Sfm ℂ * z).det) :
    qMat z * (UnIff.frameOrthogonalProjection z).map (starRingEnd ℂ) = qMat z := by
  have h := congrArg (fun M => M.map (starRingEnd ℂ)) (z_proj hN)
  simp only [Matrix.map_mul, map_star_S] at h
  have e : (zᴴ).map (starRingEnd ℂ) = zᵀ := by ext a b; simp [conjTranspose_apply]
  rwa [e] at h
theorem q_J {z : Matrix BlockIndex₅ (Fin Rank.r) ℂ} (hN : IsUnit (zᴴ * Sfm ℂ * z).det) :
    qMat z * (UnIff.planeComplexStructure z).map (starRingEnd ℂ) = (-I) • qMat z := by
  have e : (UnIff.planeComplexStructure z).map (starRingEnd ℂ) = (-I) • ((2 : ℂ) • (UnIff.frameOrthogonalProjection z).map (starRingEnd ℂ) - 1) := by
    ext a b
    simp [UnIff.planeComplexStructure, Matrix.one_apply]
    left; exact map_ofNat _ 2
  rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, q_proj hN, Matrix.mul_one]
  congr 1
  module
theorem star_mv (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (v : BlockIndex₅ → ℂ) : star (M *ᵥ v) = M.map (starRingEnd ℂ) *ᵥ star v := by
  funext a; simp [mulVec, dotProduct]
end IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open _root_.IwahoriModel
noncomputable section
namespace IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
open _root_.UnitaryCusps
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem coFr_left (Z : UnitaryCusps.InfiniteFrame F) (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) (w : InfinitePlace F) (r : Fin Rank.r) :
    coFr Z v (w, Sum.inl r) = (pMat (Z w) *ᵥ v w) r := by rw [pMat_vec]; rfl
theorem coFr_right (Z : UnitaryCusps.InfiniteFrame F) (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) (w : InfinitePlace F) (r : Fin Rank.r) :
    coFr Z v (w, Sum.inr r) = (qMat (Z w) *ᵥ star (v w)) r := by rw [qMat_vec]; rfl
theorem coFr_add (Z : UnitaryCusps.InfiniteFrame F) (v v' : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) (c : InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) :
    coFr Z (v + v') c = coFr Z v c + coFr Z v' c := by
  obtain ⟨w, r | r⟩ := c
  · simp only [coFr_left, Pi.add_apply, mulVec_add]
  · simp only [coFr_right, Pi.add_apply, star_add, mulVec_add]
theorem coFr_real (Z : UnitaryCusps.InfiniteFrame F) (t : ℝ) (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) (c : InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) :
    coFr Z (t • v) c = (t : ℂ) * coFr Z v c := by
  obtain ⟨w, r | r⟩ := c
  · simp only [coFr_left, Pi.smul_apply, mulVec_smul, Complex.real_smul]
  · simp only [coFr_right, Pi.smul_apply, star_smul, star_trivial, mulVec_smul, Complex.real_smul]
theorem coFr_neg (Z : UnitaryCusps.InfiniteFrame F) (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) (c : InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) :
    coFr Z (-v) c = - coFr Z v c := by
  have := coFr_real Z (-1) v c
  simpa using this
theorem coFr_J {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ)
    (c : InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) : coFr Z (fun w => FrameComplexStructure₂ Z w *ᵥ v w) c = -I * coFr Z v c := by
  obtain ⟨w, r | r⟩ := c
  · rw [coFr_left, coFr_left, UnIff.frameComplexStructure_eq_plane, mulVec_mulVec, pMat_J (UnitaryCusps.DiscMajorantBound.det_unit _ (hZ w)), smul_mulVec]
    simp
  · rw [coFr_right, coFr_right, UnIff.frameComplexStructure_eq_plane, star_mv, mulVec_mulVec, q_J (UnIff.det_unit (hZ w)), smul_mulVec]
    simp
def coLin {n : ℕ} {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin n → ℂ))
    (hJ : ∀ z, jR (fun w => FrameComplexStructure₂ Z w *ᵥ z w) = -(I • jR z)) (c : InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) :
    (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun z := coFr Z (jR.symm z) c
  map_add' a b := by rw [map_add]; exact coFr_add Z _ _ c
  map_smul' t z := by
    have hI : jR.symm (I • z) = -(fun w => FrameComplexStructure₂ Z w *ᵥ jR.symm z w) := by
      rw [eq_neg_iff_add_eq_zero, ← jR.symm_apply_apply (fun w => FrameComplexStructure₂ Z w *ᵥ jR.symm z w), ← map_add, hJ,
        jR.apply_symm_apply, add_neg_cancel, map_zero]
    have ht : t • z = t.re • z + t.im • (I • z) := by
      funext k
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
      conv_lhs => rw [← re_add_im t]
      ring
    rw [ht, map_add, map_smul, map_smul, coFr_add, coFr_real, coFr_real, hI, coFr_neg, coFr_J hZ]
    simp only [RingHom.id_apply, smul_eq_mul]
    conv_rhs => rw [← re_add_im t]
    ring
theorem coFrLin : CoFrLin := by
  intro F _ _ _ n ε Z jR u N hZ hJ
  have e : (Matrix.of fun r r' => coFr Z (jR.symm (∑ l, N l r • u l)) (ε r')) =
      Nᵀ * Matrix.of fun r r' => coFr Z (jR.symm (u r)) (ε r') := by
    ext r r'
    have := map_sum (coLin hZ jR hJ (ε r')) (fun l => N l r • u l) Finset.univ
    simp only [map_smul, smul_eq_mul] at this
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact this
  rw [e, det_mul, det_transpose]
end IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open _root_.IwahoriModel
noncomputable section
namespace IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
open _root_.UnitaryCusps
def cMat (A' : Matrix BlockIndex₅ BlockIndex₅ ℂ) (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ) : Matrix (Fin Rank.r) (Fin Rank.r) ℂ := (pMat (A' * z) * A').toCols₁
theorem pMat_act {A' : Matrix BlockIndex₅ BlockIndex₅ ℂ} {z : Matrix BlockIndex₅ (Fin Rank.r) ℂ} (hz : IsUnit z.toRows₂.det)
    (hz' : IsUnit (A' * z).toRows₂.det) : pMat (A' * z) * A' = cMat A' z * pMat z := by
  set B := pMat (A' * z) * A' with hB
  have h0 : B * z = 0 := by rw [hB, Matrix.mul_assoc]; exact pMat_z hz'
  have h1 : B.toCols₁ * z.toRows₁ + B.toCols₂ * z.toRows₂ = 0 := by
    rw [← fromCols_mul_fromRows, fromCols_toCols, fromRows_toRows]; exact h0
  have h2 : B.toCols₂ = B.toCols₁ * (-(z.toRows₁ * z.toRows₂⁻¹)) := by
    have h3 : B.toCols₂ * z.toRows₂ = -(B.toCols₁ * z.toRows₁) := eq_neg_of_add_eq_zero_right h1
    calc B.toCols₂ = B.toCols₂ * z.toRows₂ * z.toRows₂⁻¹ := by
          rw [Matrix.mul_assoc, mul_nonsing_inv _ hz, Matrix.mul_one]
      _ = _ := by rw [h3, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rw [cMat, ← hB, pMat, mul_fromCols, Matrix.mul_one, ← h2, fromCols_toCols]
theorem det_cMat {A' : Matrix BlockIndex₅ BlockIndex₅ ℂ} {z : Matrix BlockIndex₅ (Fin Rank.r) ℂ} (hz' : IsUnit (A' * z).toRows₂.det) :
    ((A' * z).toRows₂).det * (cMat A' z).det = A'.det * z.toRows₂.det := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, A' = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks A').symm⟩
  obtain ⟨z₁, z₂, rfl⟩ : ∃ z₁ z₂, z = fromRows z₁ z₂ := ⟨_, _, (fromRows_toRows z).symm⟩
  have hy : fromBlocks a b c d * fromRows z₁ z₂ = fromRows (a * z₁ + b * z₂) (c * z₁ + d * z₂) := by
    rw [← fromRows_fromCols_eq_fromBlocks, fromRows_mul, fromCols_mul_fromRows, fromCols_mul_fromRows]
  rw [hy] at hz' ⊢
  simp only [toRows₂_fromRows] at hz' ⊢
  set y₁ := a * z₁ + b * z₂
  set y₂ := c * z₁ + d * z₂
  have hC : cMat (fromBlocks a b c d) (fromRows z₁ z₂) = a - y₁ * y₂⁻¹ * c := by
    rw [cMat, hy, pMat, toRows₁_fromRows, toRows₂_fromRows, ← fromRows_fromCols_eq_fromBlocks, fromCols_mul_fromRows]
    ext i j
    simp [Matrix.toCols₁, Matrix.mul_apply, Matrix.neg_apply, sub_eq_add_neg]
  letI := invertibleOfIsUnitDet y₂ hz'
  have hW : fromBlocks a b c d * fromBlocks 1 z₁ 0 z₂ = fromBlocks a y₁ c y₂ := by
    rw [fromBlocks_multiply]; simp [y₁, y₂]
  have e := congrArg det hW
  rw [det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, det_fromBlocks₂₂ a y₁ c y₂, invOf_eq_nonsing_inv] at e
  rw [hC, e]
end IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open _root_.IwahoriModel
noncomputable section
namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
namespace CoverPointsLatticeBasis
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem coframe_variant_eq_coframe (Z : InfiniteFrame F) (v : InfinitePlace F → BlockIndex₅ → ℂ) (q : InfinitePlace F × BlockIndex₅) :
    holomorphicCoframe Z v q = coFr Z v q := by
  obtain ⟨w, r | r⟩ := q <;> rfl

abbrev BdFor {g : ℕ} (ε : Fin g ≃ InfinitePlace F × BlockIndex₅)
    (bL : Module.Basis (Fin g × Fin 2) ℝ (InfinitePlace F → BlockIndex₅ → ℂ)) (κ : ℝ) : Prop :=
  ∀ (Z : InfiniteFrame F) (M : Matrix (Fin g) (Fin g) ℂ) (ρ : ℝ), IsNeg Z → IsUnit M.det → 0 < ρ →
    (∀ c : Fin g × Fin 2 → ℤ, c ≠ 0 →
      ρ ≤ ‖(Mᵀ)⁻¹ *ᵥ fun r => holomorphicCoframe Z (∑ k, (c k : ℝ) • bL k) (ε r)‖) →
    ‖(∏ w, ((Z w).toRows₂).det) * M.det‖ ≤ κ * ρ⁻¹ ^ g * petF Z

theorem det_bd {g : ℕ} (ε : Fin g ≃ InfinitePlace F × BlockIndex₅)
    (bL : Module.Basis (Fin g × Fin 2) ℝ (InfinitePlace F → BlockIndex₅ → ℂ)) {κ : ℝ} (hκ0 : 0 < κ) (hκ : BdFor ε bL κ)
    {Z : InfiniteFrame F} (hZ : IsNeg Z) (jR : (InfinitePlace F → BlockIndex₅ → ℂ) ≃ₗ[ℝ] (Fin g → ℂ))
    (hJ : ∀ z, jR (fun w => FrameComplexStructure₂ Z w *ᵥ z w) = -(I • jR z)) (u : Module.Basis (Fin g) ℂ (Fin g → ℂ)) {ρ : ℝ}
    (hρ : 0 < ρ) (hl : ∀ c : Fin g × Fin 2 → ℤ, c ≠ 0 → ρ ≤ ‖u.equivFun (jR (∑ k, (c k : ℝ) • bL k))‖) :
    ‖(∏ w, ((Z w).toRows₂).det) * (Matrix.of fun r r' => coFr Z (jR.symm (u r)) (ε r')).det‖ ≤
      κ * ρ⁻¹ ^ g * petF Z := by
  set M : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun r r' => coFr Z (jR.symm (u r)) (ε r') with hM
  by_cases hu : IsUnit M.det
  · refine hκ Z M ρ hZ hu hρ fun c hc => (hl c hc).trans_eq ?_
    congr 1
    have hu' : IsUnit (Mᵀ).det := by rwa [det_transpose]
    set z := jR (∑ k, (c k : ℝ) • bL k) with hz
    have e1 : (fun r => holomorphicCoframe Z (∑ k, (c k : ℝ) • bL k) (ε r)) = Mᵀ *ᵥ u.equivFun z := by
      funext r
      have h0 : (∑ k, (c k : ℝ) • bL k) = jR.symm z := by rw [hz, jR.symm_apply_apply]
      rw [coframe_variant_eq_coframe, h0]
      have h1 := map_sum (UniformizationStabilizerGroups.coLin hZ jR hJ (ε r)) (fun l => u.equivFun z l • u l) Finset.univ
      rw [u.sum_equivFun] at h1
      simp only [map_smul, smul_eq_mul] at h1
      refine h1.trans ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hM, Matrix.of_apply]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [e1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu', Matrix.one_mulVec]
  · have h0 : M.det = 0 := by simpa using hu
    rw [h0, mul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hκ0.le (pow_nonneg (inv_nonneg.2 hρ.le) _)) (UnitaryCusps.HermitianBlockCoordinates.peterssonFactor_pos₃ Z hZ).le

theorem nonzero_comb {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] (b : Module.Basis ι ℝ V) {c : ι → ℤ}
    (hc : c ≠ 0) : ∑ k, (c k : ℝ) • b k ≠ 0 := by
  intro h
  have := Fintype.linearIndependent_iff.1 b.linearIndependent (fun k => (c k : ℝ)) h
  exact hc (funext fun k => by simpa using this k)

theorem exists_real_basis_int_span_in_lattice (c : UnitaryPELSetting F) (x : GUa F) (ε : Fin c.D.g ≃ InfinitePlace F × BlockIndex₅) :
    ∃ bL : Module.Basis (Fin c.D.g × Fin 2) ℝ (InfinitePlace F → BlockIndex₅ → ℂ),
      ∀ (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (jR : (InfinitePlace F → BlockIndex₅ → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)), UnitarySimilitudeShimura.IsLat Γ →
        (∀ z, jR (archimedeanEmbeddingVector z) ∈ Γ ↔ z ∈ rationalLatticeSet c x) → (∀ z ∈ Γ, ∃ z', jR (archimedeanEmbeddingVector z') = z) →
        ∀ n : Fin c.D.g × Fin 2 → ℤ, ∃ y ∈ rationalLatticeSet c x, ∑ k, (n k : ℝ) • bL k = archimedeanEmbeddingVector y := by
  classical
  have eI : Fin c.D.g × Fin 2 ≃ Fin (2 * c.D.g) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  by_cases hd : ∃ (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (jR : (InfinitePlace F → BlockIndex₅ → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)),
      UnitarySimilitudeShimura.IsLat Γ ∧ (∀ z, jR (archimedeanEmbeddingVector z) ∈ Γ ↔ z ∈ rationalLatticeSet c x) ∧ (∀ z ∈ Γ, ∃ z', jR (archimedeanEmbeddingVector z') = z)
  · obtain ⟨Γ, jR, ⟨b₀, hb₀⟩, h1, h2⟩ := hd
    refine ⟨(b₀.reindex eI.symm).map jR.symm, fun _ _ _ _ _ n => ?_⟩
    have hm : (∑ k, (n k : ℝ) • b₀ (eI k)) ∈ Γ := by
      rw [hb₀]
      refine Submodule.sum_mem _ fun k _ => ?_
      have := Submodule.smul_mem (Submodule.span ℤ (Set.range b₀)) (n k)
        (Submodule.subset_span (Set.mem_range_self (eI k)))
      simpa [Int.cast_smul_eq_zsmul] using this
    obtain ⟨y, hy⟩ := h2 _ hm
    refine ⟨y, (h1 y).1 (hy ▸ hm), ?_⟩
    rw [← jR.symm_apply_apply (archimedeanEmbeddingVector y), hy, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  · let b₁ : Module.Basis (Fin c.D.g × Fin 2) ℝ (Fin c.D.g → ℂ) :=
      (Pi.basis fun _ : Fin c.D.g => Complex.basisOneI).reindex (Equiv.sigmaEquivProd _ _)
    refine ⟨b₁.map (UnitaryCusps.HermitianBlockCoordinates.flattenPlaceCoordinates ε).symm, fun Γ jR h0 h1 h2 => (hd ⟨Γ, jR, h0, h1, h2⟩).elim⟩
end CoverPointsLatticeBasis
end IwahoriModel.UnitaryUniformisation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Limits
open _root_.IwahoriModel
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open UnitaryShimuraModels (evalAt)
noncomputable section
namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
open _root_.IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups in
theorem adaptedUniformisation_of_thetaCl (ui : UnIff) (us : UniformisationSurjective) (en : IwahoriModel.SG.Entry) (lc : IwahoriModel.SG.LevelStructureCalculus) (vg : CoverUniformisation) (pu : PhiUniq)
    (tc : ThetaCl) : IwahoriModel.AdaptU := by
  intro F _ _ _ c i i' R _ _ _ s₀ S S' ω o l cor e π δ XC fC b u xj j g' a one T ε hU hs₀ hψ hsC hok hok' hn hn'
    hr hpb hR hpt hΓ hφ hφ0 hKK hKδ hk1 hk2 hπ hker hσ hΔ' hθ hθr ha hal hδ hcusp
  classical
  let _ : Fintype (ComponentIndex xj π) := Fintype.ofFinite _
  have hR' := reps hR hπ hker hKK
  obtain ⟨YC, b'', gC, hpb''⟩ : ∃ (YC : EtaleCohomologyTheory.SmallScheme₂) (b'' : YC ⟶ S'.X) (gC : YC ⟶ Sp ℂ),
      IsPullback b'' gC S'.f (specMapOfRingHom₂ (algebraMap R ℂ)) := ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨b', rfl⟩ : ∃ b' : YC ⟶ cor.Y, b'' = b' ≫ e.hom := ⟨b'' ≫ e.inv, by simp⟩
  have H := vg F c i i' R s₀ S S' (e.inv ≫ cor.p₁) ω o YC gC (b' ≫ e.hom) (ComponentIndex xj π) (xRep xj hπ) ε hU hs₀ hψ hsC
    hok hok' hn hn' hr hKK hk1 hpb'' hR'
  rw [show (b' ≫ e.hom) ≫ e.inv ≫ cor.p₁ = b' ≫ cor.p₁ by simp] at H
  obtain ⟨u', eJ, hpt', hΓ', hφ', hφ0'⟩ := H
  have hpbY : IsPullback b' gC (cor.p₁ ≫ S.f) (specMapOfRingHom₂ (algebraMap R ℂ)) :=
    IsPullback.of_iso hpb'' (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by rw [← hk1.1]; simp) (by simp)
  have hj' : (eJ (eJ.symm ⟨j, Quotient.mk _ 1⟩)).1 = j := by simp
  have hx1 : xRep xj hπ (eJ (eJ.symm ⟨j, Quotient.mk _ 1⟩)) = xj j := by rw [Equiv.apply_symm_apply, xRep_mk_one]
  have hA : ∀ m Z, UnitaryCusps.IsNeg Z → IsUniformisedPoint c S (algebraMap R ℂ) Z (xRep xj hπ (eJ m)) (u'.π m Z ≫ b' ≫ cor.p₁) := by
    intro m Z hZ
    have A := img_pt ui us en hsC hψ hk1 hZ (hpt' m Z hZ)
    rw [map_one, mul_one] at A
    simpa using A
  have hP1 : ∀ m Z, UnitaryCusps.IsNeg Z → u'.π m Z ≫ b' ≫ cor.p₁ = u.π (eJ m).1 Z ≫ b := by
    intro m Z hZ
    refine same_pt ui lc hsC hok hZ hZ (hA m Z hZ) (hpt (eJ m).1 Z hZ) 1 (one_mem _) (fun _ => 1) detProd_one_ne_zero
      (by rw [changeFrame_one]; funext w; simp [UnitaryCusps.actF]) (kapRep xj hπ (eJ m))⁻¹ ?_
    rw [xRep_val, map_inv, show rationalToAdelicGL₂ (1 : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) = 1 from map_one _, one_mul, mul_inv_cancel_right]
  have hP2 : ∀ Z, UnitaryCusps.IsNeg Z → u'.π (eJ.symm ⟨j, Quotient.mk _ 1⟩) Z ≫ b' ≫ cor.p₂ = u.π j (UnitaryCusps.actF a.val Z) ≫ b := by
    intro Z hZ
    have hZa := UnitaryCusps.SectionsAsForms.neg_act ha hZ
    have A := img_pt ui us en hsC hψ hk2 hZ (hpt' (eJ.symm ⟨j, Quotient.mk _ 1⟩) Z hZ)
    rw [hx1] at A
    have E := same_pt ui lc hsC hok hZ hZa A (hpt j _ hZa) a (uni_mem ha) (fun _ => 1) detProd_one_ne_zero
      (changeFrame_one _).symm 1 ?_
    · simpa using E
    rw [Subgroup.coe_mul, hδ, map_one, mul_one, show rationalToAdelicGL₂ a⁻¹ = (rationalToAdelicGL₂ a)⁻¹ from map_inv _ _]
    group
  have hpt1 := fun Z hZ => hP1 (eJ.symm ⟨j, Quotient.mk _ 1⟩) Z hZ
  simp only [hj'] at hpt1
  obtain ⟨κ, hκ, hθc⟩ := tc F c i i' R s₀ S S' ω o cor.Y e cor.p₁ cor.p₂ cor.θ δ (xj j) a ε
    (fun Z => u'.π (eJ.symm ⟨j, Quotient.mk _ 1⟩) Z ≫ b') (fun a' Z => u.φ a' j Z) hU hs₀ hψ hsC hok hok' hk1
    hk2 hθ hθr ha hδ (fun Z hZ => by
      have h := hpt' (eJ.symm ⟨j, Quotient.mk _ 1⟩) Z hZ; rw [hx1] at h; simpa only [Category.assoc] using h)
    (fun a' Z hZ => by simp only [Category.assoc]; rw [hpt1 Z hZ]; exact hφ a' j Z hZ)
    (fun a' Z hZ hn => by simp only [Category.assoc] at hn; rw [hpt1 Z hZ] at hn; exact hφ0 a' j Z hZ hn)
    (fun a' Z hZ => by
      simp only [Category.assoc]; rw [hP2 Z hZ]; exact hφ a' j _ (UnitaryCusps.SectionsAsForms.neg_act ha hZ))
  refine ⟨YC, gC, b', hpbY, u', fun m => (eJ m).1, eJ.symm ⟨j, Quotient.mk _ 1⟩, κ, hj', hκ,
    fun m => ⟨fun γ hγ => gam_le hπ hKK hΓ (eJ m) γ ((hΓ' m γ).1 hγ), fun Z hZ => ⟨hP1 m Z hZ, fun a' => ?_⟩⟩,
    fun Z hZ => by rw [← hal]; exact hP2 Z hZ, fun a1 a2 Z h hZ => by rw [← hal]; exact hθc a1 a2 Z h hZ,
    act_clause ui us en lc hsC hψ hok' e hπ hker hKK hKδ hσ hΔ' u xj j hΓ hδ hcusp b' u' eJ hpt' hΓ'⟩
  by_cases hc : ⊤ ≤ (u.π (eJ m).1 Z ≫ b) ⁻¹ᵁ ω.U a'
  · have h1 := hφ' a' m Z hZ
    have h2 := hA m Z hZ
    rw [hP1 m Z hZ] at h1 h2
    obtain ⟨kk, hkk, hkke⟩ := eKh_mem c i (kapRep xj hπ (eJ m))⁻¹
    refine pu F c ε i R s₀ S ω o a' _ Z _ _ _ _ hU hs₀ hψ hsC hok hZ hc h2 (hpt _ Z hZ) ⟨kk, hkk, ?_⟩ h1 (hφ a' _ Z hZ)
    rw [hkke, xRep_val, map_inv, mul_inv_cancel_right]
  · rw [hφ0' a' m Z hZ (by rwa [hP1 m Z hZ]), hφ0 a' _ Z hZ hc]
end IwahoriModel.UnitaryUniformisation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open _root_.IwahoriModel
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel.UnitaryUniformisation.AdaptedActionComponents
open _root_.UnitaryCusps
section dat
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k}
theorem den_one (j : Fin (2 * D.g)) {q : ℚ} (h : q • D.e j ∈ D.Λ) : q.den = 1 := by
  have hs : ∑ l, (Pi.single j q.num : Fin (2 * D.g) → ℤ) l • D.e l = q.den • (q • D.e j) := by
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp), Pi.single_eq_same,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Int.cast_smul_eq_zsmul ℚ, Rat.den_mul_eq_num]
  have hd := D.e_ind q.den _ _ h hs j
  rw [Pi.single_eq_same] at hd
  exact Nat.Coprime.eq_one_of_dvd q.reduced.symm (Int.natCast_dvd.1 hd)
theorem sim_one (i : IwahoriModel.SG.Lev D) {δ : D.G} (hδ : δ ∈ i.K) :
    ∃ u : UnitaryShimuraModels.RatModInt ≃+ UnitaryShimuraModels.RatModInt, ∀ y y', D.ψ (δ • y) (δ • y') = u (D.ψ y y') := by
  obtain ⟨c, u, hc, h⟩ := D.G_sim δ
  have hK : ∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ := hδ.1
  have key : ∀ y, c • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by
    rw [D.perf (c • y), ← hK y, D.perf (δ • y)]
    constructor
    · intro H y'' hy''
      have h1 : δ⁻¹ • y'' ∈ D.Λ := by rw [← hK, smul_inv_smul]; exact hy''
      rw [← smul_inv_smul δ y'', h, H _ h1, map_zero]
    · intro H y' hy'
      apply u.injective
      rw [← h, H _ ((hK y').2 hy'), map_zero]
  have hc0 : c ≠ 0 := hc.ne'
  have j : Fin (2 * D.g) := ⟨0, by have := D.g_pos; omega⟩
  have h1 : c.den = 1 := den_one j ((key _).2 (D.e_mem j))
  have h2 : (c⁻¹).den = 1 := den_one j (by
    rw [← key, smul_smul, mul_inv_cancel₀ hc0, one_smul]; exact D.e_mem j)
  have e1 : c = c.num := (Rat.coe_int_num_of_den_eq_one h1).symm
  have e2 : c⁻¹ = (c⁻¹).num := (Rat.coe_int_num_of_den_eq_one h2).symm
  have e3 : c.num * (c⁻¹).num = 1 := by
    have : (c.num : ℚ) * ((c⁻¹).num : ℚ) = 1 := by rw [← e1, ← e2, mul_inv_cancel₀ hc0]
    exact_mod_cast this
  have hpos : 0 < c.num := Rat.num_pos.2 hc
  have hc1 : c = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one e3 with e | e
    · rw [e1, e]; rfl
    · omega
  exact ⟨u, fun y y' => by rw [h, hc1, one_smul]⟩
variable {Ω : Type} [Field Ω] {X : _root_.UnitaryShimuraModels.AbS Ω D.g} {ι : D.O →+* _root_.UnitaryShimuraModels.AbS.End X} {L : X.A.Modules} {t : ℕ}
def twM (i : IwahoriModel.SG.Lev D) (μ : IwahoriModel.SG.Mark D X ι L t) {δ : D.G} (hδ : δ ∈ i.K) : IwahoriModel.SG.Mark D X ι L t where
  η := μ.η.comp (DistribSMul.toAddMonoidHom D.V δ)
  lin b y := by
    show μ.η (δ • b • y) = _
    rw [D.G_lin, μ.lin]; rfl
  ker y := by
    show μ.η (δ • y) = 0 ↔ _
    rw [μ.ker, hδ.1]
  surj x n hn hx := by
    obtain ⟨y, hy⟩ := μ.surj x n hn hx
    exact ⟨δ⁻¹ • y, by show μ.η (δ • δ⁻¹ • y) = x; rw [smul_inv_smul, hy]⟩
  weil := by
    obtain ⟨ζ, hζ, h⟩ := μ.weil
    obtain ⟨u, hu⟩ := sim_one i hδ
    refine ⟨ζ.comp (AddMonoidHom.toMultiplicative u.toAddMonoidHom), hζ.comp u.injective, fun m y y' hm hy hy' => ?_⟩
    have hs : ∀ (n : ℕ) (a : D.V), n • δ • a = δ • n • a := fun n a =>
      ((DistribSMul.toAddMonoidHom D.V δ).map_nsmul n a).symm
    have hΛ : ∀ a, m • a ∈ D.Λ → m • δ • a ∈ D.Λ := fun a ha => by rw [hs]; exact (hδ.1 _).2 ha
    have H := h m (δ • y) (δ • y') hm (hΛ _ hy) (hΛ _ hy')
    rw [hs, hu] at H
    exact H
abbrev twP {s : 𝓞 k →+* Ω} (p : IwahoriModel.SG.InfiniteLevelPoint D s) (μ : IwahoriModel.SG.Mark D p.X p.i p.L 1) : IwahoriModel.SG.InfiniteLevelPoint D s := { p with μ := μ }
theorem isLevelImageBy_twist_levelGroup {s : 𝓞 k →+* Ω} (i : IwahoriModel.SG.Lev D) {p : IwahoriModel.SG.InfiniteLevelPoint D s} {δ : D.G} (hδ : δ ∈ i.K) {v : IwahoriModel.SG.NaiveModuliObject i Ω}
    {t : _root_.UnitaryShimuraModels.AbS.Hom p.X v.X} (h : IwahoriModel.SG.IsLevelImageBy i p v t) : IwahoriModel.SG.IsLevelImageBy i (twP p (twM i p.μ hδ)) v t := by
  have he : ∀ a, δ • a - a ∈ D.Λ → p.μ.η (δ • a) = p.μ.η a := fun a ha =>
    sub_eq_zero.1 (by rw [← map_sub]; exact (p.μ.ker _).2 ha)
  refine ⟨h.1, h.2.1, h.2.2.1, fun j => ?_, fun r => ?_⟩
  · show (p.μ.η (δ • ((i.n : ℚ)⁻¹ • D.e j))).1 ≫ _ = _
    rw [he _ (hδ.2.1 j)]; exact h.2.2.2.1 j
  · show (p.μ.η (δ • i.x r)).1 ≫ _ = _
    rw [he _ (hδ.2.2 r)]; exact h.2.2.2.2 r
end dat
end IwahoriModel.UnitaryUniformisation.AdaptedActionComponents
namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
open _root_.IwahoriModel.UnitaryUniformisation.AdaptedActionComponents in
theorem phiUniq (pd : PhiData) : PhiUniq := by
  intro F _ _ _ c ε i R _ _ _ s₀ S ω o a y Z x x' φ φ' _ _ _ _ _ _ hy hx _ ⟨k, hk, hxk⟩ h h'
  obtain ⟨hf, p, ob, hl, hu, hc⟩ := hx
  obtain ⟨δ, hδ, rfl⟩ := hk
  obtain ⟨χ, v, e₁, g, bs, t, Γ, e, jR, d, ℓ, Dt, e0, -, e2, e3, e4, e5, e6, -, -, e9, e10, e11⟩ :=
    pd F c i R s₀ (algebraMap R ℂ) S ω o a y Z x p ob hy hf hl hu hc
  have hb : ∀ r, (Dt : d.V →ₗ[ℂ] e₁.V) (Dt.symm (bs r)) = bs r := fun r => Dt.apply_symm_apply _
  have hx' : x' = x * c.eG δ := Subtype.ext hxk
  subst hx'
  have hη : ∀ z, ((twP p (twM i p.μ hδ)).μ.η (c.eV.symm (((x * c.eG δ)⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector z))).1 =
      (e.symm (jR (archimedeanEmbeddingVector z) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1 := fun z => by
    rw [← e9 z]
    show (p.μ.η (δ • c.eV.symm (((x * c.eG δ)⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector z))).1 = _
    have E : δ • c.eV.symm (((x * c.eG δ)⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector z) = c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector z) := by
      apply c.eV.injective
      rw [c.groupEquiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, mulVec_mulVec, ← Units.val_mul,
        ← Subgroup.coe_mul, _root_.mul_inv_rev, mul_inv_cancel_left]
    rw [E]
  rw [h χ v e₁ g bs p t Γ e jR d ℓ Dt _ e0 e2 e3 e4 e5 e6 e9 e10 e11 hb,
    h' χ v e₁ g bs (twP p (twM i p.μ hδ)) t Γ e jR d ℓ Dt _ e0 e2 e3 (isLevelImageBy_twist_levelGroup i hδ e4) e5 e6 hη e10 e11 hb]
end IwahoriModel.UnitaryUniformisation
end
end
