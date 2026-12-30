import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.Statements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.SphericalEigenvalues
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LocalFactor
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.GoodPlaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.FixedVectorRefinement
import Gln.Reciprocity.RegularWeight.FieldTheory.AuxiliaryFields.SolubleChainField
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.BaseLevelMatrices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.IwahoriFixedVectors
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriLocalHeckeOperators
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData FramedDeformation.LocalFactorTranslation FramedDeformation.TWLevelLocalFactors
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  {U₀ : Set (Ideal Zb)} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {u : ℕ → Ql l} {φ : G} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'}
  (hR : IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ)
include hR

theorem finite_iwahori_quotient_cap (d : TameTaylorWilesSystems.Gv w m) : Finite (TameTaylorWilesSystems.IwahoriSubgroup₃ w m ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) d) :=
  (TameTaylorWilesSystems.finIdx _ w m (fun i => i.val) (fun i => i.val) d).1

theorem locU : LocalLevelFactor (𝒜.Fc.i w) (𝒜.Fc.p w) 𝒜.U (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) := ⟨hR.pi, hR.cm, hR.iU, hR.projMemIwahoriOfMem⟩

theorem iwahoriLocalFactor_taylorWilesLevel (hD : D.Ok) {q n : ℕ} {Q : TaylorWilesPrimes q} (hQ : Q.Ok l n D.F D.L D.T) (M : ℕ) :
    LocalLevelFactor (𝒜.Fc.i w) (𝒜.Fc.p w) (KlQ 𝒜 Q M) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) where
  pi := hR.pi
  cm := hR.cm
  iK k hk := mem_twLevel.2 ⟨hR.iU k hk, fun j => by
    rw [(hR.po _ (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j)).1 k]; exact Subgroup.one_mem _⟩
  pK u hu := hR.projMemIwahoriOfMem u (mem_twLevel.1 hu).1

theorem weight_mul_iwahori_eq : ∀ g ∈ 𝒜.U, ∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m, FramedDeformation.TWHeckeSamePlaceComm.weightMatrixPadicClosure 𝒜 (g * 𝒜.Fc.i w h) = FramedDeformation.TWHeckeSamePlaceComm.weightMatrixPadicClosure 𝒜 g :=
  fun g hg h hh => by show (𝒜.τ _).map _ = (𝒜.τ g).map _; rw [hR.iwahori_invariant g hg h hh]

omit hR in
def strip {A : Type} [CommRing A] (τ' : 𝒜.Γ → Matrix 𝒜.ι₀ 𝒜.ι₀ A) (w : TameTaylorWilesSystems.Pl D.L) : 𝒜.Γ → Matrix 𝒜.ι₀ 𝒜.ι₀ A :=
  fun g => τ' (g * (𝒜.Fc.i w (𝒜.Fc.p w g))⁻¹)

theorem strip_inv {A : Type} [CommRing A] (τ' : 𝒜.Γ → Matrix 𝒜.ι₀ 𝒜.ι₀ A) (g : 𝒜.Γ) (h : TameTaylorWilesSystems.Gv w m) :
    strip τ' w (g * 𝒜.Fc.i w h) = strip τ' w g := by
  simp only [strip, map_mul, hR.pi, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

theorem strip_eq {A : Type} [CommRing A] {τ' : 𝒜.Γ → Matrix 𝒜.ι₀ 𝒜.ι₀ A}
    (hwk : ∀ g ∈ 𝒜.U, ∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m, τ' (g * 𝒜.Fc.i w h) = τ' g) {g : 𝒜.Γ} (hg : g ∈ 𝒜.U) :
    strip τ' w g = τ' g := by
  have h1 : 𝒜.Fc.i w (𝒜.Fc.p w g) ∈ 𝒜.U := hR.iU _ (hR.projMemIwahoriOfMem g hg)
  have := hwk _ (𝒜.U.mul_mem hg (𝒜.U.inv_mem h1)) _ (hR.projMemIwahoriOfMem g hg)
  rw [inv_mul_cancel_right] at this
  exact this.symm

theorem tr_comm {w' : TameTaylorWilesSystems.Pl D.L} (hw' : TameTaylorWilesSystems.Gd D.F D.T w') (A : Type) [CommRing A] (x : TameTaylorWilesSystems.Gv w m)
    (y : TameTaylorWilesSystems.Gv w' m) : 𝒜.Fc.tr w A 𝒜.ι₀ x * 𝒜.Fc.tr w' A 𝒜.ι₀ y = 𝒜.Fc.tr w' A 𝒜.ι₀ y * 𝒜.Fc.tr w A 𝒜.ι₀ x := by
  have c := hR.cm (𝒜.Fc.i w' y) x ((hR.po w' hw').2 y)
  ext f z i
  simp only [Module.End.mul_apply, TameTaylorWilesSystems.Fac.tr, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_assoc, mul_assoc, c.eq]

section hk
variable {V : Subgroup 𝒜.Γ} (hVU : V ≤ 𝒜.U) (hL : LocalLevelFactor (𝒜.Fc.i w) (𝒜.Fc.p w) V (TameTaylorWilesSystems.IwahoriSubgroup₃ w m)) {A : Type}
  [CommRing A] {τ' : 𝒜.Γ → Matrix 𝒜.ι₀ 𝒜.ι₀ A} (hr : TameTaylorWilesSystems.RepOn 𝒜.U τ')
  (hwk : ∀ g ∈ 𝒜.U, ∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m, τ' (g * 𝒜.Fc.i w h) = τ' g)
include hVU hL hr hwk

theorem forms_strip : TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ V τ' = TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ V (strip τ' w) :=
  TameTaylorWilesSystems.IntegralEigenvalues₂.Fm_congr_of_eq_on_level fun u hu => (strip_eq hR hwk (hVU hu)).symm

theorem rep_strip : TameTaylorWilesSystems.RepOn V (strip τ' w) :=
  ⟨by rw [strip_eq hR hwk 𝒜.U.one_mem]; exact hr.1, fun a ha b hb => by
    rw [strip_eq hR hwk (hVU (V.mul_mem ha hb)), strip_eq hR hwk (hVU ha), strip_eq hR hwk (hVU hb)]
    exact hr.2 a (hVU ha) b (hVU hb)⟩

theorem hk_eq_hk_strip (g : 𝒜.Γ) : TameTaylorWilesSystems.hk V V τ' g = TameTaylorWilesSystems.hk V V (strip τ' w) g := by
  unfold TameTaylorWilesSystems.hk
  refine finsum_congr fun c => ?_
  ext f x i
  simp only [TameTaylorWilesSystems.sh, LinearMap.coe_mk, AddHom.coe_mk]
  rw [strip_eq hR hwk (hVU (c.out : V).2)]

variable {f : 𝒜.Γ → 𝒜.ι₀ → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ V τ')
include hf

theorem hecke_eq_localHecke (d : TameTaylorWilesSystems.Gv w m) :
    TameTaylorWilesSystems.hk V V τ' (𝒜.Fc.i w d) f = TameTaylorWilesSystems.hkR (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 d f := by
  have := finite_iwahori_quotient_cap hR d
  rw [forms_strip hR hVU hL hr hwk] at hf
  rw [hk_eq_hk_strip hR hVU hL hr hwk]
  exact FramedDeformation.LocalFactorHecke.hk_eq hL (rep_strip hR hVU hL hr hwk) (strip_inv hR τ') hf d

theorem localHecke_mem_forms (d : TameTaylorWilesSystems.Gv w m) :
    TameTaylorWilesSystems.hkR (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 d f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ V τ' := by
  have := finite_iwahori_quotient_cap hR d
  rw [forms_strip hR hVU hL hr hwk] at hf ⊢
  exact FramedDeformation.LocalFactorHecke.localHeckeOp_mem_forms hL (rep_strip hR hVU hL hr hwk) (strip_inv hR τ') hf d

theorem mem_iwahoriFixed : f ∈ TameTaylorWilesSystems.Iso (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 := by
  rw [forms_strip hR hVU hL hr hwk] at hf
  exact form_mem_isotypic_localLevel hL (rep_strip hR hVU hL hr hwk) (strip_inv hR τ') hf
end hk
end FramedDeformation.IwahoriLocalHeckeOperators
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison WeilDeligneTheory LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.IwahoriHeckeCommutation₂
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData FramedDeformation.LocalFactorTranslation FramedDeformation.TWLevelLocalFactors FramedDeformation.PlaceInertiaFrobeniusLemmas FramedDeformation.LocalGenericFactor FramedDeformation.LevelPlaceValuation
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

theorem valuation_taylorWilesUnit {q n : ℕ} {Q : TaylorWilesPrimes q} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T) (i : Fin q) :
    Valued.v ((uQ (D := D) Q i : (TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i))ˣ) : TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i)) = 1 := by
  have hP : (Q.P i).IsMaximal := hQ.max i
  have hov : TameTaylorWilesSystems.Ov (taylorWilesPlace (D := D) Q i) (Q.P i) := liesOver_epsilon_place hP
  have hτI : Q.τ i ∈ LocalInertiaGroup D.L (Q.P i) := ⟨(hQ.tame i).1.1, hD.cm.unr _ hP (hQ.tame i).1⟩
  have vτ := unit_rc ClassFieldsTheory.classFieldTheory_of_reciprocity hov hτI
  have eτ : ((uQ (D := D) Q i : (TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i))ˣ) : TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i)) =
      TameTaylorWilesSystems.rc (taylorWilesPlace (D := D) Q i) (Q.P i) (Q.τ i) := by
    unfold uQ; rw [dif_neg (val_ne (z := 0) (by rw [vτ, WithZero.exp_zero])), Units.val_mk0]
  rw [eτ]; exact vτ

variable {U₀ : Set (Ideal Zb)} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {u : ℕ → Ql l} {φ : G}
  {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} (hR : IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ)
include hR

theorem localHecke_diagonalPower_comm {A : Type} [CommRing A] {F : 𝒜.Γ → 𝒜.ι₀ → A}
    (hF : F ∈ TameTaylorWilesSystems.Iso (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1) (j j' : ℕ) :
    TameTaylorWilesSystems.hkR (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j))
      (TameTaylorWilesSystems.hkR (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j')) F) =
    TameTaylorWilesSystems.hkR (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j'))
      (TameTaylorWilesSystems.hkR (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) F) := by
  have hχ : ∀ k : Fin m, TameTaylorWilesSystems.IsTameChar w ((fun (_ : Fin m) (_ : TameTaylorWilesSystems.Fv w) => (1 : A)) k) :=
    fun _ => ⟨rfl, fun _ _ _ _ => (mul_one _).symm, fun _ _ => rfl⟩
  have hc : TameTaylorWilesSystems.chB w (fun i : Fin m => i.val) (fun (_ : Fin m) (_ : TameTaylorWilesSystems.Fv w) => (1 : A)) = 1 :=
    funext fun g => by simp [TameTaylorWilesSystems.chB]
  have key := fun (n n' : Fin m → ℤ) (hn : Antitone n) (hn' : Antitone n') =>
    TameTaylorWilesSystems.uComm TameTaylorWilesSystems.finIdx _ w m A _ (𝒜.Fc.tr w A 𝒜.ι₀) (fun _ _ => 1) ϖ n n' hχ hR.unif hn hn' F
      (by rw [hc]; exact hF)
  simp only [hc] at key
  rw [FramedDeformation.IwahoriPowerDiagonalHecke.diagonalPowerOnSet_eq_dia_indicatorExponent, FramedDeformation.IwahoriPowerDiagonalHecke.diagonalPowerOnSet_eq_dia_indicatorExponent, (key _ _ (FramedDeformation.IwahoriPowerDiagonalHecke.ex_anti j) (FramedDeformation.IwahoriPowerDiagonalHecke.ex_anti j')).2,
    (key _ _ (FramedDeformation.IwahoriPowerDiagonalHecke.ex_anti j') (FramedDeformation.IwahoriPowerDiagonalHecke.ex_anti j)).2, add_comm]

section gd
variable {w' : TameTaylorWilesSystems.Pl D.L} (hw' : TameTaylorWilesSystems.Gd D.F D.T w') (A : Type) [CommRing A]
include hw'

theorem localHecke_comm_translation (K2 : Subgroup (TameTaylorWilesSystems.Gv w' m)) (d' : TameTaylorWilesSystems.Gv w' m) (x : TameTaylorWilesSystems.Gv w m) :
    TameTaylorWilesSystems.hkR (𝒜.Fc.tr w' A 𝒜.ι₀) K2 K2 1 d' * 𝒜.Fc.tr w A 𝒜.ι₀ x =
      𝒜.Fc.tr w A 𝒜.ι₀ x * TameTaylorWilesSystems.hkR (𝒜.Fc.tr w' A 𝒜.ι₀) K2 K2 1 d' :=
  TameTaylorWilesSystems.CommonEigenvectors.doubleCoset_hecke_comm_of_comm (𝒜.Fc.tr w' A 𝒜.ι₀) K2 K2 1 d' (𝒜.Fc.tr w A 𝒜.ι₀ x) fun y =>
    (FramedDeformation.IwahoriLocalHeckeOperators.tr_comm hR hw' A x y).symm

theorem localHecke_comm_localHecke (K2 : Subgroup (TameTaylorWilesSystems.Gv w' m)) (d : TameTaylorWilesSystems.Gv w m) (d' : TameTaylorWilesSystems.Gv w' m) :
    TameTaylorWilesSystems.hkR (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 d * TameTaylorWilesSystems.hkR (𝒜.Fc.tr w' A 𝒜.ι₀) K2 K2 1 d' =
      TameTaylorWilesSystems.hkR (𝒜.Fc.tr w' A 𝒜.ι₀) K2 K2 1 d' * TameTaylorWilesSystems.hkR (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 d :=
  TameTaylorWilesSystems.CommonEigenvectors.doubleCoset_hecke_comm_of_comm (𝒜.Fc.tr w A 𝒜.ι₀) _ _ 1 d _ fun x => (localHecke_comm_translation hR hw' A K2 d' x).symm

theorem iwahoriHecke_comm_translation (d : TameTaylorWilesSystems.Gv w m) (y : TameTaylorWilesSystems.Gv w' m) :
    TameTaylorWilesSystems.hkR (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 d * 𝒜.Fc.tr w' A 𝒜.ι₀ y =
      𝒜.Fc.tr w' A 𝒜.ι₀ y * TameTaylorWilesSystems.hkR (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 d :=
  TameTaylorWilesSystems.CommonEigenvectors.doubleCoset_hecke_comm_of_comm (𝒜.Fc.tr w A 𝒜.ι₀) _ _ 1 d _ fun x => FramedDeformation.IwahoriLocalHeckeOperators.tr_comm hR hw' A x y
end gd
end FramedDeformation.IwahoriHeckeCommutation₂
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.IwahoriOperatorCommutation₂
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData FramedDeformation.LocalFactorTranslation FramedDeformation.TWLevelLocalFactors FramedDeformation.TWHeckeOperatorsApart FramedDeformation.IwahoriLocalHeckeOperators FramedDeformation.IwahoriHeckeCommutation₂
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  {U₀ : Set (Ideal Zb)} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {u : ℕ → Ql l} {φ : G} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'}
  (hR : IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ)

theorem integralOperatorU_eq_self_of_not_le {V : Subgroup 𝒜.Γ} {j : ℕ} (hj : ¬ j ≤ m) (F : 𝒜.Γ → 𝒜.ι₀ → OE E) : opW 𝒜 w ϖ V j F = F := by
  unfold opW; rw [if_neg hj]; rfl

include hR
section lev
variable {V : Subgroup 𝒜.Γ} (hVU : V ≤ 𝒜.U) (hL : LocalLevelFactor (𝒜.Fc.i w) (𝒜.Fc.p w) V (TameTaylorWilesSystems.IwahoriSubgroup₃ w m))
  {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ V 𝒜.τ)
include hVU hL hf

theorem integralOperatorU_eq_localHecke (j : ℕ) (hj : j ≤ m) : opW 𝒜 w ϖ V j f =
    TameTaylorWilesSystems.hkR (𝒜.Fc.tr w (OE E) 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) f := by
  unfold opW gam; rw [if_pos hj]; exact hecke_eq_localHecke hR hVU hL 𝒜.A.rep hR.iwahori_invariant hf _

theorem integralOperatorU_mem_forms (j : ℕ) : opW 𝒜 w ϖ V j f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ V 𝒜.τ := by
  by_cases hj : j ≤ m
  · rw [integralOperatorU_eq_localHecke hR hVU hL hf j hj]; exact localHecke_mem_forms hR hVU hL 𝒜.A.rep hR.iwahori_invariant hf _
  · rw [integralOperatorU_eq_self_of_not_le hj]; exact hf

theorem integralOperatorU_comm (j j' : ℕ) : opW 𝒜 w ϖ V j (opW 𝒜 w ϖ V j' f) = opW 𝒜 w ϖ V j' (opW 𝒜 w ϖ V j f) := by
  by_cases hj : j ≤ m <;> by_cases hj' : j' ≤ m
  · rw [integralOperatorU_eq_localHecke hR hVU hL hf j' hj', integralOperatorU_eq_localHecke hR hVU hL (localHecke_mem_forms hR hVU hL 𝒜.A.rep hR.iwahori_invariant hf _) j hj,
      integralOperatorU_eq_localHecke hR hVU hL hf j hj, integralOperatorU_eq_localHecke hR hVU hL (localHecke_mem_forms hR hVU hL 𝒜.A.rep hR.iwahori_invariant hf _) j' hj']
    exact localHecke_diagonalPower_comm hR (mem_iwahoriFixed hR hVU hL 𝒜.A.rep hR.iwahori_invariant hf) j j'
  · rw [integralOperatorU_eq_self_of_not_le hj', integralOperatorU_eq_self_of_not_le hj']
  · rw [integralOperatorU_eq_self_of_not_le hj, integralOperatorU_eq_self_of_not_le hj]
  · simp only [integralOperatorU_eq_self_of_not_le hj, integralOperatorU_eq_self_of_not_le hj']

theorem integralOperatorU_comm_localHecke {w' : TameTaylorWilesSystems.Pl D.L} (hw' : TameTaylorWilesSystems.Gd D.F D.T w') (K2 : Subgroup (TameTaylorWilesSystems.Gv w' m)) (d' : TameTaylorWilesSystems.Gv w' m)
    (hp : TameTaylorWilesSystems.hkR (𝒜.Fc.tr w' (OE E) 𝒜.ι₀) K2 K2 1 d' f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ V 𝒜.τ) (j : ℕ) :
    opW 𝒜 w ϖ V j (TameTaylorWilesSystems.hkR (𝒜.Fc.tr w' (OE E) 𝒜.ι₀) K2 K2 1 d' f) =
      TameTaylorWilesSystems.hkR (𝒜.Fc.tr w' (OE E) 𝒜.ι₀) K2 K2 1 d' (opW 𝒜 w ϖ V j f) := by
  by_cases hj : j ≤ m
  · rw [integralOperatorU_eq_localHecke hR hVU hL hp j hj, integralOperatorU_eq_localHecke hR hVU hL hf j hj]
    exact LinearMap.congr_fun (localHecke_comm_localHecke hR hw' (OE E) K2 _ d') f
  · rw [integralOperatorU_eq_self_of_not_le hj, integralOperatorU_eq_self_of_not_le hj]

theorem integralOperatorU_comm_translation {w' : TameTaylorWilesSystems.Pl D.L} (hw' : TameTaylorWilesSystems.Gd D.F D.T w') (y : TameTaylorWilesSystems.Gv w' m)
    (hp : 𝒜.Fc.tr w' (OE E) 𝒜.ι₀ y f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ V 𝒜.τ) (j : ℕ) :
    opW 𝒜 w ϖ V j (𝒜.Fc.tr w' (OE E) 𝒜.ι₀ y f) = 𝒜.Fc.tr w' (OE E) 𝒜.ι₀ y (opW 𝒜 w ϖ V j f) := by
  by_cases hj : j ≤ m
  · rw [integralOperatorU_eq_localHecke hR hVU hL hp j hj, integralOperatorU_eq_localHecke hR hVU hL hf j hj]
    exact LinearMap.congr_fun (iwahoriHecke_comm_translation hR hw' (OE E) _ y) f
  · rw [integralOperatorU_eq_self_of_not_le hj, integralOperatorU_eq_self_of_not_le hj]
end lev

omit hR in
theorem hyperspecialLocalFactor_of_good {w' : TameTaylorWilesSystems.Pl D.L} (hw' : TameTaylorWilesSystems.Gd D.F D.T w') :
    LocalLevelFactor (𝒜.Fc.i w') (𝒜.Fc.p w') 𝒜.U (TameTaylorWilesSystems.Kx w' m) :=
  ⟨𝒜.Fc.pi _ hw', 𝒜.Fc.cm _ hw', 𝒜.Fc.iU _ hw', 𝒜.Fc.pU _ hw'⟩

omit hR in
theorem kl_le {q : ℕ} {Q : TaylorWilesPrimes q} {M : ℕ} : KlQ 𝒜 Q M ≤ 𝒜.U := fun _ hu => (mem_twLevel.1 hu).1

theorem comm_G (hD : D.Ok) {q n : ℕ} {Q : TaylorWilesPrimes q} (hQ : Q.Ok l n D.F D.L D.T) (j : ℕ)
    {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M1 𝒜 Q (l ^ n)) (s : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) :
    opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j (TameSemisimpleStatements.opG 𝒜 Q n s f) =
      TameSemisimpleStatements.opG 𝒜 Q n s (opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f) := by
  have hL := iwahoriLocalFactor_taylorWilesLevel hR hD hQ (l ^ n)
  have hW := integralOperatorU_mem_forms hR kl_le hL hf j
  rcases s with x | z | z
  · show opW 𝒜 w ϖ _ j (TameSemisimpleStatements.opX 𝒜 Q n x f) = TameSemisimpleStatements.opX 𝒜 Q n x (opW 𝒜 w ϖ _ j f)
    unfold TameSemisimpleStatements.opX
    rw [x_eq hD hQ 𝒜 _ 𝒜.A.rep 𝒜.A.inv hf x, x_eq hD hQ 𝒜 _ 𝒜.A.rep 𝒜.A.inv hW x]
    exact integralOperatorU_comm_localHecke hR kl_le hL hf (goodPlace_plc x.1) _ _ (x_pres hD hQ 𝒜 _ 𝒜.A.rep 𝒜.A.inv hf x _) j
  · show opW 𝒜 w ϖ _ j (TameSemisimpleStatements.opD 𝒜 Q n z f) = TameSemisimpleStatements.opD 𝒜 Q n z (opW 𝒜 w ϖ _ j f)
    unfold TameSemisimpleStatements.opD
    have hh : NormFunctor.diagonalUnitAt (uQ (D := D) Q z.1) z.2 ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ (taylorWilesPlace (D := D) Q z.1) m := by
      show TameTaylorWilesSystems.uniformiserDiagonal₂ _ (FramedDeformation.IwahoriPowerDiagonalHecke.indicatorExponent₂ {z.2}) ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ _ m
      exact NormFunctor.HeckeCompositionNormalizer.diagonal_unit_zpow_mem_iwahori (valuation_taylorWilesUnit hD hQ z.1) _
    exact integralOperatorU_comm_translation hR kl_le hL hf (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ z.1) _ (d_pres hD hQ 𝒜 _ 𝒜.A.rep 𝒜.A.inv hf z.1 hh) j
  · show opW 𝒜 w ϖ _ j (TameSemisimpleStatements.opU 𝒜 Q n z f) = TameSemisimpleStatements.opU 𝒜 Q n z (opW 𝒜 w ϖ _ j f)
    unfold TameSemisimpleStatements.opU
    rw [q_eq hD hQ 𝒜 _ 𝒜.A.rep 𝒜.A.inv hf z.1, q_eq hD hQ 𝒜 _ 𝒜.A.rep 𝒜.A.inv hW z.1]
    exact integralOperatorU_comm_localHecke hR kl_le hL hf (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ z.1) _ _ (q_pres hD hQ 𝒜 _ 𝒜.A.rep 𝒜.A.inv hf z.1 _) j

theorem comm_T (j : ℕ) {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M0 𝒜) (w' : TameTaylorWilesSystems.Pl D.L) (k : ℕ) (hg : Good D w') :
    opW 𝒜 w ϖ 𝒜.U j (opT 𝒜 w' k f) = opT 𝒜 w' k (opW 𝒜 w ϖ 𝒜.U j f) := by
  have hw' := hg.1
  have hL' := hyperspecialLocalFactor_of_good (𝒜 := 𝒜) hw'
  have hW := integralOperatorU_mem_forms hR le_rfl (locU hR) hf j
  unfold opT
  have := (TameTaylorWilesSystems.finIdx _ w' m (fun _ => 0) (fun _ => 0) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 w') (TameTaylorWilesSystems.firstS m k))).1
  rw [FramedDeformation.LocalFactorHecke.hk_eq hL' 𝒜.A.rep (𝒜.A.inv w' hw') hf _, FramedDeformation.LocalFactorHecke.hk_eq hL' 𝒜.A.rep (𝒜.A.inv w' hw') hW _]
  exact integralOperatorU_comm_localHecke hR le_rfl (locU hR) hf hw' _ _ (FramedDeformation.LocalFactorHecke.localHeckeOp_mem_forms hL' 𝒜.A.rep (𝒜.A.inv w' hw') hf _) j
end FramedDeformation.IwahoriOperatorCommutation₂

open FramedDeformation.IwahoriOperatorCommutation₂ in
theorem FramedDeformation.IwahoriPlaceData.wMem_holds : FramedDeformation.IwahoriPlaceData.T.IwahoriOperatorsPreserveForms := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ 𝒜 hR hD
  refine ⟨fun q Q n hQ j f hf => integralOperatorU_mem_forms hR kl_le (FramedDeformation.IwahoriLocalHeckeOperators.iwahoriLocalFactor_taylorWilesLevel hR hD hQ (l ^ n)) hf j,
    fun q Q n hQ j f hf => ⟨fun j' => integralOperatorU_comm hR kl_le (FramedDeformation.IwahoriLocalHeckeOperators.iwahoriLocalFactor_taylorWilesLevel hR hD hQ (l ^ n)) hf j j',
      fun s => comm_G hR hD hQ j hf s⟩,
    fun j f hf => integralOperatorU_mem_forms hR le_rfl (FramedDeformation.IwahoriLocalHeckeOperators.locU hR) hf j,
    fun j f hf => ⟨fun j' => integralOperatorU_comm hR le_rfl (FramedDeformation.IwahoriLocalHeckeOperators.locU hR) hf j j',
      fun w' k hg => comm_T hR j hf w' k hg⟩⟩

theorem FramedDeformation.IwahoriPlaceData.wStab_holds : FramedDeformation.IwahoriPlaceData.T.IwahoriOperatorsPreserveConstituents := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ 𝒜 hR hD q Q n hQ x j f hf
  have hf1 := (Submodule.mem_inf.1 hf).1
  have hf2 := (Submodule.mem_inf.1 hf).2
  unfold FramedDeformation.DefiniteIwahoriStatements.iwahoriOperatorU
  split_ifs with hj
  · unfold FramedDeformation.DefiniteIwahoriStatements.gam
    rw [FramedDeformation.IwahoriLocalHeckeOperators.hecke_eq_localHecke hR FramedDeformation.IwahoriOperatorCommutation₂.kl_le (FramedDeformation.IwahoriLocalHeckeOperators.iwahoriLocalFactor_taylorWilesLevel hR hD hQ (l ^ n)) (FramedDeformation.TWHeckeSamePlaceComm.repOn_weightMatrixPadicClosure 𝒜)
      (FramedDeformation.IwahoriLocalHeckeOperators.weight_mul_iwahori_eq hR) hf2]
    have := FramedDeformation.IwahoriLocalHeckeOperators.finite_iwahori_quotient_cap hR (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j))
    exact TameTaylorWilesSystems.HeckeOperatorCongruence.heckeOp_mem_invariantSubmodule _ 1 _ (𝒜.A.V x) (fun h F hF => hR.translate_stable x h F hF) hf1
  · exact hf1

end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriOrbitPullback
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData

theorem globalHeckeEqLocal_holds : T.IwahoriOperatorGlobalEqLocal := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ 𝒜 hR hD q Q n hQ f hf
  have hVU : KlQ 𝒜 Q (l ^ n) ≤ 𝒜.U := inf_le_left
  have hL := FramedDeformation.IwahoriLocalHeckeOperators.iwahoriLocalFactor_taylorWilesLevel hR hD hQ (l ^ n)
  have hwk := FramedDeformation.IwahoriLocalHeckeOperators.weight_mul_iwahori_eq hR
  have hf' : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q (l ^ n)) (FramedDeformation.TWHeckeSamePlaceComm.weightMatrixPadicClosure 𝒜) := hf
  refine ⟨FramedDeformation.IwahoriLocalHeckeOperators.mem_iwahoriFixed hR hVU hL (FramedDeformation.TWHeckeSamePlaceComm.repOn_weightMatrixPadicClosure 𝒜) hwk hf', fun j hj => ?_⟩
  unfold iwahoriOperatorU gam
  rw [if_pos hj]
  exact FramedDeformation.IwahoriLocalHeckeOperators.hecke_eq_localHecke hR hVU hL (FramedDeformation.TWHeckeSamePlaceComm.repOn_weightMatrixPadicClosure 𝒜) hwk hf' _

end FramedDeformation.IwahoriOrbitPullback

end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.LocalLevelIsotypic
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData FramedDeformation.LocalFactorTranslation FramedDeformation.TWLevelLocalFactors
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  {w : TameTaylorWilesSystems.Pl D.L} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} (hR : IwahoriPlaceLocalData 𝒜 w)
include hR

theorem taylorWilesLevel_iwahoriLocalFactor (hD : D.Ok) {q n : ℕ} {Q : TaylorWilesPrimes q} (hQ : Q.Ok l n D.F D.L D.T) (M : ℕ) :
    LocalLevelFactor (𝒜.Fc.i w) (𝒜.Fc.p w) (KlQ 𝒜 Q M) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) where
  pi := hR.pi
  cm := hR.cm
  iK k hk := mem_twLevel.2 ⟨hR.iU k hk, fun j => by
    rw [(hR.po _ (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j)).1 k]; exact Subgroup.one_mem _⟩
  pK u hu := hR.projMemIwahori u (mem_twLevel.1 hu).1

theorem weight_iwahori_invariant : ∀ g ∈ 𝒜.U, ∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m, FramedDeformation.TWHeckeSamePlaceComm.weightMatrixPadicClosure 𝒜 (g * 𝒜.Fc.i w h) = FramedDeformation.TWHeckeSamePlaceComm.weightMatrixPadicClosure 𝒜 g :=
  fun g hg h hh => by show (𝒜.τ _).map _ = (𝒜.τ g).map _; rw [hR.iwahori_invariant g hg h hh]

theorem strip_inv {A : Type} [CommRing A] (τ' : 𝒜.Γ → Matrix 𝒜.ι₀ 𝒜.ι₀ A) (g : 𝒜.Γ) (h : TameTaylorWilesSystems.Gv w m) :
    FramedDeformation.IwahoriLocalHeckeOperators.strip τ' w (g * 𝒜.Fc.i w h) = FramedDeformation.IwahoriLocalHeckeOperators.strip τ' w g := by
  simp only [FramedDeformation.IwahoriLocalHeckeOperators.strip, map_mul, hR.pi, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

theorem strip_eq {A : Type} [CommRing A] {τ' : 𝒜.Γ → Matrix 𝒜.ι₀ 𝒜.ι₀ A}
    (hwk : ∀ g ∈ 𝒜.U, ∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m, τ' (g * 𝒜.Fc.i w h) = τ' g) {g : 𝒜.Γ} (hg : g ∈ 𝒜.U) :
    FramedDeformation.IwahoriLocalHeckeOperators.strip τ' w g = τ' g := by
  have h1 : 𝒜.Fc.i w (𝒜.Fc.p w g) ∈ 𝒜.U := hR.iU _ (hR.projMemIwahori g hg)
  have := hwk _ (𝒜.U.mul_mem hg (𝒜.U.inv_mem h1)) _ (hR.projMemIwahori g hg)
  rw [inv_mul_cancel_right] at this
  exact this.symm

section hk
variable {V : Subgroup 𝒜.Γ} (hVU : V ≤ 𝒜.U) (hL : LocalLevelFactor (𝒜.Fc.i w) (𝒜.Fc.p w) V (TameTaylorWilesSystems.IwahoriSubgroup₃ w m)) {A : Type}
  [CommRing A] {τ' : 𝒜.Γ → Matrix 𝒜.ι₀ 𝒜.ι₀ A} (hr : TameTaylorWilesSystems.RepOn 𝒜.U τ')
  (hwk : ∀ g ∈ 𝒜.U, ∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m, τ' (g * 𝒜.Fc.i w h) = τ' g)
include hVU hL hr hwk

theorem forms_strip : TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ V τ' = TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ V (FramedDeformation.IwahoriLocalHeckeOperators.strip τ' w) :=
  TameTaylorWilesSystems.IntegralEigenvalues₂.Fm_congr_of_eq_on_level fun u hu => (strip_eq hR hwk (hVU hu)).symm

theorem rep_strip : TameTaylorWilesSystems.RepOn V (FramedDeformation.IwahoriLocalHeckeOperators.strip τ' w) :=
  ⟨by rw [strip_eq hR hwk 𝒜.U.one_mem]; exact hr.1, fun a ha b hb => by
    rw [strip_eq hR hwk (hVU (V.mul_mem ha hb)), strip_eq hR hwk (hVU ha), strip_eq hR hwk (hVU hb)]
    exact hr.2 a (hVU ha) b (hVU hb)⟩

theorem mem_iwahoriFixed_of_mem_forms {f : 𝒜.Γ → 𝒜.ι₀ → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ V τ') :
    f ∈ TameTaylorWilesSystems.Iso (𝒜.Fc.tr w A 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 := by
  rw [forms_strip hR hVU hL hr hwk] at hf
  exact form_mem_isotypic_localLevel hL (rep_strip hR hVU hL hr hwk) (strip_inv hR τ') hf
end hk

theorem mem_iso_iwahori_of_mem_FmQ_KlQ (hD : D.Ok) {q n : ℕ} {Q : TaylorWilesPrimes q} (hQ : Q.Ok l n D.F D.L D.T) {f : 𝒜.Γ → 𝒜.ι₀ → Ql l}
    (hf : f ∈ FmQ 𝒜 (KlQ 𝒜 Q (l ^ n))) : f ∈ TameTaylorWilesSystems.Iso (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 :=
  mem_iwahoriFixed_of_mem_forms hR (inf_le_left : KlQ 𝒜 Q (l ^ n) ≤ 𝒜.U) (taylorWilesLevel_iwahoriLocalFactor hR hD hQ (l ^ n)) (FramedDeformation.TWHeckeSamePlaceComm.repOn_weightMatrixPadicClosure 𝒜) (weight_iwahori_invariant hR) hf

end FramedDeformation.LocalLevelIsotypic

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

namespace FramedDeformation.IwahoriEigenvectorOfFixed

theorem iwEig_of_fix {K : CharactersWithLocalConditions.Fld} [NumberField K] {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
    (π : Cusp K (Fin m)) (w : TameTaylorWilesSystems.Pl K) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (hϖ : TameTaylorWilesSystems.Unif ϖ) (hg : (π.loc w).Good)
    (y : (π.loc w).Y) (y0 : y ≠ 0) (hy : ∀ k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m, (π.loc w).π k y = y) :
    ∃ u : ℕ → Ql l, FramedDeformation.IwahoriSelfPatching.HasIwahoriEigenvector₂ ι π w ϖ u := by
  obtain ⟨α, hα⟩ := EichlerShimuraIwahori.RefinementOfIwahoriFixedVector.hasIwahoriEigenvector_of_fix K w m (π.loc w) hg
    ⟨y, y0, fun k hk => hy k (by rw [EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.iwahori_local_eq_iwahori]; exact hk)⟩
  exact ⟨_, EichlerShimuraIwahori.IwahoriEigenvalueComparison.iwEig_of_hasIwahoriEigenvector ι π w ϖ hϖ α hα⟩

theorem iwEig_of_ne {K : CharactersWithLocalConditions.Fld} [NumberField K] {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
    (π : Cusp K (Fin m)) (w : TameTaylorWilesSystems.Pl K) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (hϖ : TameTaylorWilesSystems.Unif ϖ) (hg : (π.loc w).Good)
    (h : TameTaylorWilesSystems.Iso (π.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 ≠ ⊥) : ∃ u : ℕ → Ql l, FramedDeformation.IwahoriSelfPatching.HasIwahoriEigenvector₂ ι π w ϖ u := by
  obtain ⟨y, hy, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact iwEig_of_fix ι π w ϖ hϖ hg y y0 ((EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.mem_iso _ _ y).1 hy)

end FramedDeformation.IwahoriEigenvectorOfFixed

end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.UnipotentAtPlace
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData

theorem uni_at {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
    {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {U₀ : Set (Ideal Zb)} {w : TameTaylorWilesSystems.Pl D.L}
    {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {u : ℕ → Ql l} {φ : G} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} (wr : IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ)
    (hD : D.Ok) (hES : IwahoriSelfPatching.EichlerShimuraAllForms l m D.L ι) {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hQ : Q.Ok l n D.F D.L D.T) (x : 𝒜.A.X)
    (hx : Irr (Gal D.L) (gen (𝒜.A.r x))) {f : 𝒜.Γ → 𝒜.ι₀ → Ql l} (hf : f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x)
    (f0 : f ≠ 0) {P : Ideal Zb} (hP : P ∈ U₀) : IwahoriSelfPatching.IsUnipotentOnInertia D.L P (gen (𝒜.A.r x)) := by
  obtain ⟨w', P', ϖ', hP'U, hOv', ⟨g, hg, hgP⟩, hϖ', hL⟩ := wr.existsIwahoriPlace P hP
  have hf' := Submodule.mem_inf.1 hf
  have hfI := FramedDeformation.LocalLevelIsotypic.mem_iso_iwahori_of_mem_FmQ_KlQ hL hD hQ hf'.2
  obtain ⟨c1, c2, c3⟩ := 𝒜.A.irreducible_attached x hx
  have hG : ((𝒜.A.π x).loc w').Good := FramedDeformation.IwahoriOrbitPullback.locGood_holds _ _ _ w' c1
  obtain ⟨k, c, gg, hcg⟩ := Submodule.mem_span_set'.1 (hL.localCondition₂ x hx hf'.1)
  choose ψ _ hψ y hy using fun i => (gg i).2
  have e : ∑ i, ψ i (ι (c i) • y i) = f := by
    rw [← hcg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy i, LinearMap.map_smulₛₗ]
    simp
  obtain ⟨y', hy', e'⟩ := FramedDeformation.StabiliserAveraging.avg_of hG.1 ψ hψ _ hfI e
  obtain ⟨i, hi⟩ : ∃ i, y' i ≠ 0 := by
    by_contra h
    push Not at h
    apply f0
    rw [← e']
    simp only [h]
    exact Finset.sum_eq_zero fun j _ => (ψ j).map_zero
  obtain ⟨uu, hE⟩ := FramedDeformation.IwahoriEigenvectorOfFixed.iwEig_of_fix ι (𝒜.A.π x) w' ϖ' hϖ' hG (y' i) hi
    ((EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.mem_iso _ _ _).1 (hy' i))
  have h0 := (hES (𝒜.A.π x) (𝒜.A.r x) w' P' ϖ' uu c1 c2 c3 hx hOv' (wr.splU P' hP'U).1
    (wr.splU P' hP'U).2 hϖ' hE).1
  rw [← hgP]
  exact FramedDeformation.IwahoriOrbitPullback.orbit_holds l m D.F D.L (𝒜.A.r x) P' g hD.cm (𝒜.A.cont x) (𝒜.A.pol x) hOv'.1
    (wr.splU P' hP'U).2 hg h0

end FramedDeformation.UnipotentAtPlace

end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

theorem FramedDeformation.IwahoriPlaceData.wEs_holds : FramedDeformation.IwahoriPlaceData.T.WEs := by
  have hP := FramedDeformation.IwahoriOrbitPullback.pull_holds
  have hT := FramedDeformation.IwahoriOrbitPullback.globalHeckeEqLocal_holds
  have hG := FramedDeformation.IwahoriOrbitPullback.locGood_holds
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ 𝒜 wr hD hES q Q n hQ x hx f hf f0 lam hl
  have hE := FramedDeformation.IwahoriEigenvectorCriterion.iwEig_of hT hP hG wr hD hQ hx hf f0 hl
  obtain ⟨P₀, hP₀, hOv, hφ, hrc⟩ := wr.placesOverCondition
  obtain ⟨c1, c2, c3⟩ := 𝒜.A.irreducible_attached x hx
  exact (hES (𝒜.A.π x) (𝒜.A.r x) w P₀ ϖ lam c1 c2 c3 hx hOv (wr.splU P₀ hP₀).1 (wr.splU P₀ hP₀).2
    wr.unif hE).2 φ hφ hrc

theorem FramedDeformation.IwahoriPlaceData.wUni_holds : FramedDeformation.IwahoriPlaceData.T.UnipotenceAtEigenConstituents := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ 𝒜 wr hD hES q Q n hQ x hx f hf f0 lam hl P hP'
  exact FramedDeformation.UnipotentAtPlace.uni_at wr hD hES hQ x hx hf f0 hP'

end
