import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.UnitRankSurjection
import Gln.Reciprocity.RegularWeight.NumberFields.Places.CongruenceUnits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
section

open ChangeOfWeight
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles.CosetKernelCommutation
open Classicality PhiModuleTheory.RightInvariantOperatorEquivalence

section sums
variable {A Γ 𝒢 σ H : Type} [CommRing A] [Group Γ] [Group 𝒢] [Group H] (P : HeckeMonoidDatum Γ 𝒢 σ) (M : FiniteCoefficientModule A P.Δ)
  (ι : H →* 𝒢) (hι : Function.Injective ι)
include hι

theorem sum_sup (s : Finset H) (Z : 𝒢 →₀ Module.End A M.X) (hZ : ∀ g, (∀ u ∈ s, ι u ≠ g) → Z g = 0)
    {N : Type} [AddCommMonoid N] (h : 𝒢 → Module.End A M.X → N) (h0 : ∀ g, h g 0 = 0) :
    Z.sum h = ∑ u ∈ s, h (ι u) (Z (ι u)) := by
  rw [Finsupp.sum_of_support_subset Z (s := s.image ι) ?_ h (fun g _ => h0 g),
    Finset.sum_image (fun x _ y _ e => hι e)]
  intro g hg
  rw [Finsupp.mem_support_iff] at hg
  by_contra hn
  exact hg (hZ g fun u hu e => hn (Finset.mem_image.2 ⟨u, hu, e⟩))

theorem cosK_endConvolution_eq_sum (s s' : Finset H) (Z Z' : 𝒢 →₀ Module.End A M.X) (hZ : ∀ g, (∀ u ∈ s, ι u ≠ g) → Z g = 0)
    (hZ' : ∀ g, (∀ u ∈ s', ι u ≠ g) → Z' g = 0) (C : 𝒢 ⧸ P.K) :
    cosetKernelSum P M (endConvolution P M Z Z') C =
      ∑ u ∈ s, ∑ u' ∈ s', cosetKernelSum P M (Finsupp.single (ι u * ι u') (Z (ι u) * Z' (ι u'))) C := by
  rw [CosetKernelConvolution.cosK_endConvolution, sum_sup P M ι hι s Z hZ]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [sum_sup P M ι hι s' Z' hZ']
    intro g; rw [mul_zero, Finsupp.single_zero, CosetKernelConvolution.kernelCosetSum_zero]
  · intro g
    simp only [zero_mul, Finsupp.single_zero, CosetKernelConvolution.kernelCosetSum_zero]; simp [Finsupp.sum]
end sums

section omg
variable {H : Type} [Group H] (Iw : Subgroup H)

theorem cos_mem (h w₀ : H) : h⁻¹ * (QuotientGroup.mk w₀ : H ⧸ Iw).out ∈ Iw ↔ h⁻¹ * w₀ ∈ Iw := by
  rw [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.eq]

def omegaAddHom (C : H ⧸ Iw) : MonoidAlgebra ℚ H →+ ℚ where
  toFun y := cosetTotalWeight C y
  map_zero' := by unfold cosetTotalWeight; rw [map_zero, LinearMap.zero_apply]; rfl
  map_add' y y' := by unfold cosetTotalWeight; rw [map_add, LinearMap.add_apply]; rfl

theorem cosetCoeffSum_single (C : H ⧸ Iw) (u : H) (a : ℚ) : cosetTotalWeight C (MonoidAlgebra.single u a) = if u⁻¹ * C.out ∈ Iw then a else 0 := by
  rw [cosetTotalWeight_apply, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

theorem cosetCoeffSum_mul (w₀ : H) (z z' : MonoidAlgebra ℚ H) :
    cosetTotalWeight (QuotientGroup.mk w₀ : H ⧸ Iw) (z * z') = ∑ u ∈ z.coeff.support, ∑ u' ∈ z'.coeff.support,
      if (u * u')⁻¹ * w₀ ∈ Iw then z.coeff u * z'.coeff u' else 0 := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single z, ← MonoidAlgebra.sum_coeff_single z']
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]
  show omegaAddHom Iw _ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  show cosetTotalWeight _ _ = _
  rw [MonoidAlgebra.single_mul_single, cosetCoeffSum_single, cos_mem]

theorem cosetCoeffSum_comm_of_mem_ideal (w₀ : H) {z z' : MonoidAlgebra ℚ H} (hz : z * z' - z' * z ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).ideal) :
    cosetTotalWeight (QuotientGroup.mk w₀ : H ⧸ Iw) (z * z') = cosetTotalWeight (QuotientGroup.mk w₀ : H ⧸ Iw) (z' * z) := by
  refine cosetTotalWeight_eq_of_equiv fun F hF => ArithmeticGroupCohomology.Level.Act.congr ℚ hz ?_
  intro k g
  simp [ArithmeticGroupCohomology.Level.triv, hF g k k.2]
  exact (one_mul _).symm

theorem act_comm {T : Type} [CommRing T] [Algebra ℚ T] (a : (ArithmeticGroupCohomology.Level.triv ℚ Iw).Act T) (p p' : T) :
    a.op p * a.op p' - a.op p' * a.op p ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).ideal := by
  have h1 := a.mul p p'
  have h2 := a.mul p' p
  rw [mul_comm p' p] at h2
  have := Ideal.sub_mem _ h1 h2
  have e : a.op p * a.op p' - a.op p' * a.op p = (a.op (p * p') - a.op p' * a.op p) - (a.op (p * p') - a.op p * a.op p') := by
    abel
  rw [e]; exact Ideal.sub_mem _ h2 h1
end omg
end NearbyCycles.CosetKernelCommutation
end
end
section

open ChangeOfWeight
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles.IntegralKernelEquality
open Classicality PhiModuleTheory.RightInvariantOperatorEquivalence NearbyCycles.CosetKernelCommutation

section
variable {A Γ 𝒢 σ H R S : Type} [CommRing A] [Group Γ] [Group 𝒢] [Group H] [CommRing R] [Field S] [CharZero S]
  (P : HeckeMonoidDatum Γ 𝒢 σ) (M : FiniteCoefficientModule A P.Δ) (ι : H →* 𝒢) (j : R →+* S) {d : ℕ}
  (mE : Matrix (Fin d) (Fin d) R →+* Module.End A M.X) (W : H →* Matrix (Fin d) (Fin d) S)

def IsIntegralKernelOf (γ : S) (z : MonoidAlgebra ℚ H) (Z : 𝒢 →₀ Module.End A M.X) : Prop :=
  ∃ B : H → Matrix (Fin d) (Fin d) R, (∀ u ∈ z.coeff.support, (B u).map j = (γ * (z.coeff u : S)) • W u) ∧
    (∀ g, (∀ u ∈ z.coeff.support, ι u ≠ g) → Z g = 0) ∧ ∀ u ∈ z.coeff.support, Z (ι u) = mE (B u)

variable (Iw : Subgroup H) (Bk : H → Matrix (Fin d) (Fin d) R)

theorem term (hact : ∀ k (hk : ι k ∈ P.K), M.act ⟨ι k, P.le _ hk⟩ = mE (Bk k)) (hιK : ∀ u, ι u ∈ P.K ↔ u ∈ Iw)
    (C : 𝒢 ⧸ P.K) (w₀ : H) (h₀ : (ι w₀)⁻¹ * C.out ∈ P.K) (u u' : H) (X Y : Matrix (Fin d) (Fin d) R) :
    cosetKernelSum P M (Finsupp.single (ι u * ι u') (mE X * mE Y)) C =
      mE (if (u * u')⁻¹ * w₀ ∈ Iw then X * Y * Bk ((u * u')⁻¹ * w₀) else 0) * M.act ⟨_, P.le _ h₀⟩ := by
  have e : (ι u * ι u')⁻¹ * C.out = ι ((u * u')⁻¹ * w₀) * ((ι w₀)⁻¹ * C.out) := by
    simp only [map_mul, map_inv]; group
  have iff : (ι u * ι u')⁻¹ * C.out ∈ P.K ↔ (u * u')⁻¹ * w₀ ∈ Iw := by
    rw [e, Subgroup.mul_mem_cancel_right _ h₀, hιK]
  rw [CosetKernelConvolution.kernelCosetSum_single]
  by_cases hc : (u * u')⁻¹ * w₀ ∈ Iw
  · rw [dif_pos (iff.2 hc), if_pos hc, map_mul, map_mul, ← hact _ ((hιK _).2 hc), mul_assoc (mE X * mE Y), ← map_mul]
    congr 2
    rw [← map_mul M.act]
    congr 1
    apply Subtype.ext
    exact e
  · rw [dif_neg (mt iff.1 hc), if_neg hc, map_zero, zero_mul]

theorem img (hBk : ∀ k ∈ Iw, (Bk k).map j = W k) (w₀ : H) (γ γ' : S) (z z' : MonoidAlgebra ℚ H)
    (B B' : H → Matrix (Fin d) (Fin d) R) (hB : ∀ u ∈ z.coeff.support, (B u).map j = (γ * (z.coeff u : S)) • W u)
    (hB' : ∀ u ∈ z'.coeff.support, (B' u).map j = (γ' * (z'.coeff u : S)) • W u) :
    (∑ u ∈ z.coeff.support, ∑ u' ∈ z'.coeff.support,
      if (u * u')⁻¹ * w₀ ∈ Iw then B u * B' u' * Bk ((u * u')⁻¹ * w₀) else 0).map j =
      ((γ * γ') * ((cosetTotalWeight (QuotientGroup.mk w₀ : H ⧸ Iw) (z * z') : ℚ) : S)) • W w₀ := by
  rw [cosetCoeffSum_mul, Rat.cast_sum, Finset.mul_sum, Finset.sum_smul]
  rw [show ∀ X : Matrix (Fin d) (Fin d) R, X.map j = j.mapMatrix X from fun _ => rfl, map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Rat.cast_sum, Finset.mul_sum, Finset.sum_smul, map_sum]
  refine Finset.sum_congr rfl fun u' hu' => ?_
  split_ifs with hc
  · rw [map_mul, map_mul]
    show (B u).map j * (B' u').map j * (Bk _).map j = _
    rw [hB u hu, hB' u' hu', hBk _ hc]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← map_mul, ← map_mul, show u * u' * ((u * u')⁻¹ * w₀) = w₀ by group]
    congr 1; push_cast; ring
  · simp

theorem kerEq_of (hι : Function.Injective ι) (hj : Function.Injective j) (hBk : ∀ k ∈ Iw, (Bk k).map j = W k)
    (hact : ∀ k (hk : ι k ∈ P.K), M.act ⟨ι k, P.le _ hk⟩ = mE (Bk k)) (hιK : ∀ u, ι u ∈ P.K ↔ u ∈ Iw)
    {γ γ' : S} {z z' : MonoidAlgebra ℚ H} {Z Z' : 𝒢 →₀ Module.End A M.X}
    (hZ : IsIntegralKernelOf P M ι j mE W γ z Z) (hZ' : IsIntegralKernelOf P M ι j mE W γ' z' Z') (hz : z * z' - z' * z ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).ideal) :
    KerEq P M (endConvolution P M Z Z') (endConvolution P M Z' Z) := by
  obtain ⟨B, hB, hZ0, hZe⟩ := hZ
  obtain ⟨B', hB', hZ0', hZe'⟩ := hZ'
  intro C
  rw [cosK_endConvolution_eq_sum P M ι hι _ _ Z Z' hZ0 hZ0' C, cosK_endConvolution_eq_sum P M ι hι _ _ Z' Z hZ0' hZ0 C]
  by_cases hw : ∃ w₀, (ι w₀)⁻¹ * C.out ∈ P.K
  · obtain ⟨w₀, h₀⟩ := hw
    have L : ∀ (γ γ' : S) (z z' : MonoidAlgebra ℚ H) (Z Z' : 𝒢 →₀ Module.End A M.X) (B B' : H → Matrix (Fin d) (Fin d) R),
        (∀ u ∈ z.coeff.support, Z (ι u) = mE (B u)) → (∀ u ∈ z'.coeff.support, Z' (ι u) = mE (B' u)) →
        ∑ u ∈ z.coeff.support, ∑ u' ∈ z'.coeff.support, cosetKernelSum P M (Finsupp.single (ι u * ι u') (Z (ι u) * Z' (ι u'))) C =
          mE (∑ u ∈ z.coeff.support, ∑ u' ∈ z'.coeff.support,
            if (u * u')⁻¹ * w₀ ∈ Iw then B u * B' u' * Bk ((u * u')⁻¹ * w₀) else 0) * M.act ⟨_, P.le _ h₀⟩ := by
      intro γ γ' z z' Z Z' B B' e e'
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u' hu' => ?_
      rw [e u hu, e' u' hu', term P M ι mE Iw Bk hact hιK C w₀ h₀]
    rw [L γ γ' z z' Z Z' B B' hZe hZe', L γ' γ z' z Z' Z B' B hZe' hZe]
    congr 2
    apply Matrix.map_injective hj
    beta_reduce
    rw [img j W Iw Bk hBk w₀ γ γ' z z' B B' hB hB', img j W Iw Bk hBk w₀ γ' γ z' z B' B hB' hB, cosetCoeffSum_comm_of_mem_ideal Iw w₀ hz,
      mul_comm γ γ']
  · push_neg at hw
    have h0 : ∀ u u' φ, cosetKernelSum P M (Finsupp.single (ι u * ι u') φ) C = 0 := by
      intro u u' φ
      rw [CosetKernelConvolution.kernelCosetSum_single, dif_neg]
      rw [← map_mul]; exact hw _
    simp only [h0, Finset.sum_const_zero]
end
end NearbyCycles.IntegralKernelEquality
end
end
section

open ChangeOfWeight NumberField IsLocalRing
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles.QuotientModuleEndomorphisms
open Classicality Classicality.InteriorCohomologyKernel

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) (i : ℕ)

def mL (B : Matrix (Fin D.d) (Fin D.d) (OE E)) : (Fin D.d → D.M'.X) →ₗ[PS E 2] (Fin D.d → D.M'.X) :=
  LinearMap.pi fun a => ∑ b, algebraMap (OE E) (PS E 2) (B a b) • LinearMap.proj b
theorem matrixAction_apply₂ (B : Matrix (Fin D.d) (Fin D.d) (OE E)) (x : Fin D.d → D.M'.X) (a : Fin D.d) :
    mL D B x a = ∑ b, algebraMap (OE E) (PS E 2) (B a b) • x b := by
  simp [mL]

def mQ (B : Matrix (Fin D.d) (Fin D.d) (OE E)) : Module.End (PS E 2) (D.V.q i).X :=
  Submodule.mapQ (D.V.F i) (D.V.F i) (mL D B) fun (x : Fin D.d → D.M'.X) hx a _ => by
    show mL D B x a ∈ D.M'.F i
    rw [matrixAction_apply₂]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hx b trivial)

theorem mQ_quotient_mk (B : Matrix (Fin D.d) (Fin D.d) (OE E)) (x : D.V.X) :
    mQ D i B (Submodule.Quotient.mk x) = Submodule.Quotient.mk (fun a => ∑ b, algebraMap (OE E) (PS E 2) (B a b) • x b : D.V.X) :=
  congrArg Submodule.Quotient.mk (funext fun a => matrixAction_apply₂ D B x a)

theorem end_ext_quotient_mk {f g : Module.End (PS E 2) (D.V.q i).X}
    (h : ∀ x : D.V.X, f (Submodule.Quotient.mk x) = g (Submodule.Quotient.mk x)) : f = g :=
  LinearMap.ext fun v => Submodule.Quotient.induction_on _ v h

def mE : Matrix (Fin D.d) (Fin D.d) (OE E) →+* Module.End (PS E 2) (D.V.q i).X where
  toFun B := mQ D i B
  map_one' := by
    refine end_ext_quotient_mk D i fun x => ?_
    show mQ D i 1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk x
    rw [mQ_quotient_mk]
    congr 1; funext a
    simp only [Matrix.one_apply, apply_ite (algebraMap (OE E) (PS E 2)), map_one, map_zero, ite_smul, one_smul, zero_smul]
    have key : ∀ y : Fin D.d → D.M'.X, (∑ b, if a = b then y b else 0) = y a := fun y => by simp
    exact key x
  map_mul' B B' := by
    refine end_ext_quotient_mk D i fun x => ?_
    show mQ D i (B * B') (Submodule.Quotient.mk x) = mQ D i B (mQ D i B' (Submodule.Quotient.mk x))
    refine (mQ_quotient_mk D i (B * B') x).trans ?_
    rw [mQ_quotient_mk D i B' x]
    refine Eq.trans ?_ (mQ_quotient_mk D i B _).symm
    congr 1; funext a
    simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  map_zero' := by
    refine end_ext_quotient_mk D i fun x => ?_
    show mQ D i 0 (Submodule.Quotient.mk x) = Submodule.Quotient.mk 0
    rw [mQ_quotient_mk]
    congr 1; funext a
    simp only [Matrix.zero_apply, map_zero, zero_smul, Finset.sum_const_zero]
    rfl
  map_add' B B' := by
    refine end_ext_quotient_mk D i fun x => ?_
    show mQ D i (B + B') (Submodule.Quotient.mk x) = mQ D i B (Submodule.Quotient.mk x) + mQ D i B' (Submodule.Quotient.mk x)
    rw [mQ_quotient_mk, mQ_quotient_mk, mQ_quotient_mk]
    show _ = Submodule.Quotient.mk (_ + _)
    congr 1; funext a
    simp only [Matrix.add_apply, map_add, add_smul, Finset.sum_add_distrib]
    rfl
end
end NearbyCycles.QuotientModuleEndomorphisms
end
end
section

open ChangeOfWeight NumberField IsLocalRing
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles.IntegralKernelMatrices
open Classicality Classicality.InteriorCohomologyKernel NearbyCycles.QuotientModuleEndomorphisms

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) (i : ℕ)

def LevelWeightMatrix (k : LocalGeneralLinearGroup₂ F) : Matrix (Fin D.d) (Fin D.d) (OE E) :=
  if h : D.inV k ∈ F.Pt.K then D.W₀ ⟨_, F.Pt.le _ h⟩ else 0

theorem tor0 : F.Lc.tor (N := 2 * Rank.r) (fun _ _ => 0) = 1 :=
  funext fun v => PhiModuleTheory.LocalFactorProjections.tor_one _ v fun _ => rfl

variable [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ}

theorem act_eq_weightMatrix_of_act_eq_one (δ : F.Pt.Δ) (h : D.M'.act δ = 1) : D.V.act δ = mL D (D.W₀ δ) := by
  show LinearMap.pi (fun a => ∑ b, ((algebraMap (OE E) (PS E 2)).mapMatrix.toMonoidHom.comp D.W₀) δ a b •
    (D.M'.act δ ∘ₗ (LinearMap.proj b : (Fin D.d → D.M'.X) →ₗ[PS E 2] D.M'.X))) = _
  rw [h]
  unfold mL
  simp only [Module.End.one_eq_id, LinearMap.id_comp]
  rfl

theorem hact (hD : D.Ok μ) (k : LocalGeneralLinearGroup₂ F) (hk : D.inV k ∈ F.Pt.K) :
    (D.V.q i).act ⟨D.inV k, F.Pt.le _ hk⟩ = mE D i (LevelWeightMatrix D k) := by
  have hL := act_eq_weightMatrix_of_act_eq_one D ⟨D.inV k, F.Pt.le _ hk⟩ (hD.triv _ fun w hw => (hD.inv k).2 w hw)
  rw [LevelWeightMatrix, dif_pos hk]
  refine end_ext_quotient_mk D i fun x => ?_
  show Submodule.Quotient.mk (D.V.act ⟨D.inV k, F.Pt.le _ hk⟩ x) = Submodule.Quotient.mk (mL D _ x)
  rw [hL]
  rfl

variable (hF : F.Ok) (hD : D.Ok μ)
include hF hD

theorem hιK (u : LocalGeneralLinearGroup₂ F) : D.inV u ∈ F.Pt.K ↔ u ∈ AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r) := by
  rw [hF.kt.1]; exact PhiModuleTheory.LocalFactorProjections.localInclusion_mem_iwahori_iff hD.inv hF.loc u

theorem hBk (k : LocalGeneralLinearGroup₂ F) (hk : k ∈ AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r)) : (LevelWeightMatrix D k).map (OE E).subtype = D.LocalWeightRep k := by
  have hk' : D.inV k ∈ F.Pt.K := (hιK D hF hD k).2 hk
  rw [LevelWeightMatrix, dif_pos hk']
  have hx : D.inV k ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r) := hF.kt.1 ▸ hk'
  have h := hD.rel ⟨D.inV k, F.Pt.le _ hk'⟩ k (fun _ _ => 0) (fun _ => antitone_const) (D.inV k) hx 1 (one_mem _)
    (by rw [tor0, mul_one, mul_one]) rfl
  simp only [mul_zero, Finset.sum_const_zero, zpow_zero, Finset.prod_const_one, one_smul] at h
  exact h.symm
end

theorem isIntegralKernelOf_of_tensorOperator [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
    {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) (i : ℕ) (c : Ql l) (z : MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F))
    (Z : F.Lc.G (2 * Rank.r) →₀ Module.End (PS E 2) (D.V.q i).X) (h : IsKernelOfTensorOperator D c z i Z) :
    NearbyCycles.IntegralKernelEquality.IsIntegralKernelOf F.Pt (D.V.q i) D.inV (OE E).subtype (mE D i) D.LocalWeightRep c z Z := by
  obtain ⟨B, h1, h2, h3⟩ := h
  refine ⟨B, h1, h2, fun u hu => end_ext_quotient_mk D i fun x => ?_⟩
  rw [h3 u hu x]
  exact (mQ_quotient_mk D i (B u) x).symm
end NearbyCycles.IntegralKernelMatrices

namespace NearbyCycles
open Classicality Classicality.InteriorCohomologyKernel NearbyCycles.QuotientModuleEndomorphisms NearbyCycles.IntegralKernelMatrices

theorem kernelsCommute_holds : Classicality.InteriorCohomologyKernel.KernelsCommute := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 hG μ D a e c c' i K hD hK x x'
  refine NearbyCycles.IntegralKernelEquality.kerEq_of F.Pt (D.V.q i) D.inV (OE E).subtype (mE D i) D.LocalWeightRep (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r)) (LevelWeightMatrix D)
    (PhiModuleTheory.LocalFactorProjections.localInclusion_injective₂ hD.inv) Subtype.val_injective (hBk D hF hD) (fun k hk => hact D i hD k hk) (hιK D hF hD)
    (isIntegralKernelOf_of_tensorOperator D i _ _ _ (hK x)) (isIntegralKernelOf_of_tensorOperator D i _ _ _ (hK x')) ?_
  cases x <;> cases x' <;> exact NearbyCycles.CosetKernelCommutation.act_comm _ a _ _
end NearbyCycles
end
end
section

open NumberField
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles.KernelOperatorQuotientMap
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements

section gen
variable {R X : Type} [CommRing R] [AddCommGroup X] [Module R X] (p : Submodule R X)
theorem mapQ_eq_add {f g h : X →ₗ[R] X} (e : f = g + h) (hf : p ≤ p.comap f) (hg : p ≤ p.comap g) (hh : p ≤ p.comap h) :
    p.mapQ p f hf = p.mapQ p g hg + p.mapQ p h hh := by
  subst e; ext x; simp
theorem mapQ_eq_mul {f g h : X →ₗ[R] X} (e : f = g ∘ₗ h) (hf : p ≤ p.comap f) (hg : p ≤ p.comap g) (hh : p ≤ p.comap h) :
    p.mapQ p f hf = p.mapQ p g hg * p.mapQ p h hh := by
  subst e; ext x; simp
theorem mapQ_eq_zero {f : X →ₗ[R] X} (e : f = 0) (hf : p ≤ p.comap f) : p.mapQ p f hf = 0 := by
  subst e; ext x; simp
theorem mapQ_eq {f g : X →ₗ[R] X} (e : f = g) (hf : p ≤ p.comap f) (hg : p ≤ p.comap g) : p.mapQ p f hf = p.mapQ p g hg := by
  subst e; rfl
end gen

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) (i : ℕ)

theorem act_eq (y : F.Pt.Δ) : (D.V.q i).act y = opK D i (D.W₀ y) y := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rfl

theorem twistedMatrixAction_mul (B B' : Matrix (Fin D.d) (Fin D.d) (OE E)) (r r' : F.Pt.Δ) (x : Fin D.d → D.M'.X) :
    matL D B r (matL D B' r' x) = matL D (B * B') (r * r') x := by
  funext a
  simp only [matL_apply_eq_sum, map_sum, map_smul, Finset.smul_sum, smul_smul, Matrix.mul_apply, map_mul, Module.End.mul_apply,
    Finset.sum_smul]
  exact Finset.sum_comm

theorem quotientMatrixOperator_mul (B B' : Matrix (Fin D.d) (Fin D.d) (OE E)) (r r' : F.Pt.Δ) :
    opK D i B r * opK D i B' r' = opK D i (B * B') (r * r') :=
  (mapQ_eq_mul (D.V.F i) (LinearMap.ext fun x => (twistedMatrixAction_mul D B B' r r' x).symm) _ _ _).symm

theorem twistedMatrixAction_add (B B' : Matrix (Fin D.d) (Fin D.d) (OE E)) (r : F.Pt.Δ) :
    matL D (B + B') r = matL D B r + matL D B' r := by
  refine LinearMap.ext fun x => funext fun a => ?_
  simp only [matL_apply_eq_sum, LinearMap.add_apply, Pi.add_apply, Matrix.add_apply, map_add, add_smul, Finset.sum_add_distrib]

theorem quotientMatrixOperator_add (B B' : Matrix (Fin D.d) (Fin D.d) (OE E)) (r : F.Pt.Δ) :
    opK D i (B + B') r = opK D i B r + opK D i B' r :=
  mapQ_eq_add (D.V.F i) (twistedMatrixAction_add D B B' r) _ _ _

theorem quotientMatrixOperator_zero (r : F.Pt.Δ) : opK D i 0 r = 0 :=
  mapQ_eq_zero (D.V.F i) (show matL D 0 r = 0 from LinearMap.ext fun x => funext fun a => by simp [matL_apply_eq_sum]) _

theorem quotientMatrixOperator_sum {ι : Type} (s : Finset ι) (B : ι → Matrix (Fin D.d) (Fin D.d) (OE E)) (r : F.Pt.Δ) :
    opK D i (∑ x ∈ s, B x) r = ∑ x ∈ s, opK D i (B x) r := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact quotientMatrixOperator_zero D i r
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, quotientMatrixOperator_add, ih]

theorem quotientMatrixOperator_congr (B : Matrix (Fin D.d) (Fin D.d) (OE E)) {r r' : F.Pt.Δ} (h : D.M'.act r = D.M'.act r') :
    opK D i B r = opK D i B r' :=
  mapQ_eq (D.V.F i) (show matL D B r = matL D B r' from LinearMap.ext fun x => funext fun a => by
    simp only [matL_apply_eq_sum, h]) _ _
end
end NearbyCycles.KernelOperatorQuotientMap
end
end
section

open NumberField
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles.IwahoriProjectionAction
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) {μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ}
  (hF : F.Ok) (hD : D.Ok μ)
include hF

theorem localProjections_mem (δ : F.Pt.Δ) : PhiModuleTheory.LocalFactorProjections.pjZ F.Lc F.v₀ _ (δ : F.Lc.G (2 * Rank.r)) ∈ F.Pt.Δ ∧
    PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (δ : F.Lc.G (2 * Rank.r)) ∈ F.Pt.Δ := by
  have h : (δ : F.Lc.G (2 * Rank.r)) ∈ F.Lc.IwahoriDominantMonoid (2 * Rank.r) := hF.kt.2 ▸ δ.2
  have e : ∀ g, g ∈ F.Pt.Δ ↔ g ∈ F.Lc.IwahoriDominantMonoid (2 * Rank.r) := fun g => by rw [hF.kt.2]
  exact ⟨(e _).2 (PhiModuleTheory.LocalFactorProjections.pjZ_pjR_mem_Dl h).1, (e _).2 (PhiModuleTheory.LocalFactorProjections.pjZ_pjR_mem_Dl h).2⟩

include hD
theorem act_eq_act_projection (δ : F.Pt.Δ) : D.M'.act δ = D.M'.act ⟨_, (localProjections_mem hF δ).2⟩ := by
  have e : δ = ⟨_, (localProjections_mem hF δ).1⟩ * ⟨_, (localProjections_mem hF δ).2⟩ := Subtype.ext (PhiModuleTheory.LocalFactorProjections.projAtPlace_mul_projAwayPlace _).symm
  conv_lhs => rw [e]
  rw [map_mul, hD.triv _ fun w hw => PhiModuleTheory.LocalFactorProjections.projAtPlace_apply_of_ne _ hw, one_mul]

theorem act_eq_of_projection_eq {δ δ' : F.Pt.Δ} (h : PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (δ : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ δ') :
    D.M'.act δ = D.M'.act δ' := by
  rw [act_eq_act_projection D hF hD δ, act_eq_act_projection D hF hD δ']
  congr 1; exact Subtype.ext h

theorem map_integralMatrix_eq_of_mem_iwahori_level (y : F.Pt.Δ) (hy : (y : F.Lc.G (2 * Rank.r)) ∈ F.Pt.K) :
    (D.W₀ y).map (fun o => (o : Ql l)) = D.LocalWeightRep (PhiModuleTheory.LocalFactorProjections.prV F y) := by
  have h := hD.rel y (PhiModuleTheory.LocalFactorProjections.prV F y) 0 (fun w => antitone_const) y (hF.kt.1 ▸ hy) 1 (one_mem _)
    (by rw [PhiModuleTheory.IwahoriTorusMembership.tor_zero, mul_one, mul_one])
    (by rw [PhiModuleTheory.LocalFactorProjections.localInclusion_localProjection hD.inv, PhiModuleTheory.LocalFactorProjections.projAtPlace_apply_self])
  rw [h]
  simp
end
end NearbyCycles.IwahoriProjectionAction
end
end
section

open NumberField
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles.KernelWeightTerms
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements NearbyCycles.KernelOperatorQuotientMap NearbyCycles.IwahoriProjectionAction

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) (i : ℕ)

theorem exists_matrices_of_kernelOfWeight {w : MonoidAlgebra (Ql l) (F.Lc.G (2 * Rank.r))}
    {Z : F.Lc.G (2 * Rank.r) →₀ Module.End (PS E 2) (D.V.q i).X} (hZ : IsKernelOfWeight D i w Z) :
    ∃ (B : F.Lc.G (2 * Rank.r) → Matrix (Fin D.d) (Fin D.d) (OE E)) (r : F.Lc.G (2 * Rank.r) → F.Pt.Δ),
    ∀ g, (B g).map (fun o => (o : Ql l)) = w.coeff g • D.LocalWeightRep (PhiModuleTheory.LocalFactorProjections.prV F g) ∧ Z g = opK D i (B g) (r g) ∧
      (B g = 0 ∨ PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r g : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ g) := by
  have : ∀ g, ∃ (B : Matrix (Fin D.d) (Fin D.d) (OE E)) (r : F.Pt.Δ),
      B.map (fun o => (o : Ql l)) = w.coeff g • D.LocalWeightRep (PhiModuleTheory.LocalFactorProjections.prV F g) ∧ Z g = opK D i B r ∧
      (B = 0 ∨ PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ g) := fun g => by
    rcases hZ g with ⟨h1, h2⟩ | ⟨B, r, h1, h2, h3⟩
    · refine ⟨0, 1, ?_, by rw [h1, quotientMatrixOperator_zero], Or.inl rfl⟩
      rw [h2, zero_smul]; ext a b; simp
    · exact ⟨B, r, h2, h3, Or.inr h1⟩
  choose B r h using this
  exact ⟨B, r, h⟩

variable [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ} (hF : F.Ok) (hD : D.Ok μ)
include hF hD

theorem term_eq {B : Matrix (Fin D.d) (Fin D.d) (OE E)} {r : F.Pt.Δ} {x g : F.Lc.G (2 * Rank.r)}
    (hB : B = 0 ∨ PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ x) (h : x⁻¹ * g ∈ F.Pt.K)
    (r₀ : F.Pt.Δ) (h0 : PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r₀ : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ g) :
    opK D i B r * (D.V.q i).act ⟨_, F.Pt.le _ h⟩ = opK D i (B * D.W₀ ⟨_, F.Pt.le _ h⟩) r₀ := by
  rw [act_eq, quotientMatrixOperator_mul]
  rcases hB with hB | hB
  · subst hB; rw [zero_mul, quotientMatrixOperator_zero, quotientMatrixOperator_zero]
  · apply quotientMatrixOperator_congr
    apply act_eq_of_projection_eq D hF hD
    rw [h0, Submonoid.coe_mul, map_mul, hB, ← map_mul]
    congr 1
    exact mul_inv_cancel_left x g

theorem term_zero {B : Matrix (Fin D.d) (Fin D.d) (OE E)} {r : F.Pt.Δ} {x g : F.Lc.G (2 * Rank.r)}
    (hB : B = 0 ∨ PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ x) (h : x⁻¹ * g ∈ F.Pt.K)
    (hn : PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ g ∉ F.Pt.Δ) : opK D i B r * (D.V.q i).act ⟨_, F.Pt.le _ h⟩ = 0 := by
  rw [act_eq, quotientMatrixOperator_mul]
  rcases hB with hB | hB
  · subst hB; rw [zero_mul, quotientMatrixOperator_zero]
  · exfalso; apply hn
    have := (localProjections_mem hF (r * ⟨_, F.Pt.le _ h⟩)).2
    rw [Submonoid.coe_mul, map_mul, hB, ← map_mul] at this
    convert this using 2
    exact (mul_inv_cancel_left x g).symm
end
end NearbyCycles.KernelWeightTerms
end
end
section

open NumberField
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles.CosetKernelRepresentatives
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements NearbyCycles.KernelOperatorQuotientMap NearbyCycles.IwahoriProjectionAction NearbyCycles.KernelWeightTerms

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) (i : ℕ)
  [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ} (hF : F.Ok) (hD : D.Ok μ)
include hF hD

set_option maxHeartbeats 1600000 in
theorem cosetSum_eq_operator_of_projection_mem {w : MonoidAlgebra (Ql l) (F.Lc.G (2 * Rank.r))}
    {Z : F.Lc.G (2 * Rank.r) →₀ Module.End (PS E 2) (D.V.q i).X} (hZ : IsKernelOfWeight D i w Z) (c : F.Lc.G (2 * Rank.r) ⧸ F.Pt.K)
    (h0 : PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ c.out ∈ F.Pt.Δ) :
    ∃ N : Matrix (Fin D.d) (Fin D.d) (OE E), N.map (fun o => (o : Ql l)) =
      (∑ x ∈ w.coeff.support, if x⁻¹ * c.out ∈ F.Pt.K then w.coeff x else 0) • D.LocalWeightRep (PhiModuleTheory.LocalFactorProjections.prV F c.out) ∧
      cosetKernelSum F.Pt (D.V.q i) Z c = opK D i N ⟨_, h0⟩ := by
  obtain ⟨B, r, hB⟩ := exists_matrices_of_kernelOfWeight D i hZ
  have hm : ∀ M : Matrix (Fin D.d) (Fin D.d) (OE E), M.map (fun o => (o : Ql l)) = (OE E).subtype.mapMatrix M :=
    fun M => rfl
  refine ⟨∑ x ∈ Z.support ∪ w.coeff.support,
    (if h : x⁻¹ * c.out ∈ F.Pt.K then B x * D.W₀ ⟨_, F.Pt.le _ h⟩ else 0), ?_, ?_⟩
  · have hs : (∑ x ∈ w.coeff.support, if x⁻¹ * c.out ∈ F.Pt.K then w.coeff x else 0) =
        ∑ x ∈ Z.support ∪ w.coeff.support, if x⁻¹ * c.out ∈ F.Pt.K then w.coeff x else 0 :=
      Finset.sum_subset Finset.subset_union_right (fun x _ hx => by rw [Finsupp.notMem_support_iff.1 hx]; simp)
    rw [hm, map_sum, hs, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x⁻¹ * c.out ∈ F.Pt.K
    · rw [dif_pos hx, if_pos hx, map_mul, ← hm, ← hm, (hB x).1, map_integralMatrix_eq_of_mem_iwahori_level D hF hD _ hx, smul_mul_assoc, ← map_mul, ← map_mul]
      congr 3
      exact mul_inv_cancel_left x c.out
    · rw [dif_neg hx, if_neg hx, map_zero, zero_smul]
  · rw [quotientMatrixOperator_sum]
    unfold cosetKernelSum
    rw [Finsupp.sum_of_support_subset Z Finset.subset_union_left _ (fun x _ => by simp)]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x⁻¹ * c.out ∈ F.Pt.K
    · rw [dif_pos hx, dif_pos hx]
      refine (congrArg (fun φ => φ * (D.V.q i).act ⟨_, F.Pt.le _ hx⟩) (hB x).2.1).trans ?_
      exact term_eq D i hF hD (hB x).2.2 hx _ (PhiModuleTheory.LocalFactorProjections.projAwayPlace_idem _)
    · rw [dif_neg hx, dif_neg hx]
      exact (quotientMatrixOperator_zero D i _).symm

theorem cosetSum_eq_zero_of_projection_notMem {w : MonoidAlgebra (Ql l) (F.Lc.G (2 * Rank.r))}
    {Z : F.Lc.G (2 * Rank.r) →₀ Module.End (PS E 2) (D.V.q i).X} (hZ : IsKernelOfWeight D i w Z) (c : F.Lc.G (2 * Rank.r) ⧸ F.Pt.K)
    (h0 : PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ c.out ∉ F.Pt.Δ) : cosetKernelSum F.Pt (D.V.q i) Z c = 0 := by
  obtain ⟨B, r, hB⟩ := exists_matrices_of_kernelOfWeight D i hZ
  unfold cosetKernelSum Finsupp.sum
  refine Finset.sum_eq_zero fun x _ => ?_
  beta_reduce
  by_cases hx : x⁻¹ * c.out ∈ F.Pt.K
  · rw [dif_pos hx]
    refine (congrArg (fun φ => φ * (D.V.q i).act ⟨_, F.Pt.le _ hx⟩) (hB x).2.1).trans ?_
    exact term_zero D i hF hD (hB x).2.2 hx h0
  · rw [dif_neg hx]
end

theorem cosetCoeffSum_out [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
    [IsDiscreteValuationRing (OE E)] {F : UnitaryHeckeFrame l E L q U} (hF : F.Ok) (w : MonoidAlgebra (Ql l) (F.Lc.G (2 * Rank.r)))
    (c : F.Lc.G (2 * Rank.r) ⧸ F.Pt.K) :
    PhiModuleTheory.RightInvariantOperatorEquivalence.cosetTotalWeight (QuotientGroup.mk c.out : F.Lc.G (2 * Rank.r) ⧸ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r)) w =
      ∑ x ∈ w.coeff.support, if x⁻¹ * c.out ∈ F.Pt.K then w.coeff x else 0 := by
  rw [PhiModuleTheory.RightInvariantOperatorEquivalence.cosetTotalWeight_apply]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun x _ => ?_
  set C : F.Lc.G (2 * Rank.r) ⧸ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r) := QuotientGroup.mk c.out
  have e : C.out⁻¹ * c.out ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r) := QuotientGroup.eq.1 (QuotientGroup.out_eq' C)
  have iff : x⁻¹ * C.out ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r) ↔ x⁻¹ * c.out ∈ F.Pt.K := by
    have hK : ∀ g, g ∈ F.Pt.K ↔ g ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r) := fun g => by rw [hF.kt.1]
    rw [hK, show x⁻¹ * c.out = x⁻¹ * C.out * (C.out⁻¹ * c.out) by group]
    exact (Subgroup.mul_mem_cancel_right _ e).symm
  beta_reduce
  by_cases hx : x⁻¹ * c.out ∈ F.Pt.K
  · rw [if_pos (iff.2 hx), if_pos hx]
  · rw [if_neg (mt iff.1 hx), if_neg hx]
end NearbyCycles.CosetKernelRepresentatives

namespace NearbyCycles
open Classicality PhiModuleTheory.WeightedKernelStatements NearbyCycles.CosetKernelRepresentatives
theorem kernelWeightCosetInvariance_holds : PhiModuleTheory.WeightedKernelStatements.KernelWeightCosetInvariance := by
  intro _ l _ E L _ _ q U _ _ F D μ hF hD i w w' Z Z' hZ hZ' hom c
  have e := hom (QuotientGroup.mk c.out)
  rw [cosetCoeffSum_out hF, cosetCoeffSum_out hF] at e
  by_cases h0 : PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ c.out ∈ F.Pt.Δ
  · obtain ⟨N, hN, hc⟩ := cosetSum_eq_operator_of_projection_mem D i hF hD hZ c h0
    obtain ⟨N', hN', hc'⟩ := cosetSum_eq_operator_of_projection_mem D i hF hD hZ' c h0
    rw [hc, hc']
    congr 1
    apply Matrix.map_injective Subtype.val_injective
    change N.map (fun o => (o : AutomorphyLiftingStatement.Ql l)) = N'.map (fun o => (o : AutomorphyLiftingStatement.Ql l))
    rw [hN, hN', e]
  · rw [cosetSum_eq_zero_of_projection_notMem D i hF hD hZ c h0, cosetSum_eq_zero_of_projection_notMem D i hF hD hZ' c h0]
end NearbyCycles
end
end
