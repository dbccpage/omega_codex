import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.StepStatements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafSections.FlatBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.ExistsFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.TransportIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.RestrictScalars
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.DeterminedBySections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.FrameOfPullbackFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.FrameOfLinearCombination
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.MorphismFromSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.UnionMonoidal

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace Rational

section Algebra
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] (D : DenseExtension R K)

omit [IsDomain R] in
theorem denominator (k : D.K') : ∃ (r : R) (x : D.R'), r ≠ 0 ∧ algebraMap R D.K' r * k = algebraMap D.R' D.K' x := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := D.R') k
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  obtain ⟨r, hr, z, hz⟩ := D.dvd y hy0
  refine ⟨r, z * x, hr, ?_⟩
  have : algebraMap D.R' D.K' y ≠ 0 := fun h => hy0 (IsFractionRing.injective D.R' D.K' (by rw [h, map_zero]))
  rw [IsScalarTower.algebraMap_apply R D.R' D.K', hz, map_mul, map_mul]
  field_simp

theorem one_tmul_smul {A B M : Type} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M] (a : A) (m : M) :
    (1 : B) ⊗ₜ[A] (a • m) = algebraMap A B a • ((1 : B) ⊗ₜ[A] m) := by
  rw [TensorProduct.tmul_smul, algebraMap_smul]

theorem denominator_tensor {M : Type} [AddCommGroup M] [Module D.R' M] (w : D.K' ⊗[D.R'] M) :
    ∃ (r : R) (t : M), r ≠ 0 ∧ algebraMap R D.K' r • w = (1 : D.K') ⊗ₜ[D.R'] t := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
  | tmul k m =>
    obtain ⟨r, x, hr, h⟩ := denominator D k
    refine ⟨r, x • m, hr, ?_⟩
    rw [one_tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, h, mul_one]
  | add a b ha hb =>
    obtain ⟨r, t, hr, h⟩ := ha
    obtain ⟨r', t', hr', h'⟩ := hb
    refine ⟨r * r', algebraMap R D.R' r' • t + algebraMap R D.R' r • t', mul_ne_zero hr hr', ?_⟩
    rw [TensorProduct.tmul_add, one_tmul_smul, one_tmul_smul, ← h, ← h', ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, smul_smul, smul_smul, smul_add, map_mul, mul_comm (algebraMap R D.K' r')]

theorem mem_span [IsFractionRing R K] {V M : Type} [AddCommGroup V] [Module K V] [AddCommGroup M] [Module D.R' M]
    (E : D.K' ⊗[K] V →ₗ[D.K'] D.K' ⊗[D.R'] M) (hE : Function.Surjective E) (s : M) :
    s ∈ Submodule.span D.R' {m : M | ∃ v : V, E (1 ⊗ₜ v) = 1 ⊗ₜ m} := by
  have key : ∀ w : D.K' ⊗[K] V, ∃ (v : V) (t : M), t ∈ Submodule.span D.R' {m : M | ∃ v : V, E (1 ⊗ₜ v) = 1 ⊗ₜ m} ∧
      E w = E (1 ⊗ₜ v) + 1 ⊗ₜ t := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
    | tmul k v =>
      obtain ⟨r, x, hr, h⟩ := denominator D k
      have hr0 : algebraMap R K r ≠ 0 := fun h => hr (IsFractionRing.injective R K (by rw [h, map_zero]))
      obtain ⟨v₁, rfl⟩ : ∃ v₁ : V, v = algebraMap R K r • v₁ := ⟨(algebraMap R K r)⁻¹ • v, by rw [smul_inv_smul₀ hr0]⟩
      obtain ⟨r₂, t, hr₂, ht⟩ := denominator_tensor D (E (1 ⊗ₜ v₁))
      obtain ⟨a, y, hx⟩ := D.approx r₂ x hr₂
      refine ⟨algebraMap R K a • v₁, y • t, Submodule.smul_mem _ _ (Submodule.subset_span ⟨algebraMap R K r₂ • v₁, ?_⟩), ?_⟩
      · rw [one_tmul_smul, map_smul, ← IsScalarTower.algebraMap_apply, ht]
      · have e : k ⊗ₜ[K] (algebraMap R K r • v₁) = algebraMap D.R' D.K' x • ((1 : D.K') ⊗ₜ[K] v₁) := by
          rw [← h, mul_comm, mul_smul, IsScalarTower.algebraMap_apply R K D.K', ← one_tmul_smul, TensorProduct.smul_tmul',
            smul_eq_mul, mul_one]
        rw [e, one_tmul_smul, one_tmul_smul, map_smul, map_smul, ← ht, smul_smul, ← add_smul, hx, map_add, map_mul,
          ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, mul_comm]
    | add a b ha hb =>
      obtain ⟨v, t, ht, h⟩ := ha
      obtain ⟨v', t', ht', h'⟩ := hb
      refine ⟨v + v', t + t', Submodule.add_mem _ ht ht', ?_⟩
      rw [map_add, h, h', TensorProduct.tmul_add, TensorProduct.tmul_add, map_add]
      abel
  obtain ⟨w, hw⟩ := hE (1 ⊗ₜ s)
  obtain ⟨v, t, ht, h⟩ := key w
  have : s - t ∈ Submodule.span D.R' {m : M | ∃ v : V, E (1 ⊗ₜ v) = 1 ⊗ₜ m} :=
    Submodule.subset_span ⟨v, by rw [TensorProduct.tmul_sub, ← hw, h, add_sub_cancel_right]⟩
  simpa using Submodule.add_mem _ this ht

end Algebra

def pull {X X' : Scheme.{0}} (c : X' ⟶ X) (M : X.Modules) (s : Γ(M, ⊤)) : Γ((Scheme.Modules.pullback c).obj M, ⊤) :=
  (((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app M).app ⊤) s

theorem pull_zero {X X' : Scheme.{0}} (c : X' ⟶ X) (M : X.Modules) : pull c M 0 = 0 :=
  Scheme.Modules.pullbackLocalSection_zero c (L := M) (U := ⊤)

theorem inv_hom_app {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N) (s : Γ(M, ⊤)) : e.inv.app ⊤ (e.hom.app ⊤ s) = s := by
  have h := congrArg (fun k => Scheme.Modules.Hom.app k ⊤ s) e.hom_inv_id
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app, CategoryTheory.comp_apply, CategoryTheory.id_apply] using h

theorem sections {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (D : DenseExtension R K)
    {X X' Y : Scheme.{0}} (f : X ⟶ Spec (.of K)) (f' : X' ⟶ Spec (.of D.K')) (h : Y ⟶ Spec (.of D.R')) [IsProper f] [IsProper h]
    (q : X' ⟶ X) (p : X' ⟶ Y) (𝓛 : X.Modules) (𝓝 : Y.Modules) (hq : IsPullback q f' f (spA K D.K'))
    (hp : IsPullback p f' h (spA D.R' D.K')) (h𝓛 : 𝓛.IsInvertible) (h𝓝 : 𝓝.IsInvertible)
    (e : (Scheme.Modules.pullback q).obj 𝓛 ≅ (Scheme.Modules.pullback p).obj 𝓝) (s : Γ(𝓝, ⊤)) :
    ∃ (n : ℕ) (a : Fin n → Γ(Y, ⊤)) (t : Fin n → Γ(𝓝, ⊤)) (v : Fin n → Γ(𝓛, ⊤)), s = ∑ j, a j • t j ∧
      ∀ j, e.hom.app ⊤ (pull q 𝓛 (v j)) = pull p 𝓝 (t j) := by
  haveI : Module.Flat D.R' D.K' := IsLocalization.flat D.K' (nonZeroDivisors D.R')
  letI : Algebra K Γ(X, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop).hom.toAlgebra
  letI : Module K Γ(𝓛, ⊤) := Module.compHom _ (algebraMap K Γ(X, ⊤))
  letI : Algebra D.R' Γ(Y, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of D.R')).inv ≫ h.appTop).hom.toAlgebra
  letI : Module D.R' Γ(𝓝, ⊤) := Module.compHom _ (algebraMap D.R' Γ(Y, ⊤))
  letI : Algebra D.K' Γ(X', ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of D.K')).inv ≫ f'.appTop).hom.toAlgebra
  letI : Module D.K' Γ((Scheme.Modules.pullback q).obj 𝓛, ⊤) := Module.compHom _ (algebraMap D.K' Γ(X', ⊤))
  letI : Module D.K' Γ((Scheme.Modules.pullback p).obj 𝓝, ⊤) := Module.compHom _ (algebraMap D.K' Γ(X', ⊤))
  obtain ⟨β, hβ⟩ := Scheme.Modules.IsInvertible.exists_tensorProduct_linearEquiv_sections_pullback_of_flat D.K' f f' q hq 𝓛 h𝓛
  obtain ⟨γ, hγ⟩ := Scheme.Modules.IsInvertible.exists_tensorProduct_linearEquiv_sections_pullback_of_flat D.K' h f' p hp 𝓝 h𝓝
  let ε : Γ((Scheme.Modules.pullback q).obj 𝓛, ⊤) →ₗ[D.K'] Γ((Scheme.Modules.pullback p).obj 𝓝, ⊤) :=
    { toFun := fun w => e.hom.app ⊤ w
      map_add' := fun a b => map_add (e.hom.app ⊤).hom a b
      map_smul' := fun k w => Scheme.Modules.Hom.app_smul e.hom (algebraMap D.K' Γ(X', ⊤) k) w }
  have hε : Function.Surjective ε := fun w => ⟨e.inv.app ⊤ w, inv_hom_app e.symm w⟩
  have hs := mem_span D (γ.symm.toLinearMap ∘ₗ ε ∘ₗ β.toLinearMap) (γ.symm.surjective.comp (hε.comp β.surjective)) s
  obtain ⟨n, a, t, hs⟩ := Submodule.mem_span_set'.1 hs
  choose v hv using fun j => (t j).2
  refine ⟨n, fun j => algebraMap D.R' Γ(Y, ⊤) (a j), fun j => t j, v, hs.symm, fun j => ?_⟩
  have h1 : γ.symm (ε (β (1 ⊗ₜ v j))) = 1 ⊗ₜ (t j : Γ(𝓝, ⊤)) := hv j
  rw [LinearEquiv.symm_apply_eq, hβ, hγ] at h1
  exact h1

theorem presentation {S : Type} [CommRing S] {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (M : X.Modules) (N : ℕ) (σ : Fin (N + 1) → Γ(M, ⊤))
    (h : ∀ x : X, ∃ (i : Fin (N + 1)) (U : X.Opens), x ∈ U ∧ Scheme.Modules.IsFrameOn (σ i) U) :
    ∃ 𝔓 : M.ProjPresentation f N, 𝔓.σ = σ := by
  obtain ⟨𝔓, h𝔓, -⟩ := Scheme.Modules.exists_projPresentation_of_iSup_eq_top f M N σ
    (fun i => ⨆ U : {U : X.Opens // Scheme.Modules.IsFrameOn (σ i) U}, U.1)
    (by
      refine top_le_iff.1 fun x _ => ?_
      obtain ⟨i, U, hx, hU⟩ := h x
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, hU⟩, hx⟩⟩)
    (fun i V hV => Scheme.Modules.IsFrameOn.of_iSup_monoidalV2 _ (fun U => U.2) le_top hV)
  exact ⟨𝔓, h𝔓⟩

theorem toProj_eq {S : Type} [CommRing S] {X : Scheme.{0}} {f g : X ⟶ Spec (.of S)} (hfg : f = g) {M : X.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation f N) (𝔔 : M.ProjPresentation g N) (h : ∀ i, 𝔓.σ i = 𝔔.σ i) : 𝔓.toProj = 𝔔.toProj := by
  subst hfg
  exact 𝔓.toProj_eq_of_forall_sections_eq 𝔔 h

end Rational

open Rational in
theorem rational : LRational := by
  intro R K _ _ _ _ _ _ D X X' Y f f' h _ _ q p 𝓛 𝓝 hq hp h𝓛 h𝓝 ⟨e⟩ ⟨N₀, ⟨𝔔₀⟩⟩
  choose n a t v hs hv using fun i => sections D f f' h q p 𝓛 𝓝 hq hp h𝓛 h𝓝 e (𝔔₀.σ i)
  let ε := Fintype.equivFin (Σ i, Fin (n i))
  let τ : Fin (Fintype.card (Σ i, Fin (n i)) + 1) → Γ(𝓝, ⊤) := Matrix.vecCons 0 fun k => t (ε.symm k).1 (ε.symm k).2
  let ν : Fin (Fintype.card (Σ i, Fin (n i)) + 1) → Γ(𝓛, ⊤) := Matrix.vecCons 0 fun k => v (ε.symm k).1 (ε.symm k).2
  have hτν : ∀ k, e.hom.app ⊤ (pull q 𝓛 (ν k)) = pull p 𝓝 (τ k) := by
    refine Fin.cases ?_ fun k => hv _ _
    change e.hom.app ⊤ (pull q 𝓛 0) = pull p 𝓝 0
    rw [pull_zero, pull_zero, map_zero]
  obtain ⟨𝔔, h𝔔⟩ := presentation h 𝓝 _ τ fun y => by
    obtain ⟨i, U, hy, hU⟩ := 𝔔₀.exists_mem_isFrameOn y
    rw [hs i] at hU
    obtain ⟨j, W, hyW, hW⟩ := Scheme.Modules.exists_frame_of_frame_sum_smul 𝓝 (a i) (t i) y ⟨U, hy, fun V hV => hU le_top hV⟩
    refine ⟨(ε ⟨i, j⟩).succ, W, hyW, ?_⟩
    have : τ (ε ⟨i, j⟩).succ = t i j := congrArg (fun z : Σ i, Fin (n i) => t z.1 z.2) (ε.symm_apply_apply ⟨i, j⟩)
    rw [this]
    exact fun V _ hV => hW V hV
  obtain ⟨𝔔₁, h𝔔₁, k𝔔₁⟩ := 𝔔.exists_sigma_eq_toProj_eq_comp_map_of_algebraMap (R := R)
  obtain ⟨𝔔₂, h𝔔₂, k𝔔₂⟩ := 𝔔₁.exists_projPresentation_pullback_sigma_eq_toProj_eq p
  obtain ⟨𝔔₃, k𝔔₃, h𝔔₃⟩ := 𝔔₂.exists_of_iso e.symm
  have hσ : ∀ k, 𝔔₃.σ k = pull q 𝓛 (ν k) := fun k => by
    rw [h𝔔₃, h𝔔₂, h𝔔₁, h𝔔, ← inv_hom_app e (pull q 𝓛 (ν k)), hτν]
    rfl
  haveI : Surjective (spA K D.K') := ⟨fun x => ⟨default, Subsingleton.elim _ _⟩⟩
  haveI : Surjective q := MorphismProperty.of_isPullback (P := @Surjective) hq.flip inferInstance
  obtain ⟨𝔓, h𝔓⟩ := presentation f 𝓛 _ ν fun x => by
    obtain ⟨z, rfl⟩ := q.surjective x
    obtain ⟨k, U, hz, hU⟩ := 𝔔₃.exists_mem_isFrameOn z
    rw [hσ] at hU
    obtain ⟨W, hzW, hW⟩ := Scheme.Modules.exists_frame_of_frame_pullback q 𝓛 h𝓛 (ν k) z ⟨U, hz, fun V hV => hU le_top hV⟩
    exact ⟨k, W, hzW, fun V _ hV => hW V hV⟩
  obtain ⟨𝔓₁, h𝔓₁, k𝔓₁⟩ := 𝔓.exists_sigma_eq_toProj_eq_comp_map_of_algebraMap (R := R)
  obtain ⟨𝔓₂, h𝔓₂, k𝔓₂⟩ := 𝔓₁.exists_projPresentation_pullback_sigma_eq_toProj_eq q
  refine ⟨_, 𝔓, 𝔔, ?_⟩
  rw [← k𝔓₁, ← k𝔓₂, ← k𝔔₁, ← k𝔔₂, ← k𝔔₃]
  refine toProj_eq ?_ 𝔓₂ 𝔔₃ fun k => ?_
  · rw [hq.w_assoc, hp.w_assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  · rw [hσ, h𝔓₂, h𝔓₁, h𝔓]
    rfl

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
