import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.TorsionCoefficients
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.PrismHomotopy
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.CupProductLeibniz
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.GeometricDatumPullback
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.CoherentRings
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.FiniteKernels
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.ZMod
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientRepresentation coefficientModule)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ShapiroCoefficientMap
section grp
variable {𝒢 : Type} [Group 𝒢] (e : 𝒢 →* 𝒢)
def partAwayFromIdempotent (g : 𝒢) : 𝒢 := (e g)⁻¹ * g
variable {e}
variable (hi : ∀ g, e (e g) = e g) (hc : ∀ g h, e h = 1 → e g * h = h * e g)
include hi in
theorem map_partAwayFromIdempotent (g : 𝒢) : e (partAwayFromIdempotent e g) = 1 := by simp [partAwayFromIdempotent, hi]
include hi hc in
theorem partAwayFromIdempotent_mul₂ (g h : 𝒢) : partAwayFromIdempotent e (g * h) = partAwayFromIdempotent e g * partAwayFromIdempotent e h := by
  have h1 := hc h⁻¹ _ (map_partAwayFromIdempotent hi g)
  rw [map_inv] at h1
  unfold partAwayFromIdempotent at h1 ⊢
  calc (e (g * h))⁻¹ * (g * h) = (e h)⁻¹ * ((e g)⁻¹ * g) * h := by simp [map_mul, mul_assoc]
    _ = ((e g)⁻¹ * g) * (e h)⁻¹ * h := by rw [h1]
    _ = _ := by simp [mul_assoc]
include hi hc in
theorem partAwayFromIdempotent_mul_map (g : 𝒢) : partAwayFromIdempotent e g * e g = g := by
  rw [← hc g _ (map_partAwayFromIdempotent hi g)]; simp [partAwayFromIdempotent]
theorem partAwayFromIdempotent_of_map_eq_one {h : 𝒢} (h1 : e h = 1) : partAwayFromIdempotent e h = h := by simp [partAwayFromIdempotent, h1]
end grp
theorem transl_sum {Λ 𝒢 N : Type} [CommRing Λ] [Group 𝒢] [AddCommGroup N] [Module Λ N] (x : MonoidAlgebra Λ 𝒢)
    (F : 𝒢 → N) (g : 𝒢) : transl N x F g = ∑ h ∈ x.coeff.support, x.coeff h • F (g * h) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
  simp [Finsupp.sum, map_sum, ArithmeticGroupCohomology.transl_single]
section fn
variable {Λ T Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
  [Module Λ N] {ι : Γ →* 𝒢} {L L' : Level Λ 𝒢} {Γ' : Subgroup Γ} {e : 𝒢 →* 𝒢} {a : L.Act T} {a' : L'.Act T}
  {ρ : Representation Λ Γ N} {ρ' : Representation Λ Γ' N}
  (hS : SPartProjection ι L.K L'.K Γ' e)
  (hχ : ∀ k (h : k ∈ L'.K), L'.χ ⟨k, h⟩ = L.χ ⟨(e k)⁻¹ * k, (hS.memP k).1 h⟩)
def awayMap (f : Fn a N) : Fn a' N := ⟨fun g => f.val (partAwayFromIdempotent e g), fun k g => by
  show f.val (partAwayFromIdempotent e (g * k)) = (L'.χ ⟨k.1, k.2⟩).val • f.val (partAwayFromIdempotent e g)
  rw [partAwayFromIdempotent_mul₂ hS.idem hS.comm, hχ k.1 k.2]
  exact f.2 ⟨partAwayFromIdempotent e k, (hS.memP k).1 k.2⟩ _⟩
theorem awayMap_val (f : Fn a N) (g : 𝒢) : (awayMap (a' := a') hS hχ f).val g = f.val (partAwayFromIdempotent e g) := rfl
theorem awayMap_add (f f' : Fn a N) :
    awayMap (a' := a') hS hχ (f + f') = awayMap hS hχ f + awayMap hS hχ f' := ArithmeticGroupCohomology.Fn.ext fun _ => rfl
theorem awayMap_smul (t : T) (f : Fn a N) (hop : ∃ x : MonoidAlgebra Λ 𝒢, (∀ g ∈ x.coeff.support, e g = 1) ∧
    a.op t - x ∈ L.ideal ∧ a'.op t - x ∈ L'.ideal) : awayMap (a' := a') hS hχ (t • f) = t • awayMap hS hχ f := by
  obtain ⟨x, hx, h1, h2⟩ := hop
  refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
  show transl N (a.op t) f.val (partAwayFromIdempotent e g) = transl N (a'.op t) (awayMap (a' := a') hS hχ f).val g
  refine (congrFun (ArithmeticGroupCohomology.Level.Act.congr N h1 f.2) _).trans ((?_ : _ = _).trans
    (congrFun (ArithmeticGroupCohomology.Level.Act.congr N h2 (awayMap (a' := a') hS hχ f).2) g).symm)
  rw [transl_sum, transl_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  show _ = _ • f.val (partAwayFromIdempotent e (g * h))
  rw [partAwayFromIdempotent_mul₂ hS.idem hS.comm, partAwayFromIdempotent_of_map_eq_one (hx h hh)]; rfl
variable (hρ : ∀ (γ : Γ') v (h : e (ι γ) ∈ L.K), ρ' γ v = ((L.χ ⟨e (ι γ), h⟩)⁻¹ : Λˣ) • ρ γ v)
include hρ in
theorem awayMap_rho (γ : Γ') (f : Fn a N) : awayMap (a' := a') hS hχ (coefficientRepresentation a ρ ι γ f) =
    coefficientRepresentation a' ρ' (ι.comp Γ'.subtype) γ (awayMap hS hχ f) := by
  have hk : e (ι γ) ∈ L.K := (hS.memG γ).1 γ.2
  have hk' : e (ι γ)⁻¹ ∈ L.K := by rw [map_inv]; exact inv_mem hk
  refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
  show ρ γ (f.val ((ι γ)⁻¹ * partAwayFromIdempotent e g)) = ρ' γ (f.val (partAwayFromIdempotent e ((ι γ)⁻¹ * g)))
  rw [hρ γ _ hk, partAwayFromIdempotent_mul₂ hS.idem hS.comm, Units.smul_def, ← map_smul]
  congr 1
  have h2 : f.val ((ι γ)⁻¹ * partAwayFromIdempotent e g) = (L.χ ⟨e (ι γ)⁻¹, hk'⟩).val • f.val (partAwayFromIdempotent e (ι γ)⁻¹ * partAwayFromIdempotent e g) := by
    refine (congrArg f.val ?_).trans (f.2 ⟨e (ι γ)⁻¹, hk'⟩ _)
    show _ = partAwayFromIdempotent e (ι γ)⁻¹ * partAwayFromIdempotent e g * e (ι γ)⁻¹
    rw [mul_assoc, ← hS.comm _ _ (map_partAwayFromIdempotent hS.idem g), ← mul_assoc, partAwayFromIdempotent_mul_map hS.idem hS.comm]
  have h3 : (⟨e (ι γ)⁻¹, hk'⟩ : L.K) = ⟨e (ι γ), hk⟩⁻¹ := Subtype.ext (map_inv e _)
  rw [h2, h3, map_inv]
variable (hop : ∀ t, ∃ x : MonoidAlgebra Λ 𝒢, (∀ g ∈ x.coeff.support, e g = 1) ∧
    a.op t - x ∈ L.ideal ∧ a'.op t - x ∈ L'.ideal)
def phiMap : Fn a N →ₗ[T] Representation.coindV Γ'.subtype (coefficientRepresentation a' ρ' (ι.comp Γ'.subtype)) where
  toFun f := ⟨fun γ => awayMap hS hχ (coefficientRepresentation a ρ ι γ f), fun h γ => by
    show awayMap hS hχ (coefficientRepresentation a ρ ι (h.1 * γ) f) = _
    rw [map_mul, Module.End.mul_apply, awayMap_rho hS hχ hρ]⟩
  map_add' f f' := Subtype.ext (funext fun γ => show awayMap hS hχ (coefficientRepresentation a ρ ι γ (f + f')) =
    awayMap hS hχ (coefficientRepresentation a ρ ι γ f) + awayMap hS hχ (coefficientRepresentation a ρ ι γ f') by rw [map_add, awayMap_add])
  map_smul' t f := Subtype.ext (funext fun γ => show awayMap hS hχ (coefficientRepresentation a ρ ι γ (t • f)) =
    t • awayMap hS hχ (coefficientRepresentation a ρ ι γ f) by rw [map_smul, awayMap_smul hS hχ t _ (hop t)])
theorem phiMap_apply (f : Fn a N) (γ : Γ) :
    (phiMap hS hχ hρ hop f).1 γ = awayMap hS hχ (coefficientRepresentation a ρ ι γ f) := rfl
theorem phiMap_rho (δ : Γ) (f : Fn a N) : phiMap hS hχ hρ hop (coefficientRepresentation a ρ ι δ f) =
    Representation.coind Γ'.subtype (coefficientRepresentation a' ρ' (ι.comp Γ'.subtype)) δ (phiMap hS hχ hρ hop f) :=
  Subtype.ext (funext fun γ => show awayMap hS hχ (coefficientRepresentation a ρ ι γ (coefficientRepresentation a ρ ι δ f)) =
    awayMap hS hχ (coefficientRepresentation a ρ ι (γ * δ) f) by rw [map_mul]; rfl)
end fn
end IntegralDuality.ShapiroCoefficientMap
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientRepresentation coefficientModule)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ShapiroCoefficientIso
open IntegralDuality.ShapiroCoefficientMap
variable {Λ T Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
  [Module Λ N] {ι : Γ →* 𝒢} {L L' : Level Λ 𝒢} {Γ' : Subgroup Γ} {e : 𝒢 →* 𝒢} {a : L.Act T} {a' : L'.Act T}
  {ρ : Representation Λ Γ N} {ρ' : Representation Λ Γ' N}
  (hS : SPartProjection ι L.K L'.K Γ' e)
  (hχ : ∀ k (h : k ∈ L'.K), L'.χ ⟨k, h⟩ = L.χ ⟨(e k)⁻¹ * k, (hS.memP k).1 h⟩)
  (hρ : ∀ (γ : Γ') v (h : e (ι γ) ∈ L.K), ρ' γ v = ((L.χ ⟨e (ι γ), h⟩)⁻¹ : Λˣ) • ρ γ v)
  (hop : ∀ t, ∃ x : MonoidAlgebra Λ 𝒢, (∀ g ∈ x.coeff.support, e g = 1) ∧
    a.op t - x ∈ L.ideal ∧ a'.op t - x ∈ L'.ideal)
  (hW : ∀ g, ∃ γ, e (ι γ * g) ∈ L.K)
theorem rho_inj (γ : Γ) {v w : N} (h : ρ γ v = ρ γ w) : v = w := by
  have := congrArg (ρ γ⁻¹) h
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, ← Module.End.mul_apply, ← map_mul,
    inv_mul_cancel, map_one] at this
include hW in
theorem phiMap_inj : Function.Injective (phiMap (a := a) (a' := a') (ρ := ρ) (ρ' := ρ') hS hχ hρ hop) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ArithmeticGroupCohomology.Fn.ext fun g => ?_
  obtain ⟨γ, hγ⟩ := hW g
  have h1 := congrArg (fun φ => (φ.1 γ).val (partAwayFromIdempotent e (ι γ * g))) hf
  change ρ γ (f.val ((ι γ)⁻¹ * partAwayFromIdempotent e (partAwayFromIdempotent e (ι γ * g)))) = 0 at h1
  rw [partAwayFromIdempotent_of_map_eq_one (map_partAwayFromIdempotent hS.idem _)] at h1
  have h2 : f.val ((ι γ)⁻¹ * partAwayFromIdempotent e (ι γ * g)) = 0 := rho_inj (ρ := ρ) γ (h1.trans (map_zero _).symm)
  have h3 : g = (ι γ)⁻¹ * partAwayFromIdempotent e (ι γ * g) * e (ι γ * g) := by rw [mul_assoc, partAwayFromIdempotent_mul_map hS.idem hS.comm]; simp
  show f.val g = 0
  rw [h3]
  exact (f.2 ⟨_, hγ⟩ _).trans (by show _ • f.val _ = 0; rw [h2, smul_zero])
def levelChangePreimageValue (ρ : Representation Λ Γ N) (ψ : Representation.coindV Γ'.subtype (coefficientRepresentation a' ρ' (ι.comp Γ'.subtype))) (g : 𝒢) (γ : Γ)
    (h : e (ι γ * g) ∈ L.K) : N := (L.χ ⟨_, h⟩).val • ρ γ⁻¹ ((ψ.1 γ).val (ι γ * g))
include hS hρ in
theorem levelChangePreimageValue_indep (ψ : Representation.coindV Γ'.subtype (coefficientRepresentation a' ρ' (ι.comp Γ'.subtype))) (g : 𝒢) (γ1 γ2 : Γ)
    (h1 : e (ι γ1 * g) ∈ L.K) (h2 : e (ι γ2 * g) ∈ L.K) : levelChangePreimageValue ρ ψ g γ2 h2 = levelChangePreimageValue ρ ψ g γ1 h1 := by
  have hd : e (ι (γ2 * γ1⁻¹)) ∈ L.K := by
    have : ι (γ2 * γ1⁻¹) = (ι γ2 * g) * (ι γ1 * g)⁻¹ := by simp [mul_assoc]
    rw [this, map_mul, map_inv]; exact mul_mem h2 (inv_mem h1)
  obtain ⟨δ, hδ⟩ : ∃ δ : Γ', (δ : Γ) = γ2 * γ1⁻¹ := ⟨⟨_, (hS.memG _).2 hd⟩, rfl⟩
  have hd' : e (ι δ) ∈ L.K := hδ ▸ hd
  have e1 : Γ'.subtype δ * γ1 = γ2 := by simp [hδ]
  have hψ := ψ.2 δ γ1
  rw [e1] at hψ
  have e2 : (ι δ)⁻¹ * (ι γ2 * g) = ι γ1 * g := by rw [hδ]; simp [mul_assoc]
  have hv : (ψ.1 γ2).val (ι γ2 * g) = ((L.χ ⟨_, hd'⟩)⁻¹ : Λˣ).val • ρ δ ((ψ.1 γ1).val (ι γ1 * g)) := by
    rw [hψ]
    show ρ' δ ((ψ.1 γ1).val ((ι δ)⁻¹ * (ι γ2 * g))) = _
    rw [e2, hρ δ _ hd', Units.smul_def]
  unfold levelChangePreimageValue
  rw [hv, map_smul, ← Module.End.mul_apply, ← map_mul, smul_smul]
  have e3 : γ2⁻¹ * (δ : Γ) = γ1⁻¹ := by rw [hδ]; group
  rw [e3]
  congr 1
  have hc : L.χ ⟨_, h2⟩ = L.χ ⟨_, hd'⟩ * L.χ ⟨_, h1⟩ := by
    rw [← map_mul]; congr 1; apply Subtype.ext
    show e (ι γ2 * g) = e (ι δ) * e (ι γ1 * g)
    rw [← map_mul, hδ]; simp [mul_assoc]
  rw [hc, ← Units.val_mul, mul_right_comm, mul_inv_cancel, one_mul]
variable (ρ) in
def invFn (ψ : Representation.coindV Γ'.subtype (coefficientRepresentation a' ρ' (ι.comp Γ'.subtype))) : Fn a N :=
  ⟨fun g => levelChangePreimageValue ρ ψ g (hW g).choose (hW g).choose_spec, fun k g => by
    show levelChangePreimageValue ρ ψ (g * k) _ (hW (g * k)).choose_spec = (L.χ k).val • levelChangePreimageValue ρ ψ g _ (hW g).choose_spec
    obtain ⟨γ, h⟩ : ∃ γ, (hW g).choose = γ := ⟨_, rfl⟩
    have h0 := (hW g).choose_spec
    rw [h] at h0
    have h' : e (ι γ * (g * k)) ∈ L.K := by rw [← mul_assoc, map_mul]; exact mul_mem h0 (hS.eK _ k.2)
    rw [levelChangePreimageValue_indep hS hρ ψ (g * k) γ _ h', levelChangePreimageValue_indep hS hρ ψ g γ _ h0]
    have hk' : (k : 𝒢) ∈ L'.K := (hS.memP k).2 (mul_mem (inv_mem (hS.eK _ k.2)) k.2)
    have hv : (ψ.1 γ).val (ι γ * (g * k)) =
        (L.χ ⟨(e k)⁻¹ * k, (hS.memP k).1 hk'⟩).val • (ψ.1 γ).val (ι γ * g) := by
      rw [← mul_assoc, ← hχ k hk']; exact (ψ.1 γ).2 ⟨k, hk'⟩ _
    unfold levelChangePreimageValue
    rw [hv, map_smul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← map_mul, mul_comm (L.χ k),
      ← map_mul]
    congr 3
    apply Subtype.ext
    simp [map_mul, mul_assoc]⟩
include hW in
theorem phiMap_surj : Function.Surjective (phiMap (a := a) (a' := a') (ρ := ρ) (ρ' := ρ') hS hχ hρ hop) := by
  intro ψ
  refine ⟨invFn ρ hS hχ hρ hW ψ, Subtype.ext (funext fun δ => ArithmeticGroupCohomology.Fn.ext fun g => ?_)⟩
  have h0 : e (ι δ * ((ι δ)⁻¹ * partAwayFromIdempotent e g)) ∈ L.K := by
    rw [mul_inv_cancel_left, map_partAwayFromIdempotent hS.idem]; exact one_mem _
  show ρ δ (levelChangePreimageValue ρ ψ ((ι δ)⁻¹ * partAwayFromIdempotent e g) _ (hW _).choose_spec) = (ψ.1 δ).val g
  rw [levelChangePreimageValue_indep hS hρ ψ _ δ _ h0]
  unfold levelChangePreimageValue
  have h1 : (⟨_, h0⟩ : L.K) = 1 := Subtype.ext (by simp [map_partAwayFromIdempotent hS.idem])
  rw [h1, map_one, Units.val_one, one_smul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply, mul_inv_cancel_left]
  have hk : e g ∈ L'.K := (hS.memP _).2 (by rw [hS.idem, inv_mul_cancel]; exact one_mem _)
  have hχ1 : L'.χ ⟨e g, hk⟩ = 1 := by
    rw [hχ, ← map_one L.χ]; congr 1; exact Subtype.ext (by simp [hS.idem])
  have := (ψ.1 δ).2 ⟨e g, hk⟩ (partAwayFromIdempotent e g)
  rw [hχ1, Units.val_one, one_smul] at this
  refine this.symm.trans ?_
  show (ψ.1 δ).val (partAwayFromIdempotent e g * e g) = _
  rw [partAwayFromIdempotent_mul_map hS.idem hS.comm]
def repIso : coefficientModule a ρ ι ≅ Rep.coind Γ'.subtype (coefficientModule a' ρ' (ι.comp Γ'.subtype)) :=
  Rep.mkIso (Representation.IntertwiningMap.ofBijective
    { toLinearMap := phiMap hS hχ hρ hop, isIntertwining' := fun g => LinearMap.ext fun f => phiMap_rho hS hχ hρ hop g f }
    ⟨phiMap_inj hS hχ hρ hop hW, phiMap_surj hS hχ hρ hop hW⟩)
def cohIso (j : ℕ) : AutomorphicCohomology.coefficientCohomology a ρ ι j ≃ₗ[T] AutomorphicCohomology.coefficientCohomology a' ρ' (ι.comp Γ'.subtype) j :=
  ((groupCohomology.functor T Γ j).mapIso (repIso hS hχ hρ hop hW) ≪≫ groupCohomology.coindIso _ j).toLinearEquiv
end IntegralDuality.ShapiroCoefficientIso
end
end
section
namespace IntegralDuality
theorem shP : ShP := by
  intro Λ T Γ 𝒢 N _ _ _ _ _ _ _ ι L L' Γ' e a a' ρ ρ' hS hW hχ hρ hop j
  exact ⟨ShapiroCoefficientIso.cohIso hS hχ hρ hop hW j⟩
end IntegralDuality
end
section
noncomputable section
namespace IntegralDuality
theorem tripleLongExactSequence_holds : TripleLongExactSequence := tripleLongExactSequence_of_elem elem
theorem coefficientLongExactSequence_holds : CoefficientLongExactSequence := coefficientLongExactSequence_of_elem elem
theorem htp : ContiguousMapsAgree := contiguousMapsAgree_of_elem elem
theorem cmp : Cmp := cmp_of elem
theorem piH : PiH := piH_of elem
theorem relativeLongExactSequence_holds : RelativeLongExactSequence := relativeLongExactSequence_of_elem_cmp_mapLaw elem cmp mapLaw
theorem stratumRestrictionSurjective_holds : StratumRestrictionSurjective := stratumRestrictionSurjective_of_elem_htp_mapLaw elem htp mapLaw
theorem strataRestrictionInjective_holds : StrataRestrictionInjective := strataRestrictionInjective_of_elem_htp_mapLaw elem htp mapLaw
theorem intN3 : InteriorCupNaturality := intN3_of elem
theorem siegS : SiegelStratumInteriorClassExtends := siegS_of elem relativeLongExactSequence_holds stratumRestrictionSurjective_holds mapLaw cmp
theorem pullS : GeometricDatumSLevel := pullS_of geometricDatum_pullback_holds
theorem intN1 : InteriorMapNaturality := intN1_of elem semi
theorem intN2 : InteriorConnectingNaturality := intN2_of elem coefficientLongExactSequence_holds
theorem intN4 : InteriorCorestrictionNaturality := intN4_of elem htp cmp mapLaw
theorem bdK : BdK := bdK_of elem tripleLongExactSequence_holds relativeLongExactSequence_holds strataRestrictionInjective_holds stratumRestrictionSurjective_holds cmp mapLaw
end IntegralDuality
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CochainMapFunctoriality
open CategoryTheory MonoidalCategory
open scoped Classical
variable {k Γ S : Type} [CommRing k] [Group Γ] [MulAction Γ S]
variable (k Γ S) in
abbrev permutationModuleRep : Rep.{0} k Γ := Rep.of (IntegralDuality.Top.finRho S (Representation.trivial k Γ k))
def te (N : Rep.{0} k Γ) : TensorProduct k N (S →₀ k) ≃ₗ[k] (S →₀ N) := TensorProduct.finsuppScalarRight k k N S
theorem tensorFinsuppEquiv_tmul_single (N : Rep.{0} k Γ) (n : N) (s : S) (c : k) : te N (n ⊗ₜ Finsupp.single s c) = Finsupp.single s (c • n) := by
  ext t
  simp only [te, TensorProduct.finsuppScalarRight_apply_tmul_apply, Finsupp.single_apply]
  split_ifs <;> simp
theorem te_equivariant (N : Rep.{0} k Γ) (g : Γ) :
    (te N).toLinearMap ∘ₗ (N.ρ.tprod (permutationModuleRep k Γ S).ρ) g = IntegralDuality.Top.finRho S N.ρ g ∘ₗ (te N).toLinearMap := by
  refine TensorProduct.ext' fun n y => ?_
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [TensorProduct.tmul_add, map_add, hu, hv, ← map_add, ← TensorProduct.tmul_add]
  | single s c =>
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [Representation.tprod_apply, TensorProduct.map_tmul]
    simp [IntegralDuality.Top.finRho, tensorFinsuppEquiv_tmul_single]
def tensorPermutationToFinsupp (N : Rep.{0} k Γ) : N ⊗ permutationModuleRep k Γ S ⟶ Rep.of (IntegralDuality.Top.finRho S N.ρ) := Rep.ofHom ⟨(te N).toLinearMap, te_equivariant N⟩
def finsuppToTensorPermutation (N : Rep.{0} k Γ) : Rep.of (IntegralDuality.Top.finRho S N.ρ) ⟶ N ⊗ permutationModuleRep k Γ S := Rep.ofHom ⟨(te N).symm.toLinearMap, fun g => by
  rw [LinearEquiv.toLinearMap_symm_comp_eq, ← LinearMap.comp_assoc, te_equivariant, LinearMap.comp_assoc,
    LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.comp_id]⟩
theorem tensorPermutationToFinsupp_comp_inv (N : Rep.{0} k Γ) : tensorPermutationToFinsupp (S := S) N ≫ finsuppToTensorPermutation N = 𝟙 _ := by
  ext x; simp [tensorPermutationToFinsupp, finsuppToTensorPermutation]
theorem finsuppToTensorPermutation_comp_inv (N : Rep.{0} k Γ) : finsuppToTensorPermutation (S := S) N ≫ tensorPermutationToFinsupp N = 𝟙 _ := by
  ext x; simp [tensorPermutationToFinsupp, finsuppToTensorPermutation]
def FinsuppRepMap {N N' : Rep.{0} k Γ} (p : N ⟶ N') : Rep.of (IntegralDuality.Top.finRho S N.ρ) ⟶ Rep.of (IntegralDuality.Top.finRho S N'.ρ) :=
  Rep.ofHom ⟨Finsupp.mapRange.linearMap p.hom.toLinearMap, fun g => by
    ext s v
    simp [IntegralDuality.Top.finRho, Rep.hom_comm_apply]⟩
theorem nat {N N' : Rep.{0} k Γ} (p : N ⟶ N') : (p ▷ permutationModuleRep k Γ S) ≫ tensorPermutationToFinsupp N' = tensorPermutationToFinsupp N ≫ FinsuppRepMap p := by
  ext x t
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, Finsupp.add_apply] at hu hv ⊢; rw [hu, hv]
  | tmul n y =>
    change te N' (p.hom n ⊗ₜ y) t = p.hom (te N (n ⊗ₜ y) t)
    simp [te, TensorProduct.finsuppScalarRight_apply_tmul_apply]
end IntegralDuality.CochainMapFunctoriality
namespace IntegralDuality.CochainMapFunctoriality
theorem transp {J A B : Type} [AddCommGroup A] [AddCommGroup B] {A' B' : J → Type} [∀ j, AddCommGroup (A' j)]
    [∀ j, AddCommGroup (B' j)] (e : A ≃+ B) (pA : ∀ j, A →+ A' j) (iA : ∀ j, A' j →+ A) (pB : ∀ j, B →+ B' j)
    (iB : ∀ j, B' j →+ B) (hA : ∀ j x, pA j (iA j x) = x) (hB : ∀ j y, pB j (iB j y) = y)
    (he : ∀ j x, e (iA j (pA j x)) = iB j (pB j (e x))) (hP : Function.Bijective fun (y : B) j => pB j y) :
    Function.Bijective fun (x : A) j => pA j x := by
  have iAinj : ∀ j, Function.Injective (iA j) := fun j a b h => by rw [← hA j a, h, hA]
  have iBinj : ∀ j, Function.Injective (iB j) := fun j a b h => by rw [← hB j a, h, hB]
  refine ⟨(injective_iff_map_eq_zero (AddMonoidHom.pi pA)).2 fun x hx => ?_, fun z => ?_⟩
  · have h0 : ∀ j, pB j (e x) = 0 := fun j => iBinj j (by
      rw [← he, show pA j x = 0 from congrFun hx j, map_zero, map_zero, map_zero])
    have : e x = 0 := (injective_iff_map_eq_zero (AddMonoidHom.pi pB)).1 hP.1 _ (funext h0)
    exact (injective_iff_map_eq_zero e).1 e.injective _ this
  · obtain ⟨y, hy⟩ := hP.2 fun j => pB j (e (iA j (z j)))
    refine ⟨e.symm y, funext fun j => iAinj j (e.injective ?_)⟩
    rw [he, AddEquiv.apply_symm_apply, show pB j y = pB j (e (iA j (z j))) from congrFun hy j, ← he, hA]
end IntegralDuality.CochainMapFunctoriality
namespace IntegralDuality.CochainMapFunctoriality
open CategoryTheory MonoidalCategory IntegralDuality.TensorShortExact
open scoped Classical
variable {k Γ S : Type} [CommRing k] [Group Γ] [MulAction Γ S]
def inj {J : Type} (N : J → Rep.{0} k Γ) (j : J) : N j ⟶ piRep N :=
  Rep.ofHom ⟨LinearMap.single k (fun j => N j) j, fun g => by
    ext v i
    by_cases h : i = j
    · subst h; simp [piRho]
    · simp [piRho, h]⟩
theorem inj_proj {J : Type} (N : J → Rep.{0} k Γ) (j : J) : inj N j ≫ piProj N j = 𝟙 _ := by
  ext v; simp [inj, piProj]
def funRepMap {N N' : Rep.{0} k Γ} (q : N ⟶ N') : ArithmeticGroupCohomology.funRep S N ⟶ ArithmeticGroupCohomology.funRep S N' :=
  Rep.ofHom ⟨LinearMap.pi fun s => q.hom.toLinearMap ∘ₗ LinearMap.proj s, fun g => by
    ext f s
    simp [ArithmeticGroupCohomology.funRho, Rep.hom_comm_apply]⟩
theorem funRepMap_apply {N N' : Rep.{0} k Γ} (q : N ⟶ N') (f : S → N) (s : S) : (funRepMap q).hom f s = q.hom (f s) := rfl
theorem funRepMap_comp {N N' N'' : Rep.{0} k Γ} (q : N ⟶ N') (q' : N' ⟶ N'') : funRepMap (S := S) (q ≫ q') = funRepMap q ≫ funRepMap q' := rfl
theorem funRepMap_id (N : Rep.{0} k Γ) : funRepMap (S := S) (𝟙 N) = 𝟙 _ := rfl
theorem funRepMap_pi {J : Type} (N : J → Rep.{0} k Γ) :
    Function.Bijective fun (f : ArithmeticGroupCohomology.funRep S (piRep N)) j => (funRepMap (piProj N j)).hom f :=
  ⟨fun _ _ h => funext fun s => funext fun j => congrFun (congrFun h j) s,
   fun z => ⟨fun s j => z j s, rfl⟩⟩
end IntegralDuality.CochainMapFunctoriality
namespace IntegralDuality.CochainMapFunctoriality
open CategoryTheory IntegralDuality.TensorShortExact
open scoped Classical
variable {k Γ S : Type} [CommRing k] [Group Γ] [MulAction Γ S]
def phi {P : Rep.{0} k Γ} (E : P ⟶ P) : S → S → Module.End k P := fun σ τ => if σ = τ then E.hom.toLinearMap else 0
theorem phi_ker {P : Rep.{0} k Γ} (E : P ⟶ P) : IntegralDuality.Top.IsKer P.ρ (phi (S := S) E) where
  inv γ σ τ := by
    by_cases h : σ = τ
    · subst h
      simp only [phi, if_true]
      ext v
      simp [Rep.hom_comm_apply]
    · simp [phi, h]
  row σ := (Set.finite_singleton σ).subset fun τ h => by
    by_cases e : σ = τ
    · exact e.symm
    · exact absurd (if_neg e) h
  col τ := (Set.finite_singleton τ).subset fun σ h => by
    by_cases e : σ = τ
    · exact e
    · exact absurd (if_neg e) h
theorem phi_bd {Y : Type} [MulAction Γ Y] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n) {P : Rep.{0} k Γ} (E : P ⟶ P) :
    X.Bd (phi (S := S) E) :=
  ⟨1, le_rfl, fun σ τ h ℓ x => by
    by_cases e : σ = τ
    · subst e; simp
    · exact absurd (if_neg e) h⟩
theorem phi_F {P : Rep.{0} k Γ} (E : P ⟶ P) : IntegralDuality.Top.IsFinsuppKernelMap (phi (S := S) E) (FinsuppRepMap E) := fun τ v σ => by
  change Finsupp.mapRange.linearMap E.hom.toLinearMap (Finsupp.single τ v) σ = _
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Finsupp.single_apply]
  by_cases h : σ = τ
  · subst h; simp [phi]
  · simp [phi, h, Ne.symm h]
theorem phi_G {P : Rep.{0} k Γ} (E : P ⟶ P) : IntegralDuality.Top.IsFunctionKernelMap (phi (S := S) E) (funRepMap E) := fun f σ => by
  rw [finsum_eq_single _ σ fun τ hτ => by simp [phi, Ne.symm hτ]]
  simp only [phi, if_true]
  exact funRepMap_apply E f σ
end IntegralDuality.CochainMapFunctoriality
namespace IntegralDuality.CochainMapFunctoriality
open CategoryTheory
variable {k Γ Y : Type} [CommRing k] [Group Γ] [MulAction Γ Y]
theorem cm_comp (hL : MapLaw) (𝒮 : InvariantDownwardFamily Γ Y) {M M' M'' : Rep.{0} k Γ} (u : M ⟶ M') (u' : M' ⟶ M'') (q : ℕ)
    (x : Hcs 𝒮 M q) : coefMap InvariantDownwardFamily.all 𝒮 (u ≫ u') q x = coefMap InvariantDownwardFamily.all 𝒮 u' q (coefMap InvariantDownwardFamily.all 𝒮 u q x) :=
  hL.2.1 Γ Γ (Γ × Y) (Γ × Y) k InvariantDownwardFamily.all.fr 𝒮.fr InvariantDownwardFamily.all.fr 𝒮.fr M M'
    (Mor.ofLe (fun _ h => h) fun _ _ h => h).fr u Γ (Γ × Y) InvariantDownwardFamily.all.fr 𝒮.fr M''
    (Mor.ofLe (fun _ h => h) fun _ _ h => h).fr u' (Mor.ofLe (fun _ h => h) fun _ _ h => h).fr (u ≫ u')
    (fun _ => rfl) (fun _ => rfl) q x
theorem cm_id (hL : MapLaw) (𝒮 : InvariantDownwardFamily Γ Y) (M : Rep.{0} k Γ) (q : ℕ) (x : Hcs 𝒮 M q) :
    coefMap InvariantDownwardFamily.all 𝒮 (𝟙 M) q x = x :=
  hL.1 Γ (Γ × Y) k InvariantDownwardFamily.all.fr 𝒮.fr M (Mor.ofLe (fun _ h => h) fun _ _ h => h).fr (𝟙 M) q x (fun _ => rfl) (fun _ => rfl)
end IntegralDuality.CochainMapFunctoriality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.CupPairingBilinearity
section cochains
open IntegralDuality.ConnectingMapExactness
variable {Γ Y S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] {p k : ℕ}
def PairsG {𝒮 : InvariantDownwardFamily Γ Y} {a b n : ℕ} (e : a + b = n) (M : Rep.{0} (ZMod (p ^ k)) Γ)
    (z : Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep M)) a) (y : Hcs 𝒮 (funRep S M) b)
    (x : Hcs 𝒮 (funRep S (trivialZModPowRep Γ p k)) n) : Prop :=
  ∃ (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr (funRep S (dualRep M)) a)
    (g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S M) b)
    (h : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (trivialZModPowRep Γ p k)) n), IsCls f z ∧ IsCls g y ∧ IsCls h x ∧
    ∀ u σ, h.1 u σ = tupleCupProduct (S := S) (fun (φ : Module.Dual (ZMod (p ^ k)) M.V) v => φ v) f.1 g.1
      (fun i => u (Fin.cast (by omega) i)) σ
theorem pairs_iff {𝒮 : InvariantDownwardFamily Γ Y} {n q : ℕ} (hq : q ≤ n) (M : Rep.{0} (ZMod (p ^ k)) Γ) z y x :
    Pairs (S := S) (𝒮 := 𝒮) hq M z y x ↔ PairsG (Nat.add_sub_cancel' hq) M z y x := Iff.rfl
theorem all_mem (A : Set (Γ × Y)) : (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr.mem A := trivial
section cup
variable {𝒮 : InvariantDownwardFamily Γ Y} (M : Rep.{0} (ZMod (p ^ k)) Γ)
abbrev dualEvaluation : (dualRep M).V →ₗ[ZMod (p ^ k)] M.V →ₗ[ZMod (p ^ k)] (trivialZModPowRep Γ p k).V := LinearMap.id
theorem dualEvaluation_equivariant (γ : Γ) (φ : (dualRep M).V) (v : M.V) :
    dualEvaluation M ((dualRep M).ρ γ φ) (M.ρ γ v) = (trivialZModPowRep Γ p k).ρ γ (dualEvaluation M φ v) := by
  show (M.ρ.dual γ φ) (M.ρ γ v) = φ v
  rw [Representation.dual_apply]
  show φ (M.ρ γ⁻¹ (M.ρ γ v)) = φ v
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
variable (hC : CupLaw)
def dualCupCochain {a b n : ℕ} (e : a + b = n) (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr (funRep S (dualRep M)) a)
    (g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S M) b) : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (trivialZModPowRep Γ p k)) n :=
  ⟨fun u σ => tupleCupProduct (S := S) (fun (φ : Module.Dual (ZMod (p ^ k)) M.V) v => φ v) f.1 g.1
      (fun i => u (Fin.cast (by omega) i)) σ, by
    subst e
    exact (hC Γ Y S (ZMod (p ^ k)) (dualRep M) M (trivialZModPowRep Γ p k) (dualEvaluation M) InvariantDownwardFamily.emp 𝒮 𝒮 a b (dualEvaluation_equivariant M)
      (Or.inr fun _ h => h) f g).1⟩
theorem dualCupCochain_val {a b n : ℕ} (e : a + b = n) f g u σ : (dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f g).1 u σ =
    tupleCupProduct (S := S) (fun (φ : Module.Dual (ZMod (p ^ k)) M.V) v => φ v) f.1 g.1 (fun i => u (Fin.cast (by omega) i)) σ := rfl
theorem dualCupCochain_add_left {a b n : ℕ} (e : a + b = n) f f' g :
    dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e (f + f') g = dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f g + dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f' g :=
  Subtype.ext (funext fun u => funext fun σ => LinearMap.add_apply _ _ _)
theorem dualCupCochain_smul_left {a b n : ℕ} (e : a + b = n) (t : ZMod (p ^ k)) f g :
    dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e (t • f) g = t • dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f g :=
  Subtype.ext (funext fun u => funext fun σ => LinearMap.smul_apply _ _ _)
theorem dualCupCochain_sub_left {a b n : ℕ} (e : a + b = n) f f' g :
    dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e (f - f') g = dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f g - dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f' g :=
  Subtype.ext (funext fun u => funext fun σ => LinearMap.sub_apply _ _ _)
theorem dualCupCochain_add_right {a b n : ℕ} (e : a + b = n) f g g' :
    dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f (g + g') = dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f g + dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f g' :=
  Subtype.ext (funext fun u => funext fun σ => map_add _ _ _)
theorem dualCupCochain_smul_right {a b n : ℕ} (e : a + b = n) (t : ZMod (p ^ k)) f g :
    dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f (t • g) = t • dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f g :=
  Subtype.ext (funext fun u => funext fun σ => map_smul _ _ _)
theorem dualCupCochain_sub_right {a b n : ℕ} (e : a + b = n) f g g' :
    dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f (g - g') = dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f g - dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f g' :=
  Subtype.ext (funext fun u => funext fun σ => map_sub _ _ _)
theorem dualCupCochain_zero_left {a b n : ℕ} (e : a + b = n) g : dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e 0 g = 0 := by
  simpa using dualCupCochain_smul_left M hC e 0 0 g
theorem dualCupCochain_zero_right {a b n : ℕ} (e : a + b = n) f : dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f 0 = 0 := by
  simpa using dualCupCochain_smul_right M hC e 0 f 0
theorem dualCupCochain_leibniz {a b : ℕ} f g :
    dCo _ _ _ (a + b) (dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC (rfl : a + b = a + b) f g) =
      dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC (show a + 1 + b = a + b + 1 by omega) (dCo _ _ _ a f) g +
        ((-1 : ZMod (p ^ k)) ^ a) • dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC (show a + (b + 1) = a + b + 1 by omega) f (dCo _ _ _ b g) := by
  refine Subtype.ext (funext fun u => funext fun σ => ?_)
  rw [dCo_val, if_pos (all_mem _)]
  exact (hC Γ Y S _ (dualRep M) M (trivialZModPowRep Γ p k) (dualEvaluation M) InvariantDownwardFamily.emp 𝒮 𝒮 a b (dualEvaluation_equivariant M) (Or.inr fun _ h => h) f g).2 u σ
end cup
end cochains
section classes
open IntegralDuality.ConnectingMapExactness IntegralDuality.CupPairingBilinearity
variable {Γ Y S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] {p k : ℕ} {𝒮 : InvariantDownwardFamily Γ Y}
  (M : Rep.{0} (ZMod (p ^ k)) Γ)
theorem cup_cyc (hC : CupLaw) {a b n : ℕ} (e : a + b = n) {f g} (hf : dCo _ _ _ a f = 0) (hg : dCo _ _ _ b g = 0) :
    dCo _ _ _ n (dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f g) = 0 := by
  subst e
  rw [dualCupCochain_leibniz, hf, hg, dualCupCochain_zero_left, dualCupCochain_zero_right, smul_zero, add_zero]
theorem cupC_coboundary_cocycle (hC : CupLaw) {a b n : ℕ} (e : a + b = n) {f g} (hf : f ∈ boundary₂ _ _ _ a) (hg : dCo _ _ _ b g = 0) :
    dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f g ∈ boundary₂ _ _ _ n := by
  cases a with
  | zero => rw [(mem_coboundaries_zero_iff f).1 hf, dualCupCochain_zero_left]; exact Submodule.zero_mem _
  | succ a =>
    obtain ⟨f0, rfl⟩ := (mem_bdy_succ_iff f).1 hf
    obtain rfl : n = a + b + 1 := by omega
    refine (mem_bdy_succ_iff _).2 ⟨dualCupCochain M hC rfl f0 g, ?_⟩
    rw [dualCupCochain_leibniz, hg, dualCupCochain_zero_right, smul_zero, add_zero]
theorem cupC_cocycle_coboundary (hC : CupLaw) {a b n : ℕ} (e : a + b = n) {f g} (hf : dCo _ _ _ a f = 0) (hg : g ∈ boundary₂ _ _ _ b) :
    dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f g ∈ boundary₂ _ _ _ n := by
  cases b with
  | zero => rw [(mem_coboundaries_zero_iff g).1 hg, dualCupCochain_zero_right]; exact Submodule.zero_mem _
  | succ b =>
    obtain ⟨g0, rfl⟩ := (mem_bdy_succ_iff g).1 hg
    obtain rfl : n = a + b + 1 := by omega
    have h := dualCupCochain_leibniz M hC (𝒮 := 𝒮) f g0
    rw [hf, dualCupCochain_zero_left, zero_add] at h
    have hs : ((-1 : ZMod (p ^ k)) ^ a) * (-1) ^ a = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have : dualCupCochain M hC e f (dCo _ _ _ b g0) =
        ((-1 : ZMod (p ^ k)) ^ a) • dCo _ _ _ (a + b) (dualCupCochain M hC rfl f g0) := by
      rw [h, smul_smul, hs, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ ((mem_bdy_succ_iff _).2 ⟨_, rfl⟩)
variable {M}
theorem cup_pairing_mk (hC : CupLaw) (hE : Elem) {a b n : ℕ} (e : a + b = n) {z y f g} (hf : IsCls f z) (hg : IsCls g y) :
    ∃ x, IsCls (dualCupCochain (Y := Y) (S := S) (𝒮 := 𝒮) M hC e f g) x ∧ PairsG e M z y x := by
  obtain ⟨x, hx⟩ := cyc_cls hE (cup_cyc M hC e (cls_cyc hE hf) (cls_cyc hE hg))
  exact ⟨x, hx, f, g, _, hf, hg, hx, fun u σ => rfl⟩
theorem exists_cup_pairing (hC : CupLaw) (hE : Elem) {a b n : ℕ} (e : a + b = n) z y : ∃ x, PairsG (Y := Y) (S := S) (𝒮 := 𝒮) e M z y x := by
  obtain ⟨f, hf⟩ := cls_rep hE z
  obtain ⟨g, hg⟩ := cls_rep hE y
  obtain ⟨x, -, hx⟩ := cup_pairing_mk hC hE e hf hg
  exact ⟨x, hx⟩
theorem cup_pairing_isClass (hC : CupLaw) (hE : Elem) {a b n : ℕ} {e : a + b = n} {z y x f g} (h : PairsG (Y := Y) (S := S) (𝒮 := 𝒮) e M z y x)
    (hf : IsCls f z) (hg : IsCls g y) : IsCls (dualCupCochain M hC e f g) x := by
  obtain ⟨f', g', h', hf', hg', hh', hv⟩ := h
  have e1 : h' = dualCupCochain M hC e f' g' := Subtype.ext (funext fun u => funext fun σ => hv u σ)
  subst e1
  obtain ⟨x', hx'⟩ := cyc_cls hE (cup_cyc M hC e (cls_cyc hE hf) (cls_cyc hE hg))
  have : x' = x := by
    refine (cls_eq hE hx' hh').2 ?_
    have hd : dualCupCochain M hC e f g - dualCupCochain M hC e f' g' = dualCupCochain M hC e (f - f') g + dualCupCochain M hC e f' (g - g') := by
      rw [dualCupCochain_sub_left, dualCupCochain_sub_right]; abel
    rw [hd]
    exact Submodule.add_mem _ (cupC_coboundary_cocycle M hC e ((cls_eq hE hf hf').1 rfl) (cls_cyc hE hg))
      (cupC_cocycle_coboundary M hC e (cls_cyc hE hf') ((cls_eq hE hg hg').1 rfl))
  rwa [← this]
theorem cup_pairing_unique (hC : CupLaw) (hE : Elem) {a b n : ℕ} {e : a + b = n} {z y x x'} (h : PairsG (Y := Y) (S := S) (𝒮 := 𝒮) e M z y x)
    (h' : PairsG e M z y x') : x = x' := by
  obtain ⟨f, g, h0, hf, hg, hh, hv⟩ := h
  have e1 : h0 = dualCupCochain M hC e f g := Subtype.ext (funext fun u => funext fun σ => hv u σ)
  subst e1
  exact cls_uniq hE hh (cup_pairing_isClass hC hE h' hf hg)
theorem cup_pairing_add_left (hC : CupLaw) (hE : Elem) {a b n : ℕ} {e : a + b = n} {z z' y x x'} (h : PairsG (Y := Y) (S := S) (𝒮 := 𝒮) e M z y x)
    (h' : PairsG e M z' y x') : PairsG e M (z + z') y (x + x') := by
  obtain ⟨f, hf⟩ := cls_rep hE z
  obtain ⟨f', hf'⟩ := cls_rep hE z'
  obtain ⟨g, hg⟩ := cls_rep hE y
  have := cls_add hE (cup_pairing_isClass hC hE h hf hg) (cup_pairing_isClass hC hE h' hf' hg)
  rw [← dualCupCochain_add_left] at this
  exact ⟨_, g, _, cls_add hE hf hf', hg, this, fun u σ => rfl⟩
theorem cup_pairing_smul_left (hC : CupLaw) (hE : Elem) {a b n : ℕ} {e : a + b = n} {z y x} (t : ZMod (p ^ k))
    (h : PairsG (Y := Y) (S := S) (𝒮 := 𝒮) e M z y x) : PairsG e M (t • z) y (t • x) := by
  obtain ⟨f, hf⟩ := cls_rep hE z
  obtain ⟨g, hg⟩ := cls_rep hE y
  have := cls_smul hE (cup_pairing_isClass hC hE h hf hg) t
  rw [← dualCupCochain_smul_left] at this
  exact ⟨_, g, _, cls_smul hE hf t, hg, this, fun u σ => rfl⟩
theorem cup_pairing_add_right (hC : CupLaw) (hE : Elem) {a b n : ℕ} {e : a + b = n} {z y y' x x'} (h : PairsG (Y := Y) (S := S) (𝒮 := 𝒮) e M z y x)
    (h' : PairsG e M z y' x') : PairsG e M z (y + y') (x + x') := by
  obtain ⟨f, hf⟩ := cls_rep hE z
  obtain ⟨g, hg⟩ := cls_rep hE y
  obtain ⟨g', hg'⟩ := cls_rep hE y'
  have := cls_add hE (cup_pairing_isClass hC hE h hf hg) (cup_pairing_isClass hC hE h' hf hg')
  rw [← dualCupCochain_add_right] at this
  exact ⟨f, _, _, hf, cls_add hE hg hg', this, fun u σ => rfl⟩
theorem cup_pairing_smul_right (hC : CupLaw) (hE : Elem) {a b n : ℕ} {e : a + b = n} {z y x} (t : ZMod (p ^ k))
    (h : PairsG (Y := Y) (S := S) (𝒮 := 𝒮) e M z y x) : PairsG e M z (t • y) (t • x) := by
  obtain ⟨f, hf⟩ := cls_rep hE z
  obtain ⟨g, hg⟩ := cls_rep hE y
  have := cls_smul hE (cup_pairing_isClass hC hE h hf hg) t
  rw [← dualCupCochain_smul_right] at this
  exact ⟨f, _, _, hf, cls_smul hE hg t, this, fun u σ => rfl⟩
end classes
end IntegralDuality.CupPairingBilinearity
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.InducedRepExactSequence
open IntegralDuality.ConnectingMapExactness IntegralDuality.CupPairingBilinearity
variable {Γ Λ : Type} [Group Γ] [CommRing Λ]
section ind
variable (A : Rep.{0} Λ Γ)
def indRho : Representation Λ Γ (Γ →₀ A.V) where
  toFun γ := Finsupp.lmapDomain A.V Λ (γ * ·)
  map_one' := by
    refine Finsupp.lhom_ext fun x a => ?_
    simp
  map_mul' a b := by
    refine Finsupp.lhom_ext fun x a' => ?_
    simp [mul_assoc]
theorem indRho_single (γ x : Γ) (a : A.V) : indRho A γ (Finsupp.single x a) = Finsupp.single (γ * x) a :=
  Finsupp.mapDomain_single
abbrev inducedFinsuppRep : Rep.{0} Λ Γ := Rep.of (indRho A)
def augL : (Γ →₀ A.V) →ₗ[Λ] A.V := Finsupp.lsum Λ fun x => A.ρ x
theorem induced_augmentation_single (x : Γ) (a : A.V) : augL A (Finsupp.single x a) = A.ρ x a := by
  simp [augL]
def inducedAugmentation : inducedFinsuppRep A ⟶ A := Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (augL A) fun γ v => by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single x a =>
    show augL A (indRho A γ (Finsupp.single x a)) = A.ρ γ (augL A (Finsupp.single x a))
    rw [indRho_single, induced_augmentation_single, induced_augmentation_single, map_mul, Module.End.mul_apply])
theorem inducedAugmentation_apply (v : Γ →₀ A.V) : (inducedAugmentation A).hom v = augL A v := rfl
theorem inducedAugmentation_surjective : Function.Surjective (inducedAugmentation A).hom := fun a =>
  ⟨Finsupp.single 1 a, by rw [inducedAugmentation_apply, induced_augmentation_single, map_one, Module.End.one_apply]⟩
abbrev seqA : ShortComplex (Rep.{0} Λ Γ) := IntegralDuality.FreeLiftKernelStep.sc (inducedAugmentation A)
theorem augmentation_sequence_shortExact : (seqA A).ShortExact := IntegralDuality.FreeLiftKernelStep.sc_shortExact _ (inducedAugmentation_surjective A)
def retr : (Γ →₀ A.V) →ₗ[Λ] IntegralDuality.FreeLiftKernelStep.kerS (inducedAugmentation A) :=
  LinearMap.codRestrict _ (LinearMap.id - Finsupp.lsingle 1 ∘ₗ augL A) fun v => by
    show augL A (v - Finsupp.single 1 (augL A v)) = 0
    rw [map_sub, induced_augmentation_single, map_one, Module.End.one_apply, sub_self]
theorem retr_val (v : Γ →₀ A.V) : (retr A v).1 = v - Finsupp.single 1 (augL A v) := rfl
end ind
section dual
def dualMap {M N : Rep.{0} Λ Γ} (u : M ⟶ N) : dualRep N ⟶ dualRep M :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (Module.Dual.transpose (R := Λ) u.hom.toLinearMap)
    fun γ φ => by
      refine LinearMap.ext fun v => ?_
      simp only [Module.Dual.transpose_apply, LinearMap.comp_apply, Representation.dual_apply]
      show φ (N.ρ γ⁻¹ (u.hom v)) = φ (u.hom (M.ρ γ⁻¹ v))
      rw [Rep.hom_comm_apply])
theorem dualMap_apply {M N : Rep.{0} Λ Γ} (u : M ⟶ N) (φ : Module.Dual Λ N.V) (v : M.V) :
    (dualMap u).hom φ v = φ (u.hom v) := rfl
variable (A : Rep.{0} Λ Γ)
def dualAugmentationSequence : ShortComplex (Rep.{0} Λ Γ) :=
  ShortComplex.mk (dualMap (seqA A).g) (dualMap (seqA A).f) (by
    ext φ v
    show (φ : Module.Dual Λ A.V) ((inducedAugmentation A).hom v.1) = 0
    rw [show (inducedAugmentation A).hom v.1 = 0 from v.2]
    exact map_zero (φ : Module.Dual Λ A.V))
theorem dualAugmentationSequence_shortExact : (dualAugmentationSequence A).ShortExact := by
  refine IntegralDuality.TensorShortExact.shortExact_of _ (fun φ ψ h => LinearMap.ext fun a => ?_) (fun φ => ?_) (fun φ hφ => ?_)
  · obtain ⟨b, rfl⟩ := inducedAugmentation_surjective A a
    exact LinearMap.congr_fun h b
  · let φ' : Module.Dual Λ (IntegralDuality.FreeLiftKernelStep.kerS (inducedAugmentation A)) := φ
    refine ⟨(φ' ∘ₗ retr A : Module.Dual Λ (Γ →₀ A.V)), ?_⟩
    apply LinearMap.ext
    intro v
    show φ' (retr A v.1) = φ' v
    congr 1
    refine Subtype.ext ?_
    rw [retr_val, show augL A v.1 = 0 from v.2, Finsupp.single_zero, sub_zero]
  · let φ' : Module.Dual Λ (Γ →₀ A.V) := φ
    refine ⟨(φ' ∘ₗ Finsupp.lsingle 1 : Module.Dual Λ A.V), ?_⟩
    apply LinearMap.ext
    intro (b : Γ →₀ A.V)
    show φ' (Finsupp.single 1 ((inducedAugmentation A).hom b)) = φ' b
    have h0 : φ' (retr A b).1 = 0 := LinearMap.congr_fun hφ (retr A b)
    rw [retr_val, map_sub, sub_eq_zero] at h0
    exact h0.symm
end dual
section fn
variable (S : Type) [MulAction Γ S]
def fnMap {M N : Rep.{0} Λ Γ} (u : M ⟶ N) : funRep S M ⟶ funRep S N :=
  Rep.ofHom ⟨u.hom.toLinearMap.compLeft S, fun γ => LinearMap.ext fun F => by
    funext x
    exact Rep.hom_comm_apply u γ (F _)⟩
theorem fnMap_apply {M N : Rep.{0} Λ Γ} (u : M ⟶ N) (F : S → M.V) (σ : S) : (fnMap S u).hom F σ = u.hom (F σ) := rfl
def funShortComplex₂ (X : ShortComplex (Rep.{0} Λ Γ)) : ShortComplex (Rep.{0} Λ Γ) :=
  ShortComplex.mk (fnMap S X.f) (fnMap S X.g) (by
    ext F σ
    show X.g.hom (X.f.hom (F σ)) = 0
    exact congrArg (fun u : X.X₁ ⟶ X.X₃ => u.hom (F σ)) X.zero)
theorem funShortComplex_shortExact {X : ShortComplex (Rep.{0} Λ Γ)} (hX : X.ShortExact) : (funShortComplex₂ S X).ShortExact := by
  obtain ⟨hi, hs, hm⟩ := IntegralDuality.CoefficientLongExactSequenceProof.rep_ex hX
  refine IntegralDuality.TensorShortExact.shortExact_of _ (fun F G h => funext fun σ => hi (congrFun h σ)) (fun F => ?_) (fun F hF => ?_)
  · choose G hG using fun σ => hs (F σ)
    exact ⟨G, funext hG⟩
  · choose G hG using fun σ => (hm (F σ)).1 (congrFun hF σ)
    exact ⟨G, funext hG⟩
end fn
end IntegralDuality.InducedRepExactSequence
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.DualSequenceLeibnizRule
section inj
variable (N : ℕ) [NeZero N]
def intToRatAddCircle : ℤ →+ AddCircle (1 : ℚ) := zmultiplesHom _ ((1 / N : ℚ) : AddCircle (1 : ℚ))
theorem intToRatAddCircle_apply (m : ℤ) : intToRatAddCircle N m = ((m / N : ℚ) : AddCircle (1 : ℚ)) := by
  rw [intToRatAddCircle, zmultiplesHom_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one_div]
def zmodToRatAddCircle : ZMod N →+ AddCircle (1 : ℚ) := ZMod.lift N ⟨intToRatAddCircle N, by
  rw [intToRatAddCircle_apply]
  have : ((N : ℤ) : ℚ) / N = 1 := by
    rw [Int.cast_natCast]; exact div_self (Nat.cast_ne_zero.2 (NeZero.ne N))
  rw [this, AddCircle.coe_period]⟩
theorem zmodToRatAddCircle_intCast (m : ℤ) : zmodToRatAddCircle N m = ((m / N : ℚ) : AddCircle (1 : ℚ)) := by
  rw [zmodToRatAddCircle, ZMod.lift_coe]; exact intToRatAddCircle_apply N m
theorem zmodToRatAddCircle_injective : Function.Injective (zmodToRatAddCircle N) := by
  refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
  have hN : (0 : ℚ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have e1 : m = ((m.val : ℤ) : ZMod N) := by simp
  rw [e1, zmodToRatAddCircle_intCast, AddCircle.coe_eq_zero_iff] at hm
  obtain ⟨n, hn⟩ := hm
  rw [zsmul_eq_mul, mul_one, eq_div_iff hN.ne'] at hn
  have h2 : n * (N : ℤ) = (m.val : ℤ) := by exact_mod_cast hn
  have h3 : m.val < N := ZMod.val_lt m
  have h4 : (0 : ℤ) < N := by exact_mod_cast hN
  have h5 : n = 0 := by
    rcases lt_trichotomy n 0 with h | h | h
    · nlinarith
    · exact h
    · have : (1 : ℤ) ≤ n := h
      have : (m.val : ℤ) < N := by exact_mod_cast h3
      nlinarith
  rw [h5, zero_mul] at h2
  rw [e1, ← h2]; simp
theorem exists_zmodToRatAddCircle_eq_of_nsmul_eq_zero (c : AddCircle (1 : ℚ)) (hc : N • c = 0) : ∃ m, zmodToRatAddCircle N m = c := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hN : (0 : ℚ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have : ((N • r : ℚ) : AddCircle (1 : ℚ)) = 0 := by rw [AddCircle.coe_nsmul]; exact hc
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 this
  refine ⟨n, ?_⟩
  rw [zmodToRatAddCircle_intCast]
  congr 1
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hn
  rw [hn]; field_simp
variable {N}
theorem extend {M M' : Type} [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup M'] [Module (ZMod N) M']
    (i : M →ₗ[ZMod N] M') (hi : Function.Injective i) (φ : M →ₗ[ZMod N] ZMod N) :
    ∃ ψ : M' →ₗ[ZMod N] ZMod N, ∀ v, ψ (i v) = φ v := by
  obtain ⟨χ, hχ⟩ := CharacterModule.dual_surjective_of_injective i hi ((zmodToRatAddCircle N).comp φ.toAddMonoidHom)
  have htor : ∀ v, N • χ v = 0 := fun v => by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_self, zero_smul, map_zero]
  choose f hf using fun v => exists_zmodToRatAddCircle_eq_of_nsmul_eq_zero N (χ v) (htor v)
  let ψ : M' →+ ZMod N :=
    { toFun := f
      map_zero' := zmodToRatAddCircle_injective N (by rw [hf, map_zero, map_zero])
      map_add' := fun v w => zmodToRatAddCircle_injective N (by rw [map_add, hf, hf, hf, map_add]) }
  refine ⟨ψ.toZModLinearMap N, fun v => zmodToRatAddCircle_injective N ?_⟩
  show zmodToRatAddCircle N (f (i v)) = zmodToRatAddCircle N (φ v)
  rw [hf]
  exact DFunLike.congr_fun hχ v
end inj
section leibniz
open IntegralDuality.ConnectingMapExactness IntegralDuality.CoefficientLongExactSequenceProof IntegralDuality.CupPairingBilinearity IntegralDuality.InducedRepExactSequence
variable {Γ Y S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] {p k : ℕ} {𝒮 : InvariantDownwardFamily Γ Y}
theorem pull_val {Λ : Type} [CommRing Λ] {M N : Rep.{0} Λ Γ} (u : M ⟶ N) {ℬ : InvariantDownwardFamily Γ Y} {m : ℕ}
    (F : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr (funRep S M) m) (y σ) :
    ((mco InvariantDownwardFamily.all ℬ).pull (fnMap S u) m F).1 y σ = u.hom (F.1 y σ) := by
  rw [pull_co, if_pos (all_mem _)]; rfl
theorem cup_pairing_naturality (hC : CupLaw) (hE : Elem) {M N : Rep.{0} (ZMod (p ^ k)) Γ} (u : M ⟶ N) {a b n : ℕ} (e : a + b = n)
    (w : Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep N)) a) (y : Hcs 𝒮 (funRep S M) b) x
    (h : PairsG e N w ((mco InvariantDownwardFamily.all 𝒮).map (fnMap S u) b y) x) :
    PairsG e M ((mco InvariantDownwardFamily.all InvariantDownwardFamily.emp).map (fnMap S (dualMap u)) a w) y x := by
  obtain ⟨c, hc⟩ := cls_rep hE w
  obtain ⟨m, hm⟩ := cls_rep hE y
  have h1 := cup_pairing_isClass hC hE h hc (cls_pull hE _ _ hm)
  refine ⟨_, m, _, cls_pull hE _ _ hc, hm, h1, fun u σ => ?_⟩
  simp only [dualCupCochain_val, tupleCupProduct, pull_val]
  rfl
theorem dualCupCochain_eq_of_map (hC : CupLaw) {P Q : Rep.{0} (ZMod (p ^ k)) Γ} (u : P ⟶ Q) {a b n : ℕ} (e : a + b = n)
    (fP : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr (funRep S (dualRep P)) a) (gP : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S P) b)
    (fQ : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr (funRep S (dualRep Q)) a) (gQ : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S Q) b)
    (h1 : ∀ y σ, fP.1 y σ = (dualMap u).hom (fQ.1 y σ)) (h2 : ∀ y σ, gQ.1 y σ = u.hom (gP.1 y σ)) :
    dualCupCochain P hC e fP gP = dualCupCochain Q hC e fQ gQ :=
  Subtype.ext (funext fun y => funext fun σ => by
    rw [dualCupCochain_val, dualCupCochain_val]
    unfold tupleCupProduct
    rw [h1, h2]
    rfl)
variable (S 𝒮) in
theorem shortExact_augmentation (A : Rep.{0} (ZMod (p ^ k)) Γ) : IsCochainShortExact (M₁ := (funShortComplex₂ S (seqA A)).X₁) (mco InvariantDownwardFamily.all 𝒮) (funShortComplex₂ S (seqA A)).f
    (mco InvariantDownwardFamily.all 𝒮) (funShortComplex₂ S (seqA A)).g := cochainShortExact_of_shortExact (funShortComplex_shortExact S (augmentation_sequence_shortExact A))
variable (S Y) in
theorem shortExact_dual (A : Rep.{0} (ZMod (p ^ k)) Γ) : IsCochainShortExact (M₁ := (funShortComplex₂ S (dualAugmentationSequence A)).X₁) (mco (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) InvariantDownwardFamily.emp)
    (funShortComplex₂ S (dualAugmentationSequence A)).f (mco InvariantDownwardFamily.all InvariantDownwardFamily.emp) (funShortComplex₂ S (dualAugmentationSequence A)).g := cochainShortExact_of_shortExact (funShortComplex_shortExact S (dualAugmentationSequence_shortExact A))
theorem leib (hC : CupLaw) (hE : Elem) (A : Rep.{0} (ZMod (p ^ k)) Γ) {a b n : ℕ} (e1 : a + 1 + b = n)
    (e2 : a + (b + 1) = n) (w : Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep (seqA A).X₁)) a)
    (y : Hcs 𝒮 (funRep S A) b) x x' (h1 : PairsG e1 A (dlt hE (shortExact_dual Y S A) a w) y x)
    (h2 : PairsG e2 (seqA A).X₁ w (dlt hE (shortExact_augmentation S 𝒮 A) b y) x') : x + ((-1 : ZMod (p ^ k)) ^ a) • x' = 0 := by
  obtain ⟨c, hc⟩ := cls_rep hE w
  obtain ⟨g, hg⟩ := cls_rep hE y
  obtain ⟨ct, kk, hct, hkk⟩ := lift_ex (shortExact_dual Y S A) (cls_cyc hE hc)
  obtain ⟨gt, m, hgt, hm⟩ := lift_ex (shortExact_augmentation S 𝒮 A) (cls_cyc hE hg)
  have hx := cup_pairing_isClass hC hE h1 (isClass_connecting hE (shortExact_dual Y S A) hc hct hkk) hg
  have hx' := cup_pairing_isClass hC hE h2 hc (isClass_connecting hE (shortExact_augmentation S 𝒮 A) hg hgt hm)
  obtain rfl : n = a + b + 1 := by omega
  have hs := cls_add hE hx (cls_smul hE hx' ((-1 : ZMod (p ^ k)) ^ a))
  have hL := dualCupCochain_leibniz (inducedFinsuppRep A) hC (𝒮 := 𝒮) ct gt
  have q1 : ∀ u σ, g.1 u σ = (inducedAugmentation A).hom (gt.1 u σ) := fun u σ => by
    rw [← hgt, pull_co, if_pos (all_mem _)]; rfl
  have q2 : ∀ u σ, (dCo _ _ _ a ct).1 u σ = (dualMap (inducedAugmentation A)).hom (kk.1 u σ) := fun u σ => by
    rw [← hkk, pull_co, if_pos (all_mem _)]; rfl
  have q3 : ∀ u σ, c.1 u σ = (dualMap (seqA A).f).hom (ct.1 u σ) := fun u σ => by
    rw [← hct, pull_co, if_pos (all_mem _)]; rfl
  have q4 : ∀ u σ, (dCo _ _ _ b gt).1 u σ = (seqA A).f.hom (m.1 u σ) := fun u σ => by
    rw [← hm, pull_co, if_pos (all_mem _)]; rfl
  have r1 : dualCupCochain A hC e1 kk g = dualCupCochain (inducedFinsuppRep A) hC (show a + 1 + b = a + b + 1 by omega) (dCo _ _ _ a ct) gt :=
    (dualCupCochain_eq_of_map hC (inducedAugmentation A) e1 (dCo _ _ _ a ct) gt kk g q2 q1).symm
  have r2 : dualCupCochain (seqA A).X₁ hC e2 c m = dualCupCochain (inducedFinsuppRep A) hC (show a + (b + 1) = a + b + 1 by omega) ct (dCo _ _ _ b gt) :=
    dualCupCochain_eq_of_map hC (seqA A).f e2 c m ct (dCo _ _ _ b gt) q3 q4
  rw [r1, r2, ← hL] at hs
  exact (cls_zero_iff hE hs).2 ((mem_bdy_succ_iff _).2 ⟨_, rfl⟩)
end leibniz
end IntegralDuality.DualSequenceLeibnizRule
end
end
