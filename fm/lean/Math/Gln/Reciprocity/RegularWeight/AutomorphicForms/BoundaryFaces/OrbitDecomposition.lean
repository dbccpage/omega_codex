import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.CochainShapiro
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.PairMorphismsTransfer
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.DimensionShiftingFiltration
section
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (coefficientCohomology)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
def componentConjugateStabiliser {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (e : 𝒢 →* 𝒢) (K : Subgroup 𝒢) (x : 𝒢) : Subgroup Γ :=
  K.comap ((MulAut.conj x⁻¹).toMonoidHom.comp (e.comp ι))
def PlaceProjectionOrbitDecomposition : Prop := ∀ (Λ T T' Γ 𝒢 N : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [CommRing T'] [Algebra Λ T'] [Group Γ]
  [Group 𝒢] [AddCommGroup N] [Module Λ N] (ι : Γ →* 𝒢) (K K' : Subgroup 𝒢) (e : 𝒢 →* 𝒢) (a : (Level.triv Λ K).Act T)
  (a' : (Level.triv Λ K').Act T') (ρ : Representation Λ Γ N) (R : Set 𝒢) (t : T) (t' : T') (z : MonoidAlgebra Λ 𝒢) (j : ℕ),
  (∀ g, e (e g) = e g) → (∀ g h, e h = 1 → e g * h = h * e g) → (∀ k ∈ K, e k ∈ K) → (∀ g, g ∈ K' ↔ (e g)⁻¹ * g ∈ K) →
  (∀ g ∈ z.coeff.support, e g = 1) → a.op t - z ∈ (Level.triv Λ K).ideal → a'.op t' - z ∈ (Level.triv Λ K').ideal →
  (∀ x ∈ R, e x = x) → (∀ g, ∃ γ, ∃ x ∈ R, x⁻¹ * e (ι γ * g) ∈ K) →
  (∀ x ∈ R, ∀ y : coefficientCohomology a' (ρ.comp (componentConjugateStabiliser ι e K x).subtype) (ι.comp (componentConjugateStabiliser ι e K x).subtype) j, t' • y = 0) →
  ∀ y : coefficientCohomology a ρ ι j, t • y = 0
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientRepresentation coefficientModule)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.AwayFromPlacesComponent
section grp
variable {𝒢 : Type} [Group 𝒢] (e : 𝒢 →* 𝒢) (he : ∀ g, e (e g) = e g) (hc : ∀ g h, e h = 1 → e g * h = h * e g)

include he hc in
def away : 𝒢 →* 𝒢 where
  toFun g := (e g)⁻¹ * g
  map_one' := by simp
  map_mul' a b := by
    have hu : e ((e a)⁻¹ * a) = 1 := by simp [he]
    have h2 := hc b⁻¹ _ hu
    rw [map_inv] at h2
    show (e (a * b))⁻¹ * (a * b) = (e a)⁻¹ * a * ((e b)⁻¹ * b)
    rw [map_mul]
    calc (e a * e b)⁻¹ * (a * b) = ((e b)⁻¹ * ((e a)⁻¹ * a)) * b := by group
      _ = _ := by rw [h2]; group

theorem away_apply (g : 𝒢) : away e he hc g = (e g)⁻¹ * g := rfl

theorem e_away (g : 𝒢) : e (away e he hc g) = 1 := by simp [away_apply, he]

theorem away_e (g : 𝒢) : away e he hc (e g) = 1 := by simp [away_apply, he]

theorem ext_parts {a b : 𝒢} (h1 : e a = e b) (h2 : away e he hc a = away e he hc b) : a = b := by
  rw [away_apply, away_apply, h1] at h2
  exact mul_left_cancel h2

include he hc in
theorem cmA (x g k : 𝒢) : x * (e (g * k))⁻¹ * (g * k) = (x * (e g)⁻¹ * g) * ((e k)⁻¹ * k) := by
  apply ext_parts e he hc
  · simp only [map_mul, map_inv, he]; group
  · simp only [map_mul, map_inv, away_e]; group

include he hc in
theorem cmB (x c h : 𝒢) (hx : e x = x) :
    c⁻¹ * (x * (e h)⁻¹ * h) = (x * (e (c⁻¹ * h))⁻¹ * (c⁻¹ * h)) * (x⁻¹ * (e c)⁻¹ * x) := by
  have hax : away e he hc x = 1 := by rw [← hx, away_e]
  apply ext_parts e he hc
  · simp only [map_mul, map_inv, he, hx]; group
  · simp only [map_mul, map_inv, away_e, hax]; group

end grp
end WeightedShifting.AwayFromPlacesComponent
end
end
section
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientRepresentation coefficientModule)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.OrbitProjectionEquivariance
open WeightedShifting.AwayFromPlacesComponent
variable {Λ T T' Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [CommRing T'] [Algebra Λ T'] [Group Γ]
  [Group 𝒢] [AddCommGroup N] [Module Λ N] {K K' : Subgroup 𝒢}
  {a : (Level.triv Λ K).Act T} {a' : (Level.triv Λ K').Act T'}

theorem fK (f : Fn a N) (g m : 𝒢) (hm : m ∈ K) : f.val (g * m) = f.val g := by
  have := f.2 ⟨m, hm⟩ g
  exact this.trans (one_smul _ _)

theorem transl_sum (x : MonoidAlgebra Λ 𝒢) (F : 𝒢 → N) (g : 𝒢) :
    transl N x F g = ∑ h ∈ x.coeff.support, x.coeff h • F (g * h) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
  simp [Finsupp.sum, map_sum, ArithmeticGroupCohomology.transl_single]

theorem mem_stab (ι : Γ →* 𝒢) (e : 𝒢 →* 𝒢) (x : 𝒢) (γ : Γ) :
    γ ∈ componentConjugateStabiliser ι e K x ↔ x⁻¹ * e (ι γ) * x ∈ K := by
  simp [componentConjugateStabiliser]

variable (e : 𝒢 →* 𝒢) (he : ∀ g, e (e g) = e g) (hc : ∀ g h, e h = 1 → e g * h = h * e g)
  (hK' : ∀ g, g ∈ K' ↔ (e g)⁻¹ * g ∈ K)

include he hc hK' in
def pmap (x : 𝒢) (f : Fn a N) : Fn a' N := ⟨fun h => f.val (x * (e h)⁻¹ * h), fun k g => by
  show f.val _ = _ • f.val _
  rw [show ((Level.triv Λ K').χ k).val = 1 from rfl, one_smul, cmA e he hc x g k, fK f _ _ ((hK' k).1 k.2)]⟩

theorem pmap_val (x : 𝒢) (f : Fn a N) (h : 𝒢) :
    (pmap (a' := a') e he hc hK' x f).val h = f.val (x * (e h)⁻¹ * h) := rfl

theorem pmap_add (x : 𝒢) (f f' : Fn a N) :
    pmap (a' := a') e he hc hK' x (f + f') = pmap e he hc hK' x f + pmap e he hc hK' x f' := rfl

theorem pmap_zero (x : 𝒢) : pmap (a := a) (a' := a') (N := N) e he hc hK' x 0 = 0 := rfl

theorem pmap_rho (ι : Γ →* 𝒢) (ρ : Representation Λ Γ N) (x : 𝒢) (hx : e x = x) (γ : Γ)
    (hγ : γ ∈ componentConjugateStabiliser ι e K x) (f : Fn a N) :
    pmap (a' := a') e he hc hK' x (coefficientRepresentation a ρ ι γ f) = coefficientRepresentation a' ρ ι γ (pmap e he hc hK' x f) := by
  refine ArithmeticGroupCohomology.Fn.ext fun h => ?_
  show ρ γ (f.val _) = ρ γ (f.val _)
  congr 1
  have hm : x⁻¹ * (e (ι γ))⁻¹ * x ∈ K := by
    have := K.inv_mem ((mem_stab ι e x γ).1 hγ)
    simpa [mul_assoc] using this
  rw [cmB e he hc x (ι γ) h hx, fK f _ _ hm]

theorem pmap_smul (x : 𝒢) (t : T) (t' : T') (z : MonoidAlgebra Λ 𝒢) (hz : ∀ g ∈ z.coeff.support, e g = 1)
    (ht : a.op t - z ∈ (Level.triv Λ K).ideal) (ht' : a'.op t' - z ∈ (Level.triv Λ K').ideal) (f : Fn a N) :
    pmap (a' := a') e he hc hK' x (t • f) = t' • pmap e he hc hK' x f := by
  refine ArithmeticGroupCohomology.Fn.ext fun h => ?_
  have h1 := ArithmeticGroupCohomology.Level.Act.congr (f := f.val) N ht f.2
  have h2 := ArithmeticGroupCohomology.Level.Act.congr (f := (pmap (a' := a') e he hc hK' x f).val) N ht' (pmap e he hc hK' x f).2
  rw [pmap_val, ArithmeticGroupCohomology.Fn.smul_val, ArithmeticGroupCohomology.Fn.smul_val, h1, h2, transl_sum, transl_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  show _ = _ • f.val _
  rw [map_mul, hz g hg, mul_one, mul_assoc]

end WeightedShifting.OrbitProjectionEquivariance
end
end
section
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientRepresentation coefficientModule)
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.OrbitRelationRepresentatives
open WeightedShifting.AwayFromPlacesComponent WeightedShifting.OrbitProjectionEquivariance
variable {Λ T T' Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [CommRing T'] [Algebra Λ T'] [Group Γ]
  [Group 𝒢] [AddCommGroup N] [Module Λ N] {K K' : Subgroup 𝒢}
  {a : (Level.triv Λ K).Act T} {a' : (Level.triv Λ K').Act T'}

def orbRel (ι : Γ →* 𝒢) (e : 𝒢 →* 𝒢) (K : Subgroup 𝒢) : Setoid 𝒢 where
  r g g' := ∃ γ, (e g')⁻¹ * e (ι γ) * e g ∈ K
  iseqv := ⟨fun g => ⟨1, by simp [K.one_mem]⟩,
    fun ⟨γ, h⟩ => ⟨γ⁻¹, by have := K.inv_mem h; simpa [mul_assoc] using this⟩,
    fun ⟨γ, h⟩ ⟨γ', h'⟩ => ⟨γ' * γ, by have := K.mul_mem h' h; simpa [mul_assoc] using this⟩⟩

abbrev cl (ι : Γ →* 𝒢) (e : 𝒢 →* 𝒢) (K : Subgroup 𝒢) (g : 𝒢) : Quotient (orbRel ι e K) := Quotient.mk _ g

structure Hyp (ι : Γ →* 𝒢) (e : 𝒢 →* 𝒢) (K K' : Subgroup 𝒢) (R : Set 𝒢) : Prop where
  he : ∀ g, e (e g) = e g
  hc : ∀ g h, e h = 1 → e g * h = h * e g
  hK : ∀ k ∈ K, e k ∈ K
  hK' : ∀ g, g ∈ K' ↔ (e g)⁻¹ * g ∈ K
  hRx : ∀ x ∈ R, e x = x
  hR : ∀ g, ∃ γ, ∃ x ∈ R, x⁻¹ * e (ι γ * g) ∈ K

variable {ι : Γ →* 𝒢} {e : 𝒢 →* 𝒢} {R : Set 𝒢} (H : Hyp ι e K K' R)
include H

theorem rep_ex (c : Quotient (orbRel ι e K)) : ∃ x ∈ R, cl ι e K x = c := by
  induction c using Quotient.inductionOn with
  | h g =>
    obtain ⟨γ, x, hx, h⟩ := H.hR g
    refine ⟨x, hx, (Quotient.sound (show (orbRel ι e K) g x from ⟨γ, ?_⟩)).symm⟩
    rw [H.hRx x hx]
    simpa [mul_assoc] using h

def rep (c : Quotient (orbRel ι e K)) : 𝒢 := (rep_ex H c).choose

theorem rep_mk (c : Quotient (orbRel ι e K)) : cl ι e K (rep H c) = c := (rep_ex H c).choose_spec.2

theorem rep_e (c : Quotient (orbRel ι e K)) : e (rep H c) = rep H c := H.hRx _ (rep_ex H c).choose_spec.1

theorem key (g : 𝒢) : ∃ γ, (rep H (cl ι e K g))⁻¹ * e (ι γ * g) ∈ K := by
  obtain ⟨γ, h⟩ := Quotient.exact (rep_mk H (cl ι e K g)).symm
  refine ⟨γ, ?_⟩
  rw [rep_e H] at h
  simpa [mul_assoc] using h

end WeightedShifting.OrbitRelationRepresentatives
end
end
section
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientRepresentation coefficientModule)
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.OrbitLinearEquiv
open WeightedShifting.AwayFromPlacesComponent WeightedShifting.OrbitProjectionEquivariance WeightedShifting.OrbitRelationRepresentatives
variable {Λ T T' Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [CommRing T'] [Algebra Λ T'] [Group Γ]
  [Group 𝒢] [AddCommGroup N] [Module Λ N] {K K' : Subgroup 𝒢}
  {a : (Level.triv Λ K).Act T} {a' : (Level.triv Λ K').Act T'}
  {ι : Γ →* 𝒢} {e : 𝒢 →* 𝒢} {R : Set 𝒢} (H : Hyp ι e K K' R) (ρ : Representation Λ Γ N)

theorem rho_cancel (γ : Γ) (v : N) : ρ γ⁻¹ (ρ γ v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem rho_cancel' (γ : Γ) (v : N) : ρ γ (ρ γ⁻¹ v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

abbrev orbitStabiliser (c : Quotient (orbRel ι e K)) : Subgroup Γ := componentConjugateStabiliser ι e K (rep H c)

abbrev coR (a' : (Level.triv Λ K').Act T') (c : Quotient (orbRel ι e K)) : Rep T' Γ :=
  Rep.coind (orbitStabiliser H c).subtype (coefficientModule a' (ρ.comp (orbitStabiliser H c).subtype) (ι.comp (orbitStabiliser H c).subtype))

def lmap (c : Quotient (orbRel ι e K)) : (coefficientModule a ρ ι).V →+ (coR H ρ a' c).V where
  toFun f := ⟨fun γ => pmap (a' := a') e H.he H.hc H.hK' (rep H c) (coefficientRepresentation a ρ ι γ f), fun p γ => by
    show pmap (a' := a') e H.he H.hc H.hK' (rep H c) (coefficientRepresentation a ρ ι (p.1 * γ) f) = _
    rw [map_mul, Module.End.mul_apply, pmap_rho e H.he H.hc H.hK' ι ρ _ (rep_e H c) _ p.2]
    rfl⟩
  map_zero' := Subtype.ext (funext fun γ =>
    show pmap (a' := a') e H.he H.hc H.hK' (rep H c) (coefficientRepresentation a ρ ι γ 0) = 0 by rw [map_zero]; rfl)
  map_add' f f' := Subtype.ext (funext fun γ =>
    show pmap (a' := a') e H.he H.hc H.hK' (rep H c) (coefficientRepresentation a ρ ι γ (f + f')) =
      pmap e H.he H.hc H.hK' (rep H c) (coefficientRepresentation a ρ ι γ f) + pmap e H.he H.hc H.hK' (rep H c) (coefficientRepresentation a ρ ι γ f')
    by rw [map_add]; rfl)

theorem lmap_val (c : Quotient (orbRel ι e K)) (f : Fn a N) (γ : Γ) :
    (lmap (a := a) (a' := a') H ρ c f).1 γ = pmap (a' := a') e H.he H.hc H.hK' (rep H c) (coefficientRepresentation a ρ ι γ f) := rfl

theorem lmap_equiv (c : Quotient (orbRel ι e K)) (g : Γ) (f : Fn a N) :
    lmap (a := a) (a' := a') H ρ c ((coefficientModule a ρ ι).ρ g f) = (coR H ρ a' c).ρ g (lmap (a := a) H ρ c f) :=
  Subtype.ext (funext fun γ =>
    show pmap (a' := a') e H.he H.hc H.hK' (rep H c) (coefficientRepresentation a ρ ι γ (coefficientRepresentation a ρ ι g f)) =
      pmap e H.he H.hc H.hK' (rep H c) (coefficientRepresentation a ρ ι (γ * g) f) by rw [map_mul]; rfl)

theorem lmap_smul (c : Quotient (orbRel ι e K)) (t : T) (t' : T') (z : MonoidAlgebra Λ 𝒢)
    (hz : ∀ g ∈ z.coeff.support, e g = 1)
    (ht : a.op t - z ∈ (Level.triv Λ K).ideal) (ht' : a'.op t' - z ∈ (Level.triv Λ K').ideal) (f : Fn a N) :
    lmap (a := a) (a' := a') H ρ c (t • f) = t' • lmap (a := a) H ρ c f :=
  Subtype.ext (funext fun γ =>
    show pmap (a' := a') e H.he H.hc H.hK' (rep H c) (coefficientRepresentation a ρ ι γ (t • f)) =
      t' • pmap e H.he H.hc H.hK' (rep H c) (coefficientRepresentation a ρ ι γ f) by
    rw [map_smul]; exact pmap_smul e H.he H.hc H.hK' _ t t' z hz ht ht' _)

end WeightedShifting.OrbitLinearEquiv
end
end
section
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientRepresentation coefficientModule)
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.OrbitValueRecovery
open WeightedShifting.AwayFromPlacesComponent WeightedShifting.OrbitProjectionEquivariance WeightedShifting.OrbitRelationRepresentatives WeightedShifting.OrbitLinearEquiv
variable {Λ T T' Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [CommRing T'] [Algebra Λ T'] [Group Γ]
  [Group 𝒢] [AddCommGroup N] [Module Λ N] {K K' : Subgroup 𝒢}
  {a : (Level.triv Λ K).Act T} {a' : (Level.triv Λ K').Act T'}
  {ι : Γ →* 𝒢} {e : 𝒢 →* 𝒢} {R : Set 𝒢} (H : Hyp ι e K K' R) (ρ : Representation Λ Γ N)

include H in
theorem cmC (x c g : 𝒢) (hx : e x = x) : c⁻¹ * (x * (e (c * g))⁻¹ * (c * g)) = g * ((e (c * g))⁻¹ * x) := by
  have hax : away e H.he H.hc x = 1 := by rw [← hx, away_e]
  apply ext_parts e H.he H.hc
  · simp only [map_mul, map_inv, H.he, hx]; group
  · simp only [map_mul, map_inv, away_e, hax]; group

theorem recov (x : 𝒢) (hx : e x = x) (γ : Γ) (g : 𝒢) (hγ : x⁻¹ * e (ι γ * g) ∈ K) (f : Fn a N) :
    (pmap (a' := a') e H.he H.hc H.hK' x (coefficientRepresentation a ρ ι γ f)).val (ι γ * g) = ρ γ (f.val g) := by
  show ρ γ (f.val _) = _
  have hm : (e (ι γ * g))⁻¹ * x ∈ K := by simpa using K.inv_mem hγ
  rw [cmC H x (ι γ) g hx, fK f _ _ hm]

theorem lmap_inj (f f' : Fn a N) (h : ∀ c, lmap (a := a) (a' := a') H ρ c f = lmap (a := a) (a' := a') H ρ c f') : f = f' := by
  refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
  obtain ⟨γ, hγ⟩ := key H g
  have h1 : (pmap (a' := a') e H.he H.hc H.hK' (rep H (cl ι e K g)) (coefficientRepresentation a ρ ι γ f)).val (ι γ * g) =
      (pmap (a' := a') e H.he H.hc H.hK' (rep H (cl ι e K g)) (coefficientRepresentation a ρ ι γ f')).val (ι γ * g) :=
    congrArg (fun F : (coR H ρ a' (cl ι e K g)).V => ArithmeticGroupCohomology.Fn.val (a := a') (F.1 γ) (ι γ * g)) (h (cl ι e K g))
  rw [recov H ρ _ (rep_e H _) γ g hγ, recov H ρ _ (rep_e H _) γ g hγ] at h1
  simpa [rho_cancel] using congrArg (ρ γ⁻¹) h1

def fv (b : ∀ c, (coR H ρ a' c).V) (c : Quotient (orbRel ι e K)) (g : 𝒢) (γ : Γ) : N :=
  ρ γ⁻¹ (ArithmeticGroupCohomology.Fn.val (a := a') ((b c).1 γ) (ι γ * g))

theorem fv_eq_of_mem (b : ∀ c, (coR H ρ a' c).V) (c : Quotient (orbRel ι e K)) (g : 𝒢) (γ γ' : Γ)
    (h : (rep H c)⁻¹ * e (ι γ * g) ∈ K) (h' : (rep H c)⁻¹ * e (ι γ' * g) ∈ K) : fv H ρ b c g γ = fv H ρ b c g γ' := by
  have hp : γ * γ'⁻¹ ∈ orbitStabiliser H c := by
    rw [mem_stab]
    have := K.mul_mem h (K.inv_mem h')
    simpa [mul_assoc] using this
  have h2 : (b c).1 (γ * γ'⁻¹ * γ') = coefficientRepresentation a' ρ ι (γ * γ'⁻¹) ((b c).1 γ') := (b c).2 ⟨_, hp⟩ γ'
  have e1 : γ * γ'⁻¹ * γ' = γ := by group
  rw [e1] at h2
  unfold fv
  rw [h2]
  show ρ γ⁻¹ (ρ (γ * γ'⁻¹) (ArithmeticGroupCohomology.Fn.val (a := a') ((b c).1 γ') ((ι (γ * γ'⁻¹))⁻¹ * (ι γ * g)))) = _
  rw [← Module.End.mul_apply, ← map_mul]
  have e2 : γ⁻¹ * (γ * γ'⁻¹) = γ'⁻¹ := by group
  have e3 : (ι (γ * γ'⁻¹))⁻¹ * (ι γ * g) = ι γ' * g := by rw [map_mul, map_inv]; group
  rw [e2, e3]

end WeightedShifting.OrbitValueRecovery
end
end
section
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientRepresentation coefficientModule)
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.OrbitPreimageSection
open WeightedShifting.AwayFromPlacesComponent WeightedShifting.OrbitProjectionEquivariance WeightedShifting.OrbitRelationRepresentatives WeightedShifting.OrbitLinearEquiv WeightedShifting.OrbitValueRecovery
variable {Λ T T' Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [CommRing T'] [Algebra Λ T'] [Group Γ]
  [Group 𝒢] [AddCommGroup N] [Module Λ N] {K K' : Subgroup 𝒢}
  {a : (Level.triv Λ K).Act T} {a' : (Level.triv Λ K').Act T'}
  {ι : Γ →* 𝒢} {e : 𝒢 →* 𝒢} {R : Set 𝒢} (H : Hyp ι e K K' R) (ρ : Representation Λ Γ N)
  (b : ∀ c, (coR H ρ a' c).V)

def preimageFun (g : 𝒢) : N := fv H ρ b (cl ι e K g) g (key H g).choose

theorem preimageFun_eq (g : 𝒢) (γ : Γ) (hγ : (rep H (cl ι e K g))⁻¹ * e (ι γ * g) ∈ K) :
    preimageFun H ρ b g = fv H ρ b (cl ι e K g) g γ :=
  fv_eq_of_mem H ρ b _ g _ γ (key H g).choose_spec hγ

theorem preimageFun_k (g k : 𝒢) (hk : k ∈ K) : preimageFun H ρ b (g * k) = preimageFun H ρ b g := by
  have hcl : cl ι e K (g * k) = cl ι e K g := Quotient.sound ⟨1, by simpa using H.hK k hk⟩
  obtain ⟨γ, hγ⟩ := key H g
  have h1 : (rep H (cl ι e K (g * k)))⁻¹ * e (ι γ * (g * k)) ∈ K := by
    rw [hcl]
    simpa [mul_assoc] using K.mul_mem hγ (H.hK k hk)
  rw [preimageFun_eq H ρ b (g * k) γ h1, preimageFun_eq H ρ b g γ hγ, hcl]
  unfold fv
  congr 1
  rw [← mul_assoc]
  refine fK (a := a') _ _ _ ((H.hK' k).2 ?_)
  exact K.mul_mem (K.inv_mem (H.hK k hk)) hk

def preimageSection : Fn a N := ⟨preimageFun H ρ b, fun k g => by
  show preimageFun H ρ b (g * k) = ((Level.triv Λ K).χ k).val • preimageFun H ρ b g
  rw [show ((Level.triv Λ K).χ k).val = 1 from rfl, one_smul]
  exact preimageFun_k H ρ b g k.1 k.2⟩

theorem lmap_fsec_eq (c : Quotient (orbRel ι e K)) : lmap (a := a) (a' := a') H ρ c (preimageSection (a := a) H ρ b) = b c := by
  refine Subtype.ext (funext fun γ => ArithmeticGroupCohomology.Fn.ext (a := a') fun h => ?_)
  show ρ γ (preimageFun H ρ b ((ι γ)⁻¹ * (rep H c * (e h)⁻¹ * h))) = ArithmeticGroupCohomology.Fn.val (a := a') ((b c).1 γ) h
  have hx := rep_e H c
  have hax : away e H.he H.hc (rep H c) = 1 := by rw [← hx, away_e]
  have hg1 : (rep H c)⁻¹ * e (ι γ * ((ι γ)⁻¹ * (rep H c * (e h)⁻¹ * h))) = 1 := by
    rw [mul_inv_cancel_left]; simp [map_mul, H.he, hx]
  have hcl : cl ι e K ((ι γ)⁻¹ * (rep H c * (e h)⁻¹ * h)) = c := by
    refine (Quotient.sound (show (orbRel ι e K) _ (rep H c) from ⟨γ, ?_⟩)).trans (rep_mk H c)
    rw [hx, mul_assoc, ← map_mul, hg1]; exact K.one_mem
  have h2 : (rep H (cl ι e K ((ι γ)⁻¹ * (rep H c * (e h)⁻¹ * h))))⁻¹ *
      e (ι γ * ((ι γ)⁻¹ * (rep H c * (e h)⁻¹ * h))) ∈ K := by rw [hcl, hg1]; exact K.one_mem
  rw [preimageFun_eq H ρ b _ γ h2, hcl]
  unfold fv
  rw [rho_cancel', mul_inv_cancel_left]
  have hm : h⁻¹ * (rep H c * (e h)⁻¹ * h) ∈ K' := by
    refine (H.hK' _).2 ?_
    rw [← away_apply e H.he H.hc]
    simp only [map_mul, map_inv, away_e, hax]
    simp [K.one_mem]
  rw [show rep H c * (e h)⁻¹ * h = h * (h⁻¹ * (rep H c * (e h)⁻¹ * h)) by group]
  exact fK (a := a') _ _ _ hm

end WeightedShifting.OrbitPreimageSection
end
end
section
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientRepresentation coefficientModule)
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.CoinducedOrbitKilling
open WeightedShifting.AwayFromPlacesComponent WeightedShifting.OrbitProjectionEquivariance WeightedShifting.OrbitRelationRepresentatives WeightedShifting.OrbitLinearEquiv WeightedShifting.OrbitValueRecovery WeightedShifting.OrbitPreimageSection WeightedShifting.CoboundaryGluing WeightedShifting.CohomologyBijectivityCriteria ArithmeticGroupCohomology.HochschildSerrePairMaps

theorem coind_kill {T' Γ : Type} [CommRing T'] [Group Γ] (P : Subgroup Γ) (M : Rep T' P) (t' : T') (j : ℕ)
    (h : ∀ y : groupCohomology M j, t' • y = 0) (w : groupCohomology (Rep.coind P.subtype M) j) : t' • w = 0 := by
  apply (groupCohomology.coindIso M j).toLinearEquiv.injective
  rw [map_smul, h, map_zero]

theorem holds : PlaceProjectionOrbitDecomposition := by
  intro Λ T T' Γ 𝒢 N _ _ _ _ _ _ _ _ _ ι K K' e a a' ρ R t t' z j he hc hK hK' hz ht ht' hRx hR hkill
  have H : Hyp ι e K K' R := ⟨he, hc, hK, hK', hRx, hR⟩
  have hco : ∀ c (w : groupCohomology (coR H ρ a' c) j), t' • w = 0 := fun c w =>
    coind_kill _ _ t' j (hkill _ (rep_ex H c).choose_spec.1) w
  intro y
  cases j with
  | zero =>
    apply cohomologyZeroIncl_injective (coefficientModule a ρ ι)
    rw [map_smul, map_zero]
    have hv : ∀ g, (coefficientModule a ρ ι).ρ g (cohomologyZeroIncl _ y) = cohomologyZeroIncl _ y := rho_cohomologyZeroIncl _ y
    apply lmap_inj (a := a) (a' := a') H ρ
    intro c
    rw [lmap_smul H ρ c t t' z hz ht ht', map_zero]
    obtain ⟨w, hw⟩ := exists_cohomologyZeroIncl_eq_of_invariant (coR H ρ a' c) (lmap (a := a) (a' := a') H ρ c (cohomologyZeroIncl _ y)) (fun g => by rw [← lmap_equiv, hv])
    rw [← hw, ← map_smul, hco c w, map_zero]
  | succ n =>
    induction y using groupCohomology_induction_on with
    | h z' =>
      rw [← map_smul]
      apply WeightedShifting.CohomologyBijectivityCriteria.pi_zero
      rw [map_smul]
      refine cob_glue (ac (coefficientModule a ρ ι).ρ) (fun c => ac (coR H ρ a' c).ρ) (fun c => lmap (a := a) (a' := a') H ρ c)
        (fun c g x => lmap_equiv H ρ c g x) (fun x x' h => lmap_inj H ρ x x' h)
        (fun b => ⟨preimageSection (a := a) H ρ b, fun c => lmap_fsec_eq H ρ b c⟩) (n + 1) _ fun c => ?_
      have hZc : dA (ac (coR H ρ a' c).ρ) (n + 1)
          (fun ν => lmap (a := a) (a' := a') H ρ c ((iCocycles _ (n + 1) z' : (Fin (n + 1) → Γ) → Fn a N) ν)) = 0 :=
        dA_comp_eq_zero (MonoidHom.id Γ) (ac (coefficientModule a ρ ι).ρ) (ac (coR H ρ a' c).ρ) (lmap H ρ c) (fun g x => lmap_equiv H ρ c g x)
          (n + 1) _ (WeightedShifting.CohomologyBijectivityCriteria.d_iCocycles_eq_zero _ (n + 1) z')
      have hw := WeightedShifting.CohomologyBijectivityCriteria.cob_pi _ n (t' • cocyclesMk (A := coR H ρ a' c) _ ((WeightedShifting.CohomologyBijectivityCriteria.d_eq _ _ _).trans hZc))
        (by rw [map_smul]; exact hco c _)
      rw [map_smul, iCocycles_mk] at hw
      convert hw using 2
      exact lmap_smul H ρ c t t' z hz ht ht' _

end WeightedShifting.CoinducedOrbitKilling
end
end
section
namespace WeightedShifting

theorem placeProjectionOrbitDecomposition_holds : PlaceProjectionOrbitDecomposition := CoinducedOrbitKilling.holds

end WeightedShifting
end
section
open MvPolynomial
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SupportCongruenceAdditivity
variable {Λ 𝒢 : Type} [CommRing Λ] [Group 𝒢]
def IsSupportedOnKer (e : 𝒢 →* 𝒢) (z : MonoidAlgebra Λ 𝒢) : Prop := ∀ g ∈ z.coeff.support, e g = 1
theorem isSupportedOnKer_add {e : 𝒢 →* 𝒢} {x y : MonoidAlgebra Λ 𝒢} (hx : IsSupportedOnKer e x) (hy : IsSupportedOnKer e y) : IsSupportedOnKer e (x + y) := by
  intro g hg
  rw [MonoidAlgebra.coeff_add] at hg
  rcases Finset.mem_union.1 (Finsupp.support_add hg) with h | h
  · exact hx g h
  · exact hy g h
theorem isSupportedOnKer_mul {e : 𝒢 →* 𝒢} {x y : MonoidAlgebra Λ 𝒢} (hx : IsSupportedOnKer e x) (hy : IsSupportedOnKer e y) : IsSupportedOnKer e (x * y) := by
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset x y hg)
  rw [map_mul, hx a ha, hy b hb, one_mul]
theorem isSupportedOnKer_algebraMap (e : 𝒢 →* 𝒢) (c : Λ) : IsSupportedOnKer e (algebraMap Λ (MonoidAlgebra Λ 𝒢) c) := by
  intro g hg
  have : algebraMap Λ (MonoidAlgebra Λ 𝒢) c = c • (1 : MonoidAlgebra Λ 𝒢) := Algebra.algebraMap_eq_smul_one c
  rw [this] at hg
  have h1 := MonoidAlgebra.support_coeff_one_subset (k := Λ) (G := 𝒢)
  have h2 : g ∈ (1 : MonoidAlgebra Λ 𝒢).coeff.support := by
    have := Finsupp.support_smul (b := c) (g := (1 : MonoidAlgebra Λ 𝒢).coeff)
    exact this (by simpa using hg)
  have h3 := h1 h2
  rw [Finset.mem_one] at h3
  rw [h3, map_one]
variable {T : Type} [CommRing T] [Algebra Λ T]
theorem cong_mul {L : ArithmeticGroupCohomology.Level Λ 𝒢} (a : L.Act T) {s t : T} {zs zt : MonoidAlgebra Λ 𝒢} (hs : a.op s - zs ∈ L.ideal)
    (ht : a.op t - zt ∈ L.ideal) : a.op (s * t) - zs * zt ∈ L.ideal := by
  have e1 : a.op (s * t) - zs * zt = (a.op (s * t) - a.op s * a.op t) + (a.op s - zs) * a.op t + zs * (a.op t - zt) := by
    noncomm_ring
  rw [e1]
  refine add_mem (add_mem (a.mul s t) (a.mem t _ hs)) (L.ideal.mul_mem_left _ ht)
theorem cong_add {L : ArithmeticGroupCohomology.Level Λ 𝒢} (a : L.Act T) {s t : T} {zs zt : MonoidAlgebra Λ 𝒢} (hs : a.op s - zs ∈ L.ideal)
    (ht : a.op t - zt ∈ L.ideal) : a.op (s + t) - (zs + zt) ∈ L.ideal := by
  have e1 : a.op (s + t) - (zs + zt) = (a.op (s + t) - (a.op s + a.op t)) + (a.op s - zs) + (a.op t - zt) := by abel
  rw [e1]
  exact add_mem (add_mem (a.add s t) hs) ht
theorem zOf {σ τ : Type} {K K' : Subgroup 𝒢} (e : 𝒢 →* 𝒢) (a : (ArithmeticGroupCohomology.Level.triv Λ K).Act (MvPolynomial τ Λ))
    (a' : (ArithmeticGroupCohomology.Level.triv Λ K').Act (MvPolynomial σ Λ)) (f : σ → τ) (zx : σ → MonoidAlgebra Λ 𝒢)
    (hz : ∀ x, IsSupportedOnKer e (zx x)) (ha : ∀ x, a.op (X (f x)) - zx x ∈ (ArithmeticGroupCohomology.Level.triv Λ K).ideal)
    (ha' : ∀ x, a'.op (X x) - zx x ∈ (ArithmeticGroupCohomology.Level.triv Λ K').ideal) (t : MvPolynomial σ Λ) :
    ∃ z, IsSupportedOnKer e z ∧ a.op (rename f t) - z ∈ (ArithmeticGroupCohomology.Level.triv Λ K).ideal ∧ a'.op t - z ∈ (ArithmeticGroupCohomology.Level.triv Λ K').ideal := by
  induction t using MvPolynomial.induction_on with
  | C c =>
    refine ⟨algebraMap Λ _ c, isSupportedOnKer_algebraMap e c, ?_, a'.alg c⟩
    rw [rename_C]
    exact a.alg c
  | add p q hp hq =>
    obtain ⟨zp, hp1, hp2, hp3⟩ := hp
    obtain ⟨zq, hq1, hq2, hq3⟩ := hq
    refine ⟨zp + zq, isSupportedOnKer_add hp1 hq1, ?_, cong_add a' hp3 hq3⟩
    rw [map_add]
    exact cong_add a hp2 hq2
  | mul_X p n hp =>
    obtain ⟨zp, hp1, hp2, hp3⟩ := hp
    refine ⟨zp * zx n, isSupportedOnKer_mul hp1 (hz n), ?_, cong_mul a' hp3 (ha' n)⟩
    rw [map_mul, rename_X]
    exact cong_mul a hp2 (ha n)
end SupportCongruenceAdditivity
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace KillingIdealPowerDescent
theorem kills_pow_succ_of_kills_subgroup {Λ T 𝒢 Γ₁ H N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group 𝒢] [Group Γ₁] [Group H] [AddCommGroup N]
    [Module Λ N] {Lv : ArithmeticGroupCohomology.Level Λ 𝒢} (a : Lv.Act T) (ρ : Representation Λ Γ₁ N) (ι : Γ₁ →* 𝒢) (ρ' : Representation Λ H N)
    (ι' : H →* 𝒢) (N₁ : Subgroup Γ₁) (hN : N₁.Normal) (eN : N₁ ≃* H) (hι : ∀ g : N₁, ι' (eN g) = ι g.1)
    (hρ : ∀ g : N₁, ρ' (eN g) = ρ g.1) (I : Ideal T) (j : ℕ) (hk : ∀ i ≤ j, Kills I (AutomorphicCohomology.coefficientCohomology a ρ' ι' i)) :
    Kills (I ^ (j + 1)) (AutomorphicCohomology.coefficientCohomology a ρ ι j) := by
  refine nilI_holds T Γ₁ N₁ _ I j fun c hc t ht x => ?_
  let e := groupCohomology.mapIso (B := Rep.res N₁.subtype (AutomorphicCohomology.coefficientModule a ρ ι)) (A := AutomorphicCohomology.coefficientModule a ρ' ι') eN
    (LinearEquiv.refl T _) (fun g => LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext (a := a) (N := N) fun y => by
      show ρ g.1 (f.val ((ι g.1)⁻¹ * y)) = ρ' (eN g) (f.val ((ι' (eN g))⁻¹ * y))
      rw [hι, hρ]) c
  have h1 : t • e.toLinearEquiv x = 0 := hk c hc t ht (e.toLinearEquiv x)
  have h2 := congrArg e.toLinearEquiv.symm h1
  rwa [map_smul, LinearEquiv.symm_apply_apply, map_zero] at h2
end KillingIdealPowerDescent
end WeightedShifting
end
end
