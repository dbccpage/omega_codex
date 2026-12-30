import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LatticeRestriction
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.RightCosetRepresentatives
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (IsCob IsCoc)
open ArithmeticGroupCohomology.CocyclesAsFunctions (d_int cm cob_of_pi pi_of_cob map_pi d_hom_iCocycles_eq_zero)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.EquivariantCocycleFamilies
variable {T Λ G X : Type} [CommRing T] [CommRing Λ] [Group G]

theorem d_comp (M : Rep.{0} T G) (N : Rep.{0} Λ G) (E : M.V →+ N.V) (hE : ∀ g v, E (M.ρ g v) = N.ρ g (E v))
    (n : ℕ) (c : (Fin n → G) → M.V) :
    (inhomogeneousCochains.d N n).hom (fun σ => E (c σ)) = fun σ => E ((inhomogeneousCochains.d M n).hom c σ) := by
  funext σ
  rw [d_int, d_int, map_add, map_sum, hE]
  simp only [map_zsmul]

section fam
variable {M : Rep.{0} T G} {N : X → Rep.{0} Λ G} (E : ∀ x, M.V →+ (N x).V)
  (hE : ∀ x g v, E x (M.ρ g v) = (N x).ρ g (E x v)) (hi : ∀ v, (∀ x, E x v = 0) → v = 0)
  (hs : ∀ w : ∀ x, (N x).V, ∃ v, ∀ x, E x v = w x)
include hE hi in
theorem isCoc_iff_forall_component (n : ℕ) (c : (Fin n → G) → M.V) : IsCoc M n c ↔ ∀ x, IsCoc (N x) n (fun σ => E x (c σ)) := by
  unfold IsCoc
  constructor
  · intro h x
    rw [d_comp _ _ _ (hE x), h]
    funext σ
    exact map_zero _
  · intro h
    refine funext fun σ => hi _ fun x => ?_
    have := congrFun (h x) σ
    rw [d_comp _ _ _ (hE x)] at this
    exact this
include hE hi hs in
theorem cob_iff (n : ℕ) (c : (Fin n → G) → M.V) : IsCob M n c ↔ ∀ x, IsCob (N x) n (fun σ => E x (c σ)) := by
  cases n with
  | zero =>
    show c = 0 ↔ ∀ x, (fun σ => E x (c σ)) = 0
    constructor
    · rintro rfl x
      funext σ
      exact map_zero _
    · intro h
      exact funext fun σ => hi _ fun x => congrFun (h x) σ
  | succ n =>
    show (∃ g, (inhomogeneousCochains.d M n).hom g = c) ↔
      ∀ x, ∃ g, (inhomogeneousCochains.d (N x) n).hom g = fun σ => E x (c σ)
    constructor
    · rintro ⟨w, rfl⟩ x
      exact ⟨fun σ => E x (w σ), d_comp _ _ _ (hE x) n w⟩
    · intro h
      choose u hu using h
      choose v hv using fun σ => hs fun x => u x σ
      refine ⟨v, funext fun σ => ?_⟩
      have key : ∀ x, E x ((inhomogeneousCochains.d M n).hom v σ - c σ) = 0 := fun x => by
        rw [map_sub, ← congrFun (d_comp _ _ _ (hE x) n v) σ]
        have hv' : (fun σ => E x (v σ)) = u x := funext fun σ => hv σ x
        rw [hv', hu x]
        exact sub_self _
      exact sub_eq_zero.1 (hi _ key)
end fam

section bij
theorem pi_surj (A : Rep.{0} Λ G) (n : ℕ) : Function.Surjective (π A n).hom := fun x =>
  groupCohomology_induction_on x fun z => ⟨z, rfl⟩
variable {A B : Rep.{0} Λ G} (φ : A ⟶ B) (n : ℕ)
theorem pi_map' (z : cocycles A n) :
    (map (MonoidHom.id G) φ n).hom ((π A n).hom z) = (π B n).hom (cocyclesMap (MonoidHom.id G) φ n z) :=
  congr($(π_map (MonoidHom.id G) φ n).hom z)
theorem exists_cocycle_lift_of_surjective (h : Function.Surjective (map (MonoidHom.id G) φ n).hom)
    (c : (Fin n → G) → B.V) (hc : IsCoc B n c) :
    ∃ c', IsCoc A n c' ∧ IsCob B n (c - cm (MonoidHom.id G) φ n c') := by
  obtain ⟨y, hy⟩ := h ((π B n).hom (cocyclesMk c hc))
  obtain ⟨z, rfl⟩ := pi_surj A n y
  refine ⟨iCocycles A n z, d_hom_iCocycles_eq_zero A n z, ?_⟩
  have h1 : (π B n).hom (cocyclesMk c hc - cocyclesMap (MonoidHom.id G) φ n z) = 0 := by
    rw [map_sub, ← pi_map', hy, sub_self]
  have h2 := cob_of_pi B n _ h1
  rw [map_sub, map_pi, iCocycles_mk c hc] at h2
  exact h2
theorem map_bijective_of_cocycles (hI : ∀ c, IsCoc A n c → IsCob B n (cm (MonoidHom.id G) φ n c) → IsCob A n c)
    (hS : ∀ c, IsCoc B n c → ∃ c', IsCoc A n c' ∧ IsCob B n (c - cm (MonoidHom.id G) φ n c')) :
    Function.Bijective (map (MonoidHom.id G) φ n).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z, rfl⟩ := pi_surj A n y
    rw [pi_map'] at hy
    have h2 := cob_of_pi B n _ hy
    rw [map_pi] at h2
    exact pi_of_cob A n z (hI _ (d_hom_iCocycles_eq_zero A n z) h2)
  · intro y
    obtain ⟨z, rfl⟩ := pi_surj B n y
    obtain ⟨c', hc', hb⟩ := hS _ (d_hom_iCocycles_eq_zero B n z)
    refine ⟨(π A n).hom (cocyclesMk c' hc'), ?_⟩
    rw [pi_map', eq_comm, ← sub_eq_zero, ← map_sub]
    refine pi_of_cob B n _ ?_
    rw [map_sub, map_pi, iCocycles_mk c' hc']
    exact hb
end bij
end IntegralDuality.EquivariantCocycleFamilies

open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (IsCob IsCoc)
open ArithmeticGroupCohomology.CocyclesAsFunctions (cm)
open IntegralDuality.EquivariantCocycleFamilies IntegralDuality.CoinducedInclusionBijective
namespace IntegralDuality.CoinducedComponentBijection
variable {T Λ Nn X : Type} [CommRing T] [CommRing Λ] [Group Nn]
  {M₁ M₀ : Rep.{0} T Nn} {f : M₁ ⟶ M₀} {Λ₀ Λ₁ : X → Subgroup Nn} {hle : ∀ x, Λ₀ x ≤ Λ₁ x} {a : ∀ x, Rep.{0} Λ (Λ₁ x)}
  {E₁ : M₁.V →+ ∀ x, Nn → (a x).V} {E₀ : M₀.V →+ ∀ x, Nn → (a x).V} (hD : Classicality.FunctionDecompositionStatements.CoDec f Λ₀ Λ₁ hle a E₁ E₀)

def coindComponentOne (x : X) : M₁.V →+ (coindR (Λ₁ x).subtype (a x)).V where
  toFun v := ⟨fun g => E₁ v x g, (hD.rng₁ _).1 ⟨v, rfl⟩ x⟩
  map_zero' := Subtype.ext (funext fun g => by simp)
  map_add' v w := Subtype.ext (funext fun g => by
    show E₁ (v + w) x g = E₁ v x g + E₁ w x g
    rw [map_add]; rfl)
def coindComponentZero (x : X) : M₀.V →+ (coindR ((Λ₁ x).subtype.comp (Subgroup.inclusion (hle x))) (Rep.res (Subgroup.inclusion (hle x)) (a x))).V where
  toFun v := ⟨fun g => E₀ v x g, (hD.rng₀ _).1 ⟨v, rfl⟩ x⟩
  map_zero' := Subtype.ext (funext fun g => by simp)
  map_add' v w := Subtype.ext (funext fun g => by
    show E₀ (v + w) x g = E₀ v x g + E₀ w x g
    rw [map_add]; rfl)

theorem coindComponentOne_eqv (x : X) (γ : Nn) (v : M₁.V) : coindComponentOne hD x (M₁.ρ γ v) = (coindR (Λ₁ x).subtype (a x)).ρ γ (coindComponentOne hD x v) :=
  Subtype.ext (funext fun g => hD.act₁ γ v x g)
theorem coindComponentZero_eqv (x : X) (γ : Nn) (v : M₀.V) :
    coindComponentZero hD x (M₀.ρ γ v) = (coindR ((Λ₁ x).subtype.comp (Subgroup.inclusion (hle x))) (Rep.res (Subgroup.inclusion (hle x)) (a x))).ρ γ (coindComponentZero hD x v) :=
  Subtype.ext (funext fun g => hD.act₀ γ v x g)
theorem coindComponentOne_inj (v : M₁.V) (h : ∀ x, coindComponentOne hD x v = 0) : v = 0 :=
  hD.inj₁ (by rw [map_zero]; exact funext fun x => funext fun g => congrArg (fun φ => φ.1 g) (h x))
theorem coindComponentZero_inj (v : M₀.V) (h : ∀ x, coindComponentZero hD x v = 0) : v = 0 :=
  hD.inj₀ (by rw [map_zero]; exact funext fun x => funext fun g => congrArg (fun φ => φ.1 g) (h x))
theorem coindComponentOne_surj (w : ∀ x, (coindR (Λ₁ x).subtype (a x)).V) : ∃ v, ∀ x, coindComponentOne hD x v = w x := by
  obtain ⟨v, hv⟩ := (hD.rng₁ fun x => (w x).1).2 fun x c g => (w x).2 c g
  exact ⟨v, fun x => Subtype.ext (congrFun hv x)⟩
theorem coindComponentZero_surj (w : ∀ x, (coindR ((Λ₁ x).subtype.comp (Subgroup.inclusion (hle x))) (Rep.res (Subgroup.inclusion (hle x)) (a x))).V) :
    ∃ v, ∀ x, coindComponentZero hD x v = w x := by
  obtain ⟨v, hv⟩ := (hD.rng₀ fun x => (w x).1).2 fun x c g => (w x).2 c g
  exact ⟨v, fun x => Subtype.ext (congrFun hv x)⟩
theorem component_cmp (x : X) (v : M₁.V) : coindComponentZero hD x (f.hom v) = (incl (Λ₁ x).subtype (a x) (Subgroup.inclusion (hle x))).hom (coindComponentOne hD x v) :=
  Subtype.ext (funext fun g => congrFun (congrFun (hD.cmp v) x) g)

include hD in
theorem bij_of_comp (j : ℕ) (hb : ∀ x, Function.Bijective (map (A := coindR (Λ₁ x).subtype (a x))
      (B := coindR ((Λ₁ x).subtype.comp (Subgroup.inclusion (hle x))) (Rep.res (Subgroup.inclusion (hle x)) (a x))) (MonoidHom.id Nn) (incl (Λ₁ x).subtype (a x) (Subgroup.inclusion (hle x))) j).hom) :
    Function.Bijective (map (MonoidHom.id Nn) f j).hom := by
  have cc₁ := isCoc_iff_forall_component (coindComponentOne hD) (coindComponentOne_eqv hD) (coindComponentOne_inj hD)
  have cc₀ := isCoc_iff_forall_component (coindComponentZero hD) (coindComponentZero_eqv hD) (coindComponentZero_inj hD)
  have cb₁ := cob_iff (coindComponentOne hD) (coindComponentOne_eqv hD) (coindComponentOne_inj hD) (coindComponentOne_surj hD)
  have cb₀ := cob_iff (coindComponentZero hD) (coindComponentZero_eqv hD) (coindComponentZero_inj hD) (coindComponentZero_surj hD)
  apply map_bijective_of_cocycles f j
  · intro c hc hb'
    rw [cc₁] at hc
    rw [cb₀] at hb'
    rw [cb₁]
    intro x
    have e1 : (fun σ => coindComponentZero hD x (cm (MonoidHom.id Nn) f j c σ)) = cm (A := coindR (Λ₁ x).subtype (a x))
        (B := coindR ((Λ₁ x).subtype.comp (Subgroup.inclusion (hle x))) (Rep.res (Subgroup.inclusion (hle x)) (a x))) (MonoidHom.id Nn)
        (incl (Λ₁ x).subtype (a x) (Subgroup.inclusion (hle x))) j (fun σ => coindComponentOne hD x (c σ)) := funext fun σ => component_cmp hD x _
    have h2 := hb' x
    rw [e1] at h2
    exact ArithmeticGroupCohomology.CocyclesAsFunctions.cob_of_inj _ _ j (hb x).1 (hc x) h2
  · intro c hc
    rw [cc₀] at hc
    choose c' hc' hb' using fun x => exists_cocycle_lift_of_surjective (incl (Λ₁ x).subtype (a x) (Subgroup.inclusion (hle x))) j (hb x).2 _ (hc x)
    choose v hv using fun σ => coindComponentOne_surj hD fun x => c' x σ
    have hv' : ∀ x, (fun σ => coindComponentOne hD x (v σ)) = c' x := fun x => funext fun σ => hv σ x
    refine ⟨v, (cc₁ j v).2 fun x => ?_, (cb₀ j _).2 fun x => ?_⟩
    · rw [hv' x]
      exact hc' x
    · have e1 : (fun σ => coindComponentZero hD x ((c - cm (MonoidHom.id Nn) f j v) σ)) = (fun σ => coindComponentZero hD x (c σ)) -
          cm (A := coindR (Λ₁ x).subtype (a x)) (B := coindR ((Λ₁ x).subtype.comp (Subgroup.inclusion (hle x))) (Rep.res (Subgroup.inclusion (hle x)) (a x)))
            (MonoidHom.id Nn) (incl (Λ₁ x).subtype (a x) (Subgroup.inclusion (hle x))) j (c' x) := funext fun σ => by
        show coindComponentZero hD x (c σ - f.hom (v (MonoidHom.id Nn ∘ σ))) =
          coindComponentZero hD x (c σ) - (incl (Λ₁ x).subtype (a x) (Subgroup.inclusion (hle x))).hom (c' x (MonoidHom.id Nn ∘ σ))
        rw [map_sub, component_cmp, hv]
      rw [e1]
      exact hb' x
end IntegralDuality.CoinducedComponentBijection
end
end
section
noncomputable section
namespace IntegralDuality
theorem piShap : Classicality.FunctionDecompositionStatements.ProductShapiro := by
  intro T Λ Nn X _ _ _ M₁ M₀ f Λ₀ Λ₁ hle a E₁ E₀ hD hres j
  exact CoinducedComponentBijection.bij_of_comp hD j fun x => CoinducedInclusionBijective.incl_bij _ _ _ Subtype.val_injective
    (Subgroup.inclusion_injective (hle x)) j (hres x j)
end IntegralDuality
end
end
