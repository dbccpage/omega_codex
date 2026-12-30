import Gln.Results.AllFields.Duality.PairingTorsionExtClasses

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed.Pair

section

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}} {m i j : ℕ} {t : EtaleHypercohomology (done Λ X) (m : ℤ) →ₗ[Λ] Λ} (ht : Perfect t) (F : Sh Λ X)
include ht

theorem perfect (h : j + i = m) : (∀ v : Ext.{0} F (one Λ X) i, (∀ w : Ext.{0} (one Λ X) F j, t (extEquiv _ _ m (w.comp v h)) = 0) → v = 0) ∧
    ∀ φ : Ext.{0} (one Λ X) F j →ₗ[Λ] Λ, ∃ v : Ext.{0} F (one Λ X) i, ∀ w, t (extEquiv _ _ m (w.comp v h)) = φ w := by
  have h' : (i : ℤ) + j = m := by omega
  have b := ht ((singleTerm₂ Λ X).obj F) 0 0 j i h'
  have e (v : Ext.{0} F (one Λ X) i) (w : Ext.{0} (one Λ X) F j) :
      t (extEquiv _ _ m (w.comp v h)) = (t ∘ₗ (extEquiv _ _ i v).actLinearMap j m h') (extEquiv _ _ j w) := by
    rw [extEquiv_comp, ← DerivedArrowOver.act_id_map _ _ h']
    rfl
  refine ⟨fun v hv => (extEquiv _ _ i).injective (b.1 (LinearMap.ext fun w => ?_)), fun φ => ?_⟩
  · obtain ⟨w, rfl⟩ := (extEquiv (one Λ X) F j).surjective w
    refine ((e v w).symm.trans (hv w)).trans (Eq.trans ?_ (e 0 w))
    rw [Ext.comp_zero, map_zero, map_zero]
  · obtain ⟨v, hv⟩ := b.2 (φ ∘ₗ (extEquiv (one Λ X) F j).symm.toLinearMap)
    obtain ⟨v, rfl⟩ := (extEquiv F (one Λ X) i).surjective v
    exact ⟨v, fun w => (e v w).trans ((LinearMap.congr_fun hv _).trans (congrArg φ ((extEquiv _ _ j).symm_apply_apply w)))⟩

theorem perfect_zero (h : m < i) : Subsingleton (Ext.{0} F (one Λ X) i) := by
  have := subsingleton_HH_single_of_neg F (m - i) (by omega)
  have := (ht ((singleTerm₂ Λ X).obj F) 0 0 (m - i) i (by omega)).1.subsingleton
  exact (extEquiv _ _ i).injective.subsingleton

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {n d i j : ℕ} {X : Scheme.{0}} (T : TrFam ℓ d) (f : X ⟶ Sp CharactersWithLocalConditions.Qb) {O A B P : Sh ℤ_[ℓ] X} {u : O ⟶ A}
  (π : P ≅ one ℤ_[ℓ] X) (β : B ≅ (cst ℤ_[ℓ] X).obj (Zn ℓ n))

def pair (h : j + i = 2 * d) : Ext.{0} A B i →ₗ[ℤ_[ℓ]] Ext.{0} P A j →ₗ[ℤ_[ℓ]] Zn ℓ n :=
  (Ext.bilinearCompOfLinear ℤ_[ℓ] P A B j i _ h).flip.compr₂ (T.t f n ∘ₗ (Ext.mk₀ β.hom).postcompOfLinear ℤ_[ℓ] _ (add_zero _) ∘ₗ
    (Ext.mk₀ π.inv).precompOfLinear ℤ_[ℓ] _ (zero_add _))

theorem pair_apply (h : j + i = 2 * d) (e : Ext.{0} A B i) (y : Ext.{0} P A j) : pair T f π β h e y = T.t f n (cj π.inv (y.comp e h) β.hom) := rfl

include β in
theorem kill' : ℓ ^ n • 𝟙 B = 0 := by
  let e := (zmodPowRestrictScalars ℓ n).sh X ≪≫ β.symm
  rw [← cancel_epi e.hom, Preadditive.comp_nsmul, Category.comp_id, ← Category.id_comp e.hom, ← Preadditive.nsmul_comp, kill, zero_comp, comp_zero]

variable {f} (hf : UnitarySimilitudeShimura.SP d f) (hu : IsQuo (ℓ ^ n) u)
include hf hu

theorem pair_bij (h : j + i = 2 * d) (E : Ext.{0} O B i →ₗ[ℤ_[ℓ]] Ext.{0} A B i)
    (hE : ∀ x, Lin (pr ℓ n) (E x) ∧ (Ext.mk₀ u).comp (E x) (zero_add i) = x) : Bijective (pair T f π β h ∘ₗ E) := by
  obtain ⟨A₀, ⟨α⟩⟩ := ess' hu.kill
  let β' := (zmodPowRestrictScalars ℓ n).sh X ≪≫ β.symm
  have b := bij hu α β' i
  obtain _ | n := n
  · have : Subsingleton (ZMod (ℓ ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero ℓ)
    have : Subsingleton (Zn ℓ 0) := this
    have := @Function.Surjective.subsingleton _ _ _ (Module.subsingleton (ZMod (ℓ ^ 0)) _) b.2
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨t, ht, tt⟩ := T.perf f hf n
  obtain ⟨inj, surj⟩ := perfect (m := 2 * d) ht A₀ h
  let χ : Ext.{0} (one _ X) A₀ j →+ Ext.{0} P A j := AddMonoidHom.mk'
    (fun w => cj (π.hom ≫ restrictScalarsUnit (pr ℓ (n + 1)) X) (w.mapExactFunctor (restrictScalarsSheaf (pr ℓ (n + 1)) X)) α.hom) fun w w' => by rw [Ext.mapExactFunctor_add, extPrePostcomp_add]
  have hχ : Function.Surjective χ := fun y => by
    obtain ⟨w, rfl⟩ := ((extPrePostcomp_bijective π.hom α.hom j).comp (bijective_ext_restrictScalars (pr ℓ (n + 1)) A₀ j)).2 y
    exact ⟨w, congrArg (Ext.comp · _ (add_zero j)) (Ext.mk₀_comp_mk₀_assoc ..).symm⟩
  have key (v w) : pair T f π β h (E ((Ext.mk₀ u).comp (cj α.inv (Ext.mapExactFunctor (restrictScalarsSheaf (pr ℓ (n + 1)) X) v) β'.hom) (zero_add i))) (χ w) =
      t (extEquiv _ _ (2 * d) (w.comp v h)) := by
    rw [uniq hu (kill' β) (hE _).1 ⟨_, _, _, _, v, rfl⟩ (hE _).2, pair_apply, AddMonoidHom.mk'_apply, extPrePostcomp_comp, extPrePostcomp_extPrePostcomp, ← Ext.mapExactFunctor_comp,
      Iso.inv_hom_id_assoc, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← tt, levelCohomologyEquiv_apply, cj,
      Ext.comp_assoc_of_third_deg_zero]
    exact congrArg (fun z => t (extEquiv _ _ (2 * d) z)) ((cmp X (n + 1) (2 * d)).symm_apply_apply (w.comp v h))
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun φ => ?_⟩
  · obtain ⟨v, rfl⟩ := b.2 x
    obtain rfl := inj v fun w => (key v w).symm.trans (LinearMap.congr_fun hx _)
    simp only [cj, Ext.mapExactFunctor_zero, Ext.comp_zero, Ext.zero_comp]
  · let ψ : Ext.{0} (one _ X) A₀ j →+ ZMod (ℓ ^ (n + 1)) := φ.toAddMonoidHom.comp χ
    obtain ⟨v, hv⟩ := surj (ψ.toZModLinearMap _)
    refine ⟨(Ext.mk₀ u).comp (cj α.inv (Ext.mapExactFunctor (restrictScalarsSheaf (pr ℓ (n + 1)) X) v) β'.hom) (zero_add i), LinearMap.ext fun y => ?_⟩
    obtain ⟨w, rfl⟩ := hχ y
    exact (key v w).trans (hv w)

include T β in
theorem ext_zero (h : 2 * d < i) : Subsingleton (Ext.{0} O B i) := by
  obtain ⟨A₀, ⟨α⟩⟩ := ess' hu.kill
  refine @Function.Surjective.subsingleton _ _ _ ?_ (bij hu α ((zmodPowRestrictScalars ℓ n).sh X ≪≫ β.symm) i).2
  obtain _ | n := n
  · have : Subsingleton (ZMod (ℓ ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero ℓ)
    exact Module.subsingleton (ZMod (ℓ ^ 0)) _
  obtain ⟨t, ht, -⟩ := T.perf f hf n
  exact perfect_zero (m := 2 * d) ht A₀ h

end MainClauses.ArithmeticGeometry.Mixed.Pair
