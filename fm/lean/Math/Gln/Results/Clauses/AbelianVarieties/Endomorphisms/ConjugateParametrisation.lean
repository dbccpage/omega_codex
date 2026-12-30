import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open scoped ComplexConjugate

namespace ConjugateParametrisation

abbrev conjSpec : Spec (.of ℂ) ⟶ Spec (.of ℂ) := Spec.map (CommRingCat.ofHom (starRingEnd ℂ))

theorem conjSpec_conjSpec : conjSpec ≫ conjSpec = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  simp

theorem valueAt_comp {G H : Scheme.{0}} (x : Spec (.of ℂ) ⟶ G) (s : G ⟶ H) (U : H.Opens) (h : ⊤ ≤ (x ≫ s) ⁻¹ᵁ U) (t : Γ(H, U)) :
    valueAt (x ≫ s) U h t = valueAt x (s ⁻¹ᵁ U) h (s.app U t) := by
  unfold valueAt
  rw [Scheme.Hom.comp_appLE]
  rfl

theorem conj_mem_iff {G : Scheme.{0}} (x : Spec (.of ℂ) ⟶ G) (U : G.Opens) : ⊤ ≤ (conjSpec ≫ x) ⁻¹ᵁ U ↔ ⊤ ≤ x ⁻¹ᵁ U := by
  have key : ∀ y : Spec (.of ℂ) ⟶ G, ⊤ ≤ y ⁻¹ᵁ U → ⊤ ≤ (conjSpec ≫ y) ⁻¹ᵁ U := fun y h p _ => h (x := conjSpec p) trivial
  refine ⟨fun h => ?_, key x⟩
  have := key _ h
  rwa [← Category.assoc, conjSpec_conjSpec, Category.id_comp] at this

theorem valueAt_conj {G : Scheme.{0}} (x : Spec (.of ℂ) ⟶ G) (U : G.Opens) (h : ⊤ ≤ (conjSpec ≫ x) ⁻¹ᵁ U) (h' : ⊤ ≤ x ⁻¹ᵁ U) (t : Γ(G, U)) :
    valueAt (conjSpec ≫ x) U h t = conj (valueAt x U h' t) := by
  unfold valueAt
  have h₁ : (conjSpec ≫ x).appLE U ⊤ h = x.appLE U ⊤ h' ≫ conjSpec.appTop := by
    rw [← Scheme.Hom.appLE_comp_appLE conjSpec x U ⊤ ⊤ h' le_rfl]
    congr 1
  have h₂ := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (starRingEnd ℂ))
  rw [h₁]
  exact congrArg (fun f => f.hom (x.appLE U ⊤ h' t)) h₂

theorem analytic_comp {G H : Scheme.{0}} {g : ℕ} {e : (Fin g → ℂ) → (Spec (.of ℂ) ⟶ G)} (he : Analytic e) (s : G ⟶ H) : Analytic fun v => e v ≫ s := by
  intro U t
  obtain ⟨ho, F, hF, hv⟩ := he (s ⁻¹ᵁ U) (s.app U t)
  exact ⟨ho, F, hF, fun v h => (hv v h).trans (valueAt_comp (e v) s U h t).symm⟩

theorem analytic_conj {G : Scheme.{0}} {g : ℕ} {e : (Fin g → ℂ) → (Spec (.of ℂ) ⟶ G)} (he : Analytic e) : Analytic fun v => conjSpec ≫ e (star v) := by
  intro U t
  obtain ⟨ho, F, hF, hv⟩ := he U t
  have hs : {v : Fin g → ℂ | ⊤ ≤ (conjSpec ≫ e (star v)) ⁻¹ᵁ U} = star ⁻¹' {v | ⊤ ≤ e v ⁻¹ᵁ U} := Set.ext fun v => conj_mem_iff _ U
  refine ⟨hs ▸ ho.preimage continuous_star, star ∘ F ∘ star, fun v h => ?_, fun v h => ?_⟩
  · have h' := (conj_mem_iff _ U).1 h
    have := (hF.differentiableAt (ho.mem_nhds h')).star_star
    rw [star_star] at this
    exact this.differentiableWithinAt
  · have h' := (conj_mem_iff _ U).1 h
    rw [valueAt_conj _ U h h', ← hv _ h']
    rfl

end ConjugateParametrisation
open ConjugateParametrisation

theorem conjugate_analytic (h₁ : St_base_hom) : St_conjugate_analytic := by
  intro K _ τ A B pr g e hτ hB hsurj han
  obtain ⟨E, hE⟩ := (h₁ K ℂ τ A.X A.X B.X B.X pr pr hB hB).1 ℂ (algebraMap ℂ ℂ)
  have hc : conjSpec ≫ Spec.map (CommRingCat.ofHom τ) = Spec.map (CommRingCat.ofHom τ) := by
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact hτ a
  let c : specAlongRingHom ((algebraMap ℂ ℂ).comp τ) ⟶ specAlongRingHom ((algebraMap ℂ ℂ).comp τ) := Over.homMk conjSpec hc
  have hcc : c ≫ c = 𝟙 _ := Over.OverMorphism.ext conjSpec_conjSpec
  let e' : Multiplicative (Fin g → ℂ) →* B.Pt := MonoidHom.mk' (fun w => E.symm (c ≫ E (e (.ofAdd (star w.toAdd))))) fun a b => by
    rw [toAdd_mul, star_add, ofAdd_add, map_mul, map_mul, MonObj.comp_mul, map_mul]
  have he' : ∀ v, (e' (.ofAdd v)).left ≫ pr = conjSpec ≫ (e (.ofAdd (star v))).left ≫ pr := fun v => by
    rw [← hE, ← hE]
    exact congrArg CommaMorphism.left (E.apply_symm_apply _)
  let s : B.X.left ⟶ B.X.left := hB.isPullback.lift pr (B.X.hom ≫ conjSpec) (by rw [Category.assoc, hc, hB.isPullback.w])
  have hid : ∀ y : B.Pt, y.left ≫ B.X.hom = 𝟙 (Spec (.of ℂ)) := fun y => (Over.w y).trans (Spec.map_id _)
  have hs : (fun v => (e' (.ofAdd v)).left) = fun v => (conjSpec ≫ (e (.ofAdd (star v))).left) ≫ s := funext fun v =>
    hB.isPullback.hom_ext
      (by rw [he', Category.assoc, IsPullback.lift_fst, Category.assoc])
      (by
        rw [hid, Category.assoc, IsPullback.lift_snd, Category.assoc, ← Category.assoc _ B.X.hom, hid]
        exact ((congrArg (conjSpec ≫ ·) (Category.id_comp _)).trans conjSpec_conjSpec).symm)
  refine ⟨e', fun y => ?_, ?_, he'⟩
  · obtain ⟨w, hw⟩ := hsurj (E.symm (c ≫ E y))
    refine ⟨.ofAdd (star w.toAdd), ?_⟩
    change E.symm (c ≫ E (e (.ofAdd (star (star w.toAdd))))) = y
    rw [star_star, ofAdd_toAdd, hw, E.apply_symm_apply, ← Category.assoc, hcc, Category.id_comp, E.symm_apply_apply]
  · exact hs ▸ analytic_comp (analytic_conj han) s

end MainClauses.AbelianCuspForms
