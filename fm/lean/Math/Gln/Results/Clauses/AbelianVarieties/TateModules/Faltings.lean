import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Matrix
open scoped Classical

namespace VFaltings
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {A B C : AbelianVariety K}

omit [NumberField K] in
theorem induces_id (S : Tate ℓ A) : S.Induces S (𝟙 A.X) 1 := fun x => by
  rw [Matrix.one_mulVec, Category.comp_id]

omit [NumberField K] in
theorem induces_comp {S : Tate ℓ A} {T : Tate ℓ B} {U : Tate ℓ C} {φ : A.X ⟶ B.X} {ψ : B.X ⟶ C.X} {M N}
    (hM : S.Induces T φ M) (hN : T.Induces U ψ N) : S.Induces U (φ ≫ ψ) (N * M) := fun x => by
  rw [← Matrix.mulVec_mulVec, hN, hM, Category.assoc]

theorem bar_comm (h : St_induced) {S : Tate ℓ A} {T : Tate ℓ B} {φ : A.X ⟶ B.X} (hφ : IsMonHom φ) {M} (hM : S.Induces T φ M) (σ : GaloisGroup K) :
    M.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * (S.bar σ).val = (T.bar σ).val * M.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := by
  have := congrArg (fun X => Matrix.map X (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))) ((h K ℓ A B S T φ hφ).2.1 M hM σ)
  simp only [Matrix.map_mul] at this
  exact this

theorem exists_retraction {G k : Type} [Field k] {n N : ℕ} (t : G → GL (Fin n) k) (r : G → GL (Fin N) k) (hr : Semisimple r)
    (a : (Fin n → k) →ₗ[k] (Fin N → k)) (ha : Function.Injective a) (hat : ∀ g x, a ((t g).val *ᵥ x) = (r g).val *ᵥ a x) :
    ∃ p : (Fin N → k) →ₗ[k] (Fin n → k), (∀ x, p (a x) = x) ∧ ∀ g y, p ((r g).val *ᵥ y) = (t g).val *ᵥ p y := by
  obtain ⟨W, hW, hc⟩ := hr (LinearMap.range a) (by
    rintro g _ ⟨x, rfl⟩
    exact ⟨_, hat g x⟩)
  let p : (Fin N → k) →ₗ[k] (Fin n → k) := LinearMap.ofIsCompl hc (LinearEquiv.ofInjective a ha).symm.toLinearMap 0
  have h1 : ∀ x, p (a x) = x := fun x => by
    have := LinearMap.ofIsCompl_apply_left hc (φ := (LinearEquiv.ofInjective a ha).symm.toLinearMap) (ψ := 0) (LinearEquiv.ofInjective a ha x)
    simpa using this
  have h2 : ∀ w ∈ W, p w = 0 := fun w hw => by
    have := LinearMap.ofIsCompl_apply_right hc (φ := (LinearEquiv.ofInjective a ha).symm.toLinearMap) (ψ := 0) ⟨w, hw⟩
    simpa using this
  refine ⟨p, h1, fun g y => ?_⟩
  have hy : y ∈ LinearMap.range a ⊔ W := by rw [hc.sup_eq_top]; trivial
  obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 hy
  rw [Matrix.mulVec_add, map_add, map_add, ← hat, h1, h1, h2 w hw, h2 _ (hW g w hw), add_zero, add_zero]

end VFaltings
open VFaltings

theorem faltings (h₀ : CitedAbelianVarietyFacts) (h₁ : St_coordinates) (h₂ : St_extend_semisimple) (h₃ : St_commutant_extend) : St_faltings := by
  intro K _ _ ℓ _ A T
  obtain ⟨S, hS⟩ := (h₁ K ℓ A).1 T
  have hs := h₂ (GaloisGroup K) ℚ_[ℓ] (PadicAlgCl ℓ) (algebraMap _ _) T.N T.ρ
  refine ⟨hs.1.1 (hs.2.2 ((h₀ K A).semisimple S)), fun u hu => ?_⟩
  refine Submodule.span_le.2 ?_ (h₃ _ _ _ (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) _ _ T.ρ T.ρ u hu)
  rintro _ ⟨M, hM, rfl⟩
  have hc : ∀ σ, Commute (toRep T.ρ σ) (Matrix.toLin' M) := fun σ => by
    refine LinearMap.ext fun x => ?_
    change (T.ρ σ).val *ᵥ (M *ᵥ x) = M *ᵥ ((T.ρ σ).val *ᵥ x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM]
  have key : ∀ f ∈ Submodule.span ℚ_[ℓ] {f | ∃ φ, IsMonHom φ ∧ S.Induces S φ f},
      (LinearMap.toMatrix' f).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) ∈ Submodule.span (PadicAlgCl ℓ)
        {w | ∃ φ M, IsMonHom φ ∧ T.Induces T φ M ∧ w = Matrix.map M (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))} := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨φ, hφ, hf⟩ := hf
      refine Submodule.subset_span ⟨φ, _, hφ, fun x => ?_, rfl⟩
      rw [LinearMap.toMatrix'_mulVec, ← hS, ← hS, hf x]
    | zero => simp
    | add f g _ _ hf hg =>
      rw [map_add, Matrix.map_add _ (map_add _)]
      exact add_mem hf hg
    | smul c f _ hf =>
      have : (LinearMap.toMatrix' (c • f)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) =
          algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c • (LinearMap.toMatrix' f).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := by
        ext i j
        simp only [map_smul, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
      rw [this]
      exact Submodule.smul_mem _ _ hf
  have := key _ ((h₀ K A).tate S _ hc)
  rwa [LinearMap.toMatrix'_toLin'] at this

theorem hom_tate (h₁ : St_faltings) (h₂ : St_product) (h₃ : St_induced) (h₄ : St_lattice) : St_hom_tate := by
  intro K _ _ ℓ _ A B S T u hu
  obtain ⟨C, i, j, p, q, hi, hj, hp, hq, hip, hjq, -, -, -⟩ := h₂ K A B
  obtain ⟨Λ⟩ := h₄ K C
  obtain ⟨U⟩ := (Λ.tate ℓ).1
  obtain ⟨I, hI, -⟩ := (h₃ K ℓ A C S U i hi).1
  obtain ⟨J, hJ, -⟩ := (h₃ K ℓ B C T U j hj).1
  obtain ⟨P, hP, -⟩ := (h₃ K ℓ C A U S p hp).1
  obtain ⟨Q, hQ, -⟩ := (h₃ K ℓ C B U T q hq).1
  have hPI : P * I = 1 := (h₃ K ℓ A A S S (𝟙 _) inferInstance).1.unique (hip ▸ induces_comp hI hP) (induces_id S)
  have hQJ : Q * J = 1 := (h₃ K ℓ B B T T (𝟙 _) inferInstance).1.unique (hjq ▸ induces_comp hJ hQ) (induces_id T)
  set ε := algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) with hε
  have hw := (h₁ K ℓ C U).2 (J.map ε * u * P.map ε) fun σ => by
    rw [Matrix.mul_assoc, bar_comm h₃ hp hP, ← Matrix.mul_assoc, Matrix.mul_assoc _ u, hu, ← Matrix.mul_assoc, bar_comm h₃ hj hJ]
    simp only [Matrix.mul_assoc, hε]
  have key : ∀ w ∈ Submodule.span (PadicAlgCl ℓ) {w | ∃ φ M, IsMonHom φ ∧ U.Induces U φ M ∧ w = Matrix.map M ε},
      Q.map ε * w * I.map ε ∈ Submodule.span (PadicAlgCl ℓ) {w | ∃ φ M, IsMonHom φ ∧ S.Induces T φ M ∧ w = Matrix.map M ε} := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨φ, M, hφ, hM, rfl⟩ := hw
      refine Submodule.subset_span ⟨i ≫ φ ≫ q, _, inferInstance, induces_comp hI (induces_comp hM hQ), ?_⟩
      rw [Matrix.map_mul, Matrix.map_mul]
    | zero => simp
    | add f g _ _ hf hg =>
      rw [Matrix.mul_add, Matrix.add_mul]
      exact add_mem hf hg
    | smul c f _ hf =>
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact Submodule.smul_mem _ _ hf
  have h := key _ hw
  have e : Q.map ε * (J.map ε * u * P.map ε) * I.map ε = (Q * J).map ε * u * (P * I).map ε := by
    simp only [Matrix.map_mul, Matrix.mul_assoc]
  rwa [e, hQJ, hPI, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one] at h

theorem distinct (h₁ : St_hom_tate) (h₂ : St_induced) (h₃ : St_faltings) : St_distinct := by
  intro K _ _ ℓ _ A lam lam' n n' d d' t t' ⟨hd, ht, T, j, hj, hjt, hjr⟩ ⟨hd', _, T', j', hj', hjt', hjr'⟩ ⟨e, he⟩
  funext c
  set ε := algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) with hε
  let a : (Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] (Fin T.N → PadicAlgCl ℓ) := j ∘ₗ LinearMap.pi fun _ => LinearMap.id
  let a' : (Fin n' → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] (Fin T'.N → PadicAlgCl ℓ) := j' ∘ₗ LinearMap.pi fun _ => LinearMap.id
  have ha : Function.Injective a := fun x y h => congrFun (hj h) ⟨0, hd⟩
  have ha' : Function.Injective a' := fun x y h => congrFun (hj' h) ⟨0, hd'⟩
  have hat : ∀ σ x, a ((t σ).val *ᵥ x) = (T.bar σ).val *ᵥ a x := fun σ x => hjt σ fun _ => x
  have hat' : ∀ σ x, a' ((t' σ).val *ᵥ x) = (T'.bar σ).val *ᵥ a' x := fun σ x => hjt' σ fun _ => x
  obtain ⟨p, hpa, hpt⟩ := exists_retraction t T.bar (h₃ K ℓ A T).1 a ha hat
  let u := LinearMap.toMatrix' (a' ∘ₗ e.toLinearMap ∘ₗ p)
  have hu : ∀ y, u *ᵥ y = a' (e (p y)) := fun y => LinearMap.toMatrix'_mulVec _ y
  have hspan := h₁ K ℓ A A T T' u fun σ => by
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu, hu, hpt, he, hat']
  obtain ⟨M, hM, -⟩ := (h₂ K ℓ A A T T c.1 c.2.1).1
  obtain ⟨M', hM', -⟩ := (h₂ K ℓ A A T' T' c.1 c.2.1).1
  have key : ∀ w ∈ Submodule.span (PadicAlgCl ℓ) {w | ∃ φ N, IsMonHom φ ∧ T.Induces T' φ N ∧ w = Matrix.map N ε},
      w * M.map ε = M'.map ε * w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨φ, N, hφ, hN, rfl⟩ := hw
      have hc := c.2.1
      have : N * M = M' * N := (h₂ K ℓ A A T T' (c.1 ≫ φ) inferInstance).1.unique (induces_comp hM hN) (c.2.2 φ hφ ▸ induces_comp hN hM')
      rw [← Matrix.map_mul, ← Matrix.map_mul, this]
    | zero => simp
    | add f g _ _ hf hg => rw [Matrix.mul_add, Matrix.add_mul, hf, hg]
    | smul c f _ hf => rw [Matrix.mul_smul, Matrix.smul_mul, hf]
  let x : Fin n → PadicAlgCl ℓ := 1
  have hx : a' (e x) ≠ 0 := fun h => by
    have h0 : x = 0 := e.injective (ha' (by rw [h, map_zero, map_zero]))
    exact one_ne_zero (congrFun h0 ⟨0, ht.1⟩)
  have h1 : M.map ε *ᵥ a x = lam c • a x := (hjr _).1 ⟨_, rfl⟩ c M hM
  have h2 : M'.map ε *ᵥ a' (e x) = lam' c • a' (e x) := (hjr' _).1 ⟨_, rfl⟩ c M' hM'
  have h3 := congrArg (· *ᵥ a x) (key u hspan)
  simp only [← Matrix.mulVec_mulVec] at h3
  rw [h1, Matrix.mulVec_smul, hu, hpa, h2] at h3
  exact smul_left_injective _ hx h3

end MainClauses.AbelianCuspForms
