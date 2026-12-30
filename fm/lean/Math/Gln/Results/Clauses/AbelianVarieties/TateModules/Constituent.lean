import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Filter Matrix Polynomial
open scoped Classical

namespace VConstituent

section algebra
variable {G k : Type} [Field k] {n N : ℕ}

theorem exists_conj [Group G] (ρ : G → GL (Fin N) k) (h1 : ρ 1 = 1) (hm : ∀ g h, ρ (g * h) = ρ g * ρ h)
    (A : Matrix (Fin N) (Fin n) k) (B : Matrix (Fin n) (Fin N) k) (hAB : A * B = 1) (hBA : B * A = 1) :
    ∃ τ : G →* GL (Fin n) k, ∀ g, (τ g).val = B * (ρ g).val * A := by
  let f : G →* Matrix (Fin n) (Fin n) k :=
    { toFun := fun g => B * (ρ g).val * A
      map_one' := by simp [h1, hBA]
      map_mul' := fun g h => by
        have : B * (ρ g).val * A * (B * (ρ h).val * A) = B * (ρ g).val * (A * B) * (ρ h).val * A := by
          simp only [Matrix.mul_assoc]
        rw [this, hAB, hm]
        simp only [Matrix.mul_assoc, Units.val_mul, Matrix.one_mul] }
  exact ⟨f.toHomUnits, fun g => rfl⟩

theorem semisimple_conj (ρ : G → GL (Fin N) k) (τ : G → GL (Fin n) k)
    (A : Matrix (Fin N) (Fin n) k) (B : Matrix (Fin n) (Fin N) k) (hAB : A * B = 1) (hBA : B * A = 1)
    (h : ∀ g, (τ g).val = B * (ρ g).val * A) (hs : Semisimple ρ) : Semisimple τ := by
  intro V hV
  let e : (Fin n → k) ≃ₗ[k] (Fin N → k) := Matrix.toLin'OfInv hBA hAB
  have he : ∀ x, e x = A *ᵥ x := fun x => rfl
  have he' : ∀ x, e.symm x = B *ᵥ x := fun x => rfl
  obtain ⟨W, hW, hc⟩ := hs (V.comap e.symm.toLinearMap) (by
    intro g y hy
    have := hV g _ hy
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, he', h, Matrix.mulVec_mulVec] at this ⊢
    rwa [Matrix.mul_assoc, hAB, Matrix.mul_one] at this)
  refine ⟨W.comap e.toLinearMap, ?_, ?_⟩
  · intro g x hx
    have := hW g _ hx
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, he, h, Matrix.mulVec_mulVec] at this ⊢
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  · have := (Submodule.orderIsoMapComap e).symm.isCompl hc
    convert this using 1 <;> ext x <;> simp

theorem continuous_of_embeds [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace k] [IsTopologicalRing k]
    {d : ℕ} (hd : 0 < d) (ρ : G → Matrix (Fin N) (Fin N) k) (hρ : Continuous ρ) (t : G →* GL (Fin n) k)
    (j : (Fin d → Fin n → k) →ₗ[k] (Fin N → k)) (hj : Function.Injective j)
    (h : ∀ g x, j (fun a => (t g).val *ᵥ x a) = ρ g *ᵥ j x) : Continuous t := by
  obtain ⟨L, hL⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hj)
  have hL' : ∀ x, L (j x) = x := fun x => LinearMap.congr_fun hL x
  have hc : Continuous fun g => (t g).val := by
    refine continuous_matrix fun i i' => ?_
    have : (fun g => (t g).val i i') = fun g => L (ρ g *ᵥ j fun _ => Pi.single i' 1) ⟨0, hd⟩ i := by
      funext g
      rw [← h, hL']
      simp
    rw [this]
    exact (continuous_apply i).comp ((continuous_apply _).comp
      (L.continuous_on_pi.comp (hρ.matrix_mulVec continuous_const)))
  refine Units.continuous_iff.2 ⟨hc, ?_⟩
  simp only [← map_inv]
  exact hc.comp continuous_inv

end algebra

section tate
variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_matrices {X : AbelianVariety K} (Λ : HomologyLattice X) (T : Tate ℓ X) :
    ∃ (A : Matrix (Fin T.N) (Fin (2 * Λ.g)) ℚ_[ℓ]) (B : Matrix (Fin (2 * Λ.g)) (Fin T.N) ℚ_[ℓ]), A * B = 1 ∧ B * A = 1 ∧
      ∀ φ, IsMonHom φ → T.Induces T φ (A * (Λ.r φ).map (Int.cast : ℤ → ℚ_[ℓ]) * B) := by
  obtain ⟨-, e, he⟩ := (Λ.tate ℓ).2 T
  refine ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_, fun φ hφ x => ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · have := he φ hφ (e.symm x)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [← this, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]

end tate

end VConstituent

open VConstituent in
theorem constituent (h₁ : St_lattice) (h₂ : St_division) (h₃ : St_centre_field) (h₄ : St_end_free) (h₅ : St_faltings)
    (h₆ : St_isotypic) (h₇ : St_induced) : St_constituent := by
  intro K _ _ ℓ _ P ψ d hd
  obtain ⟨Λ⟩ := h₁ K P.A
  obtain ⟨hE, z, hz, hz', hzc⟩ := (h₃ K).1 P Λ
  obtain ⟨hg, hinv⟩ := h₂ K P.A Λ P.simple
  obtain ⟨hrank, hD⟩ := h₄ K P.A Λ
  obtain ⟨T⟩ := (Λ.tate ℓ).1
  have hcont : Continuous T.ρ := ((Λ.tate ℓ).2 T).1
  obtain ⟨hss, htate⟩ := h₅ K ℓ P.A T
  obtain ⟨A₀, B₀, hAB₀, hBA₀, hind⟩ := exists_matrices Λ T
  have hcd : CentralDivision Λ.D z d := ⟨by omega, hinv, hzc, ((hrank _).1 hd).symm⟩
  set f := algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) with hf
  set A := A₀.map f with hA
  set B := B₀.map f with hB
  have hAB : A * B = 1 := by rw [hA, hB, ← Matrix.map_mul, hAB₀]; simp
  have hBA : B * A = 1 := by rw [hA, hB, ← Matrix.map_mul, hBA₀]; simp
  let R : (P.A.X ⟶ P.A.X) → Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) (PadicAlgCl ℓ) := fun φ =>
    ((Λ.r φ).map (Int.cast : ℤ → ℚ)).map (Rat.castHom (PadicAlgCl ℓ))
  have hR₀ : ∀ φ, (A₀ * (Λ.r φ).map (Int.cast : ℤ → ℚ_[ℓ]) * B₀).map f = A * R φ * B := fun φ => by
    have h : ((Λ.r φ).map (Int.cast : ℤ → ℚ_[ℓ])).map f = R φ := by
      ext i i'
      simp [R]
    rw [Matrix.map_mul, Matrix.map_mul, h]
  have hM : ∀ φ M, IsMonHom φ → T.Induces T φ M → M.map f = A * R φ * B := fun φ M hφ hM => by
    rw [(h₇ K ℓ P.A P.A T T φ hφ).1.unique hM (hind φ hφ), hR₀]
  have hbar : ∀ σ, (T.bar σ).val = (T.ρ σ).val.map f := fun σ => rfl
  obtain ⟨τ, hτ⟩ := exists_conj T.bar (by simp [Tate.bar, along]) (by simp [Tate.bar, along]) A B hAB hBA
  have hRτ : ∀ φ, IsMonHom φ → ∀ σ, R φ * (τ σ).val = (τ σ).val * R φ := fun φ hφ σ => by
    have h := congrArg (fun M => B * M.map f * A) ((h₇ K ℓ P.A P.A T T φ hφ).2.1 _ (hind φ hφ) σ)
    simp only [Matrix.map_mul (L := A₀ * (Λ.r φ).map (Int.cast : ℤ → ℚ_[ℓ]) * B₀), Matrix.map_mul (L := (T.ρ σ).val), hR₀, ← hbar] at h
    rw [hτ]
    calc R φ * (B * (T.bar σ).val * A) = (B * A) * R φ * (B * (T.bar σ).val * A) := by rw [hBA, Matrix.one_mul]
      _ = B * (A * R φ * B * (T.bar σ).val) * A := by simp only [Matrix.mul_assoc]
      _ = B * ((T.bar σ).val * (A * R φ * B)) * A := h
      _ = B * (T.bar σ).val * A * R φ * (B * A) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hBA, Matrix.mul_one]
  have hcomm : ∀ u, (∀ σ, u * (τ σ).val = (τ σ).val * u) ↔
      u ∈ Submodule.span (PadicAlgCl ℓ) {w | ∃ x ∈ Λ.D, w = x.map (Rat.castHom (PadicAlgCl ℓ))} := by
    intro u
    constructor
    · intro hu
      have h := htate (A * u * B) fun σ => by
        have h := hu σ
        rw [hτ] at h
        calc A * u * B * (T.bar σ).val = A * u * B * (T.bar σ).val * (A * B) := by rw [hAB, Matrix.mul_one]
          _ = A * (u * (B * (T.bar σ).val * A)) * B := by simp only [Matrix.mul_assoc]
          _ = (A * B) * (T.bar σ).val * (A * u * B) := by rw [h]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [hAB, Matrix.one_mul]
      have key : ∀ w ∈ Submodule.span (PadicAlgCl ℓ)
          {w | ∃ φ M, IsMonHom φ ∧ T.Induces T φ M ∧ w = Matrix.map M (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))},
          B * w * A ∈ Submodule.span (PadicAlgCl ℓ) {w | ∃ x ∈ Λ.D, w = x.map (Rat.castHom (PadicAlgCl ℓ))} := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨φ, M, hφ, hφM, rfl⟩ := hw
          refine Submodule.subset_span ⟨(Λ.r φ).map Int.cast, (hD _).2 ⟨1, φ, one_pos, hφ, one_smul _ _⟩, ?_⟩
          rw [← hf, hM φ M hφ hφM]
          calc B * (A * R φ * B) * A = (B * A) * R φ * (B * A) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hBA, Matrix.one_mul, Matrix.mul_one]
        | zero => simp
        | add a b _ _ ha hb => rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c ha
      have h' := key _ h
      rwa [show B * (A * u * B) * A = (B * A) * u * (B * A) by simp only [Matrix.mul_assoc], hBA, Matrix.one_mul,
        Matrix.mul_one] at h'
    · intro hu σ
      induction hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨x, hx, rfl⟩ := hw
        obtain ⟨m, φ, hm, hφ, hmx⟩ := (hD x).1 hx
        have hx' : R φ = (m : PadicAlgCl ℓ) • x.map (Rat.castHom (PadicAlgCl ℓ)) := by
          simp only [R, ← hmx]
          ext i i'
          rw [Matrix.map_apply, Matrix.smul_apply, map_nsmul, nsmul_eq_mul]; rfl
        have h := hRτ φ hφ σ
        rw [hx', Matrix.smul_mul, Matrix.mul_smul] at h
        exact smul_right_injective _ (Nat.cast_ne_zero.2 hm.ne') h
      | zero => simp
      | add a b _ _ ha hb => rw [Matrix.mul_add, Matrix.add_mul, ha, hb]
      | smul c a _ ha => rw [Matrix.mul_smul, Matrix.smul_mul, ha]
  obtain ⟨n, t, j, hd0, hirr, hj, hjt, hrange, hdim⟩ := h₆ (GaloisGroup K) P.E (PadicAlgCl ℓ) _ d Λ.D z ψ τ hcd
    (semisimple_conj T.bar τ A B hAB hBA hτ hss) hcomm
  have hτc : Continuous fun σ => (τ σ).val := by
    simp only [hτ, hbar]
    exact (continuous_const.matrix_mul
      ((Units.continuous_val.comp hcont).matrix_map (continuous_algebraMap _ _))).matrix_mul continuous_const
  have htc : Continuous t := continuous_of_embeds hd0 _ hτc t j hj hjt
  have hABy : ∀ y, A *ᵥ (B *ᵥ y) = y := fun y => by rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have hBAy : ∀ y, B *ᵥ (A *ᵥ y) = y := fun y => by rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  have hpart : ∀ y, y ∈ part z ψ ↔ ∀ e : P.A.Centre, R e.1 *ᵥ y = P.lam ψ e • y := by
    intro y
    simp only [part, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    constructor
    · intro h e
      have := h (P.toImageField e)
      rwa [hz] at this
    · intro h a
      obtain ⟨m, e, hm, hme⟩ := hz' a
      have h1 : R e.1 = (m : PadicAlgCl ℓ) • (z a).map (Rat.castHom (PadicAlgCl ℓ)) := by
        simp only [R, ← hz, ← hme, map_nsmul]
        ext i i'
        rw [Matrix.map_apply, Matrix.smul_apply, map_nsmul, nsmul_eq_mul]; rfl
      have h2 : P.lam ψ e = (m : PadicAlgCl ℓ) * ψ a := by
        rw [Pair.lam, ← hme, map_nsmul, nsmul_eq_mul]
      have h3 := h e
      rw [h1, h2, Matrix.smul_mulVec, mul_smul] at h3
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm.ne') h3
  refine ⟨n, ⟨t, htc⟩, ⟨hd0, hirr, T, (Matrix.toLin' A).comp j, ?_, ?_, ?_⟩, ?_⟩
  · intro x x' h
    apply hj
    have := congrArg (B *ᵥ ·) h
    simpa only [LinearMap.comp_apply, Matrix.toLin'_apply, hBAy] using this
  · intro σ x
    change A *ᵥ j (fun a => (t σ).val *ᵥ x a) = (T.bar σ).val *ᵥ (A *ᵥ j x)
    rw [hjt, hτ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hABy]
  · intro y
    have hy : y ∈ Set.range ((Matrix.toLin' A).comp j) ↔ B *ᵥ y ∈ part z ψ := by
      rw [← hrange]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, (hBAy _).symm⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, by rw [LinearMap.comp_apply, hx, Matrix.toLin'_apply, hABy]⟩
    rw [hy, hpart]
    constructor
    · intro h e M hMe
      rw [← hf, hM e.1 M e.2.1 hMe, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, hABy]
    · intro h e
      have := congrArg (B *ᵥ ·) (h e _ (hind e.1 e.2.1))
      simpa only [← hf, hR₀, ← Matrix.mulVec_mulVec, hBAy, Matrix.mulVec_smul] using this
  · intro g hg'
    have : g = Λ.g := by
      have h := hg'.symm.trans Λ.dim
      exact_mod_cast h
    rw [this, hdim]

end MainClauses.AbelianCuspForms
