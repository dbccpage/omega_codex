import Gln.Results.Clauses.AbelianVarieties.Statements.InfinitePlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Filter Matrix Polynomial
open scoped ComplexConjugate Classical

namespace IReal

section algebra
variable {F : Type} [Field F] {a N : ℕ}

theorem conj_mul {U : Matrix (Fin N) (Fin a) F} {V : Matrix (Fin a) (Fin N) F} (h : V * U = 1) (X Y : Matrix (Fin a) (Fin a) F) :
    U * X * V * (U * Y * V) = U * (X * Y) * V := by
  calc U * X * V * (U * Y * V) = U * X * (V * U) * Y * V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc U]

theorem conj_inj {U : Matrix (Fin N) (Fin a) F} {V : Matrix (Fin a) (Fin N) F} (h : V * U = 1) {X Y : Matrix (Fin a) (Fin a) F}
    (e : U * X * V = U * Y * V) : X = Y := by
  have key : ∀ Z : Matrix (Fin a) (Fin a) F, V * (U * Z * V) * U = Z := fun Z => by
    calc V * (U * Z * V) * U = (V * U) * Z * (V * U) := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [h, Matrix.one_mul, Matrix.mul_one]
  rw [← key X, e, key]

theorem map_int_mul (X Y : Matrix (Fin a) (Fin a) ℤ) :
    (X * Y).map (Int.cast : ℤ → F) = X.map Int.cast * Y.map Int.cast := Matrix.map_mul (f := Int.castRingHom F)

theorem map_rat_int [CharZero F] (X : Matrix (Fin a) (Fin a) ℤ) : (X.map (Int.cast : ℤ → ℚ)).map (Rat.castHom F) = X.map Int.cast := by
  ext i j
  simp

theorem map_int_of_smul [CharZero F] {m : ℕ} {x : Matrix (Fin a) (Fin a) ℚ} {X : Matrix (Fin a) (Fin a) ℤ} (h : m • x = X.map Int.cast) :
    X.map (Int.cast : ℤ → F) = (m : F) • x.map (Rat.castHom F) := by
  rw [← map_rat_int, ← h]
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, map_nsmul, nsmul_eq_mul]; rfl

theorem comm_of_smul [CharZero F] {m : ℕ} (hm : 0 < m) {x y : Matrix (Fin a) (Fin a) F} (h : ((m : F) • x) * y = y * ((m : F) • x)) : x * y = y * x := by
  rw [Matrix.smul_mul, Matrix.mul_smul] at h
  exact smul_right_injective _ (Nat.cast_ne_zero.2 hm.ne') h

end algebra

variable {K : Type} [Field K]

theorem conj_sq {c : GaloisGroup K} (hc : IsConjugation c) : c * c = 1 := by
  obtain ⟨κ, hκ⟩ := hc
  ext x
  apply κ.injective
  rw [AlgEquiv.mul_apply, hκ, hκ, Complex.conj_conj, AlgEquiv.one_apply]

theorem exists_matrices {ℓ : ℕ} [Fact ℓ.Prime] {A : AbelianVariety K} (Λ : HomologyLattice A) (T : Tate ℓ A) (c : GaloisGroup K)
    (C : Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℤ) (e : (Fin (2 * Λ.g) → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] (Fin T.N → ℚ_[ℓ]))
    (he : ∀ φ, IsMonHom φ → ∀ x, T.p (.ofAdd (e ((Λ.r φ).map Int.cast *ᵥ x))) = T.p (.ofAdd (e x)) ≫ φ)
    (hC : ∀ x, e (C.map Int.cast *ᵥ x) = (T.ρ c).val *ᵥ e x) :
    ∃ (U : Matrix (Fin T.N) (Fin (2 * Λ.g)) ℚ_[ℓ]) (V : Matrix (Fin (2 * Λ.g)) (Fin T.N) ℚ_[ℓ]), U * V = 1 ∧ V * U = 1 ∧
      (∀ φ, IsMonHom φ → T.Induces T φ (U * (Λ.r φ).map (Int.cast : ℤ → ℚ_[ℓ]) * V)) ∧ (T.ρ c).val = U * C.map (Int.cast : ℤ → ℚ_[ℓ]) * V := by
  refine ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_, fun φ hφ x => ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · have := he φ hφ (e.symm x)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [← this, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
  · refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    have := hC (e.symm x)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← this, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]

theorem mem_part {k : Type} [Field k] [CharZero k] (P : Pair K ℂ) (Λ : HomologyLattice P.A) (z : P.E →ₐ[ℚ] Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℚ)
    (hz : ∀ e, z (P.toImageField e) = (Λ.r e.1).map Int.cast) (hz' : ∀ a, ∃ (m : ℕ) (e : P.A.Centre), 0 < m ∧ m • a = P.toImageField e) (ψ : P.E →+* k) (y : Fin (2 * Λ.g) → k) :
    y ∈ part z ψ ↔ ∀ e : P.A.Centre, (Λ.r e.1).map (Int.cast : ℤ → k) *ᵥ y = ψ (P.toImageField e) • y := by
  simp only [part, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  constructor
  · intro h e
    rw [← h, hz, map_rat_int]
  · intro h a
    obtain ⟨m, e, hm, hme⟩ := hz' a
    have h' := h e
    have hs : m • z a = (Λ.r e.1).map Int.cast := by rw [← hz, ← hme, map_nsmul]
    rw [map_int_of_smul hs, ← hme, map_nsmul, Matrix.smul_mulVec, nsmul_eq_mul, mul_smul] at h'
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hm.ne') h'

end IReal

theorem conjugation : St_conjugation := by
  intro K _ _ τ hτ
  let : Algebra K ℂ := τ.toAlgebra
  let κ : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  have hκ : κ.toRingHom.comp (algebraMap K _) = τ := by
    ext x
    exact κ.commutes x
  obtain ⟨s, hs⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K) κ.toRingHom (ComplexEmbedding.conjugate κ.toRingHom) (by
    ext x
    have h := RingHom.congr_fun hκ x
    have h' := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hτ) x
    simp only [RingHom.comp_apply, ComplexEmbedding.conjugate_coe_eq] at h h' ⊢
    rw [h, h'])
  exact ⟨s.symm, κ.toRingHom, hκ, fun x => RingHom.congr_fun hs x⟩

open IReal in
theorem real (h₀ : RealStructure) (h₁ : St_involution) (h₂ : St_part_trace) (h₃ : St_induced) (h₄ : St_end_free) (h₅ : St_division)
    (h₆ : St_centre_field) (h₇ : St_rank) : St_real := by
  intro K _ _ P α m d c hα hcomp hd hc
  obtain ⟨Λ, C, J, hJ, hCJ, hrJ, hT⟩ := h₀ K P.A c hc
  obtain ⟨hE, z, hz, hz', hzc⟩ := (h₆ K).1 P Λ
  obtain ⟨hg, hinv⟩ := h₅ K P.A Λ P.simple
  obtain ⟨hrank, hD⟩ := h₄ K P.A Λ
  have hC : C * C = 1 ∧ ∀ φ, IsMonHom φ → Λ.r φ * C = C * Λ.r φ := by
    obtain ⟨T⟩ := (Λ.tate 2).1
    obtain ⟨e, he, he'⟩ := hT 2 T
    obtain ⟨U, V, hUV, hVU, hind, hρ⟩ := exists_matrices Λ T c C e he he'
    have hinj : ∀ {X Y : Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℤ}, X.map (Int.cast : ℤ → ℚ_[2]) = Y.map Int.cast → X = Y :=
      fun h => Matrix.map_injective Int.cast_injective h
    refine ⟨hinj (conj_inj hVU ?_), fun φ hφ => hinj (conj_inj hVU ?_)⟩
    · rw [map_int_mul, ← conj_mul hVU, ← hρ, ← Units.val_mul, ← map_mul, conj_sq hc, map_one, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one, hUV,
        Units.val_one]
    · rw [map_int_mul, map_int_mul, ← conj_mul hVU, ← conj_mul hVU, ← hρ]
      exact (h₃ K 2 P.A P.A T T φ hφ).2.1 _ (hind φ hφ) c
  obtain ⟨hdvd, htr⟩ := h₁ Λ.g Λ.D (C.map Int.cast) J hinv
    (by rw [← map_int_mul, hC.1, Matrix.map_one _ Int.cast_zero Int.cast_one])
    (fun x hx => by
      obtain ⟨n, φ, hn, hφ, h⟩ := (hD x).1 hx
      refine (comm_of_smul hn ?_).symm
      rw [Nat.cast_smul_eq_nsmul, h, ← map_int_mul, ← map_int_mul, hC.2 φ hφ])
    hJ (by rw [map_rat_int]; exact hCJ)
    (fun x hx => by
      obtain ⟨n, φ, hn, hφ, h⟩ := (hD x).1 hx
      refine comm_of_smul hn ?_
      rw [← map_int_of_smul h]
      exact hrJ φ hφ)
  refine ⟨?_, fun ℓ _ ψ n d' t ht => ?_⟩
  ·
    obtain ⟨-, -, g, hg', hm⟩ := h₇ K P α m d hα hcomp hd
    have hgg : g = Λ.g := by
      have h := hg'.symm.trans Λ.dim
      exact_mod_cast h
    rw [← (hrank _).1 hd] at hdvd
    obtain ⟨w, hw⟩ := hdvd
    subst hgg
    have hne : d * Module.finrank ℚ P.E ≠ 0 := fun h => by
      rw [Nat.mul_assoc, h, mul_zero] at hm
      omega
    refine ⟨w, mul_right_cancel₀ hne ?_⟩
    rw [← Nat.mul_assoc, ← hm]
    conv_lhs => rw [hw]
    ring
  ·
    obtain ⟨hd', -, T, j, hj, hjt, hrange⟩ := ht
    obtain ⟨e, he, he'⟩ := hT ℓ T
    obtain ⟨U₀, V₀, hUV₀, hVU₀, hind, hρ⟩ := exists_matrices Λ T c C e he he'
    set f := algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) with hf
    set U := U₀.map f with hU
    set V := V₀.map f with hV
    have hUV : U * V = 1 := by rw [hU, hV, ← Matrix.map_mul, hUV₀]; simp
    have hVU : V * U = 1 := by rw [hU, hV, ← Matrix.map_mul, hVU₀]; simp
    have hUVy : ∀ y, U *ᵥ (V *ᵥ y) = y := fun y => by rw [Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]
    have hVUy : ∀ y, V *ᵥ (U *ᵥ y) = y := fun y => by rw [Matrix.mulVec_mulVec, hVU, Matrix.one_mulVec]
    have hmap : ∀ X : Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℤ,
        (U₀ * X.map (Int.cast : ℤ → ℚ_[ℓ]) * V₀).map f = U * X.map (Int.cast : ℤ → PadicAlgCl ℓ) * V := fun X => by
      have h : (X.map (Int.cast : ℤ → ℚ_[ℓ])).map f = X.map Int.cast := by
        ext i i'
        simp
      rw [Matrix.map_mul, Matrix.map_mul, h]
    refine h₂ P.E (PadicAlgCl ℓ) _ n d' z ψ (C.map Int.cast) (t c).val (Matrix.toLin' V ∘ₗ j) hd' ?_ ?_ (fun x => ?_) fun a => ?_
    · intro x y h
      simp only [LinearMap.comp_apply, Matrix.toLin'_apply] at h
      apply hj
      rw [← hUVy (j x), h, hUVy]
    · ext y
      rw [mem_part P Λ z hz hz']
      have h : y ∈ LinearMap.range (Matrix.toLin' V ∘ₗ j) ↔ U *ᵥ y ∈ Set.range j := by
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x, by simp only [LinearMap.comp_apply, Matrix.toLin'_apply, hUVy]⟩
        · rintro ⟨x, hx⟩
          exact ⟨x, by simp only [LinearMap.comp_apply, Matrix.toLin'_apply, hx, hVUy]⟩
      rw [h, hrange]
      have key : ∀ e : P.A.Centre, (U₀ * (Λ.r e.1).map (Int.cast : ℤ → ℚ_[ℓ]) * V₀).map f *ᵥ (U *ᵥ y) =
          U *ᵥ ((Λ.r e.1).map (Int.cast : ℤ → PadicAlgCl ℓ) *ᵥ y) := fun e => by
        rw [hmap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVUy]
      constructor
      · intro H e
        have h' := congrArg (V *ᵥ ·) (H e _ (hind e.1 e.2.1))
        simpa only [key, Matrix.mulVec_smul, hVUy] using h'
      · intro H e M hM
        rw [(h₃ K ℓ P.A P.A T T e.1 e.2.1).1.unique hM (hind e.1 e.2.1), key, H, Matrix.mulVec_smul]
    · simp only [LinearMap.comp_apply, Matrix.toLin'_apply]
      rw [hjt, hρ, hmap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVUy]
    · have h := congrArg (Rat.castHom (PadicAlgCl ℓ)) (htr (z a) ((hzc _).1 ⟨a, rfl⟩).1)
      rw [map_zero] at h
      rw [← map_rat_int, ← Matrix.map_mul, ← h]
      exact (AddMonoidHom.map_trace (Rat.castHom (PadicAlgCl ℓ)) _).symm

end MainClauses.AbelianCuspForms
