import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps
import Gln.Results.Clauses.AbelianVarieties.TateModules.PowerTraces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Filter Matrix Polynomial
open scoped Classical

namespace VTraces

theorem toRep_apply {G k : Type} [Group G] [Field k] {n : ℕ} (r : G →* GL (Fin n) k) (g : G) : toRep r g = Matrix.toLin' (r g).val := rfl

theorem exists_conj {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {A : AbelianVariety K} (Λ : HomologyLattice A) (T : Tate ℓ A) :
    ∃ (C : Matrix (Fin T.N) (Fin (2 * Λ.g)) ℚ_[ℓ]) (C' : Matrix (Fin (2 * Λ.g)) (Fin T.N) ℚ_[ℓ]), C * C' = 1 ∧ C' * C = 1 ∧
      ∀ φ, IsMonHom φ → T.Induces T φ (C * (Λ.r φ).map (Int.cast : ℤ → ℚ_[ℓ]) * C') := by
  obtain ⟨-, e, he⟩ := (Λ.tate ℓ).2 T
  refine ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_, fun φ hφ x => ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · have := he φ hφ (e.symm x)
    rw [e.apply_symm_apply] at this
    rw [← this, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    rfl

end VTraces
open VTraces

theorem power_traces (hW : Weil) (h₁ : St_coordinates) (h₂ : St_lattice) (h₃ : St_induced) (h₄ : St_centre_field) (h₅ : St_eigenspaces)
    (h₆ : St_index) (h₇ : St_constituent) (h₈ : St_constituent_unique) : St_power_traces := by
  intro K _ _ P
  obtain ⟨Λ⟩ := h₂ K P.A
  obtain ⟨hE, z, hz, hu, -⟩ := (h₄ K).1 P Λ
  obtain ⟨-, ⟨d₀, hd₀, -⟩, -⟩ := h₆ K P
  filter_upwards [hW K P.A] with v ⟨W, τ, hsize, hv⟩
  have hb : ∀ i : ℕ, ∃ c : P.E, (∃ c', ∀ e : P.A.Centre, Algebra.trace ℚ P.E (P.toImageField e * c') = τ e.1 i) →
      ∀ e : P.A.Centre, Algebra.trace ℚ P.E (P.toImageField e * c) = τ e.1 i := fun i => by
    by_cases h : ∃ c', ∀ e : P.A.Centre, Algebra.trace ℚ P.E (P.toImageField e * c') = τ e.1 i
    · exact h.imp fun _ hc _ => hc
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hb
  refine ⟨fun i => c i / d₀, W, hsize, fun ℓ _ hℓ ψ n d t ht => ?_⟩
  obtain ⟨n₀, t₀, ht₀, -⟩ := h₇ K ℓ P ψ d₀ hd₀
  obtain rfl : d = d₀ := ((h₈ K ℓ P.A _ n₀ n d₀ t₀ t ht₀).1 d ht).1
  obtain ⟨hd, -, T, j, hj, hjt, hjr⟩ := ht
  obtain ⟨S, hS⟩ := (h₁ K ℓ P.A).1 T
  obtain ⟨hin, hfr⟩ := hv ℓ T.N _ S hℓ
  let j₀ : (Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] (Fin T.N → PadicAlgCl ℓ) := j ∘ₗ LinearMap.pi fun _ => LinearMap.id
  have hj₀ : Function.Injective j₀ := fun x y h => congrFun (hj h) ⟨0, hd⟩
  have hj₀t : ∀ σ x, j₀ ((t σ).val *ᵥ x) = (T.ρ σ).val.map (algebraMap _ _) *ᵥ j₀ x := fun σ x => hjt σ fun _ => x
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
  · have h1 : (T.ρ σ).val = 1 := Matrix.toLin'.injective (by rw [← toRep_apply, hin σ hσ, Matrix.toLin'_one]; rfl)
    refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun x => hj₀ ?_))
    rw [Matrix.toLin'_apply, hj₀t, h1, Matrix.map_one _ (map_zero _) (map_one _)]
    simp
  obtain ⟨hchar, htr⟩ := hfr σ hσ
  rw [toRep_apply, Matrix.charpoly_toLin'] at hchar
  refine ⟨monic_of_injective (Int.castRingHom ℚ_[ℓ]).injective_int (hchar ▸ Matrix.charpoly_monic _), ?_, fun i => ?_⟩
  · have := charpoly_dvd _ _ j₀ hj₀ (hj₀t σ)
    rwa [Matrix.charpoly_map, hchar, Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)] at this
  obtain ⟨C, C', hC, hC', hind⟩ := exists_conj Λ T
  have hmap : ∀ e : P.A.Centre, (C * (Λ.r e.1).map (Int.cast : ℤ → ℚ_[ℓ]) * C').map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) =
      C.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * (z (P.toImageField e)).map (Rat.castHom (PadicAlgCl ℓ)) * C'.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := fun e => by
    rw [Matrix.map_mul, Matrix.map_mul, hz]
    congr 2
  obtain ⟨h1, h2⟩ := part_trace h₅ z P.toImageField hu (C.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))) (C'.map (algebraMap _ _))
    (by rw [← Matrix.map_mul, hC, Matrix.map_one _ (map_zero _) (map_one _)])
    (by rw [← Matrix.map_mul, hC', Matrix.map_one _ (map_zero _) (map_one _)])
    ((T.ρ (σ ^ i)).val.map (algebraMap _ _)) (fun e => τ e.1 i)
    (fun e => by
      have := htr e.1 (Matrix.toLin' (C * (Λ.r e.1).map (Int.cast : ℤ → ℚ_[ℓ]) * C')) i e.2.1 fun a => by
        rw [hS, hS, Matrix.toLin'_apply, hind e.1 e.2.1 a]
      rw [← map_pow, toRep_apply, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq] at this
      rw [← hmap, ← Matrix.map_mul, ← AddMonoidHom.map_trace, this, map_intCast])
    ψ (t (σ ^ i)).val j hj (hjt _)
    (fun y => (hjr y).trans (forall_congr' fun e => by
      rw [← hmap]
      exact ⟨fun H => H _ (hind e.1 e.2.1), fun H M hM => by
        rw [(h₃ K ℓ P.A P.A T T e.1 e.2.1).1.unique hM (hind e.1 e.2.1)]; exact H⟩))
  have hd' : (d : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  rw [map_div₀, map_natCast, ← h2 _ (hc i h1), map_pow, Units.val_pow_eq_pow_val, mul_div_cancel_left₀ _ hd']

end MainClauses.AbelianCuspForms
