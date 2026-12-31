import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Statements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open Matrix

variable {R K ι κ : Type} [CommRing R] [Field K] [Fintype κ] [DecidableEq κ]

theorem exists_minor (a : ι → κ → R) (φ : R →+* K) : ∃ (B : Matrix κ κ R) (T : Set κ), φ B.det ≠ 0 ∧
    (∀ j ∈ T, B j ∈ Set.range a) ∧ ∀ q : κ → K, (∀ j ∈ T, (φ ∘ B j) ⬝ᵥ q = 0) → ∀ i, (φ ∘ a i) ⬝ᵥ q = 0 := by
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent K (Set.range fun i => φ ∘ a i)
  have hs : LinearIndepOn K id b := hli
  have hst : b ⊆ Set.range fun v : κ → R => φ ∘ v := fun x hx => by
    obtain ⟨i, rfl⟩ := hb hx
    exact ⟨a i, rfl⟩
  have ht : ⊤ ≤ Submodule.span K (Set.range fun v : κ → R => φ ∘ v) := by
    rw [← (Pi.basisFun K κ).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨Pi.single k 1, funext fun j => ?_⟩
    simp [Pi.single_apply, apply_ite φ]
  let β := Module.Basis.extendLe hs hst ht
  let e := (Pi.basisFun K κ).indexEquiv β
  have hch : ∀ j, ∃ v : κ → R, φ ∘ v = β (e j) ∧ (β (e j) ∈ b → v ∈ Set.range a) := fun j => by
    by_cases h : β (e j) ∈ b
    · obtain ⟨i, hi⟩ := hb h
      exact ⟨a i, hi, fun _ => ⟨i, rfl⟩⟩
    · obtain ⟨v, hv⟩ := Module.Basis.extendLe_subset hs hst ht ⟨e j, rfl⟩
      exact ⟨v, hv, fun h' => absurd h' h⟩
  choose B hB hB' using hch
  refine ⟨Matrix.of B, {j | β (e j) ∈ b}, ?_, hB', fun q hq i => ?_⟩
  · have : LinearIndependent K ((Matrix.of B).map φ).row := by
      have h := β.linearIndependent.comp e e.injective
      convert h using 1
      exact funext hB
    rw [linearIndependent_rows_iff_isUnit, isUnit_iff_isUnit_det] at this
    rw [RingHom.map_det]
    exact this.ne_zero
  · have hi : φ ∘ a i ∈ Submodule.span K b := hsp ▸ Submodule.subset_span ⟨i, rfl⟩
    refine Submodule.span_induction (p := fun x _ => x ⬝ᵥ q = 0) (fun x hx => ?_) (zero_dotProduct q)
      (fun x y _ _ hx hy => by rw [add_dotProduct, hx, hy, add_zero])
      (fun c x _ hx => by rw [smul_dotProduct, hx, smul_zero]) hi
    obtain ⟨y, rfl⟩ := Module.Basis.subset_extendLe hs hst ht hx
    obtain ⟨j, rfl⟩ := e.surjective y
    have := hq j hx
    rwa [show φ ∘ Matrix.of B j = _ from hB j] at this

theorem row_dot_adjugate (B : Matrix κ κ R) (φ : R →+* K) (k j : κ) :
    (φ ∘ B k) ⬝ᵥ (φ ∘ fun l => B.adjugate l j) = if k = j then φ B.det else 0 := by
  have := congrArg (fun A => φ (A k j)) B.mul_adjugate
  simpa [mul_apply, dotProduct, one_apply, apply_ite φ] using this

theorem finrank_comap_mulVecLin (A : Matrix κ κ K) (h : A.det ≠ 0) (W : Submodule K (κ → K)) :
    Module.finrank K (W.comap A.mulVecLin) = Module.finrank K W := by
  have hA : IsUnit A := (isUnit_iff_isUnit_det A).2 h.isUnit
  let e : (κ → K) ≃ₗ[K] (κ → K) := LinearEquiv.ofBijective A.mulVecLin
    ⟨mulVec_injective_iff_isUnit.2 hA, mulVec_surjective_iff_isUnit.2 hA⟩
  exact (e.ofSubmodule' W).finrank_eq

theorem lCramer_of : LCramer := by
  intro R K ι κ _ _ _ a c φ₀ ⟨q₀, hq₀, hc⟩
  classical
  obtain ⟨B, T, hdet, hT, hrow⟩ := exists_minor a φ₀
  let W : Submodule K (κ → K) := Submodule.pi T fun _ => ⊥
  have hW (φ : R →+* K) (q : κ → K) : q ∈ W.comap (B.map φ).mulVecLin ↔ ∀ j ∈ T, (φ ∘ B j) ⬝ᵥ q = 0 := Iff.rfl
  have hle (φ : R →+* K) : LinearMap.ker ((Matrix.of a).map φ).mulVecLin ≤ W.comap (B.map φ).mulVecLin := fun q hq =>
    (hW φ q).2 fun j hj => by
      obtain ⟨i, hi⟩ := hT j hj
      rw [← hi]
      exact congrFun (LinearMap.mem_ker.1 hq) i
  have hge : W.comap (B.map φ₀).mulVecLin ≤ LinearMap.ker ((Matrix.of a).map φ₀).mulVecLin := fun q hq =>
    LinearMap.mem_ker.2 (funext (hrow q ((hW φ₀ q).1 hq)))
  have hrk (φ : R →+* K) (h : φ B.det ≠ 0) : Module.finrank K (W.comap (B.map φ).mulVecLin) = Module.finrank K W :=
    finrank_comap_mulVecLin _ (by rwa [RingHom.map_det] at h) W
  obtain ⟨j, hj, hcj⟩ : ∃ j ∉ T, φ₀ (c ⬝ᵥ fun l => B.adjugate l j) ≠ 0 := by
    by_contra! H
    have h0 := (hW φ₀ q₀).1 (hle φ₀ (LinearMap.mem_ker.2 hq₀))
    have h1 : B.adjugate.map φ₀ *ᵥ (B.map φ₀ *ᵥ q₀) = φ₀ B.det • q₀ := by
      rw [mulVec_mulVec, ← Matrix.map_mul, adjugate_mul]
      ext k
      simp [mulVec, dotProduct, one_apply, apply_ite φ₀]
    have h2 : (φ₀ ∘ c) ⬝ᵥ (B.adjugate.map φ₀ *ᵥ (B.map φ₀ *ᵥ q₀)) = 0 := by
      rw [dotProduct_mulVec]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ T
      · exact mul_eq_zero_of_right _ (h0 k hk)
      · refine mul_eq_zero_of_left ?_ _
        simpa [vecMul, dotProduct] using H k hk
    rw [h1, dotProduct_smul, smul_eq_mul] at h2
    exact mul_ne_zero hdet hc h2
  refine ⟨B.det, fun l => B.adjugate l j, hdet, hcj, fun φ hφ hr => ?_⟩
  have heq := Submodule.eq_of_le_of_finrank_le (hle φ)
    ((hrk φ hφ).trans (hrk φ₀ hdet).symm ▸ (Submodule.finrank_mono hge).trans hr)
  have : (φ ∘ fun l => B.adjugate l j) ∈ W.comap (B.map φ).mulVecLin := (hW φ _).2 fun k hk => by
    rw [row_dot_adjugate, if_neg]
    rintro rfl
    exact hj hk
  rw [← heq] at this
  exact LinearMap.mem_ker.1 this

end AbelianMotives.ClassicalResults₂.Cv
