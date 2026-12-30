import Mathlib

open Matrix

noncomputable section
namespace LocalLanglandsTheory.Reps

theorem burnside {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] (A : Subalgebra ℂ (Module.End ℂ V))
    (h : ∀ W : Submodule ℂ V, (∀ a ∈ A, ∀ y ∈ W, a y ∈ W) → W = ⊥ ∨ W = ⊤) : A = ⊤ := by
  have : IsSimpleModule A V := by
    rw [isSimpleModule_iff]
    refine ⟨fun W => ?_⟩
    rcases h (W.restrictScalars ℂ) (fun a ha y hy => W.smul_mem ⟨a, ha⟩ hy) with h | h
    · left; exact (Submodule.restrictScalars_eq_bot_iff ℂ A V).1 h
    · right; exact (Submodule.restrictScalars_eq_top_iff ℂ A V).1 h
  rw [eq_top_iff]
  intro f _
  let F : Module.End (Module.End A V) V :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c x => by
        obtain ⟨t, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := A) (V := V) ℂ).2 c
        simp }
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := V)
  obtain ⟨r, hr⟩ := jacobson_density F s
  have : f = r.1 := LinearMap.ext_on hs fun x hx => hr x hx
  rw [this]; exact r.2

theorem span_eq_top {G : Type} [Monoid G] {n : ℕ} (hn : 0 < n) (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ y ∈ V, ρ g *ᵥ y ∈ V) → V = ⊥ ∨ V = ⊤) : Submodule.span ℂ (Set.range ρ) = ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let A := Algebra.adjoin ℂ (Set.range ρ)
  have hA := burnside (A.map (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom) fun W hW =>
    h W fun g y hy => hW _ ⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩, rfl⟩ y hy
  have h1 : Subalgebra.toSubmodule A = Submodule.span ℂ (Set.range ρ) := by
    rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]
  rw [← h1, eq_top_iff]
  intro X _
  obtain ⟨Y, hY, hXY⟩ : Matrix.toLinAlgEquiv' X ∈ A.map (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom := by rw [hA]; trivial
  have : Y = X := (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).injective hXY
  exact this ▸ hY

theorem not_sum {G : Type} [Monoid G] {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (σ : G →* Matrix (Fin a) (Fin a) ℂ) (τ : G →* Matrix (Fin b) (Fin b) ℂ)
    (h : ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ y ∈ V, ρ g *ᵥ y ∈ V) → V = ⊥ ∨ V = ⊤)
    (ht : ∀ g, (ρ g).trace = (σ g).trace + (τ g).trace) : False := by
  have hn : n = a + b := by
    have := ht 1
    simp only [map_one, trace_one, Fintype.card_fin] at this
    exact_mod_cast this
  have hs := span_eq_top (by omega) ρ h
  let R := Finsupp.linearCombination ℂ ρ
  let S := (Finsupp.linearCombination ℂ σ).prod (Finsupp.linearCombination ℂ τ)
  have key : ∀ x g, (R x * ρ g).trace = ((S x).1 * σ g).trace + ((S x).2 * τ g).trace := by
    intro x g
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, Prod.fst_add, Prod.snd_add, add_mul, trace_add, hx, hy]; ring
    | single k c => simp [R, S, ← map_mul, ht, mul_add]
  have hk : LinearMap.ker S ≤ LinearMap.ker R := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [ext_iff_trace_mul_right]
    intro Y
    have hY : Y ∈ Submodule.span ℂ (Set.range ρ) := by rw [hs]; trivial
    induction hY using Submodule.span_induction with
    | mem _ hm => obtain ⟨g, rfl⟩ := hm; simp [key, hx]
    | zero => simp
    | add _ _ _ _ h1 h2 => simp only [mul_add, trace_add, h1, h2]
    | smul c _ _ h1 => simp only [Matrix.mul_smul, trace_smul, h1]
  obtain ⟨s, hsR⟩ := R.exists_rightInverse_of_surjective (by rw [Finsupp.range_linearCombination, hs])
  have hi : Function.Injective (S.comp s) := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    have := hk (x := s X) hX
    rw [LinearMap.mem_ker] at this
    rw [← this]; exact (LinearMap.congr_fun hsR X).symm
  have := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at this
  subst hn
  nlinarith [Nat.mul_pos ha hb]

theorem exists_frame {n : ℕ} (V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    ∃ U : Matrix (Fin n) (Fin (Module.finrank ℂ V)) ℂ, Uᴴ * U = 1 ∧ (∀ c, WithLp.toLp 2 (U *ᵥ c) ∈ V) ∧
      (∀ x ∈ V, U *ᵥ (Uᴴ *ᵥ x.ofLp) = x.ofLp) ∧ ∀ x ∈ Vᗮ, Uᴴ *ᵥ x.ofLp = 0 := by
  let e := stdOrthonormalBasis ℂ V
  let U : Matrix (Fin n) (Fin (Module.finrank ℂ V)) ℂ := Matrix.of fun i j => (e j : EuclideanSpace ℂ (Fin n)) i
  have h1 : ∀ (x : EuclideanSpace ℂ (Fin n)) j, (Uᴴ *ᵥ x.ofLp) j = inner ℂ (e j : EuclideanSpace ℂ (Fin n)) x := by
    intro x j
    simp [U, mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  have h2 : ∀ c, WithLp.toLp 2 (U *ᵥ c) = ((∑ j, c j • e j : V) : EuclideanSpace ℂ (Fin n)) := by
    intro c
    ext i
    simp [U, mulVec, dotProduct, mul_comm]
  refine ⟨U, ?_, fun c => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · ext i j
    have := (orthonormal_iff_ite.1 e.orthonormal) i j
    rw [Submodule.coe_inner, ← h1] at this
    rw [one_apply, ← this]
    simp [U, mulVec, dotProduct, mul_apply]
  · rw [h2]; exact Submodule.coe_mem _
  · have := h2 (Uᴴ *ᵥ x.ofLp)
    have h3 := e.sum_repr' ⟨x, hx⟩
    simp only [Submodule.coe_inner] at h3
    simp only [h1] at this
    rw [h3] at this
    exact congrArg WithLp.ofLp this
  · ext j
    rw [h1]; exact Submodule.inner_right_of_mem_orthogonal (Submodule.coe_mem _) hx

theorem exists_frames {n : ℕ} (M : Set (Matrix (Fin n) (Fin n) ℂ)) (hM : ∀ X ∈ M, Xᴴ ∈ M) (V : Submodule ℂ (Fin n → ℂ))
    (hV : ∀ X ∈ M, ∀ y ∈ V, X *ᵥ y ∈ V) (h0 : V ≠ ⊥) (h1 : V ≠ ⊤) :
    ∃ (a b : ℕ) (U : Matrix (Fin n) (Fin a) ℂ) (W : Matrix (Fin n) (Fin b) ℂ), 0 < a ∧ 0 < b ∧ Uᴴ * U = 1 ∧ Wᴴ * W = 1 ∧ U * Uᴴ + W * Wᴴ = 1 ∧
      ∀ X ∈ M, U * (Uᴴ * (X * U)) = X * U ∧ W * (Wᴴ * (X * W)) = X * W := by
  let V' : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := V.comap (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
  have hm : ∀ x, x ∈ V' ↔ x.ofLp ∈ V := fun x => Iff.rfl
  obtain ⟨U, u1, u2, u3, u4⟩ := exists_frame V'
  obtain ⟨W, w1, w2, w3, w4⟩ := exists_frame V'ᗮ
  rw [Submodule.orthogonal_orthogonal] at w4
  refine ⟨_, _, U, W, ?_, ?_, u1, w1, ?_, fun X hX => ⟨?_, ?_⟩⟩
  · rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h
    apply h0
    rw [eq_bot_iff]
    intro y hy
    have : WithLp.toLp 2 y ∈ V' := hy
    rw [h, Submodule.mem_bot] at this
    exact congrArg WithLp.ofLp this
  · rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero, Submodule.orthogonal_eq_bot_iff]
    intro h
    apply h1
    rw [eq_top_iff]
    intro y _
    have : WithLp.toLp 2 y ∈ V' := by rw [h]; trivial
    exact this
  · rw [ext_iff_mulVec]
    intro y
    obtain ⟨p, hp, r, hr, h⟩ := V'.exists_add_mem_mem_orthogonal (WithLp.toLp 2 y)
    have h' : y = p.ofLp + r.ofLp := congrArg WithLp.ofLp h
    rw [h']
    simp only [add_mulVec, ← mulVec_mulVec, mulVec_add, one_mulVec, u3 p hp, u4 r hr, w3 r hr, w4 p hp, mulVec_zero, add_zero, zero_add]
  · rw [ext_iff_mulVec]
    intro c
    simp only [← mulVec_mulVec]
    exact u3 (WithLp.toLp 2 (X *ᵥ (U *ᵥ c))) (hV X hX _ (u2 c))
  · rw [ext_iff_mulVec]
    intro c
    simp only [← mulVec_mulVec]
    refine w3 (WithLp.toLp 2 (X *ᵥ (W *ᵥ c))) ?_
    intro v hv
    have := w2 c (WithLp.toLp 2 (Xᴴ *ᵥ v.ofLp)) (hV _ (hM X hX) _ hv)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this ⊢
    rw [← this]
    simp only [star_mulVec, conjTranspose_conjTranspose]
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

end LocalLanglandsTheory.Reps
