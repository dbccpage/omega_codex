import Gln.Results.Clauses.AbelianVarieties.Statements.InfinitePlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open Matrix

namespace IInvolution

theorem trace_eq_zero {N : ℕ} (M J : Matrix (Fin N) (Fin N) ℝ) (hJ : J * J = -1) (h : M * J = -(J * M)) : M.trace = 0 := by
  have h₁ : (M * J * J).trace = -M.trace := by rw [mul_assoc, hJ, mul_neg, mul_one, trace_neg]
  have h₂ : (M * J * J).trace = (J * M * J).trace := by rw [trace_mul_comm, mul_assoc]
  have h₃ : (M * J * J).trace = -(J * M * J).trace := by rw [h, neg_mul, trace_neg]
  linarith

theorem finrank_dvd {A V : Type} [Ring A] [Nontrivial A] [Algebra ℚ A] [AddCommGroup V] [Module ℚ V] (hA : ∀ x : A, IsUnit x ∨ x = 0)
    (f : A →ₐ[ℚ] Module.End ℚ V) (W : Submodule ℚ V) (hW : ∀ a, ∀ w ∈ W, f a w ∈ W) : Module.finrank ℚ A ∣ Module.finrank ℚ W := by
  let _ : DivisionRing A := DivisionRing.ofIsUnitOrEqZero hA
  let _ : Module A V := Module.compHom V f.toRingHom
  have : IsScalarTower ℚ A V := ⟨fun q a v => by
    change f (q • a) v = q • f a v
    rw [map_smul, LinearMap.smul_apply]⟩
  let W' : Submodule A V := { W.toAddSubmonoid with smul_mem' := fun a w hw => hW a w hw }
  exact ⟨Module.finrank A W', (Module.finrank_mul_finrank ℚ A W').symm⟩

theorem trace_copies {k : Type} [Field k] {n d : ℕ} (s : Matrix (Fin n) (Fin n) k) :
    LinearMap.trace k (Fin d → Fin n → k) (LinearMap.pi fun a => Matrix.toLin' s ∘ₗ LinearMap.proj a) = d * s.trace := by
  have h : (LinearMap.pi fun a => Matrix.toLin' s ∘ₗ LinearMap.proj a : (Fin d → Fin n → k) →ₗ[k] (Fin d → Fin n → k)) =
      ∑ a, LinearMap.single k (fun _ => Fin n → k) a ∘ₗ (Matrix.toLin' s ∘ₗ LinearMap.proj a) := by
    refine LinearMap.ext fun x => funext fun b => ?_
    simp [LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]
  rw [h, map_sum]
  have h' (a : Fin d) : LinearMap.trace k (Fin d → Fin n → k)
      (LinearMap.single k (fun _ => Fin n → k) a ∘ₗ (Matrix.toLin' s ∘ₗ LinearMap.proj a)) = s.trace := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.proj_comp_single_same, LinearMap.comp_id, Matrix.trace_toLin'_eq]
  simp [h']

end IInvolution
open IInvolution

theorem involution : St_involution := by
  intro g D C J hD hC hCD hJ hCJ hDJ
  have htr : ∀ x ∈ D, (C * x).trace = 0 := by
    intro x hx
    have h := trace_eq_zero ((C * x).map (Rat.castHom ℝ)) J hJ (by
      rw [Matrix.map_mul, mul_assoc, hDJ x hx, ← mul_assoc, hCJ, neg_mul, mul_assoc])
    rw [← AddMonoidHom.map_trace] at h
    exact (Rat.castHom ℝ).injective (by rw [map_zero]; exact h)
  refine ⟨?_, htr⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact dvd_zero _
  have : Nonempty (Fin (2 * g)) := ⟨⟨0, by omega⟩⟩
  have hinv : ∀ x : D, IsUnit x ∨ x = 0 := by
    intro x
    by_cases h0 : x = 0
    · exact .inr h0
    obtain ⟨y, hy, hxy⟩ := hD x x.2 fun h => h0 (Subtype.ext h)
    exact .inl ⟨⟨x, ⟨y, hy⟩, Subtype.ext hxy, Subtype.ext (mul_eq_one_comm.1 hxy)⟩, rfl⟩
  set P : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ := (1 / 2 : ℚ) • (1 + C) with hP
  have hPP : P * P = P := by
    rw [hP, smul_mul_smul_comm, add_mul, mul_add, mul_add, hC, one_mul, one_mul, mul_one]
    module
  have hPt : P.trace = g := by
    have := htr 1 D.one_mem
    rw [mul_one] at this
    rw [hP, trace_smul, trace_add, this, trace_one]
    simp
  have hid : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P ∘ₗ Matrix.toLin' P = _
    rw [← Matrix.toLin'_mul, hPP]
  have hrank : Module.finrank ℚ (LinearMap.range (Matrix.toLin' P)) = g := by
    have h := (LinearMap.IsIdempotentElem.isProj_range _ hid).trace
    rw [Matrix.trace_toLin'_eq, hPt] at h
    exact_mod_cast h.symm
  refine (finrank_dvd hinv ((Matrix.toLinAlgEquiv' : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ ≃ₐ[ℚ] _).toAlgHom.comp D.val) _ ?_).trans hrank.dvd
  rintro x _ ⟨v, rfl⟩
  refine ⟨x.1 *ᵥ v, ?_⟩
  have hx : P * x.1 = x.1 * P := by
    rw [hP, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hCD x x.2]
  change P *ᵥ (x.1 *ᵥ v) = x.1 *ᵥ (P *ᵥ v)
  rw [mulVec_mulVec, mulVec_mulVec, hx]

theorem part_trace (h₁ : St_eigenspaces) : St_part_trace := by
  intro E k _ _ _ _ _ N n d z ψ u s j hd hj hr hu htr
  obtain ⟨π, -, hmul, -, hπ⟩ := (h₁ E k N z).2
  obtain ⟨hspan, hpart⟩ := hπ ψ
  have h0 : (u * π ψ).trace = 0 := by
    refine Submodule.span_induction (p := fun w _ => (u * w).trace = 0) ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨a, rfl⟩
      exact htr a
    · simp
    · intro x y _ _ hx hy
      rw [mul_add, trace_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [mul_smul_comm, trace_smul, hx, smul_zero]
  obtain ⟨q, hq⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hj)
  have hq' (x) : q (j x) = x := LinearMap.congr_fun hq x
  set l := q ∘ₗ Matrix.toLin' (π ψ) with hl
  have hjl (y) : j (l y) = π ψ *ᵥ y := by
    have hy : π ψ *ᵥ y ∈ LinearMap.range j := by
      rw [hr, hpart, mulVec_mulVec, hmul, ite_eq_left rfl]
    obtain ⟨x, hx⟩ := hy
    change j (q (π ψ *ᵥ y)) = _
    rw [← hx, hq']
  have hlj : l ∘ₗ j = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    change q (π ψ *ᵥ j x) = x
    rw [(hpart _).1 (hr ▸ LinearMap.mem_range_self j x), hq']
  set S : (Fin d → Fin n → k) →ₗ[k] (Fin d → Fin n → k) := LinearMap.pi fun a => Matrix.toLin' s ∘ₗ LinearMap.proj a with hS
  have hfac : Matrix.toLin' (u * π ψ) = (j ∘ₗ S) ∘ₗ l := by
    refine LinearMap.ext fun y => ?_
    change (u * π ψ) *ᵥ y = j fun a => s *ᵥ l y a
    rw [hu, hjl, mulVec_mulVec]
  rw [← Matrix.trace_toLin'_eq, hfac, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hlj, LinearMap.id_comp, hS, trace_copies] at h0
  exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 hd.ne')

end MainClauses.AbelianCuspForms
