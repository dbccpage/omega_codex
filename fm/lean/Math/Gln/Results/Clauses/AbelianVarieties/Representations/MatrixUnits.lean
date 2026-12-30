import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open Matrix TensorProduct
open scoped Classical

namespace AUnits

theorem core (E k D M : Type) [Field E] [Field k] [IsAlgClosed k] [Algebra E k] [Ring D] [Algebra E D] [FiniteDimensional E D] [Ring M] [Algebra k M]
    (hs : IsSimpleRing (k ⊗[E] D)) (d : ℕ) (hd : Module.finrank E D = d ^ 2) (f : D →+* M) (π : M) (hπ : π * π = π) (hc : ∀ x, π * f x = f x * π)
    (hE : ∀ a, π * f (algebraMap E D a) = algebraMap E k a • π) :
    0 < d ∧ ∃ u : Fin d → Fin d → M, (∀ a b c e, u a b * u c e = if b = c then u a e else 0) ∧
      (∀ a b, u a b ∈ Submodule.span k (Set.range fun x => π * f x)) ∧ ∑ a, u a a = π ∧
      ∀ x, π * f x ∈ Submodule.span k (Set.range fun p : Fin d × Fin d => u p.1 p.2) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed k (k ⊗[E] D)
  have hnd : n = d := by
    have h := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_baseChange, hd, Module.finrank_matrix] at h
    simp only [Fintype.card_fin, Module.finrank_self, mul_one] at h
    exact (Nat.pow_left_injective two_ne_zero (by simpa [sq] using h)).symm
  subst hnd
  let g : k →+ D →+ M := AddMonoidHom.mk'
    (fun c => AddMonoidHom.mk' (fun x => c • (π * f x)) fun x y => by simp [mul_add])
    fun c c' => by ext x; simp [add_smul]
  have hg : ∀ (a : E) (c : k) (x : D), g (a • c) x = g c (a • x) := fun a c x => by
    change (a • c) • (π * f x) = c • (π * f (a • x))
    rw [Algebra.smul_def a x, map_mul, ← mul_assoc, hE, smul_mul_assoc, smul_smul, Algebra.smul_def a c, mul_comm]
  let F₀ : k ⊗[E] D →+ M := TensorProduct.liftAddHom g hg
  have hF₀ : ∀ c x, F₀ (c ⊗ₜ x) = c • (π * f x) := fun c x => TensorProduct.liftAddHom_tmul g hg c x
  let F : k ⊗[E] D →ₗ[k] M :=
    { F₀ with
      map_smul' := fun c t => by
        change F₀ (c • t) = c • F₀ t
        induction t with
        | tmul c' x => rw [TensorProduct.smul_tmul', hF₀, hF₀, smul_eq_mul, smul_smul]
        | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, smul_add] }
  have hF : ∀ c x, F (c ⊗ₜ x) = c • (π * f x) := hF₀
  have hmul : ∀ s t, F (s * t) = F s * F t := fun s t => by
    induction s with
    | add s s' hs hs' => rw [add_mul, map_add, map_add, hs, hs', add_mul]
    | tmul c x =>
      induction t with
      | add t t' ht ht' => rw [mul_add, map_add, map_add, ht, ht', mul_add]
      | tmul c' y =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hF, hF, hF, smul_mul_smul_comm, map_mul, mul_assoc π, ← mul_assoc (f x), ← hc x,
          ← mul_assoc, ← mul_assoc, ← mul_assoc, hπ]
  have hrange : ∀ t, F t ∈ Submodule.span k (Set.range fun x => π * f x) := fun t => by
    induction t with
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul c x => rw [hF]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  refine ⟨Nat.pos_of_ne_zero hn.out, fun a b => F (e.symm (single a b 1)), fun a b c e' => ?_, fun a b => hrange _, ?_, fun x => ?_⟩
  · rw [← hmul, ← map_mul]
    split_ifs with h
    · subst h; rw [single_mul_single_same, mul_one]
    · rw [single_mul_single_of_ne _ _ _ _ h, map_zero, map_zero]
  · rw [← map_sum, ← map_sum, sum_single_one, map_one, Algebra.TensorProduct.one_def, hF, map_one, one_smul, mul_one]
  · have h : π * f x = F (e.symm (e (1 ⊗ₜ x))) := by rw [AlgEquiv.symm_apply_apply, hF, one_smul]
    rw [h, matrix_eq_sum_single (e (1 ⊗ₜ x))]
    simp only [map_sum]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    have : single a b (e (1 ⊗ₜ x) a b) = e (1 ⊗ₜ x) a b • single a b (1 : k) := by rw [smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)

end AUnits

theorem matrix_units (h₁ : St_eigenspaces) (h₂ : St_tensor_simple) : St_matrix_units := by
  intro E k _ _ _ _ _ N d D z ψ hD
  obtain ⟨-, π, -, hππ, hz, hπ⟩ := h₁ E k N z
  obtain ⟨hspan, hpart⟩ := hπ ψ
  have hzD : ∀ a, z a ∈ D ∧ ∀ y ∈ D, z a * y = y * z a := fun a => (hD.centre _).1 ⟨a, rfl⟩
  let z' : E →+* D := (z : E →+* _).codRestrict D fun a => (hzD a).1
  let : Algebra E D := z'.toAlgebra' fun a y => Subtype.ext ((hzD a).2 y y.2)
  have hal : ∀ a : E, ((algebraMap E D a : D) : Matrix (Fin N) (Fin N) ℚ) = z a := fun a => rfl
  have : IsScalarTower ℚ E D := IsScalarTower.of_algebraMap_eq fun q => Subtype.ext (by rw [hal, z.commutes]; rfl)
  have : FiniteDimensional E D := Module.Finite.of_restrictScalars_finite ℚ E D
  have hd : Module.finrank E D = d ^ 2 := by
    have h := Module.finrank_mul_finrank ℚ E D
    rw [hD.dim, mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h
  let : Algebra E k := ψ.toAlgebra
  have hs : IsSimpleRing (k ⊗[E] D) := by
    have : Nonempty (Fin N) := ⟨⟨0, hD.pos⟩⟩
    have : Algebra.IsCentral E D := ⟨fun x hx => by
      obtain ⟨a, ha⟩ := (hD.centre x).2 ⟨x.2, fun y hy => congrArg Subtype.val (Subalgebra.mem_center_iff.1 hx ⟨y, hy⟩).symm⟩
      exact Algebra.mem_bot.2 ⟨a, Subtype.ext ha⟩⟩
    let : DivisionRing D := DivisionRing.ofIsUnitOrEqZero fun x => by
      by_cases hx : x = 0
      · exact Or.inr hx
      · obtain ⟨y, hy, hxy⟩ := hD.inv x x.2 fun h => hx (Subtype.ext h)
        exact Or.inl ⟨⟨x, ⟨y, hy⟩, Subtype.ext hxy, Subtype.ext (mul_eq_one_comm.1 hxy)⟩, rfl⟩
    exact h₂ E k D
  let f : D →+* Matrix (Fin N) (Fin N) k := (Rat.castHom k).mapMatrix.comp D.val.toRingHom
  have hf : ∀ x : D, f x = x.1.map (Rat.castHom k) := fun x => rfl
  have hidem : π ψ * π ψ = π ψ := by rw [hππ, ite_eq_left rfl]
  have hc : ∀ x, π ψ * f x = f x * π ψ := fun x => by
    refine Submodule.span_induction (p := fun w _ => w * f x = f x * w) ?_ (by simp) ?_ ?_ hspan
    · rintro _ ⟨a, rfl⟩
      change f (algebraMap E D a) * f x = f x * f (algebraMap E D a)
      rw [← map_mul, ← map_mul, Algebra.commutes]
    · intro a b _ _ ha hb; rw [add_mul, mul_add, ha, hb]
    · intro c a _ ha; rw [smul_mul_assoc, mul_smul_comm, ha]
  have hE : ∀ a, π ψ * f (algebraMap E D a) = algebraMap E k a • π ψ := fun a => by
    rw [hf, hal, hz, Finset.mul_sum, Finset.sum_eq_single ψ]
    · rw [mul_smul_comm, hidem]; rfl
    · intro φ _ h; rw [mul_smul_comm, hππ, ite_eq_right h.symm, smul_zero]
    · simp
  obtain ⟨hpos, u, hu, hmem, hsum, hx⟩ := AUnits.core E k D _ hs d hd f (π ψ) hidem hc hE
  refine ⟨hpos, u, hu, fun a b => Submodule.span_le.2 ?_ (hmem a b), fun y => by rw [hsum]; exact hpart y,
    fun x hxD => by rw [hsum]; exact ⟨hx ⟨x, hxD⟩, hc ⟨x, hxD⟩⟩⟩
  rintro _ ⟨x, rfl⟩
  refine Submodule.span_induction (p := fun w _ => w * f x ∈ Submodule.span k {w | ∃ x ∈ D, w = x.map (Rat.castHom k)}) ?_ (by simp) ?_ ?_ hspan
  · rintro _ ⟨a, rfl⟩
    change f (algebraMap E D a) * f x ∈ _
    rw [← map_mul]
    exact Submodule.subset_span ⟨_, (algebraMap E D a * x).2, rfl⟩
  · intro a b _ _ ha hb; rw [add_mul]; exact add_mem ha hb
  · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

end MainClauses.AbelianCuspForms
