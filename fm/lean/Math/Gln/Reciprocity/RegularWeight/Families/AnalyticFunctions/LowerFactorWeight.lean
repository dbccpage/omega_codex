import Mathlib
section

noncomputable section
namespace ChangeOfWeight.LoFn

variable {F : Type} [Field F] {O : Subring F}

def UpForm (ϖ : O) (x : F) : Prop := ∃ u : Oˣ, ∃ k : ℕ, x = ((u : O) : F) * (ϖ : F) ^ k

theorem upForm_mul {ϖ : O} {x y : F} (hx : UpForm ϖ x) (hy : UpForm ϖ y) : UpForm ϖ (x * y) := by
  obtain ⟨u, k, rfl⟩ := hx
  obtain ⟨u', k', rfl⟩ := hy
  exact ⟨u * u', k + k', by push_cast; ring⟩

theorem upForm_one (ϖ : O) : UpForm ϖ (1 : F) := ⟨1, 0, by simp⟩

theorem upForm_pow (ϖ : O) (k : ℕ) : UpForm ϖ ((ϖ : F) ^ k) := ⟨1, k, by simp⟩

theorem upForm_unit (ϖ : O) (u : Oˣ) : UpForm ϖ ((u : O) : F) := ⟨u, 0, by simp⟩

theorem upForm_aux {ϖ : O} (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) {u u' : Oˣ} {k k' : ℕ}
    (hk : k ≤ k') (h : ((u : O) : F) * (ϖ : F) ^ k = ((u' : O) : F) * (ϖ : F) ^ k') : u = u' ∧ k = k' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : ((u : O) : F) = ((u' : O) : F) * (ϖ : F) ^ d := by
    have hp : (ϖ : F) ^ k ≠ 0 := pow_ne_zero _ hϖ
    apply mul_right_cancel₀ hp
    rw [h, pow_add]; ring
  have h2 : (u : O) = u' * ϖ ^ d := by
    apply Subtype.ext
    simpa using h1
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨Units.ext ?_, rfl⟩
    simpa using h2
  · exfalso
    have : IsUnit ((u' : O) * ϖ ^ d) := h2 ▸ u.isUnit
    exact hu ((isUnit_pow_iff (Nat.pos_iff_ne_zero.1 hd)).1 (isUnit_of_mul_isUnit_right this))

theorem upForm_uniq {ϖ : O} (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) {u u' : Oˣ} {k k' : ℕ}
    (h : ((u : O) : F) * (ϖ : F) ^ k = ((u' : O) : F) * (ϖ : F) ^ k') : u = u' ∧ k = k' := by
  rcases le_total k k' with hk | hk
  · exact upForm_aux hϖ hu hk h
  · obtain ⟨h1, h2⟩ := upForm_aux hϖ hu hk h.symm
    exact ⟨h1.symm, h2.symm⟩

variable {A : Type} [CommRing A]

open scoped Classical in
def kapExt (ϖ : O) (κ : Oˣ →* Aˣ) (x : F) : Aˣ :=
  if h : UpForm ϖ x then κ h.choose else 1

theorem kapExt_eq {ϖ : O} (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) (κ : Oˣ →* Aˣ) (u : Oˣ) (k : ℕ) :
    kapExt ϖ κ (((u : O) : F) * (ϖ : F) ^ k) = κ u := by
  have h : UpForm ϖ (((u : O) : F) * (ϖ : F) ^ k) := ⟨u, k, rfl⟩
  rw [kapExt, dif_pos h]
  obtain ⟨k', hk'⟩ := h.choose_spec
  rw [(upForm_uniq hϖ hu hk').1.symm]

theorem kapExt_mul {ϖ : O} (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) (κ : Oˣ →* Aˣ) {x y : F}
    (hx : UpForm ϖ x) (hy : UpForm ϖ y) : kapExt ϖ κ (x * y) = kapExt ϖ κ x * kapExt ϖ κ y := by
  obtain ⟨u, k, rfl⟩ := hx
  obtain ⟨u', k', rfl⟩ := hy
  have : ((u : O) : F) * (ϖ : F) ^ k * (((u' : O) : F) * (ϖ : F) ^ k') =
      (((u * u' : Oˣ) : O) : F) * (ϖ : F) ^ (k + k') := by push_cast; ring
  rw [this, kapExt_eq hϖ hu, kapExt_eq hϖ hu, kapExt_eq hϖ hu, map_mul]

theorem kapExt_pow {ϖ : O} (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) (κ : Oˣ →* Aˣ) (k : ℕ) :
    kapExt ϖ κ ((ϖ : F) ^ k) = 1 := by
  have := kapExt_eq hϖ hu κ 1 k
  simpa using this

theorem kapExt_unit {ϖ : O} (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) (κ : Oˣ →* Aˣ) (u : Oˣ) :
    kapExt ϖ κ ((u : O) : F) = κ u := by
  have := kapExt_eq hϖ hu κ u 0
  simpa using this

open scoped Classical in
def upart (ϖ : O) (x : F) : Oˣ := if h : UpForm ϖ x then h.choose else 1

theorem upart_eq {ϖ : O} (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) (u : Oˣ) (k : ℕ) :
    upart ϖ (((u : O) : F) * (ϖ : F) ^ k) = u := by
  have h : UpForm ϖ (((u : O) : F) * (ϖ : F) ^ k) := ⟨u, k, rfl⟩
  rw [upart, dif_pos h]
  obtain ⟨k', hk'⟩ := h.choose_spec
  exact ((upForm_uniq hϖ hu hk').1).symm

theorem upart_mul {ϖ : O} (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) {x y : F}
    (hx : UpForm ϖ x) (hy : UpForm ϖ y) : upart ϖ (x * y) = upart ϖ x * upart ϖ y := by
  obtain ⟨u, k, rfl⟩ := hx
  obtain ⟨u', k', rfl⟩ := hy
  have : ((u : O) : F) * (ϖ : F) ^ k * (((u' : O) : F) * (ϖ : F) ^ k') =
      (((u * u' : Oˣ) : O) : F) * (ϖ : F) ^ (k + k') := by push_cast; ring
  rw [this, upart_eq hϖ hu, upart_eq hϖ hu, upart_eq hϖ hu]

theorem upart_one {ϖ : O} (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) : upart ϖ (1 : F) = 1 := by
  have := upart_eq hϖ hu 1 0
  simpa using this

end ChangeOfWeight.LoFn
end
end
section

noncomputable section
namespace ChangeOfWeight.LoCm

section
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A]

theorem dual_finite [IsNoetherianRing A] (V : Type) [AddCommGroup V] [Module O V] [Module.Finite O V] :
    Module.Finite A (V →ₗ[O] A) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' O V
  let φ : (V →ₗ[O] A) →ₗ[A] ((Fin n → O) →ₗ[O] A) :=
    { toFun := fun μ => μ.comp π
      map_add' := fun μ ν => LinearMap.add_comp π ν μ
      map_smul' := fun a μ => by ext x; simp }
  have hφ : Function.Injective φ := fun μ ν h => by
    ext v
    obtain ⟨x, rfl⟩ := hπ v
    exact LinearMap.congr_fun h x
  exact Module.Finite.of_injective φ hφ
end

theorem quot_finite {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Finite (IsLocalRing.ResidueField A)] (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (i : ℕ) : Finite (M ⧸ (IsLocalRing.maximalIdeal A ^ i • ⊤ : Submodule A M)) := by
  have h1 : Finite (A ⧸ IsLocalRing.maximalIdeal A) :=
    (inferInstance : Finite (IsLocalRing.ResidueField A))
  have h2 : Finite (A ⧸ IsLocalRing.maximalIdeal A ^ i) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian _) i
  have h3 : Finite (M ⧸ (⊤ : Submodule A M)) := by
    have : Subsingleton (M ⧸ (⊤ : Submodule A M)) := Submodule.Quotient.subsingleton_iff.2 rfl
    exact Finite.of_subsingleton
  exact Submodule.finite_quotient_smul _ (Module.Finite.fg_top)

end ChangeOfWeight.LoCm
end
end
