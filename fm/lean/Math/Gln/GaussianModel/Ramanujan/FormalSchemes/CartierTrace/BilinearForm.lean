import Gln.GaussianModel.Ramanujan.FormalSchemes.CartierTrace.Cartier

namespace RamanujanBound.Formal.Trace
open Function MvPowerSeries Module
variable {k : Type} [Field k] {d p N : ℕ} {ι : Type}
local notation "S" => MvPowerSeries (Fin d) k

theorem finrank_add_le {V M E F : Type*} [AddCommGroup V] [AddCommGroup M] [AddCommGroup E] [AddCommGroup F] [Module k V] [Module k M]
    [Module k E] [Module k F] [FiniteDimensional k E] (B : V →ₗ[k] M →ₗ[k] k) (π : M →ₗ[k] E) (ρ : V →ₗ[k] F) (P : Submodule k V) (W : Submodule k M)
    (h : ∀ v ∈ P, ∀ m ∈ W, B v m = 0) (z : ∀ v m, π m = 0 → B v m = 0) (r : ∀ v, (∀ m, B v m = 0) → ρ v = 0) :
    finrank k (P.map ρ) + finrank k (W.map π) ≤ finrank k E := by
  let τ := (W.map π).mkQ ∘ₗ π
  obtain ⟨σ, e⟩ := (ρ.submoduleMap P).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (ρ.submoduleMap_surjective P))
  let Φ := B ∘ₗ P.subtype ∘ₗ σ
  have i : Injective Φ := (injective_iff_map_eq_zero Φ).2 fun v z =>
    (LinearMap.congr_fun e v).symm.trans (Subtype.ext (r _ (LinearMap.congr_fun z)))
  have l : Φ.range ≤ τ.dualMap.range := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro m hm
    obtain ⟨w, hw, e⟩ : π m ∈ W.map π := (Submodule.Quotient.mk_eq_zero _).1 hm
    simpa [Φ, h _ (σ v).2 w hw] using z (σ v) (m - w) (by simp [e])
  rw [← (W.map π).finrank_quotient_add_finrank, ← LinearMap.finrank_range_of_inj i, add_le_add_iff_right]
  exact (Submodule.finrank_mono l).trans (τ.dualMap.finrank_range_le.trans Subspace.dual_finrank_eq.le)

def Small (N : ℕ) (f : S) : Prop := ∀ β : Fin d →₀ ℕ, (∀ i, β i < N) → coeff β f = 0

theorem Small.mul {f : S} (h : Small N f) (g : S) : Small N (g * f) := fun β l => by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun a m => ?_
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 m
  rw [h _ fun i => le_add_self.trans_lt (l i), mul_zero]

noncomputable def jet (N : ℕ) : (ι → S) →ₗ[k] ι → (Fin d → Fin N) → k := .pi fun x => .pi fun α => coeff (ex fun i => α i) ∘ₗ .proj x

theorem jet_eq_zero {f : ι → S} : jet N f = 0 ↔ ∀ x, Small N (f x) :=
  ⟨fun h x β l => by simpa [jet] using congrFun₂ h x fun i => ⟨β i, l i⟩, fun h => funext₂ fun x α => h x _ fun i => (α i).2⟩

variable [Fact p.Prime] [CharP k p] [PerfectRing k p]

variable (p) in
noncomputable def trace (w : (S)ˣ) (j : ℕ) : S →+ S :=
  .mk' (fun f => w * (cartier p)^[j] (w⁻¹.val * f)) fun f g => by simp only [mul_add, iterate_map_add]

theorem trace_apply (w : (S)ˣ) (j : ℕ) (f : S) : trace p w j f = w * (cartier p)^[j] (w⁻¹.val * f) := rfl

theorem trace_pow_mul (w : (S)ˣ) (j : ℕ) (g f : S) : trace p w j (g ^ p ^ j * f) = g * trace p w j f := by
  rw [trace_apply, mul_left_comm, iterate_pow_mul, mul_left_comm, trace_apply]

theorem Small.trace {f : S} {j : ℕ} (h : Small (p ^ j * N) f) (w : (S)ˣ) : Small N (trace p w j f) := by
  refine Small.mul (fun β l => eq_zero_of_pow_eq_zero ((coeff_iterate ..).trans (h.mul _ _ fun i => ?_))) _
  exact (Nat.sub_one_lt (Nat.mul_ne_zero (NeZero.ne _) (by omega))).trans_le (Nat.mul_le_mul_left _ (l i))

theorem exists_trace_eq {f : S} {j : ℕ} (h : ¬ Small (p ^ j) f) (w : (S)ˣ) (g : S) : ∃ ψ, trace p w j (f * ψ) = g := by
  simp only [Small, not_forall] at h
  obtain ⟨β, l, n⟩ := h
  let γ := ex fun i => p ^ j - 1 - β i
  have : IsUnit (trace p w j (w.val * (f * monomial γ 1))) := by
    rw [trace_apply, Units.inv_mul_cancel_left, Units.isUnit_units_mul, isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
      ← pow_ne_zero_iff (NeZero.ne (p ^ j)), ← coeff_zero_eq_constantCoeff_apply, coeff_iterate,
      show (ex fun i => p ^ j * ((0 : Fin d →₀ ℕ) i + 1) - 1) = β + γ by ext i; have := l i; simp [γ]; omega]
    simpa [coeff_add_mul_monomial]
  obtain ⟨c, rfl⟩ := this.dvd (a := g)
  exact ⟨c ^ p ^ j * w.val * monomial γ 1, by rw [mul_comm _ c, ← trace_pow_mul]; congr 1; ring⟩

theorem exists_dual (w : ι → (S)ˣ) (j : ℕ) (L : Dual k (ι → S)) : ∃ μ : Dual k (ι → S), ∀ f, μ f = 0 ↔ L (fun y => trace p (w y) j (f y)) = 0 := by
  let T (f : ι → S) (y : ι) : S := trace p (w y) j (f y)
  refine ⟨⟨⟨fun f => L (T f) ^ p ^ j, fun f g => ?_⟩, fun c f => ?_⟩, fun f => pow_eq_zero_iff (NeZero.ne _)⟩
  · rw [show T (f + g) = T f + T g from funext fun _ => by simp [T], L.map_add, add_pow_char_pow]
  · obtain ⟨b, rfl⟩ : ∃ b, b ^ p ^ j = c := (iterateFrobeniusEquiv k p j).surjective c
    simp [show T (b ^ p ^ j • f) = b • T f from funext fun y => by simp [T, Algebra.smul_def, trace_pow_mul], mul_pow]

theorem finrank_le [Fintype ι] [DecidableEq ι] {A F : Type*} [CommRing A] [Algebra k A] [AddCommGroup F] [Module k F] (σ : A →ₐ[k] ι → S)
    (ρ : A →ₗ[k] F) (w : ι → (S)ˣ) (j : ℕ) (L : Dual k (ι → (Fin d → Fin N) → k)) {x : ι} {g : S} (n : L (jet N (Pi.single x g)) ≠ 0)
    (r : ∀ f, Small (p ^ j) (σ f x) → ρ f = 0) (P W : Submodule k A)
    (h : ∀ f ∈ P, ∀ g ∈ W, L (jet N fun y => trace p (w y) j (σ (f * g) y)) = 0) :
    finrank k (P.map ρ) + finrank k (W.map (jet (p ^ j * N) ∘ₗ σ.toLinearMap)) ≤ Fintype.card ι * (p ^ j * N) ^ d := by
  obtain ⟨μ, z⟩ := exists_dual (p := p) w j (L ∘ₗ jet N)
  simp only [LinearMap.comp_apply] at z
  rw [Submodule.map_comp]
  refine (finrank_add_le ((LinearMap.mul k (ι → S)).compr₂ μ ∘ₗ σ.toLinearMap) _ ρ P _ ?_ (fun f g e => ?_) fun f e => r f ?_).trans
    (by simp [finrank_pi_fintype])
  · rintro f a _ ⟨g, b, rfl⟩
    simpa [z] using h f a g b
  · simp [z, jet_eq_zero.2 fun y => ((jet_eq_zero.1 e y).mul (σ f y)).trace (w y)]
  by_contra s
  obtain ⟨ψ, t⟩ := exists_trace_eq s (w x) g
  have : (fun y => trace p (w y) j (σ f y * (Pi.single x ψ : ι → S) y)) = Pi.single x g := funext fun y => by
    rcases eq_or_ne y x with rfl | l
    exacts [by simp [t], by simp [l]]
  exact n (by simpa [z, this] using e (Pi.single x ψ))

end RamanujanBound.Formal.Trace
