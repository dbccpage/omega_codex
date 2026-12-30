import Gln.Reciprocity.FontaineMazur.Local.Infinity.Irreducible.OpenSubgroupRepresentation
import Gln.Reciprocity.FontaineMazur.Character.Means

noncomputable section

open FontaineMazurTheory.Character
open scoped ComplexConjugate

namespace FontaineMazurTheory.Local.Infinity

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {H H' : Subgroup Gal(Ω/ℚ)} {w w' : ℕ}
  {Ψ Ψ' : Gal(Ω/ℚ) → PadicAlgCl ℓ} {ψ ψ' : K → ℂ}

variable (T σ H w Ψ ψ) in
structure IsLine : Prop where
  arithmetic : IsArithmetic T.bad H w Ψ
  rank_eq : Ψ 1 = 1
  map_mul : ∀ {a b}, T.gal a ∈ H → T.gal b ∈ H → ψ (a * b) = ψ a * ψ b
  norm_eq : ∀ {a}, T.gal a ∈ H → ‖ψ a‖ = 1
  zero : ∀ {a}, T.gal a ∉ H → ψ a = 0
  lipschitz : ∃ C, ∀ a b, ‖ψ a - ψ b‖ ≤ C * T.lieDist a b
  trace_eq : ∀ v, (T.prime v).Prime → T.prime v ∉ T.bad → ∀ (κ : K) (i : ℕ),
    ψ (κ⁻¹ * T.sheet v ^ i * κ) = σ (Ψ (T.gal (κ⁻¹ * T.sheet v ^ i * κ))) / (√(T.prime v) : ℝ) ^ (i * w)

theorem isLine {U : K → Matrix (Fin 1) (Fin 1) ℂ} (ar : IsArithmetic T.bad H w Ψ) (h : T.Realises σ H w Ψ U) :
    IsLine T σ H w Ψ fun k => U k 0 0 where
  arithmetic := ar
  rank_eq := by simpa using h.rank_eq
  map_mul a b := by simp [h.map_mul a b, Matrix.mul_apply]
  norm_eq m := by simpa using CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary (h.unitary m))
  zero m := by simp [h.zero m]
  lipschitz := h.lipschitz.imp fun _ k a b => k a b 0 0
  trace_eq := by simpa only [Matrix.trace_fin_one] using h.trace_eq

theorem isLine_one (mem : ℓ ∈ T.bad) : IsLine T σ ⊤ 0 1 1 :=
  ⟨isArithmetic_trivial mem, rfl, by simp, by simp, by simp, ⟨0, by simp⟩, by simp⟩

namespace IsLine

variable (h : IsLine T σ H w Ψ ψ)
include h

theorem realises : T.Realises σ H w Ψ fun k => Matrix.of fun _ _ : Fin 1 => ψ k where
  rank_eq := by simpa using h.rank_eq
  map_mul a b := by ext; simp [h.map_mul a b, Matrix.mul_apply]
  unitary m := Matrix.mem_unitaryGroup_iff.2 <| by simp [← Matrix.ext_iff, Matrix.mul_apply, Complex.mul_conj', h.norm_eq m]
  zero m := by ext; exact h.zero m
  lipschitz := h.lipschitz.imp fun _ k a b _ _ => k a b
  trace_eq := by simpa only [Matrix.trace_fin_one, Matrix.of_apply] using h.trace_eq

theorem exists_rep : ∃ ρ : H →* Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ), ∀ g : H, Ψ g = (ρ g).trace := by
  obtain ⟨n, ρ, e⟩ := h.arithmetic.isTrace.exists_rep
  obtain rfl : n = 1 := by simpa [h.rank_eq] using (e 1).symm
  exact ⟨ρ, e⟩

theorem isIrreducible : IsIrreducibleTrace H Ψ := by
  obtain ⟨ρ, e⟩ := h.exists_rep
  refine ⟨h.arithmetic.isTrace.zero, 1, one_pos, ρ, eq_top_iff.2 fun X _ => ?_, e⟩
  rw [show X = X 0 0 • ρ 1 by simp [← Matrix.ext_iff]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)

theorem apply_inv (g) : Ψ g⁻¹ = (Ψ g)⁻¹ := by
  by_cases m : g ∈ H
  · obtain ⟨ρ, e⟩ := h.exists_rep
    simp only [Matrix.trace_fin_one, ← Matrix.det_fin_one] at e
    exact (e ⟨g, m⟩⁻¹).trans ((map_inv (Matrix.detMonoidHom.comp ρ) _).trans (congrArg _ (e ⟨g, m⟩).symm))
  · rw [h.arithmetic.isTrace.zero g m, h.arithmetic.isTrace.zero _ (by simpa), inv_zero]

theorem norm_le (a) : ‖ψ a‖ ≤ 1 := by by_cases m : T.gal a ∈ H <;> simp [h.norm_eq, h.zero, m]

theorem conj_eq (a) : conj (ψ a) = (ψ a)⁻¹ := by
  by_cases m : T.gal a ∈ H
  exacts [(Complex.inv_eq_conj (h.norm_eq m)).symm, by simp [h.zero m]]

theorem mul (k : IsLine T σ H' w' Ψ' ψ') : IsLine T σ (H ⊓ H') (w + w') (Ψ * Ψ') (ψ * ψ') where
  arithmetic := by
    have o := h.arithmetic.isOpen.inter k.arithmetic.isOpen
    have i := le_inf h.arithmetic.inertia_le k.arithmetic.inertia_le
    convert (h.arithmetic.restrict (T := H ⊓ H') inf_le_left o i).mul (k.arithmetic.restrict (T := H ⊓ H') inf_le_right o i) using 1
    ext g
    by_cases a : g ∈ H <;> by_cases b : g ∈ H' <;> simp [res, a, b, h.arithmetic.isTrace.zero, k.arithmetic.isTrace.zero]
  rank_eq := by simp [h.rank_eq, k.rank_eq]
  map_mul a b := by simp only [Pi.mul_apply, h.map_mul a.1 b.1, k.map_mul a.2 b.2]; ring
  norm_eq m := by simp [h.norm_eq m.1, k.norm_eq m.2]
  zero m := mul_eq_zero.2 ((not_and_or.1 m).imp h.zero k.zero)
  lipschitz := by
    obtain ⟨C, le⟩ := h.lipschitz
    obtain ⟨C', le'⟩ := k.lipschitz
    refine ⟨C + C', fun a b => ?_⟩
    rw [show (ψ * ψ') a - (ψ * ψ') b = (ψ a - ψ b) * ψ' a + ψ b * (ψ' a - ψ' b) by simp; ring]
    grw [norm_add_le, norm_mul, norm_mul, k.norm_le, h.norm_le]
    linarith [le a b, le' a b]
  trace_eq v hp good κ i := by
    rw [Pi.mul_apply, Pi.mul_apply, h.trace_eq v hp good, k.trace_eq v hp good, σ.map_mul]; ring

theorem dual {χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ} (tate : IsTate χ) : IsLine T σ H w (fun g => χ g ^ w * Ψ g⁻¹) fun k => conj (ψ k) where
  arithmetic := h.arithmetic.dual tate
  rank_eq := by simp [h.rank_eq]
  map_mul a b := by simp [h.map_mul a b]
  norm_eq m := by simp [h.norm_eq m]
  zero m := by simp [h.zero m]
  lipschitz := by simpa only [← map_sub, Complex.norm_conj] using h.lipschitz
  trace_eq v hp good κ i := by
    have fr : χ (T.gal (T.sheet v)) = T.prime v := tate.apply
      ⟨hp, fun m => good (Finset.mem_singleton.1 m ▸ h.arithmetic.ell_mem), T.isFrobenius v hp⟩
    have e : σ (χ (T.gal (κ⁻¹ * T.sheet v ^ i * κ))) = (((√(T.prime v) : ℝ) : ℂ) ^ 2) ^ i := by
      rw [T.gal.map_mul, χ.map_mul, mul_comm, ← χ.map_mul, ← Complex.ofReal_pow]; simp [fr]
    rw [h.conj_eq, h.trace_eq v hp good, h.apply_inv, σ.map_mul, σ.map_pow, e, map_inv₀, inv_div, eq_div_iff (by simp [hp.ne_zero])]
    ring

theorem exists_pow (n : ℕ) : ∃ H Ψ, IsLine T σ H (w * n) Ψ (ψ ^ n) := by
  induction n with
  | zero => exact ⟨_, _, isLine_one h.arithmetic.ell_mem⟩
  | succ n ih => obtain ⟨_, _, k⟩ := ih; exact ⟨_, _, k.mul h⟩

theorem exists_monomial [IsAlgClosed Ω] (a b : ℕ) : ∃ H Ψ, IsLine T σ H (w * a + w * b) Ψ fun k => ψ k ^ a * conj (ψ k) ^ b := by
  obtain ⟨χ, tate⟩ := exists_isTate Ω ℓ
  obtain ⟨_, _, p⟩ := h.exists_pow a
  obtain ⟨_, _, q⟩ := (h.dual tate).exists_pow b
  exact ⟨_, _, p.mul q⟩

end IsLine

end FontaineMazurTheory.Local.Infinity
