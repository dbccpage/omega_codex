import Gln.PadicHodgeTheory.DeRham.PeriodRings.CyclotomicPeriod

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
def FrobeniusFixedRing : Subalgebra ℚ_[p] (ExtendedRobbaField p) where
  carrier := {z | ∃ (k : ℕ) (b : ExtendedRobbaInterval p), frob p b = p ^ k * res p b ∧ res p (tI p) ^ k * z = res p b}
  add_mem' := by
    rintro z w ⟨k, b, hb, hz⟩ ⟨l, c, hc, hw⟩
    have ft : frob p (tI p) = p * res p (tI p) := frob_logTeichmuller tiltNorm_epsFlat_sub_one_le
    refine ⟨k + l, tI p ^ l * b + tI p ^ k * c, ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, ft, hb, hc]; ring
    · simp only [map_add, map_mul, map_pow, ← hz, ← hw]; ring
  mul_mem' := by
    rintro z w ⟨k, b, hb, hz⟩ ⟨l, c, hc, hw⟩
    refine ⟨k + l, b * c, ?_, ?_⟩
    · simp only [map_mul, hb, hc]; ring
    · simp only [map_mul, ← hz, ← hw]; ring
  algebraMap_mem' c := ⟨0, algebraMap _ _ c, by simp, by simp⟩

variable {d : ℕ} {I : Type} {g : I → PadicAbsoluteGaloisGroup₃ p} {ρ ρ' ρ'' : I → Matrix (Fin d) (Fin d) ℚ_[p]}

variable (g ρ ρ') in
def Sim : Prop := ∃ τ τ' : Matrix (Fin d) (Fin d) (ExtendedRobbaField p), (∀ i j, τ i j ∈ FrobeniusFixedRing p ∧ τ' i j ∈ FrobeniusFixedRing p) ∧ τ * τ' = 1 ∧
  ∀ a, (ρ a).map (algebraMap ℚ_[p] _) * τ.map (g a • ·) = τ * (ρ' a).map (algebraMap ℚ_[p] _)

theorem smul_mem_frobeniusFixedRing (g : PadicAbsoluteGaloisGroup₃ p) {z : ExtendedRobbaField p} (h : z ∈ FrobeniusFixedRing p) : g • z ∈ FrobeniusFixedRing p := by
  obtain ⟨k, b, hb, hz⟩ := h
  have ne : 1 + cyclotomicCharSubOne g ≠ 0 := by
    rw [cyclotomicCharSubOne, add_sub_cancel]
    exact PadicInt.coe_ne_zero.2 (chi p g).ne_zero
  have ht : robbaMap (.gal g) (res p (tI p)) = (1 + cyclotomicCharSubOne g) • res p (tI p) := by
    rw [← res_robbaIntervalMap, ← smul_eq_robbaIntervalMap, smul_period, map_smul]
  rw [← inv_smul_smul₀ (pow_ne_zero k ne) (g • z)]
  refine (FrobeniusFixedRing p).smul_mem ⟨k, g • b, ?_, ?_⟩ _
  · rw [smul_eq_robbaIntervalMap, frob_robbaIntervalMap, res_robbaIntervalMap, hb, map_mul, map_pow, map_natCast]
  · rw [smul_eq_robbaIntervalMap, res_robbaIntervalMap, ← hz, map_mul, map_pow, ht, smul_eq_robbaMap, smul_pow, mul_smul_comm, smul_mul_assoc]

theorem Sim.trans (h : Sim g ρ ρ') (h' : Sim g ρ' ρ'') : Sim g ρ ρ'' := by
  obtain ⟨τ, τ', mem, inv, eq⟩ := h
  obtain ⟨σ, σ', mem', inv', eq'⟩ := h'
  refine ⟨τ * σ, σ' * τ', fun i j => ⟨?_, ?_⟩, ?_, fun a => ?_⟩
  · exact Matrix.mul_apply (M := τ) ▸ sum_mem fun l _ => mul_mem (mem i l).1 (mem' l j).1
  · exact Matrix.mul_apply (M := σ') ▸ sum_mem fun l _ => mul_mem (mem' i l).2 (mem l j).2
  · rw [mul_assoc, ← mul_assoc σ, inv', one_mul, inv]
  · have e : (τ * σ).map (g a • ·) = τ.map (g a • ·) * σ.map (g a • ·) :=
      Matrix.map_mul (f := robbaMap (.gal (g a)))
    rw [e, ← mul_assoc, eq, mul_assoc, eq', mul_assoc]

theorem sim_of_conj {P : Matrix (Fin d) (Fin d) ℚ_[p]} (unit : IsUnit P) (h : ∀ a, ρ a * P = P * ρ' a) : Sim g ρ ρ' := by
  obtain ⟨Q, hQ⟩ := unit.exists_right_inv
  refine ⟨P.map (algebraMap ℚ_[p] _), Q.map (algebraMap ℚ_[p] _),
    fun i j => ⟨(FrobeniusFixedRing p).algebraMap_mem _, (FrobeniusFixedRing p).algebraMap_mem _⟩, ?_, fun a => ?_⟩
  · rw [← Matrix.map_mul, hQ, Matrix.map_one _ (map_zero _) (map_one _)]
  · have e : (P.map (algebraMap ℚ_[p] (ExtendedRobbaField p))).map (g a • ·) = P.map (algebraMap ℚ_[p] (ExtendedRobbaField p)) :=
      Matrix.ext fun i j => (robbaMap (.gal (g a))).commutes _
    rw [e, ← Matrix.map_mul, ← Matrix.map_mul, h]

theorem Sim.comp {J : Type} (h : Sim g ρ ρ') (f : J → I) : Sim (g ∘ f) (ρ ∘ f) (ρ' ∘ f) := by
  obtain ⟨τ, τ', mem, inv, eq⟩ := h
  exact ⟨τ, τ', mem, inv, fun a => eq (f a)⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
