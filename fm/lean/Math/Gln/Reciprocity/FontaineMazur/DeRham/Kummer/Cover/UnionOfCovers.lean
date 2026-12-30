import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Cover.MovingConstants
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Cover.LocallyConstant
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.KummerExpansion

noncomputable section

open Polynomial PeriodRingTheory

namespace FontaineMazurTheory.DeRham.Kummer

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem pow_mul_dvd_pow_pow_sub_one {S : Type} [CommRing S] {x y : S} (small : (ℓ : S) ∣ x) (h : x ∣ y - 1)
    (m : ℕ) : (ℓ : S) ^ m * x ∣ y ^ ℓ ^ m - 1 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ ℓ, pow_mul, ← geom_sum_mul, pow_succ', mul_assoc]
    exact mul_dvd_mul (by simpa using dvd_geom_sum₂_self ((small.mul_left _).trans ih)) ih

variable {n : Type} [Fintype n] [DecidableEq n] {ρ : GalK ℚ_[ℓ] →* Matrix n n ℤ_[ℓ]} {w : ℕ}
  (S : Type) [CommRing S] [IsDomain S] [MonicsSplit S] [Algebra (PadicAlgClosureIntegers₄ ℓ) S] [Algebra (PadicAlgClosureIntegers₄ ℓ)[X] S]
  [IsScalarTower (PadicAlgClosureIntegers₄ ℓ) (PadicAlgClosureIntegers₄ ℓ)[X] S] [Algebra.IsIntegral (PadicAlgClosureIntegers₄ ℓ)[X] S] [FaithfulSMul (PadicAlgClosureIntegers₄ ℓ)[X] S]

variable (ℓ) in
abbrev Centre : Type := {s : S →ₐ[PadicAlgClosureIntegers₄ ℓ] PadicAlgClosureIntegers₄ ℓ // s (algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S X) = 0}

theorem HasWeightsIn.exists_tower (h : HasWeightsIn ρ w) (cont : Continuous ρ) (pos : 0 < w) :
    ∃ (a b k : ℕ) (C : Fin k → Matrix n n ℤ_[ℓ]) (σ : Centre ℓ S → GalK ℚ_[ℓ]) (κ : Fin k → Centre ℓ S → ℤ_[ℓ]),
      (∀ s, σ s ∈ inertia ℤ_[ℓ] ℚ_[ℓ]) ∧ (∀ i s, IsUnit (κ i s)) ∧
      (∀ s, (ℓ : ℤ_[ℓ]) ^ a • ρ (σ s)⁻¹ = ∑ i, κ i s ^ w • C i) ∧
      (∀ τ (π : PadicAlgClosureIntegers₄ ℓ), IsEisenstein τ π → ∃ c e : S,
        aeval c τ = (ℓ : S) ^ b * algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S X * e ∧ IsCoprime e ℓ ∧ ∀ s, s.1 c = σ s • π) ∧
      ∀ (m : ℕ) (ζ : PadicAlgClosureIntegers₄ ℓ), IsPrimitiveRoot ζ (ℓ ^ (m + 1)) → ∀ i, ∃ u e : S,
        (cyclotomic (ℓ ^ (m + 1)) S).eval u = (ℓ : S) ^ b * algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S X * e ∧ IsCoprime e ℓ ∧
          ∀ s, s.1 u = ζ ^ (κ i s).appr (m + 1) := by
  have prime : ℓ.Prime := Fact.out
  let x := algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S X
  have inj := FaithfulSMul.algebraMap_injective (PadicAlgClosureIntegers₄ ℓ)[X] S
  obtain ⟨H₀, hH₀, formula⟩ := h.exists_formula cont pos
  obtain ⟨H, le, hH, b, δ, ι, small, large, fixed, moving⟩ := exists_moving (x := x)
    (by simpa only [map_natCast] using (map_ne_zero_iff _ inj).2 (C_ne_zero.2 natCast_padicAlgClIntegers_ne_zero))
    ((map_ne_zero_iff _ inj).2 X_ne_zero) hH₀
  let F : Family H :=
    { S := S
      x := δ * x
      small := small.mul_right _
      exists_root := fun f => MonicsSplit.exists_pow_eq f prime.ne_zero
      dvd_of_forall := fun f h => by simpa using MonicsSplit.dvd_of_forall_point natCast_padicAlgClIntegers_ne_zero h
      ι := (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (mul_dvd_mul_right large x))).comp ι
      ι_fixed := fun a ha => by
        obtain ⟨f, e, dvd⟩ := fixed a ha
        rw [RingHom.comp_apply, e]
        exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 dvd) }
  let χ (g : GalK ℚ_[ℓ]) := cyclotomicCharacter (PadicAlgCl ℓ) ℓ g.toRingEquiv
  obtain ⟨a, k, κ, C, kummer, eq⟩ := formula H le hH F (F.constantsAreKummer_of_idempotents fun (f : S) hf =>
    (MonicsSplit.exists_idempotent (R := PadicAlgClosureIntegers₄ ℓ) (S := S) hf b).imp fun _ h =>
      ⟨(mul_dvd_mul_right large x).trans h.1, h.2⟩) (fun z => χ z.σ) (b + 2)
  have (s : Centre ℓ S) : ∃ z : F.Sheet, z.point = s.1 := by
    have central : s.1 (δ * x) = 0 := by rw [map_mul, s.2, mul_zero]
    let t := Ideal.Quotient.lift (Ideal.span {δ * x}) s.1.toRingHom
      ((Ideal.span_singleton_le_iff_mem (RingHom.ker s.1.toRingHom)).2 central)
    obtain ⟨σ, mem, e⟩ := exists_smul_eq (U := H ⊓ inertia ℤ_[ℓ] ℚ_[ℓ])
      ((H.isClosed_of_isOpen hH).inter isClosed_inertia) (t.comp F.ι)
      fun a ha => (congrArg t (F.ι_fixed a ha)).trans (s.1.commutes a)
    exact ⟨⟨s.1, σ, mem, central, fun h => (congrArg t h).symm.trans (e _)⟩, rfl⟩
  choose z hz using this
  have move (τ : (PadicAlgClosureIntegers₄ ℓ)[X]) (π : PadicAlgClosureIntegers₄ ℓ) (h : IsEisenstein τ π) : ∃ c e : S, aeval c τ = (ℓ : S) ^ b * x * e ∧ IsCoprime e ℓ ∧
      ∀ s : Centre ℓ S, s.1 c = (z s).σ • π := by
    obtain ⟨c, e, hc, he, cop⟩ := moving τ π h
    exact ⟨c, e, he, cop, fun s => hz s ▸ (z s).point_eq 
      (congrArg (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (mul_dvd_mul_right large x))) hc)⟩
  refine ⟨a, b, k, C, fun s => (z s).σ, fun i s => χ (z s).σ + ℓ ^ (b + 2) * κ i (z s), fun s => (z s).mem.2,
    fun i s => ?_, fun s => eq _, move, fun m ζ hζ i => ?_⟩
  · rw [isUnit_iff_not_dvd, dvd_add_left ((dvd_pow_self _ (by omega)).mul_right _), ← isUnit_iff_not_dvd]
    exact Units.isUnit _
  obtain ⟨c, e, he, cop, value⟩ := move _ _ (isEisenstein_cyclotomic hζ)
  obtain ⟨v, hv, value'⟩ : ∃ v : S, δ * x ∣ v ^ ℓ ^ (m + 1) - 1 ∧ _ := kummer i (m + 1) ζ hζ.pow_eq_one
  replace he : (cyclotomic (ℓ ^ (m + 1)) S).eval (c + 1) = (ℓ : S) ^ b * x * e := by
    simp [← he, ← eval_map_algebraMap, map_comp]
  obtain ⟨y, hy⟩ : (ℓ : S) ^ (b + 1) * (δ * x) ∣ (cyclotomic (ℓ ^ (m + 1)) S).eval ((c + 1) * v ^ ℓ ^ (b + 2)) -
      (cyclotomic (ℓ ^ (m + 1)) S).eval (c + 1) := by
    refine (pow_mul_dvd_pow_pow_sub_one (((dvd_pow_self _ two_ne_zero).trans small).mul_right _) hv _).trans ?_
    simp only [cyclotomic_prime_pow_eq_geom_sum prime, eval_finsetSum, eval_pow, eval_X, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun j _ => .trans ⟨(c + 1) ^ ℓ ^ m, by rw [mul_pow]; ring⟩ (sub_dvd_pow_sub_pow ..)
  refine ⟨(c + 1) * v ^ ℓ ^ (b + 2), e + ℓ * (δ * y), by linear_combination he + hy, cop.add_mul_left_left _,
    fun s => ?_⟩
  have h₁ : s.1 v = ζ ^ (κ i (z s)).appr (m + 1) := hz s ▸ value' (z s)
  have h₂ : (z s).σ • ζ = ζ ^ ((χ (z s).σ).1.toZModPow (m + 1)).val :=
    Subtype.ext (cyclotomicCharacter.spec ℓ (z s).σ.toRingEquiv ζ.1 (congrArg Subtype.val hζ.pow_eq_one))
  rw [map_mul, map_pow, map_add, map_one, value, smul_sub, smul_one, sub_add_cancel, h₁, h₂, ← pow_mul, ← pow_add]
  exact pow_eq_pow_of_natCast_eq hζ.pow_eq_one (by simp [natCast_appr, mul_comm])

end FontaineMazurTheory.DeRham.Kummer
