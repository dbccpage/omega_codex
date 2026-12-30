import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Cover.UnionOfCovers
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open Polynomial PeriodRingTheory

namespace FontaineMazurTheory.DeRham.Kummer

theorem isCoprime_X_of_isCoprime {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R[X] S]
    [Algebra.IsIntegral R[X] S] {d : R} (nonunit : ¬IsUnit d) {e : S}
    (h : IsCoprime e (algebraMap R[X] S (C d))) : IsCoprime e (algebraMap R[X] S X) := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra ne
  obtain ⟨M, max, le⟩ := Ideal.exists_le_maximal _ ne
  simp only [sup_le_iff, Ideal.span_singleton_le_iff_mem] at le
  have below := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R[X]) M
  obtain ⟨y, P, mem, one⟩ := below.exists_inv (x := C d) fun mem => by
    obtain ⟨a, b, one⟩ := h
    exact max.ne_top (M.eq_top_iff_one.2 (one ▸ add_mem (M.mul_mem_left _ le.1) (M.mul_mem_left _ mem)))
  have unit : IsUnit (P.coeff 0) :=
    (IsLocalRing.isUnit_or_isUnit_of_add_one (a := y.coeff 0 * d)
      (by simpa using congrArg (coeff · 0) one)).resolve_left fun h => nonunit (isUnit_of_mul_isUnit_right h)
  rw [← divX_mul_X_add P, Ideal.add_mem_iff_right _ (Ideal.mul_mem_left _ _ (Ideal.mem_comap.2 le.2))] at mem
  exact below.ne_top (Ideal.eq_top_of_isUnit_mem _ mem (unit.map C))

structure Cover (R : Type) [CommRing R] where
  B : Type
  [commRing : CommRing B]
  [algebra : Algebra R B]
  [algebraX : Algebra R[X] B]
  [isScalarTower : IsScalarTower R R[X] B]
  [isDomain : IsDomain B]
  [finite : Module.Finite R[X] B]
  [faithful : FaithfulSMul R[X] B]

namespace Cover

attribute [instance] commRing algebra algebraX isScalarTower isDomain finite faithful

variable {R : Type} [CommRing R]

def x (Y : Cover R) : Y.B := algebraMap R[X] Y.B X

theorem exists_of_finite {S : Type} [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra R[X] S] [IsScalarTower R R[X] S] [Algebra.IsIntegral R[X] S] [FaithfulSMul R[X] S] {t : Set S}
    (fin : t.Finite) : ∃ (Y : Cover R) (j : Y.B →ₐ[R] S), Function.Injective j ∧
      j Y.x = algebraMap R[X] S X ∧ (∀ f ∈ t, ∃ g, j g = f) ∧ (∀ f g, IsCoprime (j f) (j g) → IsCoprime f g) ∧
      j.toRingHom.IsIntegral := by
  let B := Algebra.adjoin R[X] t
  have : Module.Finite R[X] B := Algebra.finite_adjoin_of_finite_of_isIntegral fin fun f _ =>
    Algebra.IsIntegral.isIntegral f
  have : FaithfulSMul R[X] B := (faithfulSMul_iff_algebraMap_injective ..).2 fun _ _ h =>
    FaithfulSMul.algebraMap_injective R[X] S (congrArg Subtype.val h)
  have int : Algebra.IsIntegral B S := .tower_top R[X]
  refine ⟨⟨B⟩, B.val.restrictScalars R, Subtype.val_injective, rfl,
    fun f hf => ⟨⟨f, Algebra.subset_adjoin hf⟩, rfl⟩, fun (f g : B) h => ?_, int.1⟩
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq] at h ⊢
  refine (Ideal.map_eq_top_iff (algebraMap B S) Subtype.val_injective int.1).1 ?_
  simpa only [Ideal.map_sup, Ideal.map_span, Set.image_singleton] using! h

end Cover

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : Type} [Fintype n] [DecidableEq n] {ρ : GalK ℚ_[ℓ] →* Matrix n n ℤ_[ℓ]}
  {w : ℕ}

theorem HasWeightsIn.exists_cover (h : HasWeightsIn ρ w) (cont : Continuous ρ) (pos : 0 < w) :
    ∃ (a b k : ℕ) (C : Fin k → Matrix n n ℤ_[ℓ]), ∀ τ (π : PadicAlgClosureIntegers₄ ℓ), IsEisenstein τ π →
      ∀ (m : ℕ) (ζ : PadicAlgClosureIntegers₄ ℓ), IsPrimitiveRoot ζ (ℓ ^ (m + 1)) →
      ∃ (Y : Cover (PadicAlgClosureIntegers₄ ℓ)) (c : Y.B) (u : Fin k → Y.B),
        (∃ e, aeval c τ = (ℓ : Y.B) ^ b * Y.x * e ∧ IsCoprime e Y.x) ∧
        (∀ i, ∃ e, (cyclotomic (ℓ ^ (m + 1)) Y.B).eval (u i) = (ℓ : Y.B) ^ b * Y.x * e ∧ IsCoprime e Y.x) ∧
        ∀ s : Y.B →ₐ[PadicAlgClosureIntegers₄ ℓ] PadicAlgClosureIntegers₄ ℓ, s Y.x = 0 → ∃ σ ∈ inertia ℤ_[ℓ] ℚ_[ℓ], ∃ κ : Fin k → ℤ_[ℓ],
          s c = σ • π ∧ (∀ i, IsUnit (κ i) ∧ s (u i) = ζ ^ (κ i).appr (m + 1)) ∧
          (ℓ : ℤ_[ℓ]) ^ a • ρ σ⁻¹ = ∑ i, κ i ^ w • C i := by
  obtain ⟨S, _, _, _, _, _, _⟩ := exists_monicsSplit (PadicAlgClosureIntegers₄ ℓ)[X]
  let _ : Algebra (PadicAlgClosureIntegers₄ ℓ) S := ((algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S).comp C).toAlgebra
  have : IsScalarTower (PadicAlgClosureIntegers₄ ℓ) (PadicAlgClosureIntegers₄ ℓ)[X] S := .of_algebraMap_eq' rfl
  obtain ⟨a, b, k, C, σ, κ, mem, unit, eq, move, roots⟩ := h.exists_tower S cont pos
  refine ⟨a, b, k, C, fun τ π hτ m ζ hζ => ?_⟩
  obtain ⟨c, e, he, cop, value⟩ := move τ π hτ
  choose u e' he' cop' value' using roots m ζ hζ
  obtain ⟨Y, j, inj, hx, range, descend, int⟩ := Cover.exists_of_finite (R := PadicAlgClosureIntegers₄ ℓ)
    ((((Set.finite_range u).union (Set.finite_range e')).insert e).insert c)
  have coprime {e : Y.B} (h : IsCoprime (j e) ℓ) : IsCoprime e Y.x := descend _ _ <| hx ▸
    isCoprime_X_of_isCoprime not_isUnit_natCast_padicAlgClIntegers (by rwa [map_natCast, map_natCast])
  have image (e : Y.B) : j ((ℓ : Y.B) ^ b * Y.x * e) = (ℓ : S) ^ b * algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S X * j e := by
    rw [map_mul, map_mul, map_pow, map_natCast, hx]
  obtain ⟨c, rfl⟩ := range c (.inl rfl)
  obtain ⟨e, rfl⟩ := range e (.inr (.inl rfl))
  choose v hv using fun i => range (u i) (.inr (.inr (.inl ⟨i, rfl⟩)))
  refine ⟨Y, c, v, ⟨e, inj (by rw [image, ← he, aeval_algHom_apply]), coprime cop⟩, fun i => ?_, fun φ hφ => ?_⟩
  · obtain ⟨f, hf⟩ := range (e' i) (.inr (.inr (.inr ⟨i, rfl⟩)))
    refine ⟨f, inj ?_, coprime (hf ▸ cop' i)⟩
    rw [image, hf, ← he', ← hv]
    exact (cyclotomic.eval_apply _ _ j.toRingHom).symm
  obtain ⟨s, hs⟩ := MonicsSplit.exists_point j int φ fun f h => by rw [(map_eq_zero_iff j inj).1 h, map_zero]
  let z : Centre ℓ S := ⟨s, by rw [← hx, hs, hφ]⟩
  exact ⟨σ z, mem z, (κ · z), (hs c).symm.trans (value z),
    fun i => ⟨unit i z, by rw [← hs, hv]; exact value' i z⟩, eq z⟩

end FontaineMazurTheory.DeRham.Kummer
