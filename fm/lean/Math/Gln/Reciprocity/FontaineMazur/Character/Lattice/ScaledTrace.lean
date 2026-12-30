import Gln.Reciprocity.FontaineMazur.Character.Lattice.DigitBase
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open NumberField Filter Topology Polynomial Module

namespace FontaineMazurTheory.Character

theorem exists_finset_determining {k X : Type} [Field k] (V : Submodule k (X → k)) [FiniteDimensional k V] :
    ∃ s : Finset X, ∀ f ∈ V, (∀ x ∈ s, f x = 0) → f = 0 := by
  obtain ⟨s, hs⟩ := Finset.exists_inf_le fun x : X => LinearMap.ker (LinearMap.proj x ∘ₗ V.subtype)
  exact ⟨s, fun f mem zero => funext fun x => @hs x ⟨f, mem⟩ (Submodule.mem_finsetInf.2 zero)⟩

namespace AdicBase

variable {ℓ : ℕ} [Fact ℓ.Prime] (B : AdicBase ℓ)

section Functions

variable {X : Type}

def toClFun : (X → B.Adic) →ₛₗ[B.toCl] X → PadicAlgCl ℓ where
  toFun f x := B.toCl (f x)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem toClFun_apply (f : X → B.Adic) (x : X) : B.toClFun f x = B.toCl (f x) := rfl

theorem toClFun_injective : Function.Injective (B.toClFun (X := X)) := B.toCl_injective.comp_left

theorem exists_injective_restrict {M : Submodule B.Adic (X → B.Adic)} (V : Submodule (PadicAlgCl ℓ) (X → PadicAlgCl ℓ))
    [FiniteDimensional (PadicAlgCl ℓ) V] (le : M ≤ V.comap B.toClFun) :
    ∃ s : Finset X, Function.Injective (LinearMap.funLeft B.Adic B.Adic ((↑) : s → X) ∘ₗ M.subtype) := by
  obtain ⟨s, hs⟩ := exists_finset_determining V
  refine ⟨s, (injective_iff_map_eq_zero _).2 fun f zero => Subtype.ext (B.toClFun_injective ?_)⟩
  exact (hs _ (le f.2) fun x hx => (congrArg B.toCl (congrFun zero ⟨x, hx⟩)).trans (map_zero _)).trans (map_zero _).symm

theorem finite_of_le {M : Submodule B.Adic (X → B.Adic)} (V : Submodule (PadicAlgCl ℓ) (X → PadicAlgCl ℓ))
    [FiniteDimensional (PadicAlgCl ℓ) V] (le : M ≤ V.comap B.toClFun) : Module.Finite B.Adic M :=
  (B.exists_injective_restrict V le).elim fun _ inj => .of_injective _ inj

theorem span_image_span (s : Set (X → B.Adic)) :
    Submodule.span (PadicAlgCl ℓ) (B.toClFun '' Submodule.span B.Adic s) = .span _ (B.toClFun '' s) :=
  (Submodule.span_le.2 (Submodule.image_span_subset_span _ _)).antisymm
    (Submodule.span_mono (Set.image_mono Submodule.subset_span))

theorem finrank_span_image (M : Submodule B.Adic (X → B.Adic)) [Module.Finite B.Adic M] :
    finrank (PadicAlgCl ℓ) (Submodule.span (PadicAlgCl ℓ) (B.toClFun '' (M : Set (X → B.Adic)))) = finrank B.Adic M := by
  let b := finBasis B.Adic M
  have eq : Submodule.span (PadicAlgCl ℓ) (B.toClFun '' (M : Set (X → B.Adic))) = .span _ (Set.range (B.toClFun ∘ M.subtype ∘ b)) := by
    rw [Set.range_comp, ← B.span_image_span (Set.range _), Set.range_comp, ← Submodule.map_span M.subtype, b.span_eq,
      Submodule.map_subtype_top]
  have : FiniteDimensional (PadicAlgCl ℓ) (Submodule.span (PadicAlgCl ℓ) (B.toClFun '' (M : Set (X → B.Adic)))) :=
    eq ▸ .span_of_finite _ (Set.finite_range _)
  obtain ⟨s, inj⟩ := B.exists_injective_restrict (M := M) (.span _ (B.toClFun '' (M : Set (X → B.Adic))))
    fun f hf => Submodule.subset_span ⟨f, hf, rfl⟩
  let := B.toCl.toAlgebra
  have : FaithfulSMul B.Adic (PadicAlgCl ℓ) := (faithfulSMul_iff_algebraMap_injective _ _).2 B.toCl_injective
  rw [eq, finrank_span_eq_card, Fintype.card_fin]
  have ind := (linearIndependent_algebraMap_comp_iff (S := PadicAlgCl ℓ)).2
    (b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 inj))
  refine .of_comp (LinearMap.funLeft (PadicAlgCl ℓ) (PadicAlgCl ℓ) ((↑) : s → X)) ?_
  convert ind using 1
  · ext i x
    simp [RingHom.algebraMap_toAlgebra]

theorem eventually_dvd_sub {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {f : G → B.Adic} (cont : Continuous (B.toClFun f)) (n : ℕ) :
    ∀ᶠ k in 𝓝 1, ∀ a b, B.gen ^ n ∣ f (a * k * b) - f (a * b) := by
  have : ∀ᶠ k in 𝓝 1, ∀ x ∈ (.univ : Set (G × G)),
      ‖B.toClFun f (x.1 * k * x.2) - B.toClFun f (x.1 * x.2)‖ < ‖B.toCl B.gen‖ ^ n :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
      ((cont.comp (by fun_prop)).sub (cont.comp (by fun_prop))).norm.continuousAt.eventually_lt continuousAt_const
        (by simpa using pow_pos B.norm_gen_pos n)
  exact this.mono fun k hk a b => B.dvd_iff.2 (by simpa using (hk (a, b) trivial).le)

end Functions

variable {Ω : Type} [Field Ω] [CharZero Ω] {bad : Finset ℕ} {H : Subgroup Gal(Ω/ℚ)} {w : ℕ}
  {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}

variable (bad H w τ) in
structure IsScaled (c : B.E) (f : Gal(Ω/ℚ) → B.Adic) : Prop where
  isArithmetic : IsArithmetic bad H w τ
  ne_zero : c ≠ 0
  toCl_apply : ∀ g, B.toCl (f g) = B.j c * τ g
  exists_isUnit : ∃ g, IsUnit (f g)
  pure : ∃ C ≥ 1, ∀ {p φ}, IsGoodFrobenius bad p φ → ∀ i : ℕ,
    (∃ a : 𝓞 B.E, algebraMap _ _ a = f (φ ^ i) ∧ ‖B.emb a‖ ≤ C * √p ^ (i * w)) ∧
    ∃ a : 𝓞 B.E, algebraMap _ _ a = (p : B.Adic) ^ (i * w) * f (φ ^ i)⁻¹ ∧ ‖B.emb a‖ ≤ C * √p ^ (i * w)
  polynomial : ∀ p, ∃ P : (𝓞 B.E)[X], ∀ φ, IsGoodFrobenius bad p φ →
    P.map (B.j.comp (algebraMap _ _)) = ((eigenvalues (ind H τ) φ).map (X - C ·)).prod

variable [IsGalois ℚ Ω]

theorem _root_.FontaineMazurTheory.Character.IsArithmetic.exists_isScaled (h : IsArithmetic bad H w τ) (ne : τ ≠ 0) :
    ∃ E₀ : IntermediateField ℚ (PadicAlgCl ℓ), FiniteDimensional ℚ E₀ ∧
      ∀ B : AdicBase ℓ, (E₀ : Set _) ⊆ Set.range B.j → ∃ c f, B.IsScaled bad H w τ c f := by
  obtain ⟨E₀, finite, hE⟩ := h.exists_field
  refine ⟨E₀, finite, fun B sub => ?_⟩
  choose P hP using hE B.E B.j sub
  obtain ⟨f₀, hf₀⟩ := B.exists_lift h.continuous fun {p φ} hφ =>
    ((hP p φ hφ).2 1).imp fun _ ⟨_, eq, _⟩ => by rwa [pow_one] at eq
  obtain ⟨c, f, hc, unit, eq, int⟩ := B.exists_scaled (f := f₀) fun zero => ne (funext fun g => by simp [← hf₀, zero])
  simp only [hf₀] at eq int
  obtain ⟨r, hr⟩ : ∃ r : ℕ, τ 1 = r := ⟨_, (h.isTrace.cast_card_eigenvalues H.one_mem).symm⟩
  refine ⟨c, f, h, hc, eq, unit, ⟨max 1 (house c * r), le_max_left .., fun {p φ} hφ i => ?_⟩,
    fun p => ⟨P p, fun φ hφ => (hP p φ hφ).1⟩⟩
  have key (n : ℕ) (g) (a : 𝓞 B.E) (ha : n * τ g = B.j a) (le : ∀ σ : _ →+* ℂ, ‖σ (B.j a)‖ = ‖σ (τ (φ ^ i))‖) :
      ∃ b : 𝓞 B.E, algebraMap _ _ b = n * f g ∧ ‖B.emb b‖ ≤ max 1 (house c * r) * √p ^ (i * w) := by
    obtain ⟨b, hb⟩ := int a g (by
      rw [← ha, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ n))
    refine ⟨b, B.toCl_injective ?_, B.norm_emb_le fun σ => ?_⟩
    · rw [toCl_algebraMap, hb, map_mul, ← ha, map_mul, eq, map_natCast, mul_left_comm]
    · grw [hb, map_mul, map_mul, norm_mul, le, h.norm_le σ hφ, hr, ← le_max_right, ← norm_embedding_le_house c (σ.comp B.j)]
      simp [mul_assoc]
  obtain ⟨a, b, ha, hb⟩ := (hP p φ hφ).2 i
  constructor
  · simpa using key 1 (φ ^ i) a (by simpa using ha) fun σ => by rw [ha]
  · simpa using key (p ^ (i * w)) (φ ^ i)⁻¹ b (by simpa using hb) fun σ => by
      rw [← hb, map_mul, map_pow, map_natCast, ← h.conj_eq σ hφ, Complex.norm_conj]

namespace IsScaled

variable {B} {c : B.E} {f : Gal(Ω/ℚ) → B.Adic} (h : B.IsScaled bad H w τ c f)
include h

omit [IsGalois ℚ Ω] in
theorem continuous : Continuous (B.toClFun f) :=
  (continuous_const.mul h.isArithmetic.continuous).congr fun g => (h.toCl_apply g).symm

omit [IsGalois ℚ Ω] in
theorem unramified {σ : Gal(Ω/ℚ)} (hσ : σ ∈ inertiaOutside Ω bad) (a b : Gal(Ω/ℚ)) : f (a * σ * b) = f (a * b) := by
  refine B.toCl_injective ?_
  rw [h.toCl_apply, h.toCl_apply]
  exact congrArg _ (h.isArithmetic.apply_eq_of_coe_eq (by simp [(QuotientGroup.eq_one_iff σ).2 hσ]))

omit [IsGalois ℚ Ω] in
theorem span_translates : Submodule.span (PadicAlgCl ℓ)
    (B.toClFun '' Submodule.span B.Adic (Set.range fun g x => f (g * x))) = translates τ := by
  rw [span_image_span, ← Set.range_comp, translates,
    ← Submodule.span_smul_eq_of_isUnit (Set.range fun g x => τ (g * x)) _ (h.ne_zero.isUnit.map B.j), Set.smul_set_range]
  congr 2
  ext g x
  exact h.toCl_apply _

theorem finite_span : Module.Finite B.Adic (Submodule.span B.Adic (Set.range fun g x => f (g * x))) :=
  have := h.isArithmetic.finiteIndex
  have := h.isArithmetic.isTrace.finiteDimensional
  B.finite_of_le (translates τ) fun f hf => h.span_translates.le (Submodule.subset_span ⟨f, hf, rfl⟩)

theorem finrank_span : finrank B.Adic (Submodule.span B.Adic (Set.range fun g x => f (g * x))) =
    finrank (PadicAlgCl ℓ) (translates τ) := by
  have := h.finite_span
  rw [← B.finrank_span_image, h.span_translates]

theorem cayleyHamilton {φ : Gal(Ω/ℚ)} {P : (𝓞 B.E)[X]}
    (eq : P.map (B.j.comp (algebraMap _ _)) = ((eigenvalues (ind H τ) φ).map (X - C ·)).prod) (a b : Gal(Ω/ℚ)) :
    ∑ i ∈ Finset.range (P.natDegree + 1), algebraMap _ B.Adic (P.coeff i) * f (a * φ ^ i * b) = 0 := by
  have := h.isArithmetic.finiteIndex
  have zero := h.isArithmetic.isTrace.cayleyHamilton φ a b
  rw [← eq, sum_over_range' _ (by simp) (P.natDegree + 1) (Nat.lt_succ_of_le natDegree_map_le)] at zero
  refine B.toCl_injective ?_
  simpa [h.toCl_apply, Finset.mul_sum, mul_left_comm] using congrArg (B.j c * ·) zero

end IsScaled

end AdicBase

end FontaineMazurTheory.Character
