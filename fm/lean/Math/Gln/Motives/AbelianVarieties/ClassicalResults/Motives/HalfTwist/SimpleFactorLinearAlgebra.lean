import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs
import Gln.Results.Clauses.AbelianVarieties.Representations.Eigenspaces

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂.SimpleFactorLinearAlgebra
open Matrix
open MainClauses.AbelianCuspForms (part)

section
variable {k k' : Type} [Field k] [CharZero k] [Field k'] [CharZero k'] {N M : ℕ}

theorem rat_mul (x y : SquareMatrix₁₄ N ℚ) : rat k (x * y) = rat k x * rat k y := map_mul (Rat.castHom k).mapMatrix x y
theorem rat_add (x y : SquareMatrix₁₄ N ℚ) : rat k (x + y) = rat k x + rat k y := map_add (Rat.castHom k).mapMatrix x y
theorem rat_nsmul (m : ℕ) (x : SquareMatrix₁₄ N ℚ) : rat k (m • x) = m • rat k x := map_nsmul (Rat.castHom k).mapMatrix m x
theorem rat_one : rat k (1 : SquareMatrix₁₄ N ℚ) = 1 := map_one (Rat.castHom k).mapMatrix
theorem rat_zero : rat k (0 : SquareMatrix₁₄ N ℚ) = 0 := map_zero (Rat.castHom k).mapMatrix
theorem rat_smul (q : ℚ) (x : SquareMatrix₁₄ N ℚ) : rat k (q • x) = q • rat k x := map_rat_smul (Rat.castHom k).mapMatrix q x
theorem rat_inj {x y : SquareMatrix₁₄ N ℚ} (h : rat k x = rat k y) : x = y := Matrix.map_injective Rat.cast_injective h
omit [CharZero k] [CharZero k'] in
theorem rat_map (κ : k →+* k') (x : SquareMatrix₁₄ N ℚ) : (rat k x).map κ = rat k' x := by
  ext i j
  exact map_ratCast κ _

theorem cancel {V : Type} [AddCommGroup V] [Module ℚ V] {m : ℕ} (hm : 0 < m) {x y : V} (h : m • x = m • y) : x = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
  exact smul_right_injective V (Nat.cast_ne_zero.2 hm.ne') h

theorem rat_of_nsmul {m : ℕ} (hm : 0 < m) {u : SquareMatrix₁₄ N k} {x : SquareMatrix₁₄ N ℚ} (h : m • u = rat k x) : ∃ y, rat k y = u :=
  ⟨(m : ℚ)⁻¹ • x, by
    rw [rat_smul, ← h, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]⟩

theorem descend {R : Type} [Ring R] (f : R →ₙ+* SquareMatrix₁₄ N k) (h : ∀ a, ∃ y, rat k y = f a) :
    ∃ g : R →ₙ+* SquareMatrix₁₄ N ℚ, ∀ a, rat k (g a) = f a := by
  choose g hg using h
  exact ⟨⟨⟨g, fun a b => rat_inj (k := k) (by rw [rat_mul, hg, hg, hg, map_mul])⟩, rat_inj (k := k) (by rw [rat_zero, hg, map_zero]),
    fun a b => rat_inj (k := k) (by rw [rat_add, hg, hg, hg, map_add])⟩, hg⟩

theorem descend_one {R : Type} [Ring R] [Algebra ℚ R] (f : R →ₙ+* SquareMatrix₁₄ N k) (h₁ : f 1 = 1) (h : ∀ a, ∃ y, rat k y = f a) :
    ∃ g : R →ₐ[ℚ] SquareMatrix₁₄ N ℚ, ∀ a, rat k (g a) = f a := by
  obtain ⟨g, hg⟩ := descend f h
  exact ⟨RingHom.toRatAlgHom ⟨⟨⟨g, rat_inj (k := k) (by rw [hg, h₁, rat_one])⟩, map_mul g⟩, map_zero g, map_add g⟩, hg⟩

omit [CharZero k] in
def corner (U : Matrix (Fin M) (Fin N) k) (U' : Matrix (Fin N) (Fin M) k) (h : U' * U = 1) : SquareMatrix₁₄ N k →ₙ+* SquareMatrix₁₄ M k where
  toFun x := U * x * U'
  map_mul' x y := by
    calc U * (x * y) * U' = U * (x * (U' * U) * y) * U' := by rw [h, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]

theorem mem_part {E : Type} [Field E] [Algebra ℚ E] (z : E →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (l : E →+* k) (y : Fin N → k) :
    y ∈ part z l ↔ ∀ a, rat k (z a) *ᵥ y = l a • y :=
  (Submodule.mem_iInf _).trans (forall_congr' fun _ => Module.End.mem_eigenspace_iff)

theorem units {G F : Type} [Field F] [NumberField F] [IsAlgClosed k] {n d : ℕ} (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ)
    (U : Matrix (Fin M) (Fin N) k) (U' : Matrix (Fin N) (Fin M) k) (h₁ : U * U' = 1) (h₂ : U' * U = 1) (Z : F → SquareMatrix₁₄ M k)
    (hZ : ∀ a, Z a = U * rat k (z a) * U') (l : F →+* k) (ρ : G → SquareMatrix₁₄ M k) (t : G → SquareMatrix₁₄ n k)
    (v : (Fin d → Fin n → k) →ₗ[k] (Fin M → k)) (inj : Function.Injective v) (rg : ∀ y, y ∈ Set.range v ↔ ∀ a, Z a *ᵥ y = l a • y)
    (eqv : ∀ σ x, v (fun a => t σ *ᵥ x a) = ρ σ *ᵥ v x) (cm : ∀ a σ, Z a * ρ σ = ρ σ * Z a) :
    ∃ (A : Fin d → Matrix (Fin M) (Fin n) k) (B : Fin d → Matrix (Fin n) (Fin M) k), (∀ a b, B a * A b = if a = b then 1 else 0) ∧
      (∀ a σ, ρ σ * A a = A a * t σ) ∧ (∀ a σ, B a * ρ σ = t σ * B a) ∧ (∀ a x, Z x * A a = l x • A a) ∧
      ∑ a, A a * B a ∈ Submodule.span k (Set.range Z) := by
  classical
  obtain ⟨-, π₀, -, hmul, -, hπ⟩ := MainClauses.AbelianCuspForms.eigenspaces F k N z
  obtain ⟨hs, hp⟩ := hπ l
  have hm : π₀ l * π₀ l = π₀ l := by rw [hmul, ite_eq_left rfl]
  obtain ⟨π, sp, idem, fx⟩ : ∃ π : SquareMatrix₁₄ M k, π ∈ Submodule.span k (Set.range Z) ∧ π * π = π ∧ ∀ y, y ∈ Set.range v ↔ π *ᵥ y = y := by
    refine ⟨U * π₀ l * U', ?_, (map_mul (corner U U' h₂) _ _).symm.trans (congrArg _ hm), fun y => ?_⟩
    · generalize π₀ l = u at hs
      induction hs using Submodule.span_induction with
      | mem u hu => obtain ⟨a, rfl⟩ := hu; exact Submodule.subset_span ⟨a, hZ a⟩
      | zero => simp
      | add u w _ _ hu hw => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hu hw
      | smul c u _ hu => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hu
    · have e (x y : Fin N → k) : U *ᵥ x = U *ᵥ y ↔ x = y :=
        ⟨fun h => by simpa only [mulVec_mulVec, h₂, one_mulVec] using congrArg (U' *ᵥ ·) h, congrArg _⟩
      have e' (u : SquareMatrix₁₄ N k) (x : Fin N → k) : (U * u * U') *ᵥ U *ᵥ x = U *ᵥ u *ᵥ x := by
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, h₂, Matrix.mul_one]
      obtain ⟨x, rfl⟩ : ∃ x, U *ᵥ x = y := ⟨U' *ᵥ y, by rw [mulVec_mulVec, h₁, one_mulVec]⟩
      rw [rg, e', e, ← hp, mem_part]
      refine forall_congr' fun a => ?_
      rw [hZ, e', ← mulVec_smul, e]
  have cπ (σ) : π * ρ σ = ρ σ * π := by
    clear idem fx
    induction sp using Submodule.span_induction with
    | mem u hu => obtain ⟨a, rfl⟩ := hu; exact cm a σ
    | zero => simp
    | add u w _ _ hu hw => rw [Matrix.mul_add, Matrix.add_mul, hu, hw]
    | smul c u _ hu => rw [Matrix.mul_smul, Matrix.smul_mul, hu]
  obtain ⟨L, hL⟩ := v.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have hL' (x) : L (v x) = x := LinearMap.congr_fun hL x
  obtain ⟨A, hA⟩ : ∃ A : Fin d → Matrix (Fin M) (Fin n) k, ∀ a x, A a *ᵥ x = v (Pi.single a x) :=
    ⟨fun a => LinearMap.toMatrix' (v ∘ₗ LinearMap.single k (fun _ => Fin n → k) a), fun a x => LinearMap.toMatrix'_mulVec _ _⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin d → Matrix (Fin n) (Fin M) k, ∀ a y, B a *ᵥ y = L (π *ᵥ y) a :=
    ⟨fun a => LinearMap.toMatrix' (LinearMap.proj a ∘ₗ L ∘ₗ π.mulVecLin), fun a x => LinearMap.toMatrix'_mulVec _ _⟩
  have hx (y) : ∃ x, v x = π *ᵥ y := (fx _).2 (by rw [mulVec_mulVec, idem])
  refine ⟨A, B, fun a b => ext_iff_mulVec.2 fun x => ?_, fun a σ => ext_iff_mulVec.2 fun x => ?_,
    fun a σ => ext_iff_mulVec.2 fun y => ?_, fun a c => ext_iff_mulVec.2 fun x => ?_, ?_⟩
  · rw [← mulVec_mulVec, hA, hB, (fx _).1 ⟨_, rfl⟩, hL']
    split_ifs with h
    · rw [h, Pi.single_eq_same, one_mulVec]
    · rw [Pi.single_eq_of_ne h, zero_mulVec]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hA, hA, ← eqv]
    congr 1
    funext b
    by_cases h : b = a
    · rw [h, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mulVec_zero]
  · obtain ⟨x, hx⟩ := hx y
    rw [← mulVec_mulVec, ← mulVec_mulVec, hB, hB, mulVec_mulVec, cπ, ← mulVec_mulVec, ← hx, ← eqv, hL', hL']
  · rw [← mulVec_mulVec, smul_mulVec, hA, (rg _).1 ⟨_, rfl⟩]
  · convert sp using 1
    refine ext_iff_mulVec.2 fun y => ?_
    obtain ⟨x, hx⟩ := hx y
    simp only [sum_mulVec, ← mulVec_mulVec, hA, hB, ← hx, hL']
    rw [← map_sum, Finset.univ_sum_single]

omit [CharZero k] in
theorem alg (h : StPairAlg) (F E : Subfield ℂ) [NumberField F] [NumberField E] {n d d' : ℕ} (D : Subalgebra ℚ (SquareMatrix₁₄ N ℚ))
    (μ : SquareMatrix₁₄ N ℚ →ₗ[ℚ] ℂ) (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (w : E →ₙ+* SquareMatrix₁₄ N ℚ) (r : (F →+* ℂ) → ℕ) (m : (E →+* ℂ) → ℕ)
    (κ : k →+* ℂ) (l : F →+* k) (l' : E →+* k) (hl : κ.comp l = F.subtype) (hl' : κ.comp l' = E.subtype)
    (U : Matrix (Fin M) (Fin N) k) (U' : Matrix (Fin N) (Fin M) k) (h₁ : U * U' = 1) (h₂ : U' * U = 1)
    (A : Fin d ⊕ Fin d' → Matrix (Fin M) (Fin n) k) (B : Fin d ⊕ Fin d' → Matrix (Fin n) (Fin M) k) (hn : 0 < n) (hd : 0 < d) (hd' : 0 < d')
    (a₁ : ∀ x ∈ D, ∀ y ∈ D, μ (x * y) = μ (y * x)) (a₂ : ∀ a, z a ∈ D) (a₃ : ∀ a, w a ∈ D)
    (a₄ : ∀ a, ∀ y ∈ D, w a * y * w 1 = w 1 * y * w a) (a₅ : ∀ a, μ (z a) = ∑ φ : F →+* ℂ, (d * r φ : ℕ) * φ a)
    (a₆ : ∀ a, μ (w a) = ∑ φ : E →+* ℂ, m φ * φ a)
    (b₁ : ∀ a b, B (.inl a) * A (.inl b) = if a = b then 1 else 0) (b₂ : ∀ a b, B (.inr a) * A (.inr b) = if a = b then 1 else 0)
    (b₃ : ∀ a b, A a * B b ∈ Submodule.span k {u | ∃ x ∈ D, u = U * rat k x * U'})
    (b₄ : ∀ a x, U * rat k (z x) * U' * A (.inl a) = l x • A (.inl a)) (b₅ : ∀ a x, U * rat k (w x) * U' * A (.inr a) = l' x • A (.inr a))
    (b₆ : ∑ a, A (.inl a) * B (.inl a) ∈ Submodule.span k (Set.range fun x => U * rat k (z x) * U'))
    (b₇ : ∑ a, A (.inr a) * B (.inr a) ∈ Submodule.span k (Set.range fun x => U * rat k (w x) * U')) :
    ∃ le : E ≤ F, ∀ φ, m (φ.comp (Subfield.inclusion le)) = d' * r φ := by
  let Φ : SquareMatrix₁₄ M k →+ SquareMatrix₁₄ N ℂ := κ.mapMatrix.toAddMonoidHom.comp (corner U' U h₁).toAddMonoidHom
  have hΦ (u) : Φ u = (U' * u * U).map κ := rfl
  have sm {p q : ℕ} (c : k) (u : Matrix (Fin p) (Fin q) k) : (c • u).map κ = κ c • u.map κ := by
    ext i j
    exact map_mul κ _ _
  have e₁ (x) : Φ (U * rat k x * U') = rat ℂ x := by
    rw [hΦ, ← rat_map κ]
    congr 1
    calc U' * (U * rat k x * U') * U = (U' * U) * rat k x * (U' * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₂, Matrix.one_mul, Matrix.mul_one]
  have sp (S : Set (SquareMatrix₁₄ M k)) (W : Submodule ℂ (SquareMatrix₁₄ N ℂ)) (hS : ∀ s ∈ S, Φ s ∈ W) (u) (hu : u ∈ Submodule.span k S) : Φ u ∈ W := by
    induction hu using Submodule.span_induction with
    | mem u hu => exact hS u hu
    | zero => rw [map_zero]; exact zero_mem _
    | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | smul c u _ hu => rw [hΦ, Matrix.mul_smul, Matrix.smul_mul, sm]; exact W.smul_mem _ hu
  have e₂ (a b) : (U' * A a).map κ * (B b * U).map κ = Φ (A a * B b) := by
    rw [hΦ, ← Matrix.map_mul]
    simp only [Matrix.mul_assoc]
  have e₃ (a b) : (B a * U).map κ * (U' * A b).map κ = (B a * A b).map κ := by
    rw [← Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, h₁, Matrix.one_mul]
  have e₄ (x a) (c : k) (h : U * rat k x * U' * A a = c • A a) : rat ℂ x * (U' * A a).map κ = κ c • (U' * A a).map κ := by
    rw [← rat_map κ]
    refine (Matrix.map_mul (f := κ)).symm.trans ?_
    rw [← sm, ← Matrix.mul_smul, ← h]
    simp only [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have one : (1 : SquareMatrix₁₄ n k).map κ = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have zero : (0 : SquareMatrix₁₄ n k).map κ = 0 := Matrix.map_zero _ (map_zero _)
  refine h F E N n d d' D μ z w r m (fun a => (U' * A a).map κ) (fun a => (B a * U).map κ) hn hd hd' a₁ a₂ a₃ a₄ a₅ a₆ ?_
    (fun a b => ?_) (fun a x => ?_) (fun a x => ?_) ?_ ?_ (fun a b ne => ?_) (fun a b ne => ?_)
  · rintro (a | a)
    · rw [e₃, b₁, ite_eq_left rfl, one]
    · rw [e₃, b₂, ite_eq_left rfl, one]
  · rw [e₂]
    refine sp _ _ ?_ _ (b₃ a b)
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.subset_span ⟨x, hx, (e₁ x).symm⟩
  · exact (e₄ _ _ _ (b₄ a x)).trans (congrArg (· • _) (DFunLike.congr_fun hl x))
  · exact (e₄ _ _ _ (b₅ a x)).trans (congrArg (· • _) (DFunLike.congr_fun hl' x))
  · simp only [e₂]
    rw [← map_sum]
    refine sp _ _ ?_ _ b₆
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, (e₁ _).symm⟩
  · simp only [e₂]
    rw [← map_sum]
    refine sp _ _ ?_ _ b₇
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, (e₁ _).symm⟩
  · rw [e₃, b₁, ite_eq_right ne, zero]
  · rw [e₃, b₂, ite_eq_right ne, zero]
end

theorem dedekind {E : Type} [Field E] [NumberField E] (m m' : (E →+* ℂ) → ℕ)
    (h : ∀ a, ∑ φ : E →+* ℂ, m φ * φ a = ∑ φ : E →+* ℂ, m' φ * φ a) (φ) : m φ = m' φ := by
  have li := (linearIndependent_monoidHom E ℂ).comp (fun φ : E →+* ℂ => (φ : E →* ℂ)) RingHom.coe_monoidHom_injective
  have := Fintype.linearIndependent_iff.1 li (fun φ => (m φ : ℂ) - m' φ) (funext fun a => by
    simpa [Finset.sum_apply, sub_mul, sub_eq_zero] using h a) φ
  exact Nat.cast_injective (sub_eq_zero.1 this)

end AbelianMotives.ClassicalResults₂.HalfTwist₂.SimpleFactorLinearAlgebra
