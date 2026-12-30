import Gln.Reciprocity.FontaineMazur.Character.Lattice.AdicCompletion
import Gln.Reciprocity.FontaineMazur.Character.Galois
import Gln.Reciprocity.FontaineMazur.Boxes.CoefficientField

noncomputable section

open NumberField Filter Topology Polynomial

namespace FontaineMazurTheory.Character

structure AdicBase (ℓ : ℕ) [Fact ℓ.Prime] extends Boxes.Base where
  j : E →+* PadicAlgCl ℓ
  toCl : Adic →+* PadicAlgCl ℓ
  toCl_algebraMap : ∀ a : 𝓞 E, toCl (algebraMap _ _ a) = j a
  dvd_iff : ∀ {x y : Adic}, x ∣ y ↔ ‖toCl y‖ ≤ ‖toCl x‖
  range_eq : toCl.range = Character.Adic.integers j
  isGenerator : Character.Adic.IsGenerator j ϖ

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_isTotallyComplex (E₀ : IntermediateField ℚ (PadicAlgCl ℓ)) [FiniteDimensional ℚ E₀] :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsTotallyComplex E) (j : E →+* PadicAlgCl ℓ),
      (E₀ : Set _) ⊆ Set.range j := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : PadicAlgCl ℓ) two_pos
  have := IntermediateField.adjoin.finiteDimensional (K := ℚ) (.of_pow two_pos (hi ▸ isIntegral_one.neg))
  obtain ⟨E, finite, le, mem⟩ : ∃ E : IntermediateField ℚ (PadicAlgCl ℓ), FiniteDimensional ℚ E ∧ E₀ ≤ E ∧ i ∈ E :=
    ⟨E₀ ⊔ .adjoin ℚ {i}, inferInstance, le_sup_left,
      le_sup_right (a := E₀) (IntermediateField.mem_adjoin_simple_self ℚ i)⟩
  refine ⟨E, inferInstance, { to_finiteDimensional := by convert finite }, ⟨fun w => ?_⟩, algebraMap E _,
    fun x hx => ⟨⟨x, le hx⟩, rfl⟩⟩
  refine InfinitePlace.not_isReal_iff_isComplex.1 fun real => ?_
  have := congrArg (InfinitePlace.embedding_of_isReal real) (Subtype.ext hi : (⟨i, mem⟩ : E) ^ 2 = -1)
  rw [map_pow, map_neg, map_one] at this
  nlinarith

theorem exists_adicBase (E₀ : IntermediateField ℚ (PadicAlgCl ℓ)) [FiniteDimensional ℚ E₀]
    (σ : PadicAlgCl ℓ →+* ℂ) {c : ℝ} (hc : c < 1) : ∃ (B : AdicBase ℓ) (ι : InfinitePlace B.E),
      (E₀ : Set _) ⊆ Set.range B.j ∧ B.embedding ι = σ.comp B.j ∧ c * B.unit < 2 * Real.log ‖B.radix ι‖ := by
  classical
  obtain ⟨E, _, _, _, j, sub⟩ := exists_isTotallyComplex E₀
  obtain ⟨ϖ, h, two, large⟩ := Adic.exists_isGenerator_concentrated j (.mk (σ.comp j)) hc
  let := (Adic.toIntegers j).toAlgebra
  have coe (a : 𝓞 E) : (algebraMap _ (Adic.integers j) a).1 = j a := rfl
  refine ⟨{
    E, ϖ, j
    embedding := Function.update InfinitePlace.embedding (.mk (σ.comp j)) (σ.comp j)
    mk_embedding w := by rw [Function.update_apply]; split_ifs with h <;> simp [h]
    two_le := two
    Adic := Adic.integers j
    dvd_of_dvd' n a dvd := h.pow_dvd (by simpa [Adic.dvd_iff, coe] using dvd)
    exists_dvd_sub' n x := (Adic.exists_near x (pow_pos h.norm_pos n)).imp fun a lt => by
      simpa [Adic.dvd_iff, coe] using lt.le
    toCl := (Adic.integers j).subtype
    toCl_algebraMap := coe
    dvd_iff := Adic.dvd_iff
    range_eq := Subring.range_subtype _
    isGenerator := h }, .mk (σ.comp j), sub, by simp, large.trans_eq ?_⟩
  rw [Boxes.Base.radix, Boxes.Base.norm_emb_apply, IsTotallyComplex.mult_eq]
  rfl

namespace AdicBase

attribute [simp] toCl_algebraMap

variable (B : AdicBase ℓ)

theorem toCl_injective : Function.Injective B.toCl :=
  (injective_iff_map_eq_zero _).2 fun _ h => zero_dvd_iff.1 (B.dvd_iff.2 (by simp [h]))

theorem norm_le_one (x : B.Adic) : ‖B.toCl x‖ ≤ 1 := by simpa using B.dvd_iff.1 (one_dvd x)

theorem isUnit_iff {x : B.Adic} : IsUnit x ↔ ‖B.toCl x‖ = 1 := by
  rw [isUnit_iff_dvd_one, B.dvd_iff, map_one, norm_one, (B.norm_le_one x).ge_iff_eq]

theorem toCl_gen : B.toCl B.gen = B.j B.ϖ := B.toCl_algebraMap _

theorem norm_gen_pos : 0 < ‖B.toCl B.gen‖ := B.toCl_gen ▸ B.isGenerator.norm_pos

theorem norm_gen_lt : ‖B.toCl B.gen‖ < 1 := B.toCl_gen ▸ B.isGenerator.mem

theorem exists_norm_eq (x : B.Adic) : ∃ a : 𝓞 B.E, ‖B.j a‖ = ‖B.toCl x‖ :=
  Character.Adic.exists_norm_eq ⟨_, B.range_eq.le ⟨x, rfl⟩⟩

theorem norm_emb_le {a : 𝓞 B.E} {R : ℝ} (h : ∀ σ : PadicAlgCl ℓ →+* ℂ, ‖σ (B.j a)‖ ≤ R) : ‖B.emb a‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonempty _).2 fun w => ?_
  obtain ⟨σ, eq⟩ := exists_complexEmbedding B.j (B.embedding w)
  rw [B.emb_apply, ← eq]
  exact h σ

theorem exists_scaled {X : Type} {f : X → B.Adic} (ne : f ≠ 0) :
    ∃ (c : B.E) (f' : X → B.Adic), c ≠ 0 ∧ (∃ x, IsUnit (f' x)) ∧ (∀ x, B.toCl (f' x) = B.j c * B.toCl (f x)) ∧
      ∀ (a : 𝓞 B.E) x, ‖B.j a‖ ≤ ‖B.toCl (f x)‖ → ∃ b : 𝓞 B.E, (b : B.E) = c * a := by
  obtain ⟨x₁, ne⟩ := Function.ne_iff.1 ne
  have : Nonempty X := ⟨x₁⟩
  obtain ⟨x₀, min⟩ : ∃ x₀, ∀ x, f x₀ ∣ f x := ⟨_, fun x => IsDiscreteValuationRing.addVal_le_iff_dvd.1
    (Function.argmin_le (fun x => IsDiscreteValuationRing.addVal B.Adic (f x)) x)⟩
  have pos : 0 < ‖B.toCl (f x₀)‖ :=
    norm_pos_iff.2 ((map_ne_zero_iff _ B.toCl_injective).2 (ne_zero_of_dvd_ne_zero ne (min x₁)))
  obtain ⟨n, lt⟩ := exists_pow_lt_of_lt_one pos B.norm_gen_lt
  obtain ⟨y, hy⟩ : f x₀ ∣ B.gen ^ n := B.dvd_iff.2 (by simpa using lt.le)
  obtain ⟨d, hd⟩ := B.exists_norm_eq y
  have norm : ‖B.j d‖ * ‖B.toCl (f x₀)‖ = ‖B.j B.ϖ‖ ^ n := by
    rw [hd, ← B.toCl_gen, ← norm_pow, ← map_pow, hy, map_mul, norm_mul, mul_comm]
  have le (x) : ‖B.j d‖ * ‖B.toCl (f x)‖ ≤ ‖B.j B.ϖ‖ ^ n := by grw [B.dvd_iff.1 (min x), norm]
  choose f' hf' using fun x => (B.dvd_iff (x := B.gen ^ n) (y := algebraMap _ _ d * f x)).2
    (by simpa [B.toCl_gen] using le x)
  have ϖ_pos := pow_pos B.isGenerator.norm_pos n
  have eq (x) : B.toCl (f' x) = B.j (d / (B.ϖ : B.E) ^ n) * B.toCl (f x) := by
    have := congrArg B.toCl (hf' x)
    simp only [map_mul, map_pow, B.toCl_gen, toCl_algebraMap] at this
    rw [map_div₀, map_pow, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ (by simp [B.ϖ_ne_zero])]
  have one : ‖B.toCl (f' x₀)‖ = 1 := by
    rw [eq, map_div₀, map_pow, div_mul_eq_mul_div, norm_div, norm_mul, norm, norm_pow, div_self ϖ_pos.ne']
  refine ⟨_, f', fun zero => ?_, ⟨x₀, B.isUnit_iff.2 one⟩, eq, fun a x ha => ?_⟩
  · rw [eq, zero] at one
    simp at one
  obtain ⟨b, hb⟩ := B.isGenerator.pow_dvd (n := n) (a := d * a) (by grw [← le x, ← ha]; simp)
  have : (b : B.E) = d / (B.ϖ : B.E) ^ n * a := by
    rw [div_mul_eq_mul_div, eq_div_iff (by simp [B.ϖ_ne_zero]), mul_comm]
    exact_mod_cast hb.symm
  exact ⟨b, this⟩

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {bad : Finset ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}

theorem exists_lift (cont : Continuous τ) (h : ∀ {p φ}, IsGoodFrobenius bad p φ → ∃ a : 𝓞 B.E, τ φ = B.j a) :
    ∃ f : Gal(Ω/ℚ) → B.Adic, ∀ g, B.toCl (f g) = τ g := by
  choose f hf using fun g => B.range_eq.ge ((dense_goodFrobenius Ω bad).induction
    (P := fun g => τ g ∈ Character.Adic.integers B.j)
    (fun _ ⟨_, hφ⟩ => (h hφ).elim fun a eq => eq ▸ Character.Adic.integer_mem B.j a)
    ((Character.Adic.isClosed_integers B.j).preimage cont) g)
  exact ⟨f, hf⟩

theorem exists_tate {χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ} (h : IsTate χ) :
    ∃ χ' : Gal(Ω/ℚ) →* B.Adic, ∀ g, B.toCl (χ' g) = χ g := by
  obtain ⟨f, hf⟩ := B.exists_lift h.isArithmetic.continuous fun {p _} hφ => ⟨p, by simpa using h.apply hφ⟩
  exact ⟨⟨⟨f, B.toCl_injective (by simp [hf])⟩, fun _ _ => B.toCl_injective (by simp [hf])⟩, hf⟩

end AdicBase

end FontaineMazurTheory.Character
