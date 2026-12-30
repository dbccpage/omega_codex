import Gln.Reciprocity.FontaineMazur.Character.Equidistribution
import Gln.Reciprocity.FontaineMazur.Character.Cover.Existence
import Gln.Reciprocity.FontaineMazur.Character.Galois

open MeasureTheory

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [Fact ℓ.Prime] {Q K : Type} [Group Q] [Group K] [SheetGroup K]
  {bad : Finset ℕ} {q : Gal(Ω/ℚ) →* Q}

variable (K bad q) in
structure Realisation where
  π : K →* Q
  law : Cover.FrobeniusLaw K
  Over : ℕ → K → Gal(Ω/ℚ) → Prop
  onto' : Function.Surjective q
  onto : Function.Surjective π
  isOpen_ker : IsOpen (π.ker : Set K)
  hasCurve : HasCurve law
  good : ∀ {p k φ}, Over p k φ → IsGoodFrobenius bad p φ
  map_eq : ∀ {p k φ}, Over p k φ → π k = q φ
  over_conj : ∀ {p k φ κ γ}, Over p k φ → π κ = q γ → Over p (κ⁻¹ * k * κ) (γ⁻¹ * φ * γ)
  ae_over : ∀ p, ∀ᵐ k ∂law.measure p, ∃ φ, Over p k φ

namespace Realisation

variable (R : Realisation K bad q)

structure Realises (σ : PadicAlgCl ℓ →+* ℂ) (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (f : K → ℂ) : Prop where
  continuous : Continuous f
  eq : ∀ {p k φ}, R.Over p k φ → ∀ i : ℕ, f (k ^ i) = σ (τ (φ ^ i)) / (√p : ℝ) ^ (i * w)

theorem dense : Dense {k | ∃ p φ, R.Over p k φ} := dense_of_ae R.law fun p => (R.ae_over p).mono fun _ h => ⟨p, h⟩

theorem isOpen (S : Subgroup Q) : IsOpen (S.comap R.π : Set K) :=
  Subgroup.isOpen_mono (Subgroup.ker_le_comap ..) R.isOpen_ker

theorem index_eq (S : Subgroup Q) : (S.comap R.π).index = (S.comap q).index := by
  rw [S.index_comap_of_surjective R.onto, S.index_comap_of_surjective R.onto']

theorem exists_isTransversal {ι : Type} {T S : Subgroup Q} {x : ι → Gal(Ω/ℚ)} (h : IsTransversal (T.comap q) (S.comap q) x) :
    ∃ κ : ι → K, (∀ i, R.π (κ i) = q (x i)) ∧ IsTransversal (T.comap R.π) (S.comap R.π) κ := by
  choose κ hκ using fun i => R.onto (q (x i))
  refine ⟨κ, hκ, Subgroup.comap_mono ((Subgroup.comap_le_comap_of_surjective R.onto').1 h.le),
    fun i => by simpa [hκ] using h.mem i, fun k hk => ?_⟩
  obtain ⟨g, hg⟩ := R.onto' (R.π k)
  simpa [hκ, hg] using h.existsUnique g (by simpa [hg] using hk)

namespace Realises

variable {R} {σ : PadicAlgCl ℓ →+* ℂ} {w w' : ℕ} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ} {f f' : K → ℂ}

theorem apply (h : R.Realises σ w τ f) {p k φ} (ov : R.Over p k φ) : f k = σ (τ φ) / (√p : ℝ) ^ w := by
  simpa using h.eq ov 1

theorem one (h : R.Realises σ w τ f) : f 1 = σ (τ 1) := by
  obtain ⟨_, _, _, ov⟩ := R.dense.nonempty
  simpa using h.eq ov 0

theorem unique (h : R.Realises σ w τ f) (h' : R.Realises σ w τ' f') (eq : ∀ g, τ g = τ' g) : f = f' :=
  h.continuous.ext_on R.dense h'.continuous fun _ ⟨_, _, ov⟩ => by rw [h.apply ov, h'.apply ov, eq]

theorem sum {ι : Type} [Fintype ι] {τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ} {f : ι → K → ℂ} (h : ∀ i, R.Realises σ w (τ i) (f i)) :
    R.Realises σ w (fun g => ∑ i, τ i g) fun k => ∑ i, f i k :=
  ⟨continuous_finsetSum _ fun i _ => (h i).continuous, fun ov n => by simp [(h _).eq ov, Finset.sum_div]⟩

theorem mul (h : R.Realises σ w τ f) (h' : R.Realises σ w' τ' f') : R.Realises σ (w + w') (τ * τ') (f * f') :=
  ⟨h.continuous.mul h'.continuous, fun ov n => by simp [h.eq ov, h'.eq ov, mul_add, pow_add, div_mul_div_comm]⟩

theorem conj (h : R.Realises σ w τ f) {κ γ} (eq : R.π κ = q γ) :
    R.Realises σ w (fun g => τ (γ⁻¹ * g * γ)) fun k => f (κ⁻¹ * k * κ) := by
  refine ⟨h.continuous.comp (by fun_prop), fun {p k φ} ov i => ?_⟩
  have h₁ := conj_pow (i := i) (a := κ⁻¹) (b := k)
  have h₂ := conj_pow (i := i) (a := γ⁻¹) (b := φ)
  rw [inv_inv] at h₁ h₂
  rw [← h₁, ← h₂, h.eq (R.over_conj ov eq)]

theorem restrict (h : R.Realises σ w τ f) (S : Subgroup Q) : R.Realises σ w (res (S.comap q) τ) (res (S.comap R.π) f) := by
  refine ⟨IsClopen.continuous_indicator ⟨Subgroup.isClosed_of_isOpen _ (R.isOpen S), R.isOpen S⟩ h.continuous,
    fun {p k φ} ov i => ?_⟩
  have : k ^ i ∈ S.comap R.π ↔ φ ^ i ∈ S.comap q := by simp [R.map_eq ov]
  by_cases mem : φ ^ i ∈ S.comap q
  · rw [res_of_mem mem, res_of_mem (this.2 mem), h.eq ov]
  · rw [res_of_notMem mem, res_of_notMem (mt this.1 mem), map_zero, zero_div]

end Realises

end Realisation

theorem exists_realisation [IsGalois ℚ Ω] [IsAlgClosed Ω] [Finite Q] (σ : PadicAlgCl ℓ →+* ℂ) (ell : ℓ ∈ bad)
    (onto : Function.Surjective q) (isOpen : IsOpen (q.ker : Set Gal(Ω/ℚ))) (inertia : inertiaOutside Ω bad ≤ q.ker)
    {w : ℕ} {s : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)} (finite : s.Finite)
    (member : ∀ τ ∈ s, ∃ H, q.ker ≤ H ∧ IsArithmetic bad H w τ ∧ IsIrreducibleTrace H τ) :
    ∃ (K : Type) (_ : Group K) (_ : SheetGroup K) (R : Realisation K bad q), ∀ τ ∈ s, ∃ f, R.Realises σ w τ f ∧
      FiniteDimensional ℂ (translates f) ∧ Module.finrank ℂ (translates f) ≤ Module.finrank (PadicAlgCl ℓ) (translates τ) := by
  let list := {τ' | ∃ τ ∈ s, ∃ γ, τ' = fun g => τ (γ⁻¹ * g * γ)}
  have hl : IsList bad q (fun _ => w) list := by
    refine ⟨ell, onto, isOpen, inertia, ?_, ?_, ?_, fun _ _ _ => rfl⟩
    · choose x hx using onto
      refine (finite.image2 (fun τ c g => τ ((x c)⁻¹ * g * x c)) Set.finite_univ).subset ?_
      rintro _ ⟨τ, hτ, γ, rfl⟩
      obtain ⟨H, le, ar, -⟩ := member τ hτ
      refine ⟨τ, hτ, q γ, trivial, funext fun g => ?_⟩
      rw [← ar.isTrace.conj (γ⁻¹ * x (q γ)) (le (by simp [hx])) (γ⁻¹ * g * γ)]
      simp [mul_assoc]
    · rintro _ ⟨τ, hτ, γ, rfl⟩
      obtain ⟨H, le, ar, irr⟩ := member τ hτ
      refine ⟨_, ?_, ar.conjugate γ, by simpa only [inv_inv] using irr.conjugate γ⁻¹⟩
      exact fun g hg => Subgroup.mem_comap.2 (le (by simp [MonoidHom.mem_ker.1 hg]))
    · rintro _ ⟨τ, hτ, γ, rfl⟩ γ'
      exact ⟨τ, hτ, γ' * γ, by simp [mul_assoc]⟩
  obtain ⟨K, _, _, law, π, f, h⟩ := hl.exists_isCover σ
  refine ⟨K, ‹_›, ‹_›, ⟨π, law, _, onto, h.onto, h.isOpen, h.hasCurve, ?_, ?_, ?_, h.frobenius⟩, fun τ hτ => ?_⟩
  · exact fun ov => ov.1
  · exact fun ov => ov.2.1
  · rintro p k φ κ γ ⟨good, map, eq⟩ e
    refine ⟨⟨good.1, good.2, by simpa using good.3.conj γ⁻¹⟩, by simp [map, e], fun τ hτ i => ?_⟩
    have h₁ := conj_pow (i := i) (a := κ⁻¹) (b := k)
    have h₂ := conj_pow (i := i) (a := γ⁻¹) (b := φ)
    rw [inv_inv] at h₁ h₂
    rw [h₁, h₂, ← h.conj τ hτ κ γ e, eq _ (hl.conj_mem τ hτ γ)]
  · have mem : τ ∈ list := ⟨τ, hτ, 1, by simp⟩
    exact ⟨f τ, ⟨h.continuous τ mem, fun ov => ov.2.2 τ mem⟩, h.finite τ mem, h.finrank_le τ mem⟩

end FontaineMazurTheory.Character
