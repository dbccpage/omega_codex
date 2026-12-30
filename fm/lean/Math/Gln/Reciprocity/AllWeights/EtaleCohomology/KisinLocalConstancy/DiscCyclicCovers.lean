import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.Specialisation
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.TotallyRamifiedKummer
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.KummerCharacter

noncomputable section

open WithZero

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] (𝓕 : Family ℓ A)
  {k Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]

namespace Trivial

theorem map_congr {B B' : Type} [CommRing B] [CommRing B'] {a : A →+* B} {a' : A →+* B'} {j j' : B →+* B'} (e : j = j')
    (h : j.comp a = a') (h' : j'.comp a = a') : 𝓕.map j h = 𝓕.map j' h' := by
  subst e; rfl

def action {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] {a : A →+* Ω}
    (fix : ∀ γ : Gal(Ω/M), (γ : Ω →+* Ω).comp a = a) : Gal(Ω/M) →* Module.End ℤ_[ℓ] (𝓕.T a) where
  toFun γ := 𝓕.map (γ : Ω →+* Ω) (fix γ)
  map_one' := (map_congr 𝓕 (RingHom.ext fun _ => rfl) _ rfl).trans (𝓕.map_id rfl)
  map_mul' γ δ := (map_congr 𝓕 (j' := (γ : Ω →+* Ω).comp (δ : Ω →+* Ω)) (RingHom.ext fun _ => rfl) _
    (by rw [RingHom.comp_assoc, fix, fix])).trans (𝓕.map_comp (fix δ) (fix γ) _)

theorem fixed_of_pow_eq {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] {ζ β : M} (root : IsPrimitiveRoot ζ ℓ) {α : Ω}
    (pow : α ^ ℓ = algebraMap M Ω (β ^ ℓ)) (γ : Gal(Ω/M)) : γ α = α := by
  have pos : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  by_cases zero : β = 0
  · rw [zero, zero_pow pos, map_zero, pow_eq_zero_iff pos] at pow
    rw [pow, map_zero]
  · have zero' : algebraMap M Ω β ≠ 0 := (map_ne_zero _).2 zero
    have one : (α / algebraMap M Ω β) ^ ℓ = 1 := by
      rw [div_pow, pow, map_pow, div_self (pow_ne_zero _ zero')]
    obtain ⟨i, -, hi⟩ := (root.map_of_injective (algebraMap M Ω).injective).eq_pow_of_pow_eq_one one
    have : α = algebraMap M Ω (ζ ^ i * β) := by
      rw [map_mul, map_pow, hi, div_mul_cancel₀ _ zero']
    rw [this, AlgEquiv.commutes]

theorem ne_top {M : Type} [Field M] (v : Valuation M ℤᵐ⁰) {u : M} (ne : log (v u) ≠ 0) : v.valuationSubring ≠ ⊤ := by
  intro top
  have le (x : M) : v x ≤ 1 := (Valuation.mem_valuationSubring_iff v x).1 (top ▸ ValuationSubring.mem_top x)
  by_cases zero : u = 0
  · exact ne (by rw [zero, map_zero, log_zero])
  · have pos : 0 < v u := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 zero)
    have := le u⁻¹
    rw [map_inv₀, inv_le_one₀ pos] at this
    exact ne (by rw [le_antisymm (le u) this, log_one])

end Trivial

theorem Family.map_eq_id (one : OneVariable k Ω) {M : IntermediateField k Ω} [Algebra.IsAlgebraic M Ω] {I : Type}
    {v : I → Valuation M ℤᵐ⁰} (const : ∀ c x, v c (algebraMap k M x) ≤ 1)
    (kummer : ∀ u : M, (∀ c, (ℓ : ℤ) ∣ log (v c u)) → ∃ α : M, α ^ ℓ = u)
    {a : A →+* Ω} (mem : ∀ x, ∃ y : M, (y : Ω) = a x ∧ ∀ c, v c y ≤ 1)
    (level : ∀ (η : Gal(Ω/M)) (h : (η : Ω →+* Ω).comp a = a) t, ∃ s, 𝓕.map (η : Ω →+* Ω) h t - t = (ℓ : ℤ_[ℓ]) • s)
    (η : Gal(Ω/M)) (h : (η : Ω →+* Ω).comp a = a) : 𝓕.map (η : Ω →+* Ω) h = LinearMap.id := open Trivial IntermediateField in by
  have fix (γ : Gal(Ω/M)) : (γ : Ω →+* Ω).comp a = a := RingHom.ext fun x => by
    obtain ⟨y, hy, -⟩ := mem x
    change γ (a x) = a x
    rw [← hy]; exact γ.commutes y
  by_contra ne
  have := 𝓕.finite a
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois M Ω := inferInstance
  obtain ⟨χ, n, χne, hχ⟩ := exists_character (action 𝓕 fix) (fun γ => level γ (fix γ))
    (fun e => ne (DFunLike.congr_fun e η))
  obtain ⟨S, hS⟩ := 𝓕.smooth (L := M) a (fun x => (mem x).imp fun y hy => hy.1) n
  have : NeZero (ℓ : k) := ⟨Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k ℓ
  have root := hζ.map_of_injective (algebraMap k M).injective
  obtain ⟨α, u, pow, hα⟩ := exists_kummer root χ S fun γ hγ => hχ γ (hS γ hγ (fix γ))
  obtain ⟨γ, hγ⟩ : ∃ γ, χ γ ≠ 1 := by
    by_contra! all
    exact χne (MonoidHom.ext all)
  refine hγ ((hα γ).1 ?_)
  by_cases dvd : ∀ c, (ℓ : ℤ) ∣ log (v c u)
  · obtain ⟨β, rfl⟩ := kummer u dvd
    exact fixed_of_pow_eq root pow γ
  obtain ⟨c, hc⟩ := not_forall.1 dvd
  obtain ⟨O, hO⟩ := exists_valuationSubring_over Ω (v c).valuationSubring
  have inO (y : M) (le : v c y ≤ 1) : (y : Ω) ∈ O := by
    have : y ∈ O.comap (algebraMap M Ω) := hO ▸ le
    exact this
  have hO' : (O.comap (γ.symm : Ω →+* Ω)).comap (algebraMap M Ω) = (v c).valuationSubring := by
    rw [← hO]; ext y
    change γ.symm (algebraMap M Ω y) ∈ O ↔ algebraMap M Ω y ∈ O
    rw [AlgEquiv.commutes]
  obtain ⟨σ, hσ⟩ := exists_conj_valuationSubring (comap_adjoin_eq (v c) Fact.out pow hc hO hO')
  have top : O ≠ ⊤ := by
    rintro rfl
    exact ne_top (v c) (u := u) (fun e => hc (e ▸ dvd_zero _)) (hO ▸ rfl)
  obtain ⟨b, e, he⟩ := 𝓕.exists_specialisation one (O := O) (fun x => inO _ (const c x)) top (a := a) fun x => by
    obtain ⟨y, hy, le⟩ := mem x
    exact hy ▸ inO y (le c)
  let δ : Gal(Ω/M) := σ.restrictScalars M * γ
  obtain ⟨h₀, hδ⟩ := he δ.toRingEquiv (RingHom.id k) (fun x => δ.commutes (algebraMap k M x))
    (fun x => (hσ (γ x)).trans (by
      change γ.symm (γ x) ∈ O ↔ x ∈ O
      rw [AlgEquiv.symm_apply_apply])) (fix δ)
  have triv : δ α = α := (hα δ).2 (hχ δ fun t => ⟨0, by
    have := hδ t
    rw [𝓕.map_id] at this
    rw [smul_zero, sub_eq_zero]
    exact e.injective this⟩)
  exact σ.injective (triv.trans (σ.commutes ⟨α, mem_adjoin_simple_self M α⟩).symm)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
