import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.Fractions
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.Place
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Defs

namespace GaussianFoundations.SlidingFunctions.Traces
open GaussianFoundations.Motives Systems Filter Polynomial
open Integers (HoldsForMostPlaces most_iff most_le_likely likely_of_ae)
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ p : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {σ τ : GalQ} {β : ℝ}

theorem f_coe (σ : k.fixingSubgroup) : S.f σ = (S.ρ σ).trace := dite_eq_left σ.2

theorem f_eq_zero (h : σ ∉ k.fixingSubgroup) : S.f σ = 0 := dite_eq_right h

theorem trace_pow (σ : k.fixingSubgroup) (j : ℕ) : (S.ρ σ ^ j).trace = S.f (σ ^ j) := by rw [← map_pow, ← f_coe]; rfl

theorem map_inertia (g : S.Good p) (m : σ ∈ inertia p) : ∃ τ, S.ρ τ = 1 ∧ τ.1 = σ :=
  (inertia_le (H := S.ρ.toMonoidHom.ker.map (Subgroup.subtype _)) (k.fixingSubgroup_isClosed.isClosedMap_subtype_val _
    (isClosed_singleton.preimage (map_continuous S.ρ)))).2 (fun _ i => let ⟨_, e⟩ := g.unramified i; ⟨_, e, rfl⟩) m

theorem inertia_le (g : S.Good p) : inertia p ≤ k.fixingSubgroup := fun _ m => let ⟨τ, _, e⟩ := map_inertia g m; e ▸ τ.2

theorem f_congr (g : S.Good p) (h : σ⁻¹ * τ ∈ inertia p) (j : ℕ) : S.f (τ ^ j) = S.f (σ ^ j) := by
  obtain ⟨i, o, e⟩ := map_inertia g (QuotientGroup.eq.1 (show (↑(σ ^ j) : GalQ ⧸ inertia p) = ↑(τ ^ j) by simp [QuotientGroup.eq.2 h]))
  rw [← eq_inv_mul_iff_mul_eq.1 e]
  by_cases m : σ ^ j ∈ k.fixingSubgroup
  · exact (f_coe (⟨_, m⟩ * i)).trans (by rw [map_mul, o, mul_one, ← f_coe])
  · rw [f_eq_zero m, f_eq_zero (mt (mul_mem_cancel_right i.2).1 m)]

theorem ConjMod.f_eq (g : S.Good p) (h : ConjMod p k.fixingSubgroup σ τ) (j : ℕ) : S.f (τ ^ j) = S.f (σ ^ j) := by
  obtain ⟨a, m, i⟩ := h
  rw [f_congr g i, conj_pow]
  by_cases n : σ ^ j ∈ k.fixingSubgroup
  · generalize σ ^ j = b at n
    lift a to k.fixingSubgroup using m
    lift b to k.fixingSubgroup using n
    rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, ← Subgroup.coe_mul, f_coe, map_mul, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left, f_coe]
  · rw [f_eq_zero n, f_eq_zero (by rwa [mul_mem_cancel_right (inv_mem m), mul_mem_cancel_left m])]

theorem exists_poly {χ : ℚ_[ℓ][X]} {P : ℝ → ℤ[X] → Prop} (h : ∀ β, SmallTraces S.ρ β → ∃ Q, χ = Q.map (Int.castRingHom _) ∧ P β Q) :
    ∃ Q, χ = Q.map (Int.castRingHom _) ∧ ∀ β, SmallTraces S.ρ β → P β Q := by
  obtain ⟨Q, e, -⟩ := h _ S.small.choose_spec
  exact ⟨Q, e, fun β s => let ⟨_, f, h⟩ := h β s; map_injective (Int.castRingHom ℚ_[ℓ]) Int.cast_injective (e.symm.trans f) ▸ h⟩

def Congruences : Prop := ∀ {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {p σ β}, 0 < S.r → S.Good p →
  IsFrobMod p σ → SmallTraces S.ρ β → Approximable (fun j => S.f (σ ^ j)) (p ^ β)

class Inputs : Prop where
  [ideals (k : IntermediateField ℚ Qbar) [NumberField k] : Ideals k]
  [densities : Densities]
  [links {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : System k ℓ) : Links S]

attribute [scoped instance] Inputs.ideals Inputs.densities Inputs.links

instance [Calculus] : Inputs := {}

variable [Inputs]

theorem most_small {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)
    (h : SmallTraces S.ρ β) : ∃ C > 0, HoldsForMostPlaces D fun ω => ∃ a : ℤ, S.f (T.galois (T.θ ω)) = a ∧ |(a : ℝ)| ≤ C * (ω.1 : ℝ) ^ β := by
  obtain ⟨C, h⟩ := h
  refine ⟨max C 1, by positivity, most_iff.2 ?_⟩
  filter_upwards [most_iff.1 ((Densities.most_iff (D := D)).2 (Densities.densityOne_iff.1 h)),
    most_le_likely (likely_of_ae (D := D) (Q := fun ω => S.Good ω.1 ∧ IsFrobMod ω.1 (T.galois (T.θ ω)))
      ((eventually_primes_iff.2 (Links.eventually_good (S := S))).mono fun p g => (T.isFrobenius p).mono fun _ f => ⟨g, f⟩))] with ω h ⟨g, τ, f, i⟩
  rw [← pow_one (T.galois _), f_congr g i, pow_one]
  by_cases m : τ ∈ k.fixingSubgroup
  swap; · exact ⟨0, by simp [f_eq_zero m], by simp only [Int.cast_zero, abs_zero]; positivity⟩
  obtain ⟨𝔭, o, s, -⟩ := Ideals.exists_selects g.prime f (inertia_le g)
  have s : Selects τ (𝔭 1) := by simpa using s 1
  have d := Nat.dvd_one.1 (s.pow_mem.1 (by rwa [pow_one]))
  have n : normOf (𝔭 1) = ω.1 := by rw [Ideals.normOf_eq, d, (o _).2 ⟨1, rfl⟩, pow_one]
  obtain ⟨a, e, l⟩ := h _ n _ s.isFrobAt
  exact ⟨a, by simpa [← f_coe, d] using e, by grw [l, n, ← le_max_left]⟩

theorem Congruences.integerTraces (h : Congruences) : IntegerTraces := by
  rintro k _ ℓ _ S 𝔭 ⟨p, g, m⟩
  obtain rfl : primeOf 𝔭 = p := (Ideals.natCast_mem g.prime).1 m
  rcases S.r.eq_zero_or_pos with r | r
  · have : IsEmpty (Fin S.r) := by rw [r]; infer_instance
    exact ⟨1, by simp, by simp⟩
  obtain ⟨τ, s, i⟩ := Ideals.isFrobAt_exists_pow (Ideals.isFrobAt_frobAt 𝔭) (inertia_le g)
  have := g.prime.pos
  obtain ⟨Q, e, b⟩ := exists_poly (S := S) fun β t => Fractions.charpoly (A := S.ρ (frobAt 𝔭)) (B := (primeOf 𝔭 ^ β) ^ degOf 𝔭) (by positivity) <|
    Approximable.fractions (by positivity) <| by
      simpa only [trace_pow, f_congr g i, pow_mul] using (h r g s.isFrobenius.mod t).comp_mul (degOf 𝔭)
  refine ⟨Q, fun σ f => ?_, fun β => by simpa only [Ideals.normOf_eq, Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg _)] using b β⟩
  obtain ⟨a, i⟩ := Ideals.isFrobAt_exists_conj (Ideals.isFrobAt_frobAt 𝔭) f
  rw [← mul_inv_cancel_left (a * frobAt 𝔭 * a⁻¹) σ, map_mul, show S.ρ (_ * σ) = 1 from (g.unramified (Ideals.inInertiaAt_inInertia i)).2, mul_one,
    map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left, e]

end GaussianFoundations.SlidingFunctions.Traces
