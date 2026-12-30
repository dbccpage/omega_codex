import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.PowerSums

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Filter
open scoped Classical ComplexConjugate
variable {p ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {w w' : ℤ} {f g u : GalQ → ℂ} {H H' : Subgroup GalQ}

theorem radius_pos (h : p.Prime) (w) : 0 < radius p w := Real.rpow_pos_of_pos (mod_cast h.pos) _

@[simp] theorem radius_zero : radius p 0 = 1 := by simp [radius]

theorem radius_add (h : p.Prime) (w w') : radius p (w + w') = radius p w * radius p w' := by
  simp only [radius, Int.cast_add, add_div, Real.rpow_add (Nat.cast_pos.2 h.pos)]

theorem radius_neg : radius p (-w) = (radius p w)⁻¹ := by simp [radius, neg_div, Real.rpow_neg]

theorem radius_two_mul : radius p (2 * w) = (p : ℝ) ^ w := by simp [radius]

theorem radius_nat_mul (n : ℕ) : radius p (n * w) = radius p w ^ n := by
  rw [radius, radius, ← Real.rpow_mul_natCast p.cast_nonneg]; push_cast; ring_nf

theorem radius_sq : radius p w ^ 2 = (p : ℝ) ^ w := (radius_nat_mul 2).symm.trans radius_two_mul

theorem strictMono_radius (h : p.Prime) : StrictMono (radius p) := fun a b l =>
  Real.rpow_lt_rpow_of_exponent_lt (mod_cast h.one_lt) (by gcongr)

def WeightAt (H : Subgroup GalQ) (f : GalQ → ℂ) (w : ℤ) (p : ℕ) : Prop :=
  ∀ σ (j : ℕ), IsFrobMod p σ → σ ^ j ∈ H → ∀ z ∈ eigen f (σ ^ j), ‖z‖ = radius p w ^ j

namespace OfWeight

theorem zero : OfWeight 0 w := ⟨0, by simp⟩

theorem add (h : OfWeight f w) (k : OfWeight g w) : OfWeight (f + g) w := by
  obtain ⟨⟨A, h⟩, B, k⟩ := And.intro h k
  exact ⟨A + B, (h.and k).mono fun p h σ m j => add_mul A B _ ▸ norm_add_le_of_le (h.1 σ m j) (h.2 σ m j)⟩

theorem mul (h : OfWeight f w) (k : OfWeight g w') : OfWeight (f * g) (w + w') := by
  obtain ⟨⟨A, h⟩, B, k⟩ := And.intro h k
  exact ⟨A * B, (h.and k).mono fun p h σ m j => (norm_mul_le_of_le (h.1 σ m j) (h.2 σ m j)).trans_eq (by rw [radius_add p.2, mul_zpow]; ring)⟩

theorem of_bounded {C : ℝ} (h : ∀ σ, ‖f σ‖ ≤ C) : OfWeight f 0 := ⟨C, by simp [h]⟩

protected theorem unit : OfWeight (unit H) 0 := of_bounded (C := 1) fun σ => by rw [unit_apply]; split_ifs <;> simp

theorem restrict (h : OfWeight f w) : OfWeight (unit H * f) w := by simpa using OfWeight.unit.mul h

theorem smul (h : OfWeight f w) (a : ℂ) : OfWeight (a • f) w := zero_add w ▸ (of_bounded (f := fun _ => a) fun _ => le_rfl).mul h

theorem nsmul (h : OfWeight f w) (n : ℕ) : OfWeight (n • f) w := Nat.cast_smul_eq_nsmul ℂ n f ▸ h.smul n

theorem multiset_sum {s : Multiset (GalQ → ℂ)} (h : ∀ f ∈ s, OfWeight f w) : OfWeight s.sum w := s.sum_induction (OfWeight · w) (fun _ _ => add) zero h

theorem sum {I : Type*} {s : Finset I} {f : I → GalQ → ℂ} (h : ∀ i ∈ s, OfWeight (f i) w) : OfWeight (∑ i ∈ s, f i) w :=
  s.sum_induction f (OfWeight · w) (fun _ _ => add) zero h

theorem pow (h : OfWeight f w) : ∀ n : ℕ, OfWeight (f ^ n) (n * w)
  | 0 => by simpa using OfWeight.unit (H := ⊤)
  | n + 1 => by simpa [pow_succ, add_mul] using (h.pow n).mul h

protected theorem dual (h : OfWeight f w) : OfWeight (dual f) (-w) :=
  h.imp fun _ h => h.mono fun p h σ m j => by simpa [dual, radius_neg] using h σ m (-j)

protected theorem star (h : OfWeight f w) : OfWeight (conj f) w := by simpa [OfWeight] using h

protected theorem conjugate (h : OfWeight f w) (τ) : OfWeight (conjugate τ f) w :=
  h.imp fun _ h => h.mono fun p h σ m j => by have := h _ (m.conj τ⁻¹) j; rwa [conj_zpow, inv_inv] at this

protected theorem induce (h : OfWeight f w) : OfWeight (induce H H' f) w := sum fun τ _ => h.conjugate τ

end OfWeight

theorem Systems.IsChar.ofWeight_iff (c : IsChar H f) : OfWeight f w ↔ ∀ᶠ p : Nat.Primes in cofinite, WeightAt H f w p := by
  have le {f w} (c : IsChar H f) (h : OfWeight f w) : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ σ (j : ℕ), IsFrobMod p σ → σ ^ j ∈ H → ∀ z ∈ eigen f (σ ^ j), ‖z‖ ≤ radius p w ^ j := by
    obtain ⟨C, h⟩ := h
    refine h.mono fun p h σ j m i z => Traces.norm_le_of_sums (pow_pos (radius_pos p.2 w) j) ⟨C, fun n => ?_⟩
    simpa only [← c.apply_pow i, zpow_natCast, pow_mul] using h σ m (j * n : ℕ)
  refine ⟨fun h => ?_, fun h => ⟨dim f, h.mono fun p h σ m j => ?_⟩⟩
  · filter_upwards [le c h, le c.dual h.dual] with p a b σ j m i z e
    obtain ⟨n, d⟩ := c.mem_eigen_dual i e
    have := b σ j m i _ d
    rw [norm_inv, radius_neg, inv_pow, inv_le_inv₀ (norm_pos_iff.2 n) (pow_pos (radius_pos p.2 w) j)] at this
    exact (a σ j m i z e).antisymm this
  by_cases i : σ ^ j ∈ H
  swap; · have := radius_pos p.2 w; rw [c.eq_zero i, norm_zero]; positivity
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · exact c.norm_le i fun z e => (h σ n m i z e).le
  · simp only [zpow_neg, zpow_natCast, inv_mem_iff] at i ⊢
    simpa [dual, dim] using c.dual.norm_le i (B := (radius p w ^ n)⁻¹) fun z e => by
      simp [← h σ n m i _ (dual_dual f ▸ (c.dual.mem_eigen_dual i e).2)]

namespace OfWeight

theorem unique [H.FiniteIndex] (h : OfWeight u w) (k : OfWeight u w') (i : IsIrr H u) : w = w' := by
  obtain ⟨p, h, k⟩ := ((i.isChar.ofWeight_iff.1 h).and (i.isChar.ofWeight_iff.1 k)).exists
  obtain ⟨j, pos, -, m⟩ := H.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero (frobOf p)
  obtain ⟨z, e⟩ := Multiset.card_pos_iff_exists_mem.1 (i.isChar.card_eigen m ▸ i.dim_pos)
  have f := (isFrobenius_frobOf p.2).mod
  exact (strictMono_radius p.2).injective ((pow_left_inj₀ (radius_pos p.2 _).le (radius_pos p.2 _).le pos.ne').1
    ((h _ j f m z e).symm.trans (k _ j f m z e)))

variable [Calculus]

theorem of_mem (h : OfWeight f w) (c : IsChar H f) (m : u ∈ pieces H f) : OfWeight u w :=
  (isIrr_of_mem m).isChar.ofWeight_iff.2 <| (c.ofWeight_iff.1 h).mono fun _ h σ j k i z e =>
    h σ j k i z (c.eigen_eq_bind i ▸ Multiset.mem_bind.2 ⟨u, m, e⟩)

protected theorem cycloPow (ι : ℚ_[ℓ] →+* ℂ) (j) : OfWeight (cycloPow ι j) (2 * j) := by
  refine ⟨1, (eventually_primes_iff.2 ((eventually_ne_atTop ℓ).mono fun _ h _ => h)).mono fun p n σ m i => ?_⟩
  rw [map_zpow, cycloPow_apply, Operations.cyclo_frob p.2 n m]
  simp [radius_two_mul]

theorem twist (h : OfWeight f w) (ι : ℚ_[ℓ] →+* ℂ) (j) : OfWeight (cycloPow ι j * f) (2 * j + w) := (OfWeight.cycloPow ι j).mul h

end OfWeight

theorem mul_cyclo_zpow (j : ℤ) : u * cyclo ι ^ j = cycloPow ι j * u := mul_comm ..

theorem twists_iff : Twists ι f g ↔ ∃ j, g = cycloPow ι j * f := by simp only [Twists, mul_cyclo_zpow]

theorem ofWeight_weightPart : OfWeight (weightPart H f w) w := .multiset_sum fun _ m => (Multiset.mem_filter.1 m).2

theorem pieces_weightPart [Calculus] : pieces H (weightPart H f w) = (pieces H f).filter (OfWeight · w) :=
  Characters.pieces_sum fun _ m => isIrr_of_mem (Multiset.mem_of_mem_filter m)

end GaussianFoundations.SlidingFunctions
