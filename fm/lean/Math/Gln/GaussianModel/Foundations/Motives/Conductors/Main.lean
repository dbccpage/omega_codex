import Gln.GaussianModel.Foundations.RiemannHypothesisAndCodes
import Gln.GaussianModel.Foundations.Motives.Conductors.Defs
import Gln.GaussianModel.Foundations.Motives.Conductors.StripZeroSums
import Gln.GaussianModel.Foundations.Motives.Crossings.Defs

namespace GaussianFoundations.Motives.Conductors
open Filter Topology Set MeasureTheory GaussianFoundations.Cross
variable {Z : Flow} {κ : Measure Z} {γ : Z →ₜ* GalQ} {p : ℕ} {H : Subgroup Z} {U : Subgroup GalQ}

theorem TrueMod.pow [U.Normal] (h : TrueMod γ U p H) (l : Z.HasLength H (Real.log p)) {j : ℕ} {z} (m : z ∈ classes H (j * Real.log p)) :
    ∃ σ, IsFrobenius p σ ∧ (σ ^ j)⁻¹ * γ z ∈ U := by
  obtain ⟨g, u, m, e, rfl⟩ := m
  obtain ⟨θ, t, pos⟩ := l.mem
  have i := h.inertia l (mul_mem (inv_mem (pow_mem t j)) m) (by simp [pos, e])
  obtain ⟨σ, s, h⟩ := h
  rw [map_mul, map_inv, ← QuotientGroup.eq] at i
  exact ⟨_, s.conj (γ g), QuotientGroup.eq.1 (by simp [← i, QuotientGroup.eq.2 (h θ t pos)])⟩

theorem Setting.trueMod [Zeros.Riemann] {𝓔 S} (h : Setting 𝓔 κ S γ) (hp : p.Prime) (l : Z.HasLength H (Real.log p))
    (sub : ∀ u ∈ H, ∀ j > (0 : ℕ), Z.pos u = j * Real.log p → u ∈ (slice κ p j).support) : TrueMod γ (inertia p) p H := by
  obtain ⟨θ, t, pos⟩ := l.mem
  obtain ⟨σ, s, k⟩ := h.of_support hp one_pos (sub θ t 1 one_pos (by simpa))
  refine ⟨σ, s, fun u m e => ?_⟩
  obtain ⟨_, rfl, i⟩ := exists_mod_inertia (p := p) (x := γ u) (isCompact_singleton (x := γ θ)) fun U _ o le => by
    have := U.quotient_finite_of_isOpen o
    have n := Nat.pos_of_ne_zero U.index_ne_zero_of_finite
    obtain ⟨τ, -, i⟩ := h.of_support hp n (sub _ (mul_mem (pow_mem t U.index) (mul_mem (inv_mem t) m)) _ n (by simp [pos, e]))
    exact ⟨_, rfl, by simpa [U.mul_mem_cancel_left, U.pow_index_mem] using le i⟩
  simpa [mul_assoc] using mul_mem k i

variable {L : Lin} [World L] [Sheaves L] [Places L] {c : GaussianFoundations.Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem Matches.setting (h : Matches γ c) (k : c.square.energy.Crosses κ) : ∃ S, Setting c.square.energy κ S γ := by
  have := Zeros.riemann Main.riemann
  obtain ⟨⟨C, box⟩, primes⟩ := h.arithmetic
  obtain ⟨S, s⟩ := exists_solved k ⟨|C| + 1, primes.mono fun p h prime => let ⟨v, ℓ, n, l, e⟩ := h prime; ⟨ℓ, n, e, fun j q => by
    simpa using (orbits_point (c.place v) l).le_atom k (fun _ => l) l.pos q (weight_of_quadratic (C := c.square) box _)⟩⟩
  refine ⟨S, k, s.gives, s.integral, fun U o => ?_⟩
  obtain ⟨E, _, gal, sub⟩ := GalQ.exists_field (o.mem_nhds U.one_mem)
  have := (InfiniteGalois.normal_iff_isGalois E).2 gal
  filter_upwards [h.large E] with p e hp j pos
  obtain ⟨F, _, x, l, t⟩ := e hp
  have := l.pos
  have big := (orbits_point x l).le_measure k l.pos.le (by positivity) (fun _ => l.multiple j) (weight_one s.binomial (by positivity))
  have total := slice_univ s.full hp pos
  rw [slice, Measure.restrict_apply_univ] at total
  have m := (isCompact_classes (c.isClosed_periods x) (j * Real.log p)).measurableSet
  rw [slice, ← Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge (t := Z.pos ⁻¹' {j * Real.log p}) (fun _ => pos_of_classes)
    (by simpa [total, iUnion_const] using big) m.nullMeasurableSet (by simp [total]))]
  exact ae_restrict_of_forall_mem m fun z m => (t.pow l m).imp fun _ => And.imp_right (sub ·)

instance : Strips c := ⟨fun h =>
  have := Zeros.riemann Main.riemann
  let ⟨_, k⟩ := exists_crosses c.square
  let ⟨_, s⟩ := h.setting k
  s.strips⟩

instance [LocalCrossings c] : AllPrimes c := ⟨fun h => by
  have := Zeros.riemann Main.riemann
  obtain ⟨_, s⟩ := h.setting c.crosses_total
  have ae (p j : ℕ) : ∀ᵐ v, ∀ᵐ z ∂c.κ v, Z.pos z = j * Real.log p → z ∈ (slice c.κTotal p j).support :=
    Measure.ae_ae_of_ae_bind c.measurable_κ.aemeasurable (ae_imp_of_ae_restrict (s := Z.pos ⁻¹' {j * Real.log p}) Measure.support_mem_ae)
  filter_upwards [c.isLocal, ae_all_iff.2 fun p => ae_all_iff.2 (ae p)] with v loc ae p hp l
  refine s.trueMod hp l fun u m j pos e => Measure.isClosed_support.closure_subset (mem_closure_iff_nhds.2 fun N n => ?_)
  have ne : u ≠ 1 := by rintro rfl; simp [pos.ne', l.pos.ne'] at e
  have near : ∀ᶠ z in 𝓝 u, |Z.pos (u⁻¹ * z)| < Real.log p := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using l.pos)
  obtain ⟨z, ⟨⟨near, ne⟩, n⟩, k, supp⟩ := ((frequently_ae_mem_iff.2 ((Measure.mem_support_iff_forall u).1 ((loc.support ne).2 m) _
    ((near.and (eventually_ne_nhds ne)).and n)).ne').and_eventually ((ae p j).and Measure.support_mem_ae)).exists
  have := l.short _ (mul_mem (inv_mem m) ((loc.support ne).1 supp)) near
  exact ⟨z, n, k (by simp at this; linarith)⟩⟩

end GaussianFoundations.Motives.Conductors
