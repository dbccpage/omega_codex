import Gln.GaussianModel.LanglandsGroup.Group.Main
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Energy
import Gln.GaussianModel.Foundations.Motives.Crossings.Main

namespace LanglandsGroupTheory.Countable
open GaussianFoundations GaussianFoundations.Zeros GaussianFoundations.Integers MeasureTheory Filter
open GaussianFoundations.Motives (Onto)
open GaussianFoundations.Motives.Conductors (slice)
open Maass.Legs (Restricts)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z Y : Flow} {M : Cover Θ Z} {N : Cover Θ Y}

structure Crossings (M : Cover Θ Z) where
  𝓔 : Energy Z
  κ : Measure Z
  spectrum : Spectrum Z
  crosses : 𝓔.Crosses κ
  gives : spectrum.Gives 𝓔
  integral : spectrum.Integral
  full : Full κ
  frobenius (p : Nat.Primes) : ∀ᵐ z ∂slice κ p 1, IsFrobenius M p z
  powers {Y : Flow} (q : Onto Z Y) : Y.Lie →
    ∀ᶠ p : Nat.Primes in cofinite, ∃ θ, IsFrobenius M p θ ∧ ∀ j > 0, ∀ᵐ z ∂slice κ p j, IsConj (q θ ^ j) (q z)

variable [Integers.Large L]

instance : Nonempty (Crossings M) := by
  obtain ⟨D, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out M
  have := Zeros.riemann Main.riemann
  have a := Motives.GaloisCurveConstruction.arithmetic R
  have := GaussianFoundations.Crossings.arith a
  obtain ⟨κ, S, s, h⟩ := Motives.GaloisCurveConstruction.exists_spectrum a
  refine ⟨_, κ, S, s.crosses, s.gives, s.integral, s.full, fun p => ?_, fun q lie => ?_⟩
  · obtain ⟨v, l⟩ := (GaussianFoundations.Crossings.exists_length_iff R.curve).2 ⟨p, rfl⟩
    exact (h p v l 1 one_pos).mono fun z ⟨g, u, m, e, x⟩ => x ▸ (isFrobenius_of_stab R l m (by simpa using e)).conj g
  refine (GaussianFoundations.Crossings.eventually_unramified R.curve q lie).mono fun p ⟨v, l, un⟩ => ?_
  obtain ⟨θ, m, e⟩ := l.mem
  refine ⟨θ, isFrobenius_of_stab R l m e, fun j pos => (h p v l j pos).mono fun z ⟨g, u, m', e', x⟩ => ?_⟩
  have : q.hom ((θ ^ j)⁻¹ * u) = 1 := un _ (mul_mem (inv_mem (pow_mem m j)) m') (by simp [Z.pos_mul, e, e'])
  rw [map_mul, map_inv, map_pow, inv_mul_eq_one] at this
  exact this ▸ q.hom.1.map_isConj (isConj_iff.2 ⟨g, x⟩)

namespace Crossings
variable (c : Crossings M)

theorem tame_comp (c' : Crossings N) {f} (r : Restricts M N f) (lie : Y.Lie) {ψ} (t : c'.𝓔.Tame ψ) :
    c.𝓔.Tame (ψ ∘ f) ∧ c.𝓔.E (ψ ∘ f) = c'.𝓔.E ψ := by
  have := Zeros.riemann Main.riemann
  suffices _ from
    have h := Motives.Conductors.energy_pull ⟨f, r.surjective, r.pos_eq⟩ c.crosses c'.crosses c.gives c'.gives c.integral c'.integral this (c'.𝓔.profile t.1)
    ⟨⟨h.1.2 t.1, t.2.comp f.2⟩, h.2 t.1⟩
  filter_upwards [eventually_prime (c.powers ⟨f, r.surjective, r.pos_eq⟩ lie), eventually_prime (c'.powers (.ofHom (.id Y)) lie),
    eventually_prime (eventually_conj N (.id Y) lie)] with p h h' same prime j pos
  obtain ⟨θ, fr, h⟩ := h prime
  obtain ⟨θ', fr', h'⟩ := h' prime
  obtain ⟨g, e⟩ := same prime _ _ (fr.restrict r) fr'
  exact ⟨_, h j pos, (h' j pos).mono fun _ => ((isConj_iff.2 ⟨g, e.symm⟩).pow j).trans⟩

omit [Integers.Large L] in
theorem sum_log_le {P : Finset Nat.Primes} {T : Set Z} (fin : c.κ T ≠ ⊤) (h : ∀ p ∈ P, ∀ z, IsFrobenius M p z → z ∈ T) :
    ∑ p ∈ P, Real.log p ≤ c.κ.real T := by
  have m (p : Nat.Primes) : MeasurableSet (Z.pos ⁻¹' {Real.log p}) := Z.measurable_pos (.singleton _)
  refine le_trans ?_ (ENNReal.toReal_mono fin (measure_mono_ae (s := ⋃ p ∈ P, Z.pos ⁻¹' {Real.log p}) ?_))
  · have e (p : Nat.Primes) : c.κ (Z.pos ⁻¹' {Real.log p}) = .ofReal (Real.log p) := by
      simpa [slice] using Motives.Conductors.slice_univ c.full p.2 one_pos
    rw [measure_biUnion_finset (fun p _ q _ n => (Set.disjoint_singleton.2 fun e =>
      n (GaussianFoundations.Crossings.prime_eq (n := 1) one_ne_zero (by simpa using e))).preimage _) fun p _ => m p, ENNReal.toReal_sum (by simp [e])]
    simp [e, Real.log_natCast_nonneg]
  · have (p : Nat.Primes) := (ae_restrict_iff' (m p)).1 (by simpa [slice] using c.frobenius p : ∀ᵐ z ∂c.κ.restrict _, IsFrobenius M p z)
    filter_upwards [ae_all_iff.2 this] with z k n
    obtain ⟨p, m, e⟩ := Set.mem_iUnion₂.1 n
    exact h p m z (k p e)

end Crossings
end LanglandsGroupTheory.Countable
