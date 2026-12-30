import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.RationalLabels
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.RiemannHypothesis

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers Filter Statement
open GaussianFoundations.Ideles (Place pnorm)
open Maass.Legs (primesAbove)

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {E : Type} [Field E] [NumberField E]
  {α β : Place E → Multiset ℂ} {γ : Place ℚ → Multiset ℂ}

namespace Represents

private theorem map {Φ : Multiset ℂ → Multiset ℂ} (h : Represents Θ α)
    (c : ∀ {Z : Flow} {H : Subgroup Z} {a : H → _}, Forms.IsSpectrum a → Forms.IsSpectrum fun g => Φ (a g)) : Represents Θ fun v => Φ (α v) :=
  let ⟨_, _, Λ, h⟩ := h
  let ⟨_, s, e⟩ := Forms.represents_iff.1 h
  ⟨_, _, Λ, Forms.represents_iff.2 ⟨_, c s, e.mono fun _ e u m => congrArg Φ (e u m)⟩⟩

private theorem map₂ {Φ : Multiset ℂ → Multiset ℂ → Multiset ℂ} (h : Represents Θ α) (k : Represents Θ β)
    (c : ∀ {Z : Flow} {H : Subgroup Z} {a b : H → _}, Forms.IsSpectrum a → Forms.IsSpectrum b → Forms.IsSpectrum fun g => Φ (a g) (b g)) :
    Represents Θ fun v => Φ (α v) (β v) :=
  let ⟨_, ⟨⟨Λ⟩, h⟩, _, k⟩ := (h.eventually.and k.eventually).exists
  let ⟨_, s, e⟩ := Forms.represents_iff.1 (h Λ)
  let ⟨_, t, f⟩ := Forms.represents_iff.1 (k Λ)
  ⟨_, _, Λ, Forms.represents_iff.2 ⟨_, c s t, (e.and f).mono fun _ e u m => congrArg₂ Φ (e.1 u m) (e.2 u m)⟩⟩

theorem add (h : Represents Θ α) (k : Represents Θ β) : Represents Θ fun v => α v + β v := h.map₂ k .add

protected theorem tensor (h : Represents Θ α) (k : Represents Θ β) : Represents Θ fun v => tensor (α v) (β v) := h.map₂ k .tensor

protected theorem symmetric (h : Represents Θ α) (m : ℕ) : Represents Θ fun v => symmetric m (α v) := h.map (·.functor (Forms.isFunctor_symmetric m))

protected theorem exterior (h : Represents Θ α) (m : ℕ) : Represents Θ fun v => exterior m (α v) := h.map (·.functor (Forms.isFunctor_exterior m))

theorem dual (h : Represents Θ α) : Represents Θ fun v => (α v).map (·⁻¹) := h.map .dual

theorem restrict (h : Represents Θ γ) (Λ : Labels N E)
    (e : ∀ᶠ p : Nat.Primes in cofinite, ∀ w ∈ primesAbove ℚ p, ∀ v ∈ primesAbove E p, α v = (γ w).map (· ^ primeDegree v)) : Represents Θ α := by
  have zero : Represents Θ fun _ : Place E => 0 := ⟨_, _, Λ, Forms.represents_iff.2 ⟨_, Forms.isSpectrum_zero, by simp⟩⟩
  obtain ⟨M, ⟨⟨Γ⟩, k⟩, ⟨Λ⟩, -⟩ := (h.eventually.and zero.eventually).exists
  obtain ⟨a, spec, k⟩ := Forms.represents_iff.1 (k Γ)
  have le : Λ.group ≤ Γ.group := le_top.trans (Subgroup.index_eq_one.1 (Γ.index.trans (Module.finrank_self ℚ))).ge
  refine ⟨_, _, Λ, Forms.represents_iff.2 ⟨_, spec.comp (Subgroup.inclusion le) (continuous_inclusion le), Maass.Legs.eventually_primesAbove.1 ?_⟩⟩
  filter_upwards [e, Maass.Legs.eventually_primesAbove.2 k, Γ.eventually_prime] with p e k prime v m u ⟨_, q, θ, n, fr, pow⟩
  obtain rfl : q = p := by
    obtain ⟨_, -, under⟩ := SlidingFunctions.Consequences.existsUnique_under v
    exact Subtype.ext (((under q q.2).1 (Maass.Legs.mem_primesAbove.1 n)).symm.trans ((under p p.2).1 (Maass.Legs.mem_primesAbove.1 m)))
  obtain ⟨w, n, -, z, val, frob⟩ := prime θ fr
  obtain ⟨_, f, -, sum⟩ := spec
  rw [e w n v m, ← k w n z frob, show Subgroup.inclusion le u = z ^ primeDegree v from Subtype.ext (by simp [pow, val, Forms.primeDegree_rat])]
  refine Motives.Arithmetic.eq_of_power_sums fun j => (sum _ j).symm.trans ?_
  rw [← pow_mul, sum]; simp [Forms.powerSum, pow_mul]

theorem induce (h : Represents Θ α) (e : ∀ᶠ p : Nat.Primes in cofinite, ∀ w ∈ primesAbove ℚ p, 0 ∉ γ w ∧ ∀ x : ℂ,
    ((γ w).map (1 - · * x)).prod = ∏ v ∈ primesAbove E p, ((α v).map (1 - · * x ^ primeDegree v)).prod) : Represents Θ γ := by
  obtain ⟨_, N, Λ, h⟩ := h
  obtain ⟨a, split, k⟩ := Forms.exists_induced h
  refine ⟨_, N, Forms.rationalLabels N, Forms.represents_iff.2
    ⟨_, split.isSpectrum.comp (Subgroup.subtype _) continuous_subtype_val, Maass.Legs.eventually_primesAbove.1 ?_⟩⟩
  filter_upwards [e, k] with p e k w m u ⟨_, q, θ, n, fr, pow⟩
  obtain rfl : q = p := Subtype.ext ((Forms.pnorm_of_mem n).symm.trans (Forms.pnorm_of_mem m))
  rw [Subgroup.subtype_apply, pow, Forms.primeDegree_rat, pow_one]
  exact Forms.eq_of_euler (fun z => by simpa using split.isSpectrum.norm_eq z) (e w m).1 fun x => (k θ fr x).trans ((e w m).2 x).symm

theorem riemann (h : Represents Θ α) : Riemann α := let ⟨_, _, _, h⟩ := h; Forms.riemann h

end Represents

end LanglandsGroupTheory
