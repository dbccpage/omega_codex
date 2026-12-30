import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.UnitarySpectra
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Main
import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.InducedFunctions
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.InducedRepresentations

namespace LanglandsGroupTheory.Forms
open GaussianFoundations GaussianFoundations.Integers Filter Automorphic
open GaussianFoundations.Ideles (Place)
open Maass.Legs (primesAbove eventually_primesAbove)
open Complex (I exp)

variable {Z : Flow}

inductive IsSplit : (Z → Multiset ℂ) → Prop
  | pure {e} (τ : ℝ) : IsSpectrum e → IsSplit fun z => (e (Z.phase z)).map (· * exp (τ * Z.pos z * I))
  | add {e e'} : IsSplit e → IsSplit e' → IsSplit fun z => e z + e' z

theorem isChar_exp (Z : Flow) (τ : ℝ) : IsChar 1 fun z : Z => exp (τ * Z.pos z * I) :=
  isChar_one_iff.2 ⟨by fun_prop, fun _ => by simp [Complex.norm_exp], fun _ _ => by simp [mul_add, add_mul, Complex.exp_add]⟩

theorem IsSplit.isSpectrum {e : Z → Multiset ℂ} (h : IsSplit e) : IsSpectrum e := by
  induction h with
  | pure τ h => exact (h.comp _ Z.continuous_phase).twist (isChar_exp Z τ)
  | add _ _ a b => exact a.add b

theorem exists_split {H : Subgroup Z} (o : IsOpen (H : Set Z)) {d} {f : H → ℂ} (c : IsChar d f) :
    ∃ e, IsSplit e ∧ ∀ z (j : ℕ), ind f (z ^ j) = powerSum (e z) j := by
  have := Curve.finite_cosets o
  refine Curve.char_induction (P := fun _ f => ∃ e, IsSplit e ∧ ∀ z (j : ℕ), ind f (z ^ j) = powerSum (e z) j) c
    ⟨_, .pure 0 isSpectrum_zero, by simp [ind, powerSum]⟩ (fun _ _ ⟨_, a, k⟩ ⟨_, b, l⟩ => ⟨_, a.add b, fun z j => ?_⟩) fun ρ k u irr => ?_
  · rw [powerSum_add, ← k, ← l]
    exact .trans (finsum_congr fun _ => by split <;> simp) (finsum_add_distrib (Set.toFinite _) (Set.toFinite _))
  obtain ⟨σ, τ, -, e, -⟩ := Curve.exists_untwisted o ρ k u irr
  refine ⟨_, .pure τ (isSpectrum_roots σ.hom σ.continuous σ.mem_unitary), fun z j => ?_⟩
  rw [e, powerSum_mul, σ.hom_phase, ← trace_pow, (isChar_exp Z τ).map_pow]; rfl

variable {L : Lin} [World L] {Θ : Integers.Theta L} {N : Cover Θ Z} {E : Type} [Field E] [NumberField E] {Λ : Labels N E} {α : Place E → Multiset ℂ}

theorem represents_iff : Λ.Represents α ↔ ∃ e, IsSpectrum e ∧ ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → e u = α v := by
  refine ⟨fun ⟨d, ρ, h⟩ => ⟨_, isSpectrum_iff.2 ⟨d, ρ, rfl⟩, h⟩, fun ⟨e, s, h⟩ => ?_⟩
  obtain ⟨d, ρ, rfl⟩ := isSpectrum_iff.1 s
  exact ⟨d, ρ, h⟩

theorem exists_induced (h : Λ.Represents α) : ∃ e, IsSplit e ∧ ∀ᶠ p in cofinite, ∀ θ, IsFrobenius N p θ →
    ∀ x, euler (e θ) x = ∏ v ∈ primesAbove E p, euler (α v) (x ^ primeDegree v) := by
  obtain ⟨a, ⟨d, f, c, sums⟩, h⟩ := represents_iff.1 h
  obtain ⟨e, split, k⟩ := exists_split Λ.isOpen c
  have : Λ.group.FiniteIndex := ⟨Λ.index ▸ Module.finrank_pos.ne'⟩
  refine ⟨e, split, ?_⟩
  filter_upwards [Λ.cycles, eventually_primesAbove.2 h] with p cycles h θ fr x
  obtain ⟨g, bij, u⟩ := cycles θ fr
  choose u val cls using u
  have pow v : ((g v)⁻¹ * θ * g v) ^ primeDegree v.1 = u v := by simpa [val] using conj_pow (a := (g v)⁻¹) (b := θ)
  have eq v : a (u v) = α v := h v v.2 _ ⟨cls v, p, _, v.2, by simpa using fr.conj (g v)⁻¹, (pow v).symm⟩
  choose t sum prod using fun v => exists_roots (primeDegree_pos v) (α v)
  have : e θ = ∑ v ∈ primesAbove E p, t v := Motives.Arithmetic.eq_of_power_sums fun j => by
    refine (k θ j).symm.trans (.trans ?_ (map_sum (AddMonoidHom.mk' (powerSum · j) (powerSum_add · · j)) t _).symm)
    rw [Tower.Cycles.ind_eq (π := .id Z) ⟨g, fun _ => rfl, bij⟩ Function.surjective_id (fun _ => primeDegree_pos _) pow
      (by rintro w _ rfl; exact ⟨w.2, rfl⟩) c.map_conj (j := j) (u := θ ^ j) (.refl _), ← (primesAbove E p).sum_coe_sort]
    simp only [sums, eq, AddMonoidHom.mk'_apply, sum]
  rw [this]
  induction primesAbove E p using Finset.cons_induction with
  | empty => rfl
  | cons _ _ _ ih => rw [Finset.sum_cons, Finset.prod_cons, euler_add, ih, prod]

end LanglandsGroupTheory.Forms
