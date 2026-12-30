import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.SymmetricExteriorPowers
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters
import Gln.GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions
import Gln.GaussianModel.Foundations.Motives.Arithmetic.RegularRepresentation

namespace LanglandsGroupTheory.Forms
open Matrix Statement Automorphic

variable {G H ι : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [Fintype ι] [DecidableEq ι] {e e' : G → Multiset ℂ}

def powerSum (s : Multiset ℂ) (j : ℕ) : ℂ := (s.map (· ^ j)).sum

theorem powerSum_add (s t j) : powerSum (s + t) j = powerSum s j + powerSum t j := by simp [powerSum]

theorem powerSum_mul (s : Multiset ℂ) (c j) : powerSum (s.map (· * c)) j = powerSum s j * c ^ j := by
  simp [powerSum, mul_pow, Multiset.sum_map_mul_right]

theorem trace_pow (ρ : G →* Matrix ι ι ℂ) (g) (j : ℕ) : (ρ (g ^ j)).trace = powerSum (ρ g).charpoly.roots j := by
  rw [map_pow]; exact GaussianFoundations.Motives.Induction.trace_pow ..

theorem roots_conj {V : Matrix ι ι ℂ} (u : star V * V = 1) (x : ι → ℂ) : (V * diagonal x * star V).charpoly.roots = Finset.univ.val.map x := by
  rw [charpoly_mul_comm, ← mul_assoc, u, one_mul, charpoly_diagonal, ← Polynomial.roots_multiset_prod_X_sub_C (.map x _), Multiset.map_map]; rfl

def IsSpectrum (e : G → Multiset ℂ) : Prop := ∃ d f, IsChar d f ∧ ∀ g (j : ℕ), f (g ^ j) = powerSum (e g) j

theorem isSpectrum_roots (ρ : G →* Matrix ι ι ℂ) (c : Continuous ρ) (u : ∀ g, ρ g ∈ unitaryGroup ι ℂ) : IsSpectrum fun g => (ρ g).charpoly.roots :=
  ⟨_, _, isChar_trace ρ c u, trace_pow ρ⟩

theorem isSpectrum_iff : IsSpectrum e ↔ ∃ (d : ℕ) (ρ : G →ₜ* unitaryGroup (Fin d) ℂ), e = fun g => (ρ g).1.charpoly.roots :=
  ⟨fun ⟨d, _, ⟨ρ, c, u, t⟩, k⟩ => ⟨d, ⟨ρ.codRestrict _ u, c.subtype_mk _⟩, funext fun g =>
      GaussianFoundations.Motives.Arithmetic.eq_of_power_sums fun j => (k g j).symm.trans ((t _).symm.trans (trace_pow ρ g j))⟩,
    fun ⟨_, ρ, k⟩ => k ▸ isSpectrum_roots ((Submonoid.subtype _).comp ρ.1) (continuous_subtype_val.comp ρ.2) fun g => (ρ g).2⟩

theorem isSpectrum_zero : IsSpectrum fun _ : G => 0 := ⟨_, _, isChar_const 0, by simp [powerSum]⟩

namespace IsSpectrum
variable (h : IsSpectrum e)
include h

open scoped Matrix.Norms.L2Operator in
theorem norm_eq {g z} (m : z ∈ e g) : ‖z‖ = 1 := by
  obtain ⟨d, ρ, rfl⟩ := isSpectrum_iff.1 h
  exact spectrum.norm_eq_one_of_unitary (ρ g).2 (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m))

theorem card : ∃ d, ∀ g, (e g).card = d := let ⟨d, _, c, k⟩ := h; ⟨d, fun g => by simpa [powerSum, c.map_one] using (k g 0).symm⟩

theorem comp (q : H →* G) (c : Continuous q) : IsSpectrum fun g => e (q g) := let ⟨_, _, a, k⟩ := h; ⟨_, _, a.comp q c, by simp [k]⟩

theorem add (h' : IsSpectrum e') : IsSpectrum fun g => e g + e' g :=
  let ⟨_, _, a, k⟩ := h; let ⟨_, _, b, l⟩ := h'; ⟨_, _, a.add b, by simp [k, l, powerSum_add]⟩

protected theorem tensor (h' : IsSpectrum e') : IsSpectrum fun g => tensor (e g) (e' g) := by
  obtain ⟨_, _, a, k⟩ := h
  obtain ⟨_, _, b, l⟩ := h'
  refine ⟨_, _, a.mul b, fun g j => ?_⟩
  simp only [Pi.mul_apply, k, l, powerSum, tensor]
  induction e g using Multiset.induction with
  | empty => simp
  | cons _ _ ih => simp [add_mul, ih, mul_pow, Multiset.sum_map_mul_left]

theorem twist {χ : G → ℂ} (c : IsChar 1 χ) : IsSpectrum fun g => (e g).map (· * χ g) :=
  let ⟨_, _, a, k⟩ := h; ⟨_, _, a.mul c, by simp [k, c.map_pow, powerSum_mul]⟩

theorem dual : IsSpectrum fun g => (e g).map (·⁻¹) := by
  have ⟨_, _, a, k⟩ := h
  refine ⟨_, _, a.star, fun g j => ?_⟩
  dsimp only
  rw [Multiset.map_congr rfl fun z m => Complex.inv_eq_conj (h.norm_eq m)]
  simp [k, powerSum, map_multiset_sum]

theorem functor {Φ} (f : IsFunctor Φ) : IsSpectrum fun g => Φ (e g) := by
  obtain ⟨d, ρ, rfl⟩ := isSpectrum_iff.1 h
  obtain ⟨κ, _, _, F, c, (adj : ∀ A, F (star A) = star (F A)), diag⟩ := f d
  have u (V : unitaryGroup (Fin d) ℂ) : star (F V) * F V = 1 := by rw [← adj, ← map_mul, V.2.1, map_one]
  convert isSpectrum_roots (F.comp ((Submonoid.subtype _).comp ρ.1)) (c.comp (continuous_subtype_val.comp ρ.2))
    fun g => mem_unitaryGroup_iff'.2 (u _) using 2 with g
  obtain ⟨V, x, k⟩ := exists_diagonal (ρ g).2
  obtain ⟨y, a, b⟩ := diag x
  change Φ (ρ g).1.charpoly.roots = (F (ρ g).1).charpoly.roots
  rw [k, map_mul, map_mul, adj, a, roots_conj (u V), roots_conj V.2.1, b]

end IsSpectrum

def euler (s : Multiset ℂ) (x : ℂ) : ℂ := (s.map (1 - · * x)).prod

theorem euler_add (s t x) : euler (s + t) x = euler s x * euler t x := by simp [euler]

open Polynomial in
theorem euler_roots (A : Matrix ι ι ℂ) (x : ℂ) : euler A.charpoly.roots x = (1 - x • A).det := by
  have := GaussianFoundations.Motives.Induction.det_aeval A (1 - C x * X)
  rw [map_sub, map_one, map_mul, aeval_C, aeval_X, ← Algebra.smul_def] at this
  refine .trans (congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => ?_)) this.symm
  rw [eval_sub, eval_one, eval_C_mul, eval_X, mul_comm]

open Polynomial in
theorem eq_of_euler {s t : Multiset ℂ} (a : 0 ∉ s) (b : 0 ∉ t) (h : ∀ x, euler s x = euler t x) : s = t := by
  have key {s : Multiset ℂ} (a : 0 ∉ s) : (s.map fun z => C (-z) * X + C 1).prod.roots = s.map (·⁻¹) := by
    rw [roots_multiset_prod _ fun m => let ⟨_, _, e⟩ := Multiset.mem_map.1 m; by simpa using congrArg (eval 0) e,
      Multiset.bind_map, ← Multiset.bind_singleton]
    exact Multiset.bind_congr fun z m => (roots_C_mul_X_add_C _ (neg_ne_zero.2 (ne_of_mem_of_not_mem m a))).trans (by simp)
  refine Multiset.map_injective inv_injective ((key a).symm.trans (.trans (congrArg _ (Polynomial.funext fun x => ?_)) (key b)))
  simpa [eval_multiset_prod, euler, neg_add_eq_sub] using h x

theorem exists_roots {n : ℕ} (pos : 0 < n) (s : Multiset ℂ) :
    ∃ t, (∀ j, powerSum t j = if n ∣ j then n * powerSum s (j / n) else 0) ∧ ∀ x, euler t x = euler s (x ^ n) := by
  induction s using Multiset.induction with
  | empty => exact ⟨0, by simp [powerSum, euler]⟩
  | cons a s ih =>
    obtain ⟨t, sum, prod⟩ := ih
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a pos
    obtain ⟨ζ, prim⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n pos.ne'⟩
    refine ⟨((Finset.range n).val.map (ζ ^ ·)).map (· * b) + t, fun j => ?_, fun x => ?_⟩
    · rw [powerSum_add, sum, powerSum_mul, powerSum, Multiset.map_map, Finset.sum_map_val]
      simp only [Function.comp, pow_right_comm ζ _ j]
      split_ifs with d
      · simp [(prim.pow_eq_one_iff_dvd j).2 d, powerSum, ← pow_mul, Nat.mul_div_cancel' d, mul_add]
      · simp [geom_sum_eq (mt (prim.pow_eq_one_iff_dvd j).1 d), pow_right_comm ζ j n, prim.pow_eq_one]
    · have := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod prim pos (mul_pow b x n))
      rw [euler_add, prod, euler, Multiset.map_map, Multiset.map_map, Finset.prod_map_val, ← Multiset.singleton_add, euler_add]
      congr 1
      simpa [euler, Polynomial.eval_prod, mul_assoc] using this.symm

end LanglandsGroupTheory.Forms
