import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.Induction
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.EulerProducts
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower

namespace LanglandsGroupTheory.Forms
open GaussianFoundations GaussianFoundations.Integers Filter
open GaussianFoundations.SlidingFunctions.Consequences (units inv_mem_units)
open Maass.Legs (primesAbove)
open Complex (I exp)

noncomputable def factors (a : ℕ → Multiset ℂ) (p : ℕ) (s : ℂ) : ℂ := if p.Prime then (euler (a p) (p ^ (-s)))⁻¹ else 1

theorem factors_mem {a : ℕ → Multiset ℂ} {p} (b : ∀ z ∈ a p, ‖z‖ = 1) : factors a p ∈ units := by
  unfold factors
  split_ifs with h
  swap; exact one_mem _
  refine inv_mem_units (f := fun s => euler (a p) (p ^ (-s))) ?_
  generalize a p = t at b
  induction t using Multiset.induction with
  | empty => exact one_mem _
  | cons z t ih =>
    rw [Multiset.forall_mem_cons] at b
    simp only [euler, Multiset.map_cons, Multiset.prod_cons]
    refine units.mul_mem (fun s l => ⟨?_, (isUnit_one_sub_of_norm_lt_one (x := z * p ^ (-s)) ?_).ne_zero⟩) (ih b.2)
    · exact (((differentiable_neg.const_cpow (.inl (Nat.cast_ne_zero.2 h.ne_zero))).const_mul z).const_sub 1).analyticAt s
    rw [norm_mul, b.1, one_mul, Complex.norm_natCast_cpow_of_pos h.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast h.one_lt) (neg_neg_of_pos l)

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

theorem IsSplit.obeys {e : Z → Multiset ℂ} (h : IsSplit e) {Fr : ℕ → Z} (fr : ∀ p : Nat.Primes, IsFrobenius N p (Fr p)) :
    Obeys (factors fun p => e (Fr p)) := by
  induction h with
  | add _ _ a b =>
    convert a.mul b using 1
    ext p s; by_cases h : p.Prime <;> simp [factors, h, euler_add, mul_comm]
  | @pure e τ h =>
    have spec := (IsSplit.pure τ h).isSpectrum
    obtain ⟨d, ρ, roots⟩ := isSpectrum_iff.1 h
    obtain ⟨Y, M, q, σ, lie, r, through⟩ := exists_factor N ρ Motives.Local.noSmall_unitary
    obtain ⟨n, k⟩ := (eventually_euler (N := M) lie (Fr := fun p => q (Fr p)) (.of_forall fun p => (fr p).restrict r)).exists
    obtain ⟨m, F, f⟩ : ∃ m F, GaussianFoundations.Statement.IsLFunction (fun p => (σ (Y.phase (q (Fr p)))).1) n m F :=
      ⟨_, k.hasLFunctions₂ d ⟨(Submonoid.subtype _).comp (σ.1.comp Y.ker.subtype), continuous_subtype_val.comp (σ.2.comp continuous_subtype_val)⟩⟩
    refine .congr (F := factors fun p => if n ≤ p then (e (Z.phase (Fr p))).map (· * exp (τ * Z.pos (Fr p) * I)) else 0)
      ⟨fun p => factors_mem fun z => ?_, fun s => F (s - τ * I), .replicate m τ, f.holomorphic.comp (by fun_prop) fun s l => by simpa using l,
        fun s l => ?_, fun s l z => by simpa using f.riemann _ (by simpa) z⟩
      (fun p => factors_mem fun _ => spec.norm_eq) ((eventually_ge_atTop n).mono fun p l s => by simp [factors, l])
    · split_ifs
      exacts [spec.norm_eq, by simp]
    rw [Multiset.map_replicate, Multiset.prod_replicate, sub_add_eq_sub_sub_swap]
    refine (hasProd_subtype_iff_of_mulSupport_subset (s := {p | p.Prime ∧ n ≤ p}) (Function.mulSupport_subset_iff'.2 fun p out => ?_)).1
      ((f.hasProd _ (by simpa)).congr_fun fun ⟨p, prime, le⟩ => ?_)
    · exact ite_eq_right_iff.2 fun prime => by simp [show ¬n ≤ p from fun l => out ⟨prime, l⟩, euler]
    have shift : (p : ℂ) ^ (-(s - τ * I)) = exp (τ * Z.pos (Fr p) * I) * p ^ (-s) := by
      simp only [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 prime.ne_zero), ← Complex.exp_add, (fr ⟨p, prime⟩).pos, Complex.natCast_log]
      congr 1; ring
    dsimp only [Function.comp]
    rw [show Y.phase (q (Fr p)) = q (Z.phase (Fr p)) by simp [Flow.phase_apply], through, ← euler_roots, shift]
    simp [factors, prime, le, euler, roots, mul_assoc]

theorem riemann {E : Type} [Field E] [NumberField E] {Λ : Labels N E} {α} (h : Λ.Represents α) : Statement.Riemann α := by
  obtain ⟨e, split, k⟩ := exists_induced h
  obtain ⟨a, spec, h⟩ := represents_iff.1 h
  obtain ⟨d, card⟩ := spec.card
  obtain ⟨Fr, fr⟩ : ∃ Fr : ℕ → Z, ∀ p : Nat.Primes, IsFrobenius N p (Fr p) :=
    ⟨fun p => if h : p.Prime then frob N ⟨p, h⟩ else 1, fun p => by simpa [p.2] using! isFrobenius_frob N p⟩
  refine (split.obeys fr).riemann (d := d) ?_ ?_ fun p n s => by simp [factors, n]
  · filter_upwards [h, Λ.eventually_exists] with v h ⟨u, m⟩ using h u m ▸ ⟨(card u).le, fun z m => (spec.norm_eq m).le⟩
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [((eventually_cofinite.1 k).image (·.1)).eventually_cofinite_notMem] with p out prime s
  rw [factors, ite_eq_left prime, not_not.1 (fun n => out ⟨⟨p, prime⟩, n, rfl⟩) _ (fr ⟨p, prime⟩), ← Finset.prod_inv_distrib, ← finprod_mem_coe_finset]
  refine finprod_mem_congr (Set.ext fun v => Maass.Legs.mem_primesAbove.trans (by simp)) fun v m => ?_
  rw [SlidingFunctions.Consequences.eulerFactor, show SlidingFunctions.normOf v = _ from pnorm_eq_pow (p := ⟨p, prime⟩) (Maass.Legs.mem_primesAbove.2 m.2), Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]; rfl

end LanglandsGroupTheory.Forms
