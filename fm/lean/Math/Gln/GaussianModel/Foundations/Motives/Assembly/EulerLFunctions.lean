import Gln.GaussianModel.Foundations.Statement.GaloisExtensions
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Motives.ArtinInduction.Main
import Gln.GaussianModel.Foundations.Motives.ArtinInduction.CurveLFunctions
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Angles
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Integers Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {ℓ r : ℕ} [Fact ℓ.Prime]

def Join.colour (Z : Flow) : Z →* Z.ker := Z.phase.codRestrict _ Z.pos_phase

theorem Curve.colour_eq {D} (c : Curve (L := L) D Z) (x) : c.colour x = Join.colour Z (c.frob x) := rfl

open Polynomial in
theorem Join.det_ne_zero {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {n} (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ) (g)
    (p : Nat.Primes) {s : ℂ} (h : 0 < s.re) : (1 - (p.1 : ℂ) ^ (-s) • π g).det ≠ 0 := fun e => by
  have l : 1 < ‖(p.1 : ℂ) ^ s‖ := by rw [Complex.norm_natCast_cpow_of_pos p.2.pos]; exact Real.one_lt_rpow (mod_cast p.2.one_lt) h
  refine l.not_ge (Induction.norm_root π g _ ((mem_roots (Matrix.charpoly_monic _).ne_zero).2 ?_))
  have := Matrix.det_smul (1 - (p.1 : ℂ) ^ (-s) • π g) ((p.1 : ℂ) ^ s)
  rw [e, mul_zero, smul_sub, Complex.cpow_neg, smul_inv_smul₀ (norm_pos_iff.1 (one_pos.trans l))] at this
  simpa [Matrix.eval_charpoly, Matrix.smul_one_eq_diagonal] using this

namespace Curve.BelongsTo
variable [Integers.Large L] {N : Cover Θ Z} {c : Curve Θ.primes Z} [c.OneClass] (b : c.BelongsTo N) (lie : Z.Lie)
include b lie

theorem exists_classes : ∃ (n : ℕ) (g : ℕ → Z.ker), Statement.HasLFunctions n g ∧
    ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, IsConj (g p) (c.colour (p, v)) := by
  obtain ⟨L', _, _, _, φ, D, -, -, -, h⟩ := (fieldOfIntegers.2 L Θ).1.cover
  obtain ⟨A, θ, n, Fr, -, -, -, -, -, ⟨_, -, -, o⟩, t, h⟩ := h N lie
  refine ⟨n, _, h, ?_⟩
  filter_upwards [c.eventually_good, t.eventually_lt_const one_pos] with p good l
  obtain ⟨g, hg⟩ := OneClass.out p good
  have : ∃ᵐ v ∂placesOver Θ.primes p, ∃ u ∈ N.act.periods v, IsConj (Fr p) u := fun a =>
    l.ne ((measure_congr (ae_eq_univ.2 a)).trans measure_univ)
  obtain ⟨v, ⟨u, m, k⟩, e, j⟩ := (this.and_eventually ((b.periods p good).and hg)).exists
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (e.subset m)
  obtain rfl : i = 1 := by
    obtain ⟨x, e⟩ := isConj_iff.1 k
    have := congrArg Z.pos e
    simpa [o.pos, c.pos_frob, (log_prime_pos p).ne'] using this
  rw [zpow_one] at k
  exact hg.mono fun v h => (Join.colour Z).map_isConj ((k.trans j.symm).trans h)

theorem hasLFunctions : c.HasLFunctions := by
  classical
  obtain ⟨m, g, h, e⟩ := b.exists_classes lie
  obtain ⟨t, ht⟩ : ∃ t : Finset Nat.Primes, ∀ p ∉ t, (∀ᵐ v ∂placesOver Θ.primes p, IsConj (g p) (c.colour (p, v))) ∧ p ∈ c.good ∧ m ≤ p :=
    ⟨(eventually_cofinite.1 (e.and (c.eventually_good.and (eventually_primes_iff.2 ((eventually_ge_atTop m).mono fun _ h _ => h))))).toFinset,
      fun p h => not_not.1 fun k => h ((Finite.mem_toFinset _).2 k)⟩
  choose! z hz using OneClass.out (c := c)
  let g' (p : Nat.Primes) := if p ∈ t then Join.colour Z (z p) else g p
  refine ⟨g', fun p good => ?_, fun n π => ?_⟩
  · unfold g'; split
    exacts [(hz p good).mono fun _ => (Join.colour Z).map_isConj, (ht p ‹_›).1]
  obtain ⟨k, f, h⟩ : ∃ k f, Statement.IsLFunction (fun p => π (g p)) m k f := ⟨_, h n π⟩
  let a (U : Set Nat.Primes) (g : Nat.Primes → Z.ker) (s : ℂ) := U.mulIndicator fun p => (1 - (p.1 : ℂ) ^ (-s) • π (g p)).det⁻¹
  have ne (U g) {s : ℂ} (l : 0 < s.re) (p) : a U g s p ≠ 0 := by
    by_cases i : p ∈ U <;> simp [a, i, Join.det_ne_zero π _ p l]
  have d (U g p) : DifferentiableOn ℂ (a U g · p) {s | 0 < s.re} := by
    by_cases i : p ∈ U <;> simp only [a, i, mulIndicator_of_mem, not_false_eq_true, mulIndicator_of_notMem, differentiableOn_const]
    refine .inv (Differentiable.differentiableOn ?_) fun s => Join.det_ne_zero π _ p
    have : NeZero p.1 := ⟨p.2.ne_zero⟩
    simp only [Matrix.det_apply', Matrix.sub_apply, Matrix.smul_apply]; fun_prop
  have iff (U : Set Nat.Primes) (g : Nat.Primes → Z.ker) (s x : ℂ) :
      HasProd (fun p : U => (1 - (p.1.1 : ℂ) ^ (-s) • π (g p)).det⁻¹) x ↔ HasProd (a U g s) x := by
    rw [← hasProd_subtype_iff_mulIndicator, Function.comp_def]
  let U : Set Nat.Primes := {p | m ≤ p}
  refine ⟨k, fun s => f s * ((∏ p ∈ t, a c.good g' s p) / ∏ p ∈ t, a U (g ·) s p),
    h.holomorphic.mul (.div (.fun_finsetProd fun _ _ => d _ _ _) (.fun_finsetProd fun _ _ => d _ _ _) fun s l => Finset.prod_ne_zero_iff.2 fun p _ => ne _ _ l p),
    fun s l e => h.riemann s l (by simpa [Finset.prod_eq_zero_iff, ne _ _ l] using e), fun s l => ?_⟩
  have : HasProd (a U (g ·) s) (f s / (s - 1) ^ k) :=
    let j : U ≃ {p : ℕ // p.Prime ∧ m ≤ p} := ⟨fun p => ⟨p.1, p.1.2, p.2⟩, fun p => ⟨⟨p, p.2.1⟩, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩
    (iff ..).1 ((j.hasProd_iff.2 (h.hasProd s l)).congr_fun fun p => by rw [Function.comp, show (j p).1 = p.1.1 from rfl])
  rw [mul_div_right_comm]
  exact (iff ..).2 (this.congr_cofinite₀ (g := a c.good g' s) (fun p _ => ne _ _ (one_pos.trans l) p)
    fun p i => by simp [a, U, g', i, (ht p i).2])

theorem obeysRiemann {S : System ℓ r} : c.HasTraces S → S.ObeysRiemann := (b.hasLFunctions lie).obeysRiemann

end Curve.BelongsTo
end GaussianFoundations.Motives
