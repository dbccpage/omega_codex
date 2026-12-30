import Gln.GaussianModel.Foundations.Motives.ArtinInduction.EulerProduct
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia
import Gln.GaussianModel.Foundations.Statement.ExistenceOfCurves
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals

noncomputable section
namespace GaussianFoundations.Motives
open Complex Filter Set Induction
variable {G : Type*} [Group G] [TopologicalSpace G] {χ : G → ℂ} {n : ℕ} {s : ℂ}

theorem IsRationalCharacter.eq_of_isConj (h : IsRationalCharacter χ) {a b : G} (c : IsConj a b) : χ a = χ b := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 c
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨n, π, rfl⟩ := h; dsimp only; rw [map_mul π, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left]
  | zero => rfl
  | add _ _ _ _ x y => simp [x, y]
  | smul _ _ _ x => simp [x]

namespace Induction
variable (U : Set Nat.Primes) (g : Nat.Primes → G)

def coeffs (χ : G → ℂ) : Nat.Primes → ℕ → ℂ := U.indicator fun p k => χ (g p ^ (k + 1))

def logCurveLFunction (χ : G → ℂ) (s : ℂ) : ℂ := ∑' q, term (coeffs U g χ) s q

variable [CompactSpace G]

theorem coeffs_le (c : Continuous χ) : ∃ C, ∀ p k, ‖coeffs U g χ p k‖ ≤ C :=
  (c.bounded_above_of_compact_support (.of_compactSpace _)).imp fun C h p k => by
    by_cases m : p ∈ U <;> simp [coeffs, m, h, (norm_nonneg _).trans (h 1)]

theorem hasSum_logCurveLFunction (c : Continuous χ) (l : 1 < s.re) : HasSum (term (coeffs U g χ) s) (logCurveLFunction U g χ s) :=
  (summable_term (coeffs_le U g c).choose_spec l).hasSum

open Polynomial in
theorem hasProd_det (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ) (l : 1 < s.re) :
    HasProd (fun p : U => (1 - (p.1.1 : ℂ) ^ (-s) • π (g p)).det⁻¹) (exp (logCurveLFunction U g (π · |>.trace) s)) := by
  let A := U.indicator fun p => (π (g p)).charpoly.roots
  have e : powers A = coeffs U g (π · |>.trace) := by ext p k; by_cases m : p ∈ U <;> simp [powers, A, coeffs, m, trace_pow]
  refine (hasProd_subtype_iff_mulIndicator (f := fun p : Nat.Primes => (1 - (p.1 : ℂ) ^ (-s) • π (g p)).det⁻¹)).2 <|
    (hasProd_powers (A := A) (fun p => ?_) l (e ▸ hasSum_logCurveLFunction U g (map_continuous π).matrix_trace l)).congr_fun fun p => ?_
  all_goals by_cases m : p ∈ U; swap; simp [A, m]
  · simpa only [A, indicator_of_mem m] using norm_root π (g p)
  · simp only [A, indicator_of_mem m, mulIndicator_of_mem m]; congr 1
    convert det_aeval (π (g p)) (1 - (p.1 : ℂ) ^ (-s) • X) <;> simp [mul_comm]

end Induction

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {c : Curve D Z} {ℓ r : ℕ} [Fact ℓ.Prime]

theorem Curve.isConj_frob {g : Z.ker} {p : Nat.Primes} {v} (h : IsConj g (c.colour (p, v))) : IsConj (Z.real (Real.log p) * g) (c.frob (p, v)) := by
  obtain ⟨u, e⟩ := isConj_iff.1 h
  refine isConj_iff.2 ⟨u, ?_⟩
  rw [← Z.real_mul_phase (c.frob _), c.pos_frob, ← show u * g * u.1⁻¹ = Z.phase (c.frob (p, v)) from congrArg Subtype.val e, ← mul_assoc, ← Z.real_comm]
  simp only [mul_assoc]

theorem Curve.HasLFunctions.oneClass : c.HasLFunctions → c.OneClass := fun ⟨_, h, _⟩ => ⟨fun p g => ⟨_, (h p g).mono fun _ => isConj_frob⟩⟩

theorem Curve.HasLFunctions.obeysRiemann {S : System ℓ r} : c.HasLFunctions → c.HasTraces S → S.ObeysRiemann := by
  rintro ⟨g, conj, H⟩ ⟨φ, t, rat, sparse, h⟩
  obtain ⟨g, rfl⟩ := Nat.Primes.coe_nat_injective.surjective_comp_right g
  have good : ∀ᶠ p in atTop, ∀ q : p.Prime, ⟨p, q⟩ ∈ c.good :=
    Nat.cofinite_eq_atTop ▸ ((eventually_cofinite.1 c.eventually_good).image (·.1)).eventually_cofinite_notMem.mono fun p n q =>
      by_contra fun m => n ⟨_, m, rfl⟩
  refine S.obeysRiemann_of_trace (g := g) (fun n π => ?_) rat sparse (good.mono fun p m good i k _ => ?_)
  · obtain ⟨k, f, d, zero, prod⟩ := H n π
    have cont := (map_continuous π).matrix_trace
    have an (s : ℂ) (p : 0 < s.re) := d.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds p)
    refine obey_of_sparse (t := ∅) (fun _ _ => by simp [Asymptotics.isBigO_zero]) (coeffs_le c.good (g ·) cont) (bounded cont g)
      (good.mono fun p m q _ => (indicator_of_mem (m q) (fun (p : Nat.Primes) k => (π (g p ^ (k + 1))).trace)).symm)
      ⟨fun s => f s / (s - 1) ^ k, fun s p => (an s p).meromorphicAt.div (by fun_prop),
        fun s l => ⟨_, hasSum_logCurveLFunction _ _ cont l, (prod s l).unique (hasProd_det c.good (g ·) π l)⟩, fun s p a b => ?_⟩
    have := pow_ne_zero k (sub_ne_zero.2 b)
    exact ⟨(an s p).div (by fun_prop) this, div_ne_zero (mt (zero s p) a) this⟩
  let P : Nat.Primes := ⟨p, good.prime⟩
  obtain ⟨v, j, h⟩ := ((conj P (m good.prime)).and (h P i)).exists
  obtain ⟨σ, f⟩ := exists_isFrobenius good.prime
  obtain ⟨t, x, y⟩ := h σ f k
  rw [← map_pow, good.trace_pow f.mod, Int.cast_inj] at x
  rw [← x, good.intTrace_eq, ← rat.eq_of_isConj (j.pow k)] at y
  exact mul_left_cancel₀ (mod_cast (good.rpow_pos _).ne') y

end GaussianFoundations.Motives
