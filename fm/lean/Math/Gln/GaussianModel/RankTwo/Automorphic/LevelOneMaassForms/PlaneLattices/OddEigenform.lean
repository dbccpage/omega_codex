import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.PlaneLattices.OddFunctions
import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.PlaneLattices.CompactOperator

noncomputable section
namespace Automorphic.Plain.Eigen
open UpperHalfPlane MeasureTheory Maass.Automorphic.Lift Maass.Automorphic.Exists
open scoped BoundedContinuousFunction
variable {f g : ℍ → ℝ} {k : ℝ → ℝ} {p : ℕ}

def odds : Submodule ℝ (ℍ →ᵇ ℝ) where
  carrier := {f | Invariant 1 f ∧ ∀ z, f (J • z) = -f z}
  zero_mem' := ⟨fun _ _ _ => rfl, by simp⟩
  add_mem' a b := ⟨fun γ m z => congrArg₂ (· + ·) (a.1 γ m z) (b.1 γ m z), by simp [a.2, b.2, add_comm]⟩
  smul_mem' c _ a := ⟨a.1.map (c * ·), by simp [a.2]⟩

theorem isClosed_oddFunctions : IsClosed (odds : Set (ℍ →ᵇ ℝ)) := by
  refine IsClosed.and ?_ ?_ <;> simp only [Invariant, Set.ofPred_forall] <;> (repeat refine isClosed_iInter fun _ => ?_) <;> apply isClosed_eq <;> fun_prop

theorem isOdd (v : odds) : IsOdd v.1 := ⟨⟨v.2.1, v.1.continuous, _, v.1.norm_coe_le_norm⟩, v.2.2⟩

def IsOdd.vector (h : IsOdd f) : odds := ⟨.ofNormedAddCommGroup f h.continuous _ h.bounded.choose_spec, h.invariant, h.odd⟩

theorem exists_operator (T : (ℍ → ℝ) → ℍ → ℝ) (m : ∀ {f}, IsOdd f → IsOdd (T f)) (a : ∀ {f g}, Continuous f → Continuous g → T (f + g) = T f + T g)
    (s : ∀ (c : ℝ) f, T (c • f) = c • T f) : ∃ A : odds →ₗ[ℝ] odds, ∀ v, ⇑(A v).1 = T v.1 :=
  ⟨⟨⟨fun v => (m (isOdd v)).vector, fun v w => Subtype.ext (DFunLike.ext' (a v.1.continuous w.1.continuous))⟩,
    fun c v => Subtype.ext (DFunLike.ext' (s c v.1))⟩, fun _ => rfl⟩

theorem exists_eigenfunction : ∃ (f : _) (μ : ℝ), IsOdd f ∧ f ≠ 0 ∧ IsSmooth f ∧ lap f = μ • f ∧ ∀ p : ℕ, p.Prime → ∃ c : ℝ, heckeSum p f = c • f := by
  obtain ⟨f, h, n⟩ := exists_odd
  obtain ⟨k, t, n⟩ := exists_smear_ne h.continuous n
  obtain ⟨C, p, l⟩ := smear_le t
  have x {k} (t : Test k) := exists_operator (smear k) (odd_smear · t) t.smear_add (smear_const_smul k)
  obtain ⟨K, a⟩ := x t
  obtain ⟨L, b⟩ := x t.rad
  choose T c using fun p : Nat.Primes => exists_operator (heckeSum p) (odd_hecke · p.2)
    (fun _ _ => by ext; simp [heckeSum, Finset.sum_add_distrib]; ring) fun _ _ => by ext; simp [heckeSum, mul_add, Finset.mul_sum]
  have i (v w : ℍ →ᵇ ℝ) : ∫ z, v z * w z ∂volume.map point = ∫ Λ, lift v Λ * lift w Λ := integral_map measurable_point.aemeasurable (v * w).continuous.aestronglyMeasurable
  have r (v : ℍ →ᵇ ℝ) : smear (radial k) (smear k v) = smear k (smear (radial k) v) := by rw [← t.smear_lap (t.isSmooth v.continuous), t.lap_smear v.continuous]
  let A : Option (Option Nat.Primes) → _ := fun i => i.elim K (·.elim L T)
  have : CompleteSpace odds := isClosed_oddFunctions.completeSpace_coe
  obtain ⟨v, n, e⟩ := exists_eigen (volume.map point) odds.subtypeL
    (fun v z => Subtype.ext (DFunLike.ext' (by_contra fun n => ((isOdd v).integral_pos n).ne' (i .. ▸ z)))) A
    (by rintro (_ | _ | p) v w <;> rw [i, i] <;> simp only [Submodule.subtypeL_apply, A, Option.elim, a, b, c]
        exacts [(isOdd v).smear_symm (isOdd w).1 t, (isOdd v).smear_symm (isOdd w).1 t.rad, (isOdd v).hecke_symm (isOdd w).1 p.2])
    (by rintro (_ | _ | p) (_ | _ | q) v <;> refine Subtype.ext (DFunLike.ext' ?_) <;>
          simp only [A, Option.elim, a, b, c, r, t, t.rad, fun k t (p : Nat.Primes) => smear_hecke (k := k) t v.1.continuous p.2]
        exact padded_injective (by simp only [padded_hecke p.2 p.2.not_dvd_one, padded_hecke q.2 q.2.not_dvd_one, heckeAll_comm (periodic_padded v.2.1) p.2 q.2]))
    (o := none) (fun (z : K = 0) => n ((a h.vector).symm.trans (by rw [z]; rfl))) p fun v => BoundedContinuousFunction.norm_le_of_nonempty.2 fun z => by
      rw [integral_map measurable_point.aemeasurable (by fun_prop)]; exact (a v).symm ▸ l (isOdd v) z
  choose s e using e
  have z : s none ≠ 0 := left_ne_zero_of_smul (e none ▸ n)
  have q (i) : ⇑(A i v).1 = s i • ⇑v.1 := by rw [e]; rfl
  have u : smear k ((s none)⁻¹ • ⇑v.1) = v.1 := by rw [smear_const_smul, ← a, inv_smul_eq_iff₀ z]; exact q none
  have m := ((isOdd v).smul (s none)⁻¹).continuous
  refine ⟨v.1, (s none)⁻¹ * s (some none), isOdd v, fun z => n ?_, u ▸ t.isSmooth m, ?_, fun p P => ⟨_, (c ⟨p, P⟩ v).symm.trans (q (some (some _)))⟩⟩
  · rw [show v = 0 from Subtype.ext (DFunLike.ext' z), map_zero]
  · rw [mul_smul, ← q, ← u, t.lap_smear m, smear_const_smul, ← b]; rfl

theorem _root_.Automorphic.Plain.eigenformExists : ∃ f a, Maass.Statement.IsEigenform 1 f a := by
  obtain ⟨f, μ, h, n, s, l, e⟩ := exists_eigenfunction
  obtain ⟨s, k⟩ := lap_comp s Complex.ofRealCLM
  obtain ⟨C, b⟩ := h.bounded
  rw [l] at k
  choose A q using heckeAll_eigen (N := 1) (periodic_padded h.invariant) fun p P => (e p P).elim fun c e =>
    ⟨c, by rw [← padded_hecke P P.not_dvd_one, e, map_smul]; rfl⟩
  refine ⟨(f ·), fun n => A n / √n, ⟨isSmooth_iff.1 s, ⟨μ, fun z => by simpa [lap] using! congrFun k z⟩, h.invariant.map _,
    fun γ => ⟨0, .of_bound C (.of_forall fun _ => by simpa using b _)⟩, fun γ z => ?_⟩, fun e => n (funext fun x => by simpa using congrFun e x), fun n _ => funext fun z => ?_⟩
  · simp only [invariant_iff.1 h.invariant, Nat.cast_one, intervalIntegral.integral_ofReal, h.integral, Complex.ofReal_zero]
  · simp only [hecke_padded, q, Pi.smul_apply, padded_coe, smul_eq_mul, mul_div_right_comm]

end Automorphic.Plain.Eigen
