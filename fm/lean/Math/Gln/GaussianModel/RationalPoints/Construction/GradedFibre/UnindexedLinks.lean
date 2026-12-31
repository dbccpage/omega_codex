import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.SingleLinks
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Reflections

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset GaussianFoundations.Flag Filter

theorem recording_unit (Λ : Type) [Fintype Λ] [DecidableEq Λ] {C η : ℝ} (c : 0 < C) (pos : 0 < η) :
    ∃ ε > 0, ∀ K, ∀ᶠ n in atTop, ∀ {L : Lin} [World L] [Halves L], (Neutral : Class L).HasSwaps →
      ∀ {h : HardFlag L C n} (D : Fibre h Unit Λ) (T : Bool × Λ × Fin h.R → Set Site), (∀ v, ¬(T v).Countable) → (∀ v, Disjoint D.S (T v)) →
        (Pairwise fun v w => Disjoint (T v) (T w)) → (∀ ℓ i j, On (T (false, ℓ, i) ∪ T (true, ℓ, j)) (D.link ℓ i j)) →
        (∀ ℓ, Simple K ε (fun i => T (false, ℓ, i)) (fun j => T (true, ℓ, j)) (D.link ℓ)) → D.Recorded η := by
  let one (ε η : ℝ) (K : ℕ) := √(4 * (C * (K * (8 * 8 ^ (K * 4) * η)) + C ^ 2 * (ε + 2 * ε))) + 32 * K * η
  let all (ε η : ℝ) (K : ℕ) := 2 * (√(Fintype.card (Bool × Λ)) * (one ε η K + 2 * η + 6 * (√(Fintype.card Λ) * one ε η K)))
  obtain ⟨ε, e, small⟩ := ((show Continuous (all · 0 0) by fun_prop).tendsto' 0 0 (by simp [all, one])).eventually_lt_const pos |>.exists_gt
  refine ⟨ε, e, fun K => ?_⟩
  have e' : 0 < ε / (16 * K + 8) := by positivity
  obtain ⟨k, big⟩ := Archimedean.arch 1 (pow_pos e' 2)
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (8 * C ^ 2)).sqrt
  filter_upwards [(((show Continuous (all ε · (K * k + K * k + K * K + k)) by fun_prop).tendsto' _ (all ε 0 0)
    (by simp [all, one])).comp lim).eventually_le_const small] with n small L _ _ sw h D T room apart disj o s
  have l (a b) := Real.le_sqrt_of_sq_le (h.moves_sq a b)
  let ends (ℓ) : Ends h := ⟨D.S, fun i => T (false, ℓ, i), fun j => T (true, ℓ, j), c, D.on_H, D.on_F, fun _ => room _, fun _ => room _,
    fun _ _ => ((apart _).union_right (apart _)).symm, fun _ _ => disj (by simp), fun _ _ n => disj (by simpa)⟩
  choose E k oE m using fun ℓ => (ends ℓ).exists_small_proj sw e' (nsmul_eq_mul k (_ : ℝ) ▸ big) (o ℓ) (s ℓ)
  rw [mul_div_cancel₀ _ (by positivity)] at m
  have ob (ℓ i j) := bit_in (k ℓ i j) (o ℓ i j) (oE ℓ i j)
  let B : Bits (Λ × Fin h.R) h.partition := ⟨fun π v => bit (k v.1 v.2 (π v.2)), fun π v w n a b => On.indep (ob _ _ _ a) (ob _ _ _ b) (by
    simp only [Set.disjoint_union_left, Set.disjoint_union_right]; and_intros <;> exact disj (by simp_all [Prod.ext_iff])), fun _ _ a => (ends _).off (ob _ _ _ a)⟩
  refine (D.recorded_of_moves B (fun _ _ => rfl) (fun _ _ a => On.compl (ob _ _ _ a) ((ends _).apart ..).symm) (by positivity) l fun ℓ => ?_).mono small
  exact (m ℓ).moves_le sw l (ob ℓ) (by positivity) ((signs Unit B.joint).comp (dots fun p i => p.2 (ℓ, i))) fun i X => by
    simp only [Action.comp_map, dots_single, signs_apply, B.sign_snd]; rfl

end GaussianFoundations.Points.Construction.Recording
