import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Reduction
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.GridRounding

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Crossing
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Stage
open Integers (PrimePlace placesOver window)
open Marks (MeanLE Term)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {h a ξ d P : ℝ} {n : ℕ} {z : Z}
  {v : L.Place} {X y : L.Sub Unit}

variable (D) in
def defect (Y : Z → L.SubspaceFlag) (θ : PrimePlace L → Z) (μ : Measure (PrimePlace L)) (h t ξ : ℝ) : ℝ :=
  ∫ z in unitBand Z ξ, ∫ ω, flagDist ω.2 (D.thick h (Z.pos z - t) ω) (Y z) (Y (z * θ ω)) ∂μ

variable (A) in
structure Grid (n : ℕ) where
  (τ r : ℕ → ℝ)
  X : ℕ → L.Sub Unit
  big : (100 : ℝ) ≤ n
  small : A.ε ≤ ((n : ℝ) ^ 2)⁻¹
  mem (k : ℕ) : τ k ∈ Icc (-A.b - 2 * A.b / n + k * (2 * A.b / n)) (-A.b + k * (2 * A.b / n))
  level (k) : A.Level (τ k) (r k) (X k)

theorem exists_grid (l : A.HasLevels) (big : (100 : ℝ) ≤ n) (small : A.ε ≤ ((n : ℝ) ^ 2)⁻¹) : Nonempty (Grid A n) :=
  have : (0 : ℝ) < n := by linarith
  let ⟨τ, r, X, a, b⟩ := l.grid (δ := 2 * A.b / n) (by grw [small, ← A.one_le_b]; field_simp; linarith) (-A.b)
  ⟨τ, r, X, big, small, a, b⟩

theorem flagDist_le (A : Stage D Z) (v a z z') : flagDist v a (A.Y z) (A.Y z') ≤ 2 * A.b :=
  (flagDist_le_dist ..).trans <| (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const (2 * A.b)) (by
    filter_upwards [ae_fst _ _ (A.cellLawSupportedInIcc z), ae_snd _ _ (A.cellLawSupportedInIcc z')] with x a b; grind)).trans (by simp)

variable (A) in
def surplus (h : ℝ) (z : Z) (X y : L.Sub Unit) : ℝ := share (A.K h z) (X ⊔ y) - rk y

theorem exc_sup_eq_mul_surplus (p : 0 < h) (l : h ≤ A.R) (o : On A.S y) : exc X (y ⊔ A.K h z) = h * A.μ * surplus A h z X y := by
  have := A.μ_pos
  rw [surplus, ← A.share_on (z := z) p l o]; simp only [share, exc, sup_assoc, A.rk_K p.le l, sub_sub_cancel]; field_simp; ring

def both : Term Bool := .sup (.leaf true) (.leaf false)

@[simp] theorem size_both : both.size = 2 := one_add_one_eq_two

theorem shares_both (N : L.Sub Unit) : Marks.shares N (cond · X y) both = share N (X ⊔ y) := by
  simp only [shares_eq, both, Term.eval, cond, ← sup_sup_distrib_right, share_sup_self]

theorem surplus_le {U} (a : A.Allows h (Z.pos z) P) (m : A.Maps h z P X U) (τ) :
    Nearly (window D 1 P) (6 * A.ε) fun ω => surplus A h z X (A.Y z τ) ≤ exc (U ω) (A.red h z ω (A.Y z τ)) + 24 * A.ε :=
  (Maps.le_rk (x := (cond · X (A.Y z τ))) (U := (cond · U (A.red h z · (A.Y z τ)))) a (Bool.rec (a.average z τ).1 m) both (by simp; linarith [A.big])).mono
    (by norm_num) fun ω k => by rw [shares_both, size_both] at k; simp only [both, Term.eval, cond] at k; rw [surplus, exc, Spec.rk_eq]; linarith

theorem le_surplus {U} (a : A.Allows h (Z.pos z) P) (m : A.Matches h z P X U) (τ) :
    Nearly (window D 1 P) (24 * A.ε) fun ω => exc (U ω) (A.red h z ω (A.Y z τ)) ≤ surplus A h z X (A.Y z τ) + 48 * A.ε :=
  (Matches.same (x := (cond · X (A.Y z τ))) (U := (cond · U (A.red h z · (A.Y z τ)))) a (Bool.rec (a.average z τ) m) both (by simp; linarith [A.big])).mono
    (by norm_num) fun ω k => by rw [shares_both, size_both] at k; simp only [both, Term.eval, cond] at k; rw [surplus, exc, Spec.rk_eq]; linarith [(abs_le.1 k).1]

namespace Grid
variable (G : Grid A n)
include G

theorem pos : (0 : ℝ) < n := by linarith [G.big]

theorem flagDist_near (r : RegularPlace v) (p : 0 < a) (z z') : |flagDist v a (A.Y z) (A.Y z') -
    4 * (A.b / n) * ∑ i ∈ .range n, exc (redAt v a (A.Y z (G.τ i))) (redAt v a (A.Y z' (G.τ i)))| ≤ 8 * (A.b / n) := by
  have := G.pos; have := A.b_pos
  have s (z) : (RampLaws.hat v a (A.Y z)).LawSupportedIn (Icc (-A.b) (-A.b + n * (2 * A.b / n))) := by convert (A.cellLawSupportedInIcc z).map _ using 2; field_simp; ring
  have := Marks.Rounds.dist (by simp) (Marks.rounds_of_mem G.mem _) (Marks.rounds_of_mem G.mem _) (by positivity) (s z) (s z') (by simp [A.mean_Y])
  simp only [← r.flagDist_eq p, Flag.map_apply, redMap_apply] at this
  have e (s : ℝ) : 4 * (A.b / n) * s = 2 * (2 * A.b / n * s) := by ring
  rw [e]; exact this.trans_eq (by ring)

theorem mean_surplus {F : ℕ → ℝ} {Ξ : ℕ → L.Sub Unit} (low : ∀ i, A.Low (F i) (G.τ i) (Ξ i)) (m : h ∈ Icc A.R⁻¹ (A.R / 2)) (f : A.R⁻¹ ≤ exp ξ)
    (k : ∃ᶠ P in atTop, defect D A.Y A.C.frob (window D 1 P) h A.t ξ ≤ d) :
    MeanLE (onBand Z ξ) (d / 3 + 5 * (A.b / n)) fun z => A.b / n * ∑ i ∈ .range n, surplus A h z (Ξ i) (A.Y z (G.τ i)) := by
  obtain ⟨P, k, far, beyond⟩ := (k.and_eventually ((tendsto_exp_atTop.eventually_ge_atTop (A.R ^ 20)).and
    ((Finset.range n).eventually_all.2 fun i _ => eventually_ge_atTop (F i - ξ)))).exists
  have a : A.Allows h ξ P := ⟨m, f, far⟩
  have pn := G.pos; have := A.b_pos; have := A.C.measurable_frob; have := A.ε_pos
  have few : n * A.ε ≤ 1 / 100 := by grw [G.small]; field_simp; exact G.big
  have unit : n * (24 * A.ε) ≤ 1 := by linarith
  let g z := ∫ ω, flagDist ω.2 (D.thick h (Z.pos z - A.t) ω) (A.Y z) (A.Y (z * A.C.frob ω)) ∂window D 1 P
  have g₀ (z) : 0 ≤ g z := integral_nonneg fun _ => flagDist_nonneg ..
  suffices s : Nearly (onBand Z ξ) (n * (2 * A.ε)) fun z => A.b / n * ∑ i ∈ .range n, surplus A h z (Ξ i) (A.Y z (G.τ i)) ≤ g z / 3 + 3 * (A.b / n) by
    obtain ⟨S, m, l, s⟩ := s.exists_set
    refine (((((MeanLE.of (f := g) (BddReal.integrable (by fun_prop))).le k).div zero_le_three).add (.const _ (3 * (A.b / n)))).add
      (.of ((integrable_const A.b).indicator m))).mono ?_ (.of_forall fun z => ?_)
    · grw [integral_indicator_const _ m, smul_eq_mul, l, G.small, probReal_univ]; field_simp; linarith
    by_cases e : z ∈ S
    · grw [Finset.sum_le_card_nsmul _ (fun i => surplus A h z (Ξ i) (A.Y z (G.τ i))) 1 fun _ _ => (sub_le_self _ (rk_nonneg _)).trans (share_le_one ..)]
      have := g₀ z; simp [e, pn.ne']; positivity
    · simpa [e] using s z e
  refine (Nearly.all _ fun i m => (low i).maps a (sub_le_iff_le_add'.1 (beyond i m))).mono_ae (by simp) (a.ae.mono fun z a m => ?_)
  set x := A.b / n * ∑ i ∈ .range n, surplus A h z (Ξ i) (A.Y z (G.τ i))
  obtain l | l := le_total x (3 * (A.b / n))
  · linarith [g₀ z]
  have s := (Nearly.all _ fun i k => surplus_le a (m i k 1 (one_mem _)) (G.τ i)).mono_ae (η := 1 / 10) (by simp; linarith)
    (Q := fun ω => 4 * (x - 3 * (A.b / n)) - flagDist ω.2 (D.thick h (Z.pos z - A.t) ω) (A.Y z) (A.Y (z * A.C.frob ω)) ≤ 0) (Marks.ae_lies.mono fun ω o k => by
      replace k := Finset.sum_le_sum k
      simp only [one_smul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at k
      have e := (abs_le.1 (G.flagDist_near o.regular (Marks.thick_pos o a.pos (Z.pos z - A.t)) (z * A.C.frob ω) z)).1
      rw [flagDist_comm]; linear_combination e + 4 * (A.b / n) * (k + unit))
  replace s := s.integral_le le_rfl (by linarith) fun _ => sub_le_self _ (flagDist_nonneg ..)
  rw [integral_sub (integrable_const _) (BddReal.integrable (by fun_prop)), integral_const, smul_eq_mul] at s
  nlinarith only [s, l, (abs_le.1 (A.weight a.far')).1, A.small, show g z = _ from rfl]

theorem thin (f : A.R ^ 20 ≤ exp ξ) (far : A.R ^ 20 ≤ exp P) : defect D A.Y A.C.frob (window D 1 P) A.R⁻¹ A.t ξ ≤ 100 * (A.b / n) := by
  have pn := G.pos; have := A.b_pos; have pε := A.ε_pos; have := A.R_pos
  have small : A.R⁻¹ ≤ A.R / 2 := by linarith [A.inv_le, A.small, A.big]
  have a : A.Allows A.R⁻¹ ξ P := ⟨⟨le_rfl, small⟩, by linarith [A.le_pow 20], far⟩
  have s := Nearly.all (.range n) fun i _ => ((G.level i).matches a).and <| ((G.level i).under (ξ := ξ) le_rfl
    (by grw [← f]; field_simp; exact one_le_pow₀ A.one_le_R) (one_le_exp_iff.1 ((one_le_pow₀ A.one_le_R).trans f))).le (η := A.ε) (by nlinarith [A.small])
  refine (Nearly.integral_le (c := 68 * (A.b / n)) (B := 4 * A.b) (s.mono_ae le_rfl ?_) (by positivity) (by positivity) fun z => ?_).trans ?_
  · filter_upwards [a.ae, ae_restrict_mem (band_measurableSet Z ξ)] with z a mem k
    have free := A.mem_free (ξ := Z.pos z) (by grw [← mem.1, ← f, ← A.le_pow 20])
    have s := Nearly.all _ fun i m => (le_surplus a ((k i m).1 free 1 (one_mem _)) (G.τ i)).imp (Q := fun ω =>
      exc (A.red A.R⁻¹ z ω (A.Y (z * A.C.frob ω) (G.τ i))) (A.red _ z ω (A.Y z (G.τ i))) ≤ 50 * A.ε) fun ω e => by
        have u := (excess_triangle₄ _ _ (A.K A.R⁻¹ z ⊔ A.Y z (G.τ i))).trans (add_le_add (k i m).2 (excess_sup_right_le ..))
        rw [sup_comm, exc_sup_eq_mul_surplus a.pos a.le (A.on_Y ..), excess_of_ge₂ (A.K_le_K' a.pos.le le_rfl a.le z), A.rk_K a.pos.le a.le, A.rk_K' a.pos.le a.le] at u
        have : surplus A A.R⁻¹ z (G.X i) (A.Y z (G.τ i)) ≤ 2 * A.ε :=
          le_of_mul_le_mul_left (by linear_combination u + A.R⁻¹ * A.μ_le + 2 * A.ε * A.R⁻¹ * A.μ'_le) (mul_pos a.pos A.μ_pos)
        simp only [one_smul] at e; linarith
    refine (Nearly.integral_le (c := 10 * (A.b / n)) (s.mono_ae le_rfl (Marks.ae_lies.mono fun ω o k => ?_)) (by positivity) (by positivity)
      fun _ => flagDist_le ..).trans ?_
    · have e := (abs_le.1 (G.flagDist_near o.regular (Marks.thick_pos o a.pos (Z.pos z - A.t)) (z * A.C.frob ω) z)).2
      grw [flagDist_comm, sub_le_iff_le_add.1 e, Finset.sum_le_card_nsmul _ _ _ k, Finset.card_range, nsmul_eq_mul, G.small]; field_simp; linarith [G.big]
    · grw [A.window_le a.far', Finset.card_range, G.small]; field_simp; norm_num
  · refine (integral_mono_of_nonneg (.of_forall fun _ => flagDist_nonneg ..) (integrable_const _) (.of_forall fun _ => flagDist_le ..)).trans ?_
    grw [integral_const, smul_eq_mul, A.window_le a.far']; linarith
  · grw [probReal_univ, Finset.card_range, G.small]; field_simp; norm_num

end GaussianFoundations.SlidingFunctions.Cells.Crossing.Grid
