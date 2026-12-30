import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Minimiser
import Gln.GaussianModel.Foundations.Slopes.ConvexAnalysis

noncomputable section
namespace RankTwoForms.Weight
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset

variable {K : Lin} [Ranked K] {P ι : Type} [Finite ι] (w : Weight P) {N J X : K.Sub ι} {A A' : P → K.Sub ι} {Λ Λ' t : ℝ}

theorem sum_hull_layers {J : ℕ → K.Sub ι} {p : ℕ → ℝ} {m : ℕ} (top : J 0 ≤ N) (le : Antitone J) (h : ∀ i < m, w.IsMinimiser (p i) N A (J (i + 1)))
    (z : ∀ i < m, 0 ≤ p i) (l : 0 ≤ Λ := by positivity) :
    ∑ i ∈ range m, w.hull Λ (J i) (fun z => A z ⊔ J (i + 1)) = w.hull Λ (J 0) A - w.hull Λ (J m) A := by
  rw [← sum_range_sub' fun i => w.hull Λ (J i) A]
  refine sum_congr rfl fun i r => ?_
  rw [mem_range] at r
  rw [((h i r).restrict (le i.le_succ) ((le i.zero_le).trans top)).split Λ l (z i r)]; ring

variable [Complete K] (N A)

def tail (t : ℝ) : ℝ := w.share A (w.minimiser (max t 0) N A)

theorem tail_eq (l : 0 ≤ t := by positivity) : w.tail N A t = w.share A (w.minimiser t N A) := by rw [tail, max_eq_left l]
@[simp] theorem tail_zero : w.tail N A 0 = w.share A N := by simp [tail]
@[simp] theorem tail_nonneg (t : ℝ) : 0 ≤ w.tail N A t := w.share_nonneg ..
theorem tail_le_share (t : ℝ) : w.tail N A t ≤ w.share A N := w.share_le_share A (w.minimiser_le ..)

@[gcongr] theorem tail_mono {N : K.Sub ι} (i : X ≤ N) (p : Λ ≤ Λ') : w.tail X A Λ' ≤ w.tail N A Λ :=
  w.share_le_share A (w.minimiser_mono (max_le_max_right 0 p) i fun _ => le_rfl)

theorem antitone_tail : Antitone (w.tail N A) := fun _ _ => w.tail_mono A le_rfl

theorem intervalIntegrable_tail (a b : ℝ) : IntervalIntegrable (w.tail N A) MeasureTheory.volume a b := (w.antitone_tail N A).intervalIntegrable

theorem mul_tail_le (t : ℝ) (l : 0 ≤ t := by positivity) : t * w.tail N A t ≤ w.hull t N A := w.tail_eq N A l ▸ (w.isMinimiser t N A).mul_share_le

theorem hull_le_add_tail (Λ t : ℝ) (l : 0 ≤ t := by positivity) : w.hull Λ N A ≤ w.hull t N A + (Λ - t) * w.tail N A t :=
  w.tail_eq N A l ▸ (w.isMinimiser t N A).tangent Λ

theorem IsMinimiser.share_mem {w : Weight P} {N A} (h : w.IsMinimiser Λ N A J) (p : Λ < t) (l : 0 ≤ Λ := by positivity) :
    w.share A J ∈ Set.Icc (w.tail N A t) (w.tail N A Λ) := by
  have := l.trans p.le
  rw [w.tail_eq N A, w.tail_eq N A]
  exact ⟨w.share_le_share A (h.le_of_lt (w.isMinimiser t N A) p le_rfl fun _ => le_rfl), w.share_le_share A h.le_minimiser⟩

theorem integral_tail (l : 0 ≤ Λ := by positivity) (l' : 0 ≤ Λ' := by positivity) : ∫ t in Λ..Λ', w.tail N A t = w.hull Λ' N A - w.hull Λ N A := by
  have s : HarderNarasimhanLattice.HasSubgradient (fun t => -(w.hull (max t 0) N A + min t 0 * w.share A N)) fun t => -w.tail N A t := fun s t => by
    have a := w.hull_le_add_tail N A (max t 0) (max s 0)
    rw [show w.tail N A (max s 0) = w.tail N A s by simp [tail]] at a
    have b : min s 0 * w.tail N A s = min s 0 * w.share A N := by obtain h | h := le_total s 0 <;> simp [tail, h]
    linear_combination a + b + mul_le_mul_of_nonpos_left (w.tail_le_share N A s) (min_le_right t 0) + w.tail N A s * (min_add_max t 0 - min_add_max s 0)
  have := s.integral Λ Λ'
  simp [l, l'] at this; linarith

theorem hull_eq_integral (l : 0 ≤ Λ := by positivity) : w.hull Λ N A = ∫ t in 0..Λ, w.tail N A t := by simp [w.integral_tail N A le_rfl l]

variable {N A} {K' : Lin} [Ranked K'] [Complete K'] {Q κ : Type} [Finite κ] {w' : Weight Q} {M : K'.Sub κ} {B : Q → K'.Sub κ} {x y ε : ℝ}

theorem mul_hull_le_of_tail (h : ∀ t ∈ Set.Icc 0 Λ, x * w.tail N A t ≤ y * w'.tail M B t + ε) (l : 0 ≤ Λ := by positivity) :
    x * w.hull Λ N A ≤ y * w'.hull Λ M B + Λ * ε := by
  have i := (w'.intervalIntegrable_tail M B 0 Λ).const_mul y
  have := intervalIntegral.integral_mono_on l ((w.intervalIntegrable_tail N A ..).const_mul x) (i.add intervalIntegrable_const) h
  simpa [intervalIntegral.integral_add i intervalIntegrable_const, integral_tail _ _ _ le_rfl l] using this

end RankTwoForms.Weight
