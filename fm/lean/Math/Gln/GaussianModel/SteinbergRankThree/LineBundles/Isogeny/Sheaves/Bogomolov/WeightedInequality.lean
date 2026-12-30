import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Bogomolov.SecondChernCharacter
namespace SteinbergRankThree.Isogeny.Sheaf.IsWeightedMaximiser
open GaussianFoundations Lin.Sub MeasureTheory Bogomolov
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι α : Type} [Fintype ν] [Fintype ι] [Fintype α] {τ : Bool → ℍ} {V : ι → Twist τ ν}
  {Z : Cls ν} {T : ℝ} {F : α → Subsheaf K ν ι} {P : ℝ → Subsheaf K ν ι}

theorem integrable (h : IsWeightedMaximiser V Z T F P) (f t a b) : IntervalIntegrable (fun u => degree V (P u) f t) volume a b := integrable_degree f t a b h

theorem bogomolov (h : IsWeightedMaximiser V Z T F P) {r : ℕ} {u : Fin (r + 1) → ℝ} (m : Monotone u) (top : P (u 0) = ⊤) (bot : P (u (.last r)) = ⊥)
    (f) {t : ν → ℤ} (even : ∀ j, Even (t j)) (w : Fin r → ν → ℤ) :
    chern V Z f (t ·) - ∑ i, (tilt V Z f (t ·) (w i ·) (P (u i.castSucc)) - tilt V Z f (t ·) (w i ·) (P (u i.succ))) ≤
      (∫ v in u 0..u (.last r), degree V (P v) f t) + u 0 * degree V (⊤ : Subsheaf K ν ι) f t - T * ∑ a, degree V (F a) f t := by
  let ψ v := T * ∑ j, degree V (P v ⊓ F j) f t - v * degree V (P v) f t
  suffices ChernGe f t 0 Z V (P (u (.last r))) (chern V Z f (real t) + ψ (u 0) - ψ (u (.last r)) - (∫ v in u 0..u (.last r), degree V (P v) f t) -
      ∑ i, (tilt V Z f (real t) (real (w i)) (P (u i.castSucc)) - tilt V Z f (real t) (real (w i)) (P (u i.succ)))) by
    have := (bot ▸ this).bot h.pos even
    have e : degree V (⊥ : Subsheaf K ν ι) f t = 0 := by simp [algebraic_bot.degree_eq, Cls.deg]
    simp only [ψ, top, bot, bot_inf_eq, top_inf_eq, e, Finset.sum_const_zero] at this
    linarith
  clear bot
  induction r with
  | zero => simpa [top] using .top fun f => (h.pos f).posSemidef
  | succ r i =>
    refine (((i (u := fun j => u j.castSucc) (m.comp Fin.strictMono_castSucc.monotone) top fun j => w j.castSucc).twist (h.algebraic _) h.pos even
      (w (.last r))).window h (m (Fin.le_last _)) ?_).twist (h.algebraic _) h.pos even 0
    rw [Fin.sum_univ_castSucc, ← intervalIntegral.integral_add_adjacent_intervals (h.integrable f t (u 0) (u (Fin.last r).castSucc)) (h.integrable f t _ (u (.last _)))]
    simp only [ψ, Fin.castSucc_zero, Fin.succ_last, Fin.succ_castSucc]; linarith
