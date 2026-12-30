import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Numbers.TestNumbers
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Signs.Positivity

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Function
open scoped Classical

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (f : RealForm) {τ : Twist K} [τ.Sound]

theorem Twist.Stage.Row.number_one_pos (d : τ.HasDegree) {I : Type} [Fintype I] [DecidableEq I] {Z : τ.Stage I} (R : Z.Row I) (e : ∀ a, R.active a = a) (ε)
    {w} (h : Sheaf.Wide (1 : Sheaf σ I) w) : 0 < R.number f ε h := by
  induction k : Fintype.card I using Nat.strong_induction_on generalizing I with | _ n ih => ?_
  have p (a) : 0 < w a := let ⟨_, l, h⟩ := h; (h.nonneg a).trans_lt (l a)
  obtain _ | ⟨⟨a⟩⟩ := isEmpty_or_nonempty I
  · obtain ⟨C, o, e⟩ := R.exists_number_frames f
    rw [number, e ε w h p]; simpa
  have one (q : I → Prop) [Fintype {b // q b}] : Sheaf.Wide (1 : Sheaf σ {b // q b}) (w ·) := ⟨0, (p ·), .one⟩
  rw [R.number_mul f ε (R.part (.subtype _) (.subtype _) id) (R.part (.subtype _) (.subtype _) id) (.sumCompl (· = a)) (.sumCompl (· = a))
    (by rintro (_ | _) <;> rfl) (by simp [e]) h (one _) (one _) (mul_one 1).symm]
  exact mul_pos (number_pos _ f d _ (one _) (p ·)) (ih _ (k ▸ Fintype.card_subtype_lt (x := a) (by simp)) _ (fun _ => rfl) _ _ rfl)

theorem Grove.number_bare_pos (d : τ.HasDegree) {T₀ : Framing K} {I : Finset (Curve T₀.source.sites)} (h : Curve.Apart I) : 0 < (bare h).number f τ {∅} := by
  obtain ⟨_, a⟩ := τ.exists_stage I (bare h).T.source.countable
  have {r : Sheaf σ I} {w} (g : r.Wide w) (e : r = 1) (ε) : 0 < ((bare h).row a).number f ε g := by
    subst e; exact Twist.Stage.Row.number_one_pos f d _ (fun _ => rfl) ..
  rw [number_singleton _ f a]; exact this _ (ThickGraphForest.mono_bare _) _

end SteinbergRankThree.Bundles
