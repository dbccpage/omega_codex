import Gln.GaussianModel.RankTwo.Heights.Sizes.LiouvilleInequality
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.Defs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.MeanTests

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Square Filter Real ValuedField

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Θ : Integers.Theta L} {Y : Coordinate W}

theorem Trial.exists_expr (T : Trial Θ) : ∃ P : PointExpr (IteratedFunctionField Θ) (Fin T.n × T.ι) T.n, ∀ {K : Lin} [Tensor K] (f : SitedFieldEmbedding _ K) v, P.value f v = .pi fun k => T.e.eval f (v k) := by
  unfold Lin.Sub.pi Lin.Sub.inter
  induction @Finset.univ (Fin T.n) (.ofFinite _) using Finset.cons_induction with
  | empty => exact ⟨.const ⊤, by simp⟩
  | cons k s _ h =>
    obtain ⟨P, h⟩ := h
    obtain ⟨A, a⟩ := Expr.exists_comap (⟨T.e.α, fun a => (T.e.p a, k, T.e.m a), T.e.R, trivial⟩ : PointExpr (IteratedFunctionField Θ) T.ι T.n) (.pull (k, ·))
    exact (A.exists_inf P).imp fun B b K _ f v => by rw [Finset.inf_cons, ← h, PointExpr.value, b, a]; rfl

variable [Sheaves L] [Places L] [HasCopies L] (Q : Square Θ) [Q.Crossings] [Q.Taylor]

theorem Trial.exists_test (T : Trial Θ) (x : MainLog) : ∃ (α : Type) (_ : Finite α) (p : α → _) (m A : _), Q.IsFn₂ A ∧ ∀ {F : Far W} {c} (u : F.HasUnit Q c) i (z : Fin T.n → F.Pt),
    (Mirror.atFar Θ (i = 0) (.exp (LogLeg.ofMain (![0, -x] i))) F fun _ => A).relImage
      (blockOf (fun y : Fin T.n × Member => F.value Y.toRules (z y.1) (Mirror.moved (i = 0) (.exp (LogLeg.ofMain (![0, -x] i))) y.2)) p m) =
    (Lin.Sub.pi fun k => T.e.atFar Y i u ((![1, -1] i : ℝ) • x) (z k)).prod (farEmb u i ((![1, -1] i : ℝ) • x) T.Z) := by
  obtain ⟨P, value⟩ := T.exists_expr
  let P := P.prod (.const T.Z)
  obtain ⟨A, a, e⟩ := IteratedFunctionField.exists_germ Q P.K
  refine ⟨P.α, inferInstance, (P.g · |>.1), fun b => ((P.g b).2.1, (P.g b).2.2 * ratio x), _, a.scale (principalPosition x) 0, fun {F _} u i z => ?_⟩
  have far : Mirror.atFar Θ (i = 0) (.exp (LogLeg.ofMain (![0, -x] i))) F (fun _ => scale Θ (principalPosition x) 0 A) = farEmb u i ((![1, -1] i : ℝ) • x) P.K := by
    rw [← e, farEmb_germ u a, Mirror.atFar]
    refine congrArg _ (funext fun n => ?_)
    fin_cases i <;> simp [Mirror.turned, scale, side, mirror, Θ.tr_tr, Θ.tr_zero, a.mem, principalPosition_eq, -LogLeg.ofMain_apply, -posn_apply] <;> abel_nf
  have moved m : Mirror.moved (i = 0) (.exp (LogLeg.ofMain (![0, -x] i))) (m * ratio x) = onSide i m * ratio ((![1, -1] i : ℝ) • x) := by
    fin_cases i <;> ext : 1 <;> simp [Mirror.moved, onSide, ratio, funext_iff, mul_assoc, Leg.exp_neg, -LogLeg.ofMain_apply]
  have := show P.value (farEmb u i ((![1, -1] i : ℝ) • x)) (fun k m => F.value Y.toRules (z k) (onSide i m * ratio ((![1, -1] i : ℝ) • x))) = _ from PointExpr.value_prod ..
  rw [value, PointExpr.value_const, PointExpr.value_eq] at this
  simp only [blockOf, moved, far]; exact this

theorem reciprocal (law : SameLaw Y Q) : Reciprocal Q Y := fun T I 𝒰 t x θ top o => by
  obtain ⟨α, _, p, m, A, a, e⟩ := T.exists_test (Y := Y) Q x
  obtain ⟨r, law⟩ := law p m (.fst + .snd) a o
  replace law : ∀ᶠ F in typicalFar W, ∀ c (u : F.HasUnit Q c) i t C, (∀ᶠ n in F.𝒰, |t n - legOf F n| ≤ C) →
      T.mean Y i u (excMod (![1, exp (-x.1)] i * θ * c)) ((![1, -1] i : ℝ) • x) = r F.𝒰 t - rk T.Z := by
    filter_upwards [eventually_all.2 fun i : Fin 2 => law (i = 0) (.exp (LogLeg.ofMain (![0, -x] i)))] with F law c u i t C h
    have p : 0 < c * exp (![0, -x] i).1 * θ := by have := u.pos; positivity
    rw [← law i c t C u h, show ![1, exp (-x.1)] i * θ * c = c * exp (![0, -x] i).1 * θ by fin_cases i <;> simp <;> ring]
    simp only [e u, Trial.mean, excMod_eq_test _ _ p, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq, one_mul, Emb.rk_eq, Leg.coe_exp]; rfl
  refine ⟨r 𝒰 t - rk T.Z, eventually_iSup.2 fun c => ?_⟩
  replace top := tendsto_atTop_add_const_right _ c top
  filter_upwards [typical_of_typicalFar law top, primeLaw_le_window top (typical_mem_window 1)] with ω law m h V d u i
  exact law h V d u i t (|c| + 1) (m.mono fun n m => by
    obtain ⟨a, b⟩ := mem_primesIn.1 m
    exact abs_sub_le_iff.2 ⟨by dsimp [legOf]; linarith [neg_abs_le c], by dsimp [legOf]; linarith [le_abs_self c]⟩)

end RankTwoForms.Heights
