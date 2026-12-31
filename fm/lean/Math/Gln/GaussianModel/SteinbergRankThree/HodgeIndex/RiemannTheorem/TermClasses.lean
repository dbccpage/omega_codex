import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.GeneratingCut
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.ExactRoofGluing
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Width
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.Classes

noncomputable section

namespace SteinbergRankThree.Hodge.Riemann
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family Variety

attribute [local irreducible] Family.vol Family.hull Family.inter

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {W G O Y Y' S S' L L' : ℕ → Sys Ω} {X K Q : Sys Ω} {u : ℕ → ℕ}
  {σ σ' s c t : ℝ} {ξ ξ' : V.Cl}

variable (𝓕) in
def Tame (Y : ℕ → Sys Ω) : Prop := 𝓕.Rational Y ∧ ∃ B, ∀ᶠ n in 𝓕.𝒰, V.Finite (Y n) ∧ ‖V.cls (Y n)‖ ≤ B * 𝓕.unit n

variable (𝓕) in
structure HasClass (Y : ℕ → Sys Ω) (ξ : V.Cl) : Prop where
  rational : 𝓕.Rational Y
  finite : ∀ᶠ n in 𝓕.𝒰, V.Finite (Y n)
  tendsto : Tendsto (fun n => (𝓕.unit n)⁻¹ • V.cls (Y n)) 𝓕.𝒰 (𝓝 ξ)

theorem HasClass.mul (h : HasClass 𝓕 Y ξ) (h' : HasClass 𝓕 Y' ξ') : HasClass 𝓕 (Y * Y') (ξ + ξ') :=
  have f := h.finite.and h'.finite
  ⟨h.rational.mul h'.rational, f.mono fun _ f => f.1.mul f.2, (h.tendsto.add h'.tendsto).congr' (f.mono fun _ f => by simp [cls_mul f.1 f.2])⟩

theorem hasClass_pow (x : V.Finite X) (l : Tendsto (fun n => u n / 𝓕.unit n) 𝓕.𝒰 (𝓝 t)) : HasClass 𝓕 (fun n => X ^ u n) (t • V.cls X) :=
  ⟨(pure_pow x (hasVolume x) l).1.rational, .of_forall fun _ => x.pow _, (l.smul_const _).congr fun n => by rw [cls_pow x, smul_smul, inv_mul_eq_div]⟩

theorem Thin.hasClass (h : Thin 𝓕 O) : HasClass 𝓕 O 0 := by
  obtain ⟨C, c⟩ := V.exists_norm_cls_le
  refine ⟨h.null.rational, (h 1 one_pos).mono fun _ => .of_width, Metric.tendsto_nhds.2 fun ε e => ?_⟩
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e C
  filter_upwards [h δ d] with n w
  have p := 𝓕.unit_pos n
  rw [dist_zero_right, norm_smul_of_nonneg (by positivity), inv_mul_lt_iff₀ p]
  nlinarith [c _ _ w]

theorem HasClass.tame (h : HasClass 𝓕 Y ξ) : Tame 𝓕 Y := by
  refine ⟨h.rational, ‖ξ‖ + 1, h.finite.and ((h.tendsto.norm.eventually_le_const (lt_add_one _)).mono fun n l => ?_)⟩
  have p := 𝓕.unit_pos n
  rwa [norm_smul_of_nonneg (by positivity), inv_mul_le_iff₀' p] at l

theorem Tame.mul (h : Tame 𝓕 Y) (h' : Tame 𝓕 Y') : Tame 𝓕 (Y * Y') :=
  have ⟨r, B, b⟩ := h
  have ⟨r', B', b'⟩ := h'
  ⟨r.mul r', B + B', (b.and b').mono fun n ⟨b, b'⟩ => ⟨b.1.mul b'.1, by
    rw [Pi.mul_apply, cls_mul b.1 b'.1, add_mul]; exact norm_add_le_of_le b.2 b'.2⟩⟩

theorem Tame.le_sq (h : Tame 𝓕 Y) (l : c < 𝓕.vol Y) : ∀ᶠ n in 𝓕.𝒰, c * 𝓕.unit n ^ 2 ≤ V.cls (Y n) ⬝ V.cls (Y n) := by
  obtain ⟨r, B, b⟩ := h
  simpa only [sub_sub_cancel] using vol_le_cls r b (sub_pos.2 l)

theorem Tame.le_sqrt (h : Tame 𝓕 Y) (l : c < √(𝓕.vol Y)) : ∀ᶠ n in 𝓕.𝒰, V.Finite (Y n) ∧ c * 𝓕.unit n ≤ √(V.cls (Y n) ⬝ V.cls (Y n)) := by
  refine (h.2.choose_spec.mono fun _ h => h.1).and ?_
  obtain z | z := le_total c 0
  · exact .of_forall fun n => (mul_nonpos_of_nonpos_of_nonneg z (𝓕.unit_pos n).le).trans (Real.sqrt_nonneg _)
  exact (h.le_sq ((Real.lt_sqrt z).1 l)).mono fun n l => Real.le_sqrt_of_sq_le (by rwa [mul_pow])

theorem tendsto_unit (e : ∀ n, 𝓕.unit n = u n) : Tendsto (fun n => u n / 𝓕.unit n) 𝓕.𝒰 (𝓝 1) := by
  simp [← e, (𝓕.unit_pos _).ne']

theorem Tame.le_dot (h : Tame 𝓕 Y) (x : V.Finite X) (big : 0 < V.cls X ⬝ V.cls X) (e : ∀ n, 𝓕.unit n = u n) (l : c < 𝓕.inter (fun n => X ^ u n) Y) :
    ∀ᶠ n in 𝓕.𝒰, c * 𝓕.unit n ≤ V.cls X ⬝ V.cls (Y n) := by
  obtain ⟨⟨r, -⟩, v⟩ := pure_pow x (hasVolume x) (tendsto_unit e)
  obtain ⟨j, large⟩ := exists_nat_gt (c ^ 2 / (V.cls X ⬝ V.cls X) / (2 * (𝓕.inter (fun n => X ^ u n) Y - c)))
  rw [div_lt_iff₀ (by linarith)] at large
  have z : Tame 𝓕 ((fun n => X ^ u n) ^ j) := by
    simpa only [Pi.pow_def, pow_right_comm X j] using (hasClass_pow (x.pow j) (tendsto_unit e)).tame
  have low : (j * (V.cls X ⬝ V.cls X) + c) ^ 2 / (V.cls X ⬝ V.cls X) < 𝓕.vol ((fun n => X ^ u n) ^ j * Y) := by
    rw [vol_mul (r.pow j) h.1, vol_pow r, inter_pow_left r h.1, v]
    exact lt_of_eq_of_lt (b := j ^ 2 * (V.cls X ⬝ V.cls X) + 2 * j * c + c ^ 2 / (V.cls X ⬝ V.cls X)) (by field_simp; ring) (by linarith [vol_nonneg h.1])
  filter_upwards [(z.mul h).le_sq low, h.2.choose_spec] with n l f
  have p := 𝓕.unit_pos n
  rw [div_mul_eq_mul_div, div_le_iff₀' big, ← mul_pow] at l
  replace l := l.trans (((nef_cls X).timelike big).index _)
  simp only [Pi.mul_apply, Pi.pow_apply, cls_mul ((x.pow _).pow _) f.1, cls_pow (x.pow _), cls_pow x, dot_add, dot_smul, ← e] at l
  have := cls_dot_nonneg (V := V) X (Y n)
  by_contra! lt
  exact l.not_gt (pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero)

theorem Splits.chern (h : Splits V.const X K Q) (x : V.Finite X) :
    (0 < K.rank → V.Finite K) ∧ (0 < Q.rank → V.Finite Q) ∧ (K.rank / X.rank) • V.cls K + (Q.rank / X.rank) • V.cls Q ≤ V.cls X := by
  have p := x.over.pos
  obtain ⟨N, A, C, c, l, rfl, rfl, rfl⟩ := h
  refine ⟨by simpa using x.sub c l, by simpa using x.quot c l, fun H => ?_⟩
  have := chern_add_le x c l H
  simp only [Variety.chern, add_dot, smul_dot, div_mul_eq_mul_div, ← add_div] at this ⊢
  rwa [div_le_iff₀' p]

theorem Tame.piece (h : Tame 𝓕 Y) (r : 𝓕.Rational S) {w : ℕ → ℝ} (t : Tendsto w 𝓕.𝒰 (𝓝 σ)) (p : 0 < σ)
    (le : ∀ᶠ n in 𝓕.𝒰, (0 < w n → V.Finite (S n)) ∧ w n • V.cls (S n) ≤ V.cls (Y n)) : Tame 𝓕 S := by
  obtain ⟨-, B, b⟩ := h
  obtain ⟨C, z, c⟩ := exists_norm_le_dot (timelike_axis (E := V.Cl))
  refine ⟨r, C * (B / (σ / 2)), ?_⟩
  filter_upwards [b, le, t.eventually_const_le (half_lt_self p)] with n b le t
  refine ⟨le.1 (by linarith), (c _ (nef_cls _)).trans ?_⟩
  rw [mul_assoc, mul_le_mul_iff_right₀ z, div_mul_eq_mul_div, le_div_iff₀ (half_pos p)]
  have := (nef_axis.dot_le le.2).trans (le_of_abs_le (abs_dot_le ..))
  rw [norm_axis, dot_smul] at this
  nlinarith [nef_axis.dot_nonneg (nef_cls (V := V) (S n)), b.2]

namespace Cuts
variable (h : Cuts 𝓕 W Y S L σ) (k : Knife 𝓕 W G) (y : HasClass 𝓕 Y ξ)
include h k y

theorem chern : ∀ᶠ n in 𝓕.𝒰, (0 < (S n).rank → V.Finite (S n)) ∧ (0 < (L n).rank → V.Finite (L n)) ∧
    ((S n).rank / (Y n * plain (W n)).rank) • V.cls (S n) + ((L n).rank / (Y n * plain (W n)).rank) • V.cls (L n) ≤ V.cls (Y n) := by
  filter_upwards [h.splits, y.finite, k.left.over] with n h y w
  have c := over_plain w V.const
  simpa only [cls_mul y (.const c), cls_const c, add_zero] using h.chern (y.mul (.const c))

theorem tame (p : 0 < σ) : Tame 𝓕 S :=
  y.tame.piece (h.rational k y.rational p) h.share.share (half_pos p) ((h.chern k y).mono fun _ h =>
    ⟨fun p => h.1 (pos_of_mul_pos_left p (inv_nonneg.2 (Sys.rank_nonneg _))),
      le_of_add_le_of_nonneg_left h.2.2 ((nef_cls _).smul (div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _))).nonneg⟩)

theorem tame_quot : Tame 𝓕 L :=
  y.tame.piece (h.rational_quot k y.rational) (h.tendsto_quot y.rational.over k.left.over) (by linarith [h.le_one k y.rational.over])
    ((h.chern k y).mono fun _ h => ⟨fun p => h.2.1 (pos_of_mul_pos_left p (inv_nonneg.2 (Sys.rank_nonneg _))),
      le_of_add_le_of_nonneg_right h.2.2 ((nef_cls _).smul (div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _))).nonneg⟩)

end Cuts

theorem Cuts.eventually_exists_isRoof (h : Cuts 𝓕 W Y S L σ) (h' : Cuts 𝓕 W Y' S' L' σ') (k : Knife 𝓕 W G) (y : HasClass 𝓕 Y ξ) (y' : HasClass 𝓕 Y' ξ')
    (x : V.Finite X) (big : 0 < V.cls X ⬝ V.cls X) (e : ∀ n, 𝓕.unit n = u n) (p : 0 < s) (l : s < σ) (l' : s < σ')
    (lt : V.cls X ⬝ (ξ + ξ') - 𝓕.inter (fun n => X ^ u n) W + (1 - s) * 𝓕.inter (fun n => X ^ u n) G < s * c)
    (degree : V.cls X ⬝ (ξ + ξ') ≤ 𝓕.inter (fun n => X ^ u n) (Y * Y')) :
    ∀ᶠ n in 𝓕.𝒰, ∃ R, V.IsRoof R (S n * Y' n) (S' n * Y n) ∧ V.cls X ⬝ V.cls R ≤ c * 𝓕.unit n := by
  have m := (hasClass_pow x (tendsto_unit e)).rational
  have z := y.mul y'
  obtain ⟨_, a, -⟩ := h.mul y.rational.over k.left.over y'.rational.over
  obtain ⟨_, b, -⟩ := h'.mul y'.rational.over k.left.over y.rational.over
  rw [mul_comm Y' Y] at b
  obtain ⟨R, E, _, θ, r, le, sub⟩ := a.sup b
  have one := r.le_one k z.rational.over
  have low := r.le_inter_quot (c := 0) k z.rational m le_rfl (hull_nonneg z.rational.over le_rfl) (by simp)
  obtain ⟨d, lo, hi⟩ := exists_between (show (V.cls X ⬝ (ξ + ξ') - s / 2 * c) / (1 - θ / 2) < 𝓕.inter (fun n => X ^ u n) E by
    rw [div_lt_iff₀ (by linarith only [one])]
    linarith only [low, lt, degree, mul_le_mul_of_nonneg_right (l'.le.trans le) (inter_nonneg m k.right)])
  rw [div_lt_iff₀' (by linarith only [one]), sub_lt_comm] at lo
  have t := (((continuous_const (y := V.cls X)).hodgeDot continuous_id).tendsto _ |>.comp z.tendsto).sub
    ((r.tendsto_quot z.rational.over k.left.over).mul_const d)
  filter_upwards [sub, r.chern k z, (r.tame_quot k z).le_dot x big e hi, t.eventually_le_const lo, z.rational.over.mul (null_plain k.left.over).over,
    a.share.share.eventually_const_le (div_lt_div_of_pos_right l two_pos), b.share.share.eventually_const_le (div_lt_div_of_pos_right l' two_pos)]
    with n sub chain deg t o a b
  have w : 0 < ((Y * Y') n * plain (W n)).rank := o.pos
  replace a := (le_div_iff₀ w).1 a
  have pos := mul_pos (half_pos p) w
  obtain ⟨P, roof, cls⟩ := exists_isRoof_cls_le_chern (chain.1 (pos.trans_le (a.trans sub.1.rank_le))) sub.1 sub.2.1 pos a ((le_div_iff₀ w).1 b)
  refine ⟨P, roof, le_of_mul_le_mul_left ?_ (half_pos p)⟩
  replace cls := (nef_cls X).dot_le cls
  replace chain := (nef_cls X).dot_le chain.2.2
  rw [Variety.chern, dot_smul, dot_smul, mul_right_comm, ← le_div_iff₀ w, ← div_mul_eq_mul_div] at cls
  simp only [Function.comp, id, dot_smul, dot_add] at t chain
  rw [sub_le_iff_le_add, inv_mul_le_iff₀ (𝓕.unit_pos n)] at t
  linarith only [t, cls, chain, mul_le_mul_of_nonneg_left deg (div_nonneg (E n).rank_nonneg w.le)]

end SteinbergRankThree.Hodge.Riemann
