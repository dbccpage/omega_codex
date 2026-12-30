import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Signs.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Odometer.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights

noncomputable section
namespace SteinbergRankThree.Bundles.Twist.Stage.Row
open GaussianFoundations Maass RankTwoForms Half Lam Curves Function

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {τ : Twist K} [τ.Sound] {Z : τ.Stage I} (R : Z.Row A) (f : RealForm)

theorem exists_number_frames [IsEmpty I] : ∃ C > (0 : ℝ), ∀ ε w (g : Sheaf.Wide (1 : Sheaf σ A) w), (∀ a, 0 < w a) →
    f.number ε (R.toOver.pieces (g.isGood _)).mod = C * ∏ a, w a ^ 2 := by
  choose c p e using fun a => (R.label a).exists_realModuleDim_sections_eq Lam.polarisation
  refine ⟨∏ a, c a / 4, Finset.prod_pos fun a _ => div_pos (p a) four_pos, fun ε w g q => ?_⟩
  have l := R.toOver.lattices (g.isGood _) (R.slow _)
  have : Nonsingular K R.pi.Fun := .of_forms R.pi.jetAt fun _ h => Jets.Fun.ext h
  have o : (R.toOver.pieces (g.isGood _)).obj 0 = R.pi.lat (Sheaf.cocycle _ w) (Sheaf.weight _ w 1) := by
    simp [Over.obj, Setup.lat, Subsingleton.eq_zero (α := I →₀ ℕ), Setup.solutions, Setup.cocycle, Setup.weight]
  have j : Sheaf.cocycle (σ := σ) (I × Fin 2) w = .pi fun | .inl a => canonical (w a) | .inr _ => Torus.polarisation.cocycle 1 :=
    Cocycle.ext (funext₃ fun _ _ _ => by rw [Cocycle.pi_toFun, Fintype.prod_sum_type]; rfl)
  rw [RealForm.number, Finset.univ_eq_empty, Finset.toList_empty]
  refine (Pieces.start_quot (constant_nonneg 1) (zero_sub_negConstWeight 1)).trans ?_
  rw [← add_zero (uniformizerPowWeight I 1), ← l.deep, (l.isLat 0).rlen_deep_eq_mul_rdim (Nat.cast_nonneg _), o, Label.span_lat, R.pi.T_eq_sections ?_ (g.keeps _), j,
    R.apart_all.realModuleDim_sections_pi, Fintype.prod_sum_type, Fintype.prod_empty (ι := I × Fin 2), Nat.cast_one, one_mul, mul_one, ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun a _ => ?_
    have := e a _ (half_pos (q a))
    rw [(R.label a).sections_congr (cocycle_polarisation _), mul_div_cancel₀ _ two_ne_zero] at this
    exact this.trans (by change c a * _ ^ 2 = _; ring)
  · rw [Sheaf.weight, mul_one]
    exact (IsMetric.prod fun a _ => .eval (P := LeafOf) (H := BaseOf) (Sum.inl a) (isMetric_metric (w a))).mul
      (.prod fun b _ => .eval (P := LeafOf) (H := BaseOf) (Sum.inr b) (Torus.polarisation.isMetric 1))

theorem number_pos [Unique I] (d : τ.HasDegree) (ε) {w} (g : Sheaf.Wide (1 : Sheaf σ A) w) (p : ∀ a, 0 < w a) :
    0 < f.number ε (R.toOver.pieces (g.isGood _)).mod := by
  let u : Empty ⊕ Unit ≃ I := (Equiv.emptySum ..).trans (.ofUnique ..)
  let Z₁ : τ.Stage Empty := ⟨Empty.elim, Subsingleton.pairwise⟩
  let R₁ : Z₁.Row A := ⟨R.label, Empty.elim, R.apart, by simp [Stage.sites]⟩
  obtain ⟨C, c, e⟩ := R₁.exists_number_frames f
  obtain ⟨z, m⟩ := f.moments d
  set a := R.active (u (.inr ()))
  have s {w} (g : Sheaf.Wide (1 : Sheaf σ A) w) (p : ∀ a, 0 < w a) : ∃ C > (0 : ℝ), ∑ s, f.number (update ε (u (.inr ())) s) (R.toOver.pieces (g.isGood _)).mod =
      C * (w a ^ 2 * ∑ S, f.share τ S + 2 * w a * ∑ S, f.share τ S * f.offset S + ∑ S, f.share τ S * f.offset S ^ 2) := by
    refine ⟨C * ∏ b ∈ {a}ᶜ, w b ^ 2, mul_pos c (Finset.prod_pos fun b _ => pow_pos (p b) 2), ?_⟩
    rw [Drops.sum_number (R := R) (R₁ := R₁) (u := u) ⟨(·.elim), (·.elim), rfl⟩ f ε g (p _).le]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [e _ _ (g.offset f a S) fun b => add_pos_of_pos_of_nonneg (p b) ((Pi.single_nonneg (α := fun _ => ℝ)).2 (f.offset_nonneg S) b),
      Fintype.prod_eq_mul_prod_compl a, Finset.prod_congr rfl (g := (w · ^ 2)) (by simp +contextual), Pi.add_apply, Pi.single_eq_same]; ring
  obtain ⟨C, c, e⟩ := s g p
  obtain ⟨D, d, k⟩ := s (w := (w · / 2)) ⟨0, fun b => half_pos (p b), .one⟩ fun b => half_pos (p b)
  have n := nonneg_of_mul_nonneg_right (le_of_le_of_eq (Finset.sum_nonneg fun _ _ => by
    exact Rank.size_nonneg (good := fun P : NefGradedModule _ _ => P.Good) _ ((R.toOver.flat _ (R.slow _)).good (constant_nonneg 1) (zero_sub_negConstWeight 1))) k) d
  refine pos_of_mul_pos_right ((mul_pos c ?_).trans_le (e ▸ f.sum_le_number ε (R.toOver.flat _ (R.slow _)) u)) zero_le_four
  rw [z] at n ⊢; linarith [mul_pos (p a) m]

end SteinbergRankThree.Bundles.Twist.Stage.Row
