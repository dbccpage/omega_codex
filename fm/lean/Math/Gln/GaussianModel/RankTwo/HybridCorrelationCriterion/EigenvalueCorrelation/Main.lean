import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.MatrixCoefficients
import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.Recurrence
import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.Values.Main

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Descent Arithmetic ArithmeticSynthesis Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {τ : Scale} {W : AllFields τ L}
  {Y : Planes.Coordinate W} {R : S.Realises Y} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor] [Q.Rationals] [Q.HasMembers Y]
  [Terms] [Algebraic] [Independence] [Legs.Residues Q] (G : Data R Q) {C : Arithmetic.Closure Θ} (mass : S.HasMass) (hard : Strong (constants L).lin)
include mass hard

variable {G} in
theorem Start.exists_next (O : Start G C) (a : G.Avoid) {M γ ε : ℝ} {K} {B : ℕ → ℕ → Set _} {p : ℕ → LogLeg → Prop} (pos : 0 < K) (gap : 0 < γ) (e : 0 < ε)
    (small : M * ε < γ / 2) (avoid : ∀ n m, ∀ z ∉ B n m, a.Good n m z ∧ p m (z.1 - z.2.1.leg.log))
    (h : ∀ᶠ y in O.𝒱, (O.ξ y).1 ∈ Ioo 0 2 ∧ C.RecursAtPlaces Q G.b G.t M γ K (B (O.n y)) (O.ξ y)) :
    ∃ O' : Start G C, ε ^ 2 + ‖O.X‖ ^ 2 ≤ ‖O'.X‖ ^ 2 ∧ ∀ᶠ y in O'.𝒱, p (O'.n y) (O'.ξ y) := by
  classical
  obtain ⟨𝒜, stage⟩ : ∃ 𝒜 : Ultrafilter (Finset (range fun T : C.Test => T.value Q) × ℕ), Tendsto id 𝒜.toFilter (atTop ×ˢ atTop) := Ultrafilter.exists_le _
  let 𝒱 := uiter O.𝒱 fun _ => 𝒜
  have t : Tendsto Prod.fst 𝒱.toFilter O.𝒱 := tendsto_fst_uiter
  have : Unbounded 𝒱.toFilter := ⟨_, O.big.comp t⟩
  obtain ⟨term, le, los⟩ := Terms.out S 𝒱
  replace h := (t.eventually h).mono fun i h => Sigma.exists'.1 <| exists_samples h.2 pos gap h.1 (fun m z n => ⟨_, (avoid _ m z n).1.sound⟩)
    ((le _ ((O.pull t).prim O.X) i).trans (by simpa using O.one)) (i.2.1.image (rangeSplitting _)) (ε := 1 / (i.2.2 + 1)) (by positivity)
  have := h.exists.choose_spec.nonempty
  obtain ⟨P, h⟩ := h.choice
  obtain ⟨Φ, norm, next⟩ := O.exists_functional t mass hard (fun i => (P i).2 ⟨0, pos⟩) a (B := fun i => B (O.n i.1)) fun _ m z n => (avoid _ m z n).1
  choose c bdd lim using fun k => exists_tendsto (h.mono fun _ h => abs_le.1 (h.2 k).1)
  choose O' grows prop using fun k => next (fun i => (P i).2 k) (fun s δ d => by
    have : ∀ᶠ i in 𝒱.toFilter, (s i.1).image (rangeFactorization _) ≤ i.2.1 ∧ 1 / (i.2.2 + 1) ≤ δ := eventually_uiter.2 <| .of_forall fun y =>
      (stage.fst.eventually_ge_atTop ((s y).image (rangeFactorization _))).and ((tendsto_one_div_add_atTop_nhds_zero_nat.comp stage.snd).eventually_le_const d)
    filter_upwards [h, this] with i h l using (h.2 k).2.mono fun _ h => ⟨h.1, h.2.1.trans l.2, fun T m => by
      simpa only [apply_rangeSplitting fun T : C.Test => T.value Q] using! (h.2.2 _ (Finset.mem_image_of_mem _ (l.1 (Finset.mem_image_of_mem _ m)))).trans l.2⟩) (lim k)
  by_contra no
  let X k := (umap 𝒱 fun i => act R Q C ((P i).2 k).g).prim ((O.pull t).prim O.X)
  have upper : ‖(K : ℝ)⁻¹ • ∑ k, c k • X k‖ + γ / 2 ≤ (∑ k, c k ^ 2) / (2 * K) := by
    refine le_of_tendsto_of_tendsto (.add_const _ ?_) ((tendsto_finsetSum _ fun k _ => (lim k).pow 2).div_const _) (h.mono fun _ => And.left)
    simp only [norm_eq_sqrt_real_inner, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
    exact ((tendsto_finsetSum _ fun k _ => (lim k).mul ((tendsto_finsetSum _ fun j _ => (lim j).mul (los ..)).const_mul _)).const_mul _).sqrt
  have lower := dist_means (u := fun k => Φ (X k)) (v := (c · / 2)) pos (fun k => abs_le.2 (bdd k)) fun k => abs_le_of_sq_le_sq (not_lt.1 fun l =>
    no ⟨O' k, by linarith [grows k], prop k p fun _ m z n => (avoid _ m z n).2⟩) e.le
  rw [Real.dist_eq, abs_le] at lower
  have sq : (K : ℝ)⁻¹ • ∑ k, c k • (c k / 2) = (∑ k, c k ^ 2) / (2 * K) := by simp [← mul_div_assoc, ← Finset.sum_div, sq]; ring
  grw [← norm] at upper
  simp only [map_smul, map_sum] at upper
  linarith

theorem Data.correlates [Nonempty Θ.Over] [Q.Kernels] [Q.Functions] [Q.Reciprocity] {θ : AddChar LogLeg Circle} (phase : Continuous θ) (squares : BoundedSquares G.b) {M m : ℝ}
    (big : 0 < M) (lt : 1 / 9 < m) (gain : ∀ n, m ≤ ∑ p ∈ primesIn 1 (G.t n), Sampling.gain G.b M p) : CorrelatesWithTrace Θ fun p => G.b p * θ p.leg.log := by
  obtain ⟨C⟩ := Closures.nonempty Θ
  by_contra no
  obtain ⟨γ, gap, K, pos, later⟩ := Sampling.volume_not_recurs_le C Q phase squares no G.tendsto big lt gain
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (half_pos gap) M
  have key (j : ℕ) : ∃ δ > 0, ∀ p : ℕ → LogLeg → Prop, (∀ᶠ n in atTop, volume {ξ ∈ box | ¬p n ξ} ≤ δ) →
      ∃ O : Start G C, j * ε ^ 2 ≤ ‖O.X‖ ^ 2 ∧ ∀ᶠ y in O.𝒱, p (O.n y) (O.ξ y) := by
    induction j with
    | zero =>
      obtain ⟨δ, q, l⟩ := exists_between volume_box_pos
      refine ⟨δ, q, fun p h => ?_⟩
      obtain ⟨𝒱, big⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
      obtain ⟨ξ, h⟩ := Eventually.choice (r := fun n ξ => ξ ∈ box ∧ p n ξ) <| (h.filter_mono big).mono fun n h => by
        by_contra! k; rw [sep_eq_self_iff_mem_true.2 k] at h; exact l.not_ge h
      obtain ⟨ξ₀, mem, t⟩ := isCompact_box.ultrafilter_le_nhds' (𝒱.map ξ) (h.mono fun _ => And.left)
      let f (A : Coeff S) : Coeff.Hom ⟨S.const.lin, .id _⟩ A := ⟨A.f, rfl⟩
      refine ⟨⟨ℕ, 𝒱, id, big, ξ, ξ₀, t, cls_of_mem_box mem, _, f _, 0, by simp, fun x _ _ => ?_⟩, by simp, h.mono fun _ => And.right⟩
      exact ⟨f _, Coeff.Spec.ext x.comm, by simp⟩
    | succ j ih =>
      obtain ⟨c, q, ih⟩ := ih
      obtain ⟨δ, q, h⟩ := later c q
      obtain ⟨a, k⟩ := G.exists_avoid (ENNReal.half_pos q.ne')
      refine ⟨δ / 2 / .ofReal (fldDeg * Real.log 4 * Real.exp 1), by simpa using q.ne', fun p few => ?_⟩
      let B n m := {y | ¬a.Good n m y} ∪ {y | y.1 - y.2.1.leg.log ∈ {ξ | ¬p m ξ} ∧ y.2 ∈ univ}
      obtain ⟨O, l, recurs⟩ := ih (fun n ξ => ξ.1 ∈ Ioo 0 2 ∧ C.RecursAtPlaces Q G.b G.t M γ K (B n) ξ) <| k.mono fun n k => by
        refine h (B n) ?_
        filter_upwards [eventually_ge_atTop n, G.tendsto.eventually_ge_atTop (G.t n), few] with m l l' few
        refine (measure_union_le ..).trans ((add_le_add (k m l l') ((legs_le ..).trans ?_)).trans_eq δ.add_halves)
        exact (mul_le_mul' few (window_le fun _ _ => prob_le_one)).trans (by rw [mul_one, mul_comm]; exact ENNReal.mul_div_le)
      exact (O.exists_next mass hard a pos gap e small (fun n m z => by simp [B]) recurs).imp fun _ => .imp_left fun _ => by push_cast; linarith
  obtain ⟨j, big⟩ := exists_lt_nsmul (pow_pos e 2) 1
  obtain ⟨δ, -, h⟩ := key j
  obtain ⟨O, l, -⟩ := h (fun _ _ => True) (by simp)
  rw [nsmul_eq_mul] at big
  nlinarith [O.one, norm_nonneg O.X]

end RankTwoForms.Hybrid.EigenvalueCorrelation
