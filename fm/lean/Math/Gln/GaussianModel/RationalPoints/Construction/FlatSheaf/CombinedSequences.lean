import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.ChainInstability
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SmoothedSubsheaves
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.WeightedChains.Chain
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Filter Topology Lin.Sub SlopeInstability Finset
open GaussianFoundations.Flag (Between)
open scoped NNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {R : Mixture U} {v : U} {a : ℝ}

variable (ι R v a) in
def Piece.HasDegreeGap (P : Piece c U) (r : ℝ) : Prop := ∃ X X' : L.Sub ι, P.Fin X ∧ P.Fin X' ∧ ∀ Y, P.Fin Y →
  r + Nat.card ι * P.size + 3 * (P.mix R X + P.ht v X') + 9 / 2 * a * dist X X' ≤ P.mix (R + .dirac v) Y + a * dist Y X'

theorem Member.IsWeaklyRegularMember.sum_slack_le {m : Member c U Unit} (h : m.IsWeaklyRegularMember) (sw : c.C.HasSwaps) (pos : R.Positive (forms U)) (p : 0 < a) {r : m.T → ℝ}
    (s : ∀ t, r t ≠ 0 → (m.piece t (m.chern t)).HasDegreeGap ι R v a (r t)) :
    2 * a * ∑ t, r t ≤ Nat.card ι * (2 * (1 + a) * (R + .dirac v).eval (fun _ => 1) * (R + .dirac v).eval (fun x => ∑ t, m.var x t) +
      2 * R.eval (m.disc v) + m.disc v v) := by
  classical
  obtain ⟨o, cools⟩ := h.exists_order ι sw
  let P (i : Fin o.chain.n) := m.piece (o.e i) (m.chern (o.e i))
  have fin (i) (Y : Between (m.bot.pow ι) (m.top.pow ι)) : (P i).Fin Y.1 ↔ Remark.Between o.data.Fin (o.chain i) (o.chain (i + 1)) Y :=
    ⟨fun k => ⟨k.fin, (o.lo_eq i).ge.trans k.bot_le, k.le_top.trans (o.hi_eq i).le⟩,
      fun k => ⟨⟨(k.1 0).1, (o.lo_eq i).trans_le k.2, le_of_le_of_eq (α := L.Sub ι) k.3 (o.hi_eq i).symm⟩, k.1⟩⟩
  have lift (i) {Y : L.Sub ι} (k : (P i).Fin Y) : ∃ A : Between (m.bot.pow ι) (m.top.pow ι), A.1 = Y :=
    ⟨⟨Y, (o.chain i).ge.trans ((o.lo_eq i).ge.trans k.bot_le), (k.le_top.trans (o.hi_eq i).le).trans (o.chain _).le⟩, rfl⟩
  have mix (i) {Y : Between (m.bot.pow ι) (m.top.pow ι)} (k : (P i).Fin Y.1) (Q) : Remark.height o.chain ((firstSideDirections U).mix Q) i Y = (P i).mix Q Y.1 := by
    have b := (fin i Y).1 k
    simp only [Remark.height, DegreeData.along_mix, Directions.mix_apply, ← Mixture.eval_fun_sub, ← Mixture.eval_mul_const, ← Mixture.eval_fun_add, Piece.mix]
    congr 1; ext x
    have e : o.data.chern o.chain i x * (rk Y - rk (o.chain i)) = m.chern (o.e i) x * (rk Y - rk (o.chain i)) := by
      by_cases n : (m.pow ι).size (o.e i) = 0
      · rw [← o.rank_eq, Chain.rank] at n
        simp [show rk Y - rk (o.chain i) = 0 by linarith [rk_mono b.2, rk_mono b.3]]
      · rw [o.chern_eq i n]
    rw [degreeData_along b.1, degreeData_along (o.chain.mem i), probeDirections_eval, e, Between.rk_def, Between.rk_def, ← o.lo_eq]
    simp [Piece.ht, Piece.rk, P, Piece.bot]
  let f (j : ℕ) := if l : j < o.chain.n then r (o.e ⟨j, l⟩) else 0
  have H (j) (n : j ∈ {j ∈ range o.chain.n | f j ≠ 0}) : ∃ Y Y', Remark.Between o.data.Fin (o.chain j) (o.chain (j + 1)) Y ∧
      Remark.Between o.data.Fin (o.chain j) (o.chain (j + 1)) Y' ∧ ∀ A, Remark.Between o.data.Fin (o.chain j) (o.chain (j + 1)) A →
        f j + 9 / 2 * a * dist Y Y' + 3 * (Remark.height o.chain ((firstSideDirections U).mix R) j Y + Remark.height o.chain ((firstSideDirections U).ev v) j Y') + o.chain.rank j ≤
          Remark.height o.chain ((firstSideDirections U).mix (R + .dirac v)) j A + a * dist A Y' := by
    obtain ⟨l, n⟩ := mem_filter.1 n
    lift j to Fin o.chain.n using mem_range.1 l
    rw [show f j = r (o.e j) by simp [f]] at n ⊢
    obtain ⟨_, _, y, y', k⟩ := s _ n
    obtain ⟨Y, rfl⟩ := lift j y; obtain ⟨Y', rfl⟩ := lift j y'
    refine ⟨Y, Y', (fin j _).1 y, (fin j _).1 y', fun A b => ?_⟩
    have : _ + _ * m.size _ + _ + _ ≤ _ := k _ ((fin j A).2 b)
    rw [← Directions.mix_dirac, mix j y, mix j y', mix j ((fin j A).2 b), o.rank_eq, Member.size_pow, ← Between.isometry.dist_eq, ← Between.isometry.dist_eq A,
      show (P j).mix (.dirac v) Y'.1 = _ from Mixture.eval_dirac ..]
    linarith
  choose! Y Y' y y' low using H
  have K := Remark.sum_le cools o.finiteHeat (probeDirections_forms (U := U) ▸ pos) v p (filter_subset ..) y y' low
  simp only [add_sub_cancel_right, sum_filter_ne_zero, funext (o.disc_eq v), funext (m.disc_pow ι v), Mixture.eval_const_mul] at K
  rw [o.sum_eq (g := r) (by simp [f])] at K
  have i := o.instability_mix_le (R + .dirac v)
  simp only [Member.var_pow, ← mul_sum, Mixture.eval_const_mul] at i
  linarith [mul_le_mul_of_nonneg_left i (show 0 ≤ 2 * (1 + a) by positivity)]

theorem Stage.Cover.IsWeaklyRegularCover.sum_slack_le {W : Stage c U} {E : W.Cover} {S q} (h : E.IsWeaklyRegularCover S q) (sw : c.C.HasSwaps) (pos : R.Positive (forms U)) (p : 1 ≤ a)
    {K : ℝ} (k : (R + .dirac v).eval (fun x => 1 + q x ^ 2) ≤ K) {r : W.J → ℝ} (s : ∀ j, Piece.HasDegreeGap ι R v a { W j with form := E.chern j } (r j)) :
    W.sum r ≤ Nat.card ι * (3 * K ^ 2) := by
  classical
  let f := Function.extend E.index (fun j => max (r j) 0) 0
  have e j : f (E.index j) = max (r j) 0 := E.index.injective.extend_apply ..
  have z (t) (n : t ∉ Set.range E.index) : f t = 0 := Function.extend_apply' _ _ _ n
  have A : W.sum r ≤ ∑ m, E.weight m * ∑ t, f ⟨m, t⟩ := by
    simp only [mul_sum]
    rw [← Fintype.sum_sigma fun t => E.weight t.1 * f t,
      ← Fintype.sum_of_injective E.index E.index.injective _ _ (fun t n => by simp [z t n]) fun _ => rfl]
    exact sum_le_sum fun j _ => e j ▸ (mul_le_mul_of_nonneg_left (le_max_left ..) (W.nonneg j)).trans (mul_le_mul_of_nonneg_right (E.weight_le j) (le_max_right ..))
  have B m := (h.fair m).sum_slack_le (ι := ι) (v := v) (r := (f ⟨m, ·⟩)) sw pos (one_pos.trans_le p) fun t n => by
    obtain ⟨j, i⟩ := not_imp_comm.1 (z _) n
    have := s j
    rw [E.piece_eq j, Cover.chern, i] at this
    simp only [← i, e] at n ⊢
    rwa [max_eq_left (by grind)]
  have C := sum_le_sum (s := univ) fun m _ => mul_le_mul_of_nonneg_left (B m) (E.nonneg m)
  set Q := R + .dirac v
  have t₀ : 0 ≤ Q.eval fun _ => 1 := Q.eval_nonneg (by simp)
  have t₁ : 0 ≤ Q.eval (q · ^ 2) := Q.eval_nonneg fun _ => sq_nonneg _
  have V : ∑ m, E.weight m * Q.eval (fun x => ∑ t, (E.member m).var x t) ≤ Q.eval (q · ^ 2) := by
    simp only [← Mixture.eval_const_mul, ← Mixture.eval_fun_sum]; exact Q.eval_mono h.var
  have D : ∑ m, E.weight m * R.eval ((E.member m).disc v) ≤ q v * R.eval q := by
    simp only [← Mixture.eval_const_mul, ← Mixture.eval_fun_sum]; exact R.eval_mono (h.disc v)
  have D' : ∑ m, E.weight m * (E.member m).disc v v ≤ _ := h.disc v v
  have bound : 2 * (q v * R.eval q) + q v * q v ≤ K ^ 2 := by
    have l := (Q.eval_mono fun x => show q x ≤ 1 + q x ^ 2 by nlinarith).trans k
    have u := (Q.eval_mono fun x => show -q x ≤ 1 + q x ^ 2 by nlinarith).trans k
    simp only [Q, Mixture.eval_add, Mixture.eval_dirac, Mixture.eval_fun_neg] at l u
    nlinarith [sq_nonneg (R.eval q), mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u)]
  rw [Mixture.eval_fun_add] at k
  have bound' : Q.eval (fun _ => 1) * Q.eval (q · ^ 2) ≤ K ^ 2 := by nlinarith
  simp only [mul_left_comm (E.weight _), mul_add (E.weight _), sum_add_distrib, ← mul_sum] at C
  refine A.trans (le_of_mul_le_mul_left (C.trans ?_) (by positivity))
  rw [mul_left_comm (2 * a)]
  gcongr
  grw [V, D, D', mul_assoc _ (Q.eval _), bound']
  nlinarith [sq_nonneg K]

theorem Stage.Cover.IsWeaklyRegularCover.smooths_le {W : Stage c U} {E : W.Cover} {S q} (h : E.IsWeaklyRegularCover S q) (sw : c.C.HasSwaps) (pos : R.Positive (forms U)) (p : 1 ≤ a)
    {K : ℝ} (k : (R + .dirac v).eval (fun x => 1 + q x ^ 2) ≤ K) (size : W.size ≤ 2) {X X' Y : W.J → L.Sub ι} (f : ∀ j, (W j).Fin (X j))
    (f' : ∀ j, (W j).Fin (X' j)) (s : ∀ j, (W j).IsSmoothing₂ (R + .dirac v) (Y j) a (X' j)) :
    W.mix (R + .dirac v) Y + a * W.dist Y X' ≤ 3 * (W.mix R X + W.ht v X') + 9 / 2 * a * W.dist X X' + Nat.card ι * (2 + 4 * K + 3 * K ^ 2) := by
  let ω j x := Nat.card ι * (W j).size * |(W j).form x - E.chern j x|
  have near j {A : L.Sub ι} (m : (W j).Fin A) x : |(W j).ht x A - Piece.ht { W j with form := E.chern j } x A| ≤ ω j x := by
    rw [show _ - _ = (W j).rk A * ((W j).form x - E.chern j x) by simp only [Piece.ht, Piece.rk, Piece.bot]; ring, abs_mul, abs_of_nonneg m.rk_nonneg]
    exact mul_le_mul_of_nonneg_right m.rk_le (abs_nonneg _)
  have A := h.sum_slack_le (ι := ι) (r := fun j => (W j).mix (R + .dirac v) (Y j) + a * dist (Y j) (X' j) - 4 * (R + .dirac v).eval (ω j) -
      Nat.card ι * (W j).size - 3 * ((W j).mix R (X j) + (W j).ht v (X' j)) - 9 / 2 * a * dist (X j) (X' j)) sw pos p k fun j =>
    ⟨X j, X' j, ⟨⟨(f j).sh, (f j).bot_le, (f j).le_top⟩, (f j).fin⟩, ⟨⟨(f' j).sh, (f' j).bot_le, (f' j).le_top⟩, (f' j).fin⟩, fun A m => by
      have m : (W j).Fin A := ⟨⟨m.sh, m.bot_le, m.le_top⟩, m.fin⟩
      have h₁ := (R + .dirac v).eval_mono fun x => (abs_sub_le_iff.1 (near j m x)).1
      have h₂ := R.eval_mono fun x => (abs_sub_le_iff.1 (near j (f j) x)).2
      have h₃ := (abs_sub_le_iff.1 (near j (f' j) v)).2
      have h₄ := (s j).le m
      simp only [Piece.mix, Piece.size, Mixture.eval_fun_sub, Mixture.eval_add, Mixture.eval_dirac] at h₁ h₂ h₄ ⊢; linarith⟩
  simp only [W.sum_add, W.sum_sub, W.sum_const_mul, ← W.mix_eq] at A
  have B : W.sum (fun j => (R + .dirac v).eval (ω j)) ≤ Nat.card ι * K := by
    grw [← k]
    simp only [Stage.sum, ← Mixture.eval_const_mul, ← Mixture.eval_fun_sum]
    refine Mixture.eval_mono _ fun x => (W.sum_le (g := fun j => Nat.card ι * (1 / 2 * ((W j).size + (W j).size * ((W j).form x - E.chern j x) ^ 2)))
      fun j => ?_).trans ?_
    · simp only [ω, mul_assoc]; gcongr _ * ?_
      nlinarith [mul_nonneg (W j).size_nonneg (sq_nonneg (|(W j).form x - E.chern j x| - 1)), congrArg ((W j).size * ·) (sq_abs ((W j).form x - E.chern j x))]
    · rw [W.sum_const_mul, W.sum_const_mul, W.sum_add, ← Stage.size]; gcongr; linarith [h.centre x, sq_nonneg (q x)]
  rw [← Stage.dist, ← Stage.dist, ← Stage.size, ← Stage.ht] at A
  linarith [mul_le_mul_of_nonneg_left size (Nat.card ι).cast_nonneg]

theorem Stages.IsWeaklyFlat.combine {W : Stages c U I} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] (h : W.IsWeaklyFlat 𝒰) (neutral : W.Neutral 𝒰) (sw : c.C.HasSwaps)
    {X X' : W.Family ι} {P : Mixture U} {C C' : ℝ} (f : W.Fin X) (f' : W.Fin X') (d : Tendsto (fun n => (W n).dist (X n) (X' n)) 𝒰 (𝓝 0))
    (b : ∀ᶠ n in 𝒰, (W n).mix P (X n) ≤ C) (b' : ∀ᶠ n in 𝒰, (W n).ht v (X' n) ≤ C') :
    ∃ (Y : W.Family ι) (K : ℝ), W.Fin Y ∧ Tendsto (fun n => (W n).dist (Y n) (X n)) 𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝒰, (W n).mix P (Y n) ≤ K ∧ (W n).ht v (Y n) ≤ K := by
  obtain ⟨Q, pos⟩ := Mixture.exists_positive U
  obtain ⟨q, def'⟩ := Form.exists_posDef U
  have small n : ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧ δ * (W n).mix Q (X n) ≤ 1 := (eventually_mem_nhdsWithin (s := Set.Ioi 0) (a := 0)).and (nhdsWithin_le_nhds <|
    (eventually_le_nhds one_pos).and (((NNReal.continuous_coe.tendsto 0).mul_const _).eventually_le_const (by simp))) |>.exists
  choose δ p l tiny using small
  obtain ⟨a, large, slow⟩ := exists_slow (l := (𝒰 : Filter I)) fun k => (d.const_mul (k + 1 : ℝ)).eventually_le_const (u := 1) (by simp)
  have positive n := (pos.smul (p n)).add_left P
  choose Y on smooths using fun n j => Piece.exists_smooths (P := W n j) (b := a n + 1) ((positive n).add_right (.dirac v)) (by positivity) (W.subset n j)
    W.countable (W.on_lo n j) (W.on_hi n j) (f'.on n j)
  have y : W.Fin Y := .of (fun n j => (smooths n j).fin) on
  obtain ⟨K, bound⟩ : ∃ K, ∀ᶠ n in 𝒰, (W n).mix P (Y n) ≤ K ∧ (W n).ht v (Y n) ≤ K ∧ (a n + 1) * (W n).dist (Y n) (X' n) ≤ K := by
    let K := (P + Q + .dirac v).eval fun x => 1 + q x ^ 2
    use 3 * (C + 1 + C') + 5 + Nat.card ι * (2 + 4 * K + 3 * K ^ 2) + Nat.card ι * (P.eval q + Q.eval q + q v)
    filter_upwards [b, b', slow, h.cover q def', h.size.eventually_le_const one_lt_two, neutral.defect q def'] with n b b' slow ⟨E, fair⟩ size defect
    have l : (δ n : ℝ) ≤ 1 := l n
    have A := fair.smooths_le (K := K) sw (positive n) (by simp) (by simpa [K] using mul_le_of_le_one_left (Q.eval_nonneg (f := (1 + q · ^ 2)) fun _ => by positivity) l) size
      (f.piece n) (f'.piece n) (smooths n)
    have low x : -(Nat.card ι * q x) ≤ (W n).ht x (Y n) := by grw [← y.le_ht n x, defect x]
    have nonneg x : 0 ≤ Nat.card ι * q x := mul_nonneg (by simp) (def'.nonneg x)
    have h₁ := P.eval_mono low; have h₂ := Q.eval_mono low; have h₃ := P.eval_nonneg nonneg; have h₄ := Q.eval_nonneg nonneg
    have t := tiny n
    simp only [Stage.mix, Mixture.eval_fun_neg, Mixture.eval_const_mul, Mixture.eval_add, Mixture.eval_smul, Mixture.eval_dirac] at A h₁ h₂ h₃ h₄ t b ⊢
    have := mul_le_mul_of_nonneg_left h₂ (δ n).coe_nonneg
    have := mul_le_of_le_one_left h₄ l
    have := mul_nonneg (show (0 : ℝ) ≤ a n + 1 by positivity) ((W n).dist_nonneg (Y n) (X' n))
    refine ⟨?_, ?_, ?_⟩ <;> linarith [slow _ le_rfl, low v, nonneg v]
  refine ⟨Y, K, y, squeeze_zero' (.of_forall fun n => Stage.dist_nonneg ..) (g := fun n => K / (a n + 1) + (W n).dist (X n) (X' n)) (bound.mono fun n k => ?_) ?_,
    bound.mono fun _ k => ⟨k.1, k.2.1⟩⟩
  · grw [(W n).dist_triangle _ (X' n), (W n).dist_comm (X' n), (le_div_iff₀' (by positivity)).2 k.2.2]
  · simpa using ((tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp large)).const_div_atTop K).add d

end GaussianFoundations.Points.Construction.Flat
