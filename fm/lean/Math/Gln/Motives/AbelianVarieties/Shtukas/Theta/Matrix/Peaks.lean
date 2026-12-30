import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.SmallMatrices
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.LargeDeterminant
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Theta.Mx
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Finset
open Real (exp exp_pos exp_add)

namespace Peak
open Polynomial
variable {A : Type} {G : Germs A} {g : Grid} {v : AlgebraicPrime}

theorem sum_tay (e : Qbar →+* ℂ) {D : ℕ} (P : Fin G.D → ℂ[X]) (h : ∀ i, (P i).natDegree < num g.κ D) (a b o) :
    ∑ i, e (tay G g.κ g.η a b D o i) * (P i.1).coeff i.2 = (G.taylor e P a).coeff (b * num g.η D + o) := by
  rw [Fintype.sum_prod_type, Germs.taylor, map_sum]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [as_sum_range' _ _ (h i), ← coeToPowerSeries.ringHom_apply, map_sum, sum_mul, map_sum, sum_range]
  refine sum_congr rfl fun m _ => ?_
  simp only [tay, Matrix.of_apply, ← PowerSeries.coeff_map, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, PowerSeries.map_X,
    coeToPowerSeries.ringHom_apply, coe_C, coe_X, mul_assoc, PowerSeries.coeff_C_mul]
  exact mul_comm _ _

theorem exists_matrix [Finite A] {d : A → A → ℝ} {C c ε r Δ : ℝ} (t : ℝ) (ok : g.HasPositiveParameters) (hC : 1 ≤ C) (hc : 1 ≤ c) (h : G.Peaks v d C c)
    (hε : 0 < ε) (le : 2 * C * ε ≤ g.κ) (far : Δ + c * (g.m * g.η) < ε * r / c) :
    ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧ ∀ᶠ D : ℕ in atTop, ∃ (centre : Fin G.D → A)
      (T : Matrix (Fin G.D × Fin (num g.κ D)) (Fin G.D × Fin (num (g.κ - 2 * C * ε) D)) Qbar)
      (m : Fin (Fintype.card (Fin G.D × Fin (num (g.κ - 2 * C * ε) D)) + 1))
      (l : Matrix (Fin m) (Fin G.D × Fin (num g.κ D)) Qbar) (s : Matrix (Fin G.D × Fin (num (g.κ - 2 * C * ε) D)) (Fin m) Qbar),
      l * T * s = 1 ∧ (∀ i j, T i j ∈ K ∧ v.abs (T i j) ≤ 2 * exp ((D : ℝ) ^ 2 * 0)) ∧
      (∀ i j, l i j ∈ K ∧ v.abs (l i j) ≤ 1 * exp ((D : ℝ) ^ 2 * (t + 5 * (c * g.κ)))) ∧
      (∀ i j, s i j ∈ K ∧ v.abs (s i j) ≤ 1 * exp ((D : ℝ) ^ 2 * 0)) ∧
      (∀ a (b : Fin g.m) o z, r < d a (centre z.1) → v.abs ((tay G g.κ g.η a b D * T) o z) ≤ exp ((D : ℝ) ^ 2 * -Δ)) ∧
      (Fintype.card (Fin G.D × Fin (num (g.κ - 2 * C * ε) D)) - m) * (t * (D : ℝ) ^ 2) ≤
        8 * Fintype.card (Fin G.D × Fin (num (g.κ - 2 * C * ε) D)) * (c * g.κ * (D : ℝ) ^ 2) + 1 := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨κ0, η0⟩ := ok
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos
  let K := IntermediateField.adjoin ℚ {i}
  have dense := dense_of_sq (e.comp (algebraMap K Qbar)) (i := ⟨i, IntermediateField.mem_adjoin_simple_self ℚ i⟩)
    (Subtype.ext hi)
  refine ⟨K, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i), ?_⟩
  clear_value K
  have cκ : 0 < c * g.κ := by positivity
  have top : Tendsto (num ε) atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_sq.const_mul_atTop hε)
  filter_upwards [top.eventually h, (polys G.D g.κ).card_le_exp cκ, (polys G.D (g.κ - 2 * C * ε)).card_le_exp cκ,
    (((tendsto_num hε.le).mul_const r).div_const c).eventually_const_lt far, tendsto_sq.eventually_gt_atTop 0]
    with D ⟨Θ, centre, hΘ, ⟨_, det⟩, decay⟩ hp hn far pos
  rw [mul_comm _ (c * g.κ)] at hp hn
  have hj := num_le hε.le D
  have Cj : C * num ε D ≤ 2 * C * ε * (D : ℝ) ^ 2 := by nlinarith [(num ε D).cast_nonneg (α := ℝ)]
  obtain ⟨w, U, deg, hw, hU, hd⟩ := exists_columns (k := num g.κ D) (k' := num (g.κ - 2 * C * ε) D) Θ
    (x := c * num ε D) (E := c * g.κ * (D : ℝ) ^ 2)
    (by rw [mul_assoc]; gcongr; exact hj.trans (by gcongr; nlinarith))
    ((num_le κ0.le D).trans (by gcongr; nlinarith))
    (fun z i => Nat.le_floor (by push_cast; linarith [num_le (sub_nonneg.2 le) D, (hΘ z i).1])) det
  set T := Matrix.of fun (i : Fin G.D × Fin (num g.κ D)) (z : Fin G.D × Fin (num (g.κ - 2 * C * ε) D)) =>
    (w z.2 * Θ z.1 i.1).coeff i.2
  have hT (i z) : ‖T i z‖ ≤ 1 := by
    simpa [← Polynomial.coe_mul, T] using
      hw (Θ z.1 i.1) (fun _ => 0) monotone_const (by simpa using (hΘ z.1 i.1).2) z.2 i.2
  have near (a) (b : Fin g.m) (o z) (h : r < d a (centre z.1)) :
      ‖((tay G g.κ g.η a b D).map e * T) o z‖ < exp ((D : ℝ) ^ 2 * -Δ) := by
    have : G.taylor e (fun i => w z.2 * Θ z.1 i) a = w z.2 * G.taylor e (Θ z.1) a := by
      simp [Germs.taylor, mul_sum, mul_assoc]
    refine (congrArg norm (sum_tay e _ (deg z.2 z.1) a b o)).trans_lt ?_
    rw [this]
    refine (hw _ (fun m => c * m - num ε D * r / c) (fun _ _ _ => by dsimp only; gcongr)
      (fun m => (decay z.1 a m).trans (by rw [mul_add, add_sub_assoc]; gcongr)) _ _).trans_lt (Real.exp_lt_exp.2 ?_)
    have : ((b * num g.η D + o : ℕ) : ℝ) ≤ g.m * (g.η * (D : ℝ) ^ 2) :=
      le_trans (by norm_cast; nlinarith [o.2, b.2]) (mul_le_mul_of_nonneg_left (num_le η0.le D) g.m.cast_nonneg)
    rw [div_mul_eq_mul_div, div_right_comm, lt_div_iff₀ pos] at far
    linarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans hc)]
  have hV : ∀ᶠ N : Matrix _ _ ℂ in 𝓝 T, (∀ i z, ‖N i z‖ ≤ 2) ∧ ∀ a (b : Fin g.m) o z, r < d a (centre z.1) →
      ‖((tay G g.κ g.η a b D).map e * N) o z‖ ≤ exp ((D : ℝ) ^ 2 * -Δ) := by
    simp only [eventually_and, eventually_all]
    exact ⟨fun i z => ((continuous_id.matrix_elem i z).norm.tendsto T).eventually_le_const ((hT i z).trans_lt one_lt_two),
      fun a b o z h => (((continuous_const.matrix_mul continuous_id).matrix_elem o z).norm.tendsto T).eventually_le_const
        (near a b o z h)⟩
  obtain ⟨T', m, l, σ, ⟨small, near⟩, inv, hl, count⟩ :=
    exists_approx dense (t * (D : ℝ) ^ 2) (by positivity) hn hp hT hU hd hV
  refine ⟨centre, T'.map (algebraMap K Qbar), m, l.map (algebraMap K Qbar), Matrix.submatrix 1 id σ, ?_,
    fun i j => ⟨(T' i j).2, by simpa [he] using small i j⟩,
    fun i j => ⟨(l i j).2, (he _).trans_le ((hl i j).trans_eq (by ring_nf))⟩, fun i j => ?_, fun a b o z h => ?_, count⟩
  · rw [← Matrix.map_mul, ← Matrix.map_one (algebraMap K Qbar) (map_zero _) (map_one _) (n := Fin m), ← inv]
    exact Matrix.mul_submatrix_one (.refl _) σ _
  · by_cases h : i = σ j <;> simp [h, Matrix.one_apply]
  · rw [he, RingHom.map_matrix_mul]
    exact near a b o z h

end Peak

abbrev Peak.part (X : Space) (p : ∀ D, X.ix D → Prop) [∀ D, DecidablePred (p D)] : Space :=
  ⟨fun D => {i // p D i}, X.fits.imp fun _ h D => le_trans (Nat.cast_le.2 (Fintype.card_subtype_le _)) (h D)⟩

theorem MatrixConditionReduction.peaks {W : HeightedPlaceSystem} {A Ω : Type} [Fintype A] [Finite Ω] [Nonempty Ω] {ω Δ 𝒰}
    (S : MatrixConditionReduction (W.L Ω) (share W ω Δ) 𝒰 (W.pri ω) Δ) {g : Grid} {d} {C c ε r q : ℝ} {G : Germs A}
    (P : A → ℕ → W.L Ω) (Q : A → W.L Ω) (ok : g.HasPositiveParameters) (hC : 1 ≤ C) (hc : 1 ≤ c) (h : G.Peaks (W.pri ω) d C c) (hε : 0 < ε)
    (le : 2 * C * ε ≤ g.κ) (far : Δ + c * (g.m * g.η) < ε * r / c) (hq : ∀ a, q ≤ GaussianFoundations.rk (Q a)) (q1 : q ≤ 1)
    (hQ : ∀ a a' j, d a a' ≤ r → Q a' ≤ P a j) :
    G.D * (g.κ * (q - 100 * √(c * g.κ / Δ)) - 2 * C * ε) ≤ S.loc G g fun a j => .var (P a j) := by
  classical
  have Δ0 := S.pos
  have κ0 := ok.1
  have η0 := ok.2
  have x0 : 0 < √(c * g.κ / Δ) := by positivity
  have hx : c * g.κ = √(c * g.κ / Δ) ^ 2 * Δ := by rw [Real.sq_sqrt (by positivity)]; field_simp
  generalize √(c * g.κ / Δ) = x at x0 hx ⊢
  have Cε : 0 < 2 * C * ε := by positivity
  rcases le_total 1 x with x1 | x1
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos G.D.cast_nonneg (by nlinarith)) (S.nonneg _ _)
  obtain ⟨K, _, h⟩ := Peak.exists_matrix (x * Δ) ok hC hc h hε le far
  have : Nonempty (Fin G.D → A) := h.exists.elim fun _ h => h.nonempty
  simp only [Filter.skolem] at h
  obtain ⟨centre, T, m, l, s, h⟩ := h
  simp only [eventually_and] at h
  obtain ⟨inv, hT, hl, hs, decay, count⟩ := h
  let X := polys G.D (g.κ - 2 * C * ε)
  let X₀ : Space := ⟨fun D => Fin (m D), X.fits.imp fun _ h D => le_trans (Nat.cast_le.2
    ((Fintype.card_fin _).trans_le (m D).is_le)) (h D)⟩
  let Y (a : A) := Peak.part X fun D z => centre D z.1 = a
  let C' (a : A) : Cond X := ⟨Y a, fun _ => Matrix.submatrix 1 Subtype.val id, 0⟩
  have sT : Small (X := X) (Y := polys G.D g.κ) (W.pri ω) 0 T := .of_le K 2 hT
  have sN (b) := Small.mul_zero (conds_small G ok (W.pri ω) b) sT
  let M (b : A × Fin g.m) (a : A) : Mat (Y a) (jets g.η) := fun D =>
    .of fun o z => if d b.1 a ≤ r then (tay G g.κ g.η b.1 b.2 D * T D) o z.1 else 0
  have sum (b D o z) : (∑ a, M b a D * (C' a).mat D) o z =
      if d b.1 (centre D z.1) ≤ r then (tay G g.κ g.η b.1 b.2 D * T D) o z else 0 := by
    have (y : X.ix D) (a) (h : centre D y.1 = a) : M b a D o ⟨y, h⟩ * (C' a).mat D ⟨y, h⟩ z = if y = z then
        if d b.1 (centre D z.1) ≤ r then (tay G g.κ g.η b.1 b.2 D * T D) o z else 0 else 0 := by
      subst h
      by_cases e : y = z <;> simp [M, C', e, Matrix.one_apply]
    rw [Matrix.sum_apply]
    exact (sum_congr rfl fun a _ => sum_congr rfl fun y _ => this y.1 a y.2).trans
      ((Fintype.sum_fiberwise (fun y : X.ix D => centre D y.1) fun y => if y = z then _ else 0).trans (Fintype.sum_ite_eq' z _))
  have main := S.transfer (X₀ := X₀) (C := conds G g (W.pri ω)) (C' := C') (P := fun b => P b.1 b.2) (P' := Q) T M l s
    (conds_small G ok _) (fun a => ⟨rfl, .of_bits fun D i j => by by_cases e : i.1 = j <;> simp [C', e, Matrix.one_apply]⟩) sT
    (fun b a => (sN b).of_entries (.of_forall fun D o z => (ite_eq_or_eq _ _ _).symm.imp_right fun e => ⟨o, z.1, e⟩))
    (fun b a => (em _).imp (hQ b.1 a b.2) fun h => funext fun D => Matrix.ext fun _ _ => ite_eq_right h)
    (fun b => ⟨(sN b).field.imp fun _ k => ⟨k.1, k.2.mono fun D k o z => by
      rw [Matrix.sub_apply, sum]
      split_ifs
      exacts [sub_mem (k o z) (k o z), sub_mem (k o z) (zero_mem _)]⟩, fun δ δ0 => decay.mono fun D k o z => by
      rw [Matrix.sub_apply, sum]
      split_ifs with h
      · simpa using (exp_pos _).le
      · rw [sub_zero]
        refine (k b.1 b.2 o z (not_le.1 h)).trans ?_
        have : 0 ≤ g.m * g.η * G.b (W.pri ω) := mul_nonneg (by positivity) (G.nonneg _)
        gcongr
        dsimp only
        linarith⟩)
    (by positivity) (.of_le K 1 hl) (.of_le K 1 hs) inv
  have dim : X.dim 𝒰 = G.D * (g.κ - 2 * C * ε) := dim_polys S.le_atTop _ (sub_nonneg.2 le)
  have dims : ∑ a, (Y a).dim 𝒰 = X.dim 𝒰 := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun a _ => (Y a).tendsto_dim 𝒰) ((X.tendsto_dim 𝒰).congr fun D => ?_)
    rw [← sum_div, ← Nat.cast_sum, ← Fintype.card_sigma,
      Fintype.card_congr (Equiv.sigmaFiberEquiv fun z : X.ix D => centre D z.1)]
  have gr := (W.red ω Δ).grade Ω
  have many : X.dim 𝒰 ≤ S.sol C' (fun a => .var (Q a)) + X.dim 𝒰 * (1 - q) := by
    refine (S.top C').ge.trans ((S.lip C' _ fun a => .var (Q a)).trans ?_)
    rw [← dims, sum_mul]
    refine add_le_add le_rfl (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (Space.dim_nonneg _ _))
    have : GaussianFoundations.rk (⊤ : (W.R ω Δ).L Ω) = 1 := (W.R ω Δ).total_eq Ω
    simp only [share, Formula.eval, ← System.Hom.coe_subFlagMap₂, GaussianFoundations.Flag.Map.top, top_inf_eq, this, gr.rk_eq]
    linarith [hq a]
  have most : (X.dim 𝒰 - X₀.dim 𝒰) * (x * Δ) ≤ 8 * X.dim 𝒰 * (c * g.κ) + 0 ^ 2 := by
    refine le_of_tendsto_of_tendsto (((X.tendsto_dim 𝒰).sub (X₀.tendsto_dim 𝒰)).mul_const _)
      ((((X.tendsto_dim 𝒰).const_mul 8).mul_const _).add ((tendsto_sq.inv_tendsto_atTop.mono_left S.le_atTop).pow 2)) (S.le_atTop ?_)
    filter_upwards [count, tendsto_sq.eventually_gt_atTop 0] with D h pos
    simp only [Pi.inv_apply, X₀, X, Fintype.card_fin]
    generalize (D : ℝ) ^ 2 = k at h pos
    convert div_le_div_of_nonneg_right h (sq_nonneg k) using 1 <;> field_simp
  have X0 := X.dim_nonneg 𝒰
  have sub : X₀.dim 𝒰 ≤ X.dim 𝒰 := le_of_tendsto_of_tendsto' (X₀.tendsto_dim 𝒰) (X.tendsto_dim 𝒰) fun D => by
    gcongr; exact (Fintype.card_fin _).trans_le (m D).is_le
  rw [hx] at most main
  rw [show (x * Δ + 5 * (x ^ 2 * Δ)) / Δ = x + 5 * x ^ 2 by field_simp] at main
  have a1 : X.dim 𝒰 - X₀.dim 𝒰 ≤ 8 * x * X.dim 𝒰 := le_of_mul_le_mul_right (by linarith) (mul_pos x0 Δ0)
  have a2 : (x + 5 * x ^ 2) * X₀.dim 𝒰 ≤ 6 * x * X.dim 𝒰 :=
    mul_le_mul (by nlinarith only [x0, x1]) sub (X₀.dim_nonneg 𝒰) (by positivity)
  have a3 : G.D * (g.κ * (q - 100 * x) - 2 * C * ε) ≤ X.dim 𝒰 * (q - 14 * x) := by
    rw [dim, mul_assoc (G.D : ℝ)]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [κ0, x0, Cε, q1]) G.D.cast_nonneg
  unfold MatrixConditionReduction.loc
  linarith only [main, many, a1, a2, a3]

end ShtukaTheory.Theta.Mx
