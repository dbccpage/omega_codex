import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.LinearForms.SmallAtCrossing
import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.FrobeniusWeightBound
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Forms
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Fibre
open scoped ENNReal
open scoped Matrix

theorem adjoint_poly {R : Type*} [Ring R] [Algebra ℤ R] {x y : R} {q d : ℕ} {Q : Polynomial ℤ} (h : x * y = (q : R) ^ 2)
    (z : Polynomial.aeval x Q = 0) (deg : Q.natDegree = d) :
    ∑ j ∈ Finset.range d, (-((q : ℤ) ^ 2 * Q.coeff (j + 1))) • x ^ j = Q.coeff 0 • y := by
  have := congrArg (· * y) z
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, deg, eq_intCast, Finset.sum_mul, zero_mul] at this
  rw [Finset.sum_range_succ'] at this
  simp only [neg_smul, Finset.sum_neg_distrib]
  refine neg_eq_of_add_eq_zero_right (Eq.trans ?_ this)
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ x, mul_assoc, mul_assoc, h, mul_comm ((q : ℤ) ^ 2), zsmul_eq_mul,
      ← ((Nat.cast_commute q (x ^ j)).pow_left 2).eq]
    simp [mul_assoc]
  · simp

variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)

theorem size_coeff {d k : ℕ} {A : I → Matrix (Fin d) (Fin d) ℝ} {a : ℝ} (h : ∀ k l, I.SizeLE (A · k l) a) (le : k ≤ d) :
    I.SizeLE (fun i => (A i).charpoly.coeff k) ((d - k) * a) := by
  have e (i) := (A i).charpoly_coeff_eq_sum_minors (d - k) (by simp)
  simp only [Fintype.card_fin, Nat.sub_sub_self le, Matrix.det_apply'] at e
  simp only [e]
  refine .const_mul (.sum fun s hs => .sum fun σ _ => .const_mul (.mono (.prod fun j _ => h _ _) ?_) _) _
  simp [(Finset.mem_powersetCard.1 hs).2, le]

theorem π_pow {γ : S.X.G} (h : γ ∈ S.F.H) (j : ℕ) : S.F.π (γ ^ j) = S.F.π γ ^ j := by
  induction j with
  | zero => simp [S.π_one]
  | succ j ih => rw [pow_succ, pow_succ, S.F.map_mul _ (pow_mem h j) _ h, ih]

theorem weight (I : Index) (m : Motive) : Speed.HasWeight (fun _ : I => m.V) m.tr (fun _ => m.d) 2 where
  small := m.small I
  adjoint := .of_forall fun _ x y => by rw [← m.tr_d, m.d_mul, m.d_d, (m.small I).comm]
  frob := m.traces.imp fun C h => .of_forall fun _ v a b c d => ⟨m.frob v a c d, by simpa using h v a b c d⟩

variable [StateTheory] [HeightAverageLaws] [ElementFunctorNoiseTheory] [Chebotarev] [W.HasShtukas] [S.HasAverages]

theorem covector_adjoint {q : I → ℕ} {a : ℝ} {δ : I → ℝ} (good : Shtuka.Good (fun _ => m.V) q)
    (sz : I.HasSize (fun i => q i) a) (hδ : ∀ i, 0 < δ i) :
    Shtuka.HoldsAtPlacesOverPrimeSequence W (fun _ => m.V) q fun ω => Covector m (W.fibre I ω δ) δ (fun i => m.d (m.V.ρ (W.frob (ω i)))) a := by
  filter_upwards [Speed.frob_bdd (weight I m) hδ (Shtuka.lowLattice_β W ℤ_[2] δ) good sz.sizeLE (Shtuka.standard_self hδ),
    (Shtuka.facts_β (W := W) (m.small I) hδ).tfae good (Shtuka.standard_self hδ)] with ω h t o
  exact Shtuka.covec_Z.2 (((t _ a).out 1 4).1 (by simpa using (h o).2))

theorem adjoint (hZ : TwoAdicPartInSpreadFlag S) : S.Adjoint := by
  intro δ τ hδ hτ
  have := bounds S
  have h0 : (0 : ℝ) ≤ τ := by positivity
  have h1 : (τ : ℝ) ≤ 3 * S.top := mod_cast hτ
  have a0 : (0 : ℝ) < S.a := by linarith
  have n := (Shtuka.standard_self hδ).sizeLE
  have form (σ : ℝ) (a : 0 ≤ σ) (b : σ + S.a ≤ 100 * S.top) := form_window S (fun ω => m.d (m.V.ρ (W.frob ω))) S.size_x a0 hδ
    (depth_nonneg S hδ) ((depth_le S hδ n).mono fun _ h => h.1) a b fun q g sz => covector_adjoint g sz hδ
  have kills := (eventually_all_finset (Finset.range S.F.d)).2 fun j hj => kills_P S j hZ S.size_x le_rfl hδ hδ n hτ <| by
    have : (j : ℝ) * S.a ≤ S.F.d * S.a := by gcongr; exact (Finset.mem_range.1 hj).le
    linarith
  filter_upwards [nearly_usual S (S.size_x.tendsto_atTop a0), form (τ + S.a) (by linarith) (by linarith),
    form (τ + S.a - 3) (by linarith) (by linarith), kills] with ω us f f' k o
  intro φ g
  rw [show τ + 3 + 2 * (S.a : ℝ) = τ + 3 + S.a + S.a by ring]
  refine ⟨((state_avg S (fit_one_one S hδ) φ τ).mor_iff (S.state_β _ _)).2 fun y hy => ?_,
    ((S.state_Lo hδ φ τ).mor_iff (S.state_β _ _)).2 fun y hy => kills_Lo S _ (f' o) hδ hy h0 a0.le (by linarith)⟩
  obtain ⟨Q, hQ⟩ := us.poly o
  have sz := size_window S.size_x us.window
  let c (j : ℕ) (i : I) : ℤ := -((W.char (ω i) : ℤ) ^ 2 * (Q i).coeff (j + 1))
  have hc (j) (hj : j ∈ Finset.range S.F.d) : I.SizeLE (fun i => c j i) (S.a + S.F.d * S.a - j * S.a) := by
    have := size_coeff (A := fun i => (W.char (ω i) : ℝ) • S.F.π (S.X.g (ω i))) (k := j + 1)
      (fun k l => sz.sizeLE.mul_negligible (size_π S _ k l)) (Finset.mem_range.1 hj)
    exact (((sz.sizeLE.pow 2).mul this).neg.congr (hQ.mono fun i h => by simp [c, h.1])).mono (by push_cast; linarith)
  have deg : ∀ᶠ i in I.𝒰, (Q i).natDegree = S.F.d := hQ.mono fun i h => by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℝ) Int.cast_injective, ← h.1]; simp
  have sum := Kills.sum (Finset.range S.F.d) (fun j hj => k j hj o y hy) hc h0 (fun _ => by positivity) (by linarith)
  rw [← add_assoc, ev_congr (z' := fun i => (Q i).coeff 0 • (2 * (S.M i : ℤ) ^ 2) • m.d (m.V.ρ (W.frob (ω i))))] at sum
  swap
  · filter_upwards [hQ, deg, o, us.window, (sz.tendsto_atTop a0).eventually_ge_atTop S.X.q₀] with i h deg o w big
    have p := (Galois.mem_window.1 w).1
    have nS : W.char (ω i) ∉ m.V.S := fun k => (S.X.lt _ (S.F.ramified ▸ k)).not_ge (mod_cast big)
    have e := m.frob (W.pri (ω i)) (by simpa using p) (by simpa using nS) ((m.V.place_mem p nS).2 o.2)
    rw [m.V.place_eq p nS o.2, show (W.pri (ω i)).p = W.char (ω i) by simp] at e
    rw [smul_comm, ← adjoint_poly e h.2 deg, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_comm, m.V.map_pow (g := W.frob (ω i)) o.2]
  refine (digits_P S hδ h0 (by linarith) hy).kills (c := fun i => (Q i).coeff 0) (e := S.F.d * S.a) (b := S.a)
    (z := fun i => m.d (m.V.ρ (W.frob (ω i)))) (w := fun i l => W.char (ω i) * S.flat (S.F.π (S.X.g (ω i))) l)
    ((sz.pow S.F.d).congr (hQ.mono fun i h => ?_)) (fun l => sz.sizeLE.mul_negligible (size_π S _ _ _))
    ((f o).mem S hδ (hZ.mem S hδ hτ hy)) (fun l => ?_) sum h0 a0.le (by linarith) (by linarith)
  · have e := congrArg abs ((W.char (ω i) : ℝ) • S.F.π (S.X.g (ω i))).det_eq_sign_charpoly_coeff
    have d := congrArg Matrix.det (S.F.orthogonal (S.X.g (ω i)))
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at d
    rcases mul_self_eq_one_iff.1 d with d | d <;> simpa [h.1, d, abs_mul] using e
  · refine (Index.SizeLE.sum (s := Finset.range S.F.d) (a := S.F.d * S.a + S.a + S.a) fun j hj =>
      ((hc j hj).mul_negligible (size_round fun i => S.M i * S.x i *
        ((W.char (ω i) : ℝ) ^ j * S.flat (S.F.π (S.X.g (ω i) ^ j))ᵀ l))).mono
        (by linarith [show (0 : ℝ) ≤ j * S.a by positivity])).congr ?_
    filter_upwards [hQ, deg, o] with i h deg o
    have e := adjoint_poly (x := (W.char (ω i) : ℝ) • S.F.π (S.X.g (ω i))) (y := (W.char (ω i) : ℝ) • (S.F.π (S.X.g (ω i)))ᵀ)
      (q := W.char (ω i)) (by
        rw [smul_mul_smul_comm, mul_eq_one_comm.1 (S.F.orthogonal _), ← Algebra.algebraMap_eq_smul_one]
        simp only [map_mul, map_natCast, sq])
      ((Polynomial.aeval_map_algebraMap ℝ _ (Q i)).symm.trans (by erw [← h.1]; exact Matrix.aeval_self_charpoly _)) deg
    have e := congrArg (fun A => S.M i * S.x i * S.flat Aᵀ l) e
    simp only [Setting.flat, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_pow, smul_eq_mul] at e
    simp only [zsmul_eq_mul, Finset.mul_sum] at e
    simp only [mul_sub, Finset.sum_sub_distrib, Int.cast_sum, Int.cast_mul]
    congr 1
    simp only [π_pow S (γ := S.X.g (ω i)) o.1, Setting.flat, Matrix.transpose_apply]
    exact (Finset.sum_congr rfl fun j _ => by simp only [c]; ring).trans (e.trans (by ring))

end ShtukaTheory.Positive.Forms
