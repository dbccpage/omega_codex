import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.TorusChain
import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.LineSectionCount
import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.LineRestriction

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport.Setting
open Filter Topology Finset Matrix SlopeInstability Plane
open Fam (count sec)
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}
  (X : Setting k e) (t : Fin 2 → ℤ) {θ ε s : ℝ} {j : ℕ}

def err (θ : ℝ) (j : ℕ) : ℝ := (1 + θ) * X.chain.rank j + X.spread (X.dir t) j / θ
def err₂ (j : ℕ) : ℝ := 4 * (X.spread (X.dir t) j + X.chain.rank j)

@[simp] theorem sum_rank : ∑ j ∈ range X.chain.n, X.chain.rank j = X.size := X.chain.sum_rank
theorem sum_err : ∑ j ∈ range X.chain.n, X.err t θ j = X.loss t θ := by simp only [err, sum_add_distrib, ← mul_sum, ← sum_div, sum_spread, sum_rank, loss]
theorem sum_err₂ : ∑ j ∈ range X.chain.n, X.err₂ t j = 4 * (X.instability (X.dir t) + X.size) := by simp only [err₂, ← mul_sum, sum_add_distrib, sum_spread, sum_rank]

theorem rank_le_err (pos : 0 < θ) : X.chain.rank j ≤ X.err t θ j :=
  le_add_of_le_of_nonneg (le_mul_of_one_le_left (by simp) (by linarith)) (div_nonneg (X.spread_nonneg ..) pos.le)

theorem size_le_loss (pos : 0 < θ) : X.size ≤ X.loss t θ := X.sum_rank ▸ X.sum_err t ▸ sum_le_sum fun _ _ => X.rank_le_err t pos

theorem exists_counted (pos : 0 < θ) (l : j < X.chain.n) : ∃ φ, Counted (X.A *ᵥ t) (X.step j) (X.step (j + 1)) (X.slope j t) φ ∧ Tail φ (X.err t θ j) (X.err₂ t j) := by
  obtain ⟨B, full, -⟩ := X.exists_full 0
  have p := full.piece t l
  obtain ⟨f, nonneg, sum, le⟩ := p.tails
  have r := X.chain.rank_nonneg j
  have up {y : ℝ} (m) (l : 0 ≤ y) : ∑ i ∈ range m, min (f ⌊|y + i|⌋₊) (X.err t θ j) ≤ X.err₂ t j := by
    grw [err₂, rank_eq, ← sum (⌊y⌋₊ + m), sum_range_add]
    exact le_add_of_nonneg_of_le (sum_nonneg fun i _ => nonneg i) (sum_le_sum fun i _ => by rw [abs_of_nonneg (by positivity), Nat.floor_add_natCast l]; simp)
  refine ⟨fun y => min (f ⌊|y|⌋₊) (X.err t θ j), fun β _ w a b S => ?_, fun _ => le_min (nonneg _) (r.trans (X.rank_le_err t pos)), fun _ => min_le_right .., up,
    fun m l => by simpa only [neg_add_eq_sub, abs_sub_comm] using up m (neg_nonneg.2 l)⟩
  grw [Fam.rk_cut_le b ((X.allFin j).vector _), add_le_add_iff_left, ← sub_le_iff_le_add', le_min_iff]
  have h₁ := le (a - #S) _ (Nat.floor_le (abs_nonneg _))
  have h₂ := p.h0_le (a - #S)
  have I := X.spread_nonneg (X.dir t) j
  have root : √(X.spread (X.dir t) j * X.chain.rank j) ≤ (θ * X.chain.rank j + X.spread (X.dir t) j / θ) / 2 := Real.sqrt_le_iff.2 ⟨by positivity, by
    linarith [sq_nonneg (θ * X.chain.rank j - X.spread (X.dir t) j / θ), congrArg (· * X.chain.rank j) (mul_div_cancel₀ (X.spread (X.dir t) j) pos.ne')]⟩
  push_cast [← rank_eq] at h₁ h₂ ⊢
  rw [err]; constructor <;> linarith

theorem counted (pos : 0 < θ) (l : j < X.chain.n) : Counted (X.A *ᵥ t) (X.step j) (X.step (j + 1)) (X.slope j t) fun _ => X.err t θ j :=
  let ⟨_, h, tail⟩ := X.exists_counted t pos l; fun _ _ _ _ b S => by grw [h b S, tail.le]

theorem mean_slope (j) : Fam.deg (X.A *ᵥ t) (X.step (j + 1)) - Fam.deg (X.A *ᵥ t) (X.step j) = X.slope j t * (rk (X.step (j + 1)) - rk (X.step j)) := X.mean (X.dir t) j

def excess (j a : ℕ) : ℝ := count (X.A *ᵥ t) (X.step (j + 1)) a - count (X.A *ᵥ t) (X.step j) a - X.chain.rank j * (a + X.slope j t)

theorem excess_eq (j a) : X.excess t j a = (count (X.A *ᵥ t) (X.step (j + 1)) a - a * rk (X.step (j + 1)) - Fam.deg (X.A *ᵥ t) (X.step (j + 1))) -
    (count (X.A *ᵥ t) (X.step j) a - a * rk (X.step j) - Fam.deg (X.A *ᵥ t) (X.step j)) := by rw [excess, rank_eq]; linarith [X.mean_slope t j]

theorem tendsto_excess (j) : Tendsto (X.excess t j) atTop (𝓝 0) := by
  have (j : ℕ) := tendsto_sub_nhds_zero_iff.2 (Fam.tendsto_count ((X.allFin j).vector (X.A *ᵥ t)))
  simpa only [← excess_eq, sub_zero] using (this (j + 1)).sub (this j)

theorem tendsto_mul_excess (l : j < X.chain.n) : Tendsto (fun a : ℕ => a * X.excess t j a) atTop (𝓝 0) := by
  simpa only [← mul_sub, ← excess_eq, sub_zero] using Tendsto.sub (X.fast t (j := j + 1) l) (X.fast t l.le)

theorem exists_heights (x) (pos : 0 < s) (small : 0 < ε) : ∃ K : ℕ → ℝ,
    ∑ j ∈ range X.chain.n, K j ≤ X.disc (X.dir t) (.inl x) + 8 * s * (X.instability (X.dir t) + X.size) + 2 * X.instability (.inl x) / s + ε ∧
    ∀ j < X.chain.n, ∃ᶠ a : ℕ in atTop, let d Q := tilt (X.S.vars.famDeg (X.S.probe x)) ((X.chern j).1 x) (polar (X.A *ᵥ t) (X.step j) (X.step (j + 1)) a Q)
      ∀ Q S, 0 ≤ a - #Q + X.slope j t → a - #S + X.slope j t ≤ 0 → d S - d Q ≤ K j := by
  obtain ⟨η, small, share⟩ := exists_pos_mul_lt small (X.chain.n + 3 : ℝ)
  obtain ⟨B, full, sub⟩ := X.exists_full x
  let B' := X.S.vars.fibreDeg k ⟨fun _ : Unit => 1, fun _ => X.S.probe x, fun _ => one_pos⟩
  have le : B.C ≤ B'.C := fun _ _ _ h => ⟨(sub h).1, Class.iInf_apply.2 fun _ => sub h⟩
  have eq {ι : Type} [Finite ι] : B'.deg (X := X.S.I → M k) (ι := ι) = X.S.vars.famDeg (X.S.probe x) := by ext; simp [B', FibreDeg.deg, Vars.famDeg, common]
  have spread {j} := X.isSpread (.inl x) (C := B.All) (d := B'.deg) (j := j) (fun _ a => ⟨full.fin a, congrFun eq _⟩) fun j => (full.good j).all
  let d j {ι : Type} [Finite ι] := tilt (X.S.vars.famDeg (X := X.S.I → M k) (ι := ι) (X.S.probe x)) ((X.chern j).1 x)
  let H j := polar (X.A *ᵥ t) (X.step j) (X.step (j + 1))
  let D a j := d j (sec (X.A *ᵥ t) (X.step j) a) - d j (sec (X.A *ᵥ t) (X.step (j + 1)) a)
  let E j := 2 * s * X.err₂ t j + 2 * X.spread (.inl x) j / s + η
  have main (j) (l : j < X.chain.n) : ∀ᶠ a : ℕ in atTop, ∀ Q S, 0 ≤ a - #Q + X.slope j t → a - #S + X.slope j t ≤ 0 → d j (H j a S) - d j (H j a Q) ≤ D a j + E j := by
    filter_upwards [(full.piece t l).upper le (spread l) pos (X.fast t l.le) small] with a up Q S p n
    have := add_le_add (up Q (Fam.isBasis_std a) p) ((full.piece t l).lower le (spread l) pos (Fam.isBasis_std a) S n)
    simp only [eq, ← rank_eq, Directions.sum_ev_inl, probeDirections_eval] at this
    simp only [D, E, d, H, err₂, mul_div_assoc]; linarith
  obtain ⟨K, sum, freq⟩ := exists_shares (l := atTop) (n := X.chain.n) (D := D) (C := X.disc (X.dir t) (.inl x) + 2 * η) (fun j l => by
    refine ⟨X.S.vars.famDeg (X.S.probe x) (X.step j) - |(X.chern j).1 x| * Nat.card X.S.ι - E j, ?_⟩
    filter_upwards [main j l, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (-X.slope j t)] with a main big
    obtain ⟨Q, card⟩ := Infinite.exists_subset_card_eq (M k) ⌊a + X.slope j t⌋₊
    obtain ⟨u, new⟩ := Q.exists_notMem
    have disj := disjoint_singleton_right.2 new
    replace main := main Q (Q.disjUnion _ disj) (by rw [card]; linarith [Nat.floor_le (a := a + X.slope j t) (by linarith)])
      (by rw [card_disjUnion, card, card_singleton]; push_cast; linarith [Nat.lt_floor_add_one (a + X.slope j t)])
    let f := evalAt X.S.ι (Net.basis k a) u
    rw [show H j a (Q.disjUnion _ disj) = H j a Q ⊓ (Fam.shift (X.A *ᵥ t) u (X.step j)).scalarComap f from (polar_inf disj).symm.trans (congrArg _ inf_singleton)] at main
    have fin : X.S.vars.FamFin _ (H j a Q) := (full.fin ((full.good _).cut (full.good j).all (Fam.isBasis_std a) _ Q)).probe x
    have fin' j : X.S.vars.FamFin _ (Fam.shift (X.A *ᵥ t) u (X.step j)) := ((X.allFin j).probe x).pull ..
    have super := Vars.famDeg_kfibre f fin.fin (fin' j).fin
    rw [Vars.famDeg_pull _ _ ((X.allFin j).probe x).fin] at super
    have neg := Vars.famDeg_nonpos (Vars.famFin_iff.2 ⟨Class.sup _ (Class.kmap _ (f := f) fin.fin) (fin' j).fin, sup_le
      ((Lin.Sub.scalarMap_le_iff_le_scalarComap.2 ((Fam.le_Γ_iff _ _ (inSystem_sec _)).1 inf_le_left u)).trans (Vars.famFin_iff.1 (fin' (j + 1))).2) (Vars.famFin_iff.1 (fin' j)).2⟩)
    have r := (excess_scalarMap_eq_excess_scalarComap f (H j a Q) (Fam.shift (X.A *ᵥ t) u (X.step j))).ge.trans ((excess_le_rk₂ ..).trans (rk_le_card _))
    have := mul_le_mul (neg_le_abs ((X.chern j).1 x)) r (exc_nonneg ..) (abs_nonneg _)
    simp only [d, tilt, excess_eq_rank_sub_rank_inf₂] at main this; linarith) (by
    filter_upwards [X.roch t (.inl x) small, (tendsto_finsetSum (range X.chain.n) fun j _ => (X.tendsto_excess t j).const_mul ((X.chern j).1 x)).eventually_lt_const
      (u := η) (by simpa)] with a roch excess
    have : ∑ j ∈ range X.chain.n, D a j = ∑ j ∈ range X.chain.n, ((X.chern j).1 x * X.excess t j a + a * (X.chain.rank j * (dirs e _).ev (.inl x) (X.chern j)) +
        X.chain.rank j * (dirs e _).ch (X.dir t) (.inl x) (X.chern j) - (X.S.vars.dirDeg X.S.probe (.inl x) (sec (X.A *ᵥ t) (X.step (j + 1)) a) -
          X.S.vars.dirDeg X.S.probe (.inl x) (sec (X.A *ᵥ t) (X.step j) a))) := sum_congr rfl fun j _ => by
      simp only [D, d, tilt, Setting.excess, count, dir, slope, Directions.sum_chernForm_inr_inl, Directions.sum_ev_inl, probeDirections_eval, vectors_ev, Vars.dirDeg, Sum.elim_inl]; ring
    rw [this, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, disc_eq]; linarith) small
  refine ⟨fun j => K j + E j, ?_, fun j l => (freq j l).mp ((main j l).mono fun a h l Q S p n => (h Q S p n).trans (add_le_add l le_rfl))⟩
  simp only [E, sum_add_distrib, ← sum_div, ← mul_sum, sum_err₂, sum_spread, sum_const, card_range, nsmul_eq_mul]; linarith

def lines (j : ℕ) : Fin 3 → Fin 2 → ℤ := ![![0, Twist.sign (X.slope j)], ![1, -1], ![0, Twist.sign (X.slope j)] - ![1, -1]]

theorem exists_counts (pos : 0 < θ) (l : j < X.chain.n) : ∃ φ, Counts (X.A *ᵥ ![1, -1]) (X.A *ᵥ ![0, Twist.sign (X.slope j)]) (X.step j) (X.step (j + 1))
    (Twist.coeff (X.slope j)) φ ∧ ∀ i, Tail (φ i) (X.err (X.lines j i) θ j) (X.err₂ (X.lines j i) j) := by
  choose φ h tail using fun i => X.exists_counted (X.lines j i) pos l
  have eq i : X.slope j (X.lines j i) = ∑ l, Twist.coeff (X.slope j) l - Twist.coeff (X.slope j) i := by
    rw [Twist.form_eq (X.slope_mem j)]
    rcases Twist.sign_eq (X.slope j) with e | e <;> fin_cases i <;> simp [lines, Fin.sum_univ_three, Twist.row, e.1] <;> ring
  simp only [eq, Fin.sum_univ_three] at h
  refine ⟨φ, ⟨X.step_mono j.le_succ, ?_, ?_, mulVec_sub X.A _ _ ▸ ?_⟩, tail⟩
  exacts [(congrArg (Counted _ _ _ · _) (by ring)).mp (h 0), (congrArg (Counted _ _ _ · _) (by ring)).mp (h 1), (congrArg (Counted _ _ _ · _) (by ring)).mp (h 2)]

theorem exists_deficits (small : 0 < ε) : ∃ K : ℕ → ℝ, ∑ j ∈ range X.chain.n, K j ≤ X.disc (X.dir ![1, -1]) (X.dir ![0, 1]) + ε ∧
    ∀ j < X.chain.n, ∃ᶠ a in atTop, ∃ b ≥ a, (net X.A (X.slope j) a b).deficit (X.step j) (X.step (j + 1)) (Twist.coeff (X.slope j)) ≤ K j := by
  obtain ⟨η, small, share⟩ := exists_pos_mul_lt small (X.chain.n + 3 : ℝ)
  obtain ⟨B, full, -⟩ := X.exists_full 0
  let H j a := sec (X.A *ᵥ ![1, -1]) (X.step j) a
  let D (a : ℕ) j := a * (X.chain.rank j * (dirs e _).ev (X.dir ![0, 1]) (X.chern j)) + X.chain.rank j * (dirs e _).ch (X.dir ![1, -1]) (X.dir ![0, 1]) (X.chern j) -
    a * X.excess ![1, -1] j a - (X.S.vars.dirDeg X.S.probe (X.dir ![0, 1]) (H (j + 1) a) - X.S.vars.dirDeg X.S.probe (X.dir ![0, 1]) (H j a))
  have main (j a) : ∃ b ≥ a, (net X.A (X.slope j) a b).deficit (X.step j) (X.step (j + 1)) (Twist.coeff (X.slope j)) ≤ D a j + η := by
    have lim (i) : Tendsto (fun b : ℕ => rk ((net X.A (X.slope j) a b).all (X.step i)) - b * count (X.A *ᵥ ![1, -1]) (X.step i) a) atTop
        (𝓝 (X.S.vars.dirDeg X.S.probe (X.dir ![0, 1]) (H i a))) := by
      have fin : ∀ v, Fam.Fin v (H i a) := ((full.good i).sections _ (Fam.isBasis_std a)).fin
      have eq : Fam.deg (X.A *ᵥ ![0, Twist.sign (X.slope j)]) (H i a) = Fam.deg (X.A *ᵥ ![0, 1]) (H i a) := by
        have form := Fam.deg_mem_intForms fin 0 (X.A *ᵥ ![0, 1])
        rcases Twist.sign_eq (X.slope j) with e | e <;> rw [e.1]
        simp only [zero_add, zero_sub, ← mulVec_neg, Fam.deg_zero, neg_cons, neg_zero, Matrix.neg_empty] at form; linarith
      simp only [Net.rk_all]
      exact (eq ▸ Fam.tendsto_count (fin (X.A *ᵥ ![0, Twist.sign (X.slope j)])) :)
    refine ((eventually_ge_atTop a).and ((((lim (j + 1)).sub (lim j)).eventually_const_le (sub_lt_self _ small)).mono fun b h => ?_)).exists
    have vol : volume (a + Twist.coeff (X.slope j) 0) (a + Twist.coeff (X.slope j) 1) (Twist.coeff (X.slope j) 2) =
        a * (a + X.slope j ![1, -1]) + a * (dirs e _).ev (X.dir ![0, 1]) (X.chern j) + (dirs e _).ch (X.dir ![1, -1]) (X.dir ![0, 1]) (X.chern j) := by
      have corner : SlopeInstability.polar (X.A *ᵥ ![1, -1]) (X.A *ᵥ ![0, 1]) (X.chern j).2 = Twist.corner (X.slope j) := by
        rw [polar_apply, ← mulVec_add, show ![(1 : ℤ), -1] + ![0, 1] = ![1, 0] by simp]; rfl
      rw [dir, dir, Directions.sum_chernForm_inr]
      simp only [Directions.ch, Directions.sum_ev_inr, vectors_ev, vectors_mixed, corner, volume, Twist.coeff, Matrix.cons_val, ← abs_mul_abs_self (Twist.corner _)]
      simp only [slope]; ring
    simp only [Net.deficit, vol, D, excess, ← rank_eq]; linarith
  obtain ⟨K, sum, freq⟩ := exists_shares (l := atTop) (n := X.chain.n) (D := D) (C := X.disc (X.dir ![1, -1]) (X.dir ![0, 1]) + 2 * η) (fun j l => by
    obtain ⟨φ, h, tail⟩ := X.exists_counts one_pos l
    let m := -(2 * (rk (X.step (j + 1)) - rk (X.step j)) + 3 * (X.err₂ (X.lines j 0) j + X.err₂ (X.lines j 1) j))
    refine ⟨m - 1 - η, by_contra fun n => ?_⟩
    linarith [h.le_deficit (D := m - 1) tail (abs_nonneg _) ((not_eventually.1 n).mono fun a n => (main j a).imp fun _ h => ⟨h.1, by linarith [h.2]⟩)]) (by
    filter_upwards [X.roch ![1, -1] (X.dir ![0, 1]) small, (tendsto_finsetSum (range X.chain.n) fun j l => X.tendsto_mul_excess ![1, -1] (mem_range.1 l)).eventually_const_lt
      (u := -η) (by simpa)] with a roch excess
    rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, disc_eq]; linarith) small
  refine ⟨(K · + η), ?_, fun j l => (freq j l).mono fun a l => (main j a).imp fun _ h => ⟨h.1, by linarith [h.2]⟩⟩
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; linarith

end GaussianFoundations.Points.Construction.Transport.Setting
