import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.RandomCoordinates
noncomputable section
namespace SteinbergRankThree.Isogeny
open Matrix Filter Topology Cls Gaussian Chains
set_option linter.unusedSectionVars false
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]

theorem IsMoment.bracket_one {Γ : Form κ} (h : IsMoment Γ) (f) : Γ.bracket (Pi.single f 1) (Pi.single f 1) = Γ.total f f := by
  rw [Form.bracket_apply, Fintype.sum_eq_single f fun g n => by simp [n]]
  simp only [Pi.single_eq_same, Matrix.one_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← weightedMatrixPair_single, ← weightedMatrixPair_single, h.swap]

theorem IsMoment.pair {Γ : Form κ} (h : IsMoment Γ) (w i j) :
    Γ (weightedMatrixPair w (single i j 1 + single j i 1)) (weightedMatrixPair w (single i j 1 + single j i 1)) = 4 * Γ (weightedMatrixPair w (single i j 1)) (weightedMatrixPair w (single i j 1)) := by
  simp only [map_add, LinearMap.add_apply, h.swap _ w i j, h.comm (weightedMatrixPair w (single j i 1)) (weightedMatrixPair w (single i j 1))]
  ring

theorem Cls.isSymm_pair (w) (i j : κ) (f) : (weightedMatrixPair w (single i j 1 + single j i 1) f).IsSymm := by simp [IsSymm, weightedMatrixPair_apply, add_comm]

namespace State
variable {S : Chains ι} [L : Fact S.Lawful] (μ : State S κ) {g : S.Chain → Law (Cls ι)}

theorem trace_sq_nonneg {X : Matrix κ κ ℝ} (h : X.PosSemidef) : 0 ≤ (X * X).trace := by
  simpa only [h.1.eq] using (posSemidef_conjTranspose_mul_self X).trace_nonneg

theorem gram (A : Matrix κ κ ℝ) : (A * Aᵀ).PosSemidef := by simpa using posSemidef_self_mul_conjTranspose A

open scoped MatrixOrder in
theorem exists_min [Nonempty κ] {Φ : Matrix κ κ ℝ → ℝ} (c : Continuous fun A : Matrix κ κ ℝ => Φ (A * Aᵀ))
    (h : ∀ X : Matrix κ κ ℝ, X.PosSemidef → 0 ≤ Φ X ∧ ∀ t : ℝ, 0 ≤ t → Φ (t • X) = t ^ 2 * Φ X) :
    ∃ A : Matrix κ κ ℝ, (A * Aᵀ).trace = 1 ∧ ∀ X : Matrix κ κ ℝ, X.PosSemidef → X.trace ^ 2 * Φ (A * Aᵀ) ≤ Φ X := by
  have K : IsCompact {A : Matrix κ κ ℝ | (A * Aᵀ).trace = 1} := by
    refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const) fun A e i j => ?_
    have := Finset.single_le_sum (f := fun p : κ × κ => A p.1 p.2 * A p.1 p.2) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ (i, j))
    rw [Fintype.sum_prod_type] at this
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (this.trans_eq e))
  have root {X : Matrix κ κ ℝ} (x : X.PosSemidef) (p : 0 < X.trace) : ∃ A : Matrix κ κ ℝ, (A * Aᵀ).trace = 1 ∧ A * Aᵀ = X.trace⁻¹ • X := by
    obtain ⟨A, e⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.1 (x.smul (inv_pos.2 p).le).nonneg
    have e : A * Aᵀ = _ := e.symm
    exact ⟨A, by simp [e, p.ne'], e⟩
  obtain ⟨A, e, m⟩ := K.exists_isMinOn ((root .one (by simpa using Fintype.card_pos)).imp fun _ h => h.1) c.continuousOn
  refine ⟨A, e, fun X x => ?_⟩
  obtain z | p := x.trace_nonneg.eq_or_lt
  · simpa [← z] using (h X x).1
  obtain ⟨B, b, k⟩ := root x p
  have : Φ (A * Aᵀ) ≤ Φ (B * Bᵀ) := m b
  rwa [k, (h X x).2 _ (inv_pos.2 p).le, inv_pow, le_inv_mul_iff₀ (by positivity)] at this

theorem conj_sums (A : Matrix κ κ ℝ) : let X (i j : κ) := A * single i j (1 : ℝ) * Aᵀ; let τ := (A * Aᵀ * (A * Aᵀ)).trace
    ∑ i, ∑ j, (X i j).trace * (X i j).trace = τ ∧ ∑ i, ∑ j, (X i j * (X i j)ᵀ).trace = (A * Aᵀ).trace ^ 2 ∧ ∑ i, ∑ j, (X i j * X i j).trace = τ := by
  intro X τ
  have e i j : X i j = vecMulVec (Aᵀ i) (Aᵀ j) := by ext a b; simp [X, Matrix.mul_apply, single_apply, ite_and, vecMulVec_apply]
  have t : τ = ∑ i, ∑ j, Aᵀ i ⬝ᵥ Aᵀ j * Aᵀ j ⬝ᵥ Aᵀ i := by
    simp only [τ]; rw [Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc]; rfl
  have u : (A * Aᵀ).trace = ∑ i, Aᵀ i ⬝ᵥ Aᵀ i := trace_mul_comm ..
  simp only [e, t, u, sq, Finset.sum_mul_sum, transpose_vecMulVec, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> congr! 2 with i _ j
  exacts [by rw [dotProduct_comm (Aᵀ j)], mul_comm .., mul_comm ..]

theorem exists_touch [Nonempty κ] {w : Bool → ℝ} {δ ε : ℝ} (d : 0 < δ) (l : ∀ f, δ ≤ w f) (e : 0 < ε) :
    ∃ (A : Matrix κ κ ℝ) (ν : State S κ), (A * Aᵀ).trace = 1 ∧ (μ.pull A).Coarser ν ∧ let τ := (A * Aᵀ * (A * Aᵀ)).trace
      ν.meanInstability (weightedMatrixPair w 1) - ν.Q (weightedMatrixPair w 1) (weightedMatrixPair w 1) + δ * τ ≤ μ.meanInstability ((Fintype.card κ : ℝ)⁻¹ • weightedMatrixPair w 1) + δ * (Fintype.card κ : ℝ)⁻¹ + ε ∧
      ν.Q.energy w w ≤ ν.G.energy w w + δ * (1 + τ) + ε := by
  have n {X : Matrix κ κ ℝ} (x : X.PosSemidef) : (weightedMatrixPair w X).Nonneg := fun f => x.smul (d.le.trans (l f))
  let Φ (X : Matrix κ κ ℝ) := μ.meanInstability (weightedMatrixPair w X) - μ.Q (weightedMatrixPair w X) (weightedMatrixPair w X) + δ * (X * X).trace
  have p {X : Matrix κ κ ℝ} (x : X.PosSemidef) : 0 ≤ Φ X := add_nonneg (sub_nonneg.2 (μ.form_le bounds_M (n x))) (mul_nonneg d.le (trace_sq_nonneg x))
  have c : Continuous fun A : Matrix κ κ ℝ => weightedMatrixPair w (A * Aᵀ) := continuous_pi fun f => by simp only [weightedMatrixPair_apply]; fun_prop
  obtain ⟨A, a, m⟩ := exists_min (Φ := Φ) (((μ.isHeat.continuous c fun A => n (gram A)).sub (μ.Q.continuous c c)).add (by fun_prop))
    fun X x => ⟨p x, fun t o => by simp [Φ, μ.isHeat.smul (n x) o]; ring⟩
  let Y (p : κ × κ) : Matrix κ κ ℝ := single p.1 p.2 1 + single p.2 p.1 1
  let N : ℝ := Fintype.card κ
  have N1 : 1 ≤ N := Nat.one_le_cast.2 Fintype.card_pos
  have small (Y : Matrix κ κ ℝ) (y : Y.IsSymm) : ∀ᶠ t : ℝ in 𝓝[>] 0, (A * Aᵀ - t • (A * Y * Aᵀ)).PosSemidef := by
    obtain ⟨k, h⟩ : ∃ k : ℝ, (k • 1 - Y).PosSemidef := ⟨_, nonneg_sub (Ξ := fun _ => Y) (fun _ => y) true⟩
    filter_upwards [nhdsWithin_le_nhds (((continuous_mul_const k).tendsto' 0 0 (zero_mul k)).eventually_le_const one_pos), self_mem_nhdsWithin]
      with t u (v : 0 < t)
    have := ((h.smul (le_of_lt v)).add (PosSemidef.one.smul (sub_nonneg.2 u))).mul_mul_conjTranspose_same A
    rw [show t • (k • 1 - Y) + (1 - t * k) • 1 = 1 - t • Y by module] at this
    simpa [Matrix.mul_sub, Matrix.sub_mul] using this
  obtain ⟨ν, r, h, k⟩ := (μ.pull A).touch_all (Z := weightedMatrixPair w 1) (ε := ε / N ^ 2) (inv_pos.2 d).le
    (fun f => by simpa [weightedMatrixPair_apply, sub_smul, mul_smul] using (PosSemidef.one (n := κ) (R := ℝ)).smul (sub_nonneg.2 ((one_le_inv_mul₀ d).2 (l f))))
    (n .one) .univ (fun p => weightedMatrixPair w (Y p)) (fun p => (μ.pull A).Q (weightedMatrixPair w (Y p)) (weightedMatrixPair w (Y p)) - δ * (A * Y p * Aᵀ * (A * Y p * Aᵀ)).trace)
    (fun _ => isSymm_pair _ _ _) (fun j => by
      have y : (Y j).IsSymm := by simp [Y, IsSymm, add_comm]
      refine (((small _ y).and (small _ y.neg)).mono fun t ⟨u, v⟩ => ?_).frequently
      simp only [instability_pull, form_pull, push_add, push_sub, push_smul, push_ten_eq_conj, Matrix.mul_one]
      rw [Matrix.mul_neg, Matrix.neg_mul, smul_neg, sub_neg_eq_add] at v
      have o := p (gram A)
      generalize A * Y j * Aᵀ = V at u v ⊢
      generalize A * Aᵀ = U at u v o m a ⊢
      have u := m _ u
      have v := m _ v
      have o := mul_nonneg (sq_nonneg (t * V.trace)) o
      simp only [Φ, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Matrix.mul_add, a,
        Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_sub, trace_smul] at u v o
      linarith) (by positivity)
  refine ⟨A, ν, a, r, ?_, ?_⟩
  · have := m (N⁻¹ • 1) (PosSemidef.one.smul (by positivity))
    rw [instability_pull, push_ten_eq_conj, Matrix.mul_one] at h
    rw [r.Q, form_pull, push_ten_eq_conj, Matrix.mul_one, ← map_smul]
    have t : (N⁻¹ • 1 : Matrix κ κ ℝ).trace = 1 := by simp [N]
    have t' : (N⁻¹ • 1 * N⁻¹ • 1 : Matrix κ κ ℝ).trace = N⁻¹ := by simp [N]
    simp only [Φ, t, t'] at this
    linarith [(μ.isMoment bounds_M).nonneg (weightedMatrixPair w (N⁻¹ • 1)), div_le_self e.le (one_le_pow₀ (n := 2) N1)]
  have k := Finset.sum_le_sum k
  have y (p : κ × κ) : (A * Y p * Aᵀ * (A * Y p * Aᵀ)).trace = let X := A * single p.1 p.2 (1 : ℝ) * Aᵀ; 2 * ((X * Xᵀ).trace + (X * X).trace) := by
    extract_lets X
    rw [show A * Y p * Aᵀ = X + Xᵀ by simp [X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]]
    simp only [Matrix.mul_add, Matrix.add_mul, trace_add, trace_transpose_mul, trace_mul_comm Xᵀ X]
    ring
  simp only [y] at k
  obtain ⟨-, s, s'⟩ := conj_sums A
  simp only [Y, ← r.Q, (ν.isMoment bounds_M).pair, (ν.isMoment bounds_g).pair, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at k
  rw [show ∑ _p : κ × κ, ε / N ^ 2 = ε by simp [N]; field_simp] at k
  simp only [Fintype.sum_prod_type, a] at k s s'
  rw [s, s'] at k
  simp only [Form.energy]
  linarith [mul_nonneg d.le (trace_sq_nonneg (gram A))]

end State

namespace Chains
variable (S : Chains ι)

def fourth (f : Bool) (_ : S.Chain) (s : ι → ℝ) : ℝ := S.M.mean fun M => M.deg (line f s) ^ 4
def both (_ : S.Chain) (s : ι → ℝ) : ℝ := S.M.mean fun M => M.deg (line true s + line false s) ^ 2
def normSq (_ : S.Chain) (s : ι → ℝ) : ℝ := s ⬝ᵥ s

open scoped Matrix.Norms.Elementwise in
theorem gauge_const {φ : (ι → ℝ) → ℝ} {q : ℕ} (c : Continuous φ) (h : ∀ (t : ℝ) s, φ (t • s) = t ^ (2 * q) * φ s) (n : q ≠ 0 := by norm_num)
    (l : q ≤ 4 := by norm_num) : S.Gauge (fun _ => φ) q :=
  ⟨n, l, fun _ => h, fun _ => antitone_const, fun s => S.tame (φ := fun R => φ (R *ᵥ s))
    (.of_smul (2 * q) (c.comp (continuous_id.matrix_mulVec continuous_const)) (fun t R => by rw [smul_mulVec, h]) (by omega))⟩

@[fun_prop] theorem continuous_fourth (f c) : Continuous (S.fourth f c) := by unfold fourth Law.mean deg; fun_prop

theorem form_le_fourth (f c s) : S.M.formBilinear (line f s) (line f s) ≤ 1 + S.fourth f c s := by
  rw [← S.M.total]
  simp only [← Law.form_eq, Law.form, fourth, Law.mean, ← Finset.sum_add_distrib, ← mul_one_add]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((S.M.val i).deg (line f s) ^ 2 - 1)]) (S.M.nonneg i)

theorem gauge_fourth (f) : S.Gauge (S.fourth f) 4 := S.gauge_const (by unfold Law.mean deg; fun_prop) fun t s => by
  simp only [Law.mean, line_smul, deg_smul, Finset.mul_sum]; congr! 1; ring

theorem gauge_both : S.Gauge S.both 2 := S.gauge_const (by unfold Law.mean deg; fun_prop) fun t s => by
  simp only [Law.mean, line_smul, ← smul_add, deg_smul, Finset.mul_sum]; congr! 1; ring

theorem gauge_normSq : S.Gauge S.normSq 1 := S.gauge_const (by fun_prop) fun t s => by simp; ring

end Chains

namespace State
variable {S : Chains ι} [L : Fact S.Lawful] (μ : State S κ) {g : S.Chain → Law (Cls ι)}

structure Good (φ : S.Chain → (ι → ℝ) → ℝ) (β C η : ℝ) (D : Set Bool) : Prop where
  cold (f) : μ.meanInstability (Pi.single f 1) ≤ η
  full : ∀ f ∈ D, μ.Q.total f f ≤ μ.G.total f f + η
  mixes : μ.Below φ (-β)
  fourth (f) : μ.Below (S.fourth f) C
  both : μ.Below S.both η
  normSq : μ.Below S.normSq η

theorem form_line (b : S.Bounds g) (f f') (s : α → ℝ) :
    (μ.avg α).form g (line f s) (line f' s) = (μ.form g (Pi.single f 1) (Pi.single f' 1) + 2 * (μ.form g).total f f') * (s ⬝ᵥ s) ^ 2 := by
  rw [line, line, ← weightedMatrixPair_single, ← weightedMatrixPair_single, μ.form_avg b, weightedMatrixPair_single, weightedMatrixPair_single]
  simp only [transpose_vecMulVec, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul]
  ring

variable {μ} {φ : S.Chain → (ι → ℝ) → ℝ} {β C η e : ℝ} {D : Set Bool}

theorem Good.mono {η' D'} (h : μ.Good φ β C η D) (l : η ≤ η') (s : D' ⊆ D) : μ.Good φ β C η' D' :=
  ⟨fun f => (h.cold f).trans l, fun f m => by linarith [h.full f (s m)], h.mixes, h.fourth, h.both.mono l, h.normSq.mono l⟩

theorem Good.total_le (h : μ.Good φ β C η D) (c : 1 ≤ C) (f) : μ.Q.total f f ≤ C := by
  have a := (h.fourth f).avg (S.gauge_fourth f) (1 : Unit → ℝ)
  have b : _ ≤ 1 + (μ.avg Unit).along (S.fourth f) 1 := ((μ.avg Unit).has_form bounds_M (line f 1) (line f 1)).le
    ((Mean.const _ 1).add (Mean.has _ ((S.gauge_fourth f).tame 1))) fun x => by
      rw [push_line]; exact S.form_le_fourth ..
  rw [μ.form_line bounds_M] at b
  simp at a b
  linarith [(μ.isMoment bounds_M).nonneg (Pi.single f 1)]

def loss : ℝ := max 1 (moment 8)

theorem Good.step (h : μ.Good φ β C (e ^ 4) D) (g : S.Gauge φ 2) (b : 0 ≤ β) (c : 1 ≤ C) (e0 : 0 < e) (e1 : e ≤ 1) (f) :
    ∃ (m : ℕ) (ν : State S (Fin m)), ν.Good φ β (C * loss) (400 * C * e) (insert f D) := by
  obtain ⟨m, m0, m1, m2⟩ := ((eventually_gt_atTop 0).and (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (pow_pos e0 3)).and
    (eventually_all.2 fun f => μ.eventually_instability_avg_le f (pow_pos e0 4)))).exists
  have := Fin.pos_iff_nonempty.1 m0
  let w : Bool → ℝ := Pi.single f 1 + e • Pi.single (!f) 1
  obtain ⟨A, ν, a, r, u, v⟩ := (μ.avg (Fin m)).exists_touch (w := w) e0 (by cases f <;> simp [w, e1]) (pow_pos e0 4)
  have t0 := trace_sq_nonneg (gram A)
  set τ := (A * Aᵀ * (A * Aᵀ)).trace
  let I (f : Bool) : Cls (Fin m) := Pi.single f 1
  have n f : (I f).Nonneg := nonneg_single f .one
  have MQ := ν.isMoment bounds_M
  have MG := ν.isMoment bounds_g
  have W : weightedMatrixPair w 1 = I f + e • I (!f) := by funext g; cases f <;> cases g <;> simp [w, I, weightedMatrixPair_apply]
  have p2 : e ^ 2 ≤ e := pow_le_of_le_one e0.le e1 (by simp)
  have p3 : e ^ 3 ≤ e := pow_le_of_le_one e0.le e1 (by simp)
  have p4 : e ^ 4 ≤ e ^ 3 := pow_le_pow_of_le_one e0.le e1 (by simp)
  have c1 := le_mul_of_one_le_left e0.le c
  have c3 := le_mul_of_one_le_left (pow_pos e0 3).le c
  have u : ν.meanInstability (I f + e • I (!f)) - ν.Q (I f + e • I (!f)) (I f + e • I (!f)) + e * τ ≤ 10 * e ^ 4 := by
    have n f := (n f).smul (t := (m : ℝ)⁻¹) (by positivity)
    have k := (μ.avg _).isHeat.add (n f) ((n !f).smul e0.le) one_pos
    rw [(μ.avg _).isHeat.smul (n _) e0.le, inv_one] at k
    rw [W, Fintype.card_fin, smul_add, smul_comm _ e] at u
    linarith [m2 f, m2 !f, h.cold f, h.cold !f,
      mul_le_mul_of_nonneg_left m1 e0.le, mul_le_of_le_one_left ((μ.avg _).isHeat.nonneg (n !f)) (p2.trans e1)]
  have t : τ ≤ 10 * e ^ 3 := le_of_mul_le_mul_left (by linarith [ν.form_le bounds_M ((n f).add ((n !f).smul e0.le))]) e0
  have q0 f := (μ.form_le bounds_M (nonneg_single f .one)).trans (h.cold f)
  have T0 f := mul_le_mul (h.total_le c f) t t0 (by linarith)
  have q f : ν.Q (I f) (I f) ≤ 21 * C * e ^ 3 := by
    rw [r.Q, show I f = _ from (weightedMatrixPair_single ..).symm, form_pull, push_ten_eq_conj, Matrix.mul_one, μ.form_avg bounds_M, a, weightedMatrixPair_single, transpose_mul,
      transpose_transpose]
    linarith [q0 f, T0 f]
  have T {g} (b : S.Bounds g) f : (((μ.avg _).pull A).form g).total f f =
      μ.form g (Pi.single f 1) (Pi.single f 1) * τ + (μ.form g).total f f * (1 + τ) := by
    obtain ⟨s1, s2, s3⟩ := conj_sums A
    rw [Form.total, Form.energy]
    simp only [form_pull, push_ten_eq_conj, μ.form_avg b, Finset.sum_add_distrib, ← Finset.mul_sum] at s1 s2 s3 ⊢
    rw [s1, s2, s3, a, weightedMatrixPair_single, one_pow]
  have q1 f := mul_le_of_le_one_left t0 ((q0 f).trans (p4.trans (p3.trans e1)))
  have TQ f : ν.Q.total f f ≤ μ.Q.total f f + 20 * C * e := by
    rw [r.Q, T bounds_M]; linarith [q1 f, T0 f, mul_le_mul_of_nonneg_left p3 (zero_le_one.trans c)]
  have cold f' : ν.meanInstability (I f') ≤ 52 * C * e := by
    have z (Γ : Form (Fin m)) : Γ.bracket (I f) (I !f) = 0 ∧ Γ.bracket (I !f) (I f) = 0 := by cases f <;> simp [I, Form.bracket_apply]
    have x := ν.bogomolov (n f) ((n !f).smul e0.le)
    have y := ν.bogomolov ((n !f).smul e0.le) (n f)
    rw [add_comm _ (I f), ν.isHeat.smul (n _) e0.le] at y
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, z, MQ.comm (I !f) (I f)] at x y u
    have := mul_le_of_le_one_left (MQ.nonneg (I !f)) (p2.trans e1)
    have := mul_nonneg e0.le t0
    obtain rfl | rfl := Bool.eq_or_eq_not f' f
    · linarith [q f', q !f', mul_le_mul_of_nonneg_left p3 (zero_le_one.trans c)]
    · exact le_of_mul_le_mul_left (by linarith [q f, q !f]) (pow_pos e0 2)
  have Ce := mul_le_of_le_one_right (zero_le_one.trans c) e1
  have TQ' f : ν.Q.total f f ≤ 21 * C := by linarith only [TQ f, h.total_le c f, Ce]
  have TG f : ν.G.total f f ≤ 99 * C := by
    have x := ν.bogomolov (n f) (n f)
    rw [MQ.bracket_one, MG.bracket_one, ← two_smul ℝ (I f), ν.isHeat.smul (n f) zero_le_two] at x
    linarith only [x, cold f, TQ' f, MQ.nonneg (I f), Ce]
  refine ⟨m, ν, fun f => by linarith only [cold f, c1, e0], ?_, ?_, fun f => ?_, ?_, ?_⟩
  · rintro f (rfl | d)
    · rw [MQ.energy_add, MG.energy_add] at v
      have x : -(42 * C) ≤ 2 * ν.Q.total f (!f) := le_trans (by linarith only [TQ' f, TQ' !f]) (abs_le.1 (MQ.energy_le _ _)).1
      have y : 2 * ν.G.total f (!f) ≤ 198 * C := (abs_le.1 (MG.energy_le _ _)).2.trans (by linarith only [TG f, TG !f])
      linarith only [v, mul_le_mul_of_nonneg_left x e0.le, mul_le_mul_of_nonneg_left y e0.le, mul_le_mul p2 (TG !f) (MG.energy_nonneg _) e0.le,
        mul_nonneg (sq_nonneg e) (MQ.energy_nonneg (Pi.single (!f) 1)), mul_le_of_le_one_left t0 e1, t, p3, p4, c1, e0]
    · have x : (((μ.avg _).pull A).form S.g).total f f ≤ ν.G.total f f := Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => r.G _
      rw [T bounds_g] at x
      linarith only [x, TQ f, h.full f d, mul_nonneg ((μ.isMoment bounds_g).nonneg (Pi.single f 1)) t0,
        mul_nonneg ((μ.isMoment bounds_g).energy_nonneg (Pi.single f 1)) t0, p3, p4, c1, e0]
  · obtain ⟨k, l, h⟩ := h.mixes.step g a r
    exact h.mono (by linarith only [le_mul_of_one_le_right b l.1])
  · obtain ⟨k, l, h⟩ := (h.fourth f).step (S.gauge_fourth f) a r
    exact h.mono (mul_le_mul_of_nonneg_left (l.2.trans (le_max_right ..)) (zero_le_one.trans c))
  · obtain ⟨k, l, h⟩ := h.both.step S.gauge_both a r
    exact h.mono (by linarith only [mul_le_mul_of_nonneg_left (l.2.trans_eq moments.2) (pow_pos e0 4).le, p3, p4, c1, e0])
  · obtain ⟨k, l, h⟩ := h.normSq.step S.gauge_normSq a r
    exact h.mono (by linarith only [mul_le_mul_of_nonneg_left (l.2.trans_eq moments.1) (pow_pos e0 4).le, p3, p4, c1, e0])

end State

end SteinbergRankThree.Isogeny
