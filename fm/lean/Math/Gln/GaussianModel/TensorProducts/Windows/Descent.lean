import Gln.GaussianModel.TensorProducts.Windows.WindowNumbers
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.NestedLattices
import Gln.GaussianModel.TensorProducts.FibreProduct.Rational

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Grand.𝔸 MeasureTheory Filter Topology FormsAsCovers.Boundary
open Chain (box)
open FormsAsCovers.Boundary.Bars (bumpMass)
open scoped RealInnerProductSpace

variable {n j N : ℕ} {c : Chain n} {δ ε x s d top D a r : ℝ} {v l : Fin n → Euc (Fin n)} {t : Fin n → Fin n → 𝔸} {i : Fin n} {φ : Test (Fin n) ℝ}
  {u : Fin n → 𝔸}

theorem Over.exists_pow [NeZero n] (o : Over c top) (A : ∀ r, c.Atomic r) (m : u ∈ c.fwd.stab r) (a) : ∃ k : ℕ, c.leg ^ k • u ∈ c.fwd.stab a := by
  obtain ⟨q, _, _, p, pos, -⟩ := o.out
  obtain rfl := (Nat.prime_dvd_prime_iff_eq c.leg_prime p).1 (not_not.1 (mt c.fibreWeight_eq_zero pos.ne'))
  obtain ⟨_, _⟩ : ∃ _ : HasField n, OverRat n := ⟨ratField n, inferInstance⟩
  obtain ⟨k, h⟩ := FormsAsCovers.Tube.exists_pow_mem (c := c) (a := c.leg) (b := .mk0 (c.leg : Fld n) (mod_cast p.ne_zero)) (OverRat.isFixed c) o.sharp.1 (by simp)
    (by rw [c.fieldAnomaly_rat (k := c.leg) (by simp), c.anomaly_nat p.ne_zero, o.sharp.1]; simpa) ((A r).time_mem 1) (c.time 1 a)
  rw [(A r).group_time 1, (A a).group_time 1, Chain.multGL_eq_scalarGL (k := (c.leg ^ k : ℕ)) (by simp [p.ne_zero]) (by simp)] at h
  exact ⟨k, by simpa only [Chain.scalarGL_mulVec, Nat.cast_smul_eq_nsmul] using h u m⟩

variable (n) in
theorem exists_upto_le : ∃ k, ∃ C > 0, ∀ (c : Chain n) {a b} (φ : Test (Fin n) ℝ), a ≤ b → |c.upto b φ - c.upto a φ| ≤ C * φ.gauge k * (bumpMass c b - bumpMass c a) := by
  obtain ⟨A, A0, h⟩ := Chain.Blocks.exists_lintegral_le (Fin n)
  obtain ⟨C, C0, k⟩ := Bars.exists_measure_le (Chain.isCompact_box (ι := Fin n) 1 1)
  refine ⟨n + 1, (A + 1) * C, by positivity, fun c a b φ l => ?_⟩
  have := sub_nonneg.2 (Bars.bumpMass_mono c l)
  have := φ.seminorm_nonneg (n + 1)
  rw [c.upto_sub l, Test.gauge, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.enorm_eq_ofReal_abs]
  refine ((enorm_integral_le_lintegral_enorm _).trans (h _ _ (φ.level ^ n * (C * (bumpMass c b - bumpMass c a))) φ.level_ne_zero (fun u => ?_) φ dvd_rfl)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · refine (measure_mono fun x m => ?_).trans ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun (t : Fin n → ZMod φ.level) _ =>
      k c (u - vec 0 (Test.cellPoint (φ.level : ℚ)⁻¹ t)) l).trans_eq (by simp [ENNReal.ofReal_mul])))
    obtain ⟨t, e, -⟩ := existsUnique_cellPoint (by simp) m.2 φ.level
    exact Set.mem_iUnion.2 ⟨t, by simpa using m.1, by simpa [sub_add_eq_add_sub] using e⟩
  calc _ ≤ φ.seminorm (n + 1) * ((A + 1) * (φ.level ^ (n + 1) * (C * (bumpMass c b - bumpMass c a)))) := by rw [Fintype.card_fin]; gcongr <;> simp [φ.one_le_level]
    _ = _ := by ring

def Aims (c : Chain n) (j : ℕ) (t : Fin n → Fin n → 𝔸) (i : Fin n) (N : ℕ) (φ : Test (Fin n) ℝ) : Prop := φ.level ∣ N ∧
  ∀ ξ, Test.mirror φ ξ ≠ 0 → ∃ m : ℤ, ¬(c.leg : ℤ) ∣ m ∧ ∀ k : Fin n, k < j → |N * ⟪real ξ, real (t k)⟫ - if k = i then (m : ℝ) else 0| < 1

theorem Aims.integral (h : Aims c j t i N φ) (lt : i < j) : ∫ u, φ u = 0 := not_not.1 fun z => by
  obtain ⟨m, no, b⟩ := h.2 0 ((Test.mirror_apply_zero _).trans_ne z)
  have : |(m : ℝ)| < 1 := by simpa using b i lt
  exact no (Int.abs_lt_one_iff.1 (show |m| < 1 from mod_cast this) ▸ dvd_zero _)

namespace Framed
variable (h : Framed j c δ ε x s d D v l t)
include h

theorem inner_eq {ξ : Euc (Fin n)} {m : ℤ} (int : ∀ k : Fin n, k < j → ∃ m : ℤ, ⟪ξ, v k⟫ = m)
    (b : ∀ k : Fin n, k < j → |⟪ξ, real (t k)⟫ - if k = i then (m : ℝ) else 0| < 1) {y : Fin n → ℝ} (z : ∀ k : Fin n, j ≤ k → y k = 0) :
    ⟪ξ, ∑ k, y k • v k⟫ = y i * m := by
  rw [inner_comb, Finset.sum_congr rfl (g := fun k => y k * (if k = i then m else 0 : ℤ)) fun k _ => (le_or_gt j k).elim (fun l => by simp [z k l]) fun l => ?_]
  · simp
  obtain ⟨e, val⟩ := int k l
  have := b k l
  rw [← h.first k l, val] at this
  rw [val, sub_eq_zero.1 (Int.abs_lt_one_iff.1 (show |e - if k = i then m else 0| < 1 from mod_cast this))]

theorem born (le : s ≤ r) (k : Fin n) (lt : k < j) : v k ∈ trace c r := let ⟨_, l, m⟩ := h.isFlagBasis.born; trace_monotone c (l.le.trans le) (m k lt)

theorem beyond_closed (o : Over c top) (aims : Aims c j t i N φ) (le : s ≤ r) (no : ¬Integral c v j i r) : beyond c r (Test.mirror φ) = 0 :=
  beyond_eq_zero fun ξ p => not_not.1 fun ne => no fun y z mem => by
  have := i.neZero
  obtain ⟨m, free, b⟩ := aims.2 ξ ne
  have int : N • ξ ∈ integralVectors₃ n := by
    obtain rfl | z := eq_or_ne N 0
    · simp
    simpa [z, Bars.mem_integers_iff₂, ← Nat.cast_smul_eq_nsmul ℚ, -nsmul_eq_mul] using
      smul_mem_lattice N ((Test.hasLevel_iff.2 ⟨z, (Test.level_mirror_dvd φ).trans aims.1⟩).support ne)
  have dual := real_mem_dual int (nsmul_mem p N)
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ] at dual
  obtain ⟨e, val⟩ := dual _ mem
  rw [h.inner_eq (i := i) (m := m) (fun k l => dual _ (h.born le k l)) (by simpa only [real_inner_smul_left] using b) z] at val
  obtain ⟨u, stab, int, eq⟩ := mem_trace.1 mem
  obtain ⟨k, old⟩ := o.exists_pow (h.simple o) stab (s - 1)
  obtain ⟨g, val'⟩ := h.isFlagBasis.before i (sub_one_lt s) (fun e => c.leg ^ k • y e) (fun e l => by simp [z e l])
    (mem_trace.2 ⟨_, old, nsmul_mem int _, by simp only [map_nsmul, eq, Finset.smul_sum, smul_assoc]⟩)
  obtain ⟨α, β, one⟩ := ((Nat.prime_iff_prime_int.1 c.leg_prime).irreducible.coprime_iff_not_dvd.2 free).pow_left (m := k)
  replace one := congrArg (Int.cast (R := ℝ)) one
  exact ⟨α * g + β * e, by push_cast [nsmul_eq_mul] at one val' ⊢; linear_combination α * val' + β * val - y i * one⟩

theorem exists_covector_extension_to_ball (o : Over c top) (cut : IsCut c x) (p : Patch c x ε j t) (e : i + 1 = j) (le : s ≤ r) (lt : r ≤ d) (int : Integral c v j i r) :
    ∃ ξ ∈ c.mirror.fwd.stab (-r), IsCovector (δ / 2) (3 / 4) i ξ := by
  subst e
  have alive (k) (b : i < k) := dual_anti (trace_monotone c lt) (h.alive k b)
  have kill {k e} (b : i < k) (le : e ≤ i) : ⟪l k, v e⟫ = 0 := (h.pair k b e (by omega)).trans (ite_eq_right (by omega))
  obtain ⟨f, val⟩ := h.exists_covector i
  obtain ⟨θ, -, mem⟩ := exists_extension (f := f) (s := .Ioi i) (fun k m => alive k (Finset.mem_Ioi.1 m)) fun w m =>
    val w ▸ int _ (h.zero le_rfl fun k b => (h.sum_co w).symm ▸ m.2 k (Finset.mem_Ioi.2 b)) ((h.sum_co w).symm ▸ m.1)
  obtain ⟨_, ⟨mem, pair⟩, short⟩ := h.small.δ_reduce (X := {ξ ∈ dual (trace c r) | ∀ k ≤ i, ⟪ξ, v k⟫ = if k = i then 1 else 0}) ⟨_, mem, fun k le => by
    rw [inner_sub_left, sum_inner, Finset.sum_eq_zero fun e m => by rw [real_inner_smul_left, kill (Finset.mem_Ioi.1 m) le, mul_zero], val, h.co_self]
    simp [Pi.single_apply, eq_comm]⟩ h.row fun k b ξ m g => ⟨sub_mem m.1 (zsmul_mem (alive k b) g), fun e le => by
      rw [← Int.cast_smul_eq_zsmul ℝ, inner_sub_left, real_inner_smul_left, kill b le, m.2 e le]; simp⟩
  obtain ⟨ξ, perp, int, rfl⟩ := exists_character mem
  have near (k) (le : k ≤ i) : |real ξ k - if k = i then 1 else 0| ≤ δ / 4 * ‖(real ξ).ofLp‖ := by
    have := solve (A := fun k => v k) (w := real ξ) (r := k) (fun e _ => h.rows e (by omega)) (norm_le_pi_norm (real ξ).ofLp) fun e b => by
      rw [← inner_eq_dot, real_inner_comm, pair e (by omega), ite_eq_right (by omega)]
    rw [← inner_eq_dot, real_inner_comm, pair k le, abs_sub_comm, ← mul_assoc] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [h.small.solve, mul_nonneg (mul_nonneg (zero_le_one.trans (one_le_auxConstant₂ (ι := Fin n))) h.small.nonneg) n.cast_nonneg]
  have z := norm_nonneg (real ξ).ofLp
  have small := h.small.δ_lt.trans_le (Bars.slack_le' n)
  have : ‖(real ξ).ofLp‖ ≤ 1 + ‖(real ξ).ofLp‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (le_or_gt k i).elim
    (fun le => by have := abs_le.1 (near k le); split at this <;> exact abs_le.2 ⟨by nlinarith, by nlinarith⟩) fun b => (short k b).trans (by linarith)
  obtain ⟨a, early, born⟩ := p.born cut h.radius
  refine ⟨ξ, (h.isFlagBasis.sharp r).mem_stab perp, int, fun k b => (short k b).trans (by norm_num), fun k le => (near k le).trans (by nlinarith [h.small.δ_pos]), fun k b => ?_⟩
  simpa using p.residue (k := k) (d := if k = i then 1 else 0) o (h.simple o r) (fun k l => c.stab_mono (early.le.trans le) (born k l)) perp int (by omega)
    (fun e l => by rw [← h.first e (by omega), pair e (by omega), ite_eq_right (by omega)]) (by rw [← h.first k (by omega), pair k b]; simp)

end Framed

theorem Data.From.nonneg {K : Data n} {B : Bumps n δ} (e : K.From B) (k) (l : k < n) : 0 ≤ after c x (K.unborn k) := by
  rw [(e ⟨k, l⟩).2, ← LinearMap.map_smul]
  have := pace_pos_of_rank (n := n)
  exact after_nonneg' (by rw [Test.integral_mirror]; simp [B.χ_zero]) fun ξ => by
    have := (B.χ_spec ⟨k, l⟩).2.1 ξ; have := (B.χ_spec ⟨k, l⟩).2.1 (-ξ)
    simp only [Test.mirror_mirror, Test.smul_apply]; positivity

theorem Data.From.descend {K : Data n} {B : Bumps n δ} (e : K.From B) : ∃ k C, ∀ {c x top ε t N φ} {i : Fin n}, K.Deep c x top ε (i + 1) t → Small n δ ε →
    Aims c (i + 1) t i N φ → min (K.depth c x top (i + 1)) |after c x φ| ≤ C * (1 + φ.gauge k) * K.depth c x top i := by
  obtain ⟨k, G, G0, bound⟩ := exists_upto_le n
  choose L le using B.le_ψ
  obtain ⟨M, big⟩ := Finite.exists_le L
  have P := pace_pos_of_rank (n := n)
  refine ⟨k, 1 + (depthRate n + G) * |M| / (depthRate n / 40), fun {c x top ε t N φ i} h m aims => ?_⟩
  obtain ⟨v, l, s, d, f⟩ := h.exists_framed e m
  obtain ⟨a, early, born⟩ := h.patch.born h.cut f.radius
  have z := B.ψ_zero (by linarith [m.δ_lt, Bars.slack_le' n]) i
  have b : 0 ≤ beyond c s (B.ψ i) := beyond_nonneg z (B.ψ_spec i).2.1
  have g := φ.gauge_nonneg k
  have key : min (K.depth c x top (i + 1)) |after c x φ| / ((depthRate n + G) * (1 + φ.gauge k)) ≤ |M| * beyond c s (B.ψ i) := le_of_forall_gt_imp_ge_of_dense fun y lt => by
    obtain ⟨r, rfl⟩ : ∃ r, bumpMass c r - bumpMass c s = y := (Bars.surjective_reparam c (y + bumpMass c s)).imp fun _ => sub_eq_of_eq_add
    have pos := lt.le.trans' (show 0 ≤ _ by positivity)
    have sr := (Bars.strictMono_reparam c).le_iff_le.1 (sub_nonneg.1 pos)
    rw [div_le_iff₀' (by positivity)]
    obtain o | o := le_total d r
    · refine min_le_of_left_le (le_trans ?_ (mul_le_mul_of_nonneg_right (show depthRate n ≤ _ by nlinarith) pos))
      nlinarith [f.long, h.pos, Bars.bumpMass_mono c o]
    have := f.beyond_closed h.legs aims sr fun int => let ⟨ξ, x, y⟩ := f.exists_covector_extension_to_ball h.legs h.cut h.patch rfl sr o int
      lt.not_ge ((le i c s r sr ξ x y).trans (by gcongr; exact (big i).trans (le_abs_self _)))
    rw [beyond_mirror, sub_eq_zero] at this
    rw [f.radius.after (aims.integral (by simp)), this]
    exact min_le_of_right_le ((bound c φ sr).trans (by gcongr <;> linarith))
  rw [K.depth_of_lt i.2, (e i).1, (e i).2, f.radius.after_mirror z, f.radius.after_mirror (B.χ_zero i),
    h.patch.beyond_χ B m h.legs (f.isFlagBasis.atomic early) born (by simp) early.le, mul_zero, min_eq_right h.pos.le, sub_zero,
    max_eq_left (le_min h.pos.le (by positivity)), mul_min_of_nonneg _ _ (by positivity)]
  refine le_min (min_le_of_left_le (le_mul_of_one_le_left h.pos.le (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (by simpa)))) ?_
  rw [div_le_iff₀' (by positivity)] at key
  calc _ ≤ (depthRate n + G) * |M| / (depthRate n / 40) * (1 + φ.gauge k) * (depthRate n / 40 * beyond c s (B.ψ i)) := key.trans_eq (by field_simp)
    _ ≤ _ := by gcongr; simp

end GaussianTensorProducts.Window
