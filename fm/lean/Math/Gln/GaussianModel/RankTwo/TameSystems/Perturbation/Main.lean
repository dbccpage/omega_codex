import Gln.GaussianModel.RankTwo.TameSystems.Perturbation.Relations
import Gln.GaussianModel.RankTwo.TameSystems.Norm.Main
import Gln.GaussianModel.RankTwo.TameSystems.Quotient.PowerQuotients
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.Basic

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {N A A' B : ∀ n, (Ω n).Sub Unit} {X : ∀ n, Sys (Ω n)} {b δ r s e : ℝ} {u : I → ℝ} {ξ : 𝓕.Cl}
open Printed Printed.Sheaves

theorem NormLe.cls_le_rulings (x : 𝓕.NormLe X b) : 𝓕.cls X ≼ (2 * b) • 𝓕.rulings := (Nef.cls X).numLe_rulings.trans (.of_le
  (smul_le_smul_of_nonneg_right (by rw [dot_rulings_cls x.rational]; linarith [x.upperLe.deg_le 0, x.upperLe.deg_le 1]) 𝓕.nef_rulings.nonneg))

namespace Move

@[irreducible] def const : ℝ := 4 * (2 * quotientConst + 19)

theorem const_pos : 0 < const := by have := quotientConst_pos; unfold const; positivity

theorem normLe_congr {Y} (x : 𝓕.NormLe X b) (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.NormLe Y b := by
  have s (i u v) : 𝓕.skew X i u v = 𝓕.skew Y i u v := 𝓕.lim_congr (e.mono fun _ h => by rw [h])
  exact ⟨x.rational.congr e, x.nonneg, by simpa only [upper, s, deg_congr e] using x.upper, by simpa only [lower, s, deg_congr e] using x.lower⟩

theorem isQuot_pow {Ω : Lin} [Tensor Ω] {N A B : Ω.Sub Unit} (l : N ⊓ A ≤ B) (k : ℕ) : Cut.IsQuot (sys N B ^ k) (sys N A ^ k) := by
  induction k with
  | zero => exact ⟨⊤, ⊥, ⊥, by simp, rfl, rfl⟩
  | succ k h =>
    obtain ⟨M, C, D, le, d, c⟩ := h.mul_right (sys N A)
    obtain ⟨M', C', D', le', d', c'⟩ := Cut.IsQuot.mul_right ⟨N, A, B, l, rfl, rfl⟩ (sys N B ^ k)
    obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 (d.trans ((mul_comm ..).trans c'.symm))
    exact ⟨perm g M, perm g C, D', (le_inf inf_le_left (by rw [← Hom.map_inf]; gcongr)).trans le', by rw [d', pow_succ'], by rw [sys_perm, c, pow_succ]⟩

variable (x : 𝓕.NormLe (fun n => sys (N n) (A n)) b) (unit : ∀ᶠ n in 𝓕.𝒰, exc (N n) (A n) = u n)
include x unit

theorem larger {s : ℕ} (h : HasClass 𝓕 u N B ξ) (le : N ⊓ A ≤ B) (s0 : 0 < s) (big : 1 - 1 / (2 * s ^ 2) < Sheaves.corank 𝓕 u N B) :
    𝓕.cls (fun n => sys (N n) (A n)) ≼ ξ + ((2 * quotientConst + 1) * b / s) • 𝓕.rulings := by
  have s1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 s0
  have small : (1 / (2 * s ^ 2) : ℝ) ≤ 1 / (2 * s) := by gcongr; nlinarith
  have half : (1 / (2 * s) : ℝ) ≤ 1 / 2 := by gcongr; linarith
  have y := h.rational (by linarith)
  have q := x.cls_le_quotient (k := s ^ 2) (σ := 1 / 4) .one (y.pow (s ^ 2)) (by norm_num) (by
    filter_upwards [unit, h.tendsto.eventually_const_le big] with n e l
    refine ⟨by simpa using! isQuot_pow (le n) _, ?_⟩
    have := h.pos n
    simp only [Pi.one_apply, mul_one, Pi.pow_apply, Sys.rank_pow, system, Sys.rank_sys, e]
    rw [← le_div_iff₀ (by positivity), ← div_pow]
    refine le_trans ?_ ((one_add_mul_sub_le_pow (by linarith) _).trans (pow_le_pow_left₀ (by linarith) l _))
    push_cast; field_simp; nlinarith)
  rw [cls_pow y, show ((s ^ 2 : ℕ) / (1 / 4) : ℝ) = (2 * s) ^ 2 by push_cast; ring, Real.sqrt_sq (by positivity)] at q
  refine numLe_add_rulings.2 fun α a => ?_
  have top := x.cls_le_rulings a
  replace q := numLe_add_rulings.1 q α a
  simp only [← h.eq, map_smul, smul_eq_mul, dot_comm α 𝓕.rulings, Nat.cast_pow] at q top ⊢
  replace q : 𝓕.dot α (𝓕.cls fun n => sys (N n) (A n)) ≤ 𝓕.dot α (𝓕.cls (system N B)) + 2 * quotientConst * b / s * 𝓕.dot 𝓕.rulings α :=
    le_of_mul_le_mul_left (q.trans_eq (by field_simp)) (by positivity)
  have p : 0 ≤ 1 / (2 * s ^ 2) * (2 * quotientConst * b / s * 𝓕.dot 𝓕.rulings α) := by
    have := quotientConst_pos; have := x.nonneg; have := a.total_nonneg; positivity
  linear_combination mul_le_mul_of_nonneg_left q (show (0 : ℝ) ≤ 1 - 1 / (2 * s ^ 2) by linarith) + p +
    mul_le_mul_of_nonneg_right big.le (a.dot_nonneg (.cls (system N B))) + mul_le_mul small top (a.dot_nonneg (.cls _)) (by positivity)

variable (thin : Tendsto (fun n => exc (N n) (A n)) 𝓕.𝒰 (𝓝 0)) (b0 : 0 < b)
include thin b0

theorem step (h : HasClass 𝓕 u N B ξ) (le : B ≤ N) (s0 : 0 < s) (cor : Sheaves.corank 𝓕 u N B ≤ 1 + 1 / s ^ 2) (e0 : 0 < e) (e1 : 2 * e ≤ 1 / s ^ 2)
    (near : ∀ᶠ n in 𝓕.𝒰, exc (B n) (A n) ≤ e * u n) : ∃ B' ξ', HasClass 𝓕 u N B' ξ' ∧ B' ≤ N ∧ Sheaves.corank 𝓕 u N B' ≤ 1 + 1 / (2 * s) ^ 2 ∧
      (∀ᶠ n in 𝓕.𝒰, exc (B' n) (A n) ≤ 2 * e * u n) ∧ ξ' ≤ ξ + (9 * b / s) • 𝓕.rulings := by
  have c0 := h.nonneg
  generalize ew : 1 + 1 / (2 * s) ^ 2 = w
  have w0 : 0 < w := by rw [← ew]; positivity
  obtain ⟨y, ey⟩ : ∃ y, b / (4 * b * s) = y := ⟨_, rfl⟩
  obtain ⟨τ, t0, small⟩ := Degree.exists_small (b := 0)
    (fun τ => max (τ - 1) (1 + 3 * y ^ 2 + τ * (10 * (1 + y) ^ 2 + 2) - (1 - τ * (1 + Sheaves.corank 𝓕 u N B)) * w)) (by
      simp only [← ew, ← ey, zero_mul, add_zero, sub_zero, one_mul, max_lt_iff, sub_neg, zero_lt_one, true_and, add_lt_add_iff_left]; field_simp; norm_num)
  simp only [max_lt_iff, sub_neg] at small
  obtain ⟨j, time⟩ := exists_timed x.rational.over (by simpa using thin) t0.le
  obtain ⟨V, box, line⟩ := 𝓕.exists_box_line (a := fun _ => 4 * b * s) fun _ => by positivity
  obtain ⟨ω, ω0, ω1⟩ := exists_pos_mul_lt (div_pos b0 s0) (Sheaves.corank 𝓕 u N B)
  obtain ⟨T, ⟨σ, C, lo, cut⟩, wide⟩ := ((x.hasCut_box box (by positivity) time small.1.le (pow_pos t0 2)).and (eventually_width_le_of_mem _ ω0)).exists
  rw [ey] at lo
  replace lo : 1 - τ - (3 * τ * y ^ 2 + 10 * τ ^ 2 * (1 + y) ^ 2 + τ ^ 2) ≤ σ := by
    linarith [Real.add_one_le_exp (-τ), mul_le_of_le_one_right (show 0 ≤ 3 * τ * y ^ 2 + 10 * τ ^ 2 * (1 + y) ^ 2 + τ ^ 2 by positivity)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 t0.le))]
  obtain ⟨K, k⟩ : ∃ K : ∀ n, Sys (Ω n), ∀ᶠ n in 𝓕.𝒰, Sys.Valued (𝓕.const n) (e / 2 * u n) (T.sys n * V n) (K n) (N n) (B n) ((N ⊓ A ⊔ B) n) ∧
      (K n).rank / (T.sys n * V n).rank / u n - exc (N n) (B n) / u n ∈ Set.Icc (-w) 0 := by
    refine skolem (P := fun n K => Sys.Valued _ _ _ K _ _ _ ∧ K.rank / _ / _ - _ ∈ Set.Icc (-w) 0) |>.1 ?_
    filter_upwards [unit, cut.over, cut.cut (τ ^ 2 / (2 * w / e)) (by positivity), ((cut.share.const_sub 1).add_const (τ ^ 2)).eventually_lt
      (time.time.mul (((time.time.mul (h.tendsto.const_add 1)).const_sub 1).mul_const w)) (by nlinarith [small.2])] with n eu o c lt
    have u0 := h.pos n
    have p := o.pos
    simp only [Sys.rank_sys, eu, Pi.mul_apply] at lt p c
    obtain ⟨K, v, lo, hi⟩ := exists_valued (B := B n) (Y := N n ⊓ A n ⊔ B n) (w := w * u n) (L := 2 * w / e) (𝓕.term n).rich c (h.const n) o.source le_sup_left
      (by positivity) (by positivity) (by rw [eu]; convert mul_lt_mul_of_pos_right lt p using 1 <;> field_simp)
    refine ⟨K, by rwa [show w * u n / (2 * w / e) = e / 2 * u n by field_simp] at v, ?_⟩
    rw [← sub_div, Set.mem_Icc, le_div_iff₀ u0, div_le_iff₀ u0]
    constructor <;> linarith [(le_div_iff₀' p).2 lo, (div_le_iff₀' p).2 hi]
  have ⟨lo, hi⟩ := 𝓕.lim_mem (k.mono fun _ h => h.2)
  have share := (𝓕.tendsto_lim (k.mono fun _ h => h.2)).add h.tendsto
  generalize 𝓕.lim _ = z at lo hi share
  simp only [sub_add_cancel] at share
  have z0 := ge_of_tendsto' (b := 0) share fun n => div_nonneg (div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)) (h.pos n).le
  obtain ⟨B', ξ', h', -, le', cor', ⟨ρ, r1, t⟩, cl⟩ := exists_span_in h le_sup_right (sup_le inf_le_left le) line.roots T.rational (k.mono fun _ h => h.1) share
  have near' : ∀ᶠ n in 𝓕.𝒰, exc (B' n) (A n) ≤ 2 * e * u n := by
    filter_upwards [near, t.eventually_le_const (u := e) (by linarith)] with n a c
    linarith [excess_triangle₄ (B' n) (N n ⊓ A n ⊔ B n) (A n), show exc (B' n) (N n ⊓ A n ⊔ B n) ≤ _ from (div_le_iff₀ (h.pos n)).1 c,
      excess_sup_le₂ (N n ⊓ A n) (B n) (A n), excess_eq_zero₂.2 (inf_le_right : N n ⊓ A n ≤ _)]
  have low : 1 - 2 * e ≤ Sheaves.corank 𝓕 u N B' := ge_of_tendsto h'.tendsto (by
    filter_upwards [near', unit] with n a c using (le_div_iff₀ (h.pos n)).2 (by linarith [excess_triangle₄ (N n) (B' n) (A n)]))
  refine ⟨B', ξ', h', le', by linarith, near', (le_add_of_nonneg_right (Nef.smul z0 (.cls K)).nonneg).trans (cl.trans ?_)⟩
  have pad : 𝓕.cls T.sys ≤ ω • 𝓕.rulings := by
    rw [T.box.cls_eq, rulings, Finset.smul_sum]
    exact Finset.sum_le_sum fun i m => smul_le_smul_of_nonneg_right (wide i m) (𝓕.nef_ruling i).nonneg
  refine (add_le_add le_rfl (smul_le_smul_of_nonneg_left pad c0)).trans ?_
  rw [box.cls_eq, ← Finset.smul_sum, ← rulings, smul_smul, smul_smul, add_assoc, ← add_smul]
  refine add_le_add le_rfl (smul_le_smul_of_nonneg_right ?_ 𝓕.nef_rulings.nonneg)
  calc _ ≤ 2 * (1 / s ^ 2) * (4 * b * s) + b / s := by gcongr; linarith
    _ = _ := by field_simp; norm_num

theorem smaller (h : HasClass 𝓕 u N B ξ) (le : B ≤ N ⊓ A) (s0 : 0 < s) (cor : Sheaves.corank 𝓕 u N B ≤ 1 + 1 / s ^ 2) :
    𝓕.cls (fun n => sys (N n) (A n)) ≼ ξ + (18 * b / s) • 𝓕.rulings := by
  generalize ez : ξ + (18 * b / s) • 𝓕.rulings = ζ
  have all (j : ℕ) : ∀ e > 0, ∃ B ξ, HasClass 𝓕 u N B ξ ∧ B ≤ N ∧ Sheaves.corank 𝓕 u N B ≤ 1 + 1 / (2 ^ j * s) ^ 2 ∧
      (∀ᶠ n in 𝓕.𝒰, exc (B n) (A n) ≤ e * u n) ∧ ξ + (18 * b / (2 ^ j * s)) • 𝓕.rulings ≤ ζ := by
    induction j with intro e e0
    | zero => exact ⟨B, ξ, h, le.trans inf_le_left, by simpa using cor,
        .of_forall fun n => (excess_eq_zero₂.2 ((le n).trans inf_le_right)).trans_le (mul_pos e0 (h.pos n)).le, by simp [ez]⟩
    | succ j ih =>
      obtain ⟨d, d0, lt⟩ := exists_pos_mul_lt (a := min e (1 / (2 ^ j * s) ^ 2)) (by positivity) 2
      obtain ⟨B, ξ, h, le, cor, near, cl⟩ := ih d d0
      obtain ⟨B', ξ', h', le', cor', near', cl'⟩ := step x unit thin b0 h le (by positivity) cor d0 (lt_min_iff.1 lt).2.le near
      rw [pow_succ' 2 j, mul_assoc]
      refine ⟨B', ξ', h', le', cor', near'.mono fun n a => a.trans (mul_le_mul_of_nonneg_right (lt_min_iff.1 lt).1.le (h.pos n).le),
        (add_le_add cl' le_rfl).trans (le_of_eq_of_le ?_ cl)⟩
      rw [add_assoc, ← add_smul]; congr 2; ring
  intro α a
  refine Degree.le_of_small (fun ε => (1 + 2 * ε) * 𝓕.dot α ζ + ε) fun ε ε0 => ?_
  obtain ⟨δ, d0, lsc⟩ := x.rational.semicontinuous a ((1 + 2 * ε) * 𝓕.dot 𝓕.rulings ζ) ε0
  obtain ⟨e, e0, lt⟩ := exists_between (show 0 < min (min ε (1 / 2)) (δ / 12) by positivity)
  simp only [lt_min_iff] at lt
  obtain ⟨j, big⟩ := ((((tendsto_pow_atTop two_ne_zero).comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const s0)).const_div_atTop 1).eventually_lt_const e0).exists
  obtain ⟨B, ξ, h, le, cor, near, cl⟩ := all j e e0
  have low : ∀ᶠ n in 𝓕.𝒰, (1 - e) * u n ≤ exc (N n) (B n) := by filter_upwards [near, unit] with n a c; linarith [excess_triangle₄ (N n) (B n) (A n)]
  have lo : 1 - e ≤ Sheaves.corank 𝓕 u N B := ge_of_tendsto h.tendsto (low.mono fun n => (le_div_iff₀ (h.pos n)).2)
  have y := h.rational (by linarith)
  have bound {α} (a : Nef α) : 𝓕.dot α (𝓕.cls (system N B)) ≤ (1 + 2 * ε) * 𝓕.dot α ζ := by
    have := a.dot_mono ((le_add_of_nonneg_right (Nef.smul (by positivity) 𝓕.nef_rulings).nonneg).trans cl)
    rw [← h.eq, map_smul, smul_eq_mul] at this
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (a.dot_nonneg (.cls _)) (by nlinarith)
  refine (lsc _ y (fun i => (degree_cls y i ▸ (Nef.cls _).degree_le_total i).trans (bound 𝓕.nef_rulings)) ?_).trans (add_le_add (bound a) le_rfl)
  filter_upwards [near, unit, low, x.rational.over, y.over, h.tendsto.eventually_le_const (cor.trans_lt (add_lt_add_right big 1))] with n near unit low o o' hi
  have u0 := h.pos n
  rw [div_le_iff₀ u0] at hi
  have room : 3 * e * u n ≤ δ / 2 * exc (N n) (B n) := by nlinarith [mul_le_mul_of_nonneg_right lt.2.le u0.le, mul_le_mul_of_nonneg_right lt.1.2.le u0.le]
  refine ((Sys.incl_sys (ε := δ / 2) le_rfl ?_ (by rw [sub_self]; exact le_trans (by positivity) room)).covers (𝓕.term n).rich o o').mono (by linarith)
  rw [inf_of_le_right (le n), dist_comm, dist_eq_two_mul_excess]
  linarith [excess_inf_le₂ (B n) (N n) (A n), excess_eq_zero₂.2 (le n), excess_eq_rank_sub_rank_inf₂ (N n) (A n), excess_of_ge₂ (le n)]

theorem both {s : ℕ} (f : ∀ n, 𝓕.field n (A n)) (h : HasClass 𝓕 u N A' ξ) (s0 : 0 < s)
    (near : ∀ᶠ n in 𝓕.𝒰, dist (N n ⊓ A n) (N n ⊓ A' n) ≤ 1 / (2 * s) ^ 2 * u n) :
    𝓕.cls (fun n => sys (N n) (A n)) ≼ ξ + (const * b / (4 * s)) • 𝓕.rulings := by
  have ⟨sub, one⟩ := isSubspace (w := 1) h.pos h.const f (tendsto_const_nhds.congr' (unit.mono fun n e => by simp [e, (h.pos n).ne']))
  have cut {A ξ} (h : HasClass 𝓕 u N A ξ) : HasClass 𝓕 u N (N ⊓ A) ξ := h.congr (fun n => Class.inf _ ((𝓕.term n).le (h.const n)) (h.field n)) (by simp)
  obtain ⟨α, β, a, c, l⟩ := (cut ⟨sub, fun _ => x.rational, rfl⟩).submodular (cut h) inf_le_left inf_le_left
  have p := smaller (s := s) x unit thin b0 a inf_le_left (by positivity) (le_of_tendsto a.tendsto (by
    filter_upwards [unit, near] with n e d
    have : 1 / (2 * s) ^ 2 * u n ≤ 1 / s ^ 2 * u n := by have := h.pos n; gcongr; linarith [s.cast_nonneg (α := ℝ)]
    simp only [Pi.inf_apply]
    rw [div_le_iff₀ (h.pos n), excess_of_ge₂ (inf_le_left.trans inf_le_left)]
    linarith [excess_le_dist₂ (N n ⊓ A n) (N n ⊓ A' n), excess_eq_rank_sub_rank_inf₂ (N n ⊓ A n) (N n ⊓ A' n), excess_eq_rank_sub_rank_inf₂ (N n) (A n)]))
  have q := larger x unit c le_sup_left s0 (lt_of_lt_of_le (b := (1 - 1 / (2 * s) ^ 2 : ℝ)) (by gcongr; linarith [show (0 : ℝ) < s ^ 2 by positivity]) (ge_of_tendsto c.tendsto (by
    filter_upwards [unit, near] with n e d
    simp only [Pi.inf_apply, Pi.sup_apply]
    rw [le_div_iff₀ (h.pos n), excess_of_ge₂ (sup_le inf_le_left inf_le_left), sup_comm]
    linarith [show rk _ - rk _ ≤ _ from (excess_le_dist₂ ..).trans (dist_comm (N n ⊓ A n) _ ▸ d), excess_eq_rank_sub_rank_inf₂ (N n) (A n)])))
  rw [one, one_smul] at l
  exact ((p.add q).add (.of_le l)).congr (by unfold const system; module)

end Move

theorem NormLe.cls_le_smul (x : 𝓕.NormLe (fun n => sys (N n) (A n)) b) (f : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (A' n)) (y : 0 < r → 𝓕.Rational fun n => sys (N n) (A' n))
    (share : Tendsto (fun n => exc (N n) (A' n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 r))
    (move : Tendsto (fun n => dist (N n ⊓ A n) (N n ⊓ A' n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 δ)) :
    𝓕.cls (fun n => sys (N n) (A n)) ≼ r • 𝓕.cls (fun n => sys (N n) (A' n)) + (Move.const * b * √δ) • 𝓕.rulings := by
  have r0 : 0 ≤ r := ge_of_tendsto' share fun _ => div_nonneg (exc_nonneg ..) (exc_nonneg ..)
  suffices h : ∀ c > b, ∀ d > √δ, 𝓕.cls (fun n => sys (N n) (A n)) ≼ r • 𝓕.cls (fun n => sys (N n) (A' n)) + (Move.const * c * d) • 𝓕.rulings from
    numLe_add_rulings.2 fun α a => Degree.le_of_small (fun ε => 𝓕.dot α (r • 𝓕.cls fun n => sys (N n) (A' n)) + Move.const * (b + ε) * (√δ + ε) * 𝓕.dot 𝓕.rulings α)
      fun ε e => numLe_add_rulings.1 (h _ (by linarith) _ (by linarith)) α a
  intro c bc d lt
  have c0 := x.nonneg.trans_lt bc
  have d0 := (Real.sqrt_nonneg δ).trans_lt lt
  have := Move.const_pos
  obtain big | small := le_total (1 / 2) d
  · refine NumLe.weaken (x.cls_le_rulings.trans (.of_le (le_add_of_nonneg_left (Nef.smul r0 (.cls _)).nonneg))) ?_
    calc _ ≤ 4 * c * (1 / 2) := by linarith
      _ ≤ _ := by gcongr; unfold Move.const; linarith [quotientConst_pos]
  obtain ⟨s, s0, lo, hi⟩ : ∃ s : ℕ, 0 < s ∧ 2 * s * d ≤ 1 ∧ 1 ≤ 4 * s * d := by
    have p : 0 < ⌊1 / (2 * d)⌋₊ := Nat.floor_pos.2 ((one_le_div (by positivity)).2 (by linarith))
    refine ⟨_, p, by linarith [(le_div_iff₀ (by positivity)).1 (Nat.floor_le (a := 1 / (2 * d)) (by positivity))], ?_⟩
    nlinarith [(div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one (1 / (2 * d))), (Nat.one_le_cast (α := ℝ)).2 p]
  obtain ⟨Z, z, thin⟩ := 𝓕.exists_thin
  have all (n) : ∃ M B B' : (Ω n).Sub Unit, 𝓕.const n M ∧ 𝓕.field n B ∧ 𝓕.field n B' ∧ 0 < exc M B ∧
      ((sys (N n) (A n)).Over (𝓕.const n) (𝓕.field n) ∧ (Z n).Over (𝓕.const n) (𝓕.field n) ∧ 𝓕.field n (A' n) → sys M B = sys (N n) (A n) * Z n ∧
        sys M B' = sys (N n) (A' n) * Z n ∧ exc M B' / exc M B = exc (N n) (A' n) / exc (N n) (A n) ∧
        dist (M ⊓ B) (M ⊓ B') / exc M B = dist (N n ⊓ A n) (N n ⊓ A' n) / exc (N n) (A n)) := by
    by_cases good : (sys (N n) (A n)).Over (𝓕.const n) (𝓕.field n) ∧ (Z n).Over (𝓕.const n) (𝓕.field n) ∧ 𝓕.field n (A' n)
    swap; exact ⟨⊤, ⊥, ⊥, Class.top _, Class.bot _, Class.bot _, by simp, fun h => (good h).elim⟩
    obtain ⟨S, Q, D, ⟨o, a, a'⟩, q, e, eq⟩ := Cut.exists_apart (Z n) (fun S => On S (N n) ∧ On S (A n) ∧ On S (A' n))
    rw [← eq] at good ⊢
    simp only [Sys.over_sys] at good
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩ := good
    refine ⟨N n ⊓ Q, A n ⊔ D, A' n ⊔ D, Class.inf _ h1 h4, Class.sup _ h2 h5, Class.sup _ h7 h5, ?_⟩
    simp [excess_inf_sup_of_on_compl₂ o a q e, excess_inf_sup_of_on_compl₂ o a' q e, dist_kernel_inf_sup o a a' q e, sys_mul o a q e, sys_mul o a' q e, h3, h6, mul_div_mul_right _ _ h6.ne']
  choose M B B' km fb fb' pos same using all
  replace same := (x.rational.over.and (z.over.and f)).mono same
  have e : ∀ᶠ n in 𝓕.𝒰, ((fun n => sys (N n) (A n)) * Z) n = sys (M n) (B n) := same.mono fun _ h => h.1.symm
  have e' : ∀ᶠ n in 𝓕.𝒰, ((fun n => sys (N n) (A' n)) * Z) n = system M B' n := same.mono fun _ h => h.2.1.symm
  have zero : 𝓕.cls Z = 0 := cls_eq_zero (by simp [z.deg_eq])
  have ⟨sub, cor⟩ := isSubspace pos km fb' (share.congr' (same.mono fun _ h => h.2.2.1.symm))
  have h := Move.both (b := c) (ξ := r • 𝓕.cls fun n => sys (N n) (A' n)) ((Move.normLe_congr (x.mul z.normLe) e).mono (by simpa using bc.le)) (.of_forall fun _ => rfl)
    ((thin fun n => sys (N n) (A n)).congr' (e.mono fun _ h => by simp only [h, Sys.rank_sys])) c0 fb ⟨sub, fun p => ((y (cor ▸ p)).mul z.rational).congr e', by
      obtain rfl | p := r0.eq_or_lt
      · simp [cor]
      · rw [cor, ← cls_congr e', cls_mul (y p) z.rational, zero, add_zero]⟩ s0 (by
    filter_upwards [same, move.eventually_le_const ((Real.sqrt_lt' d0).1 lt)] with n h l
    rw [← div_le_iff₀ (pos n), h.2.2.2, ← one_div_pow]
    exact l.trans (pow_le_pow_left₀ d0.le ((le_div_iff₀' (by positivity)).2 lo) 2))
  rw [← cls_congr e, cls_mul x.rational z.rational, zero, add_zero] at h
  exact h.weaken ((div_le_iff₀ (by positivity)).2 (by nlinarith [mul_pos this c0]))

end
end Maass.Varieties
