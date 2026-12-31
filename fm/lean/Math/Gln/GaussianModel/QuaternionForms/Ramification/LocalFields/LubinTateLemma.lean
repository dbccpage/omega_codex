import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.LubinTateTorsion

noncomputable section
namespace QuaternionForms.Local.Fields
open Filter
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime] {x π π' ε : PadicAlgCl p} {θ : WeilGroup p} {J : Subgroup (WeilGroup p)} {f : ℕ}
  {U : PadicAlgCl p → PadicAlgCl p} {F : IntermediateField ℚ_[p] (PadicAlgCl p)} {r s t u : ℕ → PadicAlgCl p}

def Near (s t : ℕ → 𝕂) : Prop := Tendsto (fun n => s n - t n) atTop (𝓝 0)

theorem Near.trans (h : Near r s) (k : Near s t) : Near r t := by simpa [Near] using h.add k
theorem Near.symm (h : Near r s) : Near s r := by simpa [Near] using h.neg
theorem Near.mono (h : Near r s) (l : ∀ n, ‖t n - u n‖ ≤ ‖r n - s n‖) : Near t u := squeeze_zero_norm l (by simpa using h.norm)
theorem Near.act (h : Near r s) (w : 𝕎) : Near (w • r ·) (w • s ·) := h.mono (by simp)

def step (θ : 𝕎) (f : ℕ) (π π' : 𝕂) (U : 𝕂 → 𝕂) (x : 𝕂) : 𝕂 :=
  π / π' * θ • U (θ⁻¹ • lub f π x) + x ^ (p ^ f - 1) / π' * (θ • U (θ⁻¹ • lub f π x) - U x ^ p ^ f)

variable (b : Base J θ f π) (b' : Base J θ f π') (le : F ≤ fixed J) (stable : ∀ c ∈ F, θ • c ∈ F) (mem : π ∈ F) (mem' : π' ∈ F)
include b b'

theorem Base.ratio : ‖π / π'‖ = 1 := by rw [norm_div, b.norm_eq b'.toUniformiser, div_self b.pos.ne']

include le stable mem mem'

theorem poly_step (h : Poly F U) : Poly F (step θ f π π' U) := by
  have ne := b'.ne
  have small {c} (m : c ∈ F) (l : ‖c‖ < 1) : Poly F fun _ => c / π' :=
    .const (div_mem m mem') (by rw [norm_div, div_le_one b'.pos]; exact b'.max _ (le m) l)
  obtain ⟨V, v, e⟩ : ∃ V, Poly F V ∧ ∀ x, θ • U (θ⁻¹ • lub f π x) = U x ^ p ^ f + π' * V x := by
    induction h with
    | const m l => exact ⟨_, small (sub_mem (stable _ m) (pow_mem m _)) (frobenius_near b.deg l), fun x => by field_simp; ring⟩
    | id => exact ⟨_, (small mem b.lt).mul .id, fun x => by rw [smul_inv_smul, lub]; field_simp⟩
    | add s t h k =>
      obtain ⟨_, h, e⟩ := h; obtain ⟨_, k, j⟩ := k
      refine ⟨_, (h.add k).sub ((small (natCast_mem F p) norm_p_lt).mul (.sum (fun i => ((s.pow i).mul (t.pow (p ^ f - i))).mul
        (.const (natCast_mem F ((p ^ f).choose i / p)) (IsUltrametricDist.norm_natCast_le_one _ _))) (.Ioo 0 (p ^ f)))), fun x => ?_⟩
      simp only [smul_add, e, j, add_pow_prime_pow_eq' hp.1]; field_simp; ring
    | mul s t h k =>
      obtain ⟨_, h, e⟩ := h; obtain ⟨_, k, j⟩ := k
      exact ⟨_, ((h.mul (t.pow (p ^ f))).add (k.mul (s.pow (p ^ f)))).add ((h.mul k).mul (.const mem' b'.lt.le)),
        fun x => by simp only [smul_mul', e, j]; ring⟩
  convert ((small mem b.lt).mul ((h.conj θ stable).comp (poly_lub (f := f) mem b.lt.le))).add ((Poly.id.pow (p ^ f - 1)).mul v) using 2
  simp only [step, e]; field_simp; ring

theorem poly_steps (m : ε ∈ F) (l : ‖ε‖ ≤ 1) (k : ℕ) : Poly F ((step θ f π π')^[k] fun _ => ε) :=
  Function.Iterate.rec _ (.const m l) (fun _ => poly_step b b' le stable mem mem') k

theorem steps_near (m : ε ∈ F) (unit : ‖ε‖ ≤ 1) (k : ℕ) (l : ‖x‖ ≤ ‖π‖ * ‖π‖) :
    ‖(step θ f π π')^[k + 1] (fun _ => ε) x - (step θ f π π')^[k] (fun _ => ε) x‖ ≤ ‖π‖ ^ k * ‖x‖ + ‖π / π' * θ • ε - ε‖ := by
  have P := poly_steps b b' le stable mem mem' m unit
  have sq := mul_le_of_le_one_left b.pos.le b.lt.le
  induction k generalizing x with
  | zero =>
    have := ((P 1).sub (P 0)).near (l.trans (sq.trans b.lt.le)) (y := 0) (by simp)
    exact (norm_le_norm_sub_add _ (π / π' * θ • ε - ε)).trans (by simpa [step, b.pred_ne] using this)
  | succ k ih =>
    have one := l.trans (sq.trans b.lt.le)
    have pw : ‖x ^ (p ^ f - 1)‖ ≤ ‖π‖ * ‖π‖ := by rw [norm_pow]; exact (pow_le_of_le_one (norm_nonneg _) one b.pred_ne).trans l
    have a := (ih (x := θ⁻¹ • lub f π x) (by rw [norm_act]; exact (b.lub_le one).trans l)).trans
      (show _ ≤ ‖π‖ ^ (k + 1) * ‖x‖ + ‖π / π' * θ • ε - ε‖ by
        rw [pow_succ, mul_assoc, norm_act, lub_eq, norm_mul, mul_comm ‖x‖]; gcongr; exact add_le (pw.trans sq) le_rfl)
    have c := (PadicAbsoluteGaloisGroup.norm_pow_sub_le ((P _).le one) ((P _).le one) (p ^ f)).trans (ih l)
    have d : ‖x ^ (p ^ f - 1) / π'‖ ≤ ‖π‖ := by rwa [norm_div, b.norm_eq b'.toUniformiser, div_le_iff₀ b.pos]
    rw [← dist_act θ] at a
    convert sub_le (mul_le (add_le (b.ratio b').le (d.trans b.lt.le)) a) ((norm_mul_le_of_le d c).trans ?_) using 2
    · simp only [Function.iterate_succ_apply']
      generalize (step θ f π π')^[k] (fun _ => ε) = U
      conv_lhs => rw [step.eq_1 θ f π π' U x]; rw [step]
      ring
    · have := mul_le_of_le_one_left (norm_nonneg (π / π' * θ • ε - ε)) b.lt.le
      rw [pow_succ]; linarith

theorem exists_hom {ε : ℕ → 𝕂} (int : ∀ n, ε n ∈ F ∧ ‖ε n‖ ≤ 1) (lim : Near (π / π' * θ • ε ·) ε) (m : ℕ) :
    ∃ n t, Mult f π m t (ε n) ∧ ∀ x, Tors f π m x → Tors f π' m (t x) ∧ lub f π' (t x) = θ • t (θ⁻¹ • lub f π x) ∧
      ∀ w : 𝕎, (∀ c ∈ F, w • c = c) → t (w • x) = w • t x := by
  let U (n k : ℕ) := (step θ f π π')^[k] fun _ => ε n
  have P (n k) : Poly F (U n k) := poly_steps b b' le stable mem mem' (int n).1 (int n).2 k
  let T (x n) := x * U n n x
  have bound {x} (l : ‖x‖ < 1) (n) : ‖T x n‖ ≤ 1 := mul_le l.le ((P n n).le l.le)
  have eqn {x} (l : ‖x‖ < 1) : Near (fun n => θ • T (θ⁻¹ • lub f π x) n) fun n => lub f π' (T x n) := by
    have : Near (fun n => U n (n + 1) x) fun n => U n n x := Poly.vitali (fun n => (P n (n + 1)).sub (P n n)) (mul_ne_zero b.ne b.ne)
      ((mul_le b.lt.le le_rfl).trans_lt b.lt) (fun a l => squeeze_zero_norm (fun n => steps_near b b' le stable mem mem' (int n).1 (int n).2 n
        (by simpa using l)) (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one b.pos.le b.lt).mul_const ‖a‖).add lim.norm)) l
    refine this.mono fun n => ?_
    convert mul_le (mul_le b'.lt.le l.le) (le_refl ‖U n (n + 1) x - U n n x‖) using 2
    rw [show U n (n + 1) = step θ f π π' (U n n) from Function.iterate_succ_apply' _ _ _]
    simp only [T, step, smul_mul', smul_inv_smul]
    generalize θ • U n n _ = c
    have := b'.ne
    simp only [lub, mul_pow, ← mul_pow_sub_one (pow_ne_zero f hp.1.ne_zero) x]; field_simp; ring
  have root {x} (h : Tors f π m x) : Near (fun n => (lub f π')^[m] (T x n)) fun _ => 0 := by
    induction m generalizing x with
    | zero => simp [Near, T, show x = 0 from h]
    | succ m ih =>
      have k := Tors.fix (m := m) (x := lub f π x) h b.fix'
      refine ((eqn (b.tors_lt h)).mono fun n => (b'.poly.iterate m).near (by rw [norm_act]; exact bound (b.tors_lt k) n)
        (b'.poly.le (bound (b.tors_lt h) n))).symm.trans ?_
      simpa only [smul_iterate, b'.fix, smul_zero] using (ih k).act θ
  obtain ⟨S, hS, -⟩ := b.exists_tors m
  obtain ⟨S', hS', -, prod, -⟩ := b'.exists_tors m
  have zero := (hS' 0).2 tors_zero
  choose ρ into min using fun y => S'.exists_min_image (‖y - ·‖) ⟨0, zero⟩
  have tors (y) := (hS' _).1 (into y)
  have near {x} (h : Tors f π m x) : Near (fun n => ρ (T x n)) (T x) := .symm <| NormedAddGroup.tendsto_nhds_zero.2 fun r pos =>
    (NormedAddGroup.tendsto_nhds_zero.1 (root h) _ (pow_pos pos S'.card)).mono fun n l => lt_of_pow_lt_pow_left₀ S'.card pos.le <| by
      refine lt_of_le_of_lt ?_ l
      simp only [sub_zero, prod, norm_prod, ← Finset.prod_const]; gcongr with a k; exact min _ a k
  have rigid {s t : ℕ → 𝕂} (h : Near s t) (a : ∀ n, Tors f π' m (s n)) (c : ∀ n, Tors f π' m (t n)) : ∀ᶠ n in atTop, s n = t n :=
    let ⟨r, pos, sep⟩ := exists_separation S'
    (NormedAddGroup.tendsto_nhds_zero.1 h r pos).mono fun n l => sep _ ((hS' _).2 (a n)) _ ((hS' _).2 (c n)) l.le
  have A := Poly.lagrange (S := S.filter (0 < ‖·‖)) (t := fun n x => (ρ (T x n) - T x n) / x)
    (fun x k => (b.tors_lt ((hS x).1 (S.mem_of_mem_filter _ k))).le) (pow_ne_zero m b.ne)
    fun x k => by simpa using (near ((hS x).1 (S.mem_of_mem_filter _ k))).div_const x
  have B := S.eventually_all.2 fun x k => have h := (hS x).1 k
    rigid (((near h).mono fun n => b'.poly.near (b'.tors_lt (tors (T x n))).le (bound (b.tors_lt h) n)).trans
      (((near (h.lub.fix b.fix')).act θ).trans (eqn (b.tors_lt h))).symm) (fun _ => (tors _).lub) fun _ => (tors _).fix b'.fix
  obtain ⟨r, pos, sep⟩ := exists_separation S'
  have C := S.eventually_all.2 fun x k => NormedAddGroup.tendsto_nhds_zero.1 (near ((hS x).1 k)) r pos
  obtain ⟨n, ⟨Q, q, e⟩, B, C, D⟩ := (A.and (B.and (C.and (NormedAddGroup.tendsto_nhds_zero.1 lim _ (pow_pos b.pos m))))).exists
  simp only [Finset.mem_filter, hS] at e B C
  refine ⟨n, fun x => ρ (T x n), ⟨_, (P n n).top.add ((Poly.const (F := ⊤) trivial (pow_le b.lt.le m)).mul q), ?_, fun x h => ?_⟩,
    fun x h => ⟨tors _, B x h, fun w k => sep _ (into _) _ ((hS' _).2 ((tors _).fix (k _ mem'))) (near_le (C _ (h.fix (k _ mem))).le ?_)⟩⟩
  · rw [add_sub_right_comm]
    refine add_le ?_ (mul_le' (norm_pow _ _).le (q.le (by simp)))
    suffices ∀ k, ‖U n k 0 - ε n‖ ≤ ‖π‖ ^ m from this n
    intro k
    induction k with
    | zero => simp [U]
    | succ k ih => exact near_le ((steps_near b b' le stable mem mem' (int n).1 (int n).2 k (by rw [norm_zero]; positivity)).trans (by simpa using D.le)) ih
  · by_cases z : x = 0
    · simpa [z, T] using min 0 0 zero
    have := e x ⟨h, norm_pos_iff.2 z⟩
    rw [div_eq_iff z] at this; linear_combination this
  · rw [show T (w • x) n = w • T x n from (Poly.id.mul (P n n)).smul k x, dist_act]; exact rev_le (C x h).le

end QuaternionForms.Local.Fields
