import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Defs
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.SubsheafClassRules

noncomputable section
namespace RankTwoForms.Label
open GaussianFoundations GaussianFoundations.Galois Maass Surf Algebraicity₂ Finset
open scoped RealInnerProductSpace

variable {K F : Ground} {e : K.Hom F} {Q : Residue e} {ι : Type} [Fintype ι] {f : ι → K.S.Prim} {w w' : ι → ℝ}

theorem dot_comb (o : Orthonormal ℝ f) : dot (comb f w) (comb f w') = -2 * ∑ i, w i * w' i := by
  simp [comb, dot, o.inner_sum]

theorem Leaves.dot_comb {ξ W θ} (h : Leaves ξ f W θ) : dot ξ (comb f w) = 0 := by simp [comb, dot, inner_sum, inner_smul_right, h.orth]

theorem norm_comb_le (o : Orthonormal ℝ f) {W} (h : ∀ i, |w i| ≤ W) : ‖comb f w‖ ≤ Fintype.card ι * W := by
  simpa [comb] using norm_sum_le_of_le univ fun i _ => (by simpa [norm_smul, o.1 i] using h i : ‖w i • f i‖ ≤ W)

theorem dot_le_of_near (e : K.Hom F) {x χ M' : K.S.SystemClass₂} (n : Nef x) (l : x ≼ χ) (m : Nef M') (M) :
    dot M (e.cl x) ≤ dot M (e.cl χ) + 12 * (‖M - e.cl M'‖ * ‖χ‖) := by
  have c (i) := (l.fst i).trans (fst_le_norm χ i)
  have h := (le_abs_self _).trans (abs_dot_le (M - e.cl M') (e.cl (x - χ)))
  have : ‖x - χ‖ ≤ 3 * ‖χ‖ := by linarith [norm_sub_le x χ, n.norm_le, c 0, c 1]
  grw [norm_cl, this] at h
  simp only [map_sub, dot_sub_left, dot_sub_right, IsChange.dot_cl] at h
  linarith [l.dot m]

namespace Term
variable {b : ℕ} {Λ : ℝ} {ξ : F.S.SystemClass₂} (T : Term Q b Λ ξ)

def null : F.S.SystemClass₂ := ξ + T.θ • (1, 0) - comb (e.prim ∘ T.f) fun _ => b ^ 4 + 2⁻¹

def bitGroupDifference (p : Fin b) (s : Bool) (i : Fin b × Bool) : ℝ := if i.1 = p then if i.2 = s then b ^ 2 else -b ^ 2 else 0

def bit (p : Fin b) (s : Bool) : F.S.SystemClass₂ := T.null + (1, 0) + comb (e.prim ∘ T.f) (bitGroupDifference p s)

theorem orth (i : K.Hom F) : Orthonormal ℝ (i.prim ∘ T.f) := T.orthonormal.comp_linearIsometry _

variable (big : (100 : ℝ) ≤ b)
include big

theorem bounds : (1 : ℝ) ≤ b ^ 2 ∧ (b : ℝ) ^ 2 ≤ b ^ 4 ∧ b * 2 * (2 * b ^ 4) ≤ T.D ∧ 3 * b ^ 4 ≤ T.D ∧ 2 * b ≤ T.D ∧ T.θ ≤ 1 := by
  have o : (1 : ℝ) ≤ b := by linarith
  have p {m n : ℕ} (h : m ≤ n) := pow_le_pow_right₀ o h
  have : 100 * b ^ 5 ≤ T.D := by grw [← T.large, pow_succ' _ 5, big]
  have := p (show 1 ≤ 5 by simp)
  refine ⟨one_le_pow₀ o, p (by simp), by linarith, by linarith [p (show 4 ≤ 5 by simp)], by linarith, by nlinarith [T.small]⟩

include T in
theorem le_degree : 2 * b ^ 4 ≤ ξ.1 0 + ξ.1 1 := by
  refine le_of_sq_le_sq ?_ (add_nonneg (T.far.nef.fst_nonneg 0) (T.far.nef.fst_nonneg 1))
  have h := (abs_le.1 T.square).1
  have : ((b : ℝ) ^ 4) ^ 2 + (b ^ 4 + 1) ^ 2 ≤ used b := le_mul_of_one_le_left (by positivity) (by linarith)
  rw [dot_self] at h
  nlinarith [sq_nonneg (ξ.1 0 - ξ.1 1), sq_nonneg ‖ξ.2‖, sq_nonneg ((b : ℝ) ^ 4), sq_nonneg ((b : ℝ) ^ 2)]

theorem nef_mean {N : Ground} {ξ' : N.S.SystemClass₂} {f : Fin b × Bool → _} (h : Leaves ξ' f T.D T.θ) (l : 2 * used b - 1 ≤ dot ξ' ξ') :
    Nef (ξ' + T.θ • (1, 0) - comb f fun _ => b ^ 4 + 2⁻¹) := by
  have := T.bounds big
  simpa only [zero_add] using h.out (w := fun _ => b ^ 4 + 2⁻¹) (fun _ => ⟨by positivity, by linarith⟩) le_rfl (by simp [used] at l ⊢; linarith)

theorem nef_null : Nef T.null := T.nef_mean big T.far (by linarith [(abs_le.1 T.square).1])

theorem nef_bit (p s) : Nef (T.bit p s) := by
  have := T.bounds big
  convert T.far.out (w := fun i => b ^ 4 + 2⁻¹ - bitGroupDifference p s i) (fun i => ?_) zero_le_one ?_ using 1
  · ext <;> simp [bit, null, comb, sub_smul]
    · ring
    · abel
  · unfold bitGroupDifference; split_ifs <;> constructor <;> linarith
  · have this (q) : ∑ t, (b ^ 4 + 2⁻¹ - bitGroupDifference p s (q, t)) ^ 2 = 2 * (b ^ 4 + 2⁻¹ : ℝ) ^ 2 + if q = p then 2 * (b : ℝ) ^ 4 else 0 := by
      by_cases h : q = p <;> cases s <;> simp [bitGroupDifference, h] <;> ring
    have h := (abs_le.1 T.square).1
    simp only [Fintype.sum_prod_type, this, sum_add_distrib]
    simp [used] at h ⊢
    linarith [T.le_degree big]

omit big in
theorem degree_le (α : F.S.SystemClass₂) : α.1 0 + α.1 1 ≤ 2 * ‖α‖ := by linarith [fst_le_norm α 0, fst_le_norm α 1]

theorem norm_null : ‖T.null‖ ∈ Set.Icc 2 (3 * ‖ξ‖) := by
  have e : T.null.1 0 + T.null.1 1 = ξ.1 0 + ξ.1 1 + 2 * T.θ := by simp [null, comb]; ring
  have := T.bounds big
  constructor <;> nlinarith [(T.nef_null big).norm_le, degree_le ξ, degree_le T.null, T.le_degree big, T.nonneg]

theorem norm_bit (p s) : ‖T.bit p s‖ ≤ 4 * T.D := by
  have := (T.nef_bit big p s).norm_le
  have e : (T.bit p s).1 0 + (T.bit p s).1 1 = ξ.1 0 + ξ.1 1 + 2 * T.θ + 2 := by simp [bit, null, comb]; ring
  linarith [degree_le ξ, T.bounds big, T.norm_le]

theorem norm_sum_sub (y : Fin b → Bool) : ‖∑ p, T.d (p, y p) - comb T.f (selects y ·)‖ ≤ T.θ := by
  have : comb T.f (selects y ·) = ∑ p, (0, T.f (p, y p)) := by
    ext : 1 <;> simp [comb, Prod.fst_sum, Prod.snd_sum, Fintype.sum_prod_type, selects, -Fintype.univ_bool]
  rw [this, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun p _ => (le_div_iff₀' (by linarith)).2 (T.near_le _)).trans_eq ?_
  simp; field_simp

theorem norm_sum (y : Fin b → Bool) : ‖∑ p, T.d (p, y p)‖ ≤ 2 * b := by
  refine (norm_sum_le_of_le (n := fun _ => 2) _ fun p _ => ?_).trans_eq (by simp [mul_comm])
  have := norm_le_insert' (T.d (p, y p)) (0, T.f (p, y p))
  rw [show ‖((0, T.f (p, y p)) : K.S.SystemClass₂)‖ = 1 by simp [T.orthonormal.1 _]] at this
  nlinarith [T.near_le (p, y p), T.bounds big]

theorem dot_source {M : F.S.SystemClass₂} (m : ‖M‖ ≤ 4 * T.D) (y) :
    |T.ν⁻¹ * dot M (T.A.cls e T.A.whole - T.A.cls e (T.A.source y)) - dot M (comb (e.prim ∘ T.f) (selects y ·))| ≤ 16 := by
  have h := abs_dot_le M (e.cl (∑ p, T.d (p, y p) - comb T.f (selects y ·)))
  have := T.nonneg
  grw [norm_cl, T.norm_sum_sub big, m, map_sub, dot_sub_right, cl_comb] at h
  simp only [Ideals.cls, T.source, map_sub, sub_sub_cancel, map_smul, dot_smul_right, inv_mul_cancel_left₀ T.unit_pos.ne']
  linarith [T.small]

omit big in
theorem dot_null (w) : dot T.null (comb (e.prim ∘ T.f) w) = -2 * (b ^ 4 + 2⁻¹) * -∑ i, w i := by
  simp only [null, dot_sub_left, dot_add_left, dot_smul_left, T.far.dot_comb, dot_comb (T.orth e), ← mul_sum]
  simp [comb, mul_assoc]

omit big in
theorem sum_selects (y : Fin b → Bool) (w : _ → ℝ) : ∑ i, w i * selects y i = ∑ p, w (p, y p) := by
  simp [Fintype.sum_prod_type, selects, -Fintype.univ_bool]

omit big in
theorem dot_selects (y) : dot T.null (comb (e.prim ∘ T.f) (selects y ·)) = 2 * (b ^ 4 + 2⁻¹) * b := by
  have := sum_selects y 1
  simp_all [T.dot_null]

omit big in
theorem dot_bit (p s y) : dot (T.bit p s) (comb (e.prim ∘ T.f) (selects y ·)) =
    2 * (b ^ 4 + 2⁻¹) * b + 2 * b ^ 2 - 4 * b ^ 2 * if y p = s then 1 else 0 := by
  simp only [bit, dot_add_left, T.dot_selects, dot_comb (T.orth e), sum_selects]
  by_cases h : y p = s <;> simp [comb, bitGroupDifference, h]; ring

theorem dot_far_near_class_le (y) {x : Q.N.S.SystemClass₂} (n : Nef x) {r : ℝ} (p : 0 ≤ r)
    (l : x ≼ r • (T.A.cls Q.base T.A.whole + T.ν • (T.ξ' + T.θ • (1, 0) - comb (Q.base.prim ∘ T.f) fun i => b ^ 4 + selects T.y₀ i + selects y i))) :
    dot (Q.far.cl T.null) (Q.near.cl x) ≤ r * (dot T.null (T.A.cls e (T.A.source y)) + T.ν * (2 * b)) := by
  have B := T.bounds big
  have ν := T.unit_pos
  have θ := T.nonneg
  have comm (α) : Q.near.cl (Q.base.cl α) = Q.far.cl (e.cl α) := by rw [← Ground.Hom.cl_comp, Q.comm, Ground.Hom.cl_comp]
  let δ := Q.far.cl ξ - Q.near.cl T.ξ'
  have move (w) : Q.near.cl (T.ξ' + T.θ • (1, 0) - comb (Q.base.prim ∘ T.f) w) = Q.far.cl (ξ + T.θ • (1, 0) - comb (e.prim ∘ T.f) w) - δ := by
    simp only [← cl_comb, map_sub, map_add, map_smul, comm, cl_rulings, δ]; abel
  set χ := ξ + T.θ • (1, 0) - comb (e.prim ∘ T.f) fun i => b ^ 4 + selects T.y₀ i + selects y i with hχ
  have close : ‖δ‖ * T.D' ≤ 1 := T.close
  have main : dot T.null χ + 2 * (b ^ 4 + 2⁻¹) * b ≤ b + 7 := by
    have s (y) := sum_selects (b := b) y 1
    rw [hχ, dot_sub_right, T.dot_null, dot_add_right, dot_comm _ ξ, null, dot_sub_right, T.far.dot_comb]
    have h := (abs_le.1 T.square).2
    have : T.θ * (ξ.1 0 + ξ.1 1) ≤ 2 := by grw [degree_le, T.norm_le]; linarith [T.small]
    simp only [Pi.one_apply, one_mul] at s
    simp [sum_add_distrib, s, comb, used] at h ⊢
    nlinarith
  have size : ‖χ‖ ≤ 3 * T.D := by
    have := norm_comb_le (T.orth e) (w := fun i => b ^ 4 + selects T.y₀ i + selects y i) (W := 2 * b ^ 4) fun i => by
      rw [abs_of_nonneg (by positivity)]; unfold selects; split_ifs <;> push_cast <;> nlinarith
    grw [hχ, norm_sub_le, norm_add_le, this, T.norm_le, norm_smul]
    simp [abs_of_nonneg θ]
    linarith
  have src := (abs_le.1 (T.dot_source big (M := T.null) (by linarith [(T.norm_null big).2, T.norm_le]) y)).2
  rw [T.dot_selects, sub_le_iff_le_add, inv_mul_le_iff₀ ν, dot_sub_right] at src
  have h := dot_le_of_near Q.near n l (T.nef_mean big T.near T.square') (Q.far.cl T.null)
  rw [← norm_cl Q.near (r • _), map_smul, map_add Q.near.cl (T.A.cls ..), map_smul, move, move, ← hχ, Ideals.cls, comm, ← Ideals.cls, ← null, sub_sub_cancel] at h
  have d : ‖δ‖ ≤ T.D' := by nlinarith [T.le, norm_nonneg δ]
  have : ‖r • (Q.far.cl (T.A.cls e T.A.whole) + T.ν • (Q.far.cl χ - δ))‖ ≤ r * T.ν * (5 * T.D') := by
    grw [norm_smul, norm_add_le, norm_smul, norm_sub_le, Ideals.cls, norm_cl, norm_cl, norm_cl, T.whole_le, size, d, T.le, Real.norm_of_nonneg ν.le, Real.norm_of_nonneg p]
    linarith
  grw [this] at h
  have k := (neg_le_abs _).trans (abs_dot_le (Q.far.cl T.null) δ)
  grw [norm_cl, (T.norm_null big).2, T.norm_le, T.le] at k
  simp only [dot_smul_right, dot_add_right, dot_sub_right _ δ, IsChange.dot_cl] at h
  have : dot T.null χ + 2 * (b ^ 4 + 2⁻¹) * b + 16 - dot (Q.far.cl T.null) δ + 60 * (‖δ‖ * T.D') ≤ 2 * b := by linarith
  linarith [mul_le_mul_of_nonneg_left this (mul_nonneg p ν.le), mul_le_mul_of_nonneg_left src p]

theorem nonempty_labels (T : Term Q b Λ ξ) {β : Type} (j : β ↪ Fin b) {P : F.S.Prim} {C : ℕ} {σ η : ℝ} (σ0 : 0 ≤ σ) (snd : ξ.2 = σ • P) (norm : 3 * ‖ξ‖ ≤ C * σ)
    (le : (b : ℝ)⁻¹ ≤ η) (price : Λ ≤ η⁻¹ ^ C) : Nonempty (Labels Q P C η β) := by
  have ν := T.unit_pos
  have b0 : (0 : ℝ) < b := by linarith
  have η0 := (inv_pos.2 b0).trans_le le
  let x (y : β → Bool) := Function.extend j y T.y₀
  have x₀ : x (T.y₀ ∘ j) = T.y₀ := funext fun p => by
    by_cases h : ∃ a, j a = p
    · obtain ⟨a, rfl⟩ := h; exact j.injective.extend_apply ..
    · exact Function.extend_apply' _ _ _ h
  obtain ⟨κ, κ0, one⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * (4 * b ^ 2) = 1 := ⟨_, by positivity, inv_mul_cancel₀ (by positivity)⟩
  have two : κ * (4 * b) ≤ η := (eq_inv_of_mul_eq_one_left (by linarith)).trans_le le
  have few : κ * 32 ≤ η := by nlinarith
  have c0 : 0 ≤ κ * T.ν⁻¹ := by positivity
  have diff {M} (m : ‖M‖ ≤ 4 * T.D) (y y') : dot ((κ * T.ν⁻¹) • M) (T.A.cls e (T.A.source y) - T.A.cls e (T.A.source y')) ≤
      κ * (dot M (comb (e.prim ∘ T.f) (selects y' ·)) - dot M (comb (e.prim ∘ T.f) (selects y ·)) + 32) := by
    rw [dot_smul_left, mul_assoc]
    gcongr κ * ?_
    have h := abs_le.1 (T.dot_source big m y)
    have h' := abs_le.1 (T.dot_source big m y')
    simp only [dot_sub_right] at h h' ⊢
    linarith
  let m := T.multiplied
  obtain ⟨M, B, μ, o, oM, oB, μ1, μ2, full, hull⟩ := m.smooth
  refine ⟨{ T.A with
    source y := T.A.source (x y), const _ := T.A.const _, least_le _ := T.A.least_le _, le_whole _ := T.A.le_whole _
    M := (κ * T.ν⁻¹) • T.null, bit p s := (κ * T.ν⁻¹) • T.bit (j p) s, nef := (T.nef_null big).smul c0, nef_bit _ _ := (T.nef_bit big _ _).smul c0
    y₀ := T.y₀ ∘ j, φ y := m.φ (x y), subsheaf _ := m.subsheaf _, sites := m.sites, on_φ _ := m.on_φ _
    off := ⟨m.off.1, m.off.2.1, m.off.2.2.1, fun _ => m.off.2.2.2 _⟩
    smooth := ⟨M, B, μ, o, oM, oB, μ1, μ2.trans price, by nlinarith, fun _ => (hull _).trans (by have := exc_nonneg M B; gcongr)⟩
    meets := ⟨κ * T.ν⁻¹ * σ, -(κ * T.ν⁻¹) • (comb T.f fun _ => b ^ 4 + 2⁻¹).2, ?_, ?_⟩
    level y y' := ?_, gain p s y y' := ?_, rest p y := ?_, cheap y := ?_ }⟩
  · grw [norm_smul, Real.norm_of_nonneg c0, (T.norm_null big).2, norm]; linarith
  · refine (norm_eq_zero.2 ?_).trans_le (by positivity)
    simp only [null, ← cl_comb]
    simp [snd]
    module
  · refine (diff (by linarith [(T.norm_null big).2, T.norm_le, norm_nonneg ξ]) _ _).trans ?_
    simpa [T.dot_selects]
  · have h := diff (T.norm_bit big (j p) s) (x y') (x y)
    simp only [T.dot_bit, x, j.injective.extend_apply, dot_sub_right, Ideals.cls] at h ⊢
    split_ifs at h ⊢ <;> linarith
  · have R : (κ * T.ν⁻¹) • T.bit (j p) true + (κ * T.ν⁻¹) • T.bit (j p) false - (2 : ℝ) • (κ * T.ν⁻¹) • T.null = (κ * T.ν⁻¹ * 2) • (1, 0) := by
      have : comb (e.prim ∘ T.f) (bitGroupDifference (j p) false) = -comb (e.prim ∘ T.f) (bitGroupDifference (j p) true) := by
        simp [comb, bitGroupDifference, Fintype.sum_prod_type, add_comm]
      simp only [bit, this]; module
    have n : ‖((κ * T.ν⁻¹ * 2) • (1, 0) : F.S.SystemClass₂)‖ = κ * T.ν⁻¹ * 2 := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; simp
    have k (y : Fin b → Bool) : κ * T.ν⁻¹ * 2 * ‖e.cl (T.ν • ∑ p, T.d (p, y p))‖ ≤ η := by
      grw [norm_cl, norm_smul, Real.norm_of_nonneg ν.le, T.norm_sum big, ← two]
      exact le_of_eq (by field_simp; ring)
    simp only [R, n, Ideals.cls, ← map_sub, T.source, T.least, sub_sub_cancel, sub_sub_sub_cancel_left]
    refine ⟨?_, le_of_eq_of_le ?_ (k (!x y ·)), by grw [norm_fst_le, k], by simpa using η0.le⟩
    · rw [norm_smul, Real.norm_of_nonneg c0]; gcongr; exact (T.norm_null big).1
    · rw [← smul_sub, Fintype.sum_prod_type, ← sum_sub_distrib]
      congr 5 with q : 1
      cases x y q <;> simp
  · have h := T.dot_far_near_class_le big (x y) (nef_poles _) (exc_nonneg ..) (m.poles (x y))
    simp only [x₀, map_smul, dot_smul_left, Ideals.cls] at h ⊢
    have := exc_nonneg T.A.whole T.A.kernel
    grw [h, mul_left_comm, mul_add]
    gcongr
    rw [mul_assoc, inv_mul_cancel_left₀ ν.ne']
    nlinarith

end Term
end RankTwoForms.Label
