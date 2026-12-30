import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

noncomputable section

namespace SteinbergRankThree.Orbits

open Filter Topology Real
open scoped MatrixGroups

def horo (x : ℝ × ℝ) : SL(3, ℝ) := ⟨!![1, x.1, x.2; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

def push (t : ℝ) : SL(3, ℝ) := ⟨!![(exp t ^ 2)⁻¹, 0, 0; 0, exp t, 0; 0, 0, exp t], by simp [Matrix.det_fin_three]; field_simp⟩

def corner (b : SL(3, ℝ)) : ℝ × ℝ := (b.1 0 1, b.1 0 2)

@[simp] theorem corner_horo (x) : corner (horo x) = x := rfl

@[fun_prop] theorem continuous_entry (i j) : Continuous fun b : SL(3, ℝ) => b.1 i j := continuous_subtype_val.matrix_elem i j
@[fun_prop] theorem continuous_corner : Continuous corner := (continuous_entry ..).prodMk (continuous_entry ..)

theorem horo_add (x y) : horo (x + y) = horo x * horo y := Subtype.ext <| by
  rw [Matrix.SpecialLinearGroup.coe_mul]; simp [horo, add_comm]

@[simp] theorem horo_zero : horo 0 = 1 := by simpa using horo_add 0 0
theorem horo_neg (x) : horo (-x) = (horo x)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← horo_add])
theorem horo_comm (x y) : Commute (horo x) (horo y) := by rw [commute_iff_eq, ← horo_add, ← horo_add, add_comm]

theorem conj_push (t) (b : SL(3, ℝ)) : ((push t)⁻¹ * b * push t).1 = !![b.1 0 0, exp t ^ 3 * b.1 0 1, exp t ^ 3 * b.1 0 2;
    b.1 1 0 / exp t ^ 3, b.1 1 1, b.1 1 2; b.1 2 0 / exp t ^ 3, b.1 2 1, b.1 2 2] := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [push] <;> field_simp

theorem push_horo (t x) : (push t)⁻¹ * horo x * push t = horo (exp t ^ 3 • x) := Subtype.ext <| by
  rw [conj_push]; simp [horo]

theorem tendsto_cube : Tendsto (exp · ^ 3) atTop atTop := (tendsto_pow_atTop three_ne_zero).comp tendsto_exp_atTop

theorem tendsto_cocompact_of {f : ℝ → SL(3, ℝ)} {φ : SL(3, ℝ) → ℝ} (c : Continuous φ) (h : Tendsto (fun t => φ (f t)) atTop atTop) :
    Tendsto f atTop (cocompact _) := (tendsto_comap_iff.2 (h.mono_right atTop_le_cocompact)).mono_right (comap_cocompact_le c)

theorem tendsto_push : Tendsto push atTop (cocompact _) := tendsto_cocompact_of (continuous_entry 1 1) tendsto_exp_atTop

theorem tendsto_push_horo {x} (h : x ≠ 0) : Tendsto (fun t => (push t)⁻¹ * horo x * push t) atTop (cocompact _) :=
  tendsto_cocompact_of continuous_corner.norm <| by
    simpa [push_horo, norm_smul] using tendsto_cube.atTop_mul_const (norm_pos_iff.2 h)

theorem tendsto_entries {α : Type*} {l : Filter α} {f : α → SL(3, ℝ)} {b} :
    Tendsto f l (𝓝 b) ↔ ∀ i j, Tendsto (fun a => (f a).1 i j) l (𝓝 (b.1 i j)) :=
  tendsto_subtype_rng.trans (tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds))

theorem exists_stable : ∃ X : SL(3, ℝ) → ℝ × ℝ,
    Tendsto (fun p : SL(3, ℝ) × ℝ => (push p.2)⁻¹ * (horo (X p.1) * p.1) * push p.2) (𝓝 1 ×ˢ atTop) (𝓝 1) := by
  let d (b : SL(3, ℝ)) := b.1 1 1 * b.1 2 2 - b.1 1 2 * b.1 2 1
  let X (b : SL(3, ℝ)) := ((b.1 0 2 * b.1 2 1 - b.1 0 1 * b.1 2 2) / d b, (b.1 0 1 * b.1 1 2 - b.1 0 2 * b.1 1 1) / d b)
  have e (i j) := (continuous_entry i j).tendsto 1
  have m (i j k l) := ((e i j).mul (e k l)).sub ((e i l).mul (e k j))
  have hd : Tendsto d (𝓝 1) (𝓝 1) := by simpa using m 1 1 2 2
  have hX : Tendsto X (𝓝 1) (𝓝 0) := by simpa using! ((m 0 2 2 1).div hd one_ne_zero).prodMk_nhds ((m 0 1 1 2).div hd one_ne_zero)
  have c : Continuous horo := continuous_induced_rng.2 (show Continuous fun x : ℝ × ℝ => !![1, x.1, x.2; 0, 1, 0; 0, 0, 1] by fun_prop)
  have t : Tendsto (fun b => horo (X b) * b) (𝓝 1) (𝓝 1) := by simpa using ((c.tendsto 0).comp hX).mul tendsto_id
  have z : ∀ᶠ b in 𝓝 1, (horo (X b) * b).1 0 1 = 0 ∧ (horo (X b) * b).1 0 2 = 0 := (hd.eventually_ne one_ne_zero).mono fun b n => by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
    constructor <;> simp [horo, X] <;> field_simp <;> simp only [d] <;> ring
  refine ⟨X, tendsto_entries.2 fun i j => ?_⟩
  have k := tendsto_entries.1 (t.comp (tendsto_fst (g := (atTop : Filter ℝ)))) i j
  simp only [conj_push]
  fin_cases i <;> fin_cases j
  · exact k
  · exact tendsto_const_nhds.congr' ((z.prod_inl _).mono fun p h => (mul_eq_zero_of_right _ h.1).symm)
  · exact tendsto_const_nhds.congr' ((z.prod_inl _).mono fun p h => (mul_eq_zero_of_right _ h.2).symm)
  exacts [k.div_atTop (tendsto_cube.comp tendsto_snd), k, k, k.div_atTop (tendsto_cube.comp tendsto_snd), k, k]

def drift (b : SL(3, ℝ)) (x : ℝ × ℝ) : ℝ × ℝ :=
  corner b + (x.1 * (b.1 0 0 - b.1 1 1) - x.2 * b.1 2 1, x.2 * (b.1 0 0 - b.1 2 2) - x.1 * b.1 1 2) - (b.1 1 0 * x.1 + b.1 2 0 * x.2) • x

theorem conj_horo (x) (b : SL(3, ℝ)) : ((horo x)⁻¹ * b * horo x).1 = !![b.1 0 0 - b.1 1 0 * x.1 - b.1 2 0 * x.2, (drift b x).1, (drift b x).2;
    b.1 1 0, b.1 1 1 + b.1 1 0 * x.1, b.1 1 2 + b.1 1 0 * x.2; b.1 2 0, b.1 2 1 + b.1 2 0 * x.1, b.1 2 2 + b.1 2 0 * x.2] := by
  simp only [← horo_neg, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [horo, drift, corner] <;> ring

theorem exists_drift {b : SL(3, ℝ)} {r} (h : ‖corner b‖ < r) (n : b ≠ horo (corner b)) :
    ∃ x, ‖(b.1 1 0, b.1 2 0)‖ * ‖x‖ ^ 2 ≤ 2 * r ∧ ‖drift b x‖ = r := by
  have pos := (norm_nonneg _).trans_lt h
  contrapose! n
  have lt (x) (k : ‖(b.1 1 0, b.1 2 0)‖ * ‖x‖ ^ 2 ≤ 2 * r) : ‖drift b x‖ < r := not_le.1 fun le => by
    obtain ⟨t, m, e⟩ := intermediate_value_Icc (f := fun t : ℝ => ‖drift b (t • x)‖) zero_le_one (by unfold drift; fun_prop)
      (show r ∈ _ from ⟨by simpa [drift, Prod.mk_zero_zero] using h.le, by simpa using le⟩)
    refine n _ (le_trans ?_ k) e
    gcongr
    rw [norm_smul, norm_of_nonneg m.1]; exact mul_le_of_le_one_left (norm_nonneg _) m.2
  have z : ‖(b.1 1 0, b.1 2 0)‖ = 0 := by
    obtain ⟨u, one, e⟩ : ∃ u : ℝ × ℝ, ‖u‖ = 1 ∧ ‖b.1 1 0 * u.1 + b.1 2 0 * u.2‖ = ‖(b.1 1 0, b.1 2 0)‖ :=
      (le_total |b.1 1 0| |b.1 2 0|).elim (fun h => ⟨(0, 1), by simpa⟩) fun h => ⟨(1, 0), by simpa⟩
    by_contra ne
    obtain ⟨t, ht⟩ : ∃ t : ℝ, ‖(b.1 1 0, b.1 2 0)‖ * ‖t‖ ^ 2 = 2 * r :=
      ⟨√(2 * r / ‖(b.1 1 0, b.1 2 0)‖), by rw [norm_of_nonneg (sqrt_nonneg _), sq_sqrt (by positivity), mul_div_cancel₀ _ ne]⟩
    have p := lt (t • u) (by rw [norm_smul, one, mul_one, ht])
    have q := lt (-(t • u)) (by rw [norm_neg, norm_smul, one, mul_one, ht])
    have s : (2 * t ^ 2 * (b.1 1 0 * u.1 + b.1 2 0 * u.2)) • u = corner b - drift b (t • u) + (corner b - drift b (-(t • u))) := by
      ext <;> simp [drift] <;> ring
    have := (congrArg norm s).trans_le (norm_add_le_of_le (norm_sub_le ..) (norm_sub_le ..))
    rw [norm_smul, norm_mul, norm_mul, norm_pow, one, e, norm_two] at this
    linarith
  replace lt (x) := max_lt_iff.1 (lt x (by rw [z]; linarith))
  obtain ⟨z₁, z₂⟩ := Prod.mk_eq_zero.1 (norm_eq_zero.1 z)
  have flat {c d : ℝ} (h : ∀ t, |c + t * d| < r) : d = 0 := by_contra fun n => (h ((r - c) / d)).not_ge (by simp [n, le_abs_self])
  have e₁ : b.1 0 0 - b.1 1 1 = 0 := flat (c := b.1 0 1) fun t => by simpa [drift, corner, z₁, z₂] using (lt (t, 0)).1
  have e₂ : b.1 0 0 - b.1 2 2 = 0 := flat (c := b.1 0 2) fun t => by simpa [drift, corner, z₁, z₂] using (lt (0, t)).2
  have e₃ : b.1 2 1 = 0 := flat (c := b.1 0 1) fun t => by simpa [drift, corner, z₁, z₂] using (lt (0, -t)).1
  have e₄ : b.1 1 2 = 0 := flat (c := b.1 0 2) fun t => by simpa [drift, corner, z₁, z₂] using (lt (-t, 0)).2
  rw [sub_eq_zero] at e₁ e₂
  have one : b.1 0 0 = 1 := (Odd.strictMono_pow (n := 3) (by decide)).injective <| by
    simpa [z₁, z₂, e₃, e₄, ← e₁, ← e₂, pow_succ] using (Matrix.det_fin_three b.1).symm.trans b.2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [horo, corner, z₁, z₂, e₃, e₄, ← e₁, ← e₂, one]

theorem infinite_horo {B : Set SL(3, ℝ)} (c : IsClosed B) (inv : ∀ x, ∀ b ∈ B, (horo x)⁻¹ * b * horo x ∈ B)
    (acc : ∃ᶠ b in 𝓝 1, b ≠ 1 ∧ b ∈ B) : (horo ⁻¹' B).Infinite := by
  refine .of_accPt (x := 0) (accPt_iff_frequently.2 (Metric.nhds_basis_closedBall.frequently_iff.2 fun r pos => by_contra fun no => ?_))
  have small : ∀ᶠ b in 𝓝 1, ‖corner b‖ < r := (continuous_corner.norm.tendsto 1).eventually_lt_const (by simpa [corner])
  have : FirstCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) := inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))
  have : FirstCountableTopology SL(3, ℝ) := Matrix.SpecialLinearGroup.isClosedEmbedding_val.firstCountableTopology
  obtain ⟨b, lim, hb⟩ := exists_seq_forall_of_frequently (acc.and_eventually small)
  choose x le eq using fun n => exists_drift (hb n).2 fun e =>
    no ⟨corner (b n), mem_closedBall_zero_iff.2 (hb n).2.le, fun z => (hb n).1.1 (by rw [e, z, horo_zero]), Set.mem_preimage.2 (e ▸ (hb n).1.2)⟩
  obtain ⟨v, hv, φ, mono, t⟩ := (isCompact_sphere (0 : ℝ × ℝ) r).tendsto_subseq fun n => mem_sphere_zero_iff_norm.2 (eq n)
  have e := tendsto_entries.1 (lim.comp mono.tendsto_atTop)
  let γ (n) := ((b (φ n)).1 1 0, (b (φ n)).1 2 0)
  have z {f g : ℝ × ℝ → ℝ} (p : ∀ x, ‖f x‖ ≤ ‖x‖) (q : ∀ x, ‖g x‖ ≤ ‖x‖) : Tendsto (fun n => f (γ n) * g (x (φ n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => √(‖γ n‖ * (2 * r))) (fun n => (norm_mul_le_of_le (p _) (q _)).trans (le_sqrt_of_sq_le ?_)) ?_
    · rw [mul_pow, sq ‖γ n‖, mul_assoc]; exact mul_le_mul_of_nonneg_left (le _) (norm_nonneg _)
    · simpa [γ] using (((e 1 0).prodMk_nhds (e 2 0)).norm.mul_const (2 * r)).sqrt
  refine no ⟨v, Metric.sphere_subset_closedBall hv, Metric.ne_of_mem_sphere hv pos.ne',
    Set.mem_preimage.2 <| c.mem_of_tendsto (b := atTop) (tendsto_entries.2 fun i j => ?_) (.of_forall fun n => inv (x (φ n)) _ (hb (φ n)).1.2)⟩
  simp only [conj_horo]
  fin_cases i <;> fin_cases j
  · simpa [horo] using ((e 0 0).sub (z norm_fst_le norm_fst_le)).sub (z norm_snd_le norm_snd_le)
  · exact t.fst_nhds
  · exact t.snd_nhds
  · exact e 1 0
  · simpa [horo] using (e 1 1).add (z norm_fst_le norm_fst_le)
  · simpa [horo] using (e 1 2).add (z norm_fst_le norm_snd_le)
  · exact e 2 0
  · simpa [horo] using (e 2 1).add (z norm_snd_le norm_fst_le)
  · simpa [horo] using (e 2 2).add (z norm_snd_le norm_snd_le)

end SteinbergRankThree.Orbits
