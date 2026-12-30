import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints

noncomputable section
namespace RankTwoForms.Congruence.Rows
open Lattices Filter Topology MeasureTheory Finset

theorem exists_centre {P : Type*} (w : Weight P) [w.IsMean] {W : P → ℝ} {H : ℝ} (b : Bdd W) (h : 0 ≤ H) : ∃ t, (w fun z => clip H (W z + t)) = 0 :=
  have ⟨C, b⟩ := b
  mem_range_of_exists_le_of_exists_ge (LipschitzWith.mk_one fun s t => w.abs_sub_le_const fun z => by rw [Real.dist_eq]; grind [clip]).continuous
    ⟨-C, w.le_const fun z => by have := b z; grind [clip]⟩ ⟨C, w.nonneg fun z => by have := b z; grind [clip]⟩

theorem small_of_columns {p : RayPrime} {R a b c x : ℝ} {f φ : G → ℝ} (m : Measurable f) (e : ∀ g (a : FldInt), f (g * slide (a : Adele)) = f g)
    (e' : ∀ g (a : FldInt), φ (g * slide (a : Adele)) = φ g) (A : Small R a fun g => |f g - φ g|) (B : Small R b fun g => (∑ i ∈ range p, |f (g * slide (i * p.inv)) - f g|) / p)
    (C : Small R c fun g => |(∑ i ∈ range p, φ (g * slide (i * p.inv))) / p - x|) : Small R (a + b + c) fun g => |f g - x| := by
  have z := p.2.pos
  have s (θ : Adele) : Small R a fun g => |f (g * slide θ) - φ (g * slide θ)| :=
    ⟨A.1.comp (measurable_mul_const _), A.2.comp _, by simp, (integral_mul_lower (by simp [e, e']) R θ A.1 A.2).trans_le A.le⟩
  refine (((((Small.sum (range p) fun i _ => s (i * p.inv)).const_mul (C := (p : ℝ)⁻¹) (by simp)).add B).add C).mono (by simp [z.ne'])).of_le (by simp)
    fun g => (abs_sub_le ..).trans (add_le_add ?_ le_rfl)
  rw [show f g - _ = (∑ i ∈ range p, (f g - φ (g * slide (i * p.inv)))) / p by simp [sub_div, z.ne'], abs_div, Nat.abs_cast, inv_mul_eq_div, ← add_div,
    ← sum_add_distrib]
  grw [abs_sum_le_sum_abs]
  gcongr; grind

instance : Tightness where
  out C ε e := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((8 * C + 8) / ε)] with H h l
    filter_upwards [eventually_columns (ε := ε / 4) (by positivity)] with p col 𝒰 W u m b per k
    obtain ⟨t, z⟩ := exists_centre (mean 𝒰) b h.le
    let f g := clip H (W g + t)
    have : Measurable f := by fun_prop
    have : Bdd f := bounded_clip₂ ..
    suffices s : (mean 𝒰 fun g => |f g|) ≤ ε * H from ⟨t, le_of_mul_le_mul_right
      (le_trans (by rw [← Weight.mul_const]; exact Weight.mono _ fun g => by rw [ite_mul]; grind [clip]) s) h⟩
    refine (eventually_const (f := (𝒰 : Filter ℝ))).1 ?_
    filter_upwards [(k t).1, eventually_small u (fun _ => by positivity) (lt_of_le_of_lt (k t).2 (lt_add_one C)), u col, u (eventually_gt_atTop 0),
      (tendsto_mean u f).eventually (eventually_abs_sub_lt _ one_pos), (tendsto_mean u (|f ·|)).eventually_const_le (sub_one_lt _)]
      with R ⟨φ, n, d, a⟩ B c r x y
    have := isProbability_box (c := 0) r one_pos
    have A : Small R C fun g => |f g - clip H (φ g)| :=
      .of_le ⟨by fun_prop, by fun_prop, by simp, a⟩ (by simp) fun g => by have := abs_clip_le h.le (W g + t); grind [clip]
    have s := small_of_columns ‹_› (by simp [f, per]) (fun g => by simpa using congrArg (clip H <| φ ·) (mk_mul_slide g 1)) A B
      (c (clip H <| φ ·) H (by fun_prop) fun _ => abs_clip_le h.le _)
    generalize ∫ Λ, clip H (φ Λ) = v at s
    have i := s.abs_integral_sub
    have j := ((s.add (.const R (abs_nonneg v))).of_le (f := (|f ·|)) (by simp) fun g => by grind).le
    rw [integral_const, probReal_univ, one_smul] at i
    rw [div_le_iff₀ e] at l
    rw [show mean 𝒰 f = 0 from z] at x
    grind only [= abs.eq_1, = max_def]

end RankTwoForms.Congruence.Rows
