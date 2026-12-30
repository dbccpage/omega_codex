import Gln.GaussianModel.FormsAsCovers.Sheaf.Growth.UniformBound
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Sequence

namespace FormsAsCovers.Rate
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety FormsAsCovers.Sheaf FormsAsCovers.Sheaf.Growth Filter Topology Set
open Powers (IsEven IsNarrow HasGrowth)
open Grand.Toric (seg)

variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} {X : Variety K E d} {δ : ℝ}

variable (X) in
structure IsUniform : Prop where
  even : IsEven X.toPads
  growth (n : ℕ) (δ : ℝ) : 0 < δ → ∃ e C, ∀ a : ℚ, 0 < a → HasGrowth X.toPads ((a : ℝ) • X.H) n δ e C

theorem exists_narrow' (pos : 0 < δ) : ∃ θ > 0, θ ≤ δ ∧ ∀ {K : Type} [OpField K] {X : Variety K E d}, IsEven X.toPads → ∀ Q N, IsPolytope Q → Ring.Absorbs X Q → N.Finite →
    IsNarrow X.toPads Q θ N → Narrow X.toPads (Q + Q) δ N := by
  obtain ⟨m, small⟩ := exists_nat_one_div_lt (div_pos pos three_pos)
  obtain ⟨θ, θ0, lt⟩ := exists_pos_mul_lt (div_pos pos three_pos) (m + 1 + 1)
  refine ⟨θ / 2, half_pos θ0, by nlinarith [mul_nonneg m.cast_nonneg θ0.le], fun {K} _ X even Q N p ab f h => ?_⟩
  have v := ab.vol_pos
  have e : ∀ᶠ i in late, ∃ (σ y : X.F) (g : 𝔖), IsUnit σ ∧ ‖y‖ ≤ δ ∧ ∀ s ∈ N, ev s * od σ ∈ Submodule.span Kᵐᵒᵖ ((g • ·) '' X.pad (Q + Q) i) ⊔ ideal K y := by
    filter_upwards [h, (even Q p _ v).eventually_const_le (u := 1 - δ / 3) (by simpa [v.ne'])] with i e big
    obtain ⟨σ, -, unit, g, y, n, k⟩ := exists_unit_denominator (K := K) f (X.finite_pad Q i) (X.finite_pad (Q + Q) i) (mul_pos (Nat.cast_pos.2 (X.κ_pos i)) v)
      (e.trans_lt (half_lt_self θ0)) m.succ_pos
    exact ⟨σ, y, g, unit, by simp only [one_div, Nat.cast_succ] at n small; linarith, k⟩
  obtain ⟨σ, e⟩ := e.choice
  obtain ⟨y, e⟩ := e.choice
  obtain ⟨g, k⟩ := e.choice
  refine ⟨.mk late σ, .mk late y, isUnit_iff_rank.2 (tendsto_nhds_unique_of_eventuallyEq (UltraPower.tendsto_rank late σ) tendsto_const_nhds
    (k.mono fun _ k => isUnit_iff_rank.1 k.1)), le_of_tendsto (UltraPower.tendsto_rank late y) (k.mono fun _ k => k.2.1), fun s m => ?_⟩
  obtain ⟨β, k⟩ := (k.mono fun _ k => Submodule.mem_sup.1 (k.2.2 s m)).choice
  obtain ⟨c, e⟩ := Eventually.choice (r := fun i c => ev s * od (σ i) - β i = y i * c) (k.mono fun _ ⟨_, _, ⟨c, d⟩, e⟩ => ⟨c, by simp [← e, d]⟩)
  refine ⟨.mk late β, X.mk_mem fun U u => mem_map.2 ?_, .mk late c, ?_⟩
  · filter_upwards [(X.tendsto_pad _).eventually (X.eventually_span u), k] with i a b
    exact a (g i)⁻¹ _ (by simp) (by simpa [image_image] using copy_mem_span (g i)⁻¹ b.1)
  · change ev (UltraPower.mk late fun _ => s) * _ - _ = _
    simp only [ev_mk, oddEmbedding_mk, ← map_mul, ← map_sub]
    exact UltraPower.mk_congr _ e

theorem exists_narrow (even : IsEven X.toPads) (pos : 0 < δ) : ∃ θ > 0, θ ≤ δ ∧ ∀ Q N, IsPolytope Q → Ring.Absorbs X Q → N.Finite →
    IsNarrow X.toPads Q θ N → Narrow X.toPads (Q + Q) δ N := (exists_narrow' pos).imp fun _ h => ⟨h.1, h.2.1, h.2.2 even⟩

theorem IsUniform.small (u : IsUniform X) : ∃ e, ∀ n : ℕ, 0 < n → Grows X.toPads ((n : ℝ)⁻¹ • X.H) e := by
  classical
  obtain ⟨even, h⟩ := u
  obtain ⟨s, ne, eq⟩ := X.polytope
  have this δ (pos : 0 < δ) : ∃ e : ℕ, ∀ n : ℕ, 0 < n → ∀ᶠ i in late, ∃ μ ≥ 1, ∃ R : Ray K X.F e μ δ, Narrow X.toPads (δ • (n : ℝ)⁻¹ • X.H) δ R.prod ∧
      excess K (2 ^ e * μ) (tens (X.pad (s.card • (n : ℝ)⁻¹ • X.H) i) R.prod) ∅ ≤ δ := by
    obtain ⟨θ, θ0, le, narrow⟩ := exists_narrow even pos
    obtain ⟨m, big⟩ := exists_nat_gt (2 / δ)
    have m0 : 0 < m := mod_cast (div_pos two_pos pos).trans big
    obtain ⟨e, C, h⟩ := h (s.card * m) θ θ0
    obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt C one_lt_two
    refine ⟨e + k, fun n n0 => Eventually.mono (h (n * m)⁻¹ (by positivity)) fun i ⟨μ, one, R, a, b⟩ =>
      ⟨μ, one, Pigeon.raise (R.weaken le) (by positivity) (Nat.le_add_right ..), ?_, le_trans (excess_mono ?_ (le_of_eq ?_) le_rfl) (b.trans le)⟩⟩
    · refine (narrow _ _ (by simpa using X.isPolytope_narrow (n * m)) ⟨_, by positivity, le_rfl⟩ (finite_prod R) a).mono ?_ le_rfl
      rw [← add_smul, smul_smul]
      refine smul_le_smul_of_nonneg_right ?_ X.H_nonneg
      push_cast; field_simp at big ⊢; linarith
    · grw [lt]; gcongr <;> simp
    · refine congrArg (fun D => tens (X.pad D i) R.prod) ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]; congr 1; push_cast; field_simp
  choose! e h using this
  refine (exists_bounds s.card e).imp fun _ k n n0 => k (t := (n : ℝ)⁻¹) (ne.image ((n : ℚ)⁻¹ • ·)) X.axioms Finset.card_image_le ?_ (by positivity) le_rfl
    fun δ p => h δ p n n0
  ext G
  simp [eq, Function.comp_def, map_rat_smul, Rat.smul_def, Finset.mul₀_sup' (inv_nonneg.2 (n.cast_nonneg (α := ℝ)))]

theorem IsUniform.exists_grows_add_zonotope (u : IsUniform X) (r : ℕ) : ∃ e, ∀ n : ℕ, 0 < n → ∀ φ : Fin r → E, Grows X.toPads ((n : ℝ)⁻¹ • X.H + ∑ j, seg (φ j)) e := by
  induction r with
  | zero => simpa using u.small
  | succ r ih =>
    obtain ⟨e, ih⟩ := ih
    refine (exists_step d e).imp fun _ step n p φ => ?_
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    exact step _ ((X.isPolytope_narrow n).add (by fun_prop)) ⟨(n : ℝ)⁻¹, by positivity, by simpa using Finset.sum_nonneg fun _ _ => Toric.seg_nonneg _⟩ (ih n p _)

theorem IsUniform.grows (u : IsUniform X) (r : ℕ) : ∃ e, ∀ h, Edges r h → Ring.Absorbs X h → Grows X.toPads h e := by
  obtain ⟨e, grows⟩ := u.exists_grows_add_zonotope r
  refine ⟨_, fun h ⟨φ, a, z, b⟩ ⟨t, pos, low⟩ => (exists_nat_one_div_lt pos).elim fun n small => (grows (n + 1) n.succ_pos φ).compare X.axioms (c := r + 1) r.succ_pos ?_
    fun δ p => ⟨1, X.𝒜_mono (a := 0) ?_ (by simpa using X.const_mem 1), isUnit_one⟩⟩
  · have : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • X.H := smul_nonneg (by positivity) X.H_nonneg
    exact (le_add_of_nonneg_of_le this b).trans (le_self_nsmul (add_nonneg this (z.trans b)) r.succ_ne_zero)
  · have : ((n + 1 : ℕ) : ℝ)⁻¹ • X.H + ∑ j, seg (φ j) ≤ ((r + 1 : ℕ) : ℝ) • h := by
      rw [Nat.cast_smul_eq_nsmul, succ_nsmul']
      exact add_le_add ((smul_le_smul_of_nonneg_right (by simpa using small.le) X.H_nonneg).trans low) (by simpa using Finset.sum_le_card_nsmul .univ _ _ fun j _ => a j)
    grw [this, smul_smul, div_mul_cancel₀ _ (by positivity), sub_self]

theorem IsUniform.rays (u : IsUniform X) (r : ℕ) (pos : 0 < δ) : ∃ e : ℕ, ∀ D, Edges r D → Ring.Absorbs X D → ∀ᶠ N in X.sections D,
    ∃ μ ≥ 1, ∃ R : Ray K X.F e μ δ, excess K (e * μ) (tens N R.prod) ∅ ≤ δ ∧ Narrow X.toPads D δ R.prod := by
  obtain ⟨e, h⟩ := u.grows r
  refine ⟨3 ^ e (min δ 1), fun D edges ab => (one_smul ℕ D ▸ h D edges ab _ (lt_min pos one_pos) 1).mono fun N ⟨μ, one, R, a, b⟩ =>
    ⟨μ, one, Pigeon.raise (R.weaken (min_le_left ..)) (by positivity) (Nat.lt_pow_self (by simp)).le,
      (excess_mono (by norm_num) le_rfl le_rfl).trans (b.trans (min_le_left ..)), a.mono (smul_le_of_le_one_left ab.nonneg (min_le_right ..)) (min_le_left ..)⟩⟩

end FormsAsCovers.Rate
