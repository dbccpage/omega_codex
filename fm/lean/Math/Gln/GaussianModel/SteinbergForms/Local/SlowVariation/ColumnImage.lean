import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.LargeContactConfigurations
import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.LimitConfiguration
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.PatternStep

noncomputable section
namespace SteinbergForms.Local.Slow
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Set Theta Filling.Chow
open SteinbergRankThree (Bop AdicField)
open Filling (Limited limitBoundedOperator IsScaled)
open scoped Topology
variable {A : Type} {k K₀ K : Lin} [Tensor k] [Tensor K₀] [Tensor K] [Complete k] [IsRich k] [Complete K₀] {b B ε s t : ℝ}

theorem exists_jump_le (F : ℝ → ℝ) {n : ℕ} (h : F (2 * n) - F 0 < n * ε) : ∃ i : ℝ, 0 ≤ i ∧ i + 1 + 1 ≤ 2 * n ∧ F (i + 1 + 1) ≤ F i + ε := by
  obtain ⟨i, m, l⟩ := Finset.exists_lt_of_sum_lt (g := fun _ => ε) ((Finset.sum_range_sub (fun i : ℕ => F (2 * i)) n).trans_lt (by simpa))
  exact ⟨2 * i, by positivity, by norm_cast; simp at m; omega, by rw [show (2 * i + 1 + 1 : ℝ) = 2 * (i + 1 : ℕ) by push_cast; ring]; linarith only [l]⟩

theorem rk_step_le [Complete K] {j : SitedFieldEmbedding k K₀} {j' : SitedFieldEmbedding k K} {x x'} (h : HaveSameType j j' (fun _ : Unit => x) fun _ => x') {p : Pattern k A} {d}
    (reg : (p.map j).Regular x d b) (s0 : 0 ≤ s) (l : s < t) : rk ((p.map j).step x s) ≤ rk ((p.map j').step x' t) := by
  obtain ⟨g, g0, rfl⟩ : ∃ g > 0, t = s + 3 * g := ⟨(t - s) / 3, by linarith, by ring⟩
  have n0 := mul_pos reg.pos g0
  have u := reg.excess_step_le_reading (t := s + g) s0 n0 (by linarith) ⊥
  have v := (h.regular (l := ()) reg).reading_le_excess_step (s := s + g) (t := s + 3 * g) (by positivity) n0 (by linarith) ⊥
  rw [(same_config h p (by positivity) _).2, excess_bot₂] at v; rw [excess_bot₂] at u; linarith

theorem Compared.mul_le [ValuedField K] {J : Type} [Finite J] {Y : J → K.Sub Unit} {X Z u v c} {e θ N μ β : ℝ} (h : Compared e θ Y Z u v c) (θ0 : 0 < θ) (e0 : 0 < e) (N1 : 1 ≤ N)
    (mass : μ ≤ v.mass) (top : u.countIn Y Z = u.countIn Y ⊤) (jump : (N + 1) / 2 * v.countIn Y ⊥ + v.countIn Y ⊤ ≤ (N + 1) / 2 * u.countIn Y ⊥ + u.countIn Y ⊤ + e)
    (fills : c.countIn Y ⊥ + c.mass * rk X - c.countIn Y X ≤ β + (N + 1) * ((1 - u.countIn Y ⊥ + e) / 2 - (1 - c.countIn Y ⊥) / 2)) :
    μ * ValuedField.excMod θ X Z ≤ β + (16 + 3 * N) * e := by
  have := h.le X
  rw [top] at this
  linear_combination fills + jump + this + 1 / 2 * mul_le_mul_of_nonneg_left h.bot (sub_nonneg.2 N1) + 1 / 2 * (mul_pos (one_pos.trans_le N1) e0).le + 1 / 2 * e0.le +
    mul_le_mul_of_nonneg_right (mass.trans h.mass) (ValuedField.excMod_nonneg X Z θ0.le) +
    4 * mul_le_mul_of_nonneg_left ((ValuedField.excMod_le_rk X Z θ0).trans (rk_le_one X)) e0.le

variable [SteinbergRankThree.Datum] {σ : Scale} {m : ℕ} {G H Δ : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Δ] {toH : Δ →* H}
  {mat : Δ →* GL (Fin (m + 1)) ℚ_[SteinbergRankThree.Datum.ℓ]} [ValuedField K] [AdicField σ K] {𝒮 : Sections σ A toH mat} {ι : G →* H}
  {c : Generic (m := m) (H := H) (A := A) k K₀ K}

set_option maxHeartbeats 1600000 in
theorem exists_problem (dense : c.IsDense 𝒮 ι) (cont : Continuous ι) (d : ℕ) (b0 : 0 < b) (B : ℝ) (ε0 : 0 < ε) : ∀ᶠ β in 𝓝 0, ∀ N ≥ 1, ∀ᶠ κ in 𝓝[>] 0,
    ∀ {I : Type} {𝒰 : Ultrafilter I} [Unbounded 𝒰] (V : ValuedPow 𝒰 1 K) [IsScaled V] (p : Pattern k A) (s t M : ℝ) (Z : Set Site),
      (p.map c.far).Regular c.family d b → Z.Countable → (∀ a, On Zᶜ (p.mark a)) → 0 ≤ s → s + ε * M ≤ t →
      p.degree + t ≤ M → M ∈ Ioc 0 B → ∃ Q ∈ Marked.problems K 𝒮 ι c.adele c.matrix (Real.exp c.ratio), ∃ r v,
        Disjoint Q.sites Z ∧ Q.Fills univ ((rk ((p.map c.far).step c.family s) - ε) / 2) r ∧ Doubles Q.new v ∧ ∃ U ∈ 𝓝 1, ∀ᶠ l in atTop,
          ∀ y, Tamed 𝒰 y → c.Good 𝒮 ι V y → ∀ᶠ D in atTop, ∀ x a, Beside 𝒰 U l D y x → Q.AddsSmallColength 𝒰 N r β x a → Limited 𝒰 a →
            (∀ i, Q.new * a i = a i ∧ ‖a i‖ ≤ 1 ∧ (a i).On Q.freeᶜ) → ∀ j,
              ValuedField.excMod (κ * M * D) (limitBoundedOperator V (v j * a ·)).val.range ((p.map ((V.diag one_pos).comp c.const)).step (c.value 𝒮 ι V y) t) ≤ ε := by
  have μ0 : 0 < (b * (b * ε / 8)) ^ d := by positivity
  filter_upwards [eventually_lt_nhds (mul_pos μ0 ε0)] with β hβ N N1
  obtain ⟨e, e0, eμ⟩ := exists_pos_mul_lt (sub_pos.2 hβ) (16 + 3 * N)
  obtain ⟨⟨h, h0, W⟩, n, big⟩ := And.intro (weaker 𝒮 K e0) (exists_lt_nsmul e0 ((N + 1) / 2 + 1))
  have pr : 0 < price (Real.exp c.ratio) c.matrix := by unfold price; positivity
  have sm (a : ℝ) {u : ℝ} (p : 0 < u) : ∀ᶠ κ in 𝓝[>] 0, a * (8 * price (Real.exp c.ratio) c.matrix * κ) ≤ u :=
    nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const p)
  filter_upwards [sm (16 * n) ε0, sm (16 * n) (mul_pos b0 ε0), sm 2 (mul_pos h0 ε0), sm B one_pos, self_mem_nhdsWithin]
    with κ γ1 γ2 γ3 γ4 (κ0 : 0 < κ) I 𝒰 _ V _ p s t M Z reg cZ oZ s0 st tM ⟨M0, MB⟩
  have γ0 : 0 < 8 * price (Real.exp c.ratio) c.matrix * κ := by positivity
  generalize eγ : 8 * price (Real.exp c.ratio) c.matrix * κ = γ at γ0 γ1 γ2 γ3 γ4
  obtain ⟨O, -, W⟩ := W fun a : Option _ => a.elim p.probe p.site
  let τ (i : ℝ) := s + ε * M / 2 + i * γ * M
  let ν (i : ℝ) := b * ε * M / 4 - i * γ * M
  have z2 := mul_pos γ0 M0; have z3 := mul_pos ε0 M0; have z4 := p.degree_pos
  have box {i : ℝ} (i0 : 0 ≤ i) (i1 : i ≤ 2 * n) : 0 ≤ τ i ∧ 0 < ν i ∧ τ i ≤ t ∧ b * ε / 8 * M ≤ ν i ∧ ν i ≤ b * (τ i - (s + ε * M / 4)) ∧ ν i < b * (t - τ i) := by
    have z1 : 0 ≤ i * γ * M := by positivity
    have l1 : i * γ * M ≤ ε * M / 8 := by nlinarith only [mul_le_mul_of_nonneg_right γ1 M0.le, i1, z2]
    have l2 : b * ε / 8 * M ≤ ν i := by unfold ν; nlinarith only [mul_le_mul_of_nonneg_right γ2 M0.le, i1, z2]
    exact ⟨by positivity, l2.trans_lt' (by positivity), by unfold τ; linarith only [l1, st, z3], l2, by unfold ν τ; nlinarith only [z1, b0],
      by unfold ν τ; nlinarith only [z1, b0, l1, st, z3]⟩
  let cnt (i W) := ((p.map c.far).config c.family (τ i) (ν i)).countIn (p.map c.far).mark W
  obtain ⟨i, i0, i1, F⟩ := exists_jump_le (fun i => (N + 1) / 2 * cnt i ⊥ + cnt i ⊤) (n := n) (ε := e) (by
    have r (i W) : cnt i W ∈ Icc 0 1 := ⟨Config.count_nonneg .., Config.count_le_one ..⟩
    rw [nsmul_eq_mul] at big; nlinarith only [N1, big, (r (2 * n) ⊥).2, (r (2 * n) ⊤).2, (r 0 ⊥).1, (r 0 ⊤).1])
  obtain ⟨τ0, ν0, -, -, lo, hi⟩ := box i0 (by linarith only [i1])
  let q (i) (a : Option (Fin p.n)) := a.elim (p.probe, ν i) fun a => (p.site a, p.order a - τ i)
  obtain ⟨S, S0, hS⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun a => eventually_ge_atTop (q i a).2)).exists
  obtain ⟨P, e₁, e₂, -, e₄, dZ⟩ := exists_marked (K := K) cZ (fun a => c.const.on (oZ a)) (add_pos_of_pos_of_nonneg z4 τ0) S0 (q i) hS
  have mark {I} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) : P.mark V = (p.map ((V.diag one_pos).comp c.const)).mark := by unfold Marked.mark; rw [e₄]; rfl
  have η0 := half_pos z2
  refine ⟨_, ⟨_, inferInstance, P, _, half_pos η0, rfl⟩, _, (P.marks.v · * P.marks.w 1), dZ,
    P.fills cont (κ := 1 - cnt i ⊥) (fun u z m U n => ?_) (Real.exp_pos _) (half_pos η0) (lt_add_of_pos_right _ e0), ⟨(P.marks.v 1 * P.marks.w ·), fun i j => ?_⟩, ?_⟩
  · obtain ⟨Y, y, tame⟩ := Local.exists_tame m
    obtain ⟨𝒱, V, y, free, sub, good⟩ := dense.dense u z m _ (inter_mem y (Local.tendsto_translate c.matrix.1 n))
    have : Local.Unbounded 𝒱 := ⟨_, tendsto_natCast_atTop_atTop.mono_left free⟩
    have r : (p.map ((V.diag one_pos).comp c.const)).Regular (c.value 𝒮 ι V fun i => (u, y i)) d b := HaveSameType.regular (l := ()) good reg
    refine ⟨ℕ, 𝒱, V, fun i => (y i).translate c.matrix, c.value 𝒮 ι V fun i => (u, y i), range_subset_iff.2 fun i => (sub (mem_range_self i)).2,
      𝒮.converges_limit V _ ((tame.mono fun _ m => (sub m).1).range_translate _) (Real.exp_pos _),
      (p.map ((V.diag one_pos).comp c.const)).step (c.value 𝒮 ι V fun i => (u, y i)) (s + ε * M / 4),
      Pattern.on_step _ (mark V ▸ fun a => (V.diag one_pos).on (on_range (P.marks.on_proj a))) _, (sub_lt_self _ ε0).trans_le (rk_step_le good reg s0 (by linarith only [z3])), ?_⟩
    have config (x : Family V.K A) : P.config x 0 = (p.map ((V.diag one_pos).comp c.const)).config x (τ i) (ν i) := by
      simp only [Marked.config, e₁]; unfold Marked.lowered; simp only [sub_zero, e₂]; rfl
    unfold cnt
    rw [config, mark, ← (same_config good p τ0 _).1, sub_add, sub_le_sub_iff_left, le_sub_iff_add_le]; exact Eq.ge (r.fills_step ν0 lo)
  · rw [mul_assoc, ← mul_assoc (P.marks.w i), P.marks.copies.w_mul_v]; split; exacts [by rw [P.marks.copies.mul_w]; rfl, by simp]
  have next {i : ℝ} (o : 0 ≤ i) (u : _ → A × ℝ) (l : ∀ a, (u a).1 = (q i a).1 ∧ (q i a).2 - γ * M / 2 ≤ (u a).2) :=
    @W (p.degree + τ i) (p.degree + τ (i + 1)) (γ * M / 2) u (q (i + 1)) (by positivity) ⟨by unfold τ; linarith only [z2], by
      have : 0 ≤ h * (p.degree + s + i * γ * M) := by positivity
      unfold τ; linarith only [this, mul_le_mul_of_nonneg_right γ3 M0.le]⟩ ⟨η0, by nlinarith only [γ4, MB, γ0]⟩
    fun a => by have := (l a).2; cases a <;> exact ⟨(l _).1, rfl, by simp only [q, τ, ν, Option.elim] at this ⊢; linarith only [this]⟩
  have self (i a) : (q i a).1 = (q i a).1 ∧ (q i a).2 - γ * M / 2 ≤ (q i a).2 := ⟨rfl, sub_le_self _ η0.le⟩
  obtain ⟨U, hU, cmp⟩ := (compared_of_beside c V cont (next i0 _ (self i) id) (next i0 (P.lowered (γ * M / 2)) (by simp [e₂]))
    (next (i := i + 1) (by positivity) _ (self _)) e0 η0)
  refine ⟨U, hU, cmp.mono fun l cmp y ty good => ?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop (mul_pos κ0 M0)).eventually ((cmp y ty (p.map ((V.diag one_pos).comp c.const)).mark
    ((p.map ((V.diag one_pos).comp c.const)).step (c.value 𝒮 ι V y) t)).and (eventually_gt_atTop 0))] with D ⟨cmp, θ0⟩ x a near cheap lim new j
  rw [id] at cmp θ0
  obtain ⟨conv, cmp⟩ := cmp x (by convert near using 1; rw [← eγ]; field_simp; ring)
  have key := P.nearly_fills conv cheap lim new (half_lt_self η0) (one_pos.trans_le N1) j
  simp only [mark, Marked.config, e₁] at key
  have r : (p.map ((V.diag one_pos).comp c.const)).Regular (c.value 𝒮 ι V y) d b := HaveSameType.regular (l := ()) good reg
  obtain ⟨τ2, ν2, τt, large, small, -⟩ := box (i := i + 1 + 1) (by positivity) i1
  have mass := le_trans (pow_le_pow_left₀ (a := b * (b * ε / 8)) (by positivity) (by
    grw [Pattern.map_degree, le_div_iff₀ (by positivity), ← large, τt, tM, mul_assoc]) d) (r.mass τ2 ν2 (by rw [Pattern.map_degree]; nlinarith only [small, b0, z3, z4, s0]))
  have top := Config.span_le.1 (r.span_le_step τ0 ν0 hi)
  have same {i} (h : 0 ≤ τ i) := And.intro (countIn_eq good p h (ν i) ⊥) (countIn_eq good p h (ν i) ⊤)
  simp only [c.far.map_bot, c.far.map_top, ((V.diag one_pos).comp c.const).map_bot, ((V.diag one_pos).comp c.const).map_top] at same
  change Compared e _ _ _ ((p.map ((V.diag one_pos).comp c.const)).config (c.value 𝒮 ι V y) (τ i) (ν i))
    ((p.map ((V.diag one_pos).comp c.const)).config (c.value 𝒮 ι V y) (τ (i + 1 + 1)) (ν (i + 1 + 1))) _ at cmp
  generalize (limitBoundedOperator V (P.marks.v j * P.marks.w 1 * a ·)).val.range = X at key
  generalize (p.map ((V.diag one_pos).comp c.const)).step (c.value 𝒮 ι V y) t = T at cmp top
  simp only [cnt, ← (same τ0).1, ← (same τ0).2, ← (same τ2).1, ← (same τ2).2] at F key
  exact le_of_mul_le_mul_left ((cmp.mul_le θ0 e0 N1 mass top F key).trans (by linarith only [eμ])) μ0

end SteinbergForms.Local.Slow
