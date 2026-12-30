import Gln.GaussianModel.SteinbergRankThree.Frobenius.LocalAction

noncomputable section

namespace SteinbergRankThree.Descent.Representation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Hodge.Variety InnerProductSpace

theorem covers_of_near {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {N N' A A' : Ω.Sub Unit} {ε : ℝ} (r : k.Rich) (n : k N) (n' : k N')
    (e : exc N' A' = exc N A) (p : 0 < exc N A) (h : dist N N' + dist A A' ≤ ε * exc N A) : Sys.Covers k ε (sys N' A') (sys N A) := fun M m Λ l => by
  obtain ⟨C, c, -, -, sup, rank⟩ := r.exists_compl_in (le_baseConstantPart n') n
  have key : (sys N A' * M).raw k Λ ≤ (sys N' A' * M).raw k Λ + Λ * (dist N N' * M.rank) := by
    obtain ⟨P, B, R, h₁, h₂, h₃, h₄, o, b, rfl⟩ := M.exists_apart₄ N N' C A'
    grw [sys_mul h₁ h₄ o b, sys_mul h₂ h₄ o b, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, ← excess_le_dist₂, ← rank, ← excess_le_rk₂ C A', ← excess_inf_sup_of_on_compl₂ h₃ h₄ o b,
      ← unnormalisedHull_le_mul (k.inf c (Sys.over_sys.1 m).1) l, ← unnormalisedHull_sup_le l, ← (On.indep_compl h₂ o).sup_inf (On.indep_compl h₃ o)]
    · exact unnormalisedHull_mono l le_rfl (inf_le_inf_right _ (sup.ge.trans (sup_le_sup_right inf_le_left _))) le_rfl
    all_goals exact exc_nonneg ..
  have q := m.pos; have f := Sys.mul_le_add_inf (M := M) n m.source l A A'
  have o {N A} (n : k N) (p : 0 < exc N A) := ((Sys.over_sys (F := ⊤)).2 ⟨n, trivial, p⟩).mul m
  grw [key, inf_le_right, excess_le_dist₂, dist_comm A', (o n p).raw_eq_rank_mul_hull, (o n' (e ▸ p)).raw_eq_rank_mul_hull] at f
  simp only [Sys.rank_mul, Sys.rank_sys, e] at f
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left h (mul_nonneg l q.le)]) (mul_pos p q)

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} (𝒞 : 𝓕.Classes) {X : Sys 𝓕.Fn}
  {ξ ζ : 𝒞.V.Cl} {ε : ℝ}

def turn (φ : W.pairs) : 𝒞.V.Cl →L[ℝ] 𝒞.V.Cl := (Z.exp φ.1.1)⁻¹ • 𝒞.act φ

theorem turn_apply (φ y) : turn 𝒞 φ y = (Z.exp φ.1.1)⁻¹ • 𝒞.act φ y := rfl

@[simp] theorem turn_one : turn 𝒞 1 = .id ℝ _ := ext_cls fun X x => by simp [turn_apply, 𝒞.act_cls _ x]

theorem turn_mul (φ ψ) : turn 𝒞 (φ * ψ) = turn 𝒞 ψ ∘L turn 𝒞 φ := ext_cls fun X x => by
  simp [turn_apply, 𝒞.act_cls _ x, 𝒞.act_cls _ (𝒞.finite φ x), 𝓕.move_mul, smul_smul, mul_comm]

@[simp] theorem turn_H (φ) : turn 𝒞 φ 𝒞.H = 𝒞.H := by rw [turn_apply, 𝒞.act_H, inv_smul_smul₀ (Z.exp_pos _).ne']

@[simp] theorem dot_turn (φ a b) : turn 𝒞 φ a ⬝ turn 𝒞 φ b = a ⬝ b := by
  have := Z.exp_pos φ.1.1
  simp only [turn_apply, smul_dot, dot_smul, 𝒞.dot_act]; field_simp

@[simp] theorem H_dot_turn (φ a) : 𝒞.H ⬝ turn 𝒞 φ a = 𝒞.H ⬝ a := by rw [← dot_turn 𝒞 φ 𝒞.H a, turn_H]

theorem exists_norm_turn_le : ∃ C > 0, ∀ φ a, ‖turn 𝒞 φ a‖ ≤ C * ‖a‖ := by
  obtain ⟨C, -, le⟩ := 𝒞.timelike.exists_norm_le
  obtain ⟨D, k⟩ := banach_steinhaus (g := turn 𝒞) fun a => ⟨_, fun φ => Real.le_sqrt_of_sq_le (y := C * (2 * (𝒞.H ⬝ a) ^ 2 - 𝒞.H ⬝ 𝒞.H * a ⬝ a))
    (by simpa using le (turn 𝒞 φ a))⟩
  exact ⟨max D 1, by positivity, fun φ => ContinuousLinearMap.le_of_opNorm_le _ (le_max_of_le_left (k φ))⟩

theorem eventually_covers (x : 𝒞.V.Finite X) (e : 0 < ε) :
    ∀ᶠ φ in 𝓝 1, Sys.Covers 𝒞.V.const ε (𝓕.move φ X) X ∧ Sys.Covers 𝒞.V.const ε X (𝓕.move φ X) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, -, p⟩ := Sys.over_sys.1 x.over
  filter_upwards [((((continuous_const (y := N)).dist (𝓕.act.continuous N)).add ((continuous_const (y := A)).dist (𝓕.act.continuous A))).tendsto' 1 0
    (by simp [Action.one_apply])).eventually_le_const (mul_pos e p)] with φ near
  have y := (𝒞.finite φ x).over
  rw [Frobenius.push_sys] at y ⊢
  obtain ⟨n', -, p'⟩ := Sys.over_sys.1 y
  exact ⟨covers_of_near 𝒞.V.polarised_const_rich n n' (by simp) p near, covers_of_near 𝒞.V.polarised_const_rich n' n (by simp) p' (by simpa [dist_comm] using near)⟩

theorem eventually_dot_le (x : Nef ξ) (z : Nef ζ) : ∀ ε > 0, ∀ᶠ φ in 𝓝 1, ξ ⬝ ζ ≤ ξ ⬝ turn 𝒞 φ ζ + ε := by
  obtain ⟨C, p, le⟩ := exists_norm_turn_le 𝒞
  refine Nef.induction (isClosed_of_closure_subset fun a m ε e => ?_) (fun X f t t0 ε e => ?_) z
  · obtain ⟨b, near : ‖ξ‖ * (‖a - b‖ + C * ‖a - b‖) ≤ ε / 2, k⟩ := mem_closure_iff_nhds.1 m _
      ((Continuous.tendsto' (f := fun b => ‖ξ‖ * (‖a - b‖ + C * ‖a - b‖)) (by fun_prop) a 0 (by simp)).eventually_le_const (half_pos e))
    filter_upwards [k _ (half_pos e)] with φ k
    have u := le_of_abs_le (abs_dot_le ξ (a - b))
    have v := neg_le_of_abs_le ((abs_dot_le ξ _).trans (mul_le_mul_of_nonneg_left (le φ (a - b)) (norm_nonneg _)))
    simp only [map_sub, dot_sub] at u v; linarith
  · obtain ⟨η, η0, small⟩ := exists_pos_mul_lt e t
    obtain ⟨δ, d, k⟩ := exists_dot_le f x η0 (2 * (C * ‖𝒞.V.cls X‖))
    have lim : Tendsto (fun φ : W.pairs => Z.exp φ.1.1) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [eventually_covers 𝒞 f d, lim.eventually_le_const one_lt_two,
      ((((lim.inv₀ one_ne_zero).mul_const (ξ ⬝ 𝒞.V.cls X - η)).const_mul t).add_const ε).eventually_const_le (u := t * ξ ⬝ 𝒞.V.cls X) (by linarith)] with φ c two near
    have q := Z.exp_pos φ.1.1
    have := k _ (𝒞.finite φ f) (by
      rw [← 𝒞.act_cls φ f, ← smul_inv_smul₀ q.ne' (𝒞.act φ _), norm_smul, Real.norm_of_nonneg q.le]
      exact mul_le_mul two (le φ _) (norm_nonneg _) zero_le_two) c.1 c.2
    simp only [map_smul, turn_apply, dot_smul, 𝒞.act_cls φ f]
    exact near.trans (by gcongr; linarith)

instance : Fact (Timelike 𝒞.H) := ⟨𝒞.timelike⟩

def rep : W.pairs →* Prim 𝒞.H →ₗᵢ[ℝ] Prim 𝒞.H :=
  have k (φ) (y : Prim 𝒞.H) : Prim.val (Prim.proj 𝒞.H (turn 𝒞 φ (Prim.val y))) = turn 𝒞 φ (Prim.val y) := by simp [Prim.val_proj]
  { toFun φ := (Prim.proj 𝒞.H ∘L turn 𝒞 φ⁻¹ ∘L Prim.val).toLinearMap.isometryOfInner fun a b => by simp [Prim.inner_eq, k]
    map_one' := by ext; simp
    map_mul' _ _ := by ext; simp [k, turn_mul] }

@[simp] theorem val_rep (φ y) : Prim.val (rep 𝒞 φ y) = turn 𝒞 φ⁻¹ (Prim.val y) := (Prim.val_proj _).trans (by simp)

attribute [irreducible] rep

theorem continuous_rep {y : Prim 𝒞.H} {c : ℝ} (a : Nef (c • 𝒞.H + Prim.val y)) (b : Nef (c • 𝒞.H - Prim.val y)) : Continuous (rep 𝒞 · y) := by
  refine Metric.continuous_iff'.2 fun φ ε e => ?_
  filter_upwards [(Continuous.tendsto' (f := fun ψ => ψ⁻¹ * φ) (by fun_prop) φ 1 (by simp)).eventually
    (eventually_dot_le 𝒞 b a (ε ^ 2 / 4) (by positivity))] with ψ k
  rw [← mul_inv_cancel_left φ ψ, map_mul, LinearIsometry.coe_mul, Function.comp_apply, LinearIsometry.dist_map, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 e.le ?_
  rw [← real_inner_self_eq_norm_sq, Prim.inner_eq, map_sub, val_rep, mul_inv_rev, inv_inv]
  simp only [map_add, map_smul, turn_H, dot_add, dot_sub, sub_dot, smul_dot, dot_smul, H_dot_turn, dot_turn, dot_comm _ 𝒞.H, Prim.dot_val] at k ⊢
  nlinarith [dot_comm (Prim.val y) (turn 𝒞 (ψ⁻¹ * φ) (Prim.val y))]

end SteinbergRankThree.Descent.Representation
