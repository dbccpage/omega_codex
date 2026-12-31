import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.FibreComplexes

namespace FormsAsCovers.Near.Number

open Filter Tests Tests.Space Tests.Sheaves FormsAsCovers.Near.Cross
open MvPolynomial (X)

variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} {π : Patch Y k Λ} {w : Weight Λ} {U W B B' E Z u Ω : P → ℝ} {G : Fin k × Fin k → P → ℝ}

noncomputable def degree {T : Sheaves P} (F : T.Formal Ω) (π : Patch Y k Λ) (w : Weight Λ) (G : Fin k × Fin k → P → ℝ) (t : T.Ob → ℝ) : ℝ :=
  ∑ x, F.res (G x) (T.op (π.form w x.1 x.2) t)

theorem degree_formal (g : π.IsSplit u G) :
    ∀ᶠ T in Y.rich, ∀ t M, T.Additive (fun _ => True) t → degree (T.formal Ω M) π w G t = T.op (π.cycle w G) t M := by
  filter_upwards [Filter.eventually_all.2 fun x => eventually_div (g.div x)] with T d t M add
  simp only [degree, Patch.cycle, map_sum, LinearMap.sum_apply, Finset.sum_apply, op_mul]
  exact Finset.sum_congr rfl fun x _ => thick_top.res_eq_op (M := M) ⟨d x, g.nonneg x⟩ (thick_top.additive_op add _) trivial

theorem hasSum_cycles {A : Atlas Y k Λ ι L} (N : A.Net) {H m S c g} (bounded : N.Bounded H m) (b : A.Admits S Z c) (cv : Y.ConvexOn {p | 0 < Z p} (-Z))
    (r : N.Rapid S g) (dB : B ∈ Y.Div) (nB : 0 ≤ B') (le : B' ≤ B) (eq : ∀ p, 0 < Z p → B p ≤ B' p) (big : Below B Ω) {u : ℕ → P → ℝ}
    {G : ℕ → Fin k × Fin k → P → ℝ} (split : ∀ l, (A.patch (N.chart l)).IsSplit (u l) (G l))
    (part : ∀ l, (A.patch (N.chart l)).IsPart (A.weight (N.chart l) (N.part l * g)) B' (u l)) :
    ∀ᶠ T in Y.rich, ∀ F : T.Formal Ω, F.In (T.LiesOn Z) → ∀ a t x, T.IsTest (T.LiesOn Z) a t →
      HasSum (fun l => degree F (A.patch (N.chart l)) (A.weight (N.chart l) (N.part l * g)) (G l) (T.act x t)) (F.signed B (T.act x (N.test T g Z t))) := by
  filter_upwards [N.isTest bounded b cv r, N.isFar b r.smooth r.support, eventually_countable_forall.2 fun l => (split l).res_far (part l) b.div,
    eventually_div dB, eventually_div (part 0).div, Space.eventually_inf b.div (sub_mem dB (part 0).div)] with T ⟨_, sum⟩ far res d d' inf F on a t x test
  have q := T.thick_liesOn Z
  have add := q.additive_act (sum a t test).2.additive x
  have e : T.Eff (B - B') := ⟨sub_mem d d', sub_nonneg.2 le⟩
  have b₁ : Below B' Ω := big.mono fun p => abs_le_abs_of_nonneg (nB p) (le p)
  have b₂ : Below (B - B') Ω := big.mono fun p => abs_le_abs_of_nonneg (e.2 p) (sub_le_self _ (nB p))
  have both := on.res_add q add e ⟨d', nB⟩ b₂ b₁
  rw [sub_add_cancel, on.res_congr q e b₂ (s := 0) fun M a b => add.zero a ((inf M a b).mass_eq fun p => not_lt.1 fun l =>
    (eq p (lt_min_iff.1 l).1).not_gt (sub_pos.1 (lt_min_iff.1 l).2)), map_zero, zero_add] at both
  rw [on.signed_nonneg q add (nB.trans le), both]
  exact (q.hasSum_act (fun M m => q.hasSum_act (fun M m => ((sum a t test).1 M m).hasSum) x m) (T.todd B') (on ⟨d', nB⟩ b₁)).congr_fun fun l =>
    (res l _ _ _ ((q.exists_act test x).choose_spec.mono fun _ m => m.mono fun _ _ => inf_le_left) (isFar_act (far l a t test) x) (F.mono b₁)
      fun _ e b => on e (b.trans b₁)).symm

theorem degree_inside (dW : W ∈ Y.Div) (nW : 0 ≤ W) (band : X W ∈ Y.null W) (g : π.IsSplit u G) (inside : Below u W) :
    ∀ᶠ T in Y.rich, ∀ c t M, T.IsTest (T.LiesOn W) c t → degree (T.formal Ω (T.cone W M)) π w G (T.act (T.todd W) t) = 0 := by
  obtain ⟨a, pos, le⟩ := inside
  filter_upwards [Filter.eventually_all.2 fun x => eventually_div (g.div x), eventually_div dW, eventually_null band dW] with T d dW null c t M test
  refine Finset.sum_eq_zero fun x _ => ?_
  have q := T.thick_liesOn W
  have e : T.Eff (G x) := ⟨d x, g.nonneg x⟩
  have sub : G x ≤ u := g.sum ▸ Finset.single_le_sum (fun x _ => g.nonneg x) (Finset.mem_univ x)
  have on : T.LiesOn W (T.cone (G x) M) := (liesOn_cone e M).of_le a (fun p _ => (sub p).trans (le_of_abs_le (le p))) pos
  obtain ⟨_, s⟩ := q.exists_act (q.exists_op test (π.form w x.1 x.2)).choose_spec (T.todd (G x))
  refine .trans ?_ ((q.res_eq_op ⟨dW, nW⟩ s.additive on).trans (null s on))
  rw [res_apply, T.cone_comm ⟨dW, nW⟩ e, op_apply, act_comm (T.todd W), act_comm (T.todd W)]
  rfl

theorem cycle_strict (dU : U ∈ Y.Div) (dW : W ∈ Y.Div) (nU : 0 ≤ U) (nW : 0 ≤ W) (flat : X U ∈ Y.null U) (band : X W ∈ Y.null W) {N : ℝ} (pos : 0 ≤ N)
    (g : π.IsSplit u G) : ∀ᶠ T in Y.rich, ∀ ν c t M, T.Additive (T.LiesOn W) ν → T.IsTest (T.LiesOn (W ⊓ u)) c t →
      (∀ M, T.LiesOn (W ⊓ u) M → ν M = T.op (X (U ⊓ W)) t M) →
      T.op (π.cycle w G) ν (T.cone (N • (W - U ⊓ W)) M) = N * degree (T.formal Ω (T.cone W M)) π w G (T.act (T.todd W) (T.op (X U) t)) := by
  filter_upwards [Filter.eventually_all.2 fun x => eventually_div (g.div x), Filter.eventually_all.2 fun x => Space.eventually_inf dW (g.div x),
    Filter.eventually_all.2 fun x => restricts_strict (Ω := Ω) dU dW (g.div x) nU nW flat band pos, eventually_div dW, eventually_div (inf_div dU dW)]
    with T d inf strict dW dD ν c t M add test eq
  simp only [degree, Patch.cycle, map_sum, LinearMap.sum_apply, Finset.sum_apply, op_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  generalize π.form w x.1 x.2 = ξ
  have q := T.thick_liesOn W
  have e : T.Eff (G x) := ⟨d x, g.nonneg x⟩
  have eN : T.Eff (N • (W - U ⊓ W)) := ⟨T.Div.smul_mem N (sub_mem dW dD), smul_nonneg pos (sub_nonneg.2 inf_le_right)⟩
  have on : T.LiesOn W (T.cone (N • (W - U ⊓ W)) M) := (liesOn_cone eN M).of_smul.mono fun p _ => sub_le_self _ (le_inf nU nW p)
  have sub : G x ≤ u := g.sum ▸ Finset.single_le_sum (fun x _ => g.nonneg x) (Finset.mem_univ x)
  have up (M) (l : T.LiesOn (W ⊓ G x) M) : T.LiesOn (W ⊓ u) M := l.mono fun p _ => min_le_min_left _ (sub p)
  rw [← q.res_eq_op e (q.additive_op add ξ) on, q.res_congr e (s := T.act (T.log (U ⊓ W)) (T.op ξ t)) (fun M a b => by
    rw [(T.thick_liesOn _).op_congr eq ξ (up M (inf x M a b)), op_X, op_apply, act_comm]) on]
  refine ((strict x (T.formal Ω (T.cone (N • (W - U ⊓ W)) M)) _ (liesOn_cone e M) (T.cone_comm e eN M)).2 _ _
    ((T.thick_liesOn _).exists_op (test.mono up) ξ).choose_spec).trans ?_
  have mul (a b t) : T.act a (T.act b t) = T.act (a * b) t := by rw [map_mul]; rfl
  change T.act _ _ (T.cone W (T.cone (G x) M)) = N * T.act _ _ (T.cone (G x) (T.cone W M))
  simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, op_X]
  simp only [op_apply, mul, T.cone_comm ⟨dW, nW⟩ e]
  exact congrArg (fun y => N * T.act y t _) (by ring)

end FormsAsCovers.Near.Number
