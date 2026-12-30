import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.ConvergentSequences

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Narrow
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage Products.Lat.Product
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {w g o : Point} {τ : ι → Transport.Test H} {A δ η : ℝ}
  {κ α : Type} [Fintype κ] [Nonempty κ] [DecidableEq κ] [Fintype α] {Y : X.Over} {M M' : Y.Mod H} {V : W.Sub}

def part (Z : GradedSubmodules M) (s : Finset κ) : GradedSubmodules (power M κ) :=
  ⟨fun a => .pi .univ fun T => (if T ∈ s then Z else ⊥).1 a, fun _ b x _ h T m => GradedSubmodules.act_mem _ (h T m) b x⟩

theorem mem_part {Z : GradedSubmodules M} {s : Finset κ} {a} {v : κ → M.obj a} : v ∈ (part Z s).1 a ↔ ∀ T, v T ∈ Z.1 a ∧ (T ∉ s → v T = 0) :=
  Submodule.mem_pi.trans (forall_congr' fun T => by by_cases m : T ∈ s <;> simp +contextual [m])

theorem excess_pi_bot {K : Type} [OpField K] {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module Kᵐᵒᵖ (V i)] [∀ i, Module.Finite Kᵐᵒᵖ (V i)] (N : ∀ i, Submodule Kᵐᵒᵖ (V i)) :
    xs (.pi .univ N) ⊥ = ∑ i, xs (N i) ⊥ := by rw [← Submodule.pi_univ_bot, relLength_pi₂]

section
variable [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] (Z : GradedSubmodules M) (s : Finset κ)

theorem excess_part_bot (a) : xs ((part Z s).1 a) ⊥ = #s * xs (Z.1 a) ⊥ :=
  (excess_pi_bot _).trans ((sum_congr rfl (g := fun T => if T ∈ s then xs (Z.1 a) ⊥ else 0) fun T _ => by split_ifs; exacts [rfl, relLength_eq_zero_of_le le_rfl]).trans (by simp))

theorem rank_part (a : α → Deg H) (x) : #s * xs (.map (Model.block M a a x) (.pi .univ (Z.1 <| a ·))) ⊥ ≤
    xs (.map (Model.block (power M κ) a a x) (.pi .univ ((part Z s).1 <| a ·))) ⊥ := by
  let f : (∀ i, κ → M.obj (a i)) →ₗ[Y.Cᵐᵒᵖ] s → ∀ i, M.obj (a i) := ⟨⟨fun v T i => v i T, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine le_trans (b := xs (.pi .univ fun _ : s => .map (Model.block M a a x) (.pi .univ (Z.1 <| a ·))) ⊥) (by rw [excess_pi_bot]; simp)
    ((relLength_mono₂ (fun v m => ?_) (Submodule.map_bot f).le).trans (relLength_map_le₂ f ..))
  choose u m e using fun T => m T trivial
  refine ⟨_, ⟨fun i T => if h : T ∈ s then u ⟨T, h⟩ i else 0, fun i _ => mem_part.2 fun T => ?_, rfl⟩, ?_⟩
  · dsimp only; split_ifs with h; exacts [⟨m _ i trivial, (absurd h ·)⟩, by simp]
  · ext T i; simp [f, ← e, Model.block_apply]

end

theorem compare_hom {N K C k h c t B κ ω} {U Z : GradedSubmodules M} {U' Z' : GradedSubmodules M'} (rules : Rough.Rules X N K C k h) (w : Rough.Window X N K k h c) (test : Rough.IsTest X t k A B κ)
    (s : Rough.IsSlim M k κ ω) (s' : Rough.IsSlim M' k κ ω) (p : Rough.IsPair U Z h (Rough.ray h c N) δ) (p' : Rough.IsPair U' Z' h (Rough.ray h c N) δ) (z : 0 ≤ δ) (f : M ⟶ M')
    (ker : ∀ a, Z.1 a ⊓ (U'.1 a).comap (f.app a).hom = U.1 a) (onto : ∀ a, (Z.1 a).map (f.app a).hom = Z'.1 a) : letI T {M : Y.Mod H} (Z : GradedSubmodules M) := t (Rough.hilbert h c Z)
    |T Z' - T U' - (T Z - T U)| ≤ C * (A * δ + B * ω) := by
  have key a b (e : b = a) : letI u := (f.app a ≫ M'.act a b 1).hom; Z.1 a ⊓ (U'.1 b).comap u = U.1 a ∧ (Z.1 a).map u = Z'.1 b := by
    subst e; rw [GrMod.act_one, Category.comp_id]; exact ⟨ker _, onto _⟩
  replace key a := key a _ (add_zero a)
  have := rules.compare (s := 0) (f := f ≫ (Shifted.central M' 0 1).toHom) (U' := U') (Z' := Z') w (by rwa [add_zero]) test s s' p (by rwa [add_zero])
    ⟨fun a => Submodule.map_le_iff_le_comap.2 ((key a).1.ge.trans inf_le_right), fun a => (key a).2.le, fun a _ => (relLength_eq_zero_of_le (key a).1.le).trans_le z,
      fun a _ => (relLength_eq_zero_of_le (le_sup_of_le_right (key a).2.ge)).trans_le z⟩
  simpa only [add_zero, neg_zero, show Rough.shift (0 : Deg H) = .id by ext; simp, LinearMap.id_apply, map_sub] using this

theorem compare_part {N K C k h c t B r ω g} {Z : GradedSubmodules M} {s : Finset κ} {T} (out : T ∉ s) (rules : Rough.Rules X N K C k h) (w : Rough.Window X N K k h c) (test : Rough.IsTest X t k A B r)
    (s₁ : Rough.IsSlim ((power M κ).twist g) k r ω) (s₂ : Rough.IsSlim (M.twist g) k r ω) (a : Rough.IsNear (GradedSubmodules.mod (GradedSubmodules.twist (part Z s) g)) h (Rough.ray h c N) δ)
    (b : Rough.IsNear (GradedSubmodules.mod (GradedSubmodules.twist (part Z (insert T s)) g)) h (Rough.ray h c N) δ) (p : Rough.IsPair (GradedSubmodules.twist ⊥ g) (GradedSubmodules.twist Z g) h (Rough.ray h c N) δ) (z : 0 ≤ δ) :
    letI u {M : Y.Mod H} (Z : GradedSubmodules M) := t (Rough.hilbert h c (GradedSubmodules.twist Z g))
    |u Z - u (⊥ : GradedSubmodules M) - (u (part Z (insert T s)) - u (part Z s))| ≤ C * (A * δ + B * ω) := by
  have ker a : (part Z (insert T s)).1 a ⊓ (LinearMap.proj (φ := fun _ => M.obj a) T).ker = (part Z s).1 a :=
    Submodule.ext fun v => ⟨fun ⟨m, k⟩ => mem_part.2 fun U => (mem_part.1 m U).imp_right fun h n => if e : U = T then e ▸ k else h (by simp [e, n]),
      fun m => ⟨mem_part.2 fun U => (mem_part.1 m U).imp_right (· ∘ mt mem_insert_of_mem), (mem_part.1 m T).2 out⟩⟩
  have onto a : ((part Z (insert T s)).1 a).map (LinearMap.proj (φ := fun _ => M.obj a) T) = Z.1 a :=
    le_antisymm (Submodule.map_le_iff_le_comap.2 fun v m => (mem_part.1 m T).1) fun v m =>
      ⟨fun U => if U = T then v else 0, mem_part.2 fun U => by by_cases k : U = T <;> simp [k, m], ite_eq_left rfl⟩
  exact compare_hom rules w test s₁ s₂ ⟨fun _ => (ker _).ge.trans inf_le_left, a, b⟩ p z ((GrMod.twistF (Y.all.deg H) (ModuleCat.{0} Y.Cᵐᵒᵖ) g).map (Rough.entry T))
    (fun _ => ker _) fun _ => onto _

variable (W κ) in
theorem isTame_cube : F.IsTame W.unit fun n => power (W.M n) κ := by
  have ⟨plain, regular, thick, ⟨C, bounded⟩, ⟨m, r, p, tame⟩, linear⟩ := W.isTame
  have z : (0 : ℝ) < Fintype.card κ := mod_cast Fintype.card_pos
  refine ⟨fun n => isPlain_power κ (plain n), fun n => isRegular_power κ (regular n), fun n ε p => (thick n _ (div_pos p z)).imp fun _ => And.imp_right fun h => ?_,
    ⟨Fintype.card κ * C, bounded.mono fun n h => ?_⟩, ⟨Fintype.card κ * m, r, p, tame.mono fun n h θ i => ?_⟩, ?_⟩
  · exact mul_div_cancel₀ ε z.ne' ▸ kernels_power κ h
  · rw [dim_power, mul_assoc]; gcongr
  · simpa only [mul_assoc] using kernels_power κ (h θ i)
  · simpa only [dim_power, mul_div_assoc, mul_zero] using linear.const_mul (Fintype.card κ : ℝ)

variable (W κ) in
abbrev cube : Stage F := ⟨W.Y, W.unit, _, W.pos, isTame_cube W κ⟩

def slots (V : W.Sub) (s : Finset κ) : (cube W κ).Sub := fun n => part (V n) s

theorem slots_empty : slots V (∅ : Finset κ) = ⊥ := funext fun _ => GradedSubmodules.ext fun _ => eq_bot_iff.2 fun _ m => funext fun T => (mem_part.1 m T).2 (by simp)

theorem tame_slots (h : V.IsTame g) (s : Finset κ) : (slots V s).IsTame g := by
  have key {a} (n : F.Near g a) : Tendsto (term a (slots V s) ⊥) F.𝒰 (𝓝 (#s * V.size g)) :=
    ((h n).const_mul _).congr fun n => (mul_div_assoc ..).symm.trans (congrArg (· / _) (excess_part_bot (V n) s _).symm)
  intro a n
  rw [Sub.size, (key (F.near_deg g)).limUnder_eq]; exact key n

theorem fault_slots (x : F.Axis) (t g) (V : W.Sub) (s : Finset κ) : fault ((cube W κ).vertex x t) g (slots V s) ⊤ ≤ #s * fault (W.vertex x t) g V ⊤ := by
  refine le_of_tendsto_of_tendsto' (tendsto_fault ..) ((tendsto_fault g V x t).const_mul _) fun n => ?_
  simp only [exactnessDefectAt_eq, Pi.bot_apply, GradedSubmodules.bot_apply, Submodule.pi_univ_bot, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (W.pos n).le
  rw [mul_sub, mul_left_comm]
  refine sub_le_sub ?_ (mul_le_mul_of_nonneg_left ((rank_part (V n) s _ _).trans_eq (congrArg _ Submodule.pi_univ_bot.symm)) zero_le_two)
  rw [excess_pi_bot, mul_sum]; exact (relLength_pi₂ ..).trans_le (sum_le_sum fun _ _ => (excess_part_bot (V n) s _).le)

theorem defect_slots_le_card_mul (h : ∀ o, V.IsTame (g + o)) (w) (s : Finset κ) : quotientIrregularity w g (slots V s) ≤ #s * quotientIrregularity w g V := by
  simp only [defect_eq_sum_fault_of_isTame h, defect_eq_sum_fault_of_isTame fun o => tame_slots (h o) s, mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => fault_slots ..

theorem irregularity_bot_eq_zero (p : g.Pos) (w) : quotientIrregularity w g (⊥ : W.Sub) = 0 := by
  rw [defect_eq_sum_fault_of_isTame fun o => .bot (p.add o)]
  exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => tendsto_nhds_unique (tendsto_fault ..) (tendsto_const_nhds.congr fun n => by
    simp only [exactnessDefectAt_eq, Pi.bot_apply, GradedSubmodules.bot_apply, Submodule.pi_univ_bot, Submodule.map_bot, relLength_eq_zero_of_le le_rfl]; simp)

set_option maxHeartbeats 400000 in
theorem test_insert (h : F.Bounds w τ A) (pos : g.Pos) (tame : ∀ o, V.IsTame (g + o)) {s : Finset κ} {T} (out : T ∉ s) :
    |test τ w g V - (test τ w g (slots V (insert T s)) - test τ w g (slots V s))| ≤ F.ruleNearThresholdCost w * A * ((#s + 1) * quotientIrregularity w g V) := by
  refine Frame.le_of_mul_eta (F.ruleNearThresholdCost w * A + F.ruleCostThreshold w) fun η p => le_of_tendsto ((h.tendsto ..).sub ((h.tendsto ..).sub (h.tendsto ..))).abs ?_
  have z := quotientIrregularity_nonneg (w := w) (g := g) (Z := V)
  have near {E : Stage F} (Z : E.Sub) (l : quotientIrregularity w g Z ≤ (#s + 1) * quotientIrregularity w g V) := (eventually_isNear h.plain g Z p).mono fun x k => k (F.slight_zero x) (add_le_add l le_rfl)
  simp only [add_zero] at near
  filter_upwards [h.ready p (((cube W κ).eventually_isSlim_twist w g).and (W.eventually_isSlim_twist w g)), near _ ((defect_slots_le_card_mul tame w s).trans (by linarith)),
    near _ ((defect_slots_le_card_mul tame w (insert T s)).trans (by simp [out])), near (⊥ : W.Sub) ((irregularity_bot_eq_zero pos w).trans_le (by positivity)), near V (le_mul_of_one_le_left z (by simp))]
    with x ⟨_, ω, B, e, t, s₁, s₂⟩ a b c f
  have key := compare_part (Z := V x.2) out (F.rules w x) (Frame.window w x) t (s₁ x.1) (s₂ x.1) a b ⟨fun _ => bot_le, c, f⟩ (mul_nonneg (by positivity) (W.pos _).le)
  have zero := congrArg (τ x.2) (Frame.Bounds.poly_bot (E := W) w g x.1 x.2)
  rw [← sub_zero (τ x.2 (poly w g V x.1 x.2)), ← map_zero (τ x.2), ← zero]
  simp only [poly, map_smul, smul_eq_mul, ← mul_sub]
  exact Frame.abs_le_of_unit (E := W) (key.trans_eq (by rw [Frame.ruleNearThresholdCost, ← e]; push_cast; ring))

theorem test_slots (h : F.Bounds w τ A) (pos : g.Pos) (tame : ∀ o, V.IsTame (g + o)) (s : Finset κ) :
    |test τ w g (slots V s) - #s * test τ w g V| ≤ F.ruleNearThresholdCost w * A * #s * (#s * quotientIrregularity w g V) := by
  induction s using Finset.induction with
  | empty => simp [slots_empty, h.test_bot]
  | insert T s out ih =>
    have k := test_insert h pos tame out
    have : 0 ≤ F.ruleNearThresholdCost w * A * #s * quotientIrregularity w g V := mul_nonneg (by positivity [h.nonneg]) quotientIrregularity_nonneg
    rw [card_insert_of_notMem out, Nat.cast_succ]; rw [abs_le] at k ih ⊢; constructor <;> linarith

end FormsAsCovers.Summit.Products.Narrow
