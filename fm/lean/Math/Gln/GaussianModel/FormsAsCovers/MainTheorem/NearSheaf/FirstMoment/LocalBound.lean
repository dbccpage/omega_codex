import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FactorTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.FarNearClassAnnihilation

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space Fibres Filter Topology NumberField Real
open Grand (HasField Fld frank)
open Grand.Limit (Divisors units)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Near.Copy (whole)
open GaussianFoundations.Ideles (Place)

variable {P : Type} [Divisors P] {n N d m : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] [IsGauss (Fld n)] {T : Sheaves P}
  {pr pr' : P → Pair n} {S : Finset (Place (Fld n))} {G D U V : P → ℝ} {c s : ℝ} {ζ : Exact.Class P} {H : (convex P).Convex}

variable (pr S) in
def IsBoundedOver (χ : T.Ob → ℝ) : Prop := T.Additive (fun _ => True) χ ∧ ∀ 𝔭 ∈ S, ∃ a, T.IsTest (T.LiesOn (special pr 𝔭)) a χ

theorem IsBoundedOver.op {χ : T.Ob → ℝ} (h : IsBoundedOver pr S χ) (θ) : IsBoundedOver pr S (T.op θ χ) :=
  ⟨thick_top.additive_op h.1 _, fun 𝔭 i => (thick_liesOn _).exists_op (h.2 𝔭 i).choose_spec _⟩

variable (H) in
abbrev after (ν : (Deg H → ℝ) →ₗ[ℝ] ℝ) (χ : T.Ob → ℝ) (M : T.Ob) : ℝ := ν (hilbertOf H χ M)

theorem after_op (div : T.Div = Deg H) (ν θ) (χ : T.Ob → ℝ) : after H ν (T.op θ χ) = T.op θ (after H ν χ) := funext fun M => by
  have comm (x F) : ν (Fibres.translate H x F) = Fibres.translate H x (lifted ν F) 0 := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | single g r => simp only [Fibres.translate, AddMonoidAlgebra.lift_single, LinearMap.smul_apply, map_smul]; exact congrArg (r • ν ·) (funext fun u => congrArg F (by simp [add_comm]))
  refine (congrArg ν (derive_eq div θ χ M)).symm.trans ((comm ..).trans ?_)
  exact (congrArg (derive H T.C θ · 0) (lifted_eq div ν)).trans ((congrFun (derive_eq div θ (after H ν χ) M) 0).trans (congrArg _ (T.twist_zero _)))

theorem IsSquare.isBoundedOver (h : IsSquare pr pr') (rank : 3 ≤ frank n) {F σ} (e : Extends (N := N) pr' V ζ F σ) (w : IsShort F σ) (good : ∀ 𝔭 ∈ S, ↑N ∉ 𝔭.asIdeal)
    (div : U ∈ (whole P).Div) (pos : 0 ≤ U) (le : U ≤ V ⊔ 0) :
    ∀ᶠ T in theories P d, ∀ ⦃H⦄ ⦃χ : T.Ob → ℝ⦄, T.Div = Deg H → IsBoundedOver pr S χ → IsBoundedOver pr S (after H (hilbertTest H d ζ U) χ) := by
  have z (𝔭 i) := h.special_eq ▸ isSpecial h.snd (Nat.le_of_succ_le rank) (good 𝔭 i)
  filter_upwards [eventually_true, S.eventually_all.2 fun 𝔭 i => limit_test d (U := U) (fun _ a b c => computes rank e (z 𝔭 i) w a b (c.trans (sup_le le le_sup_right)))
    (e.exists_sum (z 𝔭 i).1).1 ((z 𝔭 i).isLocal w) isLocal_id (z 𝔭 i).1.div div pos] with T true limit H χ all b
  have := (agrees_hilbertTest (H := H) d ζ U).isLimit all true.const_eq b.1
  exact ⟨this.1, fun 𝔭 i => (limit 𝔭 i (b.2 𝔭 i).choose_spec this).1⟩

omit [Divisors P] in
theorem points_smul' {Q a χ} (q : T.IsThick Q) (test : T.IsTest Q a χ) (pos : 0 ≤ c) {l : List (P → ℝ)} (div : ∀ υ ∈ l, υ ⊔ 0 ∈ T.Div) :
    ∀ M, Q M → T.op (points (l.map (c • ·))) χ M = (c ^ l.length • T.op (points l) χ) M := by
  induction l with
  | nil => simp
  | cons υ l i =>
    obtain ⟨div, rest⟩ := List.forall_mem_cons.1 div
    intro M m
    have cons (υ : P → ℝ) (l) : points (υ :: l) = .X (υ ⊔ 0) * points l := rfl
    rw [List.map_cons, cons, cons, op_mul, op_mul, q.op_congr (i rest) _ m, map_smul, Pi.smul_apply, show c • υ ⊔ 0 = c • (υ ⊔ 0) by ext; simp [mul_max_of_nonneg _ _ pos],
      q.op_X_smul (q.exists_op test _).choose_spec m div]
    exact (mul_assoc ..).symm

variable {K : FactorListData P n} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {ρ : ℝ → ℝ} (h : K.IsTrue N φ pr ρ) (good : ∀ 𝔭 ∈ S, ↑N ∉ 𝔭.asIdeal)
include h good

theorem exists_glued (s) : ∀ᶠ T in theories P d, ∀ ⦃χ : T.Ob → ℝ⦄, IsBoundedOver pr S χ → ∃ u, Glues pr T S (fun 𝔭 => weightTestProduct N φ K.forms (special pr 𝔭) (cutoffAt n ρ s) T χ) u := by
  filter_upwards [eventually_theories_of_rich (exists_glues h.family S), S.eventually_all.2 fun 𝔭 i => (h.lifts (d := d) (good 𝔭 i) s).1.bound] with T glue bound χ b
  exact glue _ fun 𝔭 i => ((bound 𝔭 i).choose_spec (b.2 𝔭 i).choose_spec).1

variable (meet : Meet G D c pr S) (le : D ≤ K.V s ⊔ 0)
include meet le

theorem test_eq_res : ∀ᶠ T in theories P d, ∀ ⦃H χ M u⦄, T.Div = Deg H → IsBoundedOver pr S χ → T.LiesOn G M →
    Glues pr T S (fun 𝔭 => weightTestProduct N φ K.forms (special pr 𝔭) (cutoffAt n ρ s) T (T.op (points K.lines) χ)) u → after H (K.test d s D H) χ M = T.res D u M := by
  have e : (K.classes s).map (·.2) ++ K.spare.map (exp s • ·) = K.lines.map (exp s • ·) := by simp [FactorListData.classes, FactorListData.lines]
  have loc (𝔭 i) := (h.lifts (d := d) (good 𝔭 i) s).1
  filter_upwards [lineTest_eq' (d := d) meet le (h.div s) (e ▸ List.forall_mem_map.2 fun υ i => Submodule.smul_mem _ _ (h.unit υ i)) fun 𝔭 i => h.lifts (good 𝔭 i) s,
    eventually_theories_of_rich ((eventually_all_finite K.lines.finite_toSet).2 fun υ i => eventually_div (unit_div (h.unit υ i))),
    S.eventually_all.2 fun 𝔭 i => (loc 𝔭 i).linear.and ((loc 𝔭 i).congr (meet.special_div 𝔭))] with T eq div rules H χ M u all b on glue
  refine (congrArg (exp (-s) ^ K.lines.length * ·) (eq (u := exp s ^ K.lines.length • u) all b.1 b.2 on
    ⟨fun _ _ _ e x y z => (congrArg (_ * ·) (glue.1 e x y z)).trans (mul_add ..), fun {𝔭 M} i m => ?_⟩)).trans ?_
  · have t (θ) := ((b.op θ).2 𝔭 i).choose_spec
    rw [e, (rules 𝔭 i).2 (t _) ((t _).smul _) (fun M m _ => points_smul' (thick_liesOn _) (b.2 𝔭 i).choose_spec (exp_pos s).le div M m) M m m, Pi.smul_apply, glue.eq i m]
    simpa using ((rules 𝔭 i).1 (t (points K.lines)) (t 1) (exp s ^ K.lines.length) 0 M m).symm
  simp [res, exp_neg]

theorem test_eq_class (valid : ζ.IsValid m) (same : ∀ 𝔭 ∈ S, Computes d (K.V s) (special pr 𝔭) ζ (weightTestProduct N φ K.forms (special pr 𝔭) (cutoffAt n ρ s))) :
    ∀ᶠ T in theories P d, ∀ ⦃H χ M⦄, T.Div = Deg H → IsBoundedOver pr S χ → T.LiesOn G M →
      after H (K.test d s D H) χ M = after H (hilbertTest H d ζ D) (T.op (points K.lines) χ) M := by
  filter_upwards [test_eq_res h good meet le, meet.tendsto valid same le, eventually_theories_of_rich (degree_eq valid meet.div meet.nonneg), exists_glued h good s, eventually_true]
    with T eq lim deg glue true H χ M all b on
  have t := b.op (points K.lines)
  obtain ⟨u, g⟩ := glue t
  exact (eq all b on g).trans (hilbertTest_eq all true.const_eq (((lim (t.1.mono (by simp)) t.2 g M on).congr (deg thick_top t.1 trivial)).mono_left Nat.hyperfilter_le_atTop)).symm

theorem test_half (half : Meet G ((2⁻¹ : ℝ) • D) c pr S) : ∀ᶠ T in theories P d, ∀ ⦃H χ M⦄, T.Div = Deg H → IsBoundedOver pr S χ → T.LiesOn G M →
    after H (K.test d s D H) χ M = 2 * after H (K.test d s ((2⁻¹ : ℝ) • D) H) χ M := by
  have e : (2⁻¹ : ℝ) • D + (2⁻¹ : ℝ) • D = D := by module
  have l := (le_add_of_nonneg_left half.nonneg).trans e.le
  filter_upwards [test_eq_res h good meet le, test_eq_res h good half (l.trans le), exists_glued h good s, eventually_theories_of_rich (eventually_div half.div), eventually_theories_of_rich (eventually_inf meet.left meet.div)]
    with T a b glue div inf H χ M all t on
  obtain ⟨u, g⟩ := glue (t.op (points K.lines))
  rw [a all t on g, b all t on g, two_mul, ← (thick_liesOn G).res_add ⟨div, half.nonneg⟩ ⟨div, half.nonneg⟩ (g.1.mono fun N k => meet.liesOn (inf N k.1 (e ▸ k.2))) on, e]

end FormsAsCovers.Summit.Near
