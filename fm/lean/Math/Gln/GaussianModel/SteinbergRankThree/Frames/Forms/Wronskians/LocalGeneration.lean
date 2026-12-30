import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.NeumannLemma
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.Range

noncomputable section

namespace SteinbergRankThree.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory MulOpposite Matrix
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] {A : σ → (P → Cl) → P → Cl} {r : ℝ}

open Dim in
theorem exists_generators (h : IsProjection A r) (J : Jets K P) :
    ∃ (S : Finset P) (b : S → J.Fun), ∀ u, J.app A u = ∑ y : S, op (J.app A u y) • J.app A (b y) := by
  classical
  obtain ⟨𝕜, S, D, e, -, b, p⟩ := exists_dual J h
  have o (y) := ordinary_jetMat J fun R => (b R).imp fun _ h => h.mono fun _ h v => (h (y, v)).1
  choose s fix j using fun y => exists_fixed J h.isOper fun R => (b R).imp fun _ h => h.mono fun _ h v => h (y, v)
  have j (x y : S) : ordOp K J.chart (mask J D x) * s y x = if x = y then ordOp K J.chart (mask J D x) else 0 := by
    rw [j, ← ordOp_mul _ (ordinary_mask ..) (o y x), ordOp_congr _ (b := fun i => if x = y then mask J D x i else 0)]
    · split_ifs <;> simp
    filter_upwards [p] with i p
    ext u v
    rw [mask, diagonal_mul]
    by_cases d : (x, u) ∈ D i
    · rw [jetMat, of_apply, ← jets_apply _ S i _ (x, u), p.2.1 _ _ d]
      obtain rfl | q := eq_or_ne x y
      · simp [diagonal_apply, d]
      · simp [q]
    · split_ifs <;> simp [diagonal_apply, d]
  refine ⟨S, s, fun u => ?_⟩
  have : J.app A (u - ∑ y : S, op (J.app A u y) • s y) = 0 := DFunLike.ext _ _ fun z =>
    app_eq_zero J D h.isOper (o · z) (p.mono fun i p => ⟨p.1, fun f a => by rw [p.2.2 f a]⟩) (funext fun x => by
      simp only [map_sub, map_sum, map_smul, fix]; simp [read_apply, j])
  simpa [sub_eq_zero] using this

variable [TopologicalSpace H] [MeasureSpace H] {Z V : Set H}

def Fills (L : Cuts K P H) (Z : Set H) (A : L.End) (s : L.Fun) : Prop := ∀ u, ∃ a : (Bop K)ᵐᵒᵖ, a • L.only Z (A s) = L.only Z (A u)

section
variable {L : Cuts K P H} {s : L.Fun}

theorem Fills.mono {B} (h : Fills L V B s) (v : MeasurableSet V) (m : MeasurableSet Z) (l : Z ⊆ V) : Fills L Z B s := fun u =>
  (h u).imp fun a e => by simpa [L.only_only m v, Set.inter_eq_left.2 l] using congrArg (L.only Z) e

theorem Fills.eventually (f : Fills L V (L.app A) s) (h : IsProjection A r) : ∀ᶠ e in 𝓝 0, Fills L V (L.app A) (s + e) := by
  obtain ⟨S, b, k⟩ := exists_generators h L.toJets
  choose a f using f
  have c : Continuous fun e : L.Fun => 1 + ∑ y : S, (a (b y)).unop * L.app A e y := continuous_const.add <| continuous_finsetSum _ fun y _ =>
    continuous_const.mul ((Jets.continuous_eval _).comp (Jets.continuous_app h.isOper))
  filter_upwards [(c.tendsto' 0 1 (by simp)).eventually (Units.isOpen.mem_nhds isUnit_one)] with e ⟨x, q⟩ u
  have : L.only V (L.app A (s + e)) = op x.1 • L.only V (L.app A s) := by
    rw [q, map_add]; conv_lhs => rw [k e]
    simp [add_smul, Finset.sum_smul, mul_smul, f]
  exact ⟨a u * op x⁻¹.1, by rw [this, smul_smul, mul_assoc, ← op_mul]; simp [f]⟩

end

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [X : IsLamination P Γ H]

variable (P) in
include X in
theorem eventually_smallSets_return_of_cofinite (g : H) {p : Γ → Prop} (h : ∀ᶠ γ in cofinite, p γ) :
    ∀ᶠ Z in (𝓝 g).smallSets, ∀ γ ≠ 1, (∃ x ∈ Z, γ • x ∈ Z) → p γ := by
  lamination_instances P Γ H
  have k (γ : Γ) (_ : γ ∈ {γ | ¬p γ}) : ∀ᶠ Z in (𝓝 g).smallSets, γ ≠ 1 → ∀ x ∈ Z, γ • x ∉ Z := eventually_imp_distrib_left.2 fun n => by
    obtain ⟨U, V, u, v, d⟩ := t2_separation_nhds (mt (X.free (γ := γ) (g := g)) n)
    filter_upwards [eventually_smallSets_subset.2 v, eventually_smallSets_subset.2 ((continuous_const_smul γ).continuousAt u)] with Z a b x m k
    exact Set.disjoint_left.1 d (b m) (a k)
  filter_upwards [(eventually_all_finite h).2 k] with Z k γ n ⟨x, a, b⟩ using by_contra (k γ · n x a b)

variable {L : Label K P Γ H} {j : Cocycle σ P Γ} {F e : L.Fun}

omit X in
theorem only_mem_ball {R t} (h : F ∈ L.ball R t) (Z) : L.only Z F ∈ L.ball R t := by
  simpa [L.coe_only] using (Jets.mem_ball.1 h).mul_left (u := 0) (L.off_cut Z) (by simpa using L.norm_cut Z)

theorem decays_only (h : L.Decays j F) (m : MeasurableSet Z) : L.Decays j (L.only Z F) :=
  Jets.summable_iff.2 fun R t => (Jets.summable_iff.1 h R t).mono fun γ h => L.act_only γ m F ▸ only_mem_ball h _

theorem eventually_near (h : L.Decays j F) (g : H) {U} (n : U ∈ 𝓝 (0 : L.Fun)) :
    ∀ᶠ Z in (𝓝 g).smallSets, MeasurableSet Z → L.only Z (L.series j (L.only Z F)) - L.only Z F ∈ U := by
  classical
  obtain ⟨⟨R, t⟩, -, l⟩ := L.hasBasis_ball.mem_iff.1 n
  filter_upwards [eventually_smallSets_return_of_cofinite P g (Jets.summable_iff.1 h R t)] with Z k m
  rw [← (((decays_only h m).hasSum.map (L.only Z) (L.continuous_only Z)).sub (hasSum_ite_eq 1 (L.only Z F))).tsum_eq]
  refine l (tsum_mem (AddSubgroup.isClosed_of_isOpen _ (AddSubgroup.isOpen_of_mem_nhds _ (L.ball_mem_nhds R t))) fun γ => ?_)
  split_ifs with o
  · simp [o, Label.act_one, L.only_only, m]
  rw [sub_zero, Function.comp_apply, L.act_only γ m, L.only_only m (L.measurable_smul m γ)]
  obtain e | ⟨_, a, x, b, rfl⟩ := (Z ∩ γ • Z).eq_empty_or_nonempty
  · rw [e, L.only_empty]; exact zero_mem _
  · exact only_mem_ball (k γ o ⟨x, b, a⟩) _

theorem fills_series (h : IsProjection A r) (d : L.Decays j F) {g : H}
    (f : ∀ᶠ Z in (𝓝 g).smallSets, MeasurableSet Z → Fills L.toCuts Z (L.app A) (F + e)) :
    ∀ᶠ Z in (𝓝 g).smallSets, MeasurableSet Z → Fills L.toCuts Z (L.app A) (L.series j (L.only Z F) + e) := by
  lamination_instances P Γ H
  obtain ⟨V, n, v, f⟩ := f.exists_measurable_mem_of_smallSets
  filter_upwards [eventually_near d g ((f v).eventually h), eventually_smallSets_subset.2 n] with Z k l m u
  refine (Fills.mono (k m) v m l u).imp fun a q => ?_
  rw [← q, L.only_app _ h.isOper, L.only_app _ h.isOper]
  congr 2; simp [L.only_only m m]; abel

end SteinbergRankThree.Lam.Wronskian
