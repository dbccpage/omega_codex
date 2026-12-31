import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.HullExcess
import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.Basic
import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.FlatLattice
import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformlyTameTerms
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses

noncomputable section
namespace RankTwoForms.Descent.Volumes
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Finset Varieties
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f)
  {X Y : ℕ → Sys (Fun K)} {a : ℕ → ℝ} {p : ℕ → ℝ × ℝ} {τ Λ : ℝ} {C : Type} {c : Lattices.Lat → C} {α β α' β' : C → ℝ}

structure IsEventuallyLargeBlockSeq (a : ℕ → ℝ) (p : ℕ → ℝ × ℝ) : Prop where
  large (R) : ∀ᶠ n in hyperfilter ℕ, R ≤ a n
  flat {τ : ℚ} {ε : ℝ} : 0 < τ → 0 < ε → ∀ᶠ n in hyperfilter ℕ, ∀ᶠ q in S.variety.pads τ, ∃ T, Q.IsFlat q T (p n) (a n) ε
  degree {b b' : ℝ} : 0 ≤ b → 0 ≤ b' → ∀ i, ∀ d > ![b, b'] i, ∀ᶠ n in hyperfilter ℕ, Member.degree (blocksOf (p n) b b') i ≤ d

theorem tendsto_small : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) (hyperfilter ℕ) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

theorem exists_eventually_of_sequences {P : ℕ → ℝ → ℝ × ℝ → Prop} (h : ∀ a p, IsEventuallyLargeBlockSeq Q a p → ∃ n, P n (a n) (p n)) : ∃ n, ∀ᶠ a in atTop, ∀ᶠ p in Descent.late, P n a p := by
  by_contra! no
  choose a no large using fun n : ℕ => ((no n).and_eventually (eventually_ge_atTop (n : ℝ))).exists
  have flat (n : ℕ) : ∀ᶠ p in Descent.late, ∀ j ∈ range n, 0 < Denumerable.ofNat ℚ j → ∀ᶠ q in S.variety.pads (Denumerable.ofNat ℚ j), ∃ T, Q.IsFlat q T p (a n) (1 / (n + 1)) :=
    (eventually_all_finset _).2 fun _ _ => eventually_imp_distrib_left.2 fun h => Q.exists_flat _ (mod_cast h) (by positivity)
  choose p no flat degree using fun n : ℕ => ((no n).and_eventually ((flat n).and (eventually_abs_degree_blocksOf_sub_le (a n) (ε := 1 / (n + 1)) (by positivity)))).exists
  replace large (R) : ∀ᶠ n in hyperfilter ℕ, R ≤ a n := Nat.hyperfilter_le_atTop ((tendsto_atTop_mono large tendsto_natCast_atTop_atTop).eventually_ge_atTop R)
  refine (h a p ⟨large, fun {τ ε} t e => ?_, fun {b b'} b0 b0' i d l => ?_⟩).elim no
  · filter_upwards [tendsto_small.eventually_le_const e, Nat.hyperfilter_le_atTop (eventually_gt_atTop (Denumerable.eqv ℚ τ))] with n l m
    have k := flat n _ (mem_range.2 m)
    rw [show Denumerable.ofNat ℚ (Denumerable.eqv ℚ τ) = τ from (Denumerable.eqv ℚ).symm_apply_apply τ] at k
    filter_upwards [k t, S.variety.pads_over _] with q h o using h.imp fun _ h => h.mono o.2.le le_rfl l
  · filter_upwards [large b, large b', tendsto_small.eventually_le_const (sub_pos.2 l)] with n u v l
    linarith [(abs_le.1 (degree n b ⟨b0, u⟩ b' ⟨b0', v⟩ i)).2]

theorem exists_error {P : ℝ → ℝ → ℝ × ℝ → Prop} (h : ∀ a p, IsEventuallyLargeBlockSeq Q a p → ∃ n : ℕ, P (1 / (n + 1)) (a n) (p n)) : ∃ δ > 0, ∀ᶠ a in atTop, ∀ᶠ p in Descent.late, P δ a p :=
  let ⟨n, h⟩ := exists_eventually_of_sequences Q (P := fun n => P (1 / (n + 1))) h
  ⟨_, by positivity, h⟩

variable (S f) in
abbrev members (t : ℕ → Multiset Member) (n : ℕ) : Sys (Fun K) := sysOver S f (S.prod (t n))

theorem rational_of_degrees {d : Fin 2 → ℝ} (x : ∀ n, (S.surf.map f).Fixed (X n)) (h : ∀ i, ∀ c > d i, ∀ᶠ n in hyperfilter ℕ, (S.surf.map f).degrees (X n) i ≤ c) :
    (family S f).Rational X ∧ ∀ i, (family S f).deg X i ≤ d i :=
  (Over.rational_of_terms (𝓕 := family S f) (.of_forall fun n => (x n).isOver) (.of_forall x) fun i c l =>
    (h i c l).mono fun n h => by simpa [← degree_cls (x n)] using! h).imp_right And.left

variable (S f) in
theorem rational_members {t} {d : Fin 2 → ℝ} (h : ∀ i, ∀ c > d i, ∀ᶠ n in hyperfilter ℕ, Member.degree (t n) i ≤ c) :
    (family S f).Rational (members S f t) ∧ ∀ i, (family S f).deg (members S f t) i ≤ d i :=
  rational_of_degrees (fun _ => fixed_prod ..) fun i c l => (h i c l).mono fun _ => (degrees_prod_le ..).trans

theorem exists_separators [Fintype C] (m : ∀ i, MeasurableSet (c ⁻¹' {i})) : ∃ t, (∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∀ i, Separator Q c (t n) ε i) ∧
    (family S f).Rational (members S f t) ∧ ∀ i, (family S f).deg (members S f t) i ≤ 0 := by
  choose t small h using fun n : ℕ => exists_separator Q m (ε := 1 / (n + 1)) (by positivity)
  refine ⟨t, fun ε e => (tendsto_small.eventually_le_const e).mono fun n l i => (h n i).mono le_rfl l, rational_members S f (d := fun _ => 0) fun i d l => ?_⟩
  filter_upwards [(tendsto_small.const_mul (Fintype.card C : ℝ)).eventually_le_const (by rwa [mul_zero])] with n k
  refine le_trans (Multiset.sum_map_le_sum_map _ _ fun m _ => ?_) ((small n).trans k)
  have := m.skew_nonneg
  fin_cases i <;> dsimp [Member.size] <;> nlinarith [m.pos 0, m.pos 1]

variable (S) in
abbrev eventualPadFilter (τ : ℝ) : Filter (ℕ × Sys Ω × ℝ) := Filter.curry (hyperfilter ℕ) (S.variety.pads τ)

theorem le_of_tendsto_of_eventually_pads_le {φ ψ : ℕ × Sys Ω × ℝ → ℝ} {u v : ℝ} (t : 0 < τ) (h : Tendsto φ (eventualPadFilter S τ) (𝓝 u)) (k : Tendsto ψ (eventualPadFilter S τ) (𝓝 v))
    (l : ∀ᶠ n in hyperfilter ℕ, ∀ᶠ q in S.variety.pads τ, φ (n, q) ≤ ψ (n, q)) : u ≤ v :=
  have := S.variety.pads_neBot t
  le_of_tendsto_of_tendsto_of_frequently h k ((frequently_curry_iff _).2 (l.mono fun _ h => h.frequently).frequently)

theorem tendsto_padHull (x : (family S f).Rational X) (t : 0 < τ) (l : 0 ≤ Λ) :
    Tendsto (fun z => padHull S f z.2 (X z.1) Λ) (eventualPadFilter S τ) (𝓝 ((family S f).hullAt X (fun _ => τ) Λ)) := by
  refine tendsto_nhds.2 fun s o m => eventually_curry_iff.2 ?_
  filter_upwards [x.over, ((family S f).tendsto_lim (x.over.mono fun _ x => termHull_mem x t l)).eventually (o.mem_nhds m)] with n x m
  have := (((S.surf.map f).V.tendsto_pads τ x l).comp (tendsto_sysOver_pads S f t)).eventually (o.mem_nhds (by simpa [Stable.termHull] using! m))
  rwa [Surf.const_eq] at this

structure HasFibreRectangles (a : ℕ → ℝ) (p : ℕ → ℝ × ℝ) (c : Lattices.Lat → C) (X : ℕ → Sys (Fun K)) (α β : C → ℝ) : Prop where
  late : IsEventuallyLargeBlockSeq Q a p
  measurable (i) : MeasurableSet (c ⁻¹' {i})
  rational : (family S f).Rational X
  pos (i) : 0 ≤ α i ∧ 0 ≤ β i
  rect {ε} : 0 < ε → ∀ᶠ n in hyperfilter ℕ, ∃ M, Q.IsLattice Q.w (X n) M ∧ ∀ i, Q.HasRect (M.map red) (X n).rank (c ⁻¹' {i}) (a n) (p n) (α i) (β i) ε

variable {Q}

theorem HasFibreRectangles.mul (x : HasFibreRectangles Q a p c X α β) (y : HasFibreRectangles Q a p c Y α' β') : HasFibreRectangles Q a p c (X * Y) (α + α') (β + β') := by
  refine ⟨x.late, x.measurable, x.rational.mul y.rational, fun i => ⟨add_nonneg (x.pos i).1 (y.pos i).1, add_nonneg (x.pos i).2 (y.pos i).2⟩, fun e => ?_⟩
  filter_upwards [x.rect (half_pos e), y.rect (half_pos e)] with n ⟨_, l, h⟩ ⟨_, l', h'⟩
  exact ⟨_, l.mul l', fun i => by simpa using rect_mul (h i) (h' i)⟩

theorem HasFibreRectangles.pow (x : HasFibreRectangles Q a p c X α β) {m : ℕ} (l : 1 ≤ m) : HasFibreRectangles Q a p c (X ^ m) (m • α) (m • β) := by
  induction m, l using Nat.le_induction with
  | base => simpa
  | succ m _ h => rw [pow_succ, succ_nsmul, succ_nsmul]; exact h.mul x

end RankTwoForms.Descent.Volumes
