import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Chart
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.TowerFiltration
import Gln.GaussianModel.AllRanks.Limit.ConvexDivisors

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology

def convex (P : Type) [Divisors P] : Tests.Space P :=
  ⟨⟨⟨⟨{u | IsConvex u}, Divisors.add_mem⟩, Divisors.unit_mem (zero_mem _)⟩, fun c _ => Divisors.smul_mem c.2⟩, Divisors.sup_mem⟩

@[simp] theorem mem_convex {P : Type} [Divisors P] {u : P → ℝ} : u ∈ (convex P).Convex ↔ IsConvex u := .rfl

structure Model (P : Type) [Divisors P] (d : ℕ) where
  k : Type
  F : Type
  [ground : OpField k]
  [algebra : Algebra ℚ k]
  [field : OpField F]
  [consts : Consts k F]
  [points : HasPoints k F]
  E : ℕ → Type
  [group : ∀ n, AddCommGroup (E n)]
  [module : ∀ n, Module ℚ (E n)]
  chart (n : ℕ) : Chart k F (E n) d
  val (n : ℕ) : P → Val (E n)
  unit (n : ℕ) (φ : E n) : (val n · φ) ∈ units P
  mono {m n : ℕ} : m ≤ n → ∃ f, (chart m).Maps (chart n) id f ∧ ∀ p, (val n p).comp f = val m p
  weak : P → ℝ
  le_weak (p : P) : majorant p ≤ weak p
  dense {D : P → ℝ} : IsConvex D → ∀ ε > 0, ∃ n Q, IsPolytope Q ∧ ∀ p, |Q (val n p) - D p| ≤ ε * weak p
  vol : (P → ℝ) → ℝ
  vol_eq {n : ℕ} {Q} : IsPolytope Q → (chart n).variety.vol Q = vol (Q ∘ val n)
  vol_near {u : P → ℝ} : IsConvex u → ∀ ε > 0, ∃ δ > 0, ∀ v, IsConvex v → (∀ p, |v p - u p| ≤ δ * weak p) → |vol v - vol u| ≤ ε

attribute [instance] Model.ground Model.algebra Model.field Model.consts Model.points Model.group Model.module

namespace Model
variable {P : Type} [Divisors P] {d : ℕ} (X : Model P d) {u v : P → ℝ}

structure Over where
  K : Type
  F : Type
  [ground : OpField K]
  [algebra : Algebra ℚ K]
  [field : OpField F]
  [consts : Consts K F]
  [points : HasPoints K F]
  change : Change X.k X.F K F

attribute [instance] Over.ground Over.algebra Over.field Over.consts Over.points

abbrev self : X.Over := ⟨X.k, X.F, .id ..⟩

theorem weak_pos (p : P) : 0 < X.weak p := (majorant_pos p).trans_le (X.le_weak p)

theorem exists_le_weak (c : IsConvex u) : ∃ M > 0, ∀ p, |u p| ≤ M * X.weak p :=
  let ⟨M, l⟩ := Divisors.exists_le c
  ⟨max M 1, by positivity, fun p => (l p).trans (mul_le_mul (le_max_left ..) (X.le_weak p) (majorant_pos p).le (by positivity))⟩

theorem isConvex {n Q} (q : IsPolytope Q) : IsConvex (Q ∘ X.val n) := by
  obtain ⟨s, h, rfl⟩ := q
  induction h using Finset.Nonempty.cons_induction with
  | singleton a => exact Divisors.unit_mem (X.unit n a)
  | cons a s _ h ih => simp only [Finset.sup'_cons h]; exact Divisors.sup_mem (Divisors.unit_mem (X.unit n a)) ih

structure Near (D : P → ℝ) (Q : ∀ n, Val (X.E n) → ℝ) : Prop where
  convex : IsConvex D
  polytope (n) : IsPolytope (Q n)
  lim : ∀ ε > (0 : ℝ), ∀ᶠ n in late, ∀ p, |Q n (X.val n p) - D p| ≤ ε * X.weak p

namespace Near
variable {X} {Q Q' : ∀ n, Val (X.E n) → ℝ}

theorem of_eq (q : ∀ n, IsPolytope (Q n)) (h : ∀ᶠ n in late, Q n ∘ X.val n = u) : X.Near u Q := ⟨let ⟨n, e⟩ := h.exists; e ▸ X.isConvex (q n), q,
  fun ε z => h.mono fun _ e p => by simpa [← e] using (mul_pos z (X.weak_pos p)).le⟩

theorem zero : X.Near 0 0 := .of_eq (fun _ => .zero) (.of_forall fun _ => rfl)

theorem add (h : X.Near u Q) (k : X.Near v Q') : X.Near (u + v) (Q + Q') := ⟨Divisors.add_mem h.1 k.1, fun n => (h.2 n).add (k.2 n), fun ε q =>
  ((h.3 _ (half_pos q)).and (k.3 _ (half_pos q))).mono fun _ h p => by have := h.1 p; have := h.2 p; dsimp; grind⟩

theorem sup (h : X.Near u Q) (k : X.Near v Q') : X.Near (u ⊔ v) (Q ⊔ Q') := ⟨Divisors.sup_mem h.1 k.1, fun n => (h.2 n).sup (k.2 n), fun ε q =>
  ((h.3 ε q).and (k.3 ε q)).mono fun _ h p => (abs_max_sub_max_le_max ..).trans (max_le (h.1 p) (h.2 p))⟩

theorem bound (h : X.Near u Q) : ∃ M > 0, (∀ p, |u p| ≤ M * X.weak p) ∧ ∀ᶠ n in late, ∀ p, |Q n (X.val n p)| ≤ M * X.weak p :=
  let ⟨M, q, b⟩ := X.exists_le_weak h.1
  ⟨M + 1, by linarith, fun p => by linarith [b p, X.weak_pos p], (h.3 1 one_pos).mono fun _ h p => by have := h p; have := b p; grind⟩

theorem smul (h : X.Near u Q) {t : ℕ → ℚ} {c : ℝ} (z : ∀ n, 0 ≤ t n) (lim : Tendsto (fun n => (t n : ℝ)) late (𝓝 c)) :
    X.Near (c • u) fun n => (t n : ℝ) • Q n := by
  refine ⟨Divisors.smul_mem (ge_of_tendsto' lim fun n => mod_cast z n) h.1, fun n => (h.2 n).ratCast_smul (z n), fun ε q => ?_⟩
  obtain ⟨M, z, -, b⟩ := h.bound
  obtain ⟨δ, p, s⟩ := exists_pos_mul_lt q (M + |c|)
  filter_upwards [b, h.3 δ p, lim.eventually (eventually_abs_sub_lt c p)] with n b h t' p
  have := X.weak_pos p
  rw [show ((t n : ℝ) • Q n) (X.val n p) - (c • u) p = (t n - c) * Q n (X.val n p) + c * (Q n (X.val n p) - u p) by dsimp; ring]
  grw [abs_add_le, abs_mul, abs_mul, t', b, h, ← s]; linarith

theorem tendsto (h : X.Near u Q) : Tendsto (fun n => (X.chart n).variety.vol (Q n)) late (𝓝 (X.vol u)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε q => let ⟨δ, p, l⟩ := X.vol_near h.1 ε q
    (h.3 δ p).mono fun n e => X.vol_eq (h.2 n) ▸ l _ (X.isConvex (h.2 n)) e

end Near

theorem exists_isPolytope_comp_val_eq {m Q} (q : IsPolytope Q) (n : ℕ) : ∃ R, IsPolytope R ∧ (m ≤ n → R ∘ X.val n = Q ∘ X.val m) := by
  by_cases l : m ≤ n
  · obtain ⟨f, -, e⟩ := X.mono l
    exact ⟨_, q.comp f, fun _ => funext fun p => congrArg Q (e p)⟩
  · exact ⟨0, .zero, fun h => (l h).elim⟩

theorem exists_near (c : IsConvex u) : ∃ Q, X.Near u Q := by
  obtain ⟨J, top, h⟩ := Tests.Tower.exists_slow (F := fun n j => ∃ Q, IsPolytope Q ∧ (0 < j → ∀ p, |Q (X.val n p) - u p| ≤ (j : ℝ)⁻¹ * X.weak p))
    (fun _ => ⟨0, .zero, by simp⟩) fun j => by
      obtain ⟨m, Q, q, l⟩ := X.dense c (max j 1 : ℕ)⁻¹ (by positivity)
      filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop m)] with n k
      obtain ⟨R, r, e⟩ := X.exists_isPolytope_comp_val_eq q n
      exact ⟨R, r, fun z p => by simpa only [show R (X.val n p) = _ from congrFun (e k) p, max_eq_left (show 1 ≤ j from z), Function.comp] using l p⟩
  choose Q q l using h
  refine ⟨Q, c, q, fun ε z => ?_⟩
  filter_upwards [top.eventually_gt_atTop 0, top.eventually ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const z)] with n a b p
  exact (l n a p).trans (mul_le_mul_of_nonneg_right b (X.weak_pos p).le)

theorem tendsto_vol (a : IsConvex u) (b : IsConvex v) : Tendsto (fun t : ℝ => X.vol (t • u + v)) (𝓝[>] 0) (𝓝 (X.vol v)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε q => ?_
  obtain ⟨⟨M, p, l⟩, δ, z, h⟩ := And.intro (X.exists_le_weak a) (X.vol_near b ε q)
  filter_upwards [Ioo_mem_nhdsGT (div_pos z p)] with t ⟨z, o⟩
  refine h _ (Divisors.add_mem (Divisors.smul_mem z.le a) b) fun x => ?_
  have := X.weak_pos x
  grw [Pi.add_apply, add_sub_cancel_right, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos z, l, ← mul_assoc, (lt_div_iff₀ p).1 o]

def first : P → ℝ := (X.chart 0).H ∘ X.val 0

theorem isConvex_first : IsConvex X.first := X.isConvex (X.chart 0).polytope

theorem first_nonneg : 0 ≤ X.first := fun _ => (X.chart 0).variety.H_nonneg _

theorem vol_first : 0 < X.vol X.first := X.vol_eq (X.chart 0).polytope ▸ (X.chart 0).variety.vol_pos

namespace Over
variable {X} (Y : X.Over)

abbrev variety (n : ℕ) : Variety Y.K (X.E n) d := ((X.chart n).map Y.change).variety

abbrev tower : Tests.Tower Y.K d P where
  E := X.E
  X := Y.variety
  Near := X.Near
  polytope := Near.polytope
  zero := .zero
  add := .add
  sup := .sup
  smul {_ _ c} h p := let ⟨q, _, l, t⟩ := c.exists_seq_rat_strictAnti_tendsto
    ⟨_, h.smul (t := q) (fun n => mod_cast p.trans (l n).le) (t.mono_left Nat.hyperfilter_le_atTop)⟩
  vol := X.vol
  tendsto h := h.tendsto.congr fun n => ((X.chart n).vol_map Y.change _).symm
  narrow := by
    obtain ⟨Q, h⟩ := X.exists_near X.isConvex_first
    replace h := sup_of_le_left X.first_nonneg ▸ h.sup .zero
    have k (j : ℕ) := h.smul (t := fun _ => 1 / (j + 1)) (fun _ => by positivity) tendsto_const_nhds
    refine ⟨_, _, ?_, fun j => ⟨k j, ?_, ?_⟩, fun U R r => (X.tendsto_vol h.1 r.1).comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun _ => ?_⟩)⟩
    · exact fun i j l n G => mul_le_mul_of_nonneg_right (by gcongr) le_sup_right
    · exact fun n G => mul_nonneg (by positivity) le_sup_right
    · have z : (0 : ℚ) < 1 / (j + 1) := by positivity
      generalize (1 / (j + 1) : ℚ) = q at z
      exact (mul_pos (pow_pos (mod_cast z) d) (X.chart 0).variety.vol_pos).trans_eq
        ((Variety.vol_smul (X.chart 0).variety (X.chart 0).polytope z.le).symm.trans (X.vol_eq ((X.chart 0).polytope.ratCast_smul z.le)))
    · push_cast; exact tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Set.mem_Ioi.2 (by positivity)

abbrev Ring : Type := ℕ → UltraPower Y.F late

def all : Tests.Filtration (convex P) d Y.Ring where
  sec := Y.tower.sec
  one := Y.tower.whole.one
  mul := Y.tower.whole.mul
  X := 0
  mem := Y.tower.whole.mem
  IsChart := Y.tower.whole.IsChart
  params c := (Y.tower.whole.params (X.exists_near c)).imp fun _ h => ⟨h.1, h.2.1, fun Q q => h.2.2 Q (X.exists_near q)⟩
  skoda a b := Y.tower.whole.skoda (X.exists_near a) (X.exists_near b)

end Over
end Model
end FormsAsCovers.Summit
