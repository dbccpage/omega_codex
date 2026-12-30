import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.PolytopeRegularisation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Comparison.TwoRowsShort

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Link
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Tests.Filtration Finset Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg)
open Language.Thick (coh)
open Covers (total Respects)
open Hodge (gaugeOf)
open Robustness.Exact (plan ratioOf LosesLittle IsKept thinAt_down)

variable {P J : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {V : P → ℝ} {δ : ℝ}

def fineRange (d : ℕ) : ℝ := 13 * (d + 4 + margin d + (d + 1))

variable (X H V δ) in
structure PolarisationComparisonData where
  𝓕 : ℝ → Filter X.F
  (k p g q Z e : Deg H)
  𝒵 : Set (P → ℝ)
  τ : Transport.Test H
  (θ θ' α s : ℝ)
  ω : ℝ → ℝ
  S : Set X.F
  (sites taken : Site ↪ Site)
  decides : Decide₂ 𝓕 p g q Z 𝒵 τ δ θ α ω S s
  apart : Disjoint (Set.range sites) (.range taken)
  big : X.IsBig H
  eq : ratioOf d • fineRange d • p = k
  ample (Y : X.Over) : IsAmple (Y.all.rich H) p
  nef : IsConvex e.1
  rest : (k - e).1 = V
  lt : θ < θ'
  mem : θ' ∈ Set.Icc 0 1
  inside : ∀ a ∈ [g, g + q], ∀ b ∈ Set.Icc (0 : ℝ) 1, IsConvex (a + b • Z).1 ∧ IsConvex (k - (a + b • Z)).1
  short : ∀ a ∈ [g, g + q], ∀ b ∈ Set.Icc (0 : ℝ) 1, Covers.In 3 p (a + b • Z)

structure PolarisationComparisonData.Holds (A : PolarisationComparisonData X H V δ) {M : Bool → Y.Mod H} (T : Exact.Rel M) (φ : ℝ → J → X.F) (x₀ : ℝ → Subring.center Y.Ring) (η x : ℝ) : Prop where
  kept : ∀ a ∈ [A.g, A.g + A.q], ∀ b ∈ Set.Icc (0 : ℝ) 1, IsKept T A.k φ x₀ η (x • A.k + (a + b • A.Z))
  base : ∀ a ∈ [A.g, A.g + A.q], ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ b' ∈ Set.Icc 0 1, b ≤ b' → ∀ δ > 0, ∃ θ > 0, ∀ᶠ f in A.𝓕 (b' - b),
    Respects (N := total M) A.p T θ δ (x • A.k + (a + b • A.Z)) (x • A.k + (a + b' • A.Z)) (move A.sites f)
  letters : ∀ f ∈ A.S, ∀ b ∈ Set.Icc (0 : ℝ) 1, Respects (N := total M) A.p T A.θ' η (x • A.k + (A.g + b • A.Z)) (x • A.k + (A.g + A.q + b • A.Z)) (move A.taken f)

omit [NeZero d] in
theorem two_le_fineRange : 2 ≤ fineRange d := by unfold fineRange; norm_cast; omega

theorem one_le_ratioOf : 1 ≤ ratioOf d := (one_le_div (plan d).pos).2 (by linarith only [(plan d).le, d.cast_nonneg (α := ℝ)])

theorem PolarisationComparisonData.isAmple (A : PolarisationComparisonData X H V δ) (Y : X.Over) : IsAmple (Y.all.rich H) A.k := A.eq ▸ ((A.ample Y).smul (two_pos.trans_le two_le_fineRange)).smul (one_pos.trans_le one_le_ratioOf)

theorem PolarisationComparisonData.dom (A : PolarisationComparisonData X H V δ) (Y : X.Over) : Dom (Y.all.rich H) A.k A.p := A.eq ▸
  (Dom.of_abs (x := 1) (A.ample Y).nef (abs_one.trans_le (one_le_mul_of_one_le_of_one_le (one_le_ratioOf (d := d)) (one_le_two.trans (two_le_fineRange (d := d)))))).congr

set_option maxHeartbeats 1600000 in
variable (d) in
theorem exists_quotient_comparison {s : ℝ} (unit : 0 < s) : ∀ᶠ C : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {ι κ : Type} [Fintype κ] [Nonempty κ] {V : ι → P → ℝ} {chart : ι → ℕ} {ψ : ∀ i, κ → X.E (chart i)},
    (∀ i, Exact.HasCorners (ψ i) (V i)) →
    ∃ (J : Type) (_ : Fintype J) (φ : ι → ℝ → J → X.F), Exact.AreWords ψ φ ∧ (∀ i, ∀ t ∈ (plan d).steps, ∀ j, φ i t j ∈ monomials X (t • V i)) ∧ ∀ δ > 0, ∃ η > 0,
      ∀ i₀ {Y : X.Over} {H} (A : PolarisationComparisonData X H (V i₀) δ) {F : Y.Cx H} {Q : Bool → Y.Cx H} {T : Exact.Rel (rowsOf <| Q ·)} {x₀ : ℝ → Subring.center Y.Ring}, letI k := A.k
        s ≤ A.s → (∀ Z ∈ A.𝒵, 0 ≤ Z) → IsFine ∅ k F → (Exact.sitesOn Y H A.sites).Keeps T →
        (∀ j, Exact.IsQuotient (Exact.frame Y (A.isAmple Y)) F (Q j) ∧ (Values.kind Y H A.𝒵).Has k (Q j) ∧ C * size k (Q j) ≤ 1) → (∀ j, ∀ θ ∈ Set.Ioc 0 1, C * gaugeOf k θ (Q j) ≤ A.ω θ) →
        (∀ t ∈ (plan d).steps, (x₀ t).1 ∈ Y.all.sec ↑(t • A.e) ∧ ∀ j, ∀ n ∈ range (d + 1),
          isoError ((coh 0 (Q j)).act (n • k) (n • k + t • A.e) (Y.all.of (t • A.e) (x₀ t))) + (irreg (Q j) (n • k) + irreg (Q j) (n • k + t • A.e)) ≤ η) →
        (∀ j, LosesLittle k (Q j) A.θ' η ∧ ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, LosesLittle k (Q j) θ ε) →
        (∀ u ∈ (plan d).rows, ∀ t ∈ (plan d).rows, letI x := u + t
          A.Holds T (φ i₀) x₀ η x ∧ ∀ a ∈ [A.g, A.g + A.q], ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ j, irreg (Q j) (x • k + (a + b • A.Z)) ≤ η) →
        |A.τ (Q true).obj.chi - A.τ (Q false).obj.chi| ≤ (∑ t ∈ (plan d).rows, |(plan d).coef t|) * A.α := by
  obtain ⟨c, hc⟩ : ∃ c, Frame.coneLimitCostConstant d (cost d 1 * ((plan d).cost d * cost d (ratioOf d))) = c := ⟨_, rfl⟩
  have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d (d + 4); have := cost_twist_constant_pos d (ratioOf d); have := (plan d).cost_errorConstant_nonneg d; have := Frame.slope_pos d
  have c0 : 0 ≤ c := by rw [← hc, Frame.coneLimitCostConstant]; positivity
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((d + 1) * cost d (d + 4) * cost d 1 ^ 2 * c / s), eventually_ge_atTop (cost d (d + 4) * cost d 1 ^ 2 * c * (2 + cost d 1) ^ 3)]
    with C one l₁ l₂ P _ X ι κ _ _ V _ ψ poly
  obtain ⟨J, _, φ, words, mono, main⟩ := Exact.exists_polytope poly
  refine ⟨J, inferInstance, φ, words, mono, fun δ δ0 => ?_⟩
  obtain ⟨η, main, (η0 : 0 < η)⟩ := ((main δ δ0).and self_mem_nhdsWithin).exists
  refine ⟨η, η0, fun i₀ {Y H} A F Q T x₀ light nonneg fine keeps good thin near little holds => ?_⟩
  specialize @main i₀ Y H (fineRange d • A.p) A.e F Q T x₀ A.𝒵 A.sites A.big
  rw [A.eq, hc] at main
  obtain ⟨N, R, chi, sheaf, rel⟩ := main (A.isAmple Y) A.nef A.rest nonneg fine keeps
    (fun j => (good j).imp_right (.imp_right (le_mul_of_one_le_left (size_nonneg ..) one).trans)) near
  clear main near
  have two := two_le_fineRange (d := d); have am Y := (A.ample Y).smul (two_pos.trans_le two)
  have sum i : (Q i).obj.chi = ∑ t : (plan d).rows, (plan d).coef t • (R t i).cx.obj.chi := funext fun g => by
    have val g : (∑ t : (plan d).rows, (plan d).coef t • Grand.GradedComplexes.hilbert (R t i).cx) g = ∑ t : (plan d).rows, (plan d).coef t * (R t i).cx.obj.chi g := by
      induction (univ : Finset (plan d).rows) using cons_induction with
      | empty => rfl
      | cons _ _ _ ih => rw [sum_cons, sum_cons, ← ih]; rfl
    rw [Finset.sum_apply]
    exact (DFunLike.congr_fun (polyFun_ext_range (p := Grand.GradedComplexes.hilbert (Q i)) ((am Y).smul d.cast_add_one_pos) fun a m => (chi i a m).trans (val a).symm) g).trans (val g)
  rw [sum, sum, map_sum, map_sum, ← sum_sub_distrib, ← sum_coe_sort (plan d).rows, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t _ => ?_)
  rw [map_smul, map_smul, ← smul_sub, smul_eq_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  obtain ⟨U, rel⟩ := rel t
  have row a i b j : Dom (Y.all.rich H) A.k (a + b • A.Z) := .of_nef (A.inside a i b j).1 (A.inside a i b j).2
  have tied a (i : a ∈ [A.g, A.g + A.q]) : Tied (M := N t) U A.p A.Z (fun e => (A.𝓕 e).map (ground Y.flat <| move A.sites ·)) (.Icc 0 1) δ a := by
    refine ⟨fun b j => (rel _ (row a i b j)).1 fun x m => ⟨(holds x m t t.2).1.kept a i b j, (holds x m t t.2).2 a i b j⟩, fun b j b' j' le ε pos => ?_⟩
    have z : 0 < ε / δ * η := by positivity
    choose! θ₀ z₀ old using fun u m => (holds u m t t.2).1.base a i b j b' j' le _ z
    obtain ⟨θ, ⟨l, m⟩, n⟩ := (((eventually_all.2 fun j => (little j).2 _ z).and (Ioc_mem_nhdsGT one_pos)).and ((plan d).rows.eventually_all.2 fun u m => Ioc_mem_nhdsGT (z₀ u m))).exists
    exact ⟨θ / 2, half_pos m.1, eventually_map.2 (((plan d).rows.eventually_all.2 old).mono fun f old => respects_iff.1 (div_mul_cancel₀ ε δ0.ne' ▸
      (rel _ (row a i b j)).2 (A.ample Y) (A.dom Y) ⟨m.1.le, m.2⟩ (half_lt_self m.1) (by positivity) l fun u i => (old u i).mono (A.ample Y).nef (n u i).2 le_rfl))⟩
  let u j := (R t j).π
  let v j := Frame.liftToModuleHom (N := coh 0 (R t j).cx) ((Rate.Roof.toRows _ _ 0).app (R t j).K)
  have cp : Covers.Cvx A.p := (A.ample Y).nef
  have wide {a} (i : Covers.In (3 + 1) A.p a) : Dom (Y.flat.all.rich H) ((d + 1 : ℝ) • fineRange d • A.p) a := by
    rw [smul_smul]; exact i.mono cp (by unfold fineRange; norm_cast; nlinarith only)
  have a j a i : Exact.off Rk ((u j).app a).hom = 0 := have := (R t j).iso a (wide i); Exact.off_null ((R t j).π.app a)
  have b j a i : Exact.off Rk ((v j).app a).hom = 0 := have := Rate.Roof.isIso_toRows ((R t j).saturated a (wide i)) 0
    Exact.off_null (i := (congrArg IsIso ((GenericFibreTheory.Rational.toQuot _).map_comp ((Frame.toPoints _).app _)
      ((Frame.points _).map (((Rate.Roof.toRows (Y.flat.all.axes H) _ 0).app (R t j).K).app a)))).mpr inferInstance)
  refine A.decides (E := (R t · |>.cx)) (R := fun a => ((U a).comap (Link.along u a)).map (Link.along v a)) A.apart (fun j => ?_)
    (fun x i => ((tied x i).comap a cp (A.short x i)).along b cp (A.short x i)) fun f m x i => ?_; swap
  · obtain ⟨-, k⟩ := rel _ (row _ (.head _) x i)
    replace k := k (b := A.g + A.q + x • A.Z) (f := move A.taken f) (A.ample Y) (A.dom Y) A.mem A.lt zero_le_one
    rw [one_mul, one_mul] at k
    exact respects_iff.2 ((respects_iff.1 (k (little · |>.1) fun u n => (holds u n t t.2).1.letters f m x i)).comap.along b cp (A.lt.le.trans A.mem.2) (A.short _ (.head _) x i))
  obtain ⟨fine, within⟩ := sheaf t j
  clear * - fine within good thin l₁ l₂ two c0 am light unit
  have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d (d + 4); have s0 := size_nonneg A.k (Q j)
  have top {θ} (m : θ ∈ Set.Ioc 0 1) := thinAt_down (θ' := θ / 2) (A.ample Y.flat).nef (one_le_two.trans two) m.1.le (by nlinarith only [m.1, two]) (by linarith only [m.2]) (R t j).cx
  have low {θ} (m : θ ∈ Set.Ioc 0 1) := thinAt_down (am Y).nef (one_le_ratioOf (d := d)) m.1.le (le_mul_of_one_le_right m.1.le one_le_ratioOf) m.2 (Q j)
  rw [A.eq] at low
  refine ⟨fine.of_subset fun _ i => (Dom.of_abs (x := 1) (am Y.flat).nef (by simp)).trans (by rwa [one_smul]), ?_, fun θ m => ?_⟩
  · refine le_trans ((div_le_one unit).1 (le_trans ?_ (good j).2.2)) light
    grw [(top ⟨one_pos, le_rfl⟩).2, within.small, (low ⟨one_pos, le_rfl⟩).2, ← l₁]; exact le_of_eq (by ring)
  have z : 0 ≤ thinAt A.k θ (Q j) := thin_nonneg ..; have pos := m.1
  grw [← thin j θ m, show gaugeOf A.k θ (Q j) = thinAt A.k θ (Q j) + θ * size A.k (Q j) from rfl, ← l₂, (top m).1, (top m).2, within.thin θ m, within.small, (low m).1, (low m).2, ← sub_nonneg]
  generalize cost d (d + 4) = x at *
  ring_nf; positivity

end FormsAsCovers.Summit.Robustness.Link
