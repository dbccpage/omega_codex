import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.ComplexRelation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.MovedLatticeQuotients

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Filter Topology Transport Values Tests.Filtration
open QuaternionForms (Rk)
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below IsSharp rowModuleFunctor gauge_eq)
open Summit.Near (EvenSiteBaseChange)
open Summit.Model.Over (mul)
open FormsAsCovers.Shear (tw)
open Weak (ample)
open Products.Rough (ex dm HasLengths submoduleKoszulLength hom_act convex_of convex_smul)
open scoped ENNReal
open Products.Rough (IsTame)
open scoped NNReal

variable {P P₀ : Type} [Divisors P] [Divisors P₀] {d : ℕ} [NeZero d] {X : Summit.Model P d} {pull : (P₀ → ℝ) → P → ℝ} {U : P → ℝ} (L : Level X pull U) {𝕋 : EvenSiteBaseChange X.self} {τ η x B C : ℝ} {b : ℝ≥0}

variable (τ η x) in
structure Mirrors (A : Diagonal.Native X) (Z : ℝ × ℝ → A.Sub) (Q : Bool → 𝕋.base.flat.Cx L.H) (T : Exact.Rel (rowsOf <| Q ·)) : Prop where
  graph : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ k, irreg (Q k) (t • L.p) ≤ η ∧ Exact.projectionDefect (V := fun k => (rowsOf (Q k)).obj (t • L.p)) Rk k (T (t • L.p)) ≤ .ofReal η
  const (a c) : T a ≤ (T a).comap (mul (Covers.total (rowsOf <| Q ·)) a a (𝕋.base.flat.const c)).hom
  letters ⦃n : ℕ⦄ ⦃g θ δ : ℝ⦄ ⦃v : ℝ × ℝ⦄ ⦃s⦄ ⦃a b : ℝ × ℝ⦄ : x < n * δ → (n + 1) * θ ≤ g → θ ∈ Set.Ioc 0 (1 / 2) → IsLetter U τ g θ A L.Z Z v (X.self.embed s) → 0 ≤ v → (-1, -1) ≤ a →
    a + v + (2 * g, 2 * g) ≤ b → b ≤ (1, 1) → Covers.Respects (N := Covers.total (rowsOf <| Q ·)) L.p T θ (3 * δ + x * θ) (L.row a) (L.row b) s

variable {L}

theorem ker_null {K : Type} [OpField K] {H} {M M' M'' : GradedRightModule K X H} (p : M ⟶ M') (j : M' ⟶ M'') (e a) (z : Rk (j.app (a + e)).hom.ker ⊥ = 0) :
    letI U := (((GrMod.twistF _ _ e).map (p ≫ j)).app a).hom.ker; (p.app (a + e)).hom.ker ≤ U ∧ Rk U (p.app (a + e)).hom.ker = 0 :=
  ⟨LinearMap.ker_le_ker_comp _ (j.app (a + e)).hom, le_zero_iff.1 ((Rk.comap_le (p.app (a + e)).hom (j.app (a + e)).hom.ker ⊥).trans z.le)⟩

theorem coker_null {K : Type} [OpField K] {H} {M M' M'' : GradedRightModule K X H} (p : M ⟶ M') (j : M' ⟶ M'') (e a) (onto : Function.Surjective (p.app (a + e))) (z : Rk ⊤ (j.app (a + e)).hom.range = 0) :
    Rk ⊤ (((GrMod.twistF _ _ e).map (p ≫ j)).app a).hom.range = 0 := (congrArg (Rk ⊤) (LinearMap.range_comp_of_range_eq_top (j.app (a + e)).hom (LinearMap.range_eq_top.2 onto))).trans z

set_option maxHeartbeats 800000 in
theorem mirrors {n o K : ℕ} {u r c cv σ D A Z} {M : GradedRightModule 𝕋.base.C X L.H} {R} {W : Bool → GrMod (X.self.all.deg L.H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ)}
    {g : ∀ k, M ⟶ ((rowModuleFunctor _ _).obj (W k)).twist (start d L.p)} {T : Tower n L.p u η r M} (S : ∀ k, T.Side cv L.ample σ o K c D (W k) (g k)) {N}
    (h : Shadows L τ η b o A Z (M := M) R N) (null : ∀ a k, N a k ≤ ((g k).app a).hom.ker ∧ Rk ((g k).app a).hom.ker (N a k) = 0) (proper : L.IsProper)
    (solutionsNearlyGenerate₂ : HasSmallSectionDefect L.p x ((tw _ _ (o • L.p)).obj (T.sheaf cv L.ample).cx) ∧ ∀ k, HasSmallSectionDefect L.p x (Tower.cx S k))
    (pos : 0 ≤ x ∧ 0 ≤ η ∧ 0 ≤ c ∧ 0 ≤ r ∧ u ∈ Set.Ioc 0 1) (large : 2 ≤ o ∧ o + 1 ≤ K ∧ o + d + 3 ≤ n) :
    Mirrors L τ ((15 + 13 * c) * η) (3 * x + 2 * (n ^ d * r) + 6 * b + 2) A Z (Tower.cx S) (Tower.rel S R) := by
  obtain ⟨⟨x0, η0, c0, r0, u0, u1⟩, two, o₁, o₂⟩ := And.intro pos large
  have o₀ := two; rify at o₀ o₁ o₂
  have d0 := d.cast_nonneg (α := ℝ); have b0 := b.coe_nonneg; have size : 0 ≤ n ^ d * r := by positivity
  refine ⟨fun t o k => ?_, Tower.rel_const S R, ?_⟩
  · exact (Tower.irreg_le_and_isoDefect_le S R (x := t) ⟨by linarith [o.1], by linarith [o.2]⟩ ⟨by linarith [o.1], by linarith [o.2]⟩ η0 c0 (null _) (h.ties t o) k).imp_left (·.trans (by gcongr; linarith))
  rintro k g θ δ ⟨v, w⟩ s ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ many narrow small letter p₁ p₂ p₃ p₄
  obtain ⟨mono, takes⟩ := h.letters (many.trans_le' (by linarith)) narrow small letter p₁ p₂ p₃ p₄
  obtain ⟨⟨⟨v0, w0⟩, l₁, l₂⟩, ⟨m₁, m₂⟩, t₁, t₂⟩ := And.intro (And.intro p₁ p₂) (And.intro p₃ p₄)
  dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at v0 w0 l₁ l₂ m₁ m₂ t₁ t₂
  have θ0 := small.1; have kθ : 0 ≤ k * θ := by positivity
  have δ0 : 0 < δ := pos_of_mul_pos_right (many.trans_le' (by positivity)) k.cast_nonneg
  obtain ⟨σ, den, q, num, unit, near⟩ := letter.exists_ratio
  dsimp only at num
  have amp (s t : ℝ) (p : -1 ≤ s) (q : -1 ≤ t) : ample L.H (L.row (s, t) + centre d o L.p) :=
    add_sub_cancel L.p (L.row (s, t) + centre d o L.p) ▸ (ample L.H).add (ample_of L.ample) (proper.row (s + (o + d + 1 / 2)) (t + (o + d + 1 / 2)) (a := L.row (s, t) + centre d o L.p - L.p)).1
  have room := proper.row (n - (a₁ + (k + 1) * θ + (o + (d + 3 / 2)))) (n - (a₂ + (k + 1) * θ + (o + (d + 3 / 2)))) (a := n • L.p - (L.row (a₁, a₂) + centre d o L.p + k • θ • L.p + θ • L.p))
  have dom : Dom (𝕋.base.flat.all.rich L.H) ((1 : ℝ) • L.p) (L.row (a₁, a₂)) :=
    ⟨(proper.row (1 + a₁) (1 + a₂) (a := (1 : ℝ) • L.p + L.row (a₁, a₂))).1, (proper.row (1 - a₁) (1 - a₂) (a := (1 : ℝ) • L.p - L.row (a₁, a₂))).1⟩
  have main := Tower.rel_respects S R (δ := θ + δ + (θ + θ + θ) * b) (n := k) (e := θ • L.p) solutionsNearlyGenerate₂ x0 (by positivity) small dom (amp _ _ l₁ l₂) (amp b₁ b₂ (by linarith) (by linarith))
    (proper.convex (n - (b₁ + o + d + 1 + u)) (n - (b₂ + o + d + 1 + u))) (proper.convex (b₁ + o + d + 1 + u) (b₂ + o + d + 1 + u)) (proper.row θ θ) rfl (room.imp_right sub_nonneg.1) mono takes den
    (X.self.sec_le (proper.le (b₁ - a₁ - v - (k + 1) * θ) (b₂ - a₂ - w - (k + 1) * θ)) num) unit near
    (by grw [← show δ ≤ θ + δ + (θ + θ + θ) * b by nlinarith only [θ0, b0]]; linarith) two (proper.le (b₁ - a₁ - k * θ) (b₂ - a₂ - k * θ))
  exact main.mono L.ample.nef le_rfl (by linarith only [δ0])

variable (L 𝕋) in
structure Built where
  E : 𝕋.base.flat.Sheaf L.H
  S : Bool → Products.GradedSubmodules E.M
  F : 𝕋.base.flat.Cx L.H
  Q : Bool → 𝕋.base.flat.Cx L.H

instance : Nonempty (Built L 𝕋) := let E := Free.sheaf 𝕋.base one_pos L.H; ⟨E, ⊥, E.cx, fun _ => E.cx⟩

variable (η x C) in
structure Built.ComplexesOfQuotients (B : Built L 𝕋) (o K : ℕ) (W : Bool → GrMod (X.self.all.deg L.H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ)) : Prop where
  fine : IsFine ∅ ((d + 1 : ℝ) • L.p) B.F ∧ IsFine ∅ L.p B.F
  tame : IsTame L.p 1 x B.F
  linked (k) : Values.Linked L.p (last d K) (2 * η) ((((rowModuleFunctor _ _).obj (W k)).twist ((d + 1) • L.p)).twist (1 • L.p)) (B.S k)
  close (k) : IsClose L.p K (3 * (C * η)) ((Products.GradedSubmodules.quot (B.S k)).twist ((d + 1) • L.p)) (B.Q k)
  has (k) : (kind _ L.H L.D).Has L.p (B.Q k)
  quot (k) : Exact.IsQuotient (Exact.frame _ (Exact.ample_level L _)) B.F ((tw _ _ (o • L.p)).obj (B.Q k))
  below (k) : Below (𝕋.base.flat.all.rich L.H) L.p (2 * ((d + 1) * cost d o) * C) 1 (B.Q k) B.F

theorem isKeen {Y : X.Over} {H} {h : Deg H} {E F : Y.Cx H} {c} (l : Below (Y.all.rich H) h c 1 E F) (fine : IsFine ∅ ((d + 1 : ℝ) • h) F) (nef : IsConvex h.1) (thick : IsTame h 1 x F) :
    HasSmallSectionDefect h (cost d 2 * (c * (3 + cost d 1) * x)) E := fun θ i a b e s eq dom p q o rank => by
  have := l.nonneg; have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d 2
  grw [← eq, add_sub_cancel_left, cost_lossAt_le_const_mul_loss (A := Y.all.rich H) nef dom, Exact.loss_le_gaugeOf l fine nef i p (.of_nef p q) o rank,
    show Hodge.gaugeOf .. ≤ _ from thick θ ⟨i.1, by linarith [i.2]⟩, Real.rpow_one]
  exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
theorem exists_mirrors {z} (w : Framing d C) (late : d + 2 ≤ w.o) {K} (long : w.o + 1 ≤ K)
    (sharp : ∀ {P : Type} [Divisors P] {X : Summit.Model P d} (Y : X.Over) {H k} (am : IsAmple (Y.all.rich H) k), IsSharp (Y.all.rich H) k C z (Exact.frame Y am)) :
    ∃ e ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∃ n : ℕ, ∀ (B : ℝ) (b : ℝ≥0), ∀ η > 0, ∃ x x', ∀ {P P₀ : Type} [Divisors P] [Divisors P₀] {X : Summit.Model P d} {pull : (P₀ → ℝ) → _} {U}
      {L : Level X pull U} {𝕋 : EvenSiteBaseChange X.self} {M} {N : Bool → GradedRightModule 𝕋.base.C X L.H} [HasLengths M] [∀ k, HasLengths (N k)] {p : ∀ k, M ⟶ N k}, L.IsProper → IsWeakPair L η B n p →
      ∃ B : Built L 𝕋, B.ComplexesOfQuotients (e * η) x c w.o K (spaces <| N ·) ∧ ∀ ⦃τ A Z R⦄, Shadows L τ (e * η) b w.o A Z (M := M.twist (start d L.p)) R (fun _ k => ((p k).app _).hom.ker) →
        ∃ R, Mirrors L τ ((15 + 13 * c) * (e * η)) x' A Z ((tw _ _ (w.o • L.p)).obj <| B.Q ·) R := by
  obtain ⟨_, rounds, one⟩ := ((Exact.eventually_rounds w K).and (eventually_gt_atTop 0)).exists
  obtain ⟨c, c0, side⟩ := exists_side w rounds one
  obtain ⟨n, side, large⟩ := (side.and (eventually_ge_atTop (w.o + d + 3))).exists
  obtain ⟨t, t0, tame⟩ := Products.Rough.exists_tame d le_rfl
  have d0 := d.cast_nonneg (α := ℝ); have top : (d + 3 : ℝ) ≤ n := mod_cast (by omega)
  have pow : (1 : ℝ) ≤ (d + 2) ^ n := one_le_pow₀ (by linarith)
  have := cost_twist_constant_pos d w.o; have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d 2; have := cost_twist_constant_pos d (d + 1 : ℕ)
  refine ⟨(d + 2) ^ n, pow, c, c0, 2 * n, fun B b η pos => ?_⟩
  obtain ⟨u, small, r, r0, tower⟩ := exists_tower d n (η := (d + 2) ^ n * η) (by omega) B (by positivity)
  set x := cost d w.o * (cost d (d + 1 : ℕ) * (t * r))
  set c' := 2 * (2 * ((d + 1) * cost d w.o) * c) * cost d w.o + 1
  refine ⟨x, 3 * (cost d 2 * (c' * (3 + cost d 1) * x)) + 2 * (n ^ d * r) + 6 * b + 2, fun {P P₀ _ _ X pull U L 𝕋 M N _ _ p} proper ready => ?_⟩
  have nef : IsConvex L.p.1 := L.ample.nef
  have am : IsAmple _ L.p := L.ample; have am' := Exact.ample_level L 𝕋.base.flat
  obtain ⟨Γ, M', j, f, of, free, onto, bound⟩ := ready.bed
  obtain ⟨T⟩ := tower f of free (ample_of am) proper.large bound (onto _) fun x i =>
    (Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal (ex_gen am.axes nef pos.le (fun x i => (ready.regular x ⟨i.1, by push_cast; linarith [i.2]⟩).1) i))
  have cv : IsConvex (u • L.p).1 := convex_smul nef small.1.le
  have thick := (tame_tw (tame (h := L.p) cv (isSlim_free (Y := 𝕋.base) T.pos nef) am' nef (by simpa using convex_nsmul nef 0)
    (convex_of (convex_smul nef (sub_nonneg.2 small.2)) (by module))) am'.nef (dom_nsmul am'.nef (d + 1)).1).iso (Products.Rough.complexTwistIso (T.first cv) (convex_nsmul nef (d + 1)))
  rw [T.rank] at thick
  choose j null using fun k => Exact.exists_points (.refl (spaces (N k)))
  replace null (k a) := add_eq_zero.1 (null k a)
  have S (k) := (side (W := spaces (N k)) (D := L.D) T cv am ((GrMod.twistF _ _ (start d L.p)).map (p k ≫ j k)) (sharp _ am') (by positivity) (thick_of_tame thick am')
    (small_of_le ready.small nef (inv_anti₀ (by linarith) (by push_cast; linarith))) (fun a => coker_null (p k) (j k) _ a (ready.onto k _) (null k _).2)
    (fun x i => (flaw_spaces_le_flaw_top ..).trans ((ready.regular x ⟨by linarith [i.1], mod_cast i.2⟩).2 k |>.trans (le_mul_of_one_le_left pos.le pow)))
    fun i o g p => ObjectProperty.hom_ext _ (((GenericFibreTheory.Rational.toQuot _).congr_map (ready.kills i o g p k)).trans (Functor.map_zero ..))).some
  replace thick := tame_tw thick am'.nef (dom_nsmul am'.nef w.o).1
  have fine : IsFine ∅ ((d + 1 : ℝ) • L.p) ((tw _ _ (w.o • L.p)).obj (T.sheaf cv am).cx) :=
    isFine_sheaf _ nofun (convex_of (convex_smul nef (show (0 : ℝ) ≤ w.o - (d + 1) by rify at late; linarith)) (by module))
  have below (k) := mul_one (1 : ℝ) ▸ (S k).below.trans (below_back am'.nef (show d ≤ w.o by omega) _)
  have solutionsNearlyGenerate₂ {E} (l) := isKeen (E := E) (c := c') l fine nef thick
  refine ⟨⟨T.first cv, (S · |>.S), (tw _ _ (w.o • L.p)).obj (T.sheaf cv am).cx, (S · |>.Q)⟩,
    ⟨⟨fine, Products.Rough.isFine_twist_of_two_le am' _ nofun w.two⟩, thick, (S · |>.linked), (S · |>.close), (S · |>.has), (S · |>.quot), below⟩, fun τ A Z R h => ?_⟩
  have main := mirrors S h (fun a k => ker_null (p k) (j k) _ a (null k _).1) proper ⟨solutionsNearlyGenerate₂ (Below.refl.mono (le_add_of_nonneg_left (by positivity))), fun k =>
    solutionsNearlyGenerate₂ ((mul_one (1 : ℝ) ▸ (Below.twist am'.nef (dom_nsmul am'.nef w.o).1 _).trans (below k)).mono (le_add_of_nonneg_right zero_le_one))⟩
    ⟨by positivity, by positivity, c0.le, r0.le, small⟩ ⟨w.two, long, large⟩
  exact ⟨_, main⟩

end FormsAsCovers.Summit.Robustness.Compare
