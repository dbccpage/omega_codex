import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.TwistsAndNullMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Comparison.ComplexesOnLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.Ranks

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Robustness Robustness.Values Set
open Grand.Limit (Divisors)
open Products.Rough (HasLengths twist dm constants isSharp_sharp)
open Transport (IsAmple AreSmall value)
open Transport.Frame (rowModuleFunctor)
open Robustness.Covers (Cvx)
open FormsAsCovers.Shear (tw)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι}

omit [NeZero d] in
theorem twist_zero₂ {H} {R : Type} [Ring R] (M : GrMod (Y.all.deg H) (ModuleCat.{0} R)) : M.twist 0 = M := by
  have : ∀ φ : Deg H → Deg H, φ = id → ∀ {p q r}, GrMod.mk (𝒜 := Y.all.deg H) (M.obj <| φ ·) (fun a b => M.act (φ a) (φ b)) p q r = M := by rintro _ rfl; intros; rfl
  exact this (· + 0) (funext add_zero)

section

variable {H : (convex P).Convex} {a b c : Deg H} {R : Type} [GaussianFoundations.Laurent.OpField R] (M : GrMod (Y.all.deg H) (ModuleCat.{0} Rᵐᵒᵖ))

omit [NeZero d]

theorem twist_sum (e : b + a = c) : (M.twist a).twist b = M.twist c := (Compare.twist_twist M (e.trans (zero_add c).symm)).trans (twist_zero₂ _)

theorem quot_sum {M : Y.Mod H} (S : Products.GradedSubmodules M) (e : b + a = c) : (Products.GradedSubmodules.quot (twist S a)).twist b = Products.GradedSubmodules.quot (twist S c) := twist_sum (Products.GradedSubmodules.quot S) e

theorem close_of_eq {M M' : Y.Mod H} {_ : HasLengths M} [HasLengths M'] {n Q x y} (k : IsClose a n x M Q) (e : M = M') (l : x ≤ y) : IsClose a n y M' Q := by
  subst e; exact let ⟨_, u, v, k⟩ := k; ⟨_, u, v, fun i m => ⟨(k i m).1.trans l, (k i m).2.1.trans l, (k i m).2.2.trans l⟩⟩

theorem koszulLength_quotient_twist_le {M : Y.Mod H} (S : Products.GradedSubmodules M) (𝔸 : Axes (Y.all.deg H) d) {h x y : Deg H} {η} (k : 𝔸.h = h)
    (l : Products.Rough.submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules (Products.GradedSubmodules.quot (twist S y))) b ≤ η) (e : a + c + x = b + y) :
    Products.Rough.submoduleKoszulLength 𝔸.cen h (⊤ : Products.GradedSubmodules ((Products.GradedSubmodules.quot (twist S x)).twist c)) a ≤ η := by
  subst k
  exact (Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans_le ((Compare.defect_quot_twist_eq S 𝔸 ..).trans_le (e ▸ (Compare.defect_quot_twist_eq S 𝔸 ..).ge.trans l))

end

omit [NeZero d] in
theorem Lifted.exists_first {H} [Fact (X.IsBig H.1)] {𝕋 : Summit.Near.EvenSiteBaseChange Y} {h : Deg H} {K η} {W : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)}
    (a : Lifted 𝕋 h K η ((W.twist (d • h)).twist h)) (cv : Cvx h) (one : 1 ≤ K) : ∃ (E : 𝕋.base.flat.Sheaf H) (S : Products.GradedSubmodules E.M), (∀ a, Robustness.Link.tame E.M a = ⊤) ∧
    Converts h K η ((W.twist ((d + 1) • h)).twist (1 • h)) S ∧ (Products.GradedSubmodules.quot S).twist ((d + 1) • h) = Products.GradedSubmodules.quot (a.sub ((d + 1 + 1) • h)) := by
  refine ⟨(Summit.Free.sheaf 𝕋.base a.pos H).twist (1 • h + (a.u • h - h)) (cv.smul a.mem.1.le).congr, a.sub _, tame_twist (tame_free _) _, ?_, quot_sum a.S (by module)⟩
  rw [← twist_sum W (a := d • h) (b := h) (c := (d + 1) • h) (by module)]
  exact a.converts 1 ⟨le_rfl, one⟩

omit [NeZero d] in
theorem Lifted.dim_le {H} [Fact (X.IsBig H.1)] {𝕋 : Summit.Near.EvenSiteBaseChange Y} {h b e : Deg H} {K η W κ} (a : Lifted 𝕋 h K η W) (cv : Cvx h) (rank : a.r * X.vol h ≤ κ) {N : ℕ} (n : ℕ) (l : n < N)
    (eq : b + e = (n + 1) • h) : Summit.Model.dim (Products.GradedSubmodules.quot (a.sub e)) b ≤ N ^ d * κ := by
  have c := cv.smul (x := n + a.u) (add_nonneg n.cast_nonneg a.mem.1.le)
  have := a.pos; have := a.mem.1; have := Robustness.Link.vol_nonneg X cv
  refine (ENNReal.toReal_mono ((Summit.Free.sheaf 𝕋.base a.pos H).finite (b + (e + (a.u • h - h)))) ((Rk.top_bot_quotient _).trans_le (Rk.anti_right bot_le))).trans ?_
  change Summit.Model.dim (Summit.Free.module 𝕋.base a.pos H) _ ≤ _
  grw [show b + (e + (a.u • h - h)) = (n + a.u) • h by linear_combination (norm := module) eq, Summit.Free.dim_module c, Submodule.coe_smul, X.vol_smul cv (by positivity), mul_left_comm,
    show n + a.u ≤ N by grw [a.mem.2]; exact_mod_cast l, rank]

set_option maxHeartbeats 1000000 in
variable (d) in
theorem exists_second (k n : ℕ) : ∃ K : ℕ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} [Fact (X.IsBig H.1)] {𝕋 : Summit.Near.EvenSiteBaseChange Y} {h : Deg H}
    {L : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [HasLengths L] {K' η ε κ D Q} (a : Lifted 𝕋 h K' η (L.twist h)), Cvx h → K ≤ K' → a.Rounds D ε κ Q →
    ∃ (E : 𝕋.base.flat.Sheaf H) (S : Products.GradedSubmodules E.M), (∀ j ≤ n, Linked h j η ((((rowModuleFunctor _ _).obj ((spaces L).twist (k • h))).twist ((d + 1) • h)).twist (1 • h)) S) ∧
    IsClose h n (4 * ε) ((Products.GradedSubmodules.quot S).twist ((d + 1) • h)) ((tw _ _ ((k + 2 * d + 1) • h)).obj Q) := by
  obtain ⟨j, eq⟩ : ∃ j, k + 2 * d + 1 = j := ⟨_, rfl⟩
  refine ⟨n + j + 1, fun {P _ X Y H} _ 𝕋 h L _ K η ε κ D Q a cv long rounds => ?_⟩
  obtain ⟨π, near⟩ := rounds.near
  have link := a.converts (k + d + 1) ⟨by omega, by omega⟩
  obtain ⟨E, S, tie, e⟩ : ∃ (E : 𝕋.base.flat.Sheaf H) (S : Products.GradedSubmodules E.M), Converts h K η ((L.twist h).twist ((k + d + 1) • h)) S ∧
      (Products.GradedSubmodules.quot S).twist ((d + 1) • h) = Products.GradedSubmodules.quot (a.sub ((j + 1) • h)) := by
    refine ⟨(Summit.Free.sheaf 𝕋.base a.pos H).twist ((k + d + 1) • h + (a.u • h - h)) ((cv.smul a.mem.1.le).add (cv.smul (k + d).cast_nonneg)).congr, a.sub _, ?_, quot_sum a.S (by rw [← eq]; module)⟩
    exact link
  have e' := (quot_sum a.S (a := h + (a.u • h - h)) (b := j • h) (by module)).trans e.symm
  refine ⟨E, S, fun i l => ?_, eq ▸ close_of_eq ((isClose_of_near near).isClose_twist (K := n) (j := j) (by omega) rfl) e' le_rfl⟩
  · obtain ⟨u, null⟩ := Exact.exists_points (N := L) (Iso.refl (spaces L))
    rw [gradedPoints_obj_twist, Compare.twist_twist _ (a := k • h) (b := (d + 1) • h) (c := h) (e := (k + d) • h) (by module),
      Compare.twist_twist _ (a := (k + d) • h) (b := 1 • h) (c := (k + d + 1) • h) (e := 0) (by module), show ∀ M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ), M.twist 0 = M from twist_zero₂]
    exact (tie.linked i (by omega)).of_null ((GrMod.twistF _ _ _).map ((GrMod.twistF _ _ h).map u)) fun _ => null _

theorem IsTestObjectAfterTwist.isTestObject_twist {H} {h : Deg H} {j} {Q : Y.Cx H} (k : IsTestObjectAfterTwist h j Q) (am : IsAmple (Y.all.rich H) h) :
    IsTestObject (constants d).C₀ h (Products.Rough.sharp am) ((tw _ _ ((constants d).o • h)).obj ((tw _ _ (j • h)).obj Q)) := by
  obtain ⟨_, E, k⟩ := k
  rw [← Products.Rough.sharp_eq_frame am] at k
  obtain ⟨⟨_, t, p⟩, q⟩ := k
  have e := (FormsAsCovers.Shear.twAdd (show j • h + (constants d).o • h = ((constants d).o + j) • h by module) Q).symm
  exact isProbe_of_isFine_of_isPart (isSharp_sharp am) (Products.Rough.isFine_twist_of_two_le am E nofun (le_add_right (constants d).two)) ⟨.iso (.quot .base t p.2) e, q.1.of_iso e, q.2.of_iso e⟩

omit [NeZero d] in
theorem isDeep_of_tame {Y : ι → X.Over} {H : ι → _} {h : ∀ i, Deg (H i)} (am : ∀ i, IsAmple ((Y i).all.rich (H i)) (h i)) {D : ι → _} {Q : ∀ i, (Y i).Cx (H i)} {κ}
    (k : ∀ᶠ i in 𝒰, (kind _ (H i) (D i)).Has (h i) (Q i) ∧ Products.Rough.IsTame (h i) 1 κ (Q i)) : Ranks.IsDeep 𝒰 (L := fun i => own (am i) (kind _ (H i) (D i))) Q :=
  fun ε p => (deeply_of_tame (k.mono fun _ => And.right) ε p).mono fun _ l => (k.mono fun _ => And.left).and l

omit [NeZero d] in
theorem dim_times_le {H H'} (T : Robustness.Link.PolarisedCircleProduct Y H H') (M : Y.Mod H) (a) (fin : elen (M.obj (T.mid a)) ≠ ⊤) : Summit.Model.dim (T.times M) a ≤ Summit.Model.dim M (T.mid a) :=
  Robustness.Link.dim_turn.trans_le (ENNReal.toReal_mono fin (Robustness.Link.gauge_le Rk (T.incl M a) fun _ _ => ⟨trivial, fun z => T.incl_injective (z.trans (map_zero _).symm)⟩))

set_option maxHeartbeats 600000 in
variable (d) in
theorem exists_rounded (k n : ℕ) : ∃ (K : ℕ) (C : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} [∀ i, Fact (X.IsBig (H i))]
    (𝕋 : ι → Summit.Near.EvenSiteBaseChange Y) {p : ∀ i, Deg (H i)} {am D t σ δ ε κ m K'} (L : ∀ i, GrMod (Y.all.deg (H i)) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)) (_ : ∀ i, HasLengths (L i))
    {Q : ∀ i, (𝕋 i).base.flat.Cx (H i)}, IsFinal (𝕋 := 𝕋) (g := p) 𝒰 n k am D t σ → K ≤ K' → δ ∈ Ioc 0 ε →
    (∀ᶠ i in 𝒰, ∀ j ∈ Icc 1 K, dm (⊤ : Submodule (𝕋 i).base.Cᵐᵒᵖ ((L i).obj (j • p i))) ≤ m) →
    (∀ᶠ i in 𝒰, IsTestObjectAfterTwist (p i) (k + 2 * d + 1) (Q i) ∧ (kind _ (H i) (D i)).Has (p i) (Q i) ∧ Products.Rough.IsTame (p i) 1 κ (Q i) ∧ (∀ j ∈ Icc 1 K, AreSmall Y (D i) ((j : ℝ)⁻¹ • p i)) ∧
      ∃ b : Lifted (𝕋 i) (p i) K' δ ((L i).twist (p i)), b.Rounds (D i) ε κ (Q i)) →
    ∀ᶠ i in 𝒰, |σ (fun i => spaces (L i)) - t i fun a => (Q i).obj.chi (a - 2 • p i)| ≤ C * ε := by
  obtain ⟨K, second⟩ := exists_second d k (n + last d n)
  refine ⟨K + (last d n + d + 2 + k), (10 * n ^ 2 + 2 * reward d n) + (8 * n ^ 2 + 4 * n + 1),
    fun {P ι _ X Y 𝒰 H} big 𝕋 p am D t _ δ ε κ m K' L _ Q final long small light route => ?_⟩
  obtain ⟨σ, _, rows, rfl⟩ := final
  obtain ⟨U, good : ∀ᶠ i in 𝒰, i ∈ U, each⟩ := route.exists_mem
  choose probe lies mild thin b rounds using each
  have ε0 := small.1.trans_le small.2
  have next i u := second (𝕋 := 𝕋 i) (b i u) (am i).nef (by omega) (rounds i u)
  replace next i := (em (i ∈ U)).elim (fun u => (next i u).imp fun _ => Exists.imp fun _ k (_ : i ∈ U) => k) fun u => ⟨Summit.Free.sheaf _ one_pos _, ⊥, (u · |>.elim)⟩
  choose E S tie close using next
  clear second
  replace probe i u := (probe i u).isTestObject_twist (am i)
  replace mild i u := tame_tw (mild i u) (am i).nef (dom_nsmul (am i).nef (k + 2 * d + 1)).1
  replace lies i u : (kind _ (H i) (D i)).Has (p i) ((tw _ _ ((k + 2 * d + 1) • p i)).obj (Q i)) :=
    ⟨(lies i u).thick_below (am i).nef (.twist (am i).nef (dom_nsmul (am i).nef (k + 2 * d + 1)).1 _), fun y m => Exact.sec_twisted ((lies i u).kill y m) _, nofun⟩
  have deep := isDeep_of_tame am (good.mono fun i u => ⟨lies i u, mild i u⟩)
  have final := Values.ModuleRankFunction.final_near (𝕋 := 𝕋) _ @rows (E := E) (S := S) (M := fun i => (spaces (L i)).twist (k • p i)) (m := m) deep ε0
    ((good.and light).mono fun i ⟨u, l⟩ => ⟨tie i u _ le_add_self, (close i u).mono le_self_add, probe i u, fun j le => (len_spaces (M := L i)).trans_le (by
      have := l (j + 1 + (d + 1) + k) ⟨by omega, by dsimp only at le; omega⟩; rwa [add_smul _ k, add_smul _ (d + 1), add_smul j] at this)⟩)
  filter_upwards [final] with i h
  have key (t : Transport.Test (H i)) : value t ((tw _ _ (-((2 * d + 3 + k) • p i))).obj ((tw _ _ ((k + 2 * d + 1) • p i)).obj (Q i))) = t fun a => (Q i).obj.chi (a - 2 • p i) :=
    congrArg t (funext fun a => by rw [Transport.Frame.chi_shift, Transport.Frame.chi_shift]; exact congrArg _ (by module))
  rw [value_shift, key] at h
  refine h.trans ?_
  grw [small.2]; exact le_of_eq (by ring)

set_option maxHeartbeats 700000 in
variable (d) in
theorem exists_read (n J : ℕ) : ∃ (K : ℕ) (C : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι} {H H' : ι → _} [∀ i, Fact (X.IsBig (H i).1)]
    [∀ i, Fact (X.line.IsBig (H' i).1)] {𝕋 : ι → Summit.Near.EvenSiteBaseChange Y} {T : ∀ i, Robustness.Link.PolarisedCircleProduct (𝕋 i).base.flat (H i) (H' i)} {p : ∀ i, Deg (H' i)}
    (am : ∀ i, IsAmple ((𝕋 i).base.flat.line.flat.all.rich (H' i)) (p i)) {D t ρ η δ ε κ m} {M : Ground H 𝕋} {Q : ∀ i, (𝕋 i).base.flat.line.flat.Cx (H' i)},
    Rays.IsMeter 𝒰 n J T (fun i => (T i).mid (p i)) p D t ρ → η ∈ Icc 0 ε → δ ∈ Ioc 0 ε →
    (∀ᶠ i in 𝒰, IsTestObjectAfterTwist (p i) (Rays.delay d + 2 * (d + 1) + 1) (Q i)) →
    (∀ᶠ i in 𝒰, IsLineComplexOf (T i) (p i) (D i) K (d + 1) η δ ε κ (((rowModuleFunctor _ _).obj (M i)).twist (d • (T i).mid (p i))) (Q i) ∧
      ∀ j ∈ Icc 1 K, AreSmall X.line.self (D i) ((j : ℝ)⁻¹ • p i) ∧ len ((M i).obj (j • (T i).mid (p i))) ≤ m) →
    ∀ᶠ i in 𝒰, |ρ M - t i fun a => (Q i).obj.chi (a - 2 • p i)| ≤ C * ε := by
  obtain ⟨K, C, main⟩ := exists_rounded (d + 1) (Rays.delay d) n
  refine ⟨K + J + 1, J + C, fun {P ι _ X Y 𝒰 H H'} _ _ 𝕋 T p am D t ρ η δ ε κ m M Q meter i₁ i₂ probe route => ?_⟩
  obtain ⟨_, σ, final, I, le, down⟩ := meter
  obtain ⟨U, good : ∀ᶠ i in 𝒰, i ∈ U, each⟩ := route.exists_mem
  have ε0 := i₂.1.trans_le i₂.2
  have first i : ∃ (E : (𝕋 i).base.flat.Sheaf (H i)) (S : Products.GradedSubmodules E.M), (∀ a, Robustness.Link.tame E.M a = ⊤) ∧ (i ∈ U → letI h := (T i).mid (p i)
      Converts h I η ((((rowModuleFunctor _ _).obj (M i)).twist ((d + 1) • h)).twist (1 • h)) S ∧
      (∀ j ≤ K, Summit.Model.dim ((Products.GradedSubmodules.quot S).twist ((d + 1) • h)) ((T i).mid (j • p i)) ≤ (K + d + 2 : ℕ) ^ d * κ) ∧
      IsRounded (T i) (p i) (D i) (K + J + 1) δ ε κ ((Products.GradedSubmodules.quot S).twist ((d + 1) • h)) (Q i)) := by
    by_cases u : i ∈ U; swap; · exact ⟨Summit.Free.sheaf _ one_pos _, ⊥, tame_free _, (u · |>.elim)⟩
    obtain ⟨a, size, rounds⟩ := (each i u).1
    have cv : Cvx ((T i).mid (p i)) := Summit.Line.isConvex_middle (am i).nef
    refine (a.exists_first cv (by omega)).imp fun E => .imp fun S => .imp_right fun k _ => ⟨k.1.mono (by omega), ?_⟩
    rw [k.2]; exact ⟨fun j l => a.dim_le cv size (j + d + 1) (by omega) (by rw [map_nsmul]; module), rounds⟩
  choose E S plain link light rounds using first
  replace down := down (M := M) (m := m) (E := E) (S := S) i₁.1 plain (good.mono fun i u => ⟨link i u, fun j ⟨a, b⟩ => ((each i u).2 j ⟨a, by omega⟩).2⟩)
  have key (Z : ι → X.Over) (T : ∀ i, Robustness.Link.PolarisedCircleProduct (Z i) (H i) (H' i)) (E : ∀ i, (Z i).Sheaf (H i)) (S : ∀ i, Products.GradedSubmodules (E i).M) (g : ∀ i, Deg (H i)) (Q : ∀ i, (Z i).line.flat.Cx (H' i)) am σ
      (final : IsFinal (𝕋 := fun i => rooted (Z i).line) (g := p) 𝒰 n (Rays.delay d) am D t σ) (probe : ∀ᶠ i in 𝒰, IsTestObjectAfterTwist (p i) (Rays.delay d + 2 * (d + 1) + 1) (Q i))
      (light : ∀ i ∈ U, ∀ j ≤ K, Summit.Model.dim ((Products.GradedSubmodules.quot (S i)).twist (g i)) ((T i).mid (j • p i)) ≤ (K + d + 2 : ℕ) ^ d * κ)
      (rounds : ∀ i ∈ U, IsRounded (T i) (p i) (D i) (K + J + 1) δ ε κ ((Products.GradedSubmodules.quot (S i)).twist (g i)) (Q i)) :
      ∀ᶠ i in 𝒰, |σ (fun i => twistedQuotientProduct (T i) (S i) (g i)) - t i fun a => (Q i).obj.chi (a - 2 • p i)| ≤ C * ε :=
    main (fun i => rooted (Z i).line) (fun i => (lined (T i)).obj ((Products.GradedSubmodules.quot (S i)).twist (g i)))
      (fun i => @hasLengths_lined _ _ _ _ _ _ _ (T i) ((Products.GradedSubmodules.quot (S i)).twist (g i)) fun a => hasLengths_quot (M := (E i).M) (a + g i)) final (K' := K + J + 1) (by omega) i₂
      (good.mono fun i u j l => (dim_times_le (T i) ((Products.GradedSubmodules.quot (S i)).twist (g i)) _ (hasLengths_quot (M := (E i).M) _).1).trans (light i u j l.2))
      (probe.and <| good.mono fun i u => ⟨(rounds i u).1, (rounds i u).2.1, fun j ⟨a, b⟩ => ((each i u).2 j ⟨a, by omega⟩).1, (rounds i u).2.2⟩)
  refine (key (𝕋 · |>.base.flat) T E S _ Q am σ final probe light rounds).mono fun i l => (abs_sub_le ..).trans ((add_le_add down l).trans ?_)
  grw [i₁.2, le, ← add_mul]

end FormsAsCovers.Summit.Prime.StrongRankDescent
