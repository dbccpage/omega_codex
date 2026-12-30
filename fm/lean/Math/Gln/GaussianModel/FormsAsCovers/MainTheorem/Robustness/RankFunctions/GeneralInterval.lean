import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset Filter Topology Transport
open Transport.Frame (rowModuleFunctor tiny tiny_spec chi_shift IsSharp Case)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw twAdd)
open Language.Thick (coh)
open Summit.Near (EvenSiteBaseChange)
open Products.Rough (HasLengths ex dm ex_mono constants isSharp_sharp submoduleKoszulLength)
open Ranks (IsRank IsFit)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N K : ℕ} {η : ℝ}

open Transport.Frame (irreg)

def Rounds (d : ℕ) (C₀ : ℝ) (z : Fin (d + 1) → ℂ) (o : ℕ) : Prop := ∀ K : ℕ, ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h} {σ : Stability (Y.Cx H)}
    (f : IsSharp (Y.all.rich H) h C₀ z σ) (E : Y.Sheaf H) {M} [HasLengths M] (π : E.M ⟶ M) {D η}, (∀ a, Function.Surjective (π.app a)) → IsThick E.cx → AreSmall Y D ((N : ℝ)⁻¹ • h) → 0 ≤ η →
    (∀ n ∈ Icc 1 (K + N), submoduleKoszulLength f.ample.axes.cen h (⊤ : Products.GradedSubmodules M) (n • h) ≤ η ∧ ∀ g : Deg H, g.1 ∈ D → M.act (n • h) (n • h + g) (Y.all.of g 1) = 0) →
    ∃ Q, IsFull h K (2 * (N * η)) M Q ∧ (kind Y H D).Has h Q ∧ IsTestObject C₀ h σ ((tw _ _ (o • h)).obj Q) ∧ (∀ θ ∈ Set.Icc 0 1, gauge h θ Q ≤ 2 * N * gauge h θ E.cx) ∧ IsClose h K (N * η) M Q ∧
      letI τ := σ.comap (tw _ _ (o • h)); ∃ A, IsExt A E.cx Q ∧ τ.below (1 / 5) A ∧ τ.Between (-(1 / 2)) (1 / 5) Q

theorem Framing.rounds [NeZero d] {C} (k : Framing d C) (z) : Rounds d C z k.o := fun K => (exists_full k K).mono fun _ l _ _ _ _ _ _ _ => l

set_option maxHeartbeats 1000000 in
theorem Rounds.level [NeZero d] {C₀ z o} (k : Rounds d C₀ z o) (K : ℕ) : ∃ C₁ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ B, ∀ η > 0, ∃ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ m,
    ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h} {𝕋 : EvenSiteBaseChange Y} [Fact (X.IsBig H.1)] {σ : Stability (𝕋.base.flat.Cx H)} {Γ : Bed H 𝕋} {D M},
    IsSharp (𝕋.base.flat.all.rich H) h C₀ z σ →    (∃ δ > (0 : ℝ), δ • H.1 ≤ h.1) → (∀ x ∈ Set.Icc (1 : ℝ) N, Γ.R.dim (x • h) ≤ B ∧ Hall Γ.R (x • h) (θ • h) ω) → Covers Γ D h N η M →
    ∃ (E : 𝕋.base.flat.Sheaf H) (S : Products.GradedSubmodules E.M) (Q : 𝕋.base.flat.Cx H), (kind _ H D).Has h Q ∧ Products.Rough.IsTame h 1 m Q ∧
      IsTestObject C₀ h σ ((tw _ _ (o • h)).obj Q) ∧
      letI M := (((rowModuleFunctor _ _).obj M).twist ((d + 1) • h)).twist (1 • h)
      Converts h (last d K) (C₁ * η) M S ∧ (Γ.IsFree → LinksFreely h (last d K) (C₁ * η) M S) ∧
      letI M' := (Products.GradedSubmodules.quot S).twist ((d + 1) • h); IsClose h K (C * η) M' Q ∧ IsFull h K (2 * (C * η)) M' Q := by
  obtain ⟨n, close, n0⟩ := ((k K).and (eventually_gt_atTop 0)).exists
  obtain ⟨R, eq⟩ : ∃ R, last d K + n + margin d + 1 = R := ⟨_, rfl⟩
  obtain ⟨c, c0, tame⟩ := Products.Rough.exists_tame d le_rfl
  have : 0 ≤ conversionConstantCost d := by unfold conversionConstantCost; positivity
  refine ⟨2 * (d + 2) ^ R, by positivity, n * (conversionConstantCost d * (2 * (d + 2) ^ R)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (R + (d + 2))] with N large B η pos
  obtain ⟨ω, ω0, main⟩ := exists_converts d R B (η := (d + 2) ^ R * η) (by positivity)
  refine ⟨ω, ω0, ?_⟩
  filter_upwards [main, Ioc_mem_nhdsGT one_pos] with θ ⟨ρ, ρ0, main⟩ ⟨θ0, θ1⟩
  refine ⟨2 * n * (cost d (d + 1 : ℕ) * (c * ρ)), fun {P _ X Y H h 𝕋} big σ Γ D M sharp eff hall cover => ?_⟩
  have am := sharp.ample
  obtain ⟨⟨M', ι, f, of, onto⟩, 𝔸, rfl, reg⟩ := And.intro cover.onto cover.flaw
  simp only [← Products.Rough.koszulDefect_top_rowModule] at reg
  have nef : IsConvex 𝔸.h.1 := am.nef
  have top : (d + 2 : ℝ) ≤ N := mod_cast le_of_add_le_right large
  obtain ⟨r, r0, S, rfl, link⟩ := main Γ (e₀ := (d + 1) • 𝔸.h) (Γ.good (ample_nsmul am d.succ_pos)) (convex_nsmul nef _) (ample_of am) eff
    (fun x m => by convert hall (x + (d + 1)) ⟨by linarith [m.1], by linarith [m.2]⟩ using 3 <;> module) f of (last d K + n) {(1 • 𝔸.h, 𝔸.h)}
  obtain ⟨link, free⟩ := link (mem_singleton_self _) ⟨ample_of am, by simpa using convex_nsmul nef 0, ⟨𝔸, rfl, fun j ⟨_, _⟩ => by
      refine ((Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans (Products.Rough.submoduleKoszulLength_twist (Z := ⊤))).trans_le (le_trans ?_ (le_mul_of_one_le_left pos.le (one_le_pow₀ (by linarith))))
      convert reg (j + (d + 2)) ⟨by omega, by omega⟩ using 2; module⟩,
    fun j ⟨_, _⟩ => ⟨(excess_generated_le_pow_mul 𝔸 (Products.GradedSubmodules.map f (Products.GradedSubmodules.gen (a := (d + 1) • 𝔸.h) ⊤)) ((ex_mono le_rfl (by
        rintro _ ⟨v, rfl⟩; exact ⟨v, Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (sub_self ((d + 1) • 𝔸.h) ▸ SetLike.one_mem_graded _) ⟨v, trivial, by simp⟩), rfl⟩)).trans
          (ENNReal.toReal_le_of_le_ofReal pos.le (onto (d + 1) ⟨by omega, by omega⟩))) reg (n := j + 1) (by omega) (by module)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) pos.le),
      Products.Rough.convex_of (convex_nsmul nef (R - (j + 1))) (by rw [sub_nsmul _ (show j + 1 ≤ R by omega)]; module)⟩⟩
  generalize e : 1 • 𝔸.h + ((θ / 2) • 𝔸.h - 𝔸.h) = g at link free
  have cg : IsConvex g.1 := Products.Rough.convex_of (Products.Rough.convex_smul nef (half_pos θ0).le) (by rw [← e]; module)
  let E := (Free.sheaf 𝕋.base r0 H).twist g cg
  have t := tame (h := 𝔸.h) cg (isSlim_free (Y := 𝕋.base) r0 nef) am nef (by simpa using convex_nsmul nef 0)
    (Products.Rough.convex_of (Products.Rough.convex_smul nef (show 0 ≤ 1 - θ / 2 by linarith only [θ1])) (by rw [← e]; module))
  replace t := (tame_tw t am.nef (dom_nsmul am.nef (d + 1)).1).iso (Products.Rough.complexTwistIso E (convex_nsmul nef (d + 1)))
  obtain ⟨Q, full, has, probe, below, near, -⟩ := close sharp (E.twist _ (convex_nsmul nef (d + 1))) (M := (Products.GradedSubmodules.quot (Products.Rough.twist S g)).twist ((d + 1) • 𝔸.h))
    ((GrMod.twistF _ _ _).map (Products.GradedSubmodules.proj _)) (D := D) (η := conversionConstantCost d * (2 * ((d + 2) ^ R * η))) (fun _ => Submodule.mkQ_surjective _) (thick_of_tame t am)
    (small_of_le (Y := 𝕋.base.flat) cover.small nef (inv_anti₀ (Nat.cast_pos.2 n0) (Nat.cast_le.2 (by omega)))) (by positivity) fun j m => by
      have mem : j + (d + 1) ∈ Set.Icc 1 (last d K + n) := by rw [mem_Icc] at m; unfold last; constructor <;> omega
      refine ⟨(Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans_le (add_smul j (d + 1) 𝔸.h ▸ link.flaw am.axes rfl _ mem), fun y i => ?_⟩
      have old {a b v} (p : (j + (d + 1) + (d + 2)) • 𝔸.h = a) (q : a + y = b) (e : y = v) : ((rowModuleFunctor _ _).obj M).act a b (Y.all.of v 1) = 0 := by
        subst p q e
        exact (Functor.congr_map (ObjectProperty.ι _ ⋙ Transport.Frame.points _) (cover.kills i _ ⟨by omega, by have := mem.2; omega⟩)).trans (Functor.map_zero ..)
      have new {a b} (p : (j + (d + 1)) • 𝔸.h = a) (q : a + y = b) x : E.M.act a b (𝕋.base.flat.all.of y 1) x ∈ (Products.Rough.twist S g).1 b := by
        subst p q
        have := link.kills (b := (j + (d + 1)) • 𝔸.h + y) (by
          convert (Weak.ample H).add (v := (1 : ℝ) • 𝔸.h + y) (ample_nsmul am (n := j + d) (by have := mem_Icc.1 m; omega)) (((cover.small.dom i).of_le (A := Y.all.rich H) nef (Nat.cast_inv_le_one N)).1) using 1; module)
          _ mem (le_add_of_nonneg_right (cover.small _ i).1) (old (by module) (by module) (add_sub_cancel_left ..).symm) x
        rwa [add_sub_cancel_left] at this
      exact ModuleCat.hom_ext (LinearMap.ext ((Submodule.mkQ_surjective _).forall.2 fun x => (Submodule.Quotient.mk_eq_zero _).2 (new (by module) (by module) x)))
  refine ⟨E, Products.Rough.twist S g, Q, has, fun x m => by grw [below x ⟨m.1.le, m.2⟩, t x m, ← mul_assoc], probe, ?_, ?_, by simpa only [mul_assoc] using! And.intro near full⟩ <;> rw [mul_assoc]
  exacts [link.mono le_self_add, (free · |>.mono le_self_add)]

set_option maxHeartbeats 1600000 in
theorem Rounds.true [NeZero d] {C : ℝ} {z : Fin (d + 1) → ℂ} (one : 1 ≤ C) (sum : ∑ n, z n = 1)
    (all : ∀ (i : Case d) (h : i.G), IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), IsSharp i.A h C z σ) {o} (w : Rounds d C z o) (n K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y} {h : ∀ i, Deg (H i)}
    [∀ i, Fact (X.IsBig (H i))] {σ : ∀ i, Stability ((𝕋 i).base.flat.Cx (H i))} (f : ∀ i, IsSharp ((𝕋 i).base.flat.all.rich (H i)) (h i) C z (σ i)) {M : Ground H 𝕋}
    {Γ : ∀ i, Bed (H i) (𝕋 i)} {D' : ι → Set (P → ℝ)} {η m}, (∀ᶠ i in 𝒰, ∃ δ > (0 : ℝ), δ • (H i).1 ≤ (h i).1) → 0 < η → IsUniform 𝒰 h N Γ →
    (∀ᶠ i in 𝒰, Covers (Γ i) (D' i) (h i) N η (M i) ∧ ∀ n ∈ Set.Icc 1 N, len ((M i).obj (n • h i)) + η ≤ m) →
    ∃ Q, IsTrue 𝒰 (𝕋 := 𝕋) h D' N m Q ∧ (∀ {D : ι → Set (P → ℝ)} {t ρ} rank, letI μ : ModuleRankFunction 𝒰 (fun i => (𝕋 i).base.flat) H := ⟨(f · |>.ample), fun i => kind _ (H i) (D i), n, ρ, rank, fun _ => rfl⟩
      (∀ᶠ i in 𝒰, D i ⊆ D' i) → μ.Reads C o σ t → ∀ᶠ i in 𝒰, |μ.final M - value (t i) (Q i)| ≤ N * η) ∧ (∀ᶠ i in 𝒰, IsConverted (Γ i) (h i) (D' i) K (N * η) (M i) (Q i)) ∧
      ∃ x, ∀ᶠ i in 𝒰, Products.Rough.IsTame (h i) 1 x (Q i) ∧ ∃ Q₀, Q i = (tw _ _ (-((2 * d + 3) • h i))).obj Q₀ ∧ (kind _ (H i) (D' i)).Has (h i) Q₀ ∧
        IsTestObject C (h i) (σ i) ((tw _ _ (o • h i)).obj Q₀) := by
  obtain ⟨c, c0, bound⟩ := exists_bound one sum all o (2 * d + 3)
  obtain ⟨C₁, p₁, C₂, p₂, level⟩ := w.level (K + n + (d + 1))
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [level, eventually_ge_atTop (last d (K + n + (d + 1)) + (d + 2)), large C₁, large C₂, large (tiny d C)⁻¹, large (c * cost d (2 * d + 3 : ℕ)),
    large (cost d (2 * d + 4 : ℕ) * ((d + 1) * (1 + (2 * C₁ + 3 * C₂)))), large ((10 * n ^ 2 + 2 * reward d n) * C₁ + 2 * n ^ 2 * C₂ + n * C₂ + 1)]
    with N level l₀ l₁ l₂ l₃ l₄ l₅ l₆ P ι _ X Y 𝒰 H 𝕋 h big σ f M Γ D' η m small pos ⟨B, uniform⟩ cover
  have am' i := (f i).ample
  obtain ⟨ω, ω0, level⟩ := level B η pos
  obtain ⟨θ, ⟨x, level⟩, uniform⟩ := (level.and (uniform ω ω0)).exists
  obtain ⟨U, good, each⟩ := (small.and (uniform.and cover)).exists_mem
  have _ i : Nonempty ((𝕋 i).base.flat.Sheaf (H i)) := ⟨Free.sheaf _ one_pos _⟩
  choose! E S Q has tame probe link free close full using fun i (u : i ∈ U) => level (f i) (each i u).1 (each i u).2.1 (each i u).2.2.1
  change ∀ᶠ i in 𝒰, i ∈ U at good
  have deeply y ε (p : ε > 0) : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in 𝒰, 0 ≤ θ ∧ y * gauge (h i) θ (Q i) ≤ ε := by
    filter_upwards [((Products.Rough.tendsto_rpow (κ := 1) (by simp) (|y| * x)).mono_left nhdsWithin_le_nhds).eventually_le_const p, Ioc_mem_nhdsGT one_pos] with θ l m
    exact good.mono fun i u => ⟨m.1.le, (mul_le_mul (le_abs_self y) (tame i u θ m) (Ranks.Kind.gauge_nonneg (κ := kind _ (H i) ∅) m.1.le) (abs_nonneg _)).trans ((mul_assoc ..).ge.trans l)⟩
  have deep {D : ι → Set (P → ℝ)} (sub : ∀ᶠ i in 𝒰, D i ⊆ D' i) : Ranks.IsDeep 𝒰 (L := fun i => own (am' i) (kind _ (H i) (D i))) Q :=
    fun ε p => (deeply 1 ε p).mono fun _ l => (l.and (good.and sub)).mono fun i ⟨l, u, s⟩ => ⟨⟨(has i u).1, fun y m => (has i u).2 y ⟨s m.1, m.2⟩, nofun⟩, (one_mul _).ge.trans l.2⟩
  have old i (u : i ∈ U) j (l : j ≤ last d (K + n + (d + 1))) : len ((M i).obj (j • h i + 1 • h i + (d + 1) • h i)) + η ≤ m := by
    rw [← add_smul, ← add_smul]; exact (each i u).2.2.2 _ ⟨by omega, by omega⟩
  have new i (u : i ∈ U) j (l : j ≤ K + n + (d + 1)) : ex ⊤ ((S i).1 (j • h i + (d + 1) • h i)) + η ≤ m + 2 * (C₁ * η) := by
    have := ((link i u).linked _ le_rfl).ex_le (E i) (n := j + (d + 1)) ⟨by omega, by unfold last; omega⟩
    rw [← add_smul]; linarith only [this, old i u (j + (d + 1)) (by unfold last; omega)]
  refine ⟨fun i => (tw _ _ (-((2 * d + 3) • h i))).obj (Q i), ⟨fun ε p => (deeply _ ε p).mono fun _ l => l.mono fun i l => (gauge_tw (am' i).nef (dom_nsmul (am' i).nef _).2 l.1 _).trans l.2,
    good.mono fun i u => ?_, fun t a ε k a0 p => ?_⟩, fun {D t ρ} rank sub rows => ?_, good.mono fun i u => ⟨E i, S i, Q i, rfl, (isThick_iff (am' i)).2 (has i u).1, has i u,
      ⟨_, by gcongr, (link i u).mono (by unfold last; omega), (free i u · |>.mono (by unfold last; omega))⟩, _, by gcongr, (close i u).mono (by omega), fun j m => full i u j (Icc_subset_Icc_right (by omega) m)⟩,
    _, good.mono fun i u => ⟨tame_tw (tame i u) (am' i).nef (dom_nsmul (am' i).nef _).2, _, rfl, has i u, probe i u⟩⟩
  · have low : η ≤ m := (le_add_of_nonneg_left (len_nonneg _)).trans (old i u 0 zero_le)
    have := pos.trans_le low; have := cost_twist_constant_pos d (2 * d + 4 : ℕ)
    grw [size_twists (am' i).nef (dom_nsmul (am' i).nef (2 * d + 4)).2 (v := h i) (by module), ← l₅, mul_assoc, size_eq_sum, mul_assoc]
    gcongr
    refine (sum_le_card_nsmul _ _ ((1 + (2 * C₁ + 3 * C₂)) * m) fun j l => ?_).trans_eq (by simp)
    rw [mem_range] at l
    rw [Tests.Mods.row_tw, ← succ_nsmul]
    refine ((close i u).row_le (mem_Icc.2 (by omega))).trans ((add_le_add_left (congrArg ENNReal.toReal (QuaternionForms.Rk.top_bot_quotient _)).le _).trans ?_)
    change ex ⊤ ((S i).1 ((j + 1) • h i + (d + 1) • h i)) + _ ≤ _
    linarith only [new i u (j + 1) (by omega), pos, mul_le_mul_of_nonneg_left low p₁, mul_le_mul_of_nonneg_left low p₂]
  · filter_upwards [good, bound k a0 (deep (.of_forall fun _ => le_rfl)).modulus p] with i u l
    have f := f i
    have := size_nonneg (h i) ((tw _ _ (-((2 * d + 3) • h i))).obj (Q i))
    grw [l (big i).out f (small_of_le (Y := (𝕋 i).base.flat) (each i u).2.2.1.small (am' i).nef (inv_le_of_inv_le₀ (tiny_spec f.one_le).1 l₃)) (.zero_id (isZero_zero _) (Q i))
      (List.forall_mem_cons.2 ⟨⟨.zero (isZero_zero _), (isClass f _).zero⟩, List.forall_mem_singleton.2 ⟨has i u, probe i u⟩⟩) fun _ _ => le_rfl,
      size_back (am' i).nef (2 * d + 3) (Q i), ← l₄]
    linarith only
  refine (ModuleRankFunction.final_near _ rows (S := S) (m := m - η) (deep sub) pos (good.mono fun i u => ⟨(link i u).linked (last d n) (by unfold last; omega), (close i u).mono (show n ≤ _ by omega), probe i u,
    fun j (l : j ≤ last d n) => le_sub_iff_add_le.2 (old i u j (by unfold last at l ⊢; omega))⟩)).mono fun i l => l.trans ?_
  dsimp only; grw [← l₆]; linarith only

end FormsAsCovers.Summit.Robustness.Values
