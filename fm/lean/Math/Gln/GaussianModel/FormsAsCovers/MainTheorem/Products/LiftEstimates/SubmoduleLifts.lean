import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.LiftIsTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.Main

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Rough
open Transport (Dom IsAmple)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y Y₁ : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M₁ : Y₁.Mod H} {w : ℝ}

theorem LiesOn.tw {D} {O : Y.Cx H} (h : LiesOn D O) (g) : LiesOn D ((Shear.tw _ _ g).obj O) :=
  h.imp fun k e => congrArg (·.hom) (sec_twisted (X := O) (x := Y.all.cen (k • D) 1) (g := k • D) (ObjectProperty.hom_ext _ e) g)

variable (X) in
def HasHeartRankFunctions (C : ℕ) (s : Deg H) (ν : PolyFun (Deg H) →ₗ[ℝ] ℝ) : Prop := ∀ Y : X.Over, ∃ ρ : Hall.Angles.RankFn (Y.Cx H), Near.Second.IsHeart C s ν ρ

structure IsLevel (J N : ℕ) (f : Rough.Copy w M M₁) {κ : Type} [Fintype κ] (Z : GradedSubmodules (power M κ)) (k s h c : Deg H) (δ : ℝ) : Prop where
  big : X.IsBig H
  weight : 0 < w
  prepared : f.IsPrepared
  slim : ∃ x ω, Rough.IsSlim M k x ω
  exists_isSlim_first : ∃ x ω, Rough.IsSlim M₁ k x ω
  large : IsAmple (Y.all.rich H) k
  ample : IsAmple (Y.all.rich H) h
  nef : IsConvex s.1
  wide : IsConvex (h - J • s).1
  first : IsConvex (c - N • h).1
  pos : 0 < δ
  near : IsNear (GradedSubmodules.mod Z) h (Rough.ray h c N) δ

theorem IsLevel.trim {J N κ k s h c δ} [Fintype κ] {f : Rough.Copy w M M₁} {Z : GradedSubmodules (power M κ)} (l : IsLevel J N f Z k s h c δ) : IsTrim M ∧ IsTrim M₁ :=
  let ⟨_, _, a⟩ := l.slim; let ⟨_, _, b⟩ := l.exists_isSlim_first; ⟨⟨_, _, _, l.large, a⟩, _, _, _, l.large, b⟩

set_option maxHeartbeats 800000 in
theorem exists_isTrue (d C : ℕ) [NeZero d] : ∃ N C' q Γ A, ∀ {P κ : Type} [Divisors P] [Fintype κ] [DecidableEq κ] {X : Summit.Model P d} {Y Y₁ Y' : X.Over} {H} {M : Y.Mod H} {M₁ : Y₁.Mod H}
    {M' : Y'.Mod H} {w J n m ν} {f : Rough.Copy w M M₁} {Z : GradedSubmodules (power M κ)} {k s h c : Deg H} {δ} (l : IsLevel J n f Z k s h c δ) (L : Raise m C M₁ M' s ν) (wide),
    C + d + 1 ≤ J → HasHeartRankFunctions X C s ν → IsSheaf M' → letI L := lifting (h := h) L l.nef wide; L.IsTrue N C' q Γ A f ν ∧ (L.pow κ).IsTrue N C' q Γ A (f.pow κ) ν := by
  obtain ⟨q, ranked, laws⟩ := ((eventually_ranked d C).and (eventually_lawful d (C * (C + d + 1) * Transport.cost d (1 + 1)))).exists
  obtain ⟨Γ, Γ0, ranked, laws⟩ := ((Filter.eventually_ge_atTop 0).and (ranked.and laws)).exists
  refine ⟨(exists_deep d).choose, (exists_deep d).choose_spec.choose, q, Γ, C * (C + d + 1) * Transport.cost d (1 + 1),
    fun {P κ _ _ _ X Y Y₁ Y' H M M₁ M' w J n m ν f Z k s h c δ} l L wide _ exists_isHeart s' => ?_⟩
  have test : TestsBoundedBy X ν h _ := isTest_extend (Y := Y) exists_isHeart l.nef (convex_wide l.nef l.wide) ((Dom.refl l.ample.nef).neg.congr (one_smul ℝ h).symm rfl)
  obtain ⟨a, b⟩ := l.trim
  replace ranked := ranked L l.nef wide b.sheaf l.ample (convex_wide l.nef l.wide)
  exact ⟨⟨l.big, l.prepared.deep, ⟨a, b⟩, s', l.ample, test, ranked, ⟨laws l.big a l.ample test, laws l.big b l.ample test⟩, Γ0⟩, l.big, l.prepared.deep.pow κ, ⟨a.pow κ, b.pow κ⟩,
    s'.pow κ, l.ample, test, ranked.pow κ b.sheaf l.ample, ⟨laws l.big (a.pow κ) l.ample test, laws l.big (b.pow κ) l.ample test⟩, Γ0⟩

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem exists_level (d m C R : ℕ) [NeZero d] : ∃ J N : ℕ, ∃ Γ ≥ (0 : ℝ), ∀ K ≥ (1 : ℝ), ∃ Γ' ≥ (0 : ℝ), ∀ {P κ : Type} [Divisors P] [Fintype κ] {X : Summit.Model P d} {Y Y₁ : X.Over} {H}
    {M : Y.Mod H} {M₁ : Y₁.Mod H} {w} {f : Rough.Copy w M M₁} {Z : GradedSubmodules (power M κ)} {k s h c D : Deg H} {δ}, IsLevel J N f Z k s h c δ → IsConvex (K • k - c).1 →
    0 ≤ D.1 → Dom (Y.all.rich H) s D → (∀ a : Deg H, IsConvex a.1 → IsConvex (a + D).1 → ∀ v ∈ Z.1 a, ∀ i, M.act a (a + D) (Y.all.of D 1) (v i) = 0) →
    ∃ O : Bool → Y.Cx H, (∀ i, Transport.IsThick (O i) ∧ LiesOn D (O i) ∧ Transport.size h (O i) ≤ Γ * (Fintype.card κ * ∑ j ∈ range (d + 1), Model.dim M (j • h + c) + δ)) ∧
      ∀ {Y' : X.Over} {M' : Y'.Mod H} {ν x ω h'} (L : Raise m C M₁ M' s ν), HasHeartRankFunctions X C s ν → Rough.IsSlim M' k x ω → IsAmple (Y.all.rich H) h' → IsConvex (h - h').1 →
        ∃ V : GradedSubmodules (power M' κ), IsNear (GradedSubmodules.mod V) h (Rough.ray h c R) (Γ * (w * δ)) ∧
          (∀ a, Dom (Y.all.rich H) ((R : ℝ) • h) (a - c) → ex (V.1 a) (L.row f Z a) ≤ Γ * (w * δ) ∧ ex (L.row f Z a) (V.1 a) ≤ Γ * (w * δ)) ∧
          IsSlight X h' x (Γ * (w * δ)) (Γ' * (Fintype.card κ * ω)) (shift c (hilbert h' c V) - w • (lifted ν (O true) - lifted ν (O false))) := by
  obtain ⟨N₁, C₁, q, Γ, A, isTrue⟩ := exists_isTrue d C
  obtain ⟨R', main⟩ := exists_acts d m R
  obtain ⟨n, long, acts⟩ := ((Filter.eventually_ge_atTop R').and (eventually_lifts d m R' N₁ C₁ q Γ A C)).exists
  obtain ⟨B, B0, acts⟩ := ((Filter.eventually_ge_atTop 0).and acts).exists
  obtain ⟨ε, ε0, N, E, E0, main⟩ := main n long B B0
  obtain ⟨J, large, small⟩ := ((Filter.eventually_ge_atTop (m + (C + d + 1))).and ((tendsto_natCast_atTop_atTop.const_mul_atTop ε0).eventually_ge_atTop 1)).exists
  refine ⟨J, N + m + R + 1, E, E0, fun K one => ?_⟩
  obtain ⟨T, T0, bases⟩ := exists_bases d one
  refine ⟨E * T, by positivity, fun {P κ _ _ X Y Y₁ H M M₁ w f Z k s h c D δ} l last pos dom kills => ?_⟩
  obtain ⟨sheaf, s₁, -⟩ := l.prepared.deep.sheaves
  have am := l.ample; have := sheaf.lengths; have := sheaf.plain.space; have := s₁.plain.space; have := Classical.decEq κ
  obtain ⟨O, stands, main⟩ := main (sheaf.pow κ) l.big am (convex_less am.cv l.first N) l.pos (l.near.mono ray_mono)
  refine ⟨O, fun i => ⟨(stands i).thick, ⟨2, ?_⟩, (stands i).size.trans_eq ?_⟩, fun {Y' M' ν x ω h'} L exists_isHeart slim am' le => ?_⟩
  · have mem : 1 ∈ Y.all.sec D := Y.all.one pos
    rw [two_nsmul, show Y.all.cen (D + D) 1 = Y.all.cen D 1 * Y.all.cen D 1 from Subtype.ext ((congrArg (Y.all.of (D + D)) (mul_one 1).symm).trans (Tests.Filtration.of_mul mem mem rfl))]
    exact congrArg (·.hom) ((stands i).lies (x := Y.all.cen D 1) (Tests.Filtration.of_mem ..)
      (dom.mono (Rough.convex_add (g := ε • h - s) (convex_smul l.wide ε0.le) (convex_smul l.nef (sub_nonneg.2 small))))
      (by rintro a _ p q rfl v m; exact funext (kills a p q v m)))
  · rw [mul_sum]; congr! 3 with j
    exact (congrArg dm (Submodule.pi_top _).symm).trans (length_pi_eq_card_mul ⊤)
  obtain ⟨V, fills, near, slight⟩ := main (acts (isTrue l L (convex_wide l.nef l.wide) (by omega) exists_isHeart slim.toIsSheaf).2 (exists_isHeart Y).choose_spec l.nef (convex_wide l.nef l.wide)) am' le
    fun _ => bases (slim.pow κ) l.large am'.cv le (convex_less am.cv l.first (N + 1)) last
  obtain ⟨V, rfl⟩ : ∃ W, GradedSubmodules.pow Unit W = V := ⟨pre (tuple fun _ => 𝟙 _) V, GradedSubmodules.ext fun _ => Submodule.ext fun _ => ⟨fun m => m () trivial, fun m _ _ => m⟩⟩
  refine ⟨V, ?_, fun a mem => ?_, ?_⟩
  · have := slim.lengths
    exact isNear_iff.2 fun 𝔸 _ e a m => by simpa [koszulDefect_pow] using isNear_iff.1 near 𝔸 e a m
  · have p (j : ℕ) := Rough.convex_add (convex_row am.cv l.first mem.1) (convex_nsmul l.nef j) rfl
    have eq : ((lifting (h := h) L l.nef (convex_wide l.nef l.wide)).pow κ).row ((f.pow κ).rows (GradedSubmodules.pow Unit Z)) a = (L.row f Z a).map (once (power M' κ) a) :=
      .trans (iSup_congr fun j => by
        change Submodule.map _ (copied (L.copy.pow κ) (copied (f.pow κ) ((GradedSubmodules.pow Unit Z).1 (a + (j.1 + 1) • s)))) = _
        rw [pow_once, subspaceCopy_pow_map_once f (p _), subspaceCopy_pow_map_once L.copy (p _), ← Submodule.map_comp, ← Submodule.map_comp]; rfl) (Submodule.map_iSup ..).symm
    rw [← ex_once (V.1 a), ← ex_once (M := power M' κ) (L.row f Z a), ← eq, ← pow_once]
    exact ⟨(Rk.real_eq_zero (fills.le mem.1)).trans_le ((ex_nonneg ..).trans (fills.dense mem)), fills.dense mem⟩
  rw [hilbert_unit (slim.toIsSheaf.pow κ) am' (Rough.convex_add (convex_less am.cv l.first 1) le), ← mul_assoc E T] at slight
  convert slight using 2
  ext a; simp [smear, lifted_eq, mul_sub]

theorem exists_length (d m C : ℕ) [NeZero d] : ∃ J N : ℕ, ∀ u : Fin m → ℝ, ∃ Γ ≥ (0 : ℝ), ∀ {P κ : Type} [Divisors P] [Fintype κ] {X : Summit.Model P d} {Y Y₁ Y' : X.Over} {H}
    {M : Y.Mod H} {M₁ : Y₁.Mod H} {M' : Y'.Mod H} {w} {f : Rough.Copy w M M₁} {Z : GradedSubmodules (power M κ)} {k s h c : Deg H} {δ} {ν : Bool → _} (L : ∀ σ, Raise m C M₁ M' s (ν σ)),
    IsLevel J N f Z k s h c δ → IsSheaf M' → (∀ σ, HasHeartRankFunctions X C s (ν σ)) → (∀ E : Y.Cx H, ∑ σ, ν σ (GradedComplexes.hilbert E) = ∑ i, u i * GradedComplexes.hilbert E ((i.1 + 1) • s)) →
    |∑ σ, dm ((L σ).row f Z c) - w * ∑ i, u i * dm (Z.1 (c + (i.1 + 1) • s))| ≤ Γ * (w * δ) := by
  obtain ⟨N₁, C₁, q, Γ, A, isTrue⟩ := exists_isTrue d C
  obtain ⟨r, E, one, near⟩ := exists_near_span d
  obtain ⟨N, weighs, spread⟩ := ((eventually_weighs d m 0 N₁ C₁ q Γ A).and (eventually_ball d r)).exists
  obtain ⟨B, B0, weighs, spread⟩ := ((Filter.eventually_ge_atTop 0).and (weighs.and spread)).exists
  refine ⟨m + (C + d + 1), N, fun u => ⟨2 * B + (∑ i, |u i|) * (E * B), by positivity, fun {P κ _ _ X Y Y₁ Y' H M M₁ M' w f Z k s h c δ ν} L l s' exists_isHeart sum => ?_⟩⟩
  have sheaf := l.trim.1.sheaf.pow κ; have := l.trim.1.sheaf.lengths; have := Classical.decEq κ
  replace weighs σ : |dm ((L σ).row f Z c) - w * expectedLiftLength (ν σ) h Z c| ≤ _ := (weighs (isTrue l (L σ) (convex_wide l.nef l.wide) le_add_self (exists_isHeart σ) s').1).2 l.first l.near
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Transport.Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = h := ⟨l.ample.axes, inferInstance, rfl⟩
  have am := l.ample; have p : IsConvex c.1 := Rough.convex_add l.first (convex_nsmul am.cv N)
  replace near (i : Fin m) := (near 𝔸 am (sheaf.toSheaf.twist c p) (Z := twist Z c) (fun a x y => submoduleKoszulLength_twist.trans_le (isNear_iff.1 (spread sheaf am l.first l.near am.cv convex_zero) 𝔸 rfl _
    (ball_above am.cv (convex_of x) (convex_of y)))) _ (convex_nsmul l.nef (i + 1)) (convex_wide l.nef l.wide)).chi
  simp only [dim_map_eq_of_kerLen_eq_zero (lens_unit _ (convex_nsmul l.nef _)).1] at near
  simp only [expectedLiftLength, shift_hilbert am sheaf p, extend_chi] at weighs
  generalize (span am (sheaf.toSheaf.twist c p) (twist Z c)).T.A = O at near weighs
  have main := abs_le.1 (weigh_le (s := univ) (w := u) (x := fun i => GradedComplexes.hilbert O ((i.1 + 1) • s) - dm (Z.1 (c + (i.1 + 1) • s))) fun i _ =>
    (show _ ≤ E * (B * δ) by rw [add_comm c]; exact near i))
  simp only [mul_sub, sum_sub_distrib] at main; rw [← sum O, Fintype.sum_bool] at main
  rw [Fintype.sum_bool, abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left main.1 l.weight.le, mul_le_mul_of_nonneg_left main.2 l.weight.le, abs_le.1 (weighs true), abs_le.1 (weighs false)]

end FormsAsCovers.Summit.Products.First
