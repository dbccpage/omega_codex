import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.WeakModules

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Filter Generic Finset
open FormsAsCovers.Summit.Strong.Defect (twists slots home)
open scoped NNReal
local notation "Cvx" => Grand.Limit.IsConvex

theorem koszul_map {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r} (𝔸 : RamanujanBound.Axes 𝒜 r)
    {V W : RamanujanBound.GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {f : V ⟶ W} (inj : ∀ a, Function.Injective (f.app a).hom) (Y X : Generic.Part V) (a) :
    Generic.koszul 𝔸 (Y.mod X) a = Generic.koszul 𝔸 ((Y.map f).mod (X.map f)) a := by
  refine Summit.Strong.Defect.koszul_eq (RamanujanBound.GrMod.homMk (fun a => Generic.Part.step (f.app a) (Submodule.le_comap_map ..) (Submodule.le_comap_map ..)) fun a b s m => ?_)
    fun _ _ => ⟨Rk.eq_zero ?_, Rk.eq_zero ?_⟩
  · rw [Generic.Part.act_mod m, Generic.Part.act_mod m]; exact Generic.Part.hom_ext fun v _ => Subtype.ext (congrArg Submodule.Quotient.mk congr($(f.comm a b s) v))
  · rintro ⟨_, v, _, rfl⟩ e
    obtain ⟨w, m, e⟩ := (Submodule.Quotient.mk_eq_zero ((X.map f).row _)).1 (congrArg Subtype.val e)
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (inj _ e ▸ m))
  rintro ⟨_, _, ⟨v, m, rfl⟩, rfl⟩ -; exact ⟨⟨_, v, m, rfl⟩, rfl⟩

set_option maxHeartbeats 600000 in
theorem Fibre.fibre_comparison {d N T j k : ℕ} [NeZero d] {P K₀ K₁ : Type} [Limit.Divisors P] [OpField K₀] [OpField K₁] {𝓡 : Subring K₀} (splits : Splits 𝓡) {𝕏 : Model P d} {𝕐 : 𝕏.Over}
    {H : (convex P).Convex} {n : Deg H → ℕ} {S : Acts 𝓡 𝕐 n} {V W} {J : Chart S 𝓡.subtype V} (full : J.IsFull) {e : K₁ →+* K₀} (B : Base S W e) {D : Scale ℕ (𝕐.all.rich H)}
    {K : ℕ → Type} [∀ m, OpField (K m)] [∀ m, Algebra ℚ (K m)] {M M' : Generic.Weak N D.𝒰 fun m => D.stage (K m)ᵐᵒᵖ m} {r : ℝ≥0} (F : Fibre (K := K) e.range S D.𝒰 M.V r)
    {𝔹 : RamanujanBound.Axes (𝕐.all.deg H) d} (ch : Cvx 𝔹.h.1) (cv : ∀ i, Cvx (slots 𝔹.h j k i).1) (I : ∀ m, Chart (S.sum (slots 𝔹.h j k)) (F.ρ m).ψ (M'.V m)) (fills : ∀ m, (I m).IsFull)
    (ρ : M.FiniteModuleReading T) (ρ' : M'.FiniteModuleReading T) {σ} (rank : Robustness.Ranks.IsRank (L := fun m => D.stage (K m)ᵐᵒᵖ m) D.𝒰 T σ) (axes : ∀ m, M.𝔹 m = 𝔹 ∧ M'.𝔹 m = 𝔹 ∧ M'.y m = M.y m)
    {Φ : Pole 𝕐.all H} (poles : ∀ m, ∀ y ∈ insert (M.y m) (D.κ m).unit, (IsPole S y ∧ IsPole B.T y) ∧ Φ.Divides y) (above : Φ.Inverts V) (inv : Φ.Inverts W) {X Y : Generic.Part W}
    (u : Shuts Φ X) (v : Shuts Φ Y) {δ : ℝ} (pos : 0 < r * δ) (flaw : ∀ t ∈ Icc 1 N, Generic.koszul 𝔹 (Y.mod X) (t • 𝔹.h) ≤ .ofReal δ) :
    letI p (Z m) := (J.sum cv).special splits (F.ρ m) (I m) (home 𝔹.h j k (B.up J Z))
    |σ (ρ.mod (F.parts splits J (B.up J Y)) (F.parts splits J (B.up J X))) - σ (ρ'.mod (p Y) (p X))| ≤ 2 * T ^ 2 * N * (2 * (r * δ)) := by
  let F' : Fibre (K := K) e.range _ D.𝒰 M'.V r := ⟨F.ρ, I, fills, (B.sum cv).acts, F.lim⟩
  obtain ⟨g, g', x, y, back, same⟩ := J.exists_local_retraction cv
  have δ0 := (pos_of_mul_pos_right pos r.2).le
  have tame (Z) : J.IsTame splits _ (B.up J Z) := B.isTame _ full
  have tame' (Z) : (J.sum cv).IsTame splits e.range ((B.up J Z).map g) := fun a p => by
    have := (B.sum cv).isTame (X := home _ j k Z) splits (Chart.IsFull.sum full cv) p
    rw [same]; simpa only [Chart.proj, B.row_up_groundPart cv p] using this
  have one {Z} (z : Shuts Φ Z) : M.Steady (F.parts splits J (B.up J Z)) := fun m => F.steady _ _ (M.weak m) (poles m · · |>.1.1)
    (B.isSteady _ (poles m · · |>.1.2) (inv.steady_lift (poles m · · |>.2) Z z) (above.steady_lift (poles m · · |>.2) ⊤ fun _ _ _ _ => trivial))
  have two {Z} (z : Shuts Φ Z) : M'.Steady (F'.parts splits (J.sum cv) ((B.up J Z).map g)) := fun m => by
    have poles := (axes m).2.2 ▸ poles m
    refine F'.steady _ _ (M'.weak m) (poles · · |>.1.1.sum cv) fun y o a (p : Cvx a.1) => ?_
    rw [same, ← B.row_up_groundPart cv p, ← B.row_up_groundPart (a := a + y.g) cv (p.add (poles y o).1.1.1)]
    exact (B.sum cv).isSteady (κ := (withUnit (D.stage (K m)ᵐᵒᵖ m) (M'.y m)).κ) _ (poles · · |>.1.2.sum cv)
      ((inv.twists _).steady_lift (poles · · |>.2) _ (z.keeps.home inv _ j k).shuts) ((above.twists (slots _ j k)).steady_lift (poles · · |>.2) ⊤ fun _ _ _ _ => trivial) o p
  replace flaw (t) (i : t ∈ Icc 1 N) : Generic.koszul 𝔹 ((B.up J Y).mod (B.up J X)) (t • 𝔹.h) ≤ .ofReal δ :=
    ((B.same full).2 ch (by simpa only [one_nsmul] using! Robustness.Ranks.nef_sub (A := 𝕐.all.rich H) (h := 𝔹.h) ch (mem_Icc.1 i).1)).trans_le (flaw t i)
  have first : M.KoszulHomologyLE (F.parts splits J (B.up J Y)) (F.parts splits J (B.up J X)) (2 * (r * δ)) := (eventually_all_finset _).2 fun t i =>
    (F.eventually_koszul (M := M) splits J ⟨tame Y, tame X⟩ ch (mem_Icc.1 i).1 δ0 (lt_two_mul_self pos) (flaw t i)).mono fun m k => by rw [(axes m).1]; exact k
  have key {n'} {S' : Acts 𝓡 𝕐 n'} {V'} {J' : Chart S' 𝓡.subtype V'} (I : ∀ m, Chart S' (F.ρ m).ψ (M'.V m)) (fills : ∀ m, (I m).IsFull) (acts : S'.IsTame e.range) {g : V ⟶ V'}
      {g' : V' ⟶ V} (x : J.IsLocal J' g) (y : J'.IsLocal J g') (back : ∀ a v, (g'.app a).hom ((g.app a).hom v) = v) (tame : ∀ Z, J'.IsTame splits e.range ((B.up J Z).map g)) :
      letI p (Z) : M'.Parts := fun m => J'.special splits (F.ρ m) (I m) ((B.up J Z).map g)
      M'.Steady (p X) → M'.Steady (p Y) → |σ (ρ.mod (F.parts splits J (B.up J Y)) (F.parts splits J (B.up J X))) - σ (ρ'.mod (p Y) (p X))| ≤ 2 * T ^ 2 * N * (2 * (r * δ)) := by
    have late (t i) := Fibre.eventually_koszul (M := M') (r := r) ⟨F.ρ, I, fills, acts, F.lim⟩ splits J' ⟨tame Y, tame X⟩ ch (mem_Icc.1 i).1 δ0 (lt_two_mul_self pos)
      ((koszul_map 𝔹 (fun a => Function.LeftInverse.injective (back a)) _ _ _).ge.trans (flaw t i))
    have iso (m) := Chart.exists_shadow (I := F.I m) (I' := I m) (W := window (D.κ m) (D.h m) T) splits x y back (F.full m) (fills m) (B.up J Y) (B.up J X) fun a => M.nef_window m a.2
    exact fun a b => ρ.compare rank ρ' le_rfl le_rfl ⟨one u, one v, first⟩ ⟨a, b, ((eventually_all_finset _).2 late).mono fun m k => by rw [(axes m).2.1]; exact k⟩
      (mul_pos two_pos pos) (.of_forall iso)
  have := key I fills (B.sum cv).acts x y back tame' (two u) (two v)
  simp only [same] at this; exact this

end FormsAsCovers.Summit.Prime.Strong
