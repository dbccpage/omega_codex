import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.CellHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.FreeCoverRounding

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Robustness Set
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths twist)
open Transport (IsAmple ground)
open Robustness.Covers (Cvx)
open Robustness.Link (PolarisationComparisonData PolarisedCircleProduct ShiftRepresentation IsSubst)
open Robustness.Exact (plan)
open Robustness.Compare

variable {P : Type} [Divisors P] {d K L : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {h p : Deg H} {η δ u m : ℝ}

theorem isSheet_twist {r : ℝ} (pos : 0 < r) (mem : u ∈ Ioc 0 (2 * d + 2 : ℝ)) (cv : Cvx h) {g : Deg H} (e : g = u • h) : IsSheet ((Summit.Free.module Y pos H).twist g) h r u where
  pos := pos.le
  mem := mem
  space a := Summit.Free.isPlain.space (a + g)
  rows a := ⟨by simpa only [Summit.Model.Over.IsOver, Covers.mul_twist] using (Summit.Free.isPlain (Y := Y) (pos := pos)).isOver (a + g), tame_twist (tame_free pos) ..⟩
  size {a} k := by subst e; exact Summit.Free.dim_module (Y := Y) (pos := pos) (a := a + u • h) (k.add (cv.smul mem.1.le))
  kernels a v s m k := by
    have := Summit.Model.ker_eq (M := (Summit.Free.module Y pos H).twist g) (a := a) (b := a + v) (s := s) ((Summit.Free.sheaf Y pos H).finite (a + g))
    have i : Function.Injective (Summit.Model.Over.mul ((Summit.Free.module Y pos H).twist g) a (a + v) s) := by rw [Covers.mul_twist]; exact Summit.Free.injective (by simpa using m) (k.map _)
    rw [LinearMap.ker_eq_bot.2 i, Rk.self, ENNReal.toReal_zero] at this; linarith only [this]

theorem gauge_below {Q E : Y.Cx H} {c} (b : Transport.Frame.Below (Y.all.rich H) h c 1 Q E) (cv : Cvx h) (i : u ∈ Ioc 0 1) : Transport.gauge h u Q ≤ 2 * c * Transport.gauge h u E := by
  have := b.nonneg
  have thin : 0 ≤ Transport.thinAt h u E := Transport.thin_nonneg ..
  have : Transport.thinAt h u Q ≤ c * Transport.gauge h u E := Transport.Frame.thin_le_units (mul_nonneg b.nonneg (add_nonneg thin (mul_nonneg i.1.le (Transport.size_nonneg ..)))) fun s k unit => by
    grw [← Transport.loss_eq_sum, ← one_mul (Transport.loss ..), b.loss _ i.1.le i.2 (.of_nef (cv.smul i.1.le) Cvx.zero.nef),
      Transport.loss_le_thin (U := Transport.injective Y H) ⟨_, s, k, unit, rfl⟩ (Tests.Filtration.of_mem ..)]; rfl
  unfold Transport.gauge at this ⊢
  linarith only [this, mul_nonneg b.nonneg thin, mul_le_mul_of_nonneg_left b.size i.1.le]

variable [Fact (X.IsBig H)]

structure Lifted (𝕋 : Summit.Near.EvenSiteBaseChange Y) (h : Deg H) (K : ℕ) (η : ℝ) (W : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) where
  {r u : ℝ}
  {pos : 0 < r}
  mem : u ∈ Ioc 0 1
  S : Products.GradedSubmodules (Summit.Free.module 𝕋.base pos H)
  converts : ∀ n ∈ Icc 1 K, Values.Converts h K η (W.twist (n • h)) (twist S (n • h + (u • h - h)))

noncomputable abbrev Lifted.sub {𝕋 : Summit.Near.EvenSiteBaseChange Y} {W} (a : Lifted 𝕋 h K η W) (e : Deg H) := twist a.S (e + (a.u • h - h))

structure Lifted.Rounds {𝕋 : Summit.Near.EvenSiteBaseChange Y} {W} (a : Lifted 𝕋 h K η W) (𝒵 : Set (P → ℝ)) (ε κ : ℝ) (Q : 𝕋.base.flat.Cx H) : Prop where
  rank : a.r * X.vol h ≤ κ
  near : ∃ π, ∀ n ∈ Icc 1 K, Exact.IsNearAt (Q := Q) (a.sub h) π ε (n • h)
  kills (z : Deg H) : z.1 ∈ 𝒵 → ∀ n ∈ Icc 1 K, (Products.GradedSubmodules.quot (a.sub h)).act (n • h) (n • h + z) (𝕋.base.flat.all.of z 1) = 0

noncomputable abbrev Lifted.of [NeZero d] {𝕋 : Summit.Near.EvenSiteBaseChange Y} {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {I : Products.GradedSubmodules M} {Δ} {D : Deck L h (u • h - h) η m Δ I}
    {W : Bool → _} [∀ j, HasLengths (W j)] {g : ∀ j, M ⟶ W j} {am j S} (k : D.IsKernel g am p j S) (mem : u ∈ Ioc 0 1)
    (rows : ∀ n ∈ Icc 1 (2 * K + Values.margin d), ∀ a, (n + 1) • h = a → D.IsRow g am p a) : Lifted 𝕋 h K (2 * η) (W j) :=
  ⟨mem, S, fun n i => k.converts (Products.Rough.convex_nsmul am.nef n) fun l k => let ⟨_, _⟩ := i; let ⟨_, _⟩ := k
    rows (l + n - 1) ⟨by omega, by omega⟩ _ (by rw [Nat.sub_add_cancel (by omega), add_smul])⟩

theorem kills_of_aims [NeZero d] {𝕋 : Summit.Near.EvenSiteBaseChange Y} {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {I : Products.GradedSubmodules M} {V Δ t} {A : PolarisationComparisonData X H V δ} {D : Deck L A.k t η m Δ I}
    {W : Bool → _} [∀ j, HasLengths (W j)] {g : ∀ j, M ⟶ W j} {J : Type} {φ : ℝ → J → _} {U x₀ N C j S n} {z : Deg H} (aims : D.Aims A g U φ x₀ N C) (ker : D.IsKernel g (A.isAmple Y) A.p j S)
    (i : n ∈ Icc 1 N) (k : z.1 ∈ A.𝒵) (pos : 0 ≤ z.1) : (Products.GradedSubmodules.quot (twist S (A.k + t))).act (n • A.k) (n • A.k + z) (𝕋.base.flat.all.of z 1) = 0 := by
  have size := (aims.size j n i).2 z k
  have := ker.kills (a := n • A.k) rfl (Products.Rough.convex_nsmul (A.isAmple Y).nef n) (fun l k => (congrArg _ (by module)).mp ((aims.rows 0 (.inl rfl)).2 _ (mem_grid i) l k)) pos size.1 size.2
  exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun v => (Submodule.Quotient.mk_eq_zero _).2 (this v)))

def IsTestObjectAfterTwist (h : Deg H) (j : ℕ) [NeZero d] (Q : Y.Cx H) : Prop := ∃ (am : IsAmple (Y.all.rich H) h) (E : Y.Sheaf H), letI o := ((Products.Rough.constants d).o + j) • h
  Exact.IsQuotient (Exact.frame Y am) ((FormsAsCovers.Shear.tw _ _ o).obj E.cx) ((FormsAsCovers.Shear.tw _ _ o).obj Q)

def IsRounded [Fact (X.line.IsBig H')] (T : PolarisedCircleProduct Y H H') (k : Deg H') (𝒵 : Set (P × ℝ → ℝ)) (K : ℕ) (δ ε κ : ℝ) (F : Y.Mod H) (Q : Y.line.flat.Cx H') : Prop :=
  (Values.kind _ H' 𝒵).Has k Q ∧ Products.Rough.IsTame k 1 κ Q ∧ ∃ b : Lifted (rooted Y.line) k K δ (((lined T).obj F).twist k), b.Rounds 𝒵 ε κ Q

def IsLineComplexOf [Fact (X.line.IsBig H')] {𝕋 : Summit.Near.EvenSiteBaseChange Y} (T : PolarisedCircleProduct 𝕋.base.flat H H') (k : Deg H') (𝒵 : Set (P × ℝ → ℝ)) (K ℓ : ℕ) (η δ ε κ : ℝ)
    (W : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) (Q : 𝕋.base.flat.line.flat.Cx H') : Prop :=
  ∃ a : Lifted 𝕋 (T.mid k) K η (W.twist (T.mid k)), a.r * X.vol (T.mid k) ≤ κ ∧ IsRounded T k 𝒵 K δ ε κ (Products.GradedSubmodules.quot (a.sub ((ℓ + 1) • T.mid k))) Q

set_option maxHeartbeats 1600000 in
variable (d K) in
theorem exists_complexes_on_line [NeZero d] {ℓ : ℕ} (short : ℓ ≤ 2 * d + 1) (lag : ℕ) : ∃ o N L M : ℕ, 0 < N ∧
    ∀ σ > (0 : ℝ), ∀ᶠ C : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {ι ν : Type} [Fintype ν] [Nonempty ν] {V : ι → P × ℝ → ℝ}
    {chart : ι → ℕ} {v : ∀ i, ν → X.line.E (chart i)}, (∀ i, Exact.HasCorners (v i) (V i)) → ∃ (J : Type) (_ : Fintype J) (φ : ι → ℝ → J → X.line.F), Exact.AreWords v φ ∧
    (∀ i, ∀ t ∈ (plan (d + 1)).steps, ∀ j, φ i t j ∈ Robustness.Link.monomials X.line (t • V i)) ∧
    ∀ δ > 0, ∀ ε > 0, ∃ η ∈ Ioc 0 (ε / 2), ∃ η' ∈ Ioc 0 ε, ∃ ζ > 0,
    ∀ B, ∃ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ κ ≥ 0, ∃ κ', ∀ᶠ θ' in 𝓝[>] 0, ∀ i {H H'} [Fact (X.IsBig H.1)] [Fact (X.line.IsBig H'.1)] {𝕋 : Summit.Near.EvenSiteBaseChange X.self}
      (A : PolarisationComparisonData X.line H' (V i) δ) {h : Deg H} (s : SmallSlopeLinePolarisation h A.k (M + (N + 1)) ζ) (T : ShiftRepresentation 𝕋.base.flat) {ψ O x₀} {W : Bool → _} [∀ j, HasLengths (W j)] (S : LatticeWithQuotients O 𝕋 W C η A.θ'),
      A.θ' = θ' ∧ σ ≤ A.s ∧ (∀ θ ∈ Ioc 0 1, C * (κ * θ) ≤ A.ω θ) ∧ Transport.AreSmall X.line.self A.𝒵 ((N : ℝ)⁻¹ • A.k) ∧ IsAmple (X.self.all.rich H) ((s.toCircleProduct T).mid A.p) →
      IsSubst ψ → (∀ f, 𝕋.base.flat.change.hom (ψ f) = T.ψ (𝕋.base.flat.line.change.hom f)) → IsPlaced A L (ζ * s.L) → Orders (s.toCircleProduct T) A ψ O (φ i) x₀ N (M + ℓ) η →
      (∀ x ∈ Icc (1 / 2 : ℝ) 1, S.Γ.R.dim (x • O.k + O.k) ≤ B ∧ Values.Hall S.Γ.R (x • O.k + O.k) (θ • O.k) ω) →
      ∃ Q : Bool → _, (∀ j, IsLineComplexOf (s.toCircleProduct T) A.k A.𝒵 K ℓ (2 * η) η' ε κ' (W j) (Q j) ∧ IsTestObjectAfterTwist A.k lag (Q j)) ∧
        |A.τ ((FormsAsCovers.Shear.tw _ _ (o • A.k)).obj (Q true)).obj.chi - A.τ ((FormsAsCovers.Shear.tw _ _ (o • A.k)).obj (Q false)).obj.chi| ≤ (∑ t ∈ (plan (d + 1)).rows, |(plan (d + 1)).coef t|) * A.α := by
  obtain ⟨b, n, window⟩ := (Products.Rough.constants (d + 1)).later _ (Nat.le_add_right _ lag)
  obtain ⟨C₀, one, window⟩ := ((eventually_ge_atTop 1).and window).exists
  obtain ⟨o, N, c, (rfl : o = (Products.Rough.constants (d + 1)).o + lag), long, -, bond⟩ := exists_bond (d + 1) ⟨b, _, n, C₀, le_add_right (Products.Rough.constants (d + 1)).two, one,
    fun {_ _ _ Y H _ _ _} => window ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ (Transport.Frame.moves Y H)⟩ @(Products.Rough.constants (d + 1)).shared (2 * K + Values.margin d + Values.margin (d + 1))
  obtain ⟨M, L, aims⟩ := exists_aims d N
  obtain ⟨L₁, liftingCondition⟩ := exists_powerCell_comparison_data d N M ℓ
  have tiny (c : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ x in 𝓝[>] (0 : ℝ), c * x ≤ ε := (((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left nhdsWithin_le_nhds).eventually_le_const p
  refine ⟨(Products.Rough.constants (d + 1)).o + lag, N, L, M, by unfold Values.margin at long; omega,
    fun σ σ0 => ((bond σ σ0).and (eventually_ge_atTop 1)).mono fun C ⟨main, C1⟩ P _ X ι ν _ _ V chart v corners => ?_⟩
  obtain ⟨J, _, φ, words, mono, last⟩ := main corners
  clear main bond
  refine ⟨J, ‹_›, φ, words, mono, fun δ δ0 ε ε0 => ?_⟩
  obtain ⟨η₂, bond, near, two, (p₂ : 0 < η₂)⟩ := ((last δ δ0).and ((tiny (N * c) ε0).and ((tiny 2 ε0).and self_mem_nhdsWithin))).exists
  obtain ⟨γ, γ0, ζ, ζ0, next⟩ := aims η₂ p₂
  obtain ⟨η, trade, less, (η0 : 0 < η)⟩ := ((tiny (Values.conversionConstantCost d * 2) γ0).and ((tiny 21 p₂).and self_mem_nhdsWithin)).exists
  refine ⟨η, ⟨η0, by linarith only [two, less, η0]⟩, 2 * η₂, ⟨by positivity, two⟩, ζ, ζ0, fun B => (liftingCondition B η η0).imp fun ω => .imp_right fun all => ?_⟩
  filter_upwards [all, Ioc_mem_nhdsGT one_pos] with θ k l
  obtain ⟨⟨m, m0, first⟩, θ0, θ1⟩ := And.intro k l
  clear k
  obtain ⟨u, u0, m₂, q₂, second⟩ := next m
  obtain ⟨κ, eq⟩ : ∃ κ, 2 * ((d + 1 : ℕ) + 1) * Far.Spare.rise (d + 1) * m₂ = κ := ⟨_, rfl⟩
  refine ⟨κ, by have := Far.Spare.rise_pos (d := d + 1); rw [← eq]; positivity, max (max m m₂) (2 * N * κ), ?_⟩
  clear last aims liftingCondition next all
  filter_upwards [tiny κ p₂, tiny (((d + 1 : ℕ) + 3) * (L ^ (d + 1) * m₂)) p₂, tiny ((d + 3) * (L₁ ^ d * m)) η0, Ioc_mem_nhdsGT one_half_pos] with θ' l₀ l₂ l₁ half
  rintro i H H' _ big 𝕋 A h s T ψ O x₀ W _ S ⟨rfl, size, modulus, small, ap⟩ sub same placed orders hall
  have mid := (s.mid_eq T).1
  have am : IsAmple (X.self.all.rich H) ((s.toCircleProduct T).mid A.k) := orders.mid.1 ▸ O.ample
  have ah : IsAmple (𝕋.base.flat.all.rich H) h := mid ▸ am
  have ch : Cvx ((s.toCircleProduct T).mid A.k) := am.nef
  have u₁ : θ / 2 ∈ Ioc 0 1 := ⟨half_pos θ0, by linarith only [θ1]⟩
  have cv₁ : Cvx ((s.toCircleProduct T).mid A.k + ((θ / 2) • (s.toCircleProduct T).mid A.k - (s.toCircleProduct T).mid A.k)) := (ch.smul u₁.1.le).congr
  have cv₂ : Cvx (A.k + (u • A.k - A.k)) := (s.nef.smul u0.1.le).congr
  obtain ⟨_, _, D, feeds⟩ := first (s.toCircleProduct T) S am big.out sub orders hall
  choose S₁ ker using feeds.exists_kernel η0.le
  have fits := feeds.fits ker ap (fun f => (congrArg 𝕋.base.flat.embed (same f)).trans (T.fn_embed _).symm) ⟨cv₁, (ch.smul (sub_nonneg.2 u₁.2)).congr⟩ η0 C1 half.2 (by linarith only [l₁])
    ((mul_assoc ..).ge.trans trade) less
  have reg := ((Summit.Free.sheaf 𝕋.base D.pos H).twist ((ℓ + 1) • (s.toCircleProduct T).mid A.k + ((θ / 2) • (s.toCircleProduct T).mid A.k - (s.toCircleProduct T).mid A.k))
    (cv₁.add (ch.smul ℓ.cast_nonneg)).congr).regular
  obtain ⟨_, _, E, aims⟩ := second s T ah (isSheet_twist (u := ℓ + θ / 2) D.pos ⟨by positivity, by rify at short; linarith only [short, θ1]⟩
    ah.nef (by rw [mid]; module)) reg ((congrArg (fun h : Deg H => D.r * X.vol h) mid).symm.trans D.rank) (zero_le_one.trans C1) placed fits
  have _ (j : Bool) : HasLengths (((lined (s.toCircleProduct T)).obj (Products.GradedSubmodules.quot (twist (S₁ j) ((ℓ + 1) • (s.toCircleProduct T).mid A.k + ((θ / 2) • (s.toCircleProduct T).mid A.k - (s.toCircleProduct T).mid A.k))))).twist A.k) :=
    fun a => hasLengths_lined (s.toCircleProduct T) (a + A.k)
  choose S₂ ker' using aims.exists_kernel p₂.le
  have gauge x (m : x ∈ Icc 0 1) := Far.Spare.gauge_free (Y := 𝕋.base.flat.line) E.pos s.nef cv₂ (s.nef.smul (x := 3 - u) (by linarith only [u0.2])).congr m
  rw [E.rank, eq] at gauge
  obtain ⟨Q, π, good, le⟩ := bond i A E cv₂ size (s.nef.smul (sub_nonneg.2 u0.2)).congr ker' aims
    ((Transport.isFine_sheaf (D := ∅) (v := 0) (h := 0) _ nofun (show Cvx _ from Cvx.zero.congr)).thick.iso (FormsAsCovers.Shear.twZero rfl _))
    (fun x m => (mul_le_mul_of_nonneg_left (gauge x ⟨m.1.le, m.2⟩) (zero_le_one.trans C1)).trans (modulus x m)) half ((gauge _ ⟨half.1.le, by linarith only [half.2]⟩).trans l₀)
    (by linarith only [l₂]) small
  clear first second bond
  refine ⟨Q, fun j => ⟨⟨.of (ker j) u₁ fun n ⟨a, b⟩ _ e => ?_, D.rank.trans_le (le_sup_of_le_left le_sup_left), (good j).2.1, fun x m => ?_, .of (ker' j) u0 fun n ⟨a, b⟩ _ e => ?_,
    E.rank.trans_le (le_sup_of_le_left le_sup_right), ⟨π j, fun n ⟨a, b⟩ => ?_⟩, fun z k n ⟨a, b⟩ => ?_⟩, _, _, (good j).1⟩, le⟩
  swap
  · rw [Real.rpow_one]
    exact (gauge_below (good j).2.2.1 s.nef m).trans ((mul_le_mul_of_nonneg_left (gauge x ⟨m.1.le, m.2⟩) (by positivity)).trans
      ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right le_sup_right m.1.le)))
  · exact (congrArg _ (by rw [← e]; simp only [map_add, map_smul, map_nsmul, map_zero]; module)).mp ((feeds.rows 0 (.inl rfl)).2 n (mem_grid ⟨a, by omega⟩) 0 (by omega)).1
  · exact (congrArg _ (by rw [← e]; module)).mp ((aims.rows 0 (.inl rfl)).2 n (mem_grid ⟨a, by omega⟩) 1 (by simp))
  swap
  · have := kills_of_aims aims (ker' j) (n := n) ⟨a, by omega⟩ k (small _ k).1
    exact this
  have := (good j).2.2.2 n (mem_grid ⟨a, by omega⟩) (Nat.cast_le.2 (by omega))
  rw [show (n : ℝ) • A.k + 0 = n • A.k by module, ← mul_assoc] at this
  exact ⟨this.1.trans near, this.2.1.trans near, this.2.2.1.trans near, this.2.2.2.trans near⟩

end FormsAsCovers.Summit.Prime.StrongRankDescent
