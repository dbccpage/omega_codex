import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.EventualTerms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.FromFirstClause

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main
open Filter Topology Choices Summit.Near Summit.Near.Top
open Grand (IsPolytope)
open Grand.Limit (IsConvex majorant)
open Fibres (polars)
open Prime.Term (TestConstants)
open Robustness.Covers (Cvx)
attribute [local instance] Prime.Settled.field

section
variable {G : Given} {C : Choices G} {u : C.T.P → ℝ}

theorem Choices.plus_place (i) (k : IsPlus u) : IsPlus (u ∘ C.place i) := ⟨(lifting C i).hom.some.isPull.convex k.1, fun _ => k.2 _⟩

theorem Choices.plus_hull (C : Choices G) (Θ : Robustness.Polytopes.Thetas G.n) (j) : IsPlus (Θ.Q (fun p => (C.pr p).chain) j) :=
  ⟨(Robustness.Polytopes.isHull_hull (C.T.isShtukas C.atlases.one).units (Θ.finite j) (Θ.nonempty j) _).convex, Θ.Q_nonneg _ j⟩

theorem Choices.plus_rest (Θ r j) (k : IsPlus u) : IsPlus ((C.polytope Θ r j + u) ∘ C.place 1 - r • Θ.Q (fun p => (C.pr p).chain) j ∘ C.place 1) := by
  rw [Pi.add_comp, Pi.smul_comp, add_sub_cancel_left]; exact plus_place 1 k

theorem eventually_exists_deg_eq_posPart {P : Type} [Grand.Limit.Divisors P] {u : P → ℝ} (c : IsConvex (-u)) : ∀ᶠ H in polars P, ∃ B : Deg H, B.1 = u⁺ := by
  have inside {u : P → ℝ} (c : IsConvex u) := Fibres.polars_mem (FormsAsCovers.Tests.Space.mem_div (Y := convex _) c)
  filter_upwards [inside c, inside (u := u⁻) (Grand.Limit.Divisors.sup_mem c (convex _).Convex.zero_mem)] with H a b
  exact ⟨⟨_, b⟩ - ⟨_, a⟩, (sub_neg_eq_add u⁻ u).trans (eq_add_of_sub_eq' (posPart_sub_negPart u)).symm⟩
end

theorem small_ratio {J E c least k most : ℝ} (pos : 0 ≤ J ∧ 0 ≤ E ∧ 0 ≤ k ∧ 0 < least) (high : least ≤ c) (le : 3 * J * (E / least) * k < most) : |3 * J * (k * E / c)| ≤ most := by
  obtain ⟨_, _, _, l⟩ := pos
  have := l.trans_le high
  rw [abs_of_nonneg (by positivity)]; grw [← high]; exact le.le.trans_eq' (by ring)

set_option maxHeartbeats 3200000 in
theorem Internal.decides_of (G : Given)
    (terms : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids] {𝔸 : C.base.counted.Atlas} (S : C.Shared 𝔸) (s : ℚ), ∃ Ψ : ℕ → C.T.P → ℝ, (∀ k, Summit.Exact.IsBase C.o (C.pr · |>.det) 0 (Ψ k)) ∧
      ∀ᶠ δ in dials, ∀ a, ∀ᶠ H in polars C.Top, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ {Q} {F : C.Frame Q H}, F.frame.IsFull →
      ∀ {g : 𝔸.model.Hom C.total C.base.pull} {κ π size letters y K ε cost η m} {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} {P : 𝔅.Placing δ m} {r w}, π.Reads K cost cost ε → 0 < r →
      𝔅.stand.Fixed w → (∃ j, (C.tower.towerLevels.C j).Carries w.ψ) → (∀ v, w.ψ v ≠ 0 → |(FormsAsCovers.Close.flow C.Λ).pos v - s| ≤ S.w) → P.EventuallyHasRankFunctions S s r w Ψ → P.Decides S s r w) :
    ∃ Θ : Choices G → Robustness.Polytopes.Thetas G.n, (∀ C A, Θ { C with atlases := A } = Θ C) ∧ ∀ᶠ C : Choices G in choices G, letI Θ := Θ C
    ∀ [C.HasGrids], C.IsTiedTower → C.total.NearlyContainsPolytopes → ∀ {𝔸 : C.base.counted.Atlas} (g : 𝔸.model.Hom C.total C.base.pull), g.change = C.base.hom.change →
    ∀ S : C.Shared 𝔸, S.B.AbsorbsExponent → ∀ (s : ℚ) a, ∀ᶠ δ in dials, ∀ m ≥ 0, ∀ h ∈ Set.Ioc (0 : ℚ≥0) 1, ∀ᶠ r : ℝ in atTop,
    ∀ least > 0, ∀ᶠ k in 𝓝[>] 0, ∀ α > 0, ∀ᶠ j in atTop, ∃ offer : C.Offer, ∀ (wish : C.Wish) n₁ R₁, IsPolytope R₁ → R₁ ∘ C.total.val n₁ ∈ Set.Icc 0 majorant →
    ∀ {r₁} (π : TestConstants C.dim r₁), π.α = α ∧ π.k = k ∧ ((2 ^ π.Δ.i : ℕ) / π.q : ℚ≥0) = h → ∀ K ≥ 1, ∀ᶠ cost in atTop, ∀ᶠ η in 𝓝[>] 0, ∀ᶠ letters in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ size,
    ∀ᶠ j₂ in atTop, ∀ n R, IsPolytope R → R ∘ C.total.val n ∈ Set.Icc 0 majorant → ∀ᶠ H in polars C.Top, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) →
    ∀ (F : C.Frame ![C.polytope Θ r j₂ + R ∘ C.total.val n, C.polytope Θ r j + R₁ ∘ C.total.val n₁] H) (e : F.frame.r₁ = r₁), F.frame.IsFull → ∀ᶠ κ in atTop,
    ∀ {y} (𝔅 : AssembledFrameData F g κ a (e ▸ π) size letters y K ε cost η) (P : 𝔅.Placing δ m), P.terms s = offer.terms wish k →
    ∀ c ≥ least, ∀ w : Prime.Weight C.Λ, 𝔅.stand.Fixed w → (∃ j, (C.tower.towerLevels.C j).Carries w.ψ) →
      (∀ v, w.ψ v ≠ 0 → |(FormsAsCovers.Close.flow C.Λ).pos v - s| ≤ S.w) → P.Decides S s c w := by
  obtain ⟨Θ, early, gauged⟩ := Prime.Strong.exists_gauged G
  refine ⟨Θ, early, ?_⟩
  filter_upwards [gauged, terms, Robustness.Good.eventually_below (G := G)] with C gauged exist below _ _ _ 𝔸 g usual S stock s a
  obtain ⟨⟨o, M, N₁, N₂, gauged⟩, Ψ, base, terms⟩ := And.intro (@gauged _) (exist S s)
  obtain ⟨R, K₀, pos, gauged⟩ := gauged g S s a usual base
  obtain ⟨C₀, gauged, C1⟩ := (gauged.and (eventually_ge_atTop 1)).exists
  refine terms.mp (eventually_dials.2 ?_)
  filter_upwards [gauged, eventually_gt_atTop M] with J gauged long
  obtain ⟨T, gauged, judges⟩ := (gauged.and (AssembledFrameData.judges g s (Prime.Rays.Rows (C.dim + 1) 2) stock N₁ N₂ o (C.dim + 3) J)).exists
  refine judges.mono fun N judges => judges.mono fun W judges => (eventually_ge_atTop 1).mono fun E E1 terms m _ h range => ?_
  have h0 : (0 : ℝ) < h := mod_cast range.1
  obtain ⟨ν, ν0, wide⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.const_mul_atTop h0).eventually_ge_atTop 4)).exists
  obtain ⟨b, most, most0, gauged⟩ := gauged ⌈m⌉₊ ν ν0
  filter_upwards [(tendsto_id.const_mul_atTop h0).eventually_ge_atTop 4, (tendsto_id.const_mul_atTop h0).eventually_ge_atTop (2 * R * K₀)] with r r₁ r₂ least l0
  filter_upwards [Robustness.Degrees.eventually_times (3 * J * (E / least)) most0, tendsto_inv_nhdsGT_zero.eventually_ge_atTop b, self_mem_nhdsWithin] with k k₁ k₂ (k0 : 0 < k) α α0
  obtain ⟨α', α'0, ε₀, ε0, judges⟩ := judges E E1 C₀ C1 α α0
  filter_upwards [gauged α' α'0] with j gauged
  obtain ⟨D, L, cD, ι, _, η₀, η0, ω, ω0, gauged⟩ := gauged
  refine ⟨⟨D, cD, L⟩, fun wish n₁ R₁ poly mem _ π ⟨eα, ek, eh⟩ K _ => ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (Prime.Term.quotientValueConstCost C.dim)] with cost c0 c1
  refine (judges η₀ η0).mono fun η judges => (judges ι).mono fun letters judges => (π.eventually_reads K c0 c1).mono fun ε reads size => .of_forall fun j₂ n R₂ _ _ => ?_
  have tiny : min (min ε₀ (size + 2 : ℝ)⁻¹) 1 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by positivity, inf_le_right⟩
  obtain ⟨V, solid, gauged⟩ := gauged _ tiny _ _ _ wish.B wish.range
  have up (i) {u} (c : IsConvex u) : IsConvex (u ∘ C.place i) := (lifting C i).hom.some.isPull.convex c
  have inside {u} (c : IsConvex u) := Fibres.polars_mem (FormsAsCovers.Tests.Space.mem_div (Y := convex _) (up 0 c))
  obtain ⟨cB, cz, -⟩ := Prime.Strong.convex_base (C := C) s
  filter_upwards [gauged, judges, terms a, inside cz, eventually_exists_deg_eq_posPart (u := C.bandData.B s ∘ C.place 0) (up 0 cB)] with H gauged judges terms mz band major F e full
  subst e
  refine .of_forall fun κ y 𝔅 P offer c high w fixed carries narrow => terms major full reads (l0.trans_le high) fixed carries narrow <|
    judges major P (ω := fun _ => ω) ⟨eα, long.le⟩ full ⟨P.strict, P.early⟩ fun β β0 => ?_
  obtain ⟨B, eB⟩ := band
  obtain ⟨q, Z, 𝒦, Good, ⟨eq, eZ⟩, rank, gauges, likens⟩ := gauged F.frame.big major (z := ⟨_, mz⟩) rfl eB
  have hull := plus_place 1 (C.plus_hull (Θ C) j)
  have plus : IsPlus q.1 := by rw [eq, Pi.smul_comp]; exact (hull.smul K₀.cast_nonneg).add (isPlus_point (unit_near C 1))
  have rest := plus_rest (Θ C) r j (u := R₁ ∘ C.total.val n₁) ⟨C.total.isConvex poly, mem.1⟩
  have share : (2 ^ π.Δ.i / π.q : ℝ) = h := by rw [← eh]; simp only [NNRat.cast_div, NNRat.cast_natCast]; rw [Nat.cast_pow, Nat.cast_ofNat]
  have small := small_ratio ⟨J.cast_nonneg, zero_le_one.trans E1, k0.le, l0⟩ high k₁
  rw [← ek] at small
  refine ⟨⟨(R : ℝ) • q, q, Z, 𝒦, β, _, Good β (3 * J * (π.k * E / c)), ⟨plus.1, ((Cvx.of plus.1).smul (sub_nonneg.2 (Nat.one_le_cast.2 pos.1))).congr, β0⟩,
    fun i => ⟨_, (solid i).1.1, (solid i).1.2, (eZ i).1⟩, ⟨_, fun _ => (Robustness.Good.tameSize_mem _).1, below, fun i => (solid i).2.1.imp fun _ k => (eZ i).1 ▸ fun _ => k _⟩, fun i => ?_,
    fun i => Nat.cast_smul_eq_nsmul ℝ i C.fast ▸ (eZ i).2⟩, rfl, ⟨tiny.1.le, inf_le_left.trans inf_le_left⟩, ?_, fun p => ⟨ω0, likens β β0 _ small p⟩,
    AssembledFrameData.Internal.hasTerms _ (b := b) (by rw [offer]; exact gauges) rfl (fun _ _ _ _ _ _ _ am k => rank am k) ⟨rfl, eB⟩ share ⟨hull, rest⟩ ⟨r₁, wide, ν0, Nat.zero_lt_of_lt long⟩
      ⟨small, inf_le_left.trans inf_le_right, by rw [offer]; exact k₂⟩⟩
  · obtain ⟨x, k⟩ := (solid i).2.2
    exact ⟨max x 0, le_sup_right, (up 0 (k.add ((solid i).1.1.convex.const_mul (sub_nonneg.2 (le_max_left x 0))))).congr fun _ => by
      rw [Submodule.coe_add, Submodule.coe_smul, (eZ i).1, (eZ i).2]; simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  filter_upwards [(F.tendsto_near.const_mul_atTop h0).eventually_ge_atTop (2 * R)] with n late
  have left := F.plus_step share ⟨hull, rest⟩ (n := n) ⟨r₂, (mul_pos h0 (F.pos n).1).le, late⟩
  rw [show _ + _ = ((2 : ℝ) • (R : ℝ) • q).1 from funext fun _ => by simp only [Submodule.coe_smul, eq]; dsimp; ring] at left
  have all := (plus.smul R.cast_nonneg).smul zero_le_two
  exact ⟨⟨all.1, by rw [one_smul]; exact left.1⟩, all.2, by rw [one_smul]; exact sub_nonneg.1 left.2⟩

end FormsAsCovers.Summit.Main
