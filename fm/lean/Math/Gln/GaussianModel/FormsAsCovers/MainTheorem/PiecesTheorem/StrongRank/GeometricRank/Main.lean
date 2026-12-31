import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.LineEquationsAndTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.RankFunctionExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.RankAxioms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.IrregularityRank

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory Filter Topology Transport RamanujanBound NumberField Robustness
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Shear (tw)
open Fibres (polars sharp)
open Robustness.Link (ShiftRepresentation)
open GaussianFoundations.Laurent (Op)

variable {P P₀ : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {Y : X.Over} {A H : (convex P).Convex}

structure IsTestCompatible (D : Generic.Scale ℕ (Y.all.rich H)) (z W o : Deg H) (t : Generic.Test (X.self.all.axes H)) (Ω : Set P) (n : ℕ → ℕ) (l : ℝ) : Prop where
  late : D.𝒰 ≤ atTop (α := ℕ)
  kind (i) : D.κ i = Generic.kind Y z (n i • W)
  sees : Generic.SeesOnly Y z Ω
  fading : Generic.HasNarrowDenominators X z.1 Ω
  large (i) : ∃ δ > (0 : ℝ), δ • majorant ≤ (D.h i).1
  value {i} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} (g) : (Generic.kind Y z (n i • W)).Has (D.h i) E →
    t ((tw _ R (o - g)).obj ((StrongRankDescent.root Y H).cx ((tw _ R g).obj E))) = l * D.t E

def Twists (D : Generic.Scale ℕ (Y.all.rich H)) (z o : Deg H) {B : P → ℝ} (Φ : Fibres.Formula B) (ξ : Tests.Poly P) (l : ℝ) : Prop := ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
  ∃ t, Generic.Sums (R := R) Y z Φ ξ t ∧ ∀ E, t ((tw _ R o).obj E) = l * D.t E

theorem isRank_units (D : Generic.Scale ℕ (Y.all.rich H)) {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y} {n σ}
    (k : Ranks.IsRank D.𝒰 (L := fun i => Values.stage (𝕋 i) (D.ample i) (Values.kind Y H ∅)) n σ) : Ranks.IsRank D.𝒰 (L := fun i => D.stage (𝕋 i).base.Cᵐᵒᵖ i) n σ := by
  have fit {M} (f : Ranks.IsFit D.𝒰 (L := fun i => D.stage (𝕋 i).base.Cᵐᵒᵖ i) n M) :
    Ranks.IsFit D.𝒰 (L := fun i => Values.stage (𝕋 i) (D.ample i) (Values.kind Y H ∅)) n M := f.imp fun _ l => l.mono fun _ l j m => ⟨(l j m).1, fun _ => False.elim⟩
  obtain ⟨a, b, c⟩ := k
  constructor <;> intros <;> [apply a; apply b; apply c] <;> first | assumption | exact fit ‹_›

theorem rank_across {𝒰 : Ultrafilter ℕ} {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y} {h : ℕ → Deg H} {am : ∀ i, IsAmple (Y.all.rich H) (h i)} {N σ} {η ℓ : ℝ}
    (k : Ranks.IsRank 𝒰 (L := fun i => Values.stage (𝕋 i) (am i) (Values.kind Y H ∅)) N σ) {M T M' : Values.Ground (fun _ => H) 𝕋} (u : ∀ i, M i ⟶ T i) (v : ∀ i, M' i ⟶ T i)
    (near : ∀ᶠ i in 𝒰, ∀ n ∈ Set.Icc 1 N, isoError ((u i).app (n • h i)) ≤ η ∧ isoError ((v i).app (n • h i)) ≤ η ∧ len ((M i).obj (n • h i)) ≤ ℓ) :
    |σ M - σ M'| ≤ 2 * N ^ 2 * η ∧ ∀ᶠ i in 𝒰, ∀ n ∈ Set.Icc 1 N, len ((M' i).obj (n • h i)) ≤ ℓ + η + η := by
  have one := near.mono fun i k n m => (sub_le_iff_le_add'.1 ((abs_sub_le_iff.1 (abs_len_sub_le ((u i).app _))).2.trans (k n m).1)).trans (add_le_add (k n m).2.2 le_rfl)
  have two := (near.and one).mono fun i k n m => (sub_le_iff_le_add'.1 ((abs_sub_le_iff.1 (abs_len_sub_le ((v i).app _))).1.trans (k.1 n m).2.1)).trans (add_le_add (k.2 n m) le_rfl)
  have fit {M : Values.Ground (fun _ => H) 𝕋} {m} (l : ∀ᶠ i in 𝒰, ∀ n ∈ Set.Icc 1 N, len ((M i).obj (n • h i)) ≤ m) :
      Ranks.IsFit 𝒰 (L := fun i => Values.stage (𝕋 i) (am i) (Values.kind Y H ∅)) N M := ⟨m, l.mono fun _ k n i => ⟨k n (Finset.mem_Icc.1 i), fun _ => False.elim⟩⟩
  have sum {f : ℕ → ℝ} (l : ∀ n ∈ Set.Icc 1 N, f n ≤ η) : ∑ n ∈ Finset.Icc 1 N, f n ≤ N * η := (Finset.sum_le_sum fun n m => l n (Finset.mem_Icc.1 m)).trans (by simp)
  refine ⟨?_, two⟩
  grw [abs_sub_le _ (σ T), abs_sub_comm (σ T), k.near u (fit (near.mono fun _ k n m => (k n m).2.2)) (fit one) (near.mono fun _ k => sum (k · · |>.1)),
    k.near v (fit two) (fit one) (near.mono fun _ k => sum (k · · |>.2.1))]
  exact le_of_eq (by ring)

set_option maxHeartbeats 3200000 in
variable (d) in
theorem exists_eventuallyHasRankFunctions : ∃ n₀ : ℕ, ∀ᶠ N : ℕ in atTop, ∃ C ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {z W o Φ : Deg H} {t Ω 𝓦 n h₀ h K ε δ a l₀ l₁ l₂ l x}
    (Λ : Line N (Rays.delay d) z W t Ω 𝓦 n h₀ K δ a l₀ l₂ (X := X)) [Fact (X.IsBig H.1)] [Fact (X.line.IsBig Λ.H'.1)] {p τ} {D : Generic.Scale ℕ (Y.all.rich H)},
    letI 𝒵 i : Set _ := {(n i • Λ.w.K).1}; ∀ {c}, (|x * l₀| + |x * l₁|) * C ≤ c →
    Rig N (Rays.delay d) z t Λ.w n Λ.points h (fun i => o - (2 * d + 3) • h i) p τ l₀ l₁ → Deep X.line atTop (H := fun _ => Λ.H') τ 𝒵 p a → 0 ≤ a → |x| * a ≤ 1 →
    δ ∈ Set.Icc 0 1 → (1 + c) * δ ≤ ε → (∀ i, (Λ.p i).1 ≤ (p i).1) → IsTestCompatible D z W o t Ω n l → D.h = h → (∀ u ∈ ({Λ.w.B, Λ.w.K₀, W} : Set _), (convex P).Dominates Φ u.1) →
    ∀ (s : ∀ i, StrongRankDescent.SmallSlopeLinePolarisation (h i) (p i) N δ), (∀ i, (s i).L = (Λ.linePolarisation i).L) → ∀ {B : Prime.Ground} {f} {b : B.Cell tripleUltrafilter} [∀ m, Algebra ℚ (Op (b.Λ m).L)] (O : CellChoice (Y := Y) f b)
    {T : ∀ i, ShiftRepresentation (O.𝕋 i).base.flat}, (∀ i, StrongRankDescent.Wheel (T i)) → ∃ μ : O.StrongRankData N D (18 * N ^ 2 + 1) (x * l / (3 * N)) (9 * N ^ 2 + 7 * c) ε Φ, μ.E = Λ.equations ∧ ∀ e : ℤˣ,
      Ranks.IsRank D.𝒰 (L := fun i => Values.stage (O.𝕋 i) (D.ample i) (Values.kind Y H ∅)) N (μ.τ e) ∧
      Rays.IsMeter (H := fun _ => H) (H' := fun _ => Λ.H') D.𝒰 (Rays.opened d) n₀ (fun i => (s i).toCircleProduct (T i)) h p 𝒵 (((e : ℤ) * x) • τ) (μ.τ e) ∧
      ∀ ⦃u : Deg H⦄, (∀ᶠ i in D.𝒰, AreSmall X.line.self {(Λ.w.up u).1} ((N : ℝ)⁻¹ • p i)) → Deep X.line atTop (H := fun _ => Λ.H') τ (insert (Λ.w.up u).1 <| 𝒵 ·) p δ →
        ∀ ⦃M : Values.Ground (fun _ => H) O.𝕋⦄ ⦃Γ η m⦄, 0 < η → Values.IsUniform D.𝒰 h N Γ → (∀ᶠ i in D.𝒰, Values.Covers (Γ i) {(n i • Λ.w.K₀).1, u.1} (h i) N η (M i) ∧
          ∀ k ∈ Set.Icc 1 N, len ((M i).obj (k • h i)) + η ≤ m) → |μ.τ e M| ≤ N ^ 2 * (η + (δ + |x| * δ) * m) := by
  obtain ⟨k, C, C0, link⟩ := StrongRankDescent.exists_value d (Rays.delay d)
  obtain ⟨J, G, low, main⟩ := Rays.exists_meters d k
  refine ⟨StrongRankDescent.followed d J, ?_⟩
  filter_upwards [main, eventually_gt_atTop k, eventually_ge_atTop G] with N main lt high
  refine ⟨C * N ^ 2, by positivity, ?_⟩
  rintro P _ X Y H z W o Φ t Ω 𝓦 n h₀ _ K ε δ a l₀ l₁ _ l x Λ _ _ p τ D c most ρ deep a0 one mem tiny above tested rfl walls s same B f b _ O T wheel
  have am (i) := ample_of (X := X.line) (ρ.fits i).high
  have size (e : ℤˣ) : |(e : ℤ) * x| = |x| := by rw [abs_mul, abs_unit_intCast, one_mul]
  have norm (e : ℤˣ) := deep_one deep (am · |>.nef) a0 ((size e).symm ▸ one) tested.late fun _ => subset_rfl
  have small (i) : AreSmall X.line.self (Subtype.val '' Λ.w.high (n i)) ((N : ℝ)⁻¹ • p i) :=
    Set.forall_mem_image.2 fun y m => ((ρ.fits i).high.kill y m).imp_right fun k => ⟨_, rfl, k.1, k.2⟩
  have sub (i) : {(n i • Λ.w.K).1} ⊆ Subtype.val '' Λ.w.high (n i) := Set.singleton_subset_iff.2 ⟨_, .inr rfl, rfl⟩
  obtain ⟨σ, rank, near⟩ := main D.𝒰 (H := fun _ => H) (H' := fun _ => Λ.H') (D := fun i => {(n i • Λ.w.K).1}) O.𝕋 s T D.ample (fun _ => Values.kind Y H ∅) mem am
    (.of_forall fun i => ⟨Λ.large.imp fun _ => .imp_right (· i |>.trans (above i)), fun y m => small i y (sub i m)⟩)
  clear main
  refine ⟨⟨fun e => σ (((e : ℤ) * x) • τ), fun e => (isRank_units D (rank _ (norm e)).1).mono (show N ≤ N + 2 * d + 2 by omega), Λ.equations, .of_forall fun i => ⟨Λ.areSmall (ρ.fits i).low,
      fun eq weak g m j o => Λ.kills (ρ.fits i).low weak tested.fading (by dsimp only; rw [tested.kind]; rfl) (tested.large i) (eq ▸ walls) m
        (Λ.convex_row (ρ.fits i).low m o.1)⟩,
    fun {Γ M U M' E} u v η ℓ pos ℓ0 uniform round hyp => ?_⟩, rfl, fun e => ⟨(rank _ (norm e)).1, (rank _ (norm e)).2, fun u narrow edge M Γ η m pos uniform cover => ?_⟩⟩
  swap
  · obtain ⟨_, -, -, value⟩ := near (D' := fun i => {(Λ.w.up u).1, (n i • Λ.w.K).1}) pos uniform (.of_forall fun i => Set.subset_insert ..)
      ((narrow.and cover).mono fun i k => ⟨Set.forall_mem_insert.2 ⟨k.1 _ rfl, fun y m => small i y (sub i m)⟩, by
        rw [Submodule.coe_smul_of_tower, Λ.w.mid] at k; rw [StrongRankDescent.zeroSlices, Set.image_pair, Set.pair_comm]; exact k.2⟩)
    exact (value _ (norm e)).2 _ (mul_nonneg (abs_nonneg x) mem.1)
      (Fine.deep_comp (s := id) (deep_times edge (am · |>.nef) mem.1 (congrArg (· * δ) (size e)).le) tested.late fun _ => subset_rfl)
  have move (e) := rank_across (rank _ (norm e)).1 u v (hyp.mono fun _ k => k.2.2)
  have twice : η ≤ 2 * η := by linarith only [pos]
  obtain ⟨Q, q, conv, value⟩ := near (M := M') (m := ℓ + 5 * η) (pos.trans_le twice) uniform (.of_forall sub)
    ((hyp.and (move 1).2).mono fun i k => ⟨small i, StrongRankDescent.covers_mono k.1.1 twice, fun j m => by linarith only [k.2 j m]⟩)
  clear near rank
  obtain ⟨r, er, r₁, r₂⟩ : ∃ r, r = 2 * η + δ * (ℓ + 5 * η) ∧ 2 * η ≤ r ∧ r ≤ 7 * η + δ * ℓ :=
    ⟨_, rfl, le_add_of_nonneg_right (mul_nonneg mem.1 (by positivity)), by linarith only [mul_le_mul_of_nonneg_right mem.2 pos.le]⟩
  replace value (e : ℤˣ) : ∀ᶠ i in D.𝒰, |σ (((e : ℤ) * x) • τ) M - (e : ℤ) * (x • τ) i fun c => (Q i).obj.chi (c - Rays.delay d • p i)| ≤ 2 * N ^ 2 * η + N ^ 2 * r :=
    (value _ (norm e)).1.mono fun i k => (abs_sub_le ..).trans (add_le_add (move e).1 (by simp only [sub_eq_add_neg _ (_ • p i), er]; exact (congrArg (|_ - ·|) (mul_assoc ..)).ge.trans k))
  have N1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 lt.pos
  have r0 : 0 < r := by linarith only [pos, r₁]
  have c0 : 0 ≤ c := le_trans (by positivity) most
  have less : δ ≤ ε := by linarith only [tiny, mul_nonneg c0 mem.1]
  have ε0 := mem.1.trans less
  refine ⟨?_, fun e => ?_⟩
  · obtain ⟨i, y, w⟩ := ((value 1).and (value (-1))).exists
    refine le_of_eq_of_le (congrArg _ (by simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; ring)) (((abs_add_le ..).trans (add_le_add y w)).trans ?_)
    grw [r₂, less]; linarith only [pos, show 0 ≤ (16 * N ^ 2 + 1) * (ε * ℓ) by positivity]
  have s₀ : N * r ≤ N * (N * r) := le_mul_of_one_le_left (by positivity) N1
  have s₁ : N * (2 * η) ≤ _ := s₀.trans' (by gcongr)
  filter_upwards [link (m := N * (ℓ + 5 * η)) (η := N * (N * r)) (M := M') (E := E) (Q := Q) (ρ.lined tested.late Y x) s wheel lt.le low (by positivity)
    ((le_mul_of_one_le_left (by positivity) N1).trans s₁) s₁ (show G * (N * (2 * η + δ * (ℓ + 5 * η))) ≤ _ by rw [← er]; gcongr)
    (s₀.trans' (by rw [mul_left_comm]; gcongr; linarith only [er, pos])) q.deep (conv.mono fun _ => .imp fun _ k => ⟨_, k.imp fun _ => .intro ⟨.refl _⟩⟩)
    (fun _ pos => (round _ pos).mono fun _ k => k.mono fun i k => by dsimp only at k; rw [tested.kind] at k; exact k.imp_left (Λ.has (ρ.fits i).low tested.sees))
    (hyp.mono fun _ k => ⟨_, _, StrongRankDescent.covers_mono k.1 twice⟩) (hyp.mono fun i k => ⟨StrongRankDescent.joins_of_near k.2.1 (by omega) pos.le (u i) (v i) fun j m => (k.2.2 j m).imp_right And.left,
      fun _ ⟨j, m, e⟩ => e ▸ (k.2.1.irreg j (Finset.mem_Icc.2 ⟨m.1, m.2.trans (by omega)⟩)).trans twice⟩), value e, (round 1 one_pos).exists.choose_spec] with i first second has
  have eq := tested.value ((2 * d + 3) • D.h i) (tested.kind i ▸ has.1)
  rw [eq, same, Λ.width, show x * l₀ * ((3 * N : ℝ)⁻¹ * (l₀⁻¹ * (l * D.t (E i)))) = x * l / (3 * N) * D.t (E i) by have := ρ.pos.1; field_simp] at first
  refine (abs_sub_le ..).trans ((add_le_add second (le_of_eq_of_le (by rw [mul_left_comm _ ((e : ℤ) : ℝ), ← mul_sub, abs_mul, abs_unit_intCast, one_mul]) first)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left r₂ (add_nonneg (sq_nonneg (N : ℝ)) c0), mul_le_mul_of_nonneg_right tiny ℓ0, mul_nonneg mem.1 ℓ0, show 0 ≤ N ^ 2 * (ε * ℓ) by positivity,
    mul_le_mul_of_nonneg_right most (show 0 ≤ r by linarith only [r₁, pos]),
    mul_le_mul_of_nonneg_right less (mul_nonneg (sq_nonneg (N : ℝ)) ℓ0)]

variable {m M : ℕ} [Grand.HasField m] [IsPrincipalIdealRing (𝓞 (Grand.Fld m))] [NeZero M] [NeZero m] {pr : P → Graph.Pair m} {F : Tests.Global.Lattices m M → ℝ} {σ : ℝ} {B : P → ℝ}
  {ξ : Tests.Poly P} {π : P → P₀} {V z : P₀ → ℝ} {Q : ℕ → P₀ → ℝ} {𝒞 : Cone P} (T : Factor X X₀ pr F σ π V z Q 𝒞) (Φ : Generic.PullbackFormula B pr F σ) (vars : ∀ u ∈ ξ.vars, u ∈ Deg A)
include T vars

omit vars in
theorem Factor.sees {y : Deg H} (large : ∃ δ > (0 : ℝ), δ • majorant ≤ H.1) (ey : y.1 = z ∘ π) : (IsConvex y.1 ∧ 0 ≤ y.1) ∧ ∀ Y : X.Over, Generic.SeesOnly Y y (sharp pr) := by
  have unit : IsConvex y.1 ∧ 0 ≤ y.1 := ey ▸ ⟨T.hom.isPull.convex T.nef.2.2, fun _ => T.nonneg _⟩
  obtain ⟨⟨δ, δ0, large⟩, d, rfl⟩ := And.intro large (Nat.exists_eq_succ_of_ne_zero (NeZero.ne d))
  exact ⟨unit, fun Y => T.fading.seesOnly Y δ0 large ey.ge unit.2 unit.1⟩

theorem Factor.eventually_finite : ∀ᶠ H in polars P, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ ⦃y W : Deg H⦄, y.1 = z ∘ π → W.1 = B → ∀ Y : X.Over, ∃ t L, IsFinite Y L Φ ξ y W t := by
  obtain ⟨H₀, c₀, L, bounded⟩ := Φ.exists_bounded d
  filter_upwards [bounded, eventually_deg c₀, eventually_deg A.2, Φ.within.comap Deg] with H bounded m₀ mA within large y W ey eW Y
  obtain ⟨unit, sees⟩ := T.sees large ey
  obtain ⟨⟨r, one, dom⟩, β, test⟩ := And.intro ((eventually_ge_atTop 1).and ((IsAmple.polar (A := Y.all.rich H)).eventually ⟨_, m₀⟩)).exists (Generic.exists_isTest Y H ξ)
  obtain ⟨t, sums, bounded, natural⟩ := bounded Y eW unit.1 unit.2 (sees _) one dom.2 test
  exact ⟨t, _, within, MvPolynomial.mem_supported.2 fun u m => Fibres.deg_le mA (vars u m), unit, eW, sums, bounded, natural⟩

omit vars in
theorem Factor.eventually_hasScaleTestAfterTwist : ∀ᶠ H in polars P, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ ⦃y W : Deg H⦄ ⦃t L⦄, y.1 = z ∘ π → IsFinite X.self L Φ ξ y W t →
    ∀ ⦃Y : X.Over⦄ ⦃D : Generic.Scale ℕ (Y.all.rich H)⦄ ⦃h Ψ β N l o⦄, D.IsOn y W h Ψ β N → (∃ δ > (0 : ℝ), δ • H.1 ≤ h.1) → 0 ≤ Ψ.1 →
      Twists D y o Φ.1 ξ l → IsTestCompatible D y W o t (sharp pr) (fun i => β * (i + 1)) l := by
  filter_upwards [eventually_root X Φ T.units (ξ := ξ)] with H root large y W t L ey k
  have sees := (T.sees large ey).2; have eW := k.supportCondition
  obtain ⟨δ, δ0, large⟩ := large
  refine fun Y D h Ψ β N l o on ⟨c, c0, lower⟩ pos sums => ⟨on.filter ▸ Nat.hyperfilter_le_atTop, on.kind, sees Y, ey ▸ T.fading, fun i => ⟨c * δ, by positivity, ?_⟩, fun {i R _ _ _ E} g has => ?_⟩
  · grw [mul_smul, large, lower, on.degree]; exact le_add_of_nonneg_right (nsmul_nonneg pos _)
  have am := D.ample i; have back := has_twist am (has_twist am has g) (o - g)
  obtain ⟨u, sums, eq⟩ := sums R
  rw [k.swap (𝒵 := {(β * (i + 1)) • W}) _ am (by rw [Link.Wide.kindOf, Set.image_singleton, Set.image_singleton]; exact has_twist am has g) rfl, root k (sees Y) sums am back, ← eq]
  exact Link.Wide.sums_iso sums (Generic.isAway_of am back) (eW ▸ Generic.liesOn_of back (eW ▸ Φ.eff.2)) (Tests.Mods.twAdd E (add_sub_cancel g o))

omit T vars in
variable (d) in
set_option maxHeartbeats 1600000 in
theorem exists_meter : ∀ᶠ K : ℕ in atTop, ∀ {X : Summit.Model P d} {pr : P → Graph.Pair m} {F : Tests.Global.Lattices m M → ℝ} {σ π V z Q 𝒞 B ξ A} (_ : Factor X X₀ pr F σ π V z Q 𝒞)
    (Φ : Generic.PullbackFormula B pr F σ), (∃ c : ℝ, ∀ p ∈ sharp pr, B p ≤ c * (V (π p))⁺) → (∀ u ∈ MvPolynomial.vars ξ, u ∈ Deg A) → ∀ b > (0 : ℝ), ∀ k ≥ (0 : ℝ),
    ∀ {good}, HasWalls 𝒞 B good → ∃ a > 0,
    ∀ᶠ j in atTop, ∃ R, IsConvex (P := P₀) R ∧ ∃ L : ℝ → ℝ → ℝ, ∀ ⦃ξ' A'⦄, Stretches ξ A ξ' A' → ∀ᶠ H in polars P, X.IsBig H.1 → (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) →
    ∀ ⦃y W : Deg H⦄, y.1 = z ∘ π → W.1 = B → ∀ ⦃t L'⦄, IsFinite X.self L' Φ ξ' y W t → ∀ ⦃h⦄, IsAmple (X.self.all.rich H) h →
      (∃ δ > (0 : ℝ), δ • H.1 ≤ h.1) → IsConvex (h.1 - b • Q j ∘ π) → IsConvex (h.1 - (2 : ℝ) • A'.1) → ∀ ρ > (0 : ℝ), IsConvex (h.1 - ρ • R ∘ π) →
      ∀ L₀ > 0, IsRound X.self y W t h L₀ → ∀ ε > 0, ∃ Z : Deg H, (IsConvex Z.1 ∧ good H Z) ∧
      ∀ ⦃Y : X.Over⦄ ⦃D : Generic.Scale ℕ (Y.all.rich H)⦄ ⦃Ψ β N l o⦄, D.IsOn y W h Ψ β N → 0 < β → 0 < N → 0 ≤ Ψ.1 → IsConvex (Ψ - Z).1 → Dom (X.self.all.rich H) (k • h) o →
        Twists D y o Φ.1 ξ' l → ∀ x ∈ Set.Icc 0 a,
        ∀ {B : Prime.Ground} {f} {c : B.Cell tripleUltrafilter} [∀ m, Algebra ℚ (Op (c.Λ m).L)] (O : CellChoice (Y := Y) f c), (∀ i, ∃ T : ShiftRepresentation (O.𝕋 i).base.flat, Nonempty (StrongRankDescent.Wheel T)) →
          Nonempty (O.StrongRankData K D (18 * K ^ 2 + 1) (x * l) (L ρ L₀) ε Ψ) := by
  obtain ⟨_, metered⟩ := exists_eventuallyHasRankFunctions d
  filter_upwards [metered, (eventually_ge_atTop (Generic.reach d)).and (eventually_ge_atTop (Generic.reach (d + 1))), eventually_gt_atTop 0]
    with K ⟨C, C0, metered⟩ wide K0 X pr F σ π V z Q 𝒞 B ξ A T Φ inside vars b b0 k k0 good late
  obtain ⟨a, a0, line⟩ := T.exists_line Φ inside vars wide (Rays.delay d) (add_nonneg k0 (2 * d + 3).cast_nonneg) b0 late
  refine ⟨(3 * K * a)⁻¹, by positivity, line.mono fun j line => ?_⟩
  obtain ⟨R, cR, l₁, line⟩ := line
  refine ⟨R, cR, fun ρ L₀ => 9 * K ^ 2 + 7 * ((|a⁻¹ * (L₀ * cost d (k + (2 * d + 3 : ℕ)))| + |a⁻¹ * l₁ ρ|) * C), fun ξ' A' like => ?_⟩
  filter_upwards [line 0 like, T.eventually_hasScaleTestAfterTwist Φ (ξ := ξ')] with H line tested big large y W ey eW t L finite h am lower poly extra r r0 long L₀ L0 round ε ε0
  replace tested := tested large ey finite
  replace line := line big large finite ey am lower poly extra r r0 long L₀ L0 round
  obtain ⟨δ, δ0, one, tiny⟩ := ((eventually_le_nhds one_pos).and (eventually_mul_le (1 + (|a⁻¹ * (L₀ * cost d (k + (2 * d + 3 : ℕ)))| + |a⁻¹ * l₁ r|) * C) ε0)).exists_gt
  obtain ⟨Z, ⟨mem, fine⟩, line⟩ := line δ ⟨δ0, one⟩
  refine ⟨Z, ⟨mem, fine⟩, fun Y D Ψ β N l o on β0 N0 pos above twist sums x ⟨x0, less⟩ _ f c _ O wheels => ?_⟩
  obtain ⟨Λ, walls⟩ := line (n := fun i => β * (i + 1)) (h := D.h) (fun _ => Nat.le_mul_of_pos_left _ β0) fun i => by
    rw [on.degree]
    exact ⟨le_add_of_nonneg_right (nsmul_nonneg pos _), (((above.const_mul N.cast_nonneg).add (mem.const_mul (sub_nonneg.2 (Nat.one_le_cast.2 N0)))).const_mul
      (β * (i + 1)).cast_nonneg).congr fun _ => by simp; ring⟩
  obtain ⟨ρ, deep⟩ := Λ.rig₀ (g := fun i => o - (2 * d + 3) • D.h i) fun i => by
    have more := (above.add mem).const_mul (c := k * (N * (β * (i + 1)))) (by positivity); have nef : IsConvex (D.h i).1 := (D.ample i).nef
    rw [on.degree] at nef ⊢
    exact ⟨(more.add twist.1).congr fun _ => by simp; ring, ((more.add twist.2).add (nef.const_mul (c := 2 * (2 * d + 3)) (by positivity))).congr fun _ => by simp; ring⟩
  have := Fact.mk big; have := Fact.mk Λ.w.above.big
  rw [show x * l = 3 * K * x * l / (3 * K) by field_simp]
  replace less : |3 * K * x| ≤ a⁻¹ := by grw [abs_of_nonneg (by positivity), less]; exact le_of_eq (by field_simp)
  exact (metered Λ (by simp only [abs_mul (3 * K * x), abs_mul a⁻¹]; grw [less, ← le_abs_self a⁻¹]) ρ deep a0.le (by grw [less, inv_mul_cancel₀ a0.ne'])
    ⟨δ0.le, one⟩ tiny (fun _ => le_rfl) (tested on lower pos sums) rfl
    (fun u m => (walls u m).mono above) Λ.linePolarisation (fun _ => rfl) O fun i => (wheels i).choose_spec.some).nonempty

end FormsAsCovers.Summit.Prime.Strong
