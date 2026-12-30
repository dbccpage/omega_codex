import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.AsymptoticTermLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.Growth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.ScoresFromLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.AbstractValues

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term.Stand
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Model Model.Over
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (Sites ClosureSquareData Decides)
open FormsAsCovers.Summit.Prime.Ends (Ready StepScaleParameters corner generic)
open UltraPower (diag)
open Closed
open Products.Generic (relations)
open Products.Lat (grid)
open FormsAsCovers.Close (flow)

open Interior (Sited View Face value)
open Transport (Dom IsAmple)

local notation "Cv" => Grand.Limit.IsConvex

attribute [local instance] Settled.field

variable (d n₀ : ℕ) [NeZero d] [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)]

theorem eventually_small (x : ℝ) {y : ℝ} (pos : 0 < y) : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ x * r ≤ y :=
  eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((tendsto_id.const_mul x).eventually_le_const ((mul_zero x).trans_lt pos)))

open Prime.Lift in
set_option maxHeartbeats 2400000 in
theorem exists_eventual_term_values (level N₀ L₁ : ℕ) [NeZero level] : ∃ depth : ℕ, ∀ K₀ ≥ Summit.Generic.reach d, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Rays.lag d + (d + 2) ∣ N →
    ∃ M W₀ : ℕ, ∀ m₀ ≥ (0 : ℝ), ∀ α > (0 : ℝ), ∃ t₀ T₁ : ℕ, ∃ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ (L₂ B₃ : ℝ) {L₀ r₁ worst least k G : ℝ}, 0 < L₀ → 0 ≤ r₁ → 1 ≤ worst → 0 < least → 0 < k → 1 ≤ G →
    ∀ᶠ μ₁ : ℝ in 𝓝[>] 0, ∀ T > (0 : ℝ), ∀ᶠ μ₂ : ℝ in 𝓝[>] 0, ∃ e > (0 : ℝ), ∀ {P : Type} [Limit.Divisors P] {supportCondition φ ψ σ σ'} {pr pr' : P → FormsAsCovers.Graph.Pair n₀}
    (Φ₁ : Summit.Generic.PullbackFormula (N := level) supportCondition pr φ σ) (Φ₂ : Summit.Generic.PullbackFormula (N := level) supportCondition pr' ψ σ'), ∀ᶠ H in Fibres.polars P,
    ∀ {ι P₀ : Type} {X : Model P d} {F : Products.Lat.Frame ι X H} {E : Stage F} {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {𝔽 : GaussianFoundations.Flow} {𝓦 : Integers.Cover (thetaCode 𝕃) 𝔽}
    {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)} [FormsAsCovers.Graph.Meets 1 P₀] {𝕎 : Counted P₀} {A : 𝕎.Atlas} {pull} {towerLevels : ℕ → LieCover Λ} {i₀ : Op (Far.Const 𝕃) →ₒ X.k} {κ₀} {𝕊 : Settled i₀ κ₀ E}
    {𝒮 : Stand A pull towerLevels 𝕊} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} (x : Query.Task place) {I D₁ D₂ z₁ z₂ β} (Z : Sited I 𝒮.π D₁ D₂ z₁ z₂ β x.toSpot) {a : ℕ},
    Z.place = place x.toSpot → I.N = N₀ ∧ I.k = Rays.lag d + (d + 2) ∧ I.μ₁ = μ₁ ∧ I.μ₂ = μ₂ → M ≤ I.M ∧ t₀ ≤ I.T ∧ K₀ + 2 * d + 2 ≤ a → (∀ θ ∈ [I.θ₁, I.θ₂], 0 ≤ θ ∧ T₁ * a * θ ≤ 1) →
    I.o = (Summit.Far.Lift.numbers d).o ∧ d + I.o ≤ I.M → 𝒮.π.k = k ∧ 2 * 𝒮.π.Λ ≤ m₀ → ∀ᶠ n in F.𝒰, ∀ {w : Weight Λ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart}
      [i₁ : Algebra ℚ (Op (𝒮.home.tame w.zone count apart).L)] [i₂ : ∀ (c : (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {l}
      (t : 𝒮.TestedTerm w count apart x l) (fixed : 𝒮.Fixed w) (pos : 0 ≤ 𝒮.C) {aim : t.T.bed.AdaptedRay N} {row deep W₁ C₁ l₁ ε₁} {o : Deg H} (ours : aim.PieceTestData t.T.V.poles row W₁ K₀ C₁ l₁ ε₁ G t.loose.t)
      {C} (fits : t.Φ.Fits F w.zone count apart t.inf C t.n t.steps ((x.job 𝒮.late).β t.n) (x.job 𝒮.late).L.f) {z : Deg H} {ξ L₃ t₁ t₂ τ j} {B₂ q s E' η η₁ A₁ A₂ A₃ D B : ℝ} {ω : Terms P}
      {twisted : Option (Fin 2) → Summit.Generic.Test (X.self.all.axes H) → Deg H → Prop} {v : Bool → _ → ℝ} {u g₁ g₂ g₃ : _ → ℝ},
      letI Λ := Z.f.layout; letI long := I.k • value t.n Λ.v + value t.n Λ.e; letI lead := I.k + (d + 1); letI b₁ := -(I.A • I.k • value t.n Λ.v) + lead • value t.n Λ.e
      letI b₂ := Interior.boxRowCount X I.N • value t.n Λ.g - F.deg (Z.B.corner (Z.f.b + Interior.boxRowCount X I.N * (Z.f.y + Z.f.y))) t.n; letI c := Sited.turnCostConst d (lead + Interior.boxRowCount X I.N)
      t.n = n ∧ row = I.A * 2 ^ 𝒮.π.Δ.i + Z.f.s ∧ depth = deep ∧ o = (I.A * 2 ^ 𝒮.π.Δ.i) • (F.deg (tick .one 𝒮.π.q 1) t.n + Z.place.e t.n) →
      t.T.IsLow x.g t.steps deep aim.Θ.z z aim.Θ.W aim.Θ.Φ aim.Θ.β → IsAmple (X.self.all.rich H) (value t.n Λ.g) → (∀ j : ℕ, value t.n Λ.g + j • aim.Θ.Φ ≠ 0) →
      (Cv z.1 ∧ Cv (aim.Θ.Φ - z).1 ∧ Cv (z - aim.Θ.W).1) ∧ aim.Θ.z ≤ z ∧ Cv (aim.Θ.Φ - aim.Θ.z).1 →
      ours.IsLargeOrder Φ₁ ξ (-o) (𝒮.π.k * G / q) ω → (ω.L₀ = L₀ ∧ ω.γ = γ ∧ ω.L = L₂) ∧ (Z.B.k • z₁ t.n).1 ∈ ω.𝓦 ∧ ω.a ≤ a →
      0 ≤ (value t.n Λ.e).1 ∧ Cv ((value t.n Λ.e).1 - ω.D) → Dom (X.self.all.rich H) (r₁ • long) b₁ → Cv (z₁ t.n).1 ∧ 0 ≤ z₁ t.n →
      (∃ v : Deg H, 0 ≤ v ∧ X.Negligible aim.Θ.Φ v ∧ Cv (z₁ t.n - v).1 ∧ Cv (F.deg (grid I.u₁ 1 0 0) t.n - (z₁ t.n - v)).1) → Strong.IsFinite X.self L₃ Φ₁ ξ aim.Θ.z aim.Θ.W t₁ →
      HasFull X aim.Θ.z aim.Θ.W long t₁ L₀ → TestTriple X Φ₁ Φ₂ aim.Θ.z aim.Θ.W long (value t.n Λ.g) (shifted t₁ b₁) t₂ τ (L₀ * Transport.cost d r₁) B₂ B₃ →
      twisted (some 1) (shifted t₁ b₁) b₁ ∧ twisted (some 0) t₂ b₂ ∧ twisted none τ (b₂ + b₁) → W₀ ≤ W₁ ∧ Summit.Generic.reach d + lead + Interior.boxRowCount X I.N + d + I.o ≤ L₁ →
      least ≤ q ∧ |s| ≤ 1 ∧ Summit.Far.Lift.huge d * (Summit.Far.Lift.huge d * (2 * (d + 1)) / least) * B₂ * |s| ≤ 1 → η₁ ≤ μ₁ ∧ η ≤ μ₂ ∧ η ≤ μ₁ →
      (∀ y ∈ [E', B₂ * (Summit.Generic.Scale.slack d + 1), E' * (L₀ * Transport.cost d r₁ * c + A₁), E' * (B₂ * c + A₂), E' * (B₃ * c + A₃)], y ≤ worst) →
      (∀ N, letI a := t.T.m' * w.gapAt 𝒮.home.hosts towerLevels D j N; g₂ N ≤ e + q * a ∧ g₁ N ≤ e + q * a ∧ g₃ N ≤ e + q ^ 2 * a) → ((1 + 4 * (d + 1)) / 𝒮.π.k + (weightNorm d + 1)) * D ≤ B →
      (∀ (cell : (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter) (eq : (x.job 𝒮.late).g = x.g + Z.B.corner Z.f.b ∧ Z.B.corner Z.f.b .slow = 0) (late am), cell.IsPower →
        letI V : View x.own t.n := t.T.view (s := 𝒮.𝒬.s) (t := 𝒮.𝒬.t) fits eq late x.r rfl t.steps am
        letI : Algebra ℚ (Op V.A.L) := i₁; letI : ∀ (c : V.B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L) := i₂
        Z.HasDensityValues V aim.Θ cell twisted lead E' η η₁ t.T.m' A₁ A₂ A₃ (fun k => q * t.T.m' * (t.side j k cell.slow / x.m)) (fun i => q * t.T.m' * (v i cell.slow / x.m))
          (q ^ 2 * t.T.m' * (u cell.slow / x.m)) (g₁ cell.slow) (g₂ cell.slow) (g₃ cell.slow)) →
      t.LiftGrowthAndTest fixed pos j (fun k => ((Summit.Far.Lift.numbers d).z k).re / (Summit.Far.Lift.huge d * (2 * (d + 1)))) s (fun N => v true N - 𝒮.𝒬.M.l * v false N) u
        (T + 𝒮.gap w B j ·) (α / 256 + 𝒮.gap w B j ·) := by
  obtain ⟨depth, K, o, T', q', J, L, long, lifts⟩ := exists_lifts d n₀ level N₀ L₁ 0
  refine ⟨depth, fun K₀ big => (lifts K₀ big).mono fun N lifts _ dvd => ?_⟩
  obtain ⟨M, W₀, R, G₀, c, -, lifts⟩ := lifts dvd
  refine ⟨M, W₀, fun m₀ m0 α α0 => ?_⟩
  obtain ⟨t₀, T₁, lifts⟩ := lifts m₀ m0 (α / 4096) (by positivity)
  obtain ⟨γ, mem, -, rim⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) (eventually_small (G₀ * (10 * m₀)) (y := α / 1024) (by positivity))).exists
  refine ⟨t₀, T₁, γ, mem, fun L₂ B₃ L₀ r₁ worst least k G L0 r0 one l0 k0 G1 => ?_⟩
  have huge := one_le_huge (d := d)
  obtain ⟨a₂, a0, second⟩ := (eventually_small (k * (weightNorm d / least + 1 / least ^ 2)) (y := α / 512) (by positivity)).exists
  obtain ⟨ρ, ⟨ρ0, early⟩, lifts⟩ := ((eventually_small worst (half_pos a0)).and
    (lifts γ ⟨mem.1.le, mem.2⟩ L₂ L₀ L0 r₁ r0 (k * G / least) B₃ (Summit.Far.Lift.huge d * (2 * (d + 1)) / least))).exists
  obtain ⟨δ, lifts⟩ := lifts.exists
  refine lifts.mp ((eventually_small (worst * m₀) ρ0).mono fun μ₁ fine lifts T T0 => ?_)
  obtain ⟨a₁, a1, first⟩ := (eventually_small (weightNorm d + (1 + 4 * (d + 1)) * (1 + 2 / least)) T0).exists
  obtain ⟨ρ₂, ρ1, later⟩ := (eventually_small worst (half_pos a1)).exists
  obtain ⟨δ₂, lifts⟩ := (lifts ρ₂ ρ1).exists
  refine lifts.mp (((eventually_small (worst * m₀) ρ1).and (eventually_small ((4 + 3 * (3 * (d + 1))) * m₀) a1)).mono fun μ₂ finer lifts =>
    ⟨min (a₁ / 2) (a₂ / 2), by positivity, fun {P _ _ _ _ _ _ _ _} Φ₁ Φ₂ => (lifts Φ₁ Φ₂).mono ?_⟩)
  intro H lifts ι P₀ X F E 𝕃 _ _ 𝔽 𝓦 Λ _ 𝕎 A pull towerLevels i₀ κ₀ 𝕊 𝒮 place x I D₁ D₂ z₁ z₂ β Z a same nums large thin row plan
  have slope := 𝒮.late.slope
  have growth (k : Fin (d + 1)) := Z.growth k ((Nat.add_le_add_right k.is_le _).trans row.2) (slope.1.trans' (by positivity))
  rw [same] at growth
  refine (lifts x Z same nums large thin).mp ((eventually_all.2 fun k => growth k (x.neutral k) 𝒮.late.pos.2).mono ?_)
  rintro _ growth lifts w rows shared count apart i₁ i₂ l t fixed pos aim _ _ W₁ C₁ l₁ ε₁ _ ours C fits z ξ L₃ t₁ t₂ τ j B₂ q s E' η η₁ A₁ A₂ A₃ D B ω twisted v u g₁ g₂ g₃ ⟨rfl, rfl, rfl, rfl⟩
    low am ne wall gauged terms round dom plus spare finite full sixPartsOrZero turned room ⟨above, sign, bound⟩ errors all gaps wide worths υ _ 𝒰 π map cell
  have q0 := l0.trans_le above; have m1 := t.mass_mem.1.1; have mass := t.mass_mem.1.2.trans plan.2; have μ0 := fine.1; have μ1 := finer.1.1; have B0 := sixPartsOrZero.second.1
  have ticks := Z.f.ticks t.n
  rw [show Interior.term t.n (I.k • Z.f.ν) = Z.place.e t.n from congrFun Z.same.2.1.symm t.n] at ticks
  rw [mul_smul, ticks.1] at gauged
  rw [show Rays.lag d + (2 * d + 3) = I.k + (d + 1) by rw [nums.2.1]; ring] at lifts
  obtain ⟨eq, lifts⟩ := lifts t fixed pos ours rfl low (cell.along π map) am ne wall.1 wall.2 gauged terms ⟨by positivity, by rw [plan.1]; exact ⟨by positivity, by gcongr⟩, room.1, mass⟩
    round dom plus spare finite full sixPartsOrZero
  obtain ⟨late, am, faces, S, depths, inner, sizes, holds, lifts⟩ := lifts fits
  simp only [List.forall_mem_cons] at all
  have weight (μ : ℝ) : μ * x.m * (t.T.m' / x.m) = μ * t.T.m' := by have := x.pos; field_simp
  have small {η μ μ' ρ : ℝ} (e : μ' = μ) (le : η ≤ μ) (k : 0 < μ ∧ worst * m₀ * μ ≤ ρ) : E' * (max η μ' * t.T.m') ≤ ρ := by
    have := k.1; grw [e, max_eq_right le, all.1, mass]; linarith only [k.2]
  have size : |s * Summit.Far.Lift.huge d * (2 * (d + 1)) / q| ≤ Summit.Far.Lift.huge d * (2 * (d + 1)) / least * |s| := by
    rw [mul_assoc, mul_div_assoc, abs_mul, abs_of_pos (a := _ / q) (by positivity), mul_comm]; gcongr
  have half {x ρ a g e y : ℝ} (p : x ≤ worst) (ρ0 : 0 < ρ) (q : worst * ρ ≤ a / 2) (k : g ≤ e + y) (l : e ≤ a / 2) : x * ρ + g ≤ a + y := by grw [p, q, k, l]; linarith only
  refine t.scores_of_lift fixed pos j (cut := (cond · 0 d + 1)) (δ₁ := a₁) (δ₂ := a₂) (h := weightNorm d) (ρ := ρ₂) (b := B₂ * ((Summit.Generic.Scale.slack d + 1) * ρ₂)) (c := G₀ * (γ * (10 * m₀)))
    (α := 3 * (α / 4096)) (v := v) (u := u) (R := fun b => letI a := b.toNat • value t.n (Interior.flat (grid (I.q₀ * (I.k * I.T)) (I.q₀ * (I.k * I.T)) 0 0, Z.f.layout.top)); Interior.rank t.T.V.inner a a)
    (J := fun k b => letI a := (k + (Summit.Far.Lift.numbers d).o) • value t.n Z.f.layout.g +
      b.toNat • value t.n (Interior.flat (grid (I.q₀ * (I.k * I.T)) (I.q₀ * (I.k * I.T)) 0 0, Z.f.layout.top)) + S.corner; Interior.rank (S.R false) a a)
    ⟨huge, le_rfl, l0, above, one_pos.trans_le G1, sign, a0.le⟩ rfl (fun _ => rfl) ?_ (fun k => ?_)
    ⟨by nlinarith only [later, one, ρ1, a1], by grw [← mul_assoc, all.2.1, later]; linarith only [a1]⟩
    (fun N => ⟨half all.2.2.2.1 ρ1 later (gaps N).1 (min_le_left ..), half all.2.2.1 ρ0 early (gaps N).2.1 (min_le_right ..), half all.2.2.2.2.1 ρ0 early (gaps N).2.2 (min_le_right ..)⟩)
    ⟨(mul_comm ..).trans_le first, ?_⟩ wide (fun {_ _ _ π} map cell _ power => ?_) map cell
  · rw [← ticks.2.2, same]; simp only [Bool.toNat_true, Bool.toNat_false, smul_smul, zero_mul, one_mul]; exact t.T.V.excess_top _
  · have := 𝒮.late.slope.1.trans' (show (0 : ℝ) ≤ _ by positivity)
    rw [inner.1, inner.2, ← row.1]
    exact (growth k (t.T.view (s := 𝒮.𝒬.s) (t := 𝒮.𝒬.t) fits eq late x.r rfl t.steps am) (faces false)).trans <|
      (congrArg _ (weight _)).trans_le (by grw [nums.2.2.2, slope.2, mass]; linarith only [finer.2.2])
  · grw [plan.1, show G₀ * (γ * (10 * m₀)) ≤ α / 1024 by linarith only [rim], div_le_self (by positivity) G1]; linarith only [second, α0]
  rw [show ((cond true 0 d + 1 : ℕ) + 4 * (cond false 0 d + 1 : ℕ) : ℝ) = 4 * d + 5 by simp; ring]
  have masses : c * (I.μ₁ * x.m * (t.T.m' / x.m)) ≤ δ ∧ c * (I.μ₂ * x.m * (t.T.m' / x.m)) ≤ δ₂ := by rw [weight, weight, nums.2.2.1, nums.2.2.2]; exact sizes
  replace worths := worths (cell.along π map) eq late am power
  rw [show (cell.along π map).slow = cell.slow from rfl] at worths
  replace worths (Θ : Strong.Ray X.self H N) (axes) := worths (𝕀 := ⟨o, T', q', K, δ⟩) (Θ' := Θ) (S := S) (J := faces) (γ := δ₂) holds inner depths axes masses row.1 (room.2.trans long) turned
    ⟨sixPartsOrZero.first, sixPartsOrZero.second, sixPartsOrZero.double⟩ ⟨small nums.2.2.1 errors.1 fine, small nums.2.2.2 errors.2.1 finer.1, small nums.2.2.1 errors.2.2 fine⟩
  replace lifts := lifts map cell (ε := s * Summit.Far.Lift.huge d * (2 * (d + 1)) / q) (((𝒮.home.hosts.banded w.zone).splits count apart).at (f := Prod.fst ∘ π)
    ((tendsto_stage.mono_right Nat.hyperfilter_le_atTop).comp (congrArg Ultrafilter.toFilter map).le)) (by grw [size]; linarith only [bound])
    (size.trans (mul_le_of_le_one_right (by positivity) sign)) worths
  have turn (a y : ℝ) : a * t.T.m' * (y / x.m) = a * (t.T.m' / x.m) * y := by ring
  simp only [Setting.length, turn] at lifts
  exact lifts

end FormsAsCovers.Summit.Prime.Term.Stand
