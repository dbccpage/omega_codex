import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FrameRules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.Majorant
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.TorsionBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.Rescaling
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.LayerSizeLowerBoundSignal

namespace FormsAsCovers.Summit.Main
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Close Filter Topology Fibres Choices

variable (G : Given)

variable {G} in
theorem Choices.Frame.bounds {C : Choices G} {Q H} (F : C.Frame Q H) {p k A t Θ v} {q a b : ℕ} (has : F.Has p)
    (h : Fibres.Padding.Bears p k H Θ v (C.slow ∘ C.place 0) ((q : ℚ)⁻¹ : ℚ) ((2 * q : ℚ)⁻¹ : ℚ) A t)
    (le : ∀ n, Grand.Limit.IsConvex ((a : ℝ) • (F.frame.one.deg n).1 + (b : ℝ) • (F.frame.two.deg n).1 - (Θ + F.N n • v))) :
    F.frame.Bounds (Products.Lat.grid q a b 1) (F.scaled k t) (4 * |A|) := let ⟨_, pos, e⟩ := F.early
  suffices h : F.frame.Bounds (Products.Lat.grid q a b 1) (fun n => (Real.exp (F.L n / 9) * F.N n ^ (k + 1)) • t (F.L n) H) |A| from by
    have := legUnit_pos
    refine (congrArg (F.frame.Bounds _ · _) (funext fun n => (smul_smul ..).trans (congrArg (· • t (F.L n) H) ?_))).mp
      (h.smul (c := fun n => legUnit * ⌈Real.exp (F.L n / 9)⌉₊ / Real.exp (F.L n / 9)) four_pos fun n => ?_)
    · field_simp
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul legUnit_mem.2 (Nat.ceil_le_two_mul (le_trans (by norm_num) (Real.one_le_exp (by positivity)))) (Nat.cast_nonneg _) zero_le_two).trans_eq (by ring)
  (h.more has).bounds (by simp [Products.Lat.grid]) pos F.lim <| .of_forall fun n =>
    ⟨((((le n).add ((F.frame.one.isConvex n).const_mul a.cast_nonneg)).const_mul (c := (2 * q : ℝ)⁻¹) (by positivity)).add (((F.frame.slow.isConvex n).const_mul
      (sub_nonneg.2 (div_le_one_of_le₀ ((Nat.le_ceil (Real.exp (F.L n / 9))).trans (le_legUnit (Nat.cast_nonneg _))) (mul_nonneg legUnit_pos.le (Nat.cast_nonneg _))))).const_mul (c := (q : ℝ)⁻¹) (by positivity))).congr fun _ => by
    simp [Products.Lat.Frame.deg, Products.Lat.Frame.dir, Products.Lat.grid, F.slow,
      show (Finset.univ : Finset Products.Lat.Dir) = {.one, .two, .fast, .slow, .round, .rest} from rfl]; field_simp [legUnit_pos.ne']; ring,
    Grand.Limit.IsConvex.zero.congr (by simp [F.rest, e])⟩

variable {G} in
theorem Choices.Frame.Has.split {C : Choices G} {Q H} {F : C.Frame Q H} {p q} (h : F.Has (p + q)) : F.Has p ∧ F.Has q := by
  have key {a b c : C.Top → ℝ} (h : IsConvex (a - (b + c))) (x : IsConvex b) (y : IsConvex c) : IsConvex (a - b) ∧ IsConvex (a - c) :=
    ⟨(h.add y).congr fun _ => by dsimp; ring, (h.add x).congr fun _ => by dsimp; ring⟩
  have x L := key (h L).1 (p.isConvex L).1 (q.isConvex L).1
  have y L := key (h L).2 (p.isConvex L).2 (q.isConvex L).2
  exact ⟨fun L => ⟨(x L).1, (y L).1⟩, fun L => ⟨(x L).2, (y L).2⟩⟩

theorem exceeds_larger {P : Type} [Divisors P] {d} {X : Summit.Model P d} {Z A U Q Q'} {c : ℝ} (h : Polytope.Exceeds X Z A U Q) (one : 1 ≤ c) (e : c • Q = Q') :
    Polytope.Exceeds X Z A U Q' :=
  h.imp fun _ => .imp fun _ => .imp_right fun k i => { k i with inside := ((k i).inside.add (h.convex.const_mul (sub_nonneg.2 one))).congr fun _ => by simp [← e]; ring }

theorem exceeds_add {P : Type} [Divisors P] {d} {X : Summit.Model P d} {Z A U Q R} (h : Polytope.Exceeds X Z A U Q) (c : IsConvex R) : Polytope.Exceeds X Z A U (Q + R) :=
  h.imp fun _ => .imp fun _ => .imp_right fun k i => { k i with inside := ((k i).inside.add c).congr fun _ => by simp; ring }

theorem cost_eventually_choices_le_kappa (d : ℕ) [NeZero d] : ∀ᶠ C : Choices G in choices G, Exact.modelConstantsCost d ≤ C.κ :=
  eventually_choices.2 fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ => .of_forall fun _ => .of_forall fun _ =>
    (eventually_ge_atTop _).mono fun _ l _ _ => .of_forall fun _ => .of_forall fun _ _ _ => l

variable {G} in
open Fibres in
theorem Choices.FilterPositions.exists_flight {C : Choices G} (A : C.FilterPositions) {P : Type} [Grand.Limit.Divisors P] {d} [NeZero d] {X : Summit.Model P d} (w : FactorWithLines C.pr C.total X) {ρ U Θ 𝓛}
    (lift : Lifting X C.top ρ) (costs : Exact.modelConstantsCost d ≤ C.κ ∧ Exact.modelConstantsCost C.dim ≤ C.κ) (deep : w.IsDeep C.bandData) (cU : Grand.Limit.IsConvex U)
    (exceeds : Polytope.Exceeds X ((fun p => C.fast (w.σ p)) + ∑ j, w.s j) Grand.Limit.majorant U Θ) (le : ((fun p => C.fast (w.σ p)) + ∑ j, w.s j) ∘ ρ ≤ C.pencils)
    (slow : w.s w.i ∘ ρ = C.slow ∘ C.place 0) : letI t := FactorWithLines.basic C.bandData A.weights A.y₀ A.y₁ fun s D => (w.plan ρ C.bandData).test C.dim s (D ∘ w.σ ∘ ρ)
    t none ∈ 𝓛 → (∀ i, ∀ x ∈ thetas (C.tower.towerLevels.X i).toGraphs, ∀ᶠ ε in nhdsWithin 0 (.Ioi 0), t (some (x.2, ε)) ∈ 𝓛) →
    ∃ F : Flight C.dim C.N G.φ C.recurrence (C.tower.towerLevels.pull (lift.factors w.factors).pulls (lift.unit _ <| w.lifting.unit · ·)) (w.plan ρ C.bandData) (|A.y₁| + 1) 𝓛,
      F.test (w.plainProfile C.bandData A.y₁) = t none ∧ ∃ p : Fibres.Padding C.top C.pencils (C.slow ∘ C.place 0), ∀ᶠ H in polars C.Top, ∀ a b : ℚ, 0 < a → 0 < b →
        ∃ B, ∀ ⦃ψ⦄, C.tower.towerLevels.IsProfile (|A.y₁| + 1) ψ →
          p.Bears (w.l.length + w.spare.length) H (Θ ∘ ρ) ((∑ j ∈ {w.i}ᶜ, w.s j) ∘ ρ) (C.slow ∘ C.place 0) a b B (F.test ψ) := fun x y =>
  (w.exists_flight C.bandData C.tower.towerLevels lift (lift.factors w.factors) costs deep (C.classes.areFar _) cU exceeds
    C.classes.solves C.frob A.recovers A.rational A.near le_rfl x y).imp fun _ h => ⟨h.1, by rw [← slow]; exact h.2 _ le⟩

namespace Choices
variable {G} {C : Choices G} [grids : C.HasGrids] {Q U : C.T.P → ℝ} (A : C.FilterPositions) (a : Fin 2 → signs) {𝓛 : Set (ℕ → PolarisedTester C.Top)}

theorem exceeds_one (h : Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U Q) :
    Polytope.Exceeds C.one ((fun p => C.fast p.1.1) + ∑ j, C.axes₁ j) majorant (U ·.1.1) (Q ·.1.1) := by
  have := (h.line grids.one).line grids.one.line
  rwa [show (C.fast ∘ Prod.fst) ∘ Prod.fst + ∑ j, Total.withLine (Total.withLine ![C.slow]) j = (fun p => C.fast p.1.1) + ∑ j, C.axes₁ j by
    ext; simp [Fin.sum_univ_three, FormsAsCovers.Near.Line.pt]] at this

theorem exceeds_two {U Q} (h : Polytope.Exceeds C.square (C.fast ∘ Twin.π 0 + ∑ j, ![C.slow ∘ Twin.π 0] j) majorant U Q) :
    Polytope.Exceeds C.two ((fun p => C.fast (Twin.π 0 (C.twin p))) + ∑ j, C.axes₂ j) majorant (U <| C.twin ·) (Q <| C.twin ·) := by
  have := (((h.line grids.two).line grids.two.line).line grids.two.line.line).line grids.two.line.line.line
  refine (congrArg (Polytope.Exceeds C.two · _ _ _) ?_).mp this
  ext; simp [Fin.sum_univ_five, FormsAsCovers.Near.Line.pt]

theorem exceeds_mixed {Q : Fin 2 → C.T.P → ℝ} (cU : IsConvex U) (h : ∀ i, Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (Q i)) :
    Polytope.Exceeds C.square (C.fast ∘ Twin.π 0 + ∑ j, ![C.slow ∘ Twin.π 0] j) majorant (U ∘ Twin.π 0 + U ∘ Twin.π 1) (Q 0 ∘ Twin.π 0 + Q 1 ∘ Twin.π 1) := by
  have each (i) : Polytope.Exceeds C.square (C.fast ∘ Twin.π 0 + ∑ j, ![C.slow ∘ Twin.π 0] j) (majorant ∘ Twin.π i) (U ∘ Twin.π i) (Q i ∘ Twin.π i) :=
    (congrArg (Polytope.Exceeds C.square · _ _ _) (funext fun x => by simpa using! congrArg (fun b => b.1.z + b.1.mirror.z) (x.base i 0))).mp
      ((h i).pull (C.atlases.above.over.hom i))
  have c (i) := (C.atlases.above.over.hom i).isPull.convex cU
  rw [show (majorant : Twin C.T.under → ℝ) = majorant ∘ Twin.π 0 + majorant ∘ Twin.π 1 from funext fun x => Fin.sum_univ_two fun i => majorant (Twin.π i x)]
  exact ((each 0).more zero_le_one ((c 1).congr (by simp))).add ((each 1).more zero_le_one ((c 0).congr (by simp)))

def FilterPositions.BoundsProfileTests (p : Fibres.Padding C.top C.pencils (C.slow ∘ C.place 0)) (k : ℕ) (H : (Summit.convex C.Top).Convex) (Θ v : C.Top → ℝ)
    (τ : (flow C.Λ → ℝ) → ℕ → PolarisedTester C.Top) : Prop :=
  ∀ a b : ℚ, 0 < a → 0 < b → ∃ B, ∀ ⦃ψ⦄, C.tower.towerLevels.IsProfile (|A.y₁| + 1) ψ → p.Bears k H Θ v (C.slow ∘ C.place 0) a b B (τ ψ)

theorem FilterPositions.exists_side (i) (costs : Exact.modelConstantsCost (2 * frank G.n - 1 + 1 + 1 + 1) ≤ C.κ ∧ Exact.modelConstantsCost C.dim ≤ C.κ) (deep : (C.oneFactorWithLines (a i)).IsDeep C.bandData) (cU : IsConvex U)
    (h : Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U Q) (plain : A.basic a i none ∈ 𝓛)
    (signed : ∀ j, ∀ x ∈ thetas (C.tower.towerLevels.X j).toGraphs, ∀ᶠ ε in 𝓝[>] 0, A.basic a i (some (x.2, ε)) ∈ 𝓛) :
    ∃ (F : Flight C.dim C.N G.φ C.recurrence (FilterPositions.towerLevels C i) ((C.oneFactorWithLines (a i)).plan (C.side i ∘ C.down) C.bandData) (|A.y₁| + 1) 𝓛) (p : _),
      ∀ᶠ H in polars C.Top, A.BoundsProfileTests p 2 H (Q ∘ C.place i) (C.farPoints i) F.test := by
  have det (x : Twin C.T.under) (i) : (C.pr (Twin.π i x)).det = (C.pr (Twin.π 0 x)).det := congrArg Prod.fst (x.base i 0)
  obtain ⟨F, -, p, b⟩ := A.exists_flight (C.oneFactorWithLines (a i)) (𝓛 := 𝓛) (U := (U ·.1.1)) ((C.lifting_side i).andThen C.lifting_down) costs deep (C.lifting_total.pulls cU) (exceeds_one h)
    (fun q => by
      have z (x : ℝ) := le_max_right x 0
      fin_cases i <;> simp [Fin.sum_univ_three, pencils, Choices.points, Choices.fast, Choices.slow, det _ 1] <;>
        linarith [z q.2, z q.1.2, z q.1.1.2, z q.1.1.1.2, z q.1.1.1.1.2, z q.1.1.1.1.1.2])
    (funext fun q => congrArg (·.mirror.z) (det _ i)) plain signed
  rw [show (∑ j ∈ {(C.oneFactorWithLines (a i)).i}ᶜ, (C.oneFactorWithLines (a i)).s j) ∘ C.side i ∘ C.down = C.farPoints i by
    ext; simp [show ({2}ᶜ : Finset (Fin 3)) = {0, 1} from rfl, farPoints, add_comm]] at b
  exact ⟨F, p, b⟩

theorem FilterPositions.exists_both {U} {Q : Fin 2 → C.T.P → ℝ} (costs : Exact.modelConstantsCost (2 * frank G.n - 1 + (2 * frank G.n - 2) + 1 + 1 + 1 + 1 + 1) ≤ C.κ ∧ Exact.modelConstantsCost C.dim ≤ C.κ) (deep : (C.wings a).IsDeep C.bandData)
    (cU : IsConvex (U <| C.twin ·)) (h : Polytope.Exceeds C.square (C.fast ∘ Twin.π 0 + ∑ j, ![C.slow ∘ Twin.π 0] j) majorant U (Q 0 ∘ Twin.π 0 + Q 1 ∘ Twin.π 1)) :
    ∃ F : Flight C.dim C.N G.φ C.recurrence (FilterPositions.towerLevels C 0) ((C.wings a).plan C.down C.bandData) (|A.y₁| + 1) .univ,
      F.test ((C.wings a).plainProfile C.bandData A.y₁) = FactorWithLines.basic C.bandData A.weights A.y₀ A.y₁ (fun s D => ((C.wings a).plan C.down C.bandData).test C.dim s (D ∘ C.place 0)) none ∧
      ∃ p, ∀ᶠ H in polars C.Top, A.BoundsProfileTests p 4 H (Q 0 ∘ C.place 0 + Q 1 ∘ C.place 1) (C.farPoints 0 + C.farPoints 1) F.test := by
  obtain ⟨F, e, p, b⟩ := A.exists_flight (C.wings a) (𝓛 := .univ) C.lifting_down costs deep cU (exceeds_two h)
    (fun q => by simp [Fin.sum_univ_five, pencils, Choices.points]; linarith [le_max_right q.2 0, le_max_right q.1.2 0]) rfl trivial fun _ _ _ => .of_forall fun _ => trivial
  rw [show (∑ j ∈ {(C.wings a).i}ᶜ, (C.wings a).s j) ∘ C.down = C.farPoints 0 + C.farPoints 1 by
    ext; simp [show ({4}ᶜ : Finset (Fin 5)) = {0, 1, 2, 3} from rfl, farPoints]; ring] at b
  exact ⟨F, e, p, b⟩

variable {A a} in
theorem Frame.areTests_frame_profiles {Q H p₁ p₀ p₂} (Φ : A.FarTestFamily a 𝓛) (F : C.Frame Q H) (has : F.Has (p₁ + p₀ + p₂)) (b₁ : A.BoundsProfileTests p₁ 2 H (Q 1 ∘ C.place 1) (C.farPoints 1) Φ.first.test)
    (b₀ : A.BoundsProfileTests p₀ 2 H (Q 0 ∘ C.place 0) (C.farPoints 0) Φ.second.test) (b₂ : A.BoundsProfileTests p₂ 4 H (Q 0 ∘ C.place 0 + Q 1 ∘ C.place 1) (C.farPoints 0 + C.farPoints 1) Φ.both.test) :
    Products.IsAffineTestFamily F.frame A.profiles (F.τ₁ Φ) (F.t₂ Φ) (F.τ₂ Φ) := by
  obtain ⟨⟨h₁, h₀⟩, h₂⟩ := has.split.imp_left (·.split)
  refine ⟨fun m => by constructor <;> funext n <;> simp [Choices.Frame.τ₁, Choices.Frame.τ₂, Choices.Frame.scaled, m.2.2, Finset.smul_sum, smul_comm (_ * _)], ?_⟩
  filter_upwards [eventually_gt_atTop 0] with q pq
  have inv : 0 < (q : ℚ)⁻¹ := by positivity
  have half : 0 < (2 * q : ℚ)⁻¹ := by positivity
  obtain ⟨⟨A₁, b₁⟩, ⟨A₀, b₀⟩, A₂, b₂⟩ := And.intro (b₁ _ _ inv half) (And.intro (b₀ _ _ inv half) (b₂ _ _ inv half))
  obtain ⟨K, shift⟩ := Fibres.exists_bounds_shift F.frame (w := Products.Lat.grid q 1 1 1) (by simpa [Products.Lat.grid])
  refine ⟨max (max (4 * |A₁|) (4 * |A₀|)) (max (4 * |A₂|) (K * (4 * |A₀|))), fun ψ => ?_⟩
  have pt (P : Type) [Divisors P] : IsConvex (Prod.snd ⊔ 0 : P × ℝ → ℝ) := Divisors.sup_mem (Divisors.unit_mem Lifting.unit_snd) IsConvex.zero
  have near (i n) : Grand.Limit.IsConvex fun q => F.N' n * max (C.nearLine i q) 0 := .const_mul (by
    fin_cases i; exacts [Exact.Pulls.fst (pt C.Two), pt _]) (F.pos n).2.1.le
  have second (x) := F.bounds (a := x) (b := 1) h₀ (b₀ ψ.2) fun n => (((F.frame.one.isConvex n).const_mul x.cast_nonneg).add (near 0 n)).congr fun _ => by
    simp [F.two]; ring
  have first := F.bounds (a := 1) (b := 0) h₁ (b₁ ψ.2) fun n => (near 1 n).congr fun _ => by simp [F.one]
  have both := F.bounds (a := 1) (b := 1) h₂ (b₂ ψ.2) fun n => ((near 0 n).add (near 1 n)).congr fun _ => by simp [F.one, F.two]; ring
  exact ⟨Fibres.bounds_mono first (by simp), Fibres.bounds_mono (second 0) (by simp), List.forall_mem_cons.2 ⟨Fibres.bounds_mono (second 1) (by simp),
    List.forall_mem_cons.2 ⟨Fibres.bounds_mono both (by simp), List.forall_mem_singleton.2 (Fibres.bounds_mono (shift (second 1)) (by simp))⟩⟩⟩

variable {A} in
omit grids in
theorem FilterPositions.BoundsProfileTests.exists_bound {H p τ} (b : A.BoundsProfileTests p 2 H (Q ∘ C.place 1) (C.farPoints 1) τ) {q : ℕ} (pos : 0 < q) :
    ∃ B : ℕ, ∀ {R} (F : C.Frame R H), R 1 = Q → F.Has p → ∀ ψ : A.profiles.Ψ, F.frame.Bounds (Products.Lat.grid q 1 0 1) (F.scaled 2 (τ ψ.1)) B := by
  obtain ⟨B, b⟩ := b (q : ℚ)⁻¹ (2 * q : ℚ)⁻¹ (by positivity) (by positivity)
  refine (exists_nat_ge (4 * |B|)).imp fun _ le R F e has ψ => Fibres.bounds_mono (F.bounds (a := 1) (b := 0) has (b ψ.2) fun n => ?_) le
  have : Grand.Limit.IsConvex (Prod.snd ⊔ 0 : C.Top → ℝ) := Divisors.sup_mem (Divisors.unit_mem Lifting.unit_snd) IsConvex.zero
  exact (this.const_mul (F.pos n).2.1.le).congr fun _ => by simp [F.one, e]

end Choices

theorem far : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids] (Θ), ∀ᶠ r in atTop, ∀ᶠ j in atTop, ∀ {R₁}, IsConvex R₁ → ∀ (A : C.FilterPositions) a, ∃ (first : A.First a) (p : _),
    (∀ᶠ H in polars C.Top, A.BoundsProfileTests p 2 H ((C.polytope Θ r j + R₁) ∘ C.place 1) (C.farPoints 1) first.test) ∧ ∀ᶠ j₂ in atTop, ∀ {R}, IsConvex R → ∀ 𝓛, A.Enough a 𝓛 →
      ∃ Φ : A.FarTestFamily a 𝓛, Φ.first = first ∧ ∃ p, ∀ᶠ H in polars C.Top, ∀ F : C.Frame ![C.polytope Θ r j₂ + R, C.polytope Θ r j + R₁] H, F.Has p →
        Products.IsAffineTestFamily F.frame A.profiles (F.τ₁ Φ) (F.t₂ Φ) (F.τ₂ Φ) := by
  filter_upwards [deep G, cost_eventually_choices_le_kappa G (2 * Grand.frank G.n - 1 + 1 + 1 + 1), cost_eventually_choices_le_kappa G (2 * Grand.frank G.n - 1 + (2 * Grand.frank G.n - 2) + 1 + 1 + 1 + 1 + 1),
    cost_eventually_choices_le_kappa G (2 * Grand.frank G.n - 1 + (2 * Grand.frank G.n - 2) + 1 + 1 + 1 + 1 + 1 + 1 + 1)] with C deep c₁ c₂ c₃ grids Θ
  obtain ⟨U, cU, r₀, pos, exceeds⟩ := Fibres.Polytope.true_exceeds C.T C.atlases.one Θ
  filter_upwards [eventually_ge_atTop r₀] with r large
  replace exceeds : ∀ᶠ j in atTop, Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (C.polytope Θ r j) :=
    exceeds.mono fun j h => exceeds_larger h.1 ((one_le_div pos).2 large) (by rw [smul_smul, div_mul_cancel₀ _ pos.ne'])
  filter_upwards [exceeds] with j one R₁ c₀ A a
  replace one := exceeds_add one c₀
  obtain ⟨F₁, p₁, b₁⟩ := A.exists_side a 1 (𝓛 := .univ) ⟨c₁, c₃⟩ (deep.1 _) cU one trivial fun _ _ _ => .of_forall fun _ => trivial
  refine ⟨F₁, p₁, b₁, exceeds.mono fun j₂ two R cR 𝓛 enough => ?_⟩
  replace two := exceeds_add two cR
  obtain ⟨F₀, p₀, b₀⟩ := A.exists_side a 0 ⟨c₁, c₃⟩ (deep.1 _) cU two enough.plain enough.signed
  obtain ⟨F₂, plain, p₂, b₂⟩ := A.exists_both a (Q := ![C.polytope Θ r j₂ + R, C.polytope Θ r j + R₁]) (U := U ∘ Twin.π 0 + U ∘ Twin.π 1) ⟨c₂, c₃⟩ (deep.2 _)
    (((C.lifting_total.andThen (C.lifting_side 0)).pulls cU).add ((C.lifting_total.andThen (C.lifting_side 1)).pulls cU)) (exceeds_mixed cU (Fin.forall_fin_two.2 ⟨two, one⟩))
  refine ⟨⟨F₁, F₀, F₂, ⟨_, C.tower.towerLevels.isProfile_window C.bandData.toNestedBandPair (Grand.frank G.n) A.y₁⟩, .trans (.trans (congrArg F₂.test (funext fun z => ?_)) (map_smul ..))
    (congrArg (_ • ·) plain)⟩, rfl, p₁ + p₀ + p₂, ?_⟩
  · simp [Fibres.FactorWithLines.plainProfile, Fibres.FactorWithLines.growth, mul_div_cancel₀, field, Module.finrank_pos.ne']
  filter_upwards [b₁, b₀, b₂] with H b₁ b₀ b₂ F has
  exact F.areTests_frame_profiles _ has b₁ b₀ b₂

end FormsAsCovers.Summit.Main
