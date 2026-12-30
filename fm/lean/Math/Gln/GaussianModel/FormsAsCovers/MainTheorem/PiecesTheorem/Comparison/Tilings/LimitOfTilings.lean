import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tilings.Defs

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter FormsAsCovers.Period FormsAsCovers.Powers NumberField MeasureTheory
open FormsAsCovers.Summit.Cover (IsTight)
open FormsAsCovers.Near.Diagonal (scale)
open FormsAsCovers.Close (flow)
open Fintype (card)
open Model Model.Over
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)]
  {Z : GaussianFoundations.Flow} {W₀ : Integers.Cover (thetaCode L) Z} {Λ₀ : LanglandsGroupTheory.Labels W₀ (Fld n)} (p : Weight Λ₀)

variable {P₁ : Type} [FormsAsCovers.Graph.Meets 1 P₁] {W' : Counted P₁} (c' : P₁ → Chain (FormsAsCovers.Graph.base n)) {D : LieCover Λ₀} (τ : P₁ → (flow D.labels → ℝ) →ₗ[ℝ] ℝ)
  {F' : CoverField L} [Closed.IsCover F'] {𝓣' : F'.Two} {H' : W'.Holds 𝓣'} {V' : Set (Op F'.lin)} {B' : FormsAsCovers.Near.Diagonal.Base 𝓣' V'} {A' : W'.Atlas}

variable {F : CoverField L} [Closed.IsCover F] {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Limit.Divisors P'] {X : Model P' d'} {W : Counted P} {𝓣 : F.Two} {V : Set (Op F.lin)}
  {H : W.Holds 𝓣} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 V} {A : W.Atlas} {r : Fin 2 → ℚ} {Y : X.Over} {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} {K : (convex P').Convex}
  {i₀ : Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i₀}  {U : ConstantCompositum (toFn ((marked H).flow r) f Y)} {E : M.CompositumEmbedding U.change} {Λ : (thin U.change B).Layout} {h : IsBase ((marked H).flow r) B A}
  {dom : ∀ v, pull (poles ((marked H).flow r) v) ∈ Deg K} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared}
  {𝓐 : (M.ground p.zone count apart).Tame tripleUltrafilter} (host : Host 𝓐 Λ.exchange.toTwin) (placing : Placing (M.ground p.zone count apart) (h.baseComparison₂ U Λ dom))
  {N : FinerBase H' B' A' r Y M} (𝒥 : Joint B N E) (R : (𝒥.finerBaseComparison₂ Λ).Trivial N.flat)

variable (s : Set ((flow D.labels → ℝ) × (ℕ → InvertibleMatrixClass F'.Sq))) (ψ : flow D.labels → ℝ)

def HasTightEquations (ok : W'.E → (ℕ → InvertibleMatrixClass F'.Sq) → Prop) : Prop :=
  ∀ ε > 0, ∃ x χ a b, (ψ, x) ∈ s ∧ ok χ x ∧ IsTight c' τ ψ ε (fun v => -W'.val v χ) a b

theorem eventually_absorbed {ι : Type*} [Countable ι] {χ : ι → W'.E} {x : ι → ℕ → InvertibleMatrixClass F'.Sq} (mono : ∀ i, W'.monos.Mono (χ i) fun l => OpHom.ofFEmb H'.emb (Volume.ofMap (x i l).rep.1)) :
    ∀ᶠ A' in W'.aligned, ∀ i, Absorbs (marked H') A' (χ i) (x i) := by
  obtain ⟨e, sub⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range χ)
  refine ⟨fun n => {e n}, (eventually_countable_forall.2 fun i => eventually_matrices (mono i)).mono fun A k m i => ?_⟩
  obtain ⟨n, eq⟩ := sub ⟨i, rfl⟩
  exact have m := eq ▸ m n _ (Finset.mem_singleton_self _); ⟨n, m, k i n m⟩

variable {c' τ s ψ} in
omit [Closed.IsCover F'] in
theorem HasTightEquations.exists_family {ok} (h : HasTightEquations c' τ s ψ ok) : ∃ (χ : ℕ → W'.E) (x : ℕ → _), (∀ l, ok (χ l) (x l)) ∧ ∀ ok : _ → _ → Prop, (∀ l, ok (χ l) (x l)) → HasTightEquations c' τ s ψ ok := by
  choose x χ a b mem good tight using fun l : ℕ => h _ (Nat.one_div_pos_of_nat (n := l))
  refine ⟨χ, x, good, fun ok all ε pos => ?_⟩
  obtain ⟨l, tiny⟩ := exists_nat_one_div_lt pos
  obtain ⟨a0, b0, eff, close, rest⟩ := tight l
  exact ⟨_, _, _, _, mem l, all l, a0, b0, eff, close.trans tiny.le, rest.imp fun _ => .imp fun _ => .imp_left (·.trans tiny.le)⟩

variable (D F') in
def IsFine (cell : (M.ground p.zone count apart).Cell tripleUltrafilter) (m : ℕ) (γ : ℝ) : Prop := letI T := (M.hosts.banded p.zone).term cell m
  ∃ e < γ, ∀ g ∈ p.group M.hosts D, ∀ y : (M.hosts.banded p.zone).ring, Closed.square F' M.k M.σ y.1.graph → |‖T.ρ y‖ - ‖(T.twist g).ρ y‖| ≤ e

variable {p c' τ s ψ} (same : host.ψ = E.ψ) (fixes : ∀ x, Fixes B' x)
include same fixes

set_option maxHeartbeats 400000 in
theorem exists_tile {m ρ} (t : p.IsTile M.hosts B' s m ψ ρ) (near : HasTightEquations c' τ s ψ (Absorbs (marked H') A')) :
    ∃ loc : host.splits.ring →+* Up (Op M.Ω), IsPowerOf (B := M.ground p.zone count apart) loc ρ ∧
      ∃ t : Tile p c' τ host placing 𝒥 R ψ, t.ρ = loc.comp (N.toLocal host.splits placing.J) := by
  obtain ⟨k, below⟩ := t.below
  obtain ⟨loc, pow⟩ := exists_loc host.splits below
  have power := N.hasPower placing.J pow
  refine ⟨loc, pow, ⟨t.profile, t.pos, ρ, _, power, 𝒥.reduces Λ h dom R host same placing pow below, fun pos => ?_⟩, rfl⟩
  obtain ⟨x, χ, a, b, mem, absorbs, tight⟩ := near _ pos
  refine ⟨_, neg_mem ((W'.mem_units _).2 ⟨χ, rfl⟩), a, b, tight, fun θ θ0 y unit sec => ?_⟩
  obtain ⟨_, -, -, k⟩ := 𝒥.exists_scalar_compatible_reduction Λ h dom R fixes t.balances (mul_pos FormsAsCovers.Near.Diagonal.scale_pos t.pos) (t.kills _ mem le_rfl) absorbs unit sec θ0 fun v =>
    ⟨tight.2.2.1 v, le_add_of_nonneg_right (add_nonneg (mul_nonneg tight.1 (Chain.z_nonneg _)) (mul_nonneg tight.2.1 (Chain.z_nonneg _)))⟩
  exact k power.reduction power

variable (c' τ H' B') in
set_option maxHeartbeats 400000 in
theorem exists_tilings {c Ψ} (level : p.ψ = Ψ ∘ D.q) (c0 : 0 < c) (ties : M.hosts.BandEquationsMatch p.zone B' D.labels s c) {cell : (M.ground p.zone count apart).Cell tripleUltrafilter} (power : cell.IsPower) :
    ∃ 𝒯 : Set (flow D.labels → ℝ), 𝒯.Countable ∧ (∀ ψ ∈ 𝒯, Profile ψ) ∧ ∀ {A'} {N : FinerBase H' B' A' r Y M} (𝒥 : Joint B N E) (R : (𝒥.finerBaseComparison₂ Λ).Trivial N.flat),
      (∀ ψ ∈ 𝒯, HasTightEquations c' τ s ψ (Absorbs (marked H') A')) → ∀ ⦃m k : ℕ⦄ ⦃r₀⦄, (M.hosts.banded p.zone).Below r₀ m (cell.slow m) → 2 * r₀ ≤ k →
        ∀ ⦃γ⦄, IsFine p D F' cell m γ → ∀ ε > 0, Nonempty (Tiling p c' τ host placing 𝒥 R cell m k ((m + 1) / c) ε γ) := by
  let ι := {i : ℕ × ℕ × ℕ // ∃ r₀, (M.hosts.banded p.zone).Below r₀ i.1 (cell.slow i.1) ∧ 2 * r₀ ≤ i.2.1}
  choose w w0 J ψ ρ size tiles means ranks using fun i : ι => p.exists_tiles M.hosts level ties c0 (M := (M.hosts.banded p.zone).term cell i.1.1) i.2.choose_spec.1 i.2.choose_spec.2
    (Nat.cast_nonneg _) (Nat.one_div_pos_of_nat (n := i.1.2.2))
  refine ⟨{χ ∈ Set.range fun i : ι × ℕ => ψ i.1 i.2 | Profile χ}, (Set.countable_range _).mono (Set.sep_subset ..), fun _ => And.right, fun {A' N} 𝒥 R near m k r₀ below large γ ⟨η, less, fine⟩ ε e => ?_⟩
  obtain ⟨l, tiny, slack⟩ := (exists_nat_one_div_lt (lt_min e (sub_pos.2 less))).imp fun _ => lt_min_iff.1
  let i : ι := ⟨(m, k, l), r₀, below, large⟩
  have : Nonempty (host.splits.ring →+* Up (Op M.Ω)) := (exists_loc host.splits (ρ := ((M.hosts.banded p.zone).box m).ρ) ((M.hosts.banded p.zone).below_box m)).nonempty
  choose! loc pow tile using fun j (m : j ∈ J i) => (exists_tile host placing 𝒥 R same fixes (tiles i j m).1 (near _ ⟨⟨(i, j), rfl⟩, (tiles i j m).1.profile⟩) :)
  choose tile eq using tile
  refine ⟨⟨w i, J i, ψ i, fun j => tile j j.2, w0 i, size i, (tiles i · · |>.2), (means i _ · · |>.trans tiny.le), fun x => ?_⟩⟩
  have key := (N.isBezout count apart placing.J).abs_le (w := fun j => w i * ∫ y, ψ i j y) (ε := γ) (isPowerOf_cell host.splits power m) pow
    (fun y ⟨_, e⟩ => (ranks i y η fun g m => fine g m y ((N.guest.range _).2 ⟨_, e⟩)).trans (le_sub_iff_add_le'.1 slack.le)) (x.map (N.toLocal host.splits placing.J)) fun a b => ⟨(x a b).1, rfl⟩
  rw [← Finset.sum_coe_sort] at key
  simp only [eq]; exact key

variable (c' H' B') in
set_option maxHeartbeats 400000 in
theorem eventually_tilings {c} {D : ℕ → LieCover Λ₀} (τ : ∀ j, P₁ → (flow (D j).labels → ℝ) →ₗ[ℝ] ℝ) {s : ∀ j, Set ((flow (D j).labels → ℝ) × (ℕ → InvertibleMatrixClass F'.Sq))}
    (c0 : 0 < c) (ties : ∀ j, M.hosts.BandEquationsMatch p.zone B' (D j).labels (s j) c)
    (near : ∀ j ψ, Profile ψ → HasTightEquations c' (τ j) (s j) ψ fun χ x => W'.monos.Mono χ fun i => OpHom.ofFEmb H'.emb (Volume.ofMap (x i).rep.1))
    {cells : Set ((M.ground p.zone count apart).Cell tripleUltrafilter)} (few : cells.Countable) (power : ∀ c ∈ cells, c.IsPower) :
    ∀ᶠ A' in W'.aligned, ∀ {N : FinerBase H' B' A' r Y M} (𝒥 : Joint B N E) (R), ∀ cell ∈ cells, ∀ ⦃m k : ℕ⦄ ⦃r₀⦄, (M.hosts.banded p.zone).Below r₀ m (cell.slow m) → 2 * r₀ ≤ k →
      ∀ j, (∃ Ψ, p.ψ = Ψ ∘ (D j).q) → ∀ ⦃γ⦄, IsFine p (D j) F' cell m γ → ∀ ε > 0, Nonempty (Tiling p c' (τ j) host placing 𝒥 R cell m k ((m + 1) / c) ε γ) := by
  have : Countable {c // c ∈ cells} := few.to_subtype
  choose 𝒯 small prof all using fun i : {j // ∃ Ψ, p.ψ = Ψ ∘ (D j).q} × {c // c ∈ cells} =>
    (exists_tilings (D := D i.1.1) (s := s i.1.1) c' (τ i.1.1) H' B' host placing same fixes i.1.2.choose_spec c0 (ties i.1.1) (power i.2.1 i.2.2) :)
  let ι := Σ i : {j // ∃ Ψ, p.ψ = Ψ ∘ (D j).q} × {c // c ∈ cells}, {ψ // ψ ∈ 𝒯 i}
  have : Countable ι := @instCountableSigma _ _ _ fun i => (small i).to_subtype
  choose χ x mono tights using fun i : ι => (near i.1.1.1 i.2.1 (prof i.1 i.2.1 i.2.2)).exists_family
  refine (eventually_absorbed (H' := H') (ι := ι × ℕ) (χ := fun i => χ i.1 i.2) (x := fun i => x i.1 i.2) fun i => by exact mono i.1 i.2).mono ?_
  intro A' k N 𝒥 R cell m _ _ _ below large j level
  exact all (⟨j, level⟩, ⟨cell, m⟩) 𝒥 R (fun ψ o => tights ⟨(⟨j, level⟩, ⟨cell, m⟩), ψ, o⟩ (Absorbs (marked H') A') fun l => k (⟨(⟨j, level⟩, ⟨cell, m⟩), ψ, o⟩, l)) below large

omit same fixes in
variable (H' B') in
include host placing in
set_option maxHeartbeats 400000 in
theorem eventually_joint (finer : F.field ≤ F'.field) (pos : ∀ j, 0 < r j) (times : E.s = .log (r 0) ∧ E.t = .log (r 1)) (coarse : ∀ x, Fixes B x) (halved : AbsorbsPowersOfHalf H A) :
    ∀ᶠ A' in W'.aligned, ∀ N : FinerBase H' B' A' r Y M, ∃ (𝒥 : Joint B N E) (R : _), Plane.HasPencils (T := h.baseComparison₂ U Λ dom) (𝒥.plane Λ h dom R) := by
  refine (eventually_joins H' B finer pos).mono fun A' ⟨half, base⟩ N => ?_
  obtain ⟨𝒥⟩ := nonempty_joint N E (B := B) (le := finer) (base N.base) times.1 times.2
  have : Variety.Serves Y.C U.F := inferInstance
  obtain ⟨R⟩ := (𝒥.isLine Λ).1.nonempty_trivial (host.isBezout placing.J).order
  exact ⟨𝒥, R, 𝒥.hasPencils Λ h dom R coarse halved half⟩

end FormsAsCovers.Summit.Prime.Yoneda
