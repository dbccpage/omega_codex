import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.HypothesesHold
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.Values
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.TwoSums

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Inner.Folding

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Ground.Cell (limit)
open Robustness.Compare (Wish Facts)
open Robustness.Covers (Cvx)
open Robustness.Compare (cube)

variable {B : Ground} {P P₀ I κ F : Type} [Limit.Divisors P] [Limit.Divisors P₀] [Fintype κ] [DecidableEq κ] {d d₀ N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕏₀ : Model P₀ d₀}
  {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
  {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {a Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (𝕏.E n)}

def IsNarrow {𝕋 : Summit.Near.EvenSiteBaseChange 𝕏.self} {χ} (T : Leaf H 𝕋 χ) (a v : Deg H) (V ρ : ℝ) : Prop :=
  Products.Rough.dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (T.V.obj a)) ≤ V ∧ Products.Rough.dm (Robustness.Compare.hit T.V a (a + v) 1).ker ≤ ρ

def IsBounded {𝕋 : Summit.Near.EvenSiteBaseChange 𝕏.self} {χ} (T : Leaf H 𝕋 χ) : Prop := ∀ a, Cvx a → Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (T.V.obj a)) ⊥ ≠ ⊤

theorem Summands.isBounded (s : Summands N W H A h f κ c) (m 𝒯 l) : IsBounded (s.pure m 𝒯 l) := fun _ q =>
  ((((s.term l).R.twist (s.term l).S.cv).cone h (s.cell l) m).map ((s.outlet l).φ m)).ne_top q ⊤ ⊥

def Bundle.IsTiny (b : Bundle N W H A h f) (𝓞 : AddSubmonoid (Deg H)) (n : ℕ) (r η : ℝ) (v : Deg H) : Prop := ∃ k : ℕ, (0 < k ∧ Cvx (b.Θ.𝔹.h - ((d + 1) * k + 1) • v)) ∧
  ∀ᶠ m : ℕ in atTop, ∀ (c : B.Cell tripleUltrafilter) (O : CellChoice f c), c.Within r → ∀ a, Cvx (a - b.Θ.𝔹.h) → Cvx (n • b.Θ.𝔹.h - a) → ∀ e ∈ 𝓞, letI V := (b.S.weak O).V m
    Products.Rough.dm (⊤ : Submodule (O.𝕋 m).base.Cᵐᵒᵖ (V.obj (a + e))) ≤ k * η ∧ Products.Rough.dm (Robustness.Compare.hit (K := (O.𝕋 m).base.C) V (a + e) (a + e + v) 1).ker ≤ η

def Bundle.Meets (b : Bundle N W H A h f) {c} (O : CellChoice f c) (X Y : c.Sub) (𝓞 : AddSubmonoid (Deg H)) (J K j o t : ℕ) (C ε : ℝ) (τ : Robustness.Values.Ground (fun _ => H) O.𝕋 → ℝ) (ray : ℕ → Deg H)
    (u v : Deg H) (x : ℝ) : Prop := ∃ (M L : ℕ) (e : Deg H) (cv rows : _), letI S : b.F.Term b.p b.R f b.Θ M := { b.S with o := e, cv, rows }
  ∃ (read : (S.weak O).FiniteModuleReading L) (ρ : Robustness.Values.Ground (fun _ => H) O.𝕋 → ℝ) (D E w w' : ℕ → Deg H),
    (e = t • b.Θ.𝔹.h + (b.S.termFromRow o).o ∧ x = ρ (read.mod (S.sub O Y) (S.sub O X)) ∧ j ≤ L ∧ j ≤ M ∧ N ≤ M) ∧
    Robustness.Ranks.IsRank (hyperfilter ℕ) (L := fun i => Robustness.Values.stage (O.𝕋 i) (b.Θ.D.ample i) (Rays.bare 𝕏.self H)) j ρ ∧
    Rays.IsSturdy (hyperfilter ℕ) 𝓞 b.Θ.𝔹.h D J C (bed O h (b.S.ready.twist (b.S.termFromRow o).cv).sound) ∧ Rays.Zigzag (𝕋 := O.𝕋) (hyperfilter ℕ) 𝓞 b.Θ.𝔹.h D E J K C ε ρ b.Θ.D.h w τ ray w' ∧
    ∀ᶠ m in hyperfilter ℕ, (b.Θ.D.h m - b.Θ.𝔹.h ∈ 𝓞 ∧ w m - t • b.Θ.𝔹.h ∈ 𝓞) ∧ w' m + v - u ∈ 𝓞 ∧ 0 ≤ (E m).1 ∧
      ∀ ⦃p q : Deg H⦄, Cvx p → Cvx q → ∀ s ∈ 𝕏.self.all.sec ↑(q - p - E m), b.R.on c m p q (fun _ => s) = 0

set_option maxHeartbeats 1000000 in
theorem Bundle.Meets.tended {b : Bundle N W H A h f} {c} {O : CellChoice f c} {X Y 𝓞 J K j o₀ t T n G ε τ x} {p o u v : Deg H} {E e : ℕ → Deg H} {𝒯 : ℕ → Set (Deg H)} {L₂ : ∀ m, Leaf H (O.𝕋 m) (O.χ m)}
    {r ρ η μ : ℝ} (meets : b.Meets O X Y 𝓞 J K j o₀ t G ε τ (p + E ·) (o + u) v x) (low : b.S.tuple.IsTrue c X) (high : b.S.tuple.IsTrue c Y) (le : X ≤ Y) (range : 1 ≤ o₀ ∧ o₀ ≤ W)
    (tiny : 𝓞 ≤ b.p.degrees ∧ c.Within r ∧ (⟨b.S.termFromRow o₀⟩ : Bundle N 0 H A h f).IsTiny 𝓞 n r ρ v) (poles : ∀ i, e i ∈ 𝓞 ∧ ∀ x ≥ (0 : ℝ), x • E i ∈ 𝓞)
    (degrees : Cvx (b.Θ.𝔹.h - p) ∧ Cvx (u - 2 • b.Θ.𝔹.h) ∧ Cvx (T • b.Θ.𝔹.h - (o + u))) (errors : 0 < ρ ∧ ρ ≤ η ∧ N * ((d + 2) * (b.S.tuple.cellKoszulLength c X Y + ρ)) ≤ η)
    (size : exc (limit Y) (limit X) < μ) (fin : ∀ m, IsBounded (L₂ m))
    (pure : ∀ᶠ m in hyperfilter ℕ, ∃ δ ≤ ENNReal.ofReal η, ((b.S.termFromRow o₀).leaf m O le).IsTorsionReduced (𝒯 m) b.p.degrees b.Θ.𝔹.h n δ ∧ Nonempty (Shift (((b.S.termFromRow o₀).leaf m O le).clean (𝒯 m)) (L₂ m) u)) :
    ∃ L₁, Rays.EvaluatedSummand (hyperfilter ℕ) ((b.S.termFromRow o₀).leaf · O le) L₁ L₂ 𝓞 b.Θ.𝔹.h u p o v E e τ J K t T j n G ε η (η + (d + 1) * μ) x := by
  obtain ⟨⟨sub, within, k, short, thin⟩, ρ0, least, more⟩ := And.intro tiny errors
  obtain ⟨M, _, _, cv, rows, read, σ, D, Z, w, w', ⟨rfl, value, far⟩, rank, sturdy, zigzag, rest⟩ := meets
  have η0 := ρ0.trans_le least; have μ0 := (exc_nonneg ..).trans_lt size
  obtain ⟨L₁, reads, twin⟩ : ∃ L₁ : ∀ m, Leaf H (O.𝕋 m) (O.χ m), Term.HasValue L₁ j η x b.Θ.D.h σ ∧ ∀ m, Nonempty (Shift ((b.S.termFromRow o₀).leaf m O le) (L₁ m) (t • b.Θ.𝔹.h)) :=
    ⟨_, value ▸ Term.hasValue _ O read low high le (lt_add_of_pos_right _ ρ0) far σ more, fun m => ⟨((b.S.termFromRow o₀).exists_shift m O (Term.nef b.Θ t) le).choose⟩⟩
  have serene {m} new light u0 kills := Term.serene (S := b.S.termFromRow o₀) (m := m) (le := le) (𝒯 := 𝒯 m) (𝓞 := 𝓞) (b := b.Θ.𝔹.h) (n := n) (u := Z m) (μ := μ) O new low high
    ((b.S.rows o₀ (mem_Icc.2 range)).imp fun _ => And.left) η0.le u0 light kills
  replace thin : ∀ᶠ m in hyperfilter ℕ, ∀ a, Cvx (a - b.Θ.𝔹.h) → Cvx (n • b.Θ.𝔹.h - a) → ∀ e ∈ 𝓞, IsNarrow ((b.S.termFromRow o₀).leaf m O le) (a + e) v (k * ρ) ρ :=
    Nat.hyperfilter_le_atTop (thin.mono fun _ k => k c O within)
  obtain ⟨L, eq⟩ : ∃ L : ∀ m, Leaf H (O.𝕋 m) (O.χ m), ∀ m, (b.S.termFromRow o₀).leaf m O le = L m := ⟨_, fun _ => rfl⟩
  rw [funext eq]
  refine ⟨L₁, ⟨η0, by positivity⟩, degrees, poles, fun m a q => ne_top_of_le_ne_top (fin m a q) ((Rays.elength_eq_rank_top_bot _).trans_le ((Term.rk_mod ..).trans_le (Rk.mono le_top bot_le))),
    _, 𝒯, D, Z, _, w, w', σ, _, k, rank, sturdy, zigzag, reads, short, ?_⟩
  filter_upwards [pure, rest, thin, (tendsto_exc_ultralimit (hyperfilter ℕ) Y X).eventually_le_const size] with m pure rest thin light
  replace serene := @serene m; specialize twin m
  rw [eq m] at pure thin serene twin
  obtain ⟨δ, le, old, ⟨shift⟩⟩ := pure
  have new : (L m).IsTorsionReduced (𝒯 m) 𝓞 b.Θ.𝔹.h n (.ofReal η) :=
    ⟨fun _ _ _ a b c e k => (old.calm a b c e k).trans le, fun a b c => (old.fill a b c).trans le, fun u i => old.poles u (sub i), fun u i j k => (old.few u (sub i) j k).trans le⟩
  exact ⟨⟨serene new light rest.2.2.1 rest.2.2.2, new⟩, ⟨twin.some.twin, rest.1⟩, shift.twin, rest.2.1, fun a p q i _ =>
    (thin a p q _ (add_mem (nsmul_mem (by simpa using (poles m).2 1 zero_le_one) i) rest.2.1)).imp (·.trans (mul_le_mul_of_nonneg_left least k.cast_nonneg)) (·.trans least)⟩

theorem exists_steady {ι : Type} [Fintype ι] {ε : ℕ → ι → ENNReal} {δ ρ : ℝ} (δ0 : 0 ≤ δ) (ρ0 : 0 < ρ) (k : ∀ᶠ m in hyperfilter ℕ, ∑ l, ε m l ≤ .ofReal δ) :
    ∃ η : ι → ℝ, 0 ≤ η ∧ ∑ l, η l ≤ δ ∧ ∀ l, ∀ᶠ m in hyperfilter ℕ, ε m l ≤ .ofReal (η l + ρ) := by
  have lim l : Tendsto (ε · l) (hyperfilter ℕ) (𝓝 _) := ((hyperfilter ℕ).map (ε · l)).le_nhds_lim
  have sum := le_of_tendsto (tendsto_finsetSum univ fun l _ => lim l) k
  have fin := ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top sum)
  exact ⟨_, fun _ => ENNReal.toReal_nonneg, (ENNReal.toReal_sum fin).ge.trans (ENNReal.toReal_le_of_le_ofReal δ0 sum), fun l =>
    (lim l).eventually_le_const ((ENNReal.lt_ofReal_iff_toReal_lt (fin l (mem_univ l))).2 (lt_add_of_pos_right _ ρ0))⟩

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_agreed (J K t T j M : ℕ) {L : ℕ} {G : ℝ} (L0 : 0 < L) (G0 : 0 ≤ G) (le : j ≤ J) : ∃ C₀ ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {B : Ground} {P I κ : Type} [Limit.Divisors P] [Fintype κ]
    [DecidableEq κ] {N W o₀ : ℕ} [NeZero N] {𝕏 : Model P d} {H} {A : B.Tame tripleUltrafilter} {h} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
    {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} (s : Summands N W H A h f κ c) {u : κ ⊕ κ → Deg H} (cv : ∀ l, Cvx (u l)) {𝓞 : κ ⊕ κ → AddSubmonoid (Deg H)} {p o v a : Deg H} {E b top : ℕ → Deg H}
    {x : κ ⊕ κ → ℝ} {O : ℕ → Robustness.Compare.Order 𝕏 H} {F : ℕ → Finset (Deg H)} {𝒮 : ℕ → _} {τ} {ε C ζ θ' V ω θ α μ δ ρ r : ℝ}, letI k : ℝ := Fintype.card (κ ⊕ κ)
    (1 ≤ o₀ ∧ o₀ ≤ W) ∧ 0 < ρ ∧ k * ρ ≤ δ ∧ 0 ≤ ω ∧ 0 ≤ ε → ε ≤ 1 ∧ 0 ≤ C ∧ 0 ≤ ζ → ∑ l, exc (limit (s.Y l)) (limit (s.X l)) < μ → ∑ l, (s.term l).S.tuple.cellKoszulLength (s.cell l) (s.X l) (s.Y l) < δ →
    (∀ l, (𝓞 l ≤ (s.term l).p.degrees ∧ (s.cell l).Within r ∧ ((s.summandsFromRow o₀).term l).IsTiny (𝓞 l) (n + 1) r ρ v) ∧ (∀ i, b i ∈ 𝓞 l ∧ ∀ x ≥ (0 : ℝ), x • E i ∈ 𝓞 l) ∧
      (Cvx ((s.term l).Θ.𝔹.h - p) ∧ Cvx (u l - 2 • (s.term l).Θ.𝔹.h) ∧ Cvx (T • (s.term l).Θ.𝔹.h - (o + u l))) ∧
      (s.term l).Meets (s.outlet l) (s.X l) (s.Y l) (𝓞 l) J K j o₀ t G ε τ (p + E ·) (o + u l) v (x l)) →
    (∀ η ≤ C₀ * (N * δ) + ζ, Rays.HasComparableRanks (𝕋 := s.O.𝕋) (hyperfilter ℕ) (fun i => (O i).on (F i)) j C η θ' (k * V) (k * ω) θ α τ) →
    Robustness.Ranks.IsRank (hyperfilter ℕ) (L := fun i => Robustness.Values.stage (s.O.𝕋 i) (O i).ample (Rays.bare 𝕏.self H)) j τ → Weak.ample H p ∧ Cvx o ∧ Cvx v ∧ 0 ≤ v.1 →
    (∀ i, p + E i = (O i).k ∧ Cvx (E i) ∧ Cvx (b i)) → (∀ x ∈ Set.Icc 1 j, Weak.ample H (x • p + o - a) ∧ Weak.ample H (a - d • (L : ℝ)⁻¹ • (x • p + o - a))) →
    (∀ᶠ i in hyperfilter ℕ, ∀ (W : Bool → RamanujanBound.GrMod (𝕏.self.all.deg H) (ModuleCat.{0} (s.O.𝕋 i).base.Cᵐᵒᵖ)) ε, (∀ j a, Cvx a → Products.Rough.Finite' (s.O.𝕋 i).base.C ((W j).obj a)) →
      (∀ s a e, (∃ c, ∃ x ∈ Set.Icc (1 : ℝ) M, c + x • E i = a ∧ Cvx (c - p) ∧ Cvx ((M : ℝ) • p - c)) → Cvx (e - a) → Cvx ((M : ℝ) • (O i).k - e) → Rays.Clear (W s) a e ε) →
        Robustness.Compare.IsClear (O i) W (F i) j (top i) ε) →
    (∀ᶠ m in hyperfilter ℕ, (s.summandsFromRow o₀).Purges cv m n δ (𝒮 m) ∧ ((s.summandsFromRow o₀).beyond cv).Supplies m (𝒮 m) (O m) a (o + b m) C ζ θ' ∧ ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ l,
      letI R := (((s.summandsFromRow o₀).beyond cv).leaf m l).Γ.R; letI e := x • (O m).k + (O m).k + d • (O m).k + (o + b m); R.dim e ≤ V ∧ Weak.StrongHallCondition (s.O.χ m) R e (θ • (O m).k) ω) →
    |∑ l, x (.inl l) - ∑ l, x (.inr l)| ≤ α + C₀ * (N * δ) + 8 * J * (d + 1) * ε * μ := by
  obtain ⟨C₁, C₂, main⟩ := Rays.exists_leaves d J K t T j M L0 G0 le
  obtain ⟨C₀, C0, first, second⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop (|C₁| * (2 * d + 6))).and (eventually_ge_atTop ((|C₂| + 8 * J) * (2 * d + 6))))).exists
  refine ⟨C₀, C0, ((tendsto_add_atTop_nat 1).eventually main).mono fun n main => ?_⟩
  intro B P I κ _ _ _ N W o₀ _ 𝕏 H A h f _ _ 𝒰 c s u cv 𝓞 p o v a E b top x O F 𝒮 τ ε C ζ θ' V ω θ α μ δ ρ r ⟨range, ρ0, pad, ω0, ε0⟩ numbers size flaws each alike rank nef rays early clear late
  choose! 𝒯 e few pure using fun m (k : (s.summandsFromRow o₀).Purges cv m n δ (𝒮 m)) => k
  have δ0 : 0 ≤ δ := le_trans (by positivity) pad; have N1 : (1 : ℝ) ≤ N := mod_cast NeZero.one_le
  obtain ⟨y, y0, ys, steady⟩ := exists_steady δ0 ρ0 (late.mono (few · ·.1))
  obtain ⟨σ, σ0, slack⟩ := exists_pos_mul_lt (sub_pos.2 size) (Fintype.card (κ ⊕ κ))
  obtain ⟨η, total, more⟩ : ∃ η : κ ⊕ κ → ℝ, ∑ l, η l ≤ (2 * d + 6) * (N * δ) ∧ ∀ l, y l + ρ ≤ η l ∧ N * ((d + 2) * ((s.term l).S.tuple.cellKoszulLength (s.cell l) (s.X l) (s.Y l) + ρ)) ≤ η l := by
    refine ⟨fun l => y l + ρ + N * ((d + 2) * ((s.term l).S.tuple.cellKoszulLength (s.cell l) (s.X l) (s.Y l) + ρ)), ?_, fun l => ?_⟩
    · simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]; grw [ys, pad, flaws]; linarith only [le_mul_of_one_le_left δ0 N1]
    have : 0 ≤ (s.term l).S.tuple.cellKoszulLength (s.cell l) (s.X l) (s.Y l) := ge_of_tendsto' (Tuple.tendsto_homology h (s.low l) (s.high l) (s.le l)) fun _ => exc_nonneg ..
    exact ⟨le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left (add_nonneg (y0 l) ρ0.le)⟩
  have least l : ρ ≤ η l := (le_add_of_nonneg_left (y0 l)).trans (more l).1; have η0 l := ρ0.trans_le (least l)
  have sum0 : 0 ≤ ∑ l, η l := sum_nonneg fun l _ => (η0 l).le
  have all l : ∃ L₁, Rays.EvaluatedSummand (hyperfilter ℕ) (𝕋 := s.O.𝕋) (χ := s.O.χ) ((s.summandsFromRow o₀).leaf · l) L₁ (fun m => ((s.summandsFromRow o₀).beyond cv).pure m (𝒮 m) l) (𝓞 l) (s.term l).Θ.𝔹.h (u l) p o v E b τ
      J K t T j (n + 1) G ε (η l) (η l + (d + 1) * (exc (limit (s.Y l)) (limit (s.X l)) + σ)) (x l) := by
    obtain ⟨tiny, poles, degrees, meets⟩ := each l
    have key := Bundle.Meets.tended (b := s.term l) (O := s.outlet l) (p := p) (E := E) (e := b) (o := o) (u := u l) (n := n + 1) (r := r) (ρ := ρ) (η := η l) (T := T)
      (μ := exc (limit (s.Y l)) (limit (s.X l)) + σ) (𝒯 := (𝒯 · l)) (L₂ := fun m => ((s.summandsFromRow o₀).beyond cv).pure m (𝒮 m) l) meets (s.low l) (s.high l) (s.le l) range
    replace key := key tiny
    replace key := key poles degrees ⟨ρ0, least l, (more l).2⟩ (lt_add_of_pos_right _ σ0)
    replace key := key fun m => ((s.summandsFromRow o₀).beyond cv).isBounded m (𝒮 m) l
    replace key := key ((late.and (steady l)).mono fun m k => ⟨e m l, k.2.trans (ENNReal.ofReal_le_ofReal (more l).1), pure m k.1.1 l⟩)
    exact key
  choose L₁ tended using all
  have := main Sum.isLeft tended (alike _ (by grw [le_abs_self C₁, total, ← mul_assoc, first])) rank numbers nef rays early clear <| late.mono fun m k => by
    obtain ⟨-, ⟨W, e, S, onto, image, less⟩, firm⟩ := k
    refine ⟨W, e, S, fun j => ⟨LinearMap.range_eq_top.1 ((image j a).2.trans ?_), fun a => ⟨(image j a).1, onto j a⟩⟩, fun x i =>
      ⟨(less _).1.trans ((sum_le_sum fun l _ => (firm x i l).1).trans_eq (by simp only [sum_const, card_univ, nsmul_eq_mul])), (less _).2 _ _ ω0 (firm x i · |>.2)⟩⟩
    exact top_unique ((toHalf_onto _ _ j).forall.2 fun v _ => ⟨v, Set.mem_of_eq_of_mem (x := v) (by rw [RamanujanBound.GrMod.act_one]; rfl)
      (Robustness.Compare.mem_gen (s := 1) (by simpa using SetLike.one_mem_graded _) v), rfl⟩)
  have side b : ∑ l : {l : κ ⊕ κ // l.isLeft = b}, x l = ∑ l, if l.isLeft = b then x l else 0 := (sum_subtype _ (by simp) x).symm.trans (sum_filter ..)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at this
  refine le_of_eq_of_le (by simp [side]) (this.trans ?_)
  have J0 : (0 : ℝ) ≤ 8 * J := by positivity
  linarith only [mul_le_mul_of_nonneg_left slack.le (show 0 ≤ 8 * J * (d + 1) * ε by positivity), mul_le_mul_of_nonneg_right (le_abs_self C₂) sum0,
    mul_le_mul_of_nonneg_right numbers.1 (mul_nonneg J0 sum0), mul_le_mul_of_nonneg_left total (add_nonneg (abs_nonneg C₂) J0), mul_le_mul_of_nonneg_right second (mul_nonneg N.cast_nonneg δ0)]

end FormsAsCovers.Summit.Prime.Inner.Folding
