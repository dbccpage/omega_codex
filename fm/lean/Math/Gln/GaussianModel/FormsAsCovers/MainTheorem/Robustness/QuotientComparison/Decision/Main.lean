import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Decision.OneFunctionalPerTerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.FunctionalsAndRank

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

open Robustness.Ranks (IsRank)

theorem _root_.FormsAsCovers.Summit.Prime.Decide.near {ν ι : Type} {V : ν → Tuple A} {t t' η α β x y E k s r} {a : ν → ι → Op A.L} (old : Decide A V t a η α k s r) (pos : 0 ≤ x ∧ 0 ≤ y ∧ 0 < E)
    (near : ∀ l ∈ s, ∀ c X Y, (V l).IsTrue c X → (V l).IsTrue c Y → X ≤ Y → |E * t' l c X Y - t l c X Y| ≤ x * (V l).cellKoszulLength c X Y + y * (rk (limit Y) - rk (limit X)))
    (le : α + 2 * (x * η + y) ≤ E * β) : Decide A V t' a η β k s r := by
  intro I κ _ _ n 𝒰 c π on X Y Z Z' R T U m few mem within good cT dT above m0 size reg cU sub rel
  have key l := abs_le.1 (near _ (mem l) _ _ _ (good l).1 (good l).2.1 (good l).2.2)
  have p := sum_le_sum (s := univ) fun l _ => (key (.inl l)).1; have q := sum_le_sum (s := univ) fun l _ => (key (.inr l)).2
  have := old n c π on X Y Z Z' R T U m few mem within good cT dT above m0 size reg cU sub rel
  rw [Fintype.sum_sum_type] at size reg
  rw [sum_neg_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at p; rw [sum_add_distrib, ← mul_sum, ← mul_sum] at q
  replace p := p.trans_eq (sum_sub_distrib ..); replace q := (sum_sub_distrib ..).ge.trans q
  rw [← mul_sum] at p q
  refine le_of_mul_le_mul_left ?_ pos.2.2
  linarith! only [p, q, this, mul_le_mul_of_nonneg_left size pos.2.1, mul_le_mul_of_nonneg_left reg pos.1, mul_le_mul_of_nonneg_right le m0.le]

theorem len_near {K : Type} [OpField K] {M M' : RamanujanBound.GrMod (𝕏.self.all.deg H) (GenericFibreTheory.Rational.Spaces Kᵐᵒᵖ)} {η} (u : M ⟶ M') (le : RamanujanBound.isoError (u.app a) ≤ η) :
    RamanujanBound.len (M.obj a) ≤ RamanujanBound.len (M'.obj a) + η ∧ RamanujanBound.len (M'.obj a) ≤ RamanujanBound.len (M.obj a) + η := by
  have := abs_le.1 ((RamanujanBound.abs_len_sub_le (u.app a)).trans le); constructor <;> linarith only [this.1, this.2]

set_option maxHeartbeats 2000000 in
variable (d N) in
theorem exists_ranksNearlyAgree (J : ℕ) (ι : Type) [Fintype ι] {C : ℝ} (C0 : 0 ≤ C) : ∃ D ≥ 0, ∀ {B : Ground} {P : Type} [Limit.Divisors P] {W : ℕ} {𝕏 : Model P d} {H} {A : B.Tame tripleUltrafilter} {h} {f : 𝕏.self.C →ₒ B.E}
    [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (b : Bundle N W H A h f) {c X Y} {O : CellChoice f c} (read : (b.S.weak O).FiniteModuleReading (J + 2 * d + 2)) {E : ℕ → Deg H} {ε}
    {τ : Rays.Rank (X := 𝕏) H O.𝕋} {ρ : ι → Rays.Rank (X := 𝕏) H O.𝕋}, Rays.RanksNearlyAgree (hyperfilter ℕ) (H := fun _ => H) J b.Θ.D.h E C (C * ε) τ (fun M => ∑ p, ρ p M) → J ≤ W ∧ N ≤ W → ε ∈ Set.Icc 0 1 →
    (∀ σ ∈ insert τ (Set.range ρ), IsRank (hyperfilter ℕ) (L := fun i => Robustness.Values.stage (O.𝕋 i) (b.Θ.D.ample i) (Rays.bare 𝕏.self H)) J σ) →
    (∀ᶠ m in hyperfilter ℕ, Transport.AreSmall 𝕏.self {(E m).1} ((J : ℝ)⁻¹ • b.Θ.D.h m) ∧ 0 ≤ (E m).1 ∧ Cvx (b.Θ.D.h m + E m) ∧
      ∀ ⦃p q : Deg H⦄, Cvx p → Cvx q → ∀ s ∈ 𝕏.self.all.sec ↑(q - p - E m), b.R.on c m p q (fun _ => s) = 0) → b.S.tuple.IsTrue c X → b.S.tuple.IsTrue c Y → X ≤ Y →
    letI M := read.mod (b.S.sub O Y) (b.S.sub O X); |τ M - ∑ p, ρ p M| ≤ D * b.S.tuple.cellKoszulLength c X Y + C * ε * exc (limit Y) (limit X) := by
  obtain ⟨L, eL⟩ : ∃ L, CellChoice.loss d J = L := ⟨_, rfl⟩
  have L1 : 1 ≤ L := eL ▸ CellChoice.one_le_loss
  obtain ⟨D, eD⟩ : ∃ D, (5 * C + 2 * (Fintype.card ι + 1) * J ^ 2) * (L * (N * (d + 2))) = D := ⟨_, rfl⟩
  refine ⟨D, eD ▸ by positivity, ?_⟩
  intro B P _ W 𝕏 H A h f _ _ b c X Y O read E ε τ ρ abut far unit ranks small x y le
  refine le_of_forall_pos_le_add fun e e0 => ?_
  obtain ⟨σ, σ0, slack⟩ := exists_pos_mul_lt e0 (D + C * ε)
  have lt := lt_add_of_pos_right (b.S.tuple.cellKoszulLength c X Y) σ0
  have η0 := (ge_of_tendsto' (Tuple.tendsto_homology h x y le) fun _ => exc_nonneg ..).trans_lt lt
  obtain ⟨Γ, T, M', u, v, beds, cover⟩ := O.covered (K := J) _ rfl (b.S.ready.twist b.S.cv).sound ((b.S.ready.twist b.S.cv).uniform O J) read (b.S.steady O X) (b.S.steady O Y) (b.S.isOdd O Y)
    (η := (d + 2) * (b.S.tuple.cellKoszulLength c X Y + σ)) (by positivity) ((Term.flawed (O := O) x y le lt).mono fun _ k j i => k j (Icc_subset_Icc_right far.2 i)) (E := fun m => {(E m).1}) <| by
      refine (small.filter_mono (congrArg _ b.Θ.on.filter).le).mono fun m k => ⟨k.1, fun g e n i => ?_⟩
      obtain rfl : g = E m := Subtype.ext e
      have cv : Cvx (b.Θ.D.h m) := (b.Θ.D.ample m).nef
      exact Term.act_zero (S := b.S) O k.2.1 k.2.2.2 (Products.Rough.convex_nsmul cv n) (k.2.2.1.add (cv.smul (sub_nonneg.2 (Nat.one_le_cast.2 i.1)))).congr
  replace beds := (congrArg (Robustness.Values.IsUniform · b.Θ.D.h J Γ) b.Θ.on.filter).mp beds
  replace cover := cover.filter_mono (congrArg _ b.Θ.on.filter).ge; rw [eL] at cover
  have short := b.S.eventually_reads O read x y le lt ⟨by omega, far⟩ (le_mul_of_one_le_left (mul_nonneg N.cast_nonneg (by positivity)) L1) (lt_add_of_pos_right _ σ0)
  have N0 := NeZero.pos N
  have δ0 : 0 < L * (N * ((d + 2) * (b.S.tuple.cellKoszulLength c X Y + σ))) := by positivity
  generalize eδ : L * (N * ((d + 2) * (b.S.tuple.cellKoszulLength c X Y + σ))) = δ at δ0 short cover
  have lens : ∀ᶠ m in hyperfilter ℕ, ∀ n ∈ Icc 1 J, RamanujanBound.len ((T m).obj (n • b.Θ.D.h m)) ≤ exc (limit Y) (limit X) + σ + δ + δ ∧
      RamanujanBound.len ((M' m).obj (n • b.Θ.D.h m)) ≤ exc (limit Y) (limit X) + σ + δ + δ + δ := (cover.and short).mono fun m k n i =>
    have l := (len_near (u m) (k.1.2 n (mem_Icc.1 i)).1).2.trans (add_le_add (k.2.2 n i) le_rfl)
    ⟨l, (len_near (v m) (k.1.2 n (mem_Icc.1 i)).2).1.trans (add_le_add l le_rfl)⟩
  have fit {M : Robustness.Values.Ground (fun _ => H) O.𝕋} {x} (k : ∀ᶠ m in hyperfilter ℕ, ∀ n ∈ Icc 1 J, RamanujanBound.len ((M m).obj (n • b.Θ.D.h m)) ≤ x) :
      Robustness.Ranks.IsFit (hyperfilter ℕ) (L := fun i => Robustness.Values.stage (O.𝕋 i) (b.Θ.D.ample i) (Rays.bare 𝕏.self H)) J M :=
    ⟨x, k.mono fun _ k n i => ⟨k n i, by first | exact fun _ => False.elim | exact ⟨fun _ => False.elim, fun _ => False.elim⟩⟩⟩
  have move r (i : r ∈ insert τ (Set.range ρ)) : |r (read.mod (b.S.sub O Y) (b.S.sub O X)) - r M'| ≤ J * (J * δ) + J * (J * δ) := (abs_sub_le _ (r T) _).trans <| add_le_add
    ((ranks r i).near u (fit (short.mono fun _ => And.right)) (fit (lens.mono fun _ k n i => (k n i).1))
      (cover.mono fun _ k => (sum_le_card_nsmul _ _ δ fun n i => (k.2 n (mem_Icc.1 i)).1).trans_eq (by simp))) <| (abs_sub_comm ..).trans_le <|
    (ranks r i).near v (fit (lens.mono fun _ k n i => (k n i).2)) (fit (lens.mono fun _ k n i => (k n i).1))
      (cover.mono fun _ k => (sum_le_card_nsmul _ _ δ fun n i => (k.2 n (mem_Icc.1 i)).2).trans_eq (by simp))
  have middle := abut (M := M') δ0 beds ((cover.and lens).mono fun _ k => ⟨k.1.1, fun n i => add_le_add (k.2 n (mem_Icc.2 i)).2 le_rfl⟩)
  have last := (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul univ _ _ fun p _ => move _ (.inr ⟨p, rfl⟩))
  rw [sum_sub_distrib, abs_sub_comm, card_univ, nsmul_eq_mul] at last
  refine (abs_sub_le ..).trans ((add_le_add (move τ (.inl rfl)) ((abs_sub_le ..).trans (add_le_add middle last))).trans ?_)
  have total : (5 * C + 2 * (Fintype.card ι + 1) * J ^ 2) * δ = D * (b.S.tuple.cellKoszulLength c X Y + σ) := by rw [← eD, ← eδ]; ring
  linarith only [total, slack, mul_le_mul_of_nonneg_right unit.2 (mul_nonneg C0 δ0.le)]

set_option maxHeartbeats 2000000 in
variable (d) in
theorem exists_whole (κ : Type) [Fintype κ] [Nonempty κ] (N₁ N₂ o G J : ℕ) : ∀ᶠ T : ℕ in atTop, ∀ᶠ o₀ : ℕ in atTop, ∃ (L : ℕ) (D : ℝ),
    ∀ C ≥ 1, ∀ α > 0, ∃ α' > 0, ∃ ε₀ > 0, ∀ η > 0, ∀ (N : ℕ) [NeZero N],
    ∀ᶠ tol in 𝓝[>] 0, ∀ (ι : Type) [Finite ι], ∀ᶠ count : ℕ in atTop, ∀ {B : Ground} {P ν : Type} [Limit.Divisors P] {W W' M j β : ℕ} {𝕏 : Model P d} {H} {A : B.Tame tripleUltrafilter} {h}
    {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {b : ν → Bundle N W H A h f} {terms 𝓨 𝓩 V Q 𝓞 𝓕 w q Z K} {Good : κ → _} {ω : κ → ℝ → ℝ} {ε E : ℝ}
    {g : ν → κ → Deg H} {depth : ν → ℕ} {t : ν → ∀ c : B.Cell tripleUltrafilter, c.Sub → c.Sub → ℝ} (tail : ∀ l, (b l).Tail (T + o₀) W') (O : ν → ∀ c, CellChoice f c)
    (read : ∀ l c, ((tail l).S.weak (O l c)).FiniteModuleReading (J + 2 * d + 2)) (τ : ν → ∀ 𝕋, Rays.Rank (X := 𝕏) H 𝕋), Setting b terms 𝓨 𝓩 V Q 𝓞 𝓕 w q Z K β D →
    (L ≤ M ∧ L ≤ W ∧ N ≤ W) ∧ (J ≤ W' ∧ N ≤ W') ∧ j ≤ J ∧ ε ∈ Set.Icc 0 ε₀ ∧ 1 ≤ E →
    (∀ p, (∀ B, 0 < ω p B) ∧ Rays.Likens ι (Robustness.Degrees.coords d N₁ N₂) 𝓕 w q Z K (fun m => β * (m + 1)) J j o T (T + T : ℕ) ε C η α' (ω p) (Good p)) →
    (∀ l, (∀ p, Rays.IsLow (b l).Θ.𝔹.h (g l p) G) ∧ Cvx ((b l).Θ.𝔹.h - w)) →
    (∀ l ∈ terms, ∀ 𝕋 ∈ Set.range (O l · |>.𝕋), letI Φ m := (b l).Θ.D.h m - (b l).Θ.𝔹.h; Strong.Spreads Good (fun _ => K (depth l)) (fun m => β * (m + 1)) J ε (b l).Θ.𝔹.h Φ (g l) 𝕋 (τ l 𝕋) ∧
      ∀ ρ, (ρ = τ l 𝕋 ∨ ∃ p, Good p (b l).Θ.𝔹.h Φ (g l p) 𝕋 ρ) → IsRank (hyperfilter ℕ) (L := fun i => Robustness.Values.stage (𝕋 i) ((b l).Θ.D.ample i) (Rays.bare 𝕏.self H)) J ρ) →
    (∀ l ∈ terms, ∀ᶠ m in hyperfilter ℕ, letI e := (β * (m + 1)) • K (depth l); Transport.AreSmall 𝕏.self {e.1} ((J : ℝ)⁻¹ • (b l).Θ.D.h m) ∧ Cvx ((b l).Θ.D.h m + e)) →
    (∀ l ∈ terms, ∀ c, (O l c).IsUsual ∧ Nonempty (((b l).S.weak (O l c)).FiniteModuleReading M) ∧
      ∀ X Y, E * t l c X Y = -τ l (O l c).𝕋 ((read l c).mod ((tail l).S.sub (O l c) Y) ((tail l).S.sub (O l c) X))) → ∀ k r,
    ∃ (pole : Fin count → Deg H) (a : ν → Fin count → Op A.L), (∀ i, ∃ Z ∈ 𝓩, ∃ x ≥ (0 : ℝ), x • Z = pole i) ∧ (∀ l i, a l i ∈ (V l).ops ∧ Lies B.sites (a l i)) ∧
      (∀ l ∈ terms, ∀ i, (b l).F.IsFraction (b l).p {0, pole i} (a l i)) ∧ ∀ some : Finset ν, ↑some ⊆ terms → Decide A V t a tol α k some r := by
  refine (exists_compared d N₁ N₂ o G J).mono fun T all => all.mono fun o₀ => Exists₂.imp fun L _ main C C1 α α0 => ?_
  have k0 : (0 : ℝ) < Fintype.card κ := mod_cast Fintype.card_pos
  obtain ⟨α', a0, ε₁, e1, main⟩ := main C C1 (α / 2 / Fintype.card κ) (by positivity)
  have tiny (c : ℝ) := (((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))).eventually_le_const (show 0 < α / 8 by positivity)
  obtain ⟨ε₀, slight, ⟨e0, one⟩, -, less⟩ := ((tiny ((Fintype.card κ + 1) * J ^ 2)).and (Eventually.and (Ioc_mem_nhdsGT one_pos) (Ioc_mem_nhdsGT e1))).exists
  refine ⟨α', a0, ε₀, e0, fun η η0 N _ => ?_⟩
  obtain ⟨D, D0, near⟩ := exists_ranksNearlyAgree d N J κ (C := (Fintype.card κ + 1) * J ^ 2) (by positivity)
  filter_upwards [main η η0 N, tiny D] with tol main solutionsNearlyGenerate₂ ι _
  obtain ⟨n, main, n0⟩ := ((main ι).and (eventually_gt_atTop 0)).exists
  refine (eventually_ge_atTop (Fintype.card (κ × Fin n))).mono fun count many => ?_
  obtain ⟨list, onto⟩ : ∃ e : Fin count → κ × Fin n, Function.Surjective e := have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
    (Function.Embedding.nonempty_of_card_le (many.trans (Fintype.card_fin _).ge)).elim fun i => ⟨_, Function.invFun_surjective i.injective⟩
  rintro B P ν _ W W' M j β 𝕏 H A h f _ _ b terms 𝓨 𝓩 V Q 𝓞 𝓕 w q Z K Good ω ε E g depth t tail O read τ S ⟨rows, rows', short, small, E1⟩ likens offsets tests equations each k r
  rw [Nat.cast_add, ← two_mul] at likens
  choose! _ ρ good abut using fun l i 𝕋 m => (tests l i 𝕋 m).1
  choose Y mem x x0 a ops fraction decides using fun p => main (g := (g · p)) tail O read (ρ · · p) S ⟨rows, ⟨by omega, rows'⟩, short, ⟨small.1, small.2.trans less⟩, (likens p).1⟩ (likens p).2
    (fun l => (offsets l).imp_left (· p)) (fun l i c => ⟨(each l i c).1, (each l i c).2.1, good l i _ ⟨c, rfl⟩ p, (tests l i _ ⟨c, rfl⟩).2 _ (.inr ⟨p, good l i _ ⟨c, rfl⟩ p⟩)⟩) k r
  refine ⟨fun i => x (list i).1 • Y (list i).1, fun l i => a (list i).1 l (list i).2, fun _ => ⟨_, mem _, _, x0 _, rfl⟩, fun l _ => ops _ l _, fun l i _ => fraction _ l i _, fun some sub => ?_⟩
  intro I κ' _ _
  have sum : Decide A V (fun l c X Y => ∑ p, -ρ l (O l c).𝕋 p ((read l c).mod ((tail l).S.sub (O l c) Y) ((tail l).S.sub (O l c) X))) (fun l i => a (list i).1 l (list i).2) tol
      (Fintype.card κ * (α / 2 / Fintype.card κ)) k some r := by intro _ _ _ _; exact Decide.sum (fun p => @decides p some sub) onto
  refine Decide.near (β := α) (t' := t) (x := D) (y := (Fintype.card κ + 1) * J ^ 2 * ε) (E := E) @sum
    ⟨D0, mul_nonneg (by positivity) small.1, one_pos.trans_le E1⟩ (fun l i c X Y x y le => ?_)
    (by rw [mul_div_cancel₀ _ k0.ne']; grw [small.2, ← E1]; linarith only [slight, solutionsNearlyGenerate₂])
  replace i := sub i
  have less {X} (x : (V l).IsTrue c X) : (b l).S.tuple.IsTrue c X := x.imp fun _ => .imp_right (.imp_right (.imp_right fun k a i => k a ((S.tuple l).1 i)))
  rw [(each l i c).2.2, sum_neg_distrib, neg_sub_neg, abs_sub_comm]
  refine (near ⟨(tail l).S⟩ (read l c) (E := fun m => (β * (m + 1)) • K (depth l)) (ρ := ρ l _) (by simpa only [add_sub_cancel] using abut l i (O l c).𝕋 ⟨c, rfl⟩) rows' ⟨small.1, small.2.trans one⟩
    (fun _ k => (tests l i _ ⟨c, rfl⟩).2 _ (k.imp_right (by rintro ⟨p, rfl⟩; exact ⟨p, good l i _ ⟨c, rfl⟩ p⟩)))
    (((equations l i).and ((S.kills _).2 l i c)).mono fun _ k => ⟨k.1.1, nsmul_nonneg (S.kills _).1 _, k.1.2, k.2⟩) (less x) (less y) le).trans_eq ?_
  rw [excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (show limit X ≤ limit Y from ultralimit_mono₄ (.of_forall le))]; simp only [Tuple.cellKoszulLength, ← (S.tuple l).2]; rfl

end FormsAsCovers.Summit.Prime.Inner.Folding
