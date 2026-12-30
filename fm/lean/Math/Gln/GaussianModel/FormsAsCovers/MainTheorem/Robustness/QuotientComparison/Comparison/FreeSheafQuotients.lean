import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.InheritedRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Comparison.ConversionTestComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Moduli.Existence

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory GaussianFoundations QuaternionForms RamanujanBound Ram Filter Topology Robustness Set
open Grand.Variety (ev)
open GaussianFoundations.Laurent hiding reach
open Summit.Model (dim)
open Summit.Model.Over (mul)
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths ex)
open Products.GradedSubmodules (quot)
open Transport (IsAmple ground fixed)
open Robustness.Covers (Cvx)
open Robustness.Link (PolarisationComparisonData PolarisedCircleProduct ShiftRepresentation)
open Robustness.Exact (plan)
open Robustness.Compare

variable {P J : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {δ : ℝ}

theorem exists_spots [NeZero d] [Fact (X.IsBig H)] {k p Z : Deg H} {C : ℝ} {O : Set (Deg H)} (count : O.Countable) (am : IsAmple (Y.all.rich H) k) (cv : Cvx Z ∧ Cvx p ∧ Cvx (k - p)) (pos : 0 < C)
    (le : Z.1 ∈ Icc 0 (C • H.1)) : ∃ Δ : Set (Deg H), Δ.Countable ∧ ∀ u ∈ O, ∀ (b : ℝ) (x r : ℚ) (L : ℕ), Cvx (u + b • Z) → Cvx (k - (u + b • Z)) → (x : ℝ) ∈ Icc 2 (L - 1 : ℝ) →
      (r : ℝ) ∈ Icc 0 (1 / 2) → IsSpot (Δ := Δ) (p := k) (K := L) ((x : ℝ) • k + u - (r : ℝ) • p + b • Z) := by
  refine (exists_under (p := k) (count.image2 (countable_univ (α := ℚ × ℚ)) fun u x => (x.1 : ℝ) • k + u - (x.2 : ℝ) • p) cv.1 pos le).imp fun Δ => .imp_right fun h u m b x r L low high i j => ?_
  have ck : Cvx k := am.nef
  have : Weak.ample H ((x : ℝ) • k + u - (r : ℝ) • p + b • Z - k) := by
    convert (Weak.ample H).add (am.smul (show 0 < (x - 1 - r : ℝ) by linarith [i.1, j.2])) (low.add (cv.2.2.smul j.1)) using 1; module
  exact ⟨h _ ⟨u, m, (x, r), trivial, rfl⟩ b (Weak.isConvex_of_ample this), this, show Cvx _ from (((ck.smul (sub_nonneg.2 i.2)).add high).add (cv.2.1.smul j.1)).congr⟩

variable (T : PolarisedCircleProduct Y H H') {F : Y.Mod H} (U : ∀ a, Submodule Y.Cᵐᵒᵖ (F.obj a))

structure PreservesAfterTwoSteps (k p : Deg H') (θ x : ℝ) (a b : Deg H') (f : X.line.F) : Prop where
  respects_ratio : RespectsRatios (T.mid p) θ (.ofReal x) (T.fn (ground Y.line (ev f))) (U (T.mid (a + k + k))) (U (T.mid (b + k + k)))
  ratio : ∃ r : ℚ, (r : ℝ) ∈ Ico 0 θ ∧ ∃ e σ q, Covers.IsRatio p r (b - a) e (ground X.line.self f) σ q

variable {T U} in
theorem PreservesAfterTwoSteps.bears {k p θ x a b f} (h : PreservesAfterTwoSteps T U k p θ x a b f) :
    Bears (𝕋 := rooted Y.line) (M := ((lined T).obj F).twist k) (fun a => T.part (U (T.mid (a + k)))) p θ x (a + k) (b + k) f := by
  refine ⟨?_, by rw [add_sub_add_right_eq_sub]; exact h.ratio⟩
  refine (respects_ratio_twist (M := (lined T).obj F) (t := k) (a := a + k) (b := b + k)).2 ?_
  rw [show ev (ground X.line.self f) = ground _ (ev f) from (Grand.Variety.map_ev ((Laurent.UltraPower.diag _).comp ((Laurent.UltraPower.diag _).comp X.line.self.change.hom)) f).symm]
  exact respects_ratio_res (T.respects_ratio_part h.respects_ratio)

structure Fits [HasLengths F] {V} (A : PolarisationComparisonData X.line H' V δ) (S : Bool → Products.GradedSubmodules F) (φ : ℝ → J → X.line.F) (x₀ : ℝ → X.line.F) (N K : ℕ) (C η ε : ℝ) : Prop where
  rows : ∀ u ∈ offsets A, ∀ x ∈ grid N, ∀ j, ∃ y : Fin (d + 1) → Subring.center Y.Ring, (∀ i, (y i).1 ∈ Y.all.sec (T.mid A.k)) ∧ ∀ i ∈ Finset.Icc 1 K,
    letI a := i • T.mid A.k + T.mid (x • A.k + u); Robustness.Link.rowKoszulLength (quot (S j)) y (T.mid A.k) a ≤ .ofReal ε ∧ dim (quot (S j)) a ≤ 1
  size (j : Bool) : ∀ n ∈ Icc 1 N, letI a := n • A.k + A.k + A.k; C * dim (quot (S j)) (T.mid a) ≤ 1 ∧
    ∀ z : Deg H', z.1 ∈ A.𝒵 → 0 ≤ z.1 ∧ Weak.ample H' (1 • A.k + z) ∧ mul (quot (S j)) (T.mid a) (T.mid (a + z)) 1 = 0
  scalar : ∀ t ∈ (plan (d + 1)).steps, ev (x₀ t) = x₀ t ∧ ∀ Y : X.line.Over, fixed Y (x₀ t) ∈ Subring.center _ ∧ fixed Y (x₀ t) ∈ Y.all.sec ↑(t • A.e) ∧
    ∀ i, fixed Y (φ t i * x₀ t) ∈ Y.all.sec ↑(t • A.k)
  onto : ∀ t ∈ (plan (d + 1)).steps, ∃ z ∈ Y.all.sec (T.mid (t • A.e)), Y.fn z = T.fn (ground Y.line (x₀ t)) ∧ ∀ j, ∀ n ∈ Icc 1 N, letI b := T.mid (n • A.k + t • A.e + A.k + A.k)
    2 * Summit.Model.Over.loss (quot (S j)) (T.mid (n • A.k + A.k + A.k)) b z + |breadth (t • A.e)| / T.L * dim (quot (S j)) b ≤ η
  const (a : Deg H) (c : ℕ → _) : (∀ n, Lies (.range TestsBoundedBy.odd ∪ TestsBoundedBy.even '' .range (A.sites.trans TestsBoundedBy.even)) (c n)) → ∀ v ∈ U a, mul F a a (Y.const c) v ∈ U a
  kept : ∀ x ∈ grid N, ∀ a ∈ [A.g, A.g + A.q], ∀ b ∈ Icc (0 : ℝ) 1, letI c := x • A.k + (a + b • A.Z)
    IsNearIsoToQuotients ⊤ (U (T.mid (c + A.k + A.k))) (S · |>.1 _) (.ofReal η) ∧ ∀ t ∈ (plan (d + 1)).steps, ∀ i, PreservesAfterTwoSteps T U A.k A.p A.θ' η c (c + t • A.k) (φ t i * x₀ t)
  base : ∀ x ∈ grid N, ∀ a ∈ [A.g, A.g + A.q], ∀ b ∈ Icc (0 : ℝ) 1, ∀ b' ∈ Icc 0 1, b ≤ b' → ∀ δ > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ f in A.𝓕 (b' - b),
    PreservesAfterTwoSteps T U A.k A.p θ δ (x • A.k + (a + b • A.Z)) (x • A.k + (a + b' • A.Z)) (move A.sites f)
  letters : ∀ x ∈ grid N, ∀ f ∈ A.S, ∀ b ∈ Icc (0 : ℝ) 1, PreservesAfterTwoSteps T U A.k A.p A.θ' η (x • A.k + (A.g + b • A.Z)) (x • A.k + (A.g + A.q + b • A.Z)) (move A.taken f)

structure IsPlaced {V} (A : PolarisationComparisonData X.line H' V δ) (L : ℕ) (ε : ℝ) : Prop where
  eff : ∃ δ > (0 : ℝ), δ • H'.1 ≤ A.k.1
  base : Cvx A.Z ∧ ∃ C > (0 : ℝ), A.Z.1 ∈ Icc 0 (C • H'.1)
  trim : ∀ u ∈ offsets A, Cvx u ∧ Cvx (A.k - u) ∧ ∀ x ∈ Icc (1 : ℝ) L, IsTrim ε (x • A.k + u)

theorem IsSheet.quot {h r c} (f : IsSheet F h r c) (S : Products.GradedSubmodules F) (a : Deg H) : Summit.Model.Over.IsOver (quot S) a ∧ Robustness.Link.tame (quot S) a = ⊤ :=
  have s := (S.1 a).mkQ_surjective
  ⟨(f.rows a).1.quot (Products.GradedSubmodules.proj S) (Rk.eq_zero fun v _ => s v), Robustness.Link.tame_of_onto (Products.GradedSubmodules.proj S) (f.rows a).2 s⟩

section

variable {R : Type} [Ring R] {M N : GrMod (Y.all.deg H) (ModuleCat.{0} R)}

theorem twist_ker (u : M ⟶ N) (k a) : (((GrMod.twistF _ _ k).map u).app a).hom.ker = (u.app (a + k)).hom.ker := rfl

theorem twist_kills {a z x} (k) (h : M.act (a + k) (a + k + z) x = 0) : (M.twist k).act a (a + z) x = 0 := by rwa [add_right_comm] at h

end

theorem ex_map_of_onto {K V W : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] {g : V →ₗ[Kᵐᵒᵖ] W} {I η} (s : Function.Surjective g) (z : 0 ≤ η)
    (l : Rk ⊤ (I ⊔ g.ker) ≤ .ofReal η) : ex ⊤ (I.map g) ≤ η := ENNReal.toReal_le_of_le_ofReal z <| by
  rwa [← LinearMap.range_eq_top.2 s, ← Submodule.map_top, Rk.map_left, Submodule.comap_map_eq]

theorem ker_proj (S : Products.GradedSubmodules F) (a) : (((lined T).map (Products.GradedSubmodules.proj S)).app a).hom.ker = T.part (S.1 (T.mid a)) := by
  rw [ker_lined, show ((Products.GradedSubmodules.proj S).app (T.mid a)).hom.ker = S.1 (T.mid a) from (S.1 _).ker_mkQ]

theorem grid_rat {N x} (h : x ∈ grid N) : ∃ q : ℚ, q = x := let ⟨z, e⟩ := h.2; ⟨z / N, by simpa [div_eq_mul_inv] using e⟩

set_option maxHeartbeats 2400000 in
variable (d) in
theorem exists_aims (N : ℕ) : ∃ K L : ℕ, ∀ η > 0, ∃ ε > 0, ∃ ζ > 0, ∀ B, ∃ u ∈ Ioc (0 : ℝ) 1, ∃ m > 0, ∀ {P J : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} [Fact (X.line.IsBig H'.1)]
    {V δ} {A : PolarisationComparisonData X.line H' V δ} {h : Deg H} (s : SmallSlopeLinePolarisation h A.k (K + (N + 1)) ζ) (T : ShiftRepresentation Y) {F : Y.Mod H} [HasLengths F] {r c C x₀}
    {U : ∀ a, Submodule Y.Cᵐᵒᵖ (F.obj a)} {S : Bool → Products.GradedSubmodules F} {φ : ℝ → J → _}, IsAmple (Y.all.rich H) h →
    IsSheet F h r c → Summit.Model.Over.IsRegular F → r * X.vol h = B → 0 ≤ C → IsPlaced A L (ζ * s.L) → Fits (s.toCircleProduct T) U A S φ x₀ N K C η ε →
    ∃ (Δ I : _) (D : Deck (𝕋 := rooted Y.line) (M := ((lined (s.toCircleProduct T)).obj F).twist A.k) L A.k (u • A.k - A.k) η m Δ I),
      D.Aims (W := fun j => ((lined (s.toCircleProduct T)).obj (quot (S j))).twist A.k) A (fun j => (GrMod.twistF (X.line.self.all.deg H') (ModuleCat.{0} Y.line.Cᵐᵒᵖ) A.k).map ((lined (s.toCircleProduct T)).map (Products.GradedSubmodules.proj (S j))))
        (fun a => (s.toCircleProduct T).part (M := F) (a := a + A.k) (U ((s.toCircleProduct T).mid (a + A.k)))) φ x₀ N C := by
  obtain ⟨n₀, flaws⟩ := exists_offset (d + 1) (d + 1)
  obtain ⟨L, long⟩ := exists_nat_ge (N + Values.margin (d + 1) + 4 : ℝ)
  refine ⟨2 * (Values.margin (d + 1) + 2) + n₀, L, fun η η0 => ?_⟩
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt η0 (n₀ * 2)
  obtain ⟨ζ, ζ0, less, tiny⟩ : ∃ ζ > 0, ζ ≤ ε ∧ ζ ≤ η / 2 := ⟨_, by positivity, inf_le_left, inf_le_right⟩
  refine ⟨ε, ε0, ζ, ζ0, fun B => ?_⟩
  obtain ⟨u, u0, m, m0, deck⟩ := exists_free_deck (d + 1) L ((2 + (2 * d + 2)) ^ d * B) η0
  refine ⟨u, u0, m, m0, fun {P J _ X Y H H'} _ V δ A h s T F _ r c C x₀ U S φ ah f reg rank C0 placed fits => ?_⟩
  subst rank
  have := f.space
  have mid := (s.mid_eq T).1
  have cv : Cvx h := ah.nef
  have m0 : (0 : ℝ) ≤ Values.margin (d + 1) := Nat.cast_nonneg _
  have plain j := f.quot (S j)
  have len {M : Y.Mod H} (k : ∀ a, Summit.Model.Over.IsOver M a ∧ Robustness.Link.tame M a = ⊤) a : dim ((s.toCircleProduct T).times M) a ≤ dim M ((s.toCircleProduct T).mid a) := by
    rw [Robustness.Link.dim_turn, PolarisedCircleProduct.dim_long _ (k _).1 (k _).2]; exact mul_le_of_le_one_left Summit.Model.dim_nonneg Robustness.Link.width_mem.2
  obtain ⟨w, y, div, same⟩ := exists_axes (A.isAmple X.line.self) Y.line
  obtain ⟨cZ, _, pos, bound⟩ := placed.base
  obtain ⟨Δ, count, spots⟩ := exists_spots (O := insert 0 ({a | a ∈ [A.g, A.g + A.q]} ∪ range fun q : ℚ => (q : ℝ) • A.e)) (p := A.p)
    (((List.finite_toSet _).countable.union (countable_range _)).insert 0) (A.isAmple Y.line) ⟨cZ, (A.ample Y.line).nef, (A.dom Y.line).2⟩ pos bound
  replace spots {u} (i : u ∈ offsets A) (x r : ℚ) (k : (x : ℝ) ∈ Icc 2 (L - 1 : ℝ)) (l : (r : ℝ) ∈ Icc 0 (1 / 2)) {a} (e : (x : ℝ) • A.k + u - (r : ℝ) • A.p = a) : IsSpot (Δ := Δ) (p := A.k) (K := L) a := by
    obtain ⟨low, high, -⟩ := placed.trim u i
    obtain ⟨v, o, b, rfl⟩ : ∃ v ∈ insert 0 ({a | a ∈ [A.g, A.g + A.q]} ∪ range fun q : ℚ => (q : ℝ) • A.e), ∃ b : ℝ, u = v + b • A.Z := by
      obtain rfl | ⟨a, i, b, -, e⟩ | ⟨t, i, rfl⟩ := i
      exacts [⟨0, .inl rfl, 0, by module⟩, ⟨a, .inr (.inl i), b, e⟩, ⟨t • A.e, .inr (.inr (((plan _).rational t i).imp fun _ => congrArg (· • A.e))), 0, by module⟩]
    exact (congrArg (IsSpot L · A.k Δ) (by rw [← e]; module)).mp (spots v o b x r L low high k l)
  obtain ⟨D, rfl, lies⟩ := deck (Y := Y.line) (M := (s.toCircleProduct T).times F) (A.isAmple _) placed.eff (fun K => let ⟨ω, lim, k⟩ := f.exists_modulus cv K
    ⟨_, by simpa using lim.const_mul 2, Robustness.Link.HasModulus.times (ω := ω) _ (mid.symm ▸ k) (fun a _ => f.rows a)
      ((le_mul_of_one_le_left (breadth_nonneg s.nef) (Nat.one_le_cast.2 (by omega))).trans s.short)⟩) (fun a _ => ((s.toCircleProduct T).isOver_times (f.rows _).1 (f.rows _).2).2)
    (fun a v k => Robustness.Link.kernels_turn.2 ((s.toCircleProduct T).kernels_long (f.rows _).1.finite k (f.kernels _ _))) (fun x i => (len f.rows _).trans (by
      rw [map_add, map_smul, mid]; exact f.dim_le cv zero_le_two ((cv.smul (one_half_pos.le.trans i.1)).add cv) (cv.smul (sub_nonneg.2 i.2)).congr)) count w
  clear deck
  have full {u x b} (i : u ∈ offsets A) (k : x ∈ Icc 1 (L - 2 : ℝ)) (e : A.k + (x • A.k + u) = b) (j)
      (size : dim (quot (S j)) ((s.toCircleProduct T).mid b) ≤ 1) {U} (keeps : ∀ c, U ≤ Submodule.comap (Robustness.Link.onRow F ((s.toCircleProduct T).mid b) c) U) :
      Rk ⊤ ((s.toCircleProduct T).part U ⊓ (Products.GradedSubmodules.map (𝟙 ((lined (s.toCircleProduct T)).obj F)) (Products.GradedSubmodules.gen (a := A.k) ⊤)).1 b ⊔ (s.toCircleProduct T).part ((S j).1 _)) ≤ .ofReal η + Rk ⊤ (U ⊔ (S j).1 _) := by
    obtain ⟨low, high, trim⟩ := placed.trim u i
    have x0 := one_pos.trans_le k.1
    have cu : Cvx ((s.toCircleProduct T).mid u) := Summit.Line.isConvex_middle low
    refine (Rk.anti_right (sup_le_sup_right (inf_le_inf_left _ (Submodule.map_id _).ge) _)).trans ((gen_lined (s.toCircleProduct T) (f.rows · |>.2) reg (by simpa using ((placed.trim 0 (.inl rfl)).2.2 1 ⟨le_rfl, by linarith only [k.1, k.2]⟩).pos)
      (mid.symm ▸ ah) ((s.nef.smul x0.le).add low) (by rw [map_add, map_smul, mid]; exact (ah.smul x0).add cu) ζ0 (trim x ⟨k.1, by linarith only [k.2]⟩) e
      fun c => ⟨keeps c, (S j).2 _ _ _⟩).trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl))
    exact (mul_le_of_le_one_right (by positivity) ((congrArg ENNReal.toReal (Rk.top_bot_quotient _)).ge.trans size)).trans (by linarith only [tiny])
  have light {u x} (i : u ∈ offsets A) (k : x ∈ grid N) j (n : ℕ) (l : n ∈ Icc 1 (1 + Values.margin (d + 1))) {b} (e : (n + 1) • A.k + (x • A.k + u) = b) : dim (quot (S j)) ((s.toCircleProduct T).mid b) ≤ 1 := by
    rw [← e, map_add, map_nsmul]; exact ((fits.rows u i x k j).choose_spec.2 (n + 1) (Finset.mem_Icc.2 (by have := l.2; omega))).2
  have ker j a := (twist_ker ((lined (s.toCircleProduct T)).map (Products.GradedSubmodules.proj (S j))) A.k a).trans (ker_proj (s.toCircleProduct T) (S j) (a + A.k))
  refine ⟨Δ, _, D, fun u i => ⟨(placed.trim u i).1, fun x k n l => ?_⟩, fun j n i => ?_, fits.scalar, fun t i j n k => ?_, fun {a} g => ?_, fun x k a i b l => ?_,
    fun x k a i b l b' l' le δ z => (fits.base x k a i b l b' l' le δ z).mono fun _ h => h.mono fun _ => PreservesAfterTwoSteps.bears, fun x k f i b l => (fits.letters x k f i b l).bears⟩
  · obtain ⟨x, rfl⟩ := grid_rat k
    have n1 : (1 : ℝ) ≤ n := mod_cast l.1; have n2 : (n : ℝ) ≤ 1 + Values.margin (d + 1) := mod_cast l.2
    obtain ⟨x1, x2⟩ := k.1
    refine ⟨fun r z => spots i (n + x) r (by push_cast; constructor <;> linarith only [n1, n2, x1, x2, long]) z (by push_cast; module), fun j => ?_, fun j => ?_, fun j => ?_⟩
    · obtain ⟨⟨z, deg, good⟩, low, high, -⟩ := And.intro (fits.rows u i x k j) (placed.trim u i)
      rw [mid] at deg good
      refine (Products.Rough.submoduleKoszulLength_twist (M := (lined (s.toCircleProduct T)).obj (quot (S j))) (Z := ⊤)).trans_le ((ENNReal.ofReal_le_ofReal_iff η0.le).1 ?_)
      rw [same ((s.toCircleProduct T).times (quot (S j))), add_right_comm (n • A.k), ← succ_nsmul A.k]
      refine (flaws (o := (x : ℝ) • A.k + u) s T le_rfl ((s.nef.smul (zero_le_one.trans x1)).add low) ((s.nef.smul (sub_nonneg.2 x2)).add high).congr (plain j) deg div good (n + 1) (by simp)
        (by have := l.2; omega)).trans ?_
      rw [mul_one, ← ENNReal.ofReal_add ε0.le ζ0.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n₀.cast_nonneg]
      exact ENNReal.ofReal_le_ofReal (by grw [less]; linarith only [small])
    · have := full (x := n + x) (b := n • A.k + ((x : ℝ) • A.k + u) + A.k) i (by constructor <;> linarith only [n1, n2, x1, x2, long]) (by module) j (light i k j n l (by module))
        (U := ⊤) fun _ => le_top
      rw [top_sup_eq, Rk.self, add_zero, ← ker j (n • A.k + ((x : ℝ) • A.k + u))] at this
      exact ex_map_of_onto ((s.toCircleProduct T).map_onto (Products.GradedSubmodules.proj (S j)) (f.rows _).2 (Submodule.mkQ_surjective _)) η0.le ((Rk.anti_right (sup_le_sup_right inf_le_right _)).trans this)
    rw [ker, show range TestsBoundedBy.odd = (TestsBoundedBy.even '' range (Function.Embedding.refl Site))ᶜ from Set.ext fun t => by
      obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp]
    exact lies _ (by convert (Weak.ample H').add ((A.isAmple Y.line).smul (one_pos.trans_le x1)) ((s.nef.smul n.cast_nonneg).add (placed.trim u i).1) using 1; module)
      fun c => part_const _ fun v m => (S j).2 _ _ _ m
  · refine ⟨(mul_le_mul_of_nonneg_left (len (plain j) _) C0).trans (fits.size j n i).1, fun z k => ?_⟩
    obtain ⟨pos, am, zero⟩ := (fits.size j n i).2 z k
    exact ⟨am, twist_kills A.k (kills_lined (s.toCircleProduct T) (M := quot (S j)) (a := n • A.k + A.k + A.k) pos zero)⟩
  · obtain ⟨z, mem, eq, loss⟩ := fits.onto t i
    have := loss_lined (s.toCircleProduct T) (a := n • A.k + A.k + A.k) (b := n • A.k + t • A.e + A.k + A.k) (v := t • A.e) (plain j) (by module) ((fits.scalar t i).2 _).2.1 mem eq (loss j n k)
    exact this
  · rw [← range_comp]
    refine lies (A.sites.trans TestsBoundedBy.even) g fun c => part_const _ (fits.const _ _ fun n => ?_)
    exact (Values.lies_move ((QuaternionForms.lies_move _ (Nominal.lies _)).mono (image_subset_range ..))).mono subset_union_right
  obtain ⟨x, rfl⟩ := grid_rat k
  obtain ⟨⟨x1, x2⟩, ties, kept⟩ := And.intro k.1 (fits.kept x k a i b l)
  have off : a + b • A.Z ∈ offsets A := .inr (.inl ⟨a, i, b, l, rfl⟩)
  refine ⟨?_, fun j => ?_, fun t n => ⟨?_, (kept t n · |>.bears)⟩⟩
  · simp only [ker]
    refine (s.toCircleProduct T).ties_top_part_of_mul_const_mem ties (f.rows _).2 (forall_mem_insert.2 ⟨fits.const _ _ fun _ => ?_, forall_mem_range.2 fun j v m => (S j).2 _ _ _ m⟩)
    exact ((Laurent.UltraPower.diag _).lies_iff.2 (Grand.Variety.lies_range_odd_oddEmbedding _)).mono subset_union_left
  · rw [ker]
    have := full (x := x + 1) (b := (x : ℝ) • A.k + (a + b • A.Z) + A.k + A.k) off (by constructor <;> linarith only [x1, x2, long, m0]) (by module) j (light off k j 1 (by simp) (by module))
      (U := U _) fun c => fits.const _ (Robustness.Link.oddConst Y c) fun _ => ((UltraPower.diag _).lies_iff.2 (Grand.Variety.lies_range_odd_oddEmbedding _)).mono subset_union_left
    have near := (ties j).1
    rw [Transport.Frame.gauge_eq, inf_top_eq] at near
    replace this := this.trans (add_le_add le_rfl near)
    exact this
  obtain ⟨⟨t0, t1⟩, t, rfl⟩ := And.intro ((plan _).steps_mem t n) ((plan _).rational t n)
  exact spots off (x + t + 1) 0 (by push_cast; constructor <;> linarith only [t0, t1, (plan (d + 1)).le, x1, x2, long, m0]) (by simp) (by push_cast; module)

end FormsAsCovers.Summit.Prime.StrongRankDescent
