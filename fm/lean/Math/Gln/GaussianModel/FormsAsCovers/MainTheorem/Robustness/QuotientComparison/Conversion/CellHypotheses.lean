import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.FirstConversion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.CellData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.Descent

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory GaussianFoundations QuaternionForms RamanujanBound Ram Filter Topology Robustness Set
open Grand.Variety (ev)
open GaussianFoundations.Laurent hiding reach
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths ex dm)
open Transport (IsAmple ground fixed)
open Robustness.Covers (Cvx)
open Robustness.Link (PolarisationComparisonData PolarisedCircleProduct IsSubst sections tendsto_move)
open Robustness.Exact (plan)
open Robustness.Compare

variable {P J : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {δ : ℝ} {V : P × ℝ → ℝ}

structure Orders (T : PolarisedCircleProduct Y H H') (A : PolarisationComparisonData X.line H' V δ) (ψ : X.line.F →+* X.F) (O : Order X H) (φ : ℝ → J → X.line.F) (x₀ : ℝ → X.line.F) (N K : ℕ) (η : ℝ) : Prop where
  mid : O.k = T.mid A.k ∧ O.p = T.mid A.p ∧ O.Z = T.mid A.Z
  eff : (∃ δ > (0 : ℝ), δ • H'.1 ≤ A.k.1) ∧ (∃ δ > (0 : ℝ), δ • H'.1 ≤ A.p.1) ∧ ∃ c > (0 : ℝ), c • X.line.first ≤ H'.1
  bounded : Cvx A.Z ∧ ∃ C > (0 : ℝ), A.Z.1 ∈ Icc 0 (C • H'.1)
  rows : ∀ u ∈ offsets A, Cvx u ∧ Cvx (A.k - u) ∧ ∀ x ∈ grid N, ∀ n ≤ K + Values.margin d + 3, ∀ t ∈ insert 0 (plan (d + 1)).steps, T.mid ((n + x + t + 2) • A.k + u) ∈ O.rows
  kills (z : Deg H') : z.1 ∈ A.𝒵 → 0 ≤ z.1 ∧ Weak.ample H' (1 • A.k + z) ∧ Weak.ample H (1 • T.mid A.k + T.mid z) ∧ T.mid z ∈ O.𝒵
  scalar : ∀ t ∈ (plan (d + 1)).steps, ev (x₀ t) = x₀ t ∧ ∀ Y : X.line.Over, fixed Y (x₀ t) ∈ Subring.center _ ∧ fixed Y (x₀ t) ∈ Y.all.sec ↑(t • A.e) ∧
    ∀ i, fixed Y (φ t i * x₀ t) ∈ Y.all.sec ↑(t • A.k)
  units : ∀ t ∈ (plan (d + 1)).steps, letI z := ψ (x₀ t); ev z = z ∧ (∀ Y : X.Over, fixed Y z ∈ Y.all.sec (T.mid (t • A.e))) ∧ |breadth (t • A.e)| / T.L ≤ η ∧ (T.mid (t • A.e), z) ∈ O.units
  apart : Disjoint O.taken (TestsBoundedBy.even '' (.range TestsBoundedBy.odd ∪ TestsBoundedBy.even '' .range (A.sites.trans TestsBoundedBy.even)))
  letters (D : Deg H') (f : X.line.F) : D = A.q ∧ f ∈ move A.taken '' A.S ∨ (∃ t ∈ (plan (d + 1)).steps, D = t • A.k ∧ ∃ i, f = φ t i * x₀ t) →
    (T.mid D, ev (ψ (ev f))) ∈ O.letters ∧ ∃ r : ℚ, (r : ℝ) ∈ Ico 0 A.θ' ∧ ∃ e σ q, Covers.IsRatio A.p r D e (ground X.line.self f) σ q
  base (b : ℝ) : A.𝓕 b ≤ sections X.line ↑(b • A.Z) ∧ ∀ᶠ f in A.𝓕 b, letI f := ev (ψ (ev (move A.sites f))); f ∈ O.base ∧ Lies O.takenᶜ f

omit [NeZero d] in
theorem respectsRatios_higher_row {K : Type} [OpField K] {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {a b k p : Deg H} {θ δ f U V} (h : RespectsRatios (M := M) (a := a + k) (b := b + k) p θ δ (ground Y (ev f)) U V) :
    RespectsRatios (M := M.twist k) (a := a) (b := b) p θ δ (ev (ground Y f)) U V := by
  rwa [respects_ratio_twist, show ev (ground Y f) = ground _ (ev f) from (Grand.Variety.map_ev ((UltraPower.diag _).comp ((UltraPower.diag _).comp Y.change.hom)) f).symm]

set_option maxHeartbeats 1000000 in
variable (d) in
theorem exists_powerCell_comparison_data (N K ℓ : ℕ) : ∃ L : ℕ, ∀ B, ∀ η > 0, ∃ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ m > 0, ∀ {P J : Type} [Divisors P] {X : Summit.Model P d} {H H'} [Fact (X.IsBig H.1)]
    {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {V δ C ψ O x₀} {φ : ℝ → J → _} (T : PolarisedCircleProduct 𝕋.base.flat H H') {A : PolarisationComparisonData X.line H' V δ} {W : Bool → _} [∀ j, HasLengths (W j)] (S : LatticeWithQuotients O 𝕋 W C η A.θ')
    (am : IsAmple (X.self.all.rich H) (T.mid A.k)), X.line.IsBig H' → IsSubst ψ → Orders T A ψ O φ x₀ N (K + ℓ) η →
    (∀ x ∈ Icc (1 / 2 : ℝ) 1, S.Γ.R.dim (x • O.k + O.k) ≤ B ∧ Values.Hall S.Γ.R (x • O.k + O.k) (θ • O.k) ω) →
    ∃ (Δ I : _) (D : Deck (M := S.M.twist (T.mid A.k)) L (T.mid A.k) ((θ / 2) • T.mid A.k - T.mid A.k) η m Δ I),
      Feeds (W := fun j => (W j).twist (T.mid A.k)) T A ψ ℓ (fun a => S.U (a + T.mid A.k)) D am (fun j => (GrMod.twistF _ _ (T.mid A.k)).map (S.g j)) φ x₀ N K C := by
  obtain ⟨L, long⟩ := exists_nat_ge ((K + ℓ + Values.margin d + 3 : ℕ) + N + 3 : ℝ)
  refine ⟨L, fun B η η0 => (exists_deck d L B η0).imp fun ω => .imp_right fun main => main.mono fun θ => .imp fun m => .imp_right fun main => ?_⟩
  rintro P J _ X H H' _ 𝕋 V δ C ψ ⟨k, p, Z, _, first, 𝒵, taken, base, letters, units⟩ x₀ φ T A W _ S am big sub O hall
  obtain ⟨rfl, rfl, rfl⟩ : k = T.mid A.k ∧ p = T.mid A.p ∧ Z = T.mid A.Z := O.mid
  have mid {a} (c : Cvx a) : Cvx (T.mid a) := Summit.Line.isConvex_middle c
  have polar x : H'.1 (x, 0) = H.1 x := congrFun T.polar x
  obtain ⟨cZ, c, pos, bound⟩ := O.bounded
  obtain ⟨Δ, count, spots⟩ := exists_spots (O := T.mid '' insert 0 ({a | a ∈ [A.g, A.g + A.q]} ∪ range fun q : ℚ => (q : ℝ) • A.e)) (p := T.mid A.p) (Z := T.mid A.Z)
    ((((List.finite_toSet _).countable.union (countable_range _)).insert 0).image _) am ⟨mid cZ, mid (a := A.p) (A.ample X.self.line).nef, mid (a := A.k - A.p) (A.dom X.self.line).2⟩ pos
    ⟨fun _ => bound.1 _, fun x => (bound.2 _).trans_eq (congrArg (c * ·) (polar x))⟩
  have spot {u x t} (i : u ∈ offsets A) (k : x ∈ grid N) (n : ℕ) (l : n ≤ K + ℓ + Values.margin d + 3) (s : t ∈ insert 0 (plan (d + 1)).steps) (a) (e : (n + x + t) • A.k + u = a) :
      T.mid a + T.mid A.k + T.mid A.k ∈ image2 (· + · • T.mid A.Z) (first : Set (Deg H)) (Icc (0 : ℝ) 1) ∧
        ∀ r : ℚ, (r : ℝ) ∈ Icc 0 (1 / 2) → IsSpot L (T.mid a + T.mid A.k - (r : ℝ) • T.mid A.p) (T.mid A.k) Δ := by
    obtain ⟨low, high, rows⟩ := O.rows u i
    refine ⟨mem_of_eq_of_mem (by rw [← e]; simp only [map_add, map_smul]; module) (rows x k n l t s), fun r z => ?_⟩
    obtain ⟨v, o, b, rfl⟩ : ∃ v ∈ insert 0 ({a | a ∈ [A.g, A.g + A.q]} ∪ range fun q : ℚ => (q : ℝ) • A.e), ∃ b : ℝ, u = v + b • A.Z := by
      obtain rfl | ⟨a, i, b, -, e⟩ | ⟨t, i, rfl⟩ := i
      exacts [⟨0, .inl rfl, 0, by module⟩, ⟨a, .inr (.inl i), b, e⟩, ⟨t • A.e, .inr (.inr (((plan _).rational t i).imp fun _ => congrArg (· • A.e))), 0, by module⟩]
    obtain ⟨⟨x, rfl⟩, ⟨t, rfl⟩, t0, t1⟩ : (∃ q : ℚ, q = x) ∧ (∃ q : ℚ, q = t) ∧ 0 ≤ t ∧ t ≤ 1 := .intro (grid_rat k) <| by
      obtain rfl | s := Finset.mem_insert.1 s
      exacts [by simp, ⟨(plan _).rational t s, ((plan _).steps_mem t s).1.le, by linarith only [((plan _).steps_mem t s).2, (plan (d + 1)).le]⟩]
    exact (congrArg (IsSpot L · (T.mid A.k) Δ) (by rw [← e]; simp only [map_add, map_smul]; push_cast; module)).mp (spots _ ⟨v, o, rfl⟩ b (n + x + t + 1) r L (mid low) (mid high)
      (by push_cast; constructor <;> linarith only [k.1.1, k.1.2, t0, t1, long, n.cast_nonneg (α := ℝ), (Nat.cast_le (α := ℝ)).2 l]) z)
  obtain ⟨D, axes, lies⟩ := main S.Γ (e := T.mid A.k) (p := T.mid A.k) (S.Γ.good am) am.nef am (O.eff.1.imp fun δ => .imp_right fun l x => (congrArg (δ * ·) (polar x)).ge.trans (l _)) hall
    (𝟙 S.M) S.of count S.w
  clear main spots
  have zero := Finset.mem_insert_self (0 : ℝ) (plan (d + 1)).steps
  have later {u x t} (i : u ∈ offsets A) (k : x ∈ grid N) (s : t ∈ insert 0 (plan (d + 1)).steps) (a) (e : (2 + x + t) • A.k + u = a) :=
    (show T.mid (a + ℓ • A.k) + T.mid A.k = T.mid a + (ℓ + 1) • T.mid A.k by simp only [map_add, map_nsmul]; module) ▸ spot i k (ℓ + 2) (by omega) s (a + ℓ • A.k) (by rw [← e]; module)
  have two {u x} (i : u ∈ offsets A) (k : x ∈ grid N) (a) (e : x • A.k + u = a) := (later i k zero (a + A.k + A.k) (by rw [← e]; module)).1
  have ray {a b} (i : a ∈ [A.g, A.g + A.q]) (m : b ∈ Icc (0 : ℝ) 1) : a + b • A.Z ∈ offsets A := .inr (.inl ⟨a, i, b, m, rfl⟩)
  have diff {a b v} (e : b - a = v) : T.mid (b + A.k + A.k) + (ℓ + 1) • T.mid A.k - (T.mid (a + A.k + A.k) + (ℓ + 1) • T.mid A.k) = T.mid v := by simp only [add_sub_add_right_eq_sub, ← map_sub, e]
  have serves {a b v f θ x} (e : b - a = v) (h : RespectsRatios (T.mid A.p) θ (.ofReal x) (ground X.self (ev (ψ (ev f)))) (S.U (T.mid (a + A.k + A.k) + (ℓ + 1) • T.mid A.k + T.mid A.k))
      (S.U (T.mid (b + A.k + A.k) + (ℓ + 1) • T.mid A.k + T.mid A.k))) (r : ∃ r : ℚ, (r : ℝ) ∈ Ico 0 θ ∧ ∃ e σ q, Covers.IsRatio A.p r v e (ground X.line.self f) σ q) :
      Serves₃ (M := S.M.twist (T.mid A.k)) T A ψ ℓ (fun a => S.U (a + T.mid A.k)) θ x a b f :=
    ⟨⟨respectsRatios_higher_row h, r.imp fun _ => .imp_right fun ⟨_, _, _, r⟩ => let ⟨_, _, r⟩ := Robustness.Link.ratio_move r TestsBoundedBy.even; ⟨_, (diff e).symm ▸ sub.ratio T r⟩⟩, e.symm ▸ r⟩
  have gen a : (Products.GradedSubmodules.map (𝟙 S.M) (Products.GradedSubmodules.gen (a := T.mid A.k) ⊤)).1 a = (Products.GradedSubmodules.gen (M := S.M) (a := T.mid A.k) ⊤).1 a := Submodule.map_id _
  refine ⟨Δ, _, D, fun u i => ⟨(O.rows u i).1, fun x k n l => ?_⟩, fun z k => ?_, O.scalar, fun t i => ?_, fun {a} _ => ?_, fun x k a i b l => ?_, fun x k a i b l b' l' le δ z => ?_,
    fun x k f i b l => ?_⟩
  · obtain ⟨row, all⟩ := spot i k n l zero (n • A.k + (x • A.k + u)) (by module)
    choose odd flaw onto size using (S.sides · _ row)
    exact ⟨⟨all, fun j => (Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans_le
      ((ENNReal.ofReal_le_ofReal_iff η0.le).1 ((kos_eq (Values.axesOf am D.w) _).ge.trans (axes ▸ flaw j))), fun j => (Products.Rough.ex_mono le_rfl (Submodule.map_mono (gen _).ge)).trans (onto j),
      fun j => lies subset_rfl (odd j)⟩, size⟩
  · exact (O.kills z k).imp_right (.imp_right (.imp_right fun m j n i => twist_kills _ (S.kills j _ (two (.inl rfl) (mem_grid i) (n • A.k) (by module)) _ m)))
  · refine (O.units t i).imp_right (.imp_right (.imp_right fun m j n k => ?_))
    have := S.units (f := ψ (x₀ t)) j _ (two (.inl rfl) (mem_grid k) (n • A.k) (by module)) _ (two (.inr (.inr ⟨t, i, rfl⟩)) (mem_grid k) (n • A.k + t • A.e) (by module))
    rw [add_sub_add_right_eq_sub, diff (add_sub_cancel_left ..)] at this
    exact this m
  · refine (lies subset_union_left (S.lies _)).imp fun _ => .imp_left fun h i j => (h i j).mono ?_
    rintro _ (⟨s, rfl⟩ | ⟨s, m, rfl⟩) ⟨t, n, e⟩
    exacts [disjoint_range_iff.1 Grand.Variety.disjoint_halves t s e, disjoint_left.1 O.apart m (TestsBoundedBy.even.injective e ▸ n)]
  · have row := two (ray i l) k _ rfl
    refine ⟨(S.ties _ row).1, fun j => (Rk.anti_right (sup_le_sup_right (inf_le_inf_left _ (gen _).ge) _)).trans ((S.ties _ row).2 j), fun t n => ?_⟩
    obtain ⟨next, all⟩ := later (ray i l) k (Finset.mem_insert_of_mem n) (x • A.k + (a + b • A.Z) + t • A.k + A.k + A.k) (by module)
    refine ⟨by simpa only [Rat.cast_zero, zero_smul, sub_zero] using all 0 (by simp), fun j => ?_⟩
    obtain ⟨m, r⟩ := O.letters _ _ (.inr ⟨t, n, rfl, j, rfl⟩)
    exact serves (add_sub_cancel_left ..) (S.letters _ row _ next (by rwa [add_sub_add_right_eq_sub, diff (add_sub_cancel_left ..)])) r
  · have e : x • A.k + (a + b' • A.Z) - (x • A.k + (a + b • A.Z)) = (b' - b) • A.Z := by module
    have := S.base _ (two (ray i l) k _ rfl) _ (sub_nonneg.2 le)
    dsimp only at this
    rw [show T.mid (x • A.k + (a + b • A.Z) + A.k + A.k) + (ℓ + 1) • T.mid A.k + T.mid A.k + (b' - b) • T.mid A.Z = T.mid (x • A.k + (a + b' • A.Z) + A.k + A.k) + (ℓ + 1) • T.mid A.k + T.mid A.k by
      simp only [map_add, map_smul]; module] at this
    filter_upwards [this (two (ray i l') k _ rfl) δ z, self_mem_nhdsWithin] with θ h (θ0 : 0 < θ)
    obtain ⟨⟨r, r0, lt⟩, near, mem⟩ := And.intro (exists_rat_btwn θ0) (O.base (b' - b))
    filter_upwards [near (((tendsto_move TestsBoundedBy.even _).comp ((sub.tendsto _).comp ((tendsto_move TestsBoundedBy.even _).comp (tendsto_move A.sites _)))) h), mem,
      near ((tendsto_comap.comp (tendsto_move A.sites _)) (eventually_ratio (u := (b' - b) • A.Z) (p := A.p) big (A.ample X.self.line).nef O.eff.2.1 r0 O.eff.2.2))] with f h m k
    exact serves e (h m.1 m.2) ⟨r, ⟨r0.le, lt⟩, _, k⟩
  obtain ⟨m, r⟩ := O.letters _ _ (.inl ⟨rfl, f, i, rfl⟩)
  have e : x • A.k + (A.g + A.q + b • A.Z) - (x • A.k + (A.g + b • A.Z)) = A.q := by module
  exact serves e (S.letters _ (two (ray (.head _) l) k _ rfl) _ (two (ray (.tail _ (.head _)) l) k _ rfl) (by rwa [add_sub_add_right_eq_sub, diff e])) r

end FormsAsCovers.Summit.Prime.StrongRankDescent
