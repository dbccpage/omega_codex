import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Moduli.UniformOverCells

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Inner.Folding

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Ground.Cell (limit)
open Robustness.Compare (Wish Facts)

variable {B : Ground} {P J : Type} [Limit.Divisors P] {d N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter}
  {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

open Robustness.Covers (Cvx)
open Robustness.Compare (hit)

theorem rk_ker {K : Type} [OpField K] {G n} {R : Weak.Rows K G n 𝕏.self.all.sec} {M : RamanujanBound.GrMod (𝕏.self.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {ι s} {a b : Deg H} (of : R.IsRowMatrixModel M ι) (p : G a) (q : G b)
    (m : s ∈ 𝕏.self.all.sec ↑(b - a)) : Rk (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) ⊥ = .ofReal (R.dim a) ∧ Rk (hit M a b s).ker ⊥ = .ofReal (R.dim a - Mx.rk (R.act a b s)) := by
  have rank {b s} (q : G b) (m : s ∈ 𝕏.self.all.sec ↑(b - a)) := (of.shows p).rank (f := hit M a b s) (of.shows q).ker (R.mul_one m) (of.comm p q m)
  have top := rank p (R.one a)
  rw [LinearMap.range_eq_top.2 fun v => ⟨v, by simp [hit, Tests.Filtration.of_one, M.act_one]⟩] at top
  refine ⟨top, ?_⟩
  rw [ENNReal.ofReal_sub _ (Mx.rk_nonneg _)]
  exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by rw [add_comm, ← rank q m, Rk.range_add_ker]; exact top)

theorem kernels_total {ι : Type} [Fintype ι] [DecidableEq ι] {𝕋 : Summit.Near.EvenSiteBaseChange 𝕏.self} {χ} {T : ι → Leaf H 𝕋 χ} (Γ : Robustness.Values.Bed H 𝕋) {κ} (of : Γ.R.IsRowMatrixModel (total T) κ) {a v : Deg H} {ω}
    (am : Weak.ample H a) (pos : 0 ≤ ω) : ((∀ l, (T l).Γ.R.dim a ≤ ω) → Γ.R.dim a ≤ Fintype.card ι * ω) ∧ (Cvx v → (∀ l, (T l).Γ.R.Kernels a v ω) → Γ.R.Kernels a v (Fintype.card ι * ω)) := by
  have key {U x} (A : ∀ l, Submodule 𝕋.base.Cᵐᵒᵖ ((T l).V.obj a)) (e : Rk (U : Submodule 𝕋.base.Cᵐᵒᵖ ((total T).obj a)) ⊥ = .ofReal x) (mem : ∀ v ∈ U, ∀ l, (v l).1 ∈ A l)
      (le : ∀ l, Rk (A l) ⊥ ≤ .ofReal ω) : x ≤ Fintype.card ι * ω := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← e]
    exact (side_le (fun l => (T l).Y.row a) A (fun _ => ⊥) (fun _ => true) true (U := U) (U' := ⊥) fun v m => ⟨fun l _ => mem v m l, fun z => funext fun l => Subtype.ext (z l rfl)⟩).trans
      ((sum_le_sum fun l _ => le l).trans_eq (by simp))
  refine ⟨fun k => key (fun _ => ⊤) (rk_ker of (Γ.good am) (Γ.good am) (Γ.R.one a)).1 (fun _ _ _ => trivial) fun l =>
    (rk_ker (T l).of am am (Γ.R.one a)).1.trans_le (ENNReal.ofReal_le_ofReal (k l)), fun cv k s m unit => ?_⟩
  have step := Summit.Model.Over.mem_step m a
  refine sub_le_iff_le_add'.1 (key (fun l => (hit (T l).V a (a + v) s).ker) (rk_ker of (Γ.good am) (Γ.G.add (Γ.good am) cv) step).2 (fun u (z : _ = _) l => ?_) fun l =>
    (rk_ker (T l).of am ((Weak.ample H).add am cv) step).2.trans_le (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.2 (k l s m unit))))
  rw [LinearMap.mem_ker, ← sectionAction_total_apply, z]; rfl

theorem kernels_less {𝕋 : Summit.Near.EvenSiteBaseChange 𝕏.self} (Γ : Robustness.Values.Bed H 𝕋) {a u v : Deg H} {ω} (k : Γ.R.Kernels a u ω) (am : Weak.ample H a) (cv : Cvx v) (le : Cvx (u - v)) :
    Γ.R.Kernels a v ω := fun s m unit => by
  obtain ⟨z, mem, one⟩ := 𝕏.self.exists_central le
  have := k (z * s) (by simpa using 𝕏.self.all.mul mem m) (one.mul unit)
  grw [← Γ.R.mul (Γ.G.add (Γ.good am) cv) (Summit.Model.Over.mem_step m a) (by rwa [add_sub_add_left_eq_sub]), Mx.rk_mul_le_right] at this; exact this

theorem _root_.FormsAsCovers.Summit.Prime.Inner.HasBase.exists_dim {R : Inner 𝕏.self H A} {𝓩} (k : R.HasBase h f 𝓩) (G : Deg H) : ∀ᶠ V in atTop, ∀ Z ∈ 𝓩,
    ∀ a, Weak.ample H a → Cvx (G - a) → ∀ t ≥ (0 : ℝ),
    ∀ c (O : CellChoice f c) m, ((R.rows h c m).map (O.φ m)).dim (a + t • Z) ≤ V := by
  obtain ⟨_, R', _, _, _, _, π, _, -, -, len, grows, -, _, each⟩ := k
  refine (eventually_ge_atTop (R'.length G)).mono fun V le Z base a am cv t t0 c O m => ?_
  obtain ⟨_, p⟩ := (each Z base).1 t t0
  refine ((Weak.Action.rk_map ..).trans ((R.dim_rows h c m ((Weak.ample H).add am (π.isConvex p))).trans ((len _).trans (Poles.length_add p c (Weak.isConvex_of_ample am))))).trans_le ?_
  grw [grows _ _ (Weak.isConvex_of_ample am) cv, add_sub_cancel, le]

set_option maxHeartbeats 1000000 in
theorem exists_modulus {ν : Type} [Finite ν] (b : ν → Bundle N W H A h f) {𝓩} {G S : Deg H} {n : ℕ} {v : Fin n → Deg H} {𝒦 : Set (Fin n → ℝ)} (base : ∀ i, ((b i).R.twist (b i).S.cv).HasBase h f 𝓩)
    (consts : ∀ x, f x ∈ B.consts) (am : Weak.ample H G) (compact : IsCompact 𝒦) (below : ∀ i, Cvx (v i) ∧ Cvx (G - v i))
    (inner : ∀ x ∈ 𝒦, Weak.ample H (∑ i, x i • v i) ∧ Cvx (S - ∑ i, x i • v i)) (k : ℕ) (r : ℝ) : ∃ (V : ℝ) (ω : ℝ → ℝ), Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ θ₀ > 0, ∀ᶠ m : ℕ in atTop,
    ∀ {I κ : Type} [Fintype κ] [DecidableEq κ] {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} (s : Summands N W H A h f κ c) (Γ : Robustness.Values.Bed H (s.O.𝕋 m)) {ι Z}, Z ∈ 𝓩 → Cvx Z → Fintype.card κ ≤ k →
    (∀ l, s.term l ∈ Set.range b ∧ (s.cell l).Within r) → Γ.R.IsRowMatrixModel (total (s.leaf m)) ι → ∀ x ∈ 𝒦, ∀ θ ∈ Set.Icc θ₀ 1, ∀ u, Cvx u → Cvx (θ • G - u) → ∀ t ≥ (0 : ℝ),
      Γ.R.dim (∑ i, x i • v i + u + t • Z) ≤ V ∧ Γ.R.Kernels (∑ i, x i • v i + u + t • Z) (θ • (G + m • Z)) (ω θ) := by
  classical
  obtain ⟨V, size, V0⟩ := ((eventually_all.2 (base · |>.exists_dim (S + G))).and (eventually_gt_atTop 0)).exists
  choose ρ ker ρ0 small using fun j : ℕ => ((eventually_all.2 fun i => (base i).eventually_kernels consts am compact below (inner · · |>.1) r (ω := V / (j + 2)) (by positivity)).and
    (Ioc_mem_nhdsGT (Nat.one_div_pos_of_nat (n := j)))).exists
  choose! last stop least using fun θ (z : 0 < θ) => have e : ∃ j, ρ j < θ := (exists_nat_one_div_lt z).imp fun j => (small j).trans_lt
    (⟨_, Nat.find_spec e, fun _ => Nat.find_min e⟩ : ∃ j, ρ j < θ ∧ ∀ i < j, ¬ρ i < θ)
  have top : Tendsto last (𝓝[>] 0) atTop := tendsto_atTop.2 fun j => (((Set.finite_Iio j).eventually_all.2 fun i _ => Ioc_mem_nhdsGT (ρ0 i)).mono fun θ k =>
    not_lt.1 fun l => (k _ l).2.not_gt (stop θ (k _ l).1))
  refine ⟨2 * k * V, fun θ => 2 * k * (V / (last θ + 1)), by simpa [div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat.comp top).const_mul V).const_mul (2 * k : ℝ), fun θ₀ z => ?_⟩
  filter_upwards [(Set.finite_Iio (last θ₀)).eventually_all.2 fun j _ => eventually_all.2 (ker j)] with m ker I κ _ _ 𝒰 c s Γ ι Z inside cZ few each of x mem θ ⟨low, high⟩ u cu narrow t t0
  have θ0 := z.trans_le low; have cG : Cvx G := Weak.isConvex_of_ample am
  have cp : Cvx (G + m • Z) := cG.add (Products.Rough.convex_nsmul cZ m)
  have ga := (Weak.ample H).add (inner x mem).1 cu; have gb := (Weak.ample H).add ga (cZ.smul t0)
  replace few : (Fintype.card (κ ⊕ κ) : ℝ) ≤ 2 * k := by rw [Fintype.card_sum]; norm_cast; omega
  have all {p : Bundle N W H A h f → Prop} l (k : ∀ i, p (b i)) : p (s.term l) := Set.forall_mem_range.2 k _ (each l).1
  have dim := ((kernels_total (v := 0) Γ of gb V0.le).1 fun l => all (p := fun b => (((b.R.twist b.S.cv).rows h (s.cell l) m).map ((s.outlet l).φ m)).dim _ ≤ V) l fun i =>
    size i Z inside _ ga (((inner x mem).2.add narrow).add (cG.smul (sub_nonneg.2 high))).congr t t0 _ _ m).trans (mul_le_mul_of_nonneg_right few V0.le)
  refine ⟨dim, fun q sec unit => ?_⟩
  obtain e | ⟨j, e⟩ := (last θ).eq_zero_or_pos.imp_right Nat.exists_eq_add_one.2
  · exact le_add_of_nonneg_of_le (Mx.rk_nonneg _) (by simpa only [e, Nat.cast_zero, zero_add, div_one] using dim)
  have le := not_lt.1 (least θ θ0 j (by omega))
  have early : j < last θ₀ := not_le.1 fun l => least θ θ0 _ (by omega) ((stop θ₀ z).trans_le low)
  refine (kernels_less Γ ((kernels_total Γ of gb (ω := V / (j + 2)) (by positivity)).2 (cp.smul (ρ0 j).le) fun l =>
    all (p := fun b => (((b.R.twist b.S.cv).rows h (s.cell l) m).map ((s.outlet l).φ m)).Kernels _ _ _) l fun i =>
      ker j early i x mem _ _ (each l).2 u cu (narrow.add (cG.smul (sub_nonneg.2 le))).congr t t0 Z inside) gb (cp.smul θ0.le) (cp.smul (sub_nonneg.2 le)).congr q sec unit).trans ?_
  grw [few, e, Nat.cast_succ, add_assoc (j : ℝ), one_add_one_eq_two]

end FormsAsCovers.Summit.Prime.Inner.Folding
