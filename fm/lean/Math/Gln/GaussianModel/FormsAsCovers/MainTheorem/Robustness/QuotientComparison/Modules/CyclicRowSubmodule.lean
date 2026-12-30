import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.GeneratedSubmodule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.OddSubmodules

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows ample)
open Products.Rough (ex dm Finite' ex_map ex_eq ex_of_le ex_mono dim_submodule_mono dim_map_eq_sub_dim_inf_ker ex_triangle ex_nonneg ex_map_le ex_comap_le)
open CategoryTheory
open RamanujanBound (GrMod)
open GaussianFoundations.TestsBoundedBy (odd spare)
open Summit.Model.Over (mem_step)
open Compare (hit IsGeneratedInDegree IsSlim IsSturdy)
open Robustness.Covers (Cvx)
open Products.Rough (ex dm)
open Filter Topology

variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange Y} {a b c : Deg H}

variable {M : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)}

theorem Bed.dim_range_eq_rank_act (Γ : Bed H 𝕋) {ι s} (of : Γ.R.IsRowMatrixModel M ι) (p : Γ.G a) (q : Γ.G b) (m : s ∈ Y.all.sec ↑(b - a)) : dm (hit M a b s).range = Mx.rk (Γ.R.act a b s) :=
  (congrArg ENNReal.toReal ((of.shows p).rank (f := hit M a b s) (of.shows q).ker (Γ.R.mul_one m) (of.comm p q m))).trans (ENNReal.toReal_ofReal (Mx.rk_nonneg _))

theorem Bed.dim_top_eq_dim (Γ : Bed H 𝕋) {ι} (of : Γ.R.IsRowMatrixModel M ι) (p : Γ.G a) : dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) = Γ.R.dim a :=
  .trans (congrArg dm (LinearMap.range_eq_top.2 fun v => ⟨v, by simp [hit, Tests.Filtration.of_one, M.act_one]⟩).symm) (Γ.dim_range_eq_rank_act of p p (Γ.R.one a))

theorem Bed.dim_ker_le_of_kernels (Γ : Bed H 𝕋) {ι s r} {v : Deg H} (of : Γ.R.IsRowMatrixModel M ι) (fin : IsSlim M) (am : Weak.ample H a) (k : Γ.R.Kernels a v r) (cv : Cvx v) (m : s ∈ Y.all.sec v) :
    dm (hit M a (a + v) s).ker ≤ Γ.R.dim a * (1 - ‖Y.fn s‖) + r := by
  have := fin (Weak.isConvex_of_ample am)
  have sum := Products.Rough.dim_map_eq_sub_dim_inf_ker (hit M a (a + v) s) ⊤
  rw [Submodule.map_top, top_inf_eq] at sum
  linarith only [sum, Γ.rank_le k cv m, Γ.dim_top_eq_dim of (Γ.good am), Γ.dim_range_eq_rank_act of (Γ.good am) (Γ.G.add (Γ.good am) cv) (Summit.Model.Over.mem_step m a)]

theorem _root_.FormsAsCovers.Summit.Robustness.Compare.IsGeneratedInDegree.steps {e u v : Deg H} {s} (gen : IsGeneratedInDegree (M := M) c) (m : s ∈ Y.all.sec v) (cu : Cvx u) (low : Cvx (e - c - d • u)) :
    ∀ (k : ℕ) {a b : Deg H}, e + k • u = b → b - v = a → Rk ⊤ (hit M a b s).range ≤ (d + 1) ^ k * Rk ⊤ (hit M (e - v) e s).range
  | 0, _, b, p, rfl => by obtain rfl : e = b := (by simpa using p); rw [pow_zero, one_mul]
  | k + 1, _, b, p, rfl => by
    obtain ⟨y, chart, mem, -⟩ := Y.all.params cu
    rw [succ_nsmul, ← add_assoc] at p
    have top := gen.axes (Products.Spans.divides_of_isChart _ chart) (low.add (cu.smul k.cast_nonneg)).congr p
    grw [pow_succ', mul_assoc, ← gen.steps m cu low k rfl rfl]
    generalize e + k • u = a at p top; subst p
    have each i : Rk (hit M a (a + u) (y i)).range (hit M (a + u - v) (a + u) s).range ≤ Rk ⊤ (hit M (a - v) a s).range := by
      rw [← Submodule.map_top (hit M a _ _), Rk.map_left]
      refine Rk.anti_right ?_
      rintro _ ⟨x, rfl⟩; exact ⟨_, (Compare.sectionAction_comm (b := a + u - v) (y i) (by simpa using mem i) (by rwa [sub_sub_cancel]) (by abel) x).symm⟩
    have all (T : Finset (Fin (d + 1))) : Rk (⨆ i ∈ T, (hit M a (a + u) (y i)).range) (hit M (a + u - v) (a + u) s).range ≤ T.card * Rk ⊤ (hit M (a - v) a s).range := by
      induction T using Finset.induction with
      | empty => exact (Rk.eq_zero (by simp)).trans_le bot_le
      | insert i T n ih => grw [Finset.iSup_insert, Rk.sup_le_add, ih, each, Finset.card_insert_of_notMem n]; exact le_of_eq (by push_cast; ring)
    simpa only [Finset.mem_univ, iSup_true, top, Finset.card_fin, Nat.cast_succ] using all .univ

variable (d) in
theorem exists_stout {ω : ℝ → ℝ} (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (B : ℝ) (k : ℕ) : ∃ ω', Tendsto ω' (𝓝[>] 0) (𝓝 0) ∧ ∀ {P : Type} [Grand.Limit.Divisors P] {X : Summit.Model P d} {Y : X.Over} {H}
    {𝕋 : Summit.Near.EvenSiteBaseChange Y} {M : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {θ₀} {c p F R : Deg H}, θ₀ ≤ 1 → IsSlim M → IsGeneratedInDegree (M := M) c →
    Cvx c ∧ Cvx ((2 : ℝ)⁻¹ • p - c) → Cvx p ∧ Cvx F ∧ Cvx ((k + 1) • (F + (2 : ℝ)⁻¹ • p) - d • R) →
    (∀ t ∈ Set.Icc (2⁻¹ : ℝ) 1, dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj (F + t • p))) ≤ B ∧ ∀ θ ∈ Set.Icc θ₀ 1, Compare.Injects M p θ (ω θ) (F + t • p)) → IsSturdy M p F R (ω' <| max · θ₀) := by
  refine ⟨fun θ => (d + 1) ^ (k + 1) * ((d + 1) * (4 * (d + 2) * θ * B + |ω θ|) + |ω θ|), by
    simpa using ((((((tendsto_id.mono_left (nhdsWithin_le_nhds (s := .Ioi 0) (a := (0 : ℝ)))).const_mul (4 * (d + 2) : ℝ)).mul_const B).add lim.abs).const_mul (d + 1 : ℝ)).add
      lim.abs).const_mul ((d + 1 : ℝ) ^ (k + 1)), ?_⟩
  rintro P _ X Y H 𝕋 M θ₀ c p F R one fin gen early ⟨cp, cF, reach⟩ old x j a b s low high cv narrow m large
  have i : max x θ₀ ∈ Set.Icc θ₀ 1 := ⟨le_sup_right, sup_le j.2 one⟩; have θ0 : 0 < max x θ₀ := lt_sup_of_lt_left j.1
  replace narrow : Cvx (max x θ₀ • p - (b - a)) := (narrow.add (cp.smul (sub_nonneg.2 (le_max_left x θ₀)))).congr
  replace large := (sub_le_sub_left (le_max_left x θ₀) 1).trans large
  beta_reduce; generalize max x θ₀ = θ at i θ0 narrow large ⊢
  have size := (old 1 ⟨by norm_num, le_rfl⟩).1; rw [one_smul] at size
  have B0 := (Products.Rough.ex_nonneg ..).trans size
  obtain ⟨_, _⟩ := And.intro (fin (cF.add cp)) (@fin (F + p - θ • p) (cF.add (cp.smul (sub_nonneg.2 i.2))).congr)
  have axis {t} (mem : t ∈ Y.all.sec (θ • p).1) (full : 1 - θ ≤ ‖Y.fn t‖) : ex ⊤ (hit M (F + p - θ • p) (F + p) t).range ≤ (d + 1) * (4 * (d + 2) * θ * B + |ω θ|) + |ω θ| := by
    obtain ⟨n, le, lt⟩ : ∃ n : ℕ, n * (2 * (d + 2) * θ) ≤ 1 ∧ 1 < (n + 1) * (2 * (d + 2) * θ) :=
      ⟨⌊1 / (2 * (d + 2) * θ)⌋₊, (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _)⟩
    have count t := Products.Rough.ex_of_le (le_top (a := (hit M (F + p - θ • p) (F + p) t).range))
    obtain rfl | pos := n.eq_zero_or_pos
    · refine le_add_of_le_of_nonneg (le_trans (le_add_of_le_of_nonneg ?_ (abs_nonneg _)) (le_mul_of_one_le_left (by positivity) (by simp))) (abs_nonneg _)
      exact (count t).trans_le ((sub_le_self _ (Products.Rough.ex_nonneg ..)).trans (size.trans (le_mul_of_one_le_left B0 (by push_cast at lt; linarith only [lt]))))
    have dθ : 0 ≤ n * (d * θ) := by positivity
    have ker (j : ℕ) (l : j < n) {e b t} (p₁ : F + (1 - (j + 1) * θ) • p = e) (p₂ : e + θ • p = b) (mem : t ∈ Y.all.sec (θ • p).1) (full : 1 - θ ≤ ‖Y.fn t‖) : dm (hit M e b t).ker ≤ |ω θ| := by
      subst p₁ p₂
      exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) (((old _ ⟨by grw [show (j : ℝ) + 1 ≤ n from mod_cast l]; linarith only [le, dθ], sub_le_self _ (by positivity)⟩).2 θ i
        (cp.smul θ0.le).congr Cvx.zero.congr (Summit.Model.Over.mem_step mem _) full).trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
    obtain ⟨z, mz, unit⟩ := Y.exists_central (cp.smul θ0.le)
    replace unit := (sub_le_self 1 θ0.le).trans (isUnit_iff_rank.1 (unit.map Y.fn)).ge
    have := gen.coker (a := F + p - θ • p) (ω := |ω θ|) fin early.1 z mz (cp.smul θ0.le) pos ((cF.add early.2).add (cp.smul (x := 2⁻¹ - θ - (d + 1) * n * θ)
      (by linarith only [le, le_mul_of_one_le_left θ0.le (Nat.one_le_cast.2 pos)]))).congr fun j l => ker j l (by module) rfl mz unit
    grw [sub_add_cancel, size, show B / n ≤ 4 * (d + 2) * θ * B from (div_le_iff₀' (by positivity)).2 ((le_mul_of_one_le_left B0 (by
      linarith only [lt, le_mul_of_one_le_left (show 0 ≤ 2 * (d + 2) * θ by positivity) (Nat.one_le_cast.2 pos)])).trans_eq (mul_assoc ..)),
      show (d + 1 : ENNReal) = .ofReal (d + 1) by norm_cast, ← ENNReal.ofReal_mul (by positivity)] at this
    replace this : ex _ _ ≤ _ := ENNReal.toReal_le_of_le_ofReal (by positivity) this
    have sum t := Products.Rough.dim_map_eq_sub_dim_inf_ker (hit M (F + p - θ • p) (F + p) t) ⊤
    simp only [Submodule.map_top, top_inf_eq] at sum
    linarith only [this, sum t, sum z, count t, count z, ker 0 pos (e := F + p - θ • p) (by module) (sub_add_cancel ..) mem full, Products.Rough.ex_nonneg (hit M (F + p - θ • p) (F + p) z).ker ⊥]
  obtain ⟨w, mw, unit⟩ := Y.exists_central narrow
  replace axis := axis (t := s * w) (by simpa using Y.all.mul m mw) (le_trans (by rwa [← map_mul, mul_assoc, unit.mul_val_inv, mul_one]) (OpField.rank_mul_le_left _ (Y.fn unit.unit⁻¹.1)))
  have inv : (0 : ℝ) ≤ (k + 1 : ℝ)⁻¹ := by positivity
  have after : Cvx (b - (F + p)) := (low.add cv).congr
  rw [ENNReal.ofReal_mul (by positivity)]
  refine (gen.steps (u := (k + 1 : ℝ)⁻¹ • (b - (F + p))) (e := F + p) m (after.smul inv) (((reach.add ((high.add (cF.add cp)).smul d.cast_nonneg)).smul inv |>.add early.2).congr
    (by match_scalars <;> field_simp <;> ring)) (k + 1) (by match_scalars <;> field_simp <;> ring) (sub_sub_cancel b a)).trans (mul_le_mul' (by norm_cast) ?_)
  refine le_trans (Rk.anti_right ?_) ((Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal axis))
  rintro _ ⟨u, rfl⟩; exact ⟨_, Compare.sectionAction_sectionAction (by rwa [sub_sub_sub_cancel_left]) (by rwa [sub_sub_cancel]) u⟩

theorem Bed.exists_inside (Γ : Bed H 𝕋) {M' ι} (of : Γ.R.IsRowMatrixModel M ι) (f : M' ⟶ M) (inj : ∀ a, Function.Injective (f.app a).hom)
    (range : ∀ a, (f.app a).hom.range = (Products.GradedSubmodules.gen (M := M) (a := c) ⊤).1 a) (good : Γ.G c) : ∃ (Δ : Bed H 𝕋) (κ : _), Δ.R.IsRowMatrixModel M' κ ∧
    (∀ a, Δ.R.dim a ≤ Γ.R.dim a ∧ ∀ v ω, Hall Γ.R a v ω → Hall Δ.R a v ω) ∧
    ∀ ⦃a S U⦄, Γ.G a → Set.range GaussianFoundations.TestsBoundedBy.odd ⊆ S → Compare.LiesOn S (Submodule.map (ι a) U) →
      Compare.LiesOn S ((Submodule.comap (f.app a).hom U).map (κ a)) := by
  choose Q odd img fix using Γ.exists_odd (e := c)
  have same {a} (g : Γ.G a) : (ι a ∘ₗ (f.app a).hom).range ≤ Mx.img (Q a) ∧ Rk (Mx.img (Q a)) (ι a ∘ₗ (f.app a).hom).range = 0 := by
    rw [LinearMap.range_comp, range, img]
    refine ⟨Submodule.map_le_iff_le_comap.2 (iSup₂_le fun x deg => ?_), Rk.le_closure_iff.1 (Γ.spanned_le (Compare.saturated_closure _) fun s m u => ?_)⟩
    · obtain ⟨s, m, rfl⟩ := Tests.Filtration.exists_of deg
      rintro _ ⟨v, -, rfl⟩; exact Set.mem_of_eq_of_mem (s := Γ.spanned c a) (of.comm good g m v).symm (Γ.act_mem m _)
    rw [← Γ.R.mul_one m, ← Matrix.mulVec_mulVec]
    refine Summit.Prime.StrongRankDescent.closure_maps (f := Mx.lin (Γ.R.act c a s)) ?_ (Rk.le_closure_iff.2 (of.shows good).dense ⟨u, rfl⟩)
    rintro _ ⟨v, rfl⟩; exact ⟨_, Compare.mem_gen (Tests.Filtration.of_mem ..) v, (of.comm good g m v).symm⟩
  obtain ⟨Δ, κ, ⟨-, lies⟩, new, less⟩ := Γ.exists_chart of f fun a => by
    choose W e using fun i j => exists_oddEmbedding_eq (odd a i j)
    exact ⟨W, fun g => (Matrix.ext e : Matrix.map W od = Q a) ▸ ⟨le_zero_iff.1 (by
      rw [← (of.shows g).ker, ← LinearMap.ker_eq_bot.2 (inj a)]; exact Rk.comap_le (f.app a).hom (ι a).ker ⊥), fun v => fix a _ ((img a).le ((same g).1 ⟨v, rfl⟩)), (same g).2⟩⟩
  refine ⟨Δ, κ, new, less, fun a S U g sub l => lies (fun _ κ => Compare.LiesOn S ((U.comap (f.app a).hom).map κ))
    ((l.inf sub (odd a)).imp fun _ => .imp_right (·.trans (le_antisymm (Rk.le_closure_iff.2 ?_) (Rk.closure_mono ?_))))⟩
  swap; · rintro _ ⟨v, m, rfl⟩; exact ⟨⟨_, m, rfl⟩, (same g).1 ⟨v, rfl⟩⟩
  rw [Rk.closure_left, ← le_zero_iff]
  refine (Rk.triangle _ (U.map (ι a) ⊓ (ι a ∘ₗ (f.app a).hom).range) _).trans (add_nonpos ((Rk.inf_inf ..).trans (add_nonpos (Rk.self _).le (same g).2.le)) ?_)
  grw [inf_comm, ← Submodule.map_comap_eq, Rk.map_le, Submodule.comap_comp, Rk.comap_le, Submodule.comap_map_eq, Rk.sup_le_add, Rk.self, zero_add, ← (of.shows g).ker]
  exact Rk.anti_right bot_le

local notation "𝐡" => FormsAsCovers.Tests.Space.polar H

theorem eventually_below (p : Deg H) {r : ℝ} (z : 0 < r) : ∀ᶠ θ : ℝ in 𝓝[>] 0, Cvx (r • 𝐡 - θ • p) := by
  obtain ⟨C, -, k⟩ := p.2
  filter_upwards [(((continuous_mul_const C).tendsto' 0 0 (zero_mul C)).mono_left nhdsWithin_le_nhds).eventually_le_const z, self_mem_nhdsWithin] with θ l z
  exact (((Cvx.of (a := C • 𝐡 - p) k).smul (le_of_lt z)).add ((Cvx.of (a := 𝐡) H.2).smul (sub_nonneg.2 l))).congr

theorem Bed.ker_le (Γ : Bed H 𝕋) {ι s r θ} {v : Deg H} (of : Γ.R.IsRowMatrixModel M ι) (fin : IsSlim M) (am : Weak.ample H a) (k : Γ.R.Kernels a v r) (cv : Cvx (b - a)) (narrow : Cvx (v - (b - a)))
    (m : s ∈ Y.all.sec ↑(b - a)) (large : 1 - θ ≤ ‖Y.fn s‖) : dm (hit M a b s).ker ≤ Γ.R.dim a * θ + r := by
  obtain ⟨_, z, mem, unit⟩ := And.intro (fin (Weak.isConvex_of_ample am)) (Y.exists_central (show Cvx (a + v - b) from narrow.congr))
  refine (ENNReal.toReal_mono (Rk.ne_top _ _) (Rk.mono_left fun u (e : _ = _) => (Compare.sectionAction_sectionAction m mem u).symm.trans ((congrArg _ e).trans (map_zero _)))).trans
    ((Γ.dim_ker_le_of_kernels (s := z * s) of fin am k (narrow.add cv).congr (by simpa using Y.all.mul_mem_sub m mem)).trans ?_)
  obtain ⟨w, e⟩ := (unit.map Y.fn).exists_left_inv
  have := OpField.rank_mul_le_right w (Y.fn z * Y.fn s); rw [← mul_assoc, e, one_mul, ← map_mul] at this
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_comm.1 (large.trans this)) (Γ.R.dim_nonneg a)) le_rfl

theorem Bed.eventually_ker (Γ : Bed H 𝕋) {ι ε} (of : Γ.R.IsRowMatrixModel M ι) (fin : IsSlim M) (am : Weak.ample H a) (p : Deg H) (z : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ ⦃e : Deg H⦄ ⦃s⦄,
    Cvx e ∧ Cvx (θ • p - e) → s ∈ Y.all.sec e → 1 - θ ≤ ‖Y.fn s‖ → Rk (hit M a (a + e) s).ker ⊥ ≤ .ofReal ε := by
  obtain ⟨_, r, r0, hall⟩ := And.intro (fin (Weak.isConvex_of_ample am)) (Γ.hall am _ (half_pos z))
  replace hall := (hall 0 (by simpa using r0.le) r ⟨r0, le_rfl⟩).1; rw [zero_smul, add_zero] at hall
  filter_upwards [eventually_below p r0, (((continuous_const_mul (Γ.R.dim a)).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds).eventually_le_const (half_pos z)] with θ dom l e s k m large
  exact (Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal ((Γ.ker_le of fin am hall k.1.congr (k.2.add dom).congr (Summit.Model.Over.mem_step m a) large).trans (by linarith only [l])))

set_option maxHeartbeats 800000 in
theorem Bed.eventually_onto (Γ : Bed H 𝕋) {ι ε} (of : Γ.R.IsRowMatrixModel M ι) (fin : IsSlim M) (gen : IsGeneratedInDegree (M := M) c) (ac : Weak.ample H c) (am : Weak.ample H (a - c)) (z : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ Set.Icc 0 r, ∀ ⦃e b s⦄, a - x • 𝐡 = e → Cvx (b - e) → Cvx (r • 𝐡 - (b - e)) → s ∈ Y.all.sec ↑(b - e) → 1 - r ≤ ‖Y.fn s‖ → Rk ⊤ (hit M e b s).range ≤ .ofReal ε := by
  have good {b} (k : Cvx (b - c)) : Weak.ample H b := add_sub_cancel c b ▸ (Weak.ample H).add ac k
  have ch : Cvx 𝐡 := H.2
  obtain ⟨ω, ω0, small⟩ := exists_pos_mul_lt z ((d + 1) * ((d + 1) * 2 + 1) + 2)
  obtain ⟨ρ, ρ0, hall⟩ := Γ.hall (good (Weak.isConvex_of_ample am)) _ ω0
  obtain ⟨δ, room, δ0, less⟩ := show ∃ δ : ℝ, Cvx (a - c - δ • 𝐡) ∧ δ ∈ Set.Ioc 0 ρ from let ⟨t, z, k⟩ := am
    ⟨min t ρ, ((Cvx.of (a := a - c - t • 𝐡) k).add (ch.smul (sub_nonneg.2 (min_le_left t ρ)))).congr, lt_min z ρ0, inf_le_right⟩
  replace room {x} (l : x ≤ δ) : Cvx (a - x • 𝐡 - c) := (room.add (ch.smul (sub_nonneg.2 l))).congr
  have ker {x} (i : x ∈ Set.Icc 0 δ) {e b s θ} (eq : a - x • 𝐡 = e) (cv : Cvx (b - e)) (narrow : Cvx (δ • 𝐡 - (b - e))) (m : s ∈ Y.all.sec ↑(b - e)) (l : 1 - θ ≤ ‖Y.fn s‖) :=
    Γ.ker_le (r := ω) of fin (good (eq ▸ room i.2)) (by rw [← eq, show a - x • 𝐡 = a + (-x) • 𝐡 by module]; exact (hall (-x) ⟨by linarith only [i.2, less], by linarith only [i.1, ρ0]⟩ δ ⟨δ0, less⟩).1) cv narrow m l
  have count {e b} (p : Cvx (e - c)) (q : Cvx (b - c)) s : ex ⊤ (hit M e b s).range = Γ.R.dim b - Γ.R.dim e + dm (hit M e b s).ker := by
    obtain ⟨_, _⟩ := And.intro (fin (Weak.isConvex_of_ample (good p))) (fin (Weak.isConvex_of_ample (good q)))
    have sum := Products.Rough.dim_map_eq_sub_dim_inf_ker (hit M e b s) ⊤
    rw [Submodule.map_top, top_inf_eq] at sum
    linarith only [sum, Products.Rough.ex_of_le (le_top (a := (hit M e b s).range)), Γ.dim_top_eq_dim of (Γ.good (good p)), Γ.dim_top_eq_dim of (Γ.good (good q))]
  have scalar {v : Deg H} (cv : Cvx v) : ∃ z : Subring.center Y.Ring, z.1 ∈ Y.all.sec v ∧ IsUnit (Y.fn z) := (Y.exists_central cv).imp fun _ => .imp_right (·.map _)
  have full {s : Y.Fn} (u : IsUnit s) : 1 - 0 ≤ ‖s‖ := by simp [isUnit_iff_rank.1 u]
  have size {x} (i : x ∈ Set.Icc 0 δ) : Γ.R.dim (a - x • 𝐡) ≤ Γ.R.dim a + ω := by
    have cv : Cvx (a - (a - x • 𝐡)) := (ch.smul i.1).congr
    obtain ⟨z, m, u⟩ := scalar cv
    linarith only [ker i rfl cv (ch.smul (sub_nonneg.2 i.2)).congr m (full u), count (room i.2) (Weak.isConvex_of_ample am) z, Products.Rough.ex_nonneg ⊤ (hit M (a - x • 𝐡) a z).range]
  obtain ⟨n, slow, n0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (Γ.R.dim a + ω)).eventually_le_const ω0).and (eventually_gt_atTop 0)).exists
  have tiny (C : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ x in 𝓝[>] (0 : ℝ), C * x ≤ ε := (((continuous_const_mul C).tendsto' 0 0 (mul_zero C)).mono_left nhdsWithin_le_nhds).eventually_le_const p
  filter_upwards [tiny ((d + 1) * n + d + 2) δ0, tiny (Γ.R.dim a + ω) ω0, self_mem_nhdsWithin] with r short light (r0 : 0 < r) x ⟨x0, le⟩ e b s eq cv narrow m large
  have p₁ : 0 ≤ d * r := by positivity
  have p₂ : 0 ≤ n * r := by positivity
  have p₃ : 0 ≤ d * (n * r) := by positivity
  have i : x ∈ Set.Icc 0 δ := ⟨x0, by linarith only [le, short, p₁, p₂, p₃, r0]⟩
  have wide := ch.smul (x := δ - r) (by linarith only [short, p₁, p₂, p₃, r0]); have cr := ch.smul r0.le
  obtain ⟨v, rfl⟩ : ∃ v, e + v = b := add_left_surjective e b
  have here := ker i eq cv (narrow.add wide).congr m large
  subst eq; rw [add_sub_cancel_left] at cv narrow
  obtain ⟨⟨y, my, uy⟩, ⟨w, mw, uw⟩, z, mz, uz⟩ := And.intro (scalar cr) (And.intro (scalar narrow) (scalar cv))
  have real {p q : ENNReal} (l : p ≤ (d + 1) * q) (f : q ≠ ⊤) : p.toReal ≤ (d + 1) * q.toReal := (ENNReal.toReal_mono (by finiteness) l).trans_eq (by rw [ENNReal.toReal_mul]; norm_cast)
  have early : Cvx (a - x • 𝐡 - r • 𝐡 - c) := (room (x := x + r) (by linarith only [le, short, p₁, p₂, p₃])).congr
  have axis : ex _ _ ≤ _ := real (gen.coker (a := a - x • 𝐡 - r • 𝐡) (ω := ω) fin (Weak.isConvex_of_ample ac) y my cr n0 (room (x := x + r + (d + 1) * n * r) (by linarith only [le, short, p₁])).congr
    fun j l => (ker (x := x + r + j * r) ⟨by positivity, by grw [l.le]; linarith only [le, short, p₁, p₃]⟩ (by module) cr.congr wide.congr (Summit.Model.Over.mem_step my _) (full uy)).trans (by simp))
      ENNReal.ofReal_ne_top
  have _ := fin (Weak.isConvex_of_ample (good (room i.2))); have := Γ.R.dim_nonneg (a - x • 𝐡)
  rw [count early (early.add cr).congr, sub_add_cancel, Γ.dim_top_eq_dim of (Γ.good (good (room i.2))), ENNReal.toReal_ofReal (by positivity)] at axis
  replace axis := axis.trans (show _ ≤ (d + 1) * (ω + ω) by grw [size i, slow])
  have step := gen.step (a := a - x • 𝐡 - v) z mz cv cv ((room (x := x + (d + 1) * r) (by linarith only [le, short, p₂, p₃])).add (narrow.smul (d + 1).cast_nonneg)).congr (sub_add_cancel ..)
  rw [sub_add_cancel] at step
  replace mw : w.1 ∈ Y.all.sec ↑(a - x • 𝐡 - v - (a - x • 𝐡 - r • 𝐡)) := by rwa [sub_sub_sub_cancel_left]
  rw [← sub_sub_cancel (a - x • 𝐡) v] at mz
  replace step : ex _ _ ≤ _ * ex _ _ := real (step.trans (mul_le_mul_right (Rk.anti_right (show (hit M (a - x • 𝐡 - r • 𝐡) _ (z * w)).range ≤ _ by
    rintro _ ⟨u, rfl⟩; exact ⟨_, Compare.sectionAction_sectionAction mw mz u⟩)) _)) (Rk.ne_top _ _)
  have both := ker (x := x + r) ⟨by positivity, by linarith only [le, short, p₁, p₂, p₃]⟩ (by module) cr.congr wide.congr (Y.all.mul_mem_sub mw mz) (map_mul Y.fn .. ▸ full (uz.mul uw))
  have last : Cvx (a - x • 𝐡 + v - c) := ((room i.2).add cv).congr
  replace step := step.trans (mul_le_mul_of_nonneg_left (show _ ≤ ((d + 1) * 2 + 1) * ω by
    linarith only [count early (room i.2) (z * w), both, axis, Products.Rough.ex_nonneg (hit M (a - x • 𝐡 - r • 𝐡) (a - x • 𝐡) y).ker ⊥]) (by positivity))
  have _ := fin (Weak.isConvex_of_ample (good last))
  refine (Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal (show ex _ _ ≤ _ from ?_))
  linarith only [count (room i.2) last s, count (room i.2) last z, step, here, small, light, mul_le_mul_of_nonneg_right (size i) r0.le, Products.Rough.ex_nonneg (hit M (a - x • 𝐡) (a - x • 𝐡 + v) z).ker ⊥]

set_option maxHeartbeats 600000 in
theorem Bed.steady [big : Fact (X.IsBig H)] (Γ : Bed H 𝕋) {ι ε} {p : Deg H} (of : Γ.R.IsRowMatrixModel M ι) (fin : IsSlim M) (gen : IsGeneratedInDegree (M := M) c) (ac : Weak.ample H c) (am : Weak.ample H (a - c))
    (cv : Cvx (b - a)) (cp : Cvx p) (z : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, ∀ ⦃f δ U V⦄, Compare.Leaks (M := M) (a := a) (b := b) p δ θ f U V → Compare.RespectsRatios p θ (.ofReal δ + .ofReal ε) f U V := by
  obtain ⟨r, onto, (r0 : 0 < r)⟩ := ((Γ.eventually_onto of fin gen ac am (half_pos z)).and self_mem_nhdsWithin).exists
  have ch : Cvx ((r / 2) • 𝐡) := (Cvx.of (a := 𝐡) H.2).smul (half_pos r0).le
  have pos : 0 < X.vol ↑((r / 2) • 𝐡) := Robustness.Covers.vol_pos (Y := Y) big.out (Transport.IsAmple.smul (A := Y.all.rich H) (show Weak.ample H 𝐡 from ⟨1, one_pos, show Cvx (𝐡 - (1 : ℝ) • 𝐡) from Cvx.zero.congr⟩)
    (half_pos r0))
  filter_upwards [Γ.eventually_ker (a := b) of fin (add_sub_cancel c b ▸ (Weak.ample H).add ac (show Cvx (b - c) from (cv.add (Weak.isConvex_of_ample am)).congr)) p (half_pos z),
    eventually_below p (half_pos r0), self_mem_nhdsWithin, ((show Continuous fun θ : ℝ => X.vol ↑(b - a + (3 * (r / 2)) • 𝐡) * (θ + θ) by fun_prop).tendsto' 0 0 (by simp)
      |>.mono_left nhdsWithin_le_nhds).eventually_le_const (mul_pos pos r0)] with θ ker dom (θ0 : 0 < θ) small f δ U V ⟨e, τ, β, narrow, mτ, mβ, near, le⟩ u σ q k
  replace ker := ker narrow mτ near.1
  have mq := k.num; rw [sub_add_sub_cancel] at mq
  replace mτ := Summit.Model.Over.mem_step mτ b
  have mem := sub_mem (Y.all.mul_mem_sub mq mτ) (Y.all.mul_mem_sub k.den mβ)
  have rank : ‖Y.fn (τ * q - β * σ)‖ ≤ θ + θ := by
    rw [show Y.fn (τ * q - β * σ) = (Y.fn τ * f - Y.fn β) * Y.fn σ - Y.fn τ * (f * Y.fn σ - Y.fn q) by rw [map_sub, map_mul, map_mul]; noncomm_ring]
    exact (norm_sub_le ..).trans (add_le_add ((OpField.rank_mul_le_left ..).trans near.2) ((OpField.rank_mul_le_right ..).trans k.near))
  have cR : Cvx (u - (a - r • 𝐡)) := ((ch.add dom).add k.narrow).congr; have cD : Cvx (b + e - u) := ((cv.add narrow.1).add k.convex).congr
  have low := Robustness.Covers.vol_le X ch (b := u - (a - r • 𝐡)) (dom.add k.narrow).congr
  obtain ⟨w, mw, _, -, large, zero⟩ := Summit.Free.exists_fraction (s := τ * q - β * σ) (g := 0) cR cR (pos.trans_le low) r0.le (by
    rw [map_zero, Submodule.map_zero]
    exact (Summit.Free.Rk_map_le cD cR mem).trans (ENNReal.ofReal_le_ofReal (((mul_le_mul_of_nonneg' (Robustness.Covers.vol_le X (cD.add cR) (dom.add narrow.2).congr) rank (norm_nonneg _)
      (Robustness.Link.vol_nonneg X (show Cvx (b - a + (3 * (r / 2)) • 𝐡) from (cv.add (ch.smul zero_le_three)).congr))).trans small).trans (mul_le_mul_of_nonneg_right low r0.le))))
  have tiny : Rk (hit M u (b + e) (τ * q - β * σ)).range ⊥ ≤ .ofReal (ε / 2) := by
    rw [← Submodule.map_top, Rk.map_left]
    refine (Rk.anti_right ?_).trans (onto r ⟨r0.le, le_rfl⟩ rfl cR (Cvx.of k.convex).congr mw large)
    rintro _ ⟨v, rfl⟩; exact (Compare.sectionAction_sectionAction mw mem v).trans (by rw [zero]; simpa using Compare.sectionAction_sum (M := M) (b := b + e) (s := Empty.elim) nofun v)
  rw [← add_halves ε, ENNReal.ofReal_add (half_pos z).le (half_pos z).le, ← add_assoc, ← Rk.map_left]
  refine (Robustness.Exact.gauge_le_map Rk (hit M b (b + e) τ) le_top le_top).trans (add_le_add (le_trans (Rk.mono ?_ (sup_bot_eq _).le) ((Rk.sup_sup ..).trans (add_le_add le tiny))) (by simpa using ker))
  rintro _ ⟨_, ⟨v, i, rfl⟩, rfl⟩
  refine Submodule.mem_sup.2 ⟨_, ⟨_, i, rfl⟩, _, ⟨v, rfl⟩, ?_⟩
  have := Compare.sectionAction_sum (M := M) (s := ![β * σ, τ * q - β * σ]) (Fin.forall_fin_two.2 ⟨Y.all.mul_mem_sub k.den mβ, mem⟩) v
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel] at this
  exact (congrArg (· + _) (Compare.sectionAction_sectionAction k.den mβ v)).trans (this.symm.trans (Compare.sectionAction_sectionAction mq mτ v).symm)

open Compare in
set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_inner {ω : ℝ → ℝ} (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (B : ℝ) (N : ℕ) : ∃ ω', Tendsto ω' (𝓝[>] 0) (𝓝 0) ∧ ∀ η > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ {P : Type} [Grand.Limit.Divisors P]
    {X : Summit.Model P d} {H} [Fact (X.IsBig H.1)] {𝕋 : Summit.Near.EvenSiteBaseChange X.self} (Γ : Bed H 𝕋) {M : RamanujanBound.GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {W : Bool → _} {g : ∀ j, M ⟶ W j}
    {O : Order X H} {ι low k₀ o₀ U h n C} {c F S : Deg H} {θ₂ : ℝ}, Γ.R.IsRowMatrixModel M ι → IsSlim M → Stock O low k₀ o₀ g U h n C η θ θ₂ →
    (∀ a ∈ O.rows, Compare.LiesOn (.range GaussianFoundations.TestsBoundedBy.odd ∪ GaussianFoundations.TestsBoundedBy.even '' O.taken) ((U a (low a)).map (ι _))) →
    (∀ j, ∀ a ∈ O.rows, Compare.LiesOn (.range GaussianFoundations.TestsBoundedBy.odd) (((g j).app a).hom.ker.map (ι a))) →
    (∀ a ∈ O.rows, ∀ o ∈ insert h (insert ((d + 1 : ℝ)⁻¹ • h) ((· • k₀) '' Set.Iic (n + (d + 1)))), ∀ b, low a + o = b →
      Cvx b ∧ Rk ⊤ ((Products.GradedSubmodules.gen (M := M) (a := c) ⊤).1 b ⊔ ((g true).app b).hom.ker ⊓ ((g false).app b).hom.ker) ≤ .ofReal η) →
    (∀ a ∈ O.rows, letI b := low a + (d + 1 : ℝ)⁻¹ • h; Rk (((g true).app b).hom.ker ⊓ ((g false).app b).hom.ker) (U a b) ≤ .ofReal η) →
    (∀ t ∈ Set.Icc (2⁻¹ : ℝ) 1, dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj (F + t • O.p))) ≤ B ∧ ∀ x ∈ Set.Icc θ 1, Compare.Injects M O.p x (ω x) (F + t • O.p)) →
    Cvx F ∧ Cvx ((N + 1) • (F + (2 : ℝ)⁻¹ • O.p) - d • S) → (∀ a ∈ O.rows, Cvx (low a - F - O.p - O.p)) →
    Weak.ample H c ∧ Weak.ample H O.p ∧ Cvx ((2 : ℝ)⁻¹ • O.p - c) ∧ Weak.ample H (k₀ + o₀ - c) ∧ 0 ≤ C →
    (∀ a ∈ O.rows, Cvx (a - low a) ∧ Cvx (low a - (k₀ + o₀)) ∧ Cvx (low a - O.p - O.p) ∧ Cvx (S - low a - O.p)) →
    ∃ (M' : _) (W' : Bool → _) (g' : ∀ j, M' ⟶ W' j) (e : ∀ j, W' j ⟶ W j) (U' : _) (Δ : Bed H 𝕋) (κ : _), Δ.R.IsRowMatrixModel M' κ ∧ IsSlim M' ∧ IsSturdy M' O.p F S (ω' <| max · θ) ∧
      Stock O low k₀ o₀ g' U' h n C ((2 ^ (d + 1) + 4) * η) θ θ₂ ∧ (∀ a, Δ.R.dim a ≤ Γ.R.dim a ∧ ∀ v ω, Hall Γ.R a v ω → Hall Δ.R a v ω) ∧
      (∀ j a, Function.Injective ((e j).app a).hom ∧ ((e j).app a).hom.range = ((Products.GradedSubmodules.gen (M := M) (a := c) ⊤).1 a).map ((g j).app a).hom) ∧
      (∀ a ∈ O.rows, Compare.LiesOn (.range GaussianFoundations.TestsBoundedBy.odd ∪ GaussianFoundations.TestsBoundedBy.even '' O.taken) ((U' a (low a)).map (κ _))) ∧
      (∀ j, ∀ a ∈ O.rows, Compare.LiesOn (.range GaussianFoundations.TestsBoundedBy.odd) (((g' j).app a).hom.ker.map (κ a))) ∧ IsSteady M' O.p := by
  obtain ⟨ω', lim', main⟩ := exists_stout d lim B N
  have tiny {η : ℝ} (z : 0 < η) := (lim'.eventually_le_const (half_pos z)).and (Ioc_mem_nhdsGT one_pos)
  refine ⟨ω', lim', fun η η0 => (tiny η0).mono fun θ small => ?_⟩
  rintro P _ X H _ 𝕋 Γ M W g O ι low k₀ o₀ U h n C c F S _ of fin stock lies odd full both old wide floor ⟨ac, am, early, gap, C0⟩ rows
  obtain ⟨M', f, gen, k⟩ := exists_isGeneratedInDegree c M
  choose inj range using k
  obtain ⟨Δ, κ, new, less, keep⟩ := Γ.exists_inside of f inj range (Γ.good ac)
  have cp : Cvx O.p := Weak.isConvex_of_ample am; have half : Cvx ((2 : ℝ)⁻¹ • O.p) := cp.smul (by simp)
  have good {a} (k : Cvx (a - O.p)) : Weak.ample H a := add_sub_cancel O.p a ▸ (Weak.ample H).add am k
  have inner {a} (k : Cvx (a - O.p)) : Weak.ample H (a - c) := add_sub_cancel ((2 : ℝ)⁻¹ • O.p) (a - c) ▸
    (Weak.ample H).add (Transport.IsAmple.smul (A := X.self.all.rich H) am (by simp)) (show Cvx (a - c - (2 : ℝ)⁻¹ • O.p) from (k.add early).congr)
  have slim : IsSlim M' := fun a cv => have := fin cv
    ⟨ne_top_of_le_ne_top (Rk.ne_top ⊤ ⊥) (Robustness.Link.gauge_le Rk (f.app a).hom fun _ _ => ⟨trivial, fun z => inj a (z.trans (map_zero _).symm)⟩)⟩
  have stout := main small.2.2 slim gen ⟨Weak.isConvex_of_ample ac, early⟩ ⟨cp, wide⟩ fun t i => have _ := fin (wide.1.add (cp.smul ((inv_pos.2 two_pos).le.trans i.1)))
    (old t i).imp (ENNReal.toReal_mono (Rk.ne_top ⊤ ⊥) (Robustness.Link.gauge_le Rk (f.app _).hom fun _ _ => ⟨trivial, fun z => inj _ (z.trans (map_zero _).symm)⟩)).trans
      fun k x j => (k x j).mono f (inj _) le_rfl
  have inside : IsInside O low k₀ o₀ h f g U n η θ := by
    refine ⟨by simpa only [range] using full, both, fun a m => gen.isGeneratedInDegree_add gap (rows a m).2.1, fun a m b clean cv narrow => ?_, fun a m δ z => ?_⟩
    swap
    · have k : Cvx (low a - O.p) := ((rows a m).2.2.1.add cp).congr
      obtain ⟨r, r0, onto⟩ := (((Δ.eventually_onto new slim gen ac (inner k) (half_pos z))).and self_mem_nhdsWithin).exists.imp fun _ => And.symm
      filter_upwards [Γ.eventually_ker of fin (good k) O.p (half_pos z), eventually_below O.p r0, Ioc_mem_nhdsGT r0] with θ ker dom i e narrow s mem large
      rw [← add_halves δ, ENNReal.ofReal_add (half_pos z).le (half_pos z).le]
      exact (rk_falls f).trans (add_le_add (onto 0 ⟨le_rfl, le_of_lt r0⟩ (by simp) narrow.1.congr (narrow.2.add dom).congr (Summit.Model.Over.mem_step mem _) (by linarith only [large, i.2]))
        (ker narrow mem large))
    obtain ⟨⟨z, mem, unit⟩, up, -, p, q⟩ := And.intro (X.self.exists_central cv) (rows a m)
    have : Cvx (b - F - O.p) := ((((floor a m).add up).add narrow).add (cp.smul (sub_nonneg.2 small.2.2))).congr
    have large := (sub_le_self 1 small.2.1.le).trans (isUnit_iff_rank.1 (unit.map X.self.fn)).ge
    rw [← add_halves η, ENNReal.ofReal_add (half_pos η0).le (half_pos η0).le]
    exact ⟨((this.add cp).add wide.1).congr, z, (rk_falls f).trans (add_le_add ((stout θ small.2 this (q.add cp).congr cv (narrow.add up).congr mem large).trans
      (ENNReal.ofReal_le_ofReal ((congrArg ω' (max_self θ)).trans_le small.1))) (clean cv (narrow.add up).congr mem large))⟩
  choose W' e image using fun j => Summit.Prime.StrongRankDescent.exists_sub (M := W j) (Products.GradedSubmodules.map (g j) (Products.GradedSubmodules.gen (M := M) (a := c) ⊤)).1 fun _ _ _ _ _ m =>
    (Products.GradedSubmodules.map (g j) (Products.GradedSubmodules.gen (M := M) (a := c) ⊤)).2 _ _ _ m
  have each j a : ∃ u : M'.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] (W' j).obj a, ∀ v, ((e j).app a).hom (u v) = ((g j).app a).hom ((f.app a).hom v) :=
    ⟨(LinearEquiv.ofInjective ((e j).app a).hom (image j a).1).symm.toLinearMap ∘ₗ (((g j).app a).hom ∘ₗ (f.app a).hom).codRestrict _ fun v => (image j a).2.ge ⟨_, (range a).le ⟨v, rfl⟩, rfl⟩,
      fun _ => LinearEquiv.ofInjective_symm_apply (h := (image j a).1) ..⟩
  choose u val using each
  let g' j : M' ⟶ W' j := ⟨fun a => ModuleCat.ofHom (u j a), fun a b x => ModuleCat.hom_ext (LinearMap.ext fun v => (image j b).1 <|
    (val j b _).trans (congr($((f ≫ g j).comm a b x) v).trans ((congrArg _ (val j a v).symm).trans congr($((e j).comm a b x) (u j a v)).symm)))⟩
  refine ⟨M', W', g', e, _, Δ, κ, new, slim, stout, stock.inside (g' := g') inside fin inj e (fun j => by ext a v; exact val j a v) (fun j a => ⟨fun w => ?_, (image j a).1⟩) ⟨η0.le, C0, cp⟩,
    less, image, fun a m => keep (Γ.good (good ((rows a m).2.2.1.add cp).congr)) Set.subset_union_left (lies a m), fun j a m => ?_,
    fun a b k cv _ z => Δ.steady new slim gen ac (inner k) cv cp z⟩
  · obtain ⟨_, m, eq⟩ := (image j a).2.le ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := (range a).ge m
    exact ⟨v, (image j a).1 ((val j a v).trans eq)⟩
  convert keep (Γ.good (good (((rows a m).2.2.1.add cp).add (rows a m).1).congr)) subset_rfl (odd j a m) using 2
  exact Submodule.ext fun v => (map_eq_zero_iff _ (image j a).1).symm.trans (val j a v).congr_left

end FormsAsCovers.Summit.Robustness.Values
