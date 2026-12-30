import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.LimitStability
import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Values

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Finset Filter Topology
open Transport (Ultra IsAmple Same)
open Summit.Model.Over (Flat Kernels spread unspread mul)
open First (mat mat_apply copied limAll)

local notation "I" => ℕ × ℕ × ℕ

variable {P κ : Type} [Divisors P] [Fintype κ] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M' : Y'.Mod H} {a b a₀ t : Deg H} {ε : ℝ}

local notation "𝐡" => Tests.Space.polar H

open Summit.Free Summit.Model.Over in
theorem exists_seed {ι : Type} [Fintype ι] {h v : Deg H} {n : ℕ} {ω ρ Λ : ℝ} (sheaf : IsSheaf M) (Z : GradedSubmodules M) (c : IsConvex v.1) (e : h + v = b) {s : ι → Y.Ring}
    (m : ∀ j, s j ∈ Y.all.sec v) (z : 0 < n) (thin : Kernels M h v ω) (pos : 0 < Λ) (l : n * dm (Z.1 b) < Λ * ρ) (p : 0 < ε) :
    ∃ ξ ∈ (closed Z).1 h, IsOdd M ξ ∧ MulOpposite.op (od (corner Y.C n)) • ξ = ξ ∧
      dm (Z.1 h) * (excess Y.C Λ (.range (Y.fn <| s ·)) ∅ - ρ) ≤ dm (.span Y.Cᵐᵒᵖ (.range fun j => mul M h b (s j) ξ)) + ω + ε := by
  subst e
  have := sheaf.plain.space; have := sheaf.lengths
  have good : Summit.Model.Over.IsPlain (GradedSubmodules.mod (closed Z)) := ⟨fun a => .of_fg (M := M.obj a) (saturated_iff_fg.1 (Rk.closed_closure _)), fun a =>
    (sheaf.plain.isOver a).sub (GradedSubmodules.incl _) (by simp [GradedSubmodules.incl])⟩
  have len (a) : Summit.Model.dim (GradedSubmodules.mod (closed Z)) a = dm (Z.1 a) := (length_top_subtype _).trans (congrArg ENNReal.toReal (Rk.closure_left ..))
  obtain ⟨ξ, odd, small, large⟩ := good.exists_generator (h := h) (ω := ω) (ρ := ρ) c m z (fun s m u => by
    have one := (length_map_of_injective ((closed Z).1 h).injective_subtype (mul (GradedSubmodules.mod (closed Z)) h (h + v) s).hom.ker).ge.trans
      (dim_submodule_mono (U' := (mul M h (h + v) s).hom.ker) (Submodule.map_le_iff_le_comap.2 fun w z => congrArg Subtype.val (LinearMap.mem_ker.1 z)))
    linarith [((Summit.Model.ker_eq (b := h + v) (s := s) (good.isOver h).finite).ge.trans one).trans (Summit.Model.ker_eq (sheaf.plain.isOver h).finite).le, thin s m u])
    pos (len _ ▸ l) p
  refine ⟨ξ.1, ξ.2, fun c => congr($(odd c).1), congr($(small).1), ?_⟩
  have := length_map_of_injective ((closed Z).1 (h + v)).injective_subtype (.span Y.Cᵐᵒᵖ (.range fun j => mul (GradedSubmodules.mod (closed Z)) h (h + v) (s j) ξ))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (len h ▸ large).trans (congrArg (· + ω + ε) this).ge

variable (Y) in
theorem tendsto_κ {r : ℝ} (pos : 0 < r) : Tendsto (Free.κ Y pos) tripleUltrafilter atTop := tendsto_atTop.2 fun k =>
  show ∀ᶠ n in late, ∀ᶠ _ : ℕ in late, ∀ᶠ i in late, k ≤ (Free.stage Y pos n).κ i from .of_forall fun n => .of_forall fun _ => (Free.stage Y pos n).κ_top.eventually_ge_atTop k

variable [∀ a, IsLat Y.C (M.obj a)] {L : Flat fun _ => M} (U : Limits L) [∀ a, IsLat Y.flat.C ((spread L.mod).obj a)] {h v : Deg H} {r ω x : ℝ}

include U in
theorem Limits.le_dim_of_eventually_le_dim {V : I → Submodule Y.Cᵐᵒᵖ (κ → M.obj a)} (fg : ∀ q, (V q).FG) {W : Submodule Y.flat.Cᵐᵒᵖ (κ → (spread L.mod).obj a)}
    (mem : ∀ v : I → _, (∀ q, v q ∈ V q) → (fun i => limVec L a (v · i)) ∈ W) (l : ∀ᶠ q in tripleUltrafilter, x ≤ dm (V q)) : x ≤ dm W := by
  choose p le null using fun q => First.exists_hull (V q)
  refine (ge_of_tendsto (U.U.rank (a := fun _ => a) (b := fun _ => a) fun q j i => ModuleCat.ofHom (First.entries (p q) j i)) (l.mono fun q l => l.trans ?_)).trans (dim_submodule_mono ?_)
  · change _ ≤ dm (mat (First.entries (p q))).range
    rw [First.mat_entries]; exact dim_submodule_mono (le q)
  rintro _ ⟨y, rfl⟩
  choose v e using fun i => L.lim_surjective (y i)
  refine Set.mem_of_eq_of_mem (s := (W : Set _)) (funext fun j => (mat_apply (fun j i => (U.U.lim a a fun q => ModuleCat.ofHom (First.entries (p q) j i)).hom) y j).trans ?_)
    (mem (fun q => mat (First.entries (p q)) (v · q)) fun q => by rw [First.mat_entries]; exact saturated_iff_fg.2 (fg q) ((Rk.real_eq_zero_iff).1 (null q)) ⟨_, rfl⟩)
  refine (sum_congr rfl fun i _ => (congrArg _ (e i).symm).trans (U.sends a a _ (v i))).trans ((map_sum ..).symm.trans (congrArg _ (funext fun q => ?_)))
  rw [mat_apply]; exact Finset.sum_apply ..

set_option maxHeartbeats 2000000 in
open Summit.Free Summit.Model.Over in
theorem Limits.exists_cover (steady : IsSteady M h) (p : IsConvex a₀.1) (V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a₀)) (am : IsAmple (Y.all.rich H) (v + h - a₀)) (c : IsConvex v.1)
    (vol : 0 < X.vol v) (pos : 0 < r) (thin : Kernels M h v ω) (lt : x < dm ((GradedSubmodules.gen (M := power M κ) V).1 h) - Fintype.card κ * ω) :
    ∃ (k : ℕ) (φ : κ → Fin k → (Free.module Y pos H ⟶ (spread L.mod).twist h)), letI R := (mat (V := (spread L.mod).obj (v + h)) fun j i => ((φ j i).app v).hom).range
      R ≤ U.space ((GradedSubmodules.gen (M := power M κ) V).1 (v + h)) ∧ x ≤ dm R := by
  have cv : IsConvex (v + h).1 := convex_add am.cv p
  have stable (θ : Transport.wideUnits Y) := U.stable (V := V) p am cv (Transport.Twist.unit_mem θ _)
  generalize GradedSubmodules.gen (M := power M κ) V = Z at *
  obtain ⟨k, k0, big⟩ := ((eventually_gt_atTop 0).and ((((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (dm (Z.1 (v + h)) / (r * X.vol v))).const_sub 1).const_mul
    (dm (Z.1 h))).sub_const (Fintype.card κ * ω)).eventually_const_lt (u := x) (by simpa))).exists
  obtain ⟨Q, σ, near, lim, unit, y, null, clear⟩ := exists_clears Y c vol
  have _ (q) := ((finite_pad Y Q q).image od).fintype
  choose β mβ e using fun q (a : od '' pad Y Q q) => clear q a a.2
  obtain ⟨δ, z, tiny⟩ : Nonempty Summit.Model.Tiny := inferInstance
  have κ0 q : (0 : ℝ) < Free.κ Y pos q := mod_cast κ_pos Y pos q
  obtain ⟨θ, eθ⟩ : ∃ θ : Transport.wideUnits Y, mk₃ σ = θ⁻¹.1.1 := by
    obtain ⟨u, eu, mu, iu⟩ := IsNarrow.exists ⟨lim, unit⟩ v
    rw [sub_self] at mu iu; exact ⟨⟨u⁻¹, iu, mu⟩, eu⟩
  have back (θ : Transport.wideUnits Y) (a w) : act L a a θ⁻¹.1.1 (act L a a θ.1.1 w) = w := by
    rw [Free.act_act L (Transport.Twist.unit_mem θ a) (Transport.Twist.unit_mem θ⁻¹ a), show θ⁻¹.1.1 * θ.1.1 = 1 from θ.1.inv_mul, act_one]
  choose ξ mem odd small large using fun q => exists_seed (n := Free.κ Y pos q / k + 1) (ρ := ((k : ℝ)⁻¹ + (Free.κ Y pos q : ℝ)⁻¹) * (dm (Z.1 (v + h)) / (r * X.vol v)) + δ q)
    (U.sheaf.pow κ) Z c (add_comm h v) (mβ q) (Nat.succ_pos _) (Lat.kernels_power κ thin) (mul_pos (κ0 q) (mul_pos pos vol)) (by
      have := z q; have := κ0 q; have := ex_nonneg (Z.1 (v + h)) ⊥
      grw [Nat.cast_succ, Nat.cast_div_le, mul_add _ _ (δ q)]; exact lt_add_of_le_of_pos (le_of_eq (by field_simp)) (by positivity)) (z q)
  choose A B split using fun q => QuaternionForms.Global.Polys.exists_sum_eq (corner Y.C (Free.κ Y pos q)) k _ (corner_spec (K := Y.C) (n := Free.κ Y pos q / k + 1)).1 (by
    rw [(corner_spec (K := Y.C)).2, (corner_spec (K := Y.C)).2, le_mul_inv_iff₀ (κ0 q), inv_mul_le_iff₀' (by positivity)]; exact_mod_cast (Nat.lt_mul_div_succ _ k0).le)
  let ζ (i q) := MulOpposite.op (od (A q i * corner Y.C (Free.κ Y pos q))) • ξ q
  have seed (j i) : IsSeed M (Free.κ Y pos) (ζ i · j) := ⟨fun q c => (map_smul (mul M h h _).hom ..).trans ((congrArg _ (congrFun (odd q c) j)).trans
      ((smul_smul ..).trans (.trans (congrArg (MulOpposite.op · • ξ q j) (commute_evenEmbedding_oddEmbedding ..).eq) (smul_smul ..).symm))),
    fun q => (smul_smul ..).trans (by rw [← MulOpposite.op_mul, ← map_mul, mul_assoc, (corner_spec (K := Y.C)).1]; rfl)⟩
  choose φ spec using fun j i => Free.exists_hom L U.big steady (seed j i)
  let w (i q a) : κ → M.obj (v + h) := mul (power M κ) h (v + h) (β q a) (ζ i q)
  have value (x : Fin k → ∀ q, od '' pad Y Q q → Y.C) (p : Fin k → Free.rows Y pos v) (eq : ∀ i, vec Y pos (fun q => comb (fun a : od '' pad Y Q q => ev a.1) (x i q)) = p i) :
      mat (V := (spread L.mod).obj (v + h)) (fun j i => ((φ j i).app v).hom) p = fun j => limitNearSectionAct L _ _ θ.1.1 (limVec L (v + h) fun q => (∑ i, comb (w i q) (x i q)) j) := by
    ext j
    rw [mat_apply, show (fun q => (∑ i, comb (w i q) (x i q)) j) = ∑ i, fun q => comb (w i q · j) (x i q) by ext; simp, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    have gives := gives_comb (L := L) (ξ := (ζ i · j)) (n := Free.κ Y pos) (b := v + h) null (by rwa [add_sub_cancel_right]) e (x i)
    have mem q := (span_ev (od '' pad Y Q q)).ge ⟨x i q, rfl⟩
    rw [← back θ _ (L.lim _ _), ← eθ] at gives
    exact Sends.unique U.big steady (seed j i) ⟨_, _, _, near, ⟨lim, unit⟩, _, mem, eq i, gives⟩ (spec j i v (p i) (.inr ⟨_, _, near, le_rfl, _, mem, eq i⟩))
  refine ⟨k, φ, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    choose t m eq using fun i => (rows_eq near).le (p i).2
    choose x ex using fun i q => (span_ev (od '' pad Y Q q)).le (m i q)
    refine mem_of_eq (Submodule.mem_comap.1 (stable θ ((U.mem cv ..).2 ⟨fun q => ∑ i, comb (w i q) (x i q), fun q => sum_mem fun i _ => ?_, rfl⟩)))
      (value x p fun i => funext (ex i) ▸ eq i)
    exact Submodule.span_le (p := (closed Z).1 _).2 (Set.range_subset_iff.2 fun a =>
      GradedSubmodules.act_mem (closed Z) (Submodule.smul_mem _ _ (mem q)) _ _) ((Free.range_comb (w i q)).le ⟨_, rfl⟩)
  refine le_trans ?_ (dim_submodule_mono (Submodule.map_comap_le ((limitNearSectionAct L (v + h) (v + h) θ.1.1).compLeft κ) _))
  rw [length_map_of_injective (f := (limitNearSectionAct L (v + h) (v + h) θ.1.1).compLeft κ) (Function.LeftInverse.injective (back θ (v + h))).comp_left]
  refine U.le_dim_of_eventually_le_dim (V := fun q => .span _ (.range fun a => mul (power M κ) h (v + h) (β q a) (ξ q))) (fun _ => Submodule.fg_span (Set.finite_range _)) (fun t m => ?_) ?_
  · have each (q) : ∃ x : Fin k → od '' pad Y Q q → Y.C, ∑ i, comb (w i q) (x i) = t q := by
      obtain ⟨x, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (m q)
      refine ⟨fun i a => od (B q i) * (x a).unop, ?_⟩
      rw [← e, ← small q, ← split q]
      simp only [w, ζ, Free.comb_apply, map_sum, map_smul, Finset.op_sum, sum_smul, smul_sum, map_mul, MulOpposite.op_mul, mul_smul, MulOpposite.op_unop]; exact sum_comm
    choose x eq using each
    exact ⟨fun i => ⟨_, (rows_eq near).ge ⟨_, fun q => (span_ev (od '' pad Y Q q)).ge ⟨x q i, rfl⟩, rfl⟩⟩, (value (fun i q => x q i) _ fun _ => rfl).trans (by simp only [eq]; rfl)⟩
  have t := (((((isStable_odd_image₂ Y pos near _ (mul_pos pos vol)).sub (((tendsto_mk₃ σ).const_sub 1).add null)).sub
    ((((tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_κ Y pos)).const_add (k : ℝ)⁻¹).mul_const (dm (Z.1 (v + h)) / (r * X.vol v))).add tiny)).const_mul
    (dm (Z.1 h))).sub_const (Fintype.card κ * ω)).sub tiny
  rw [div_self (by positivity), min_self, isUnit_iff_rank.1 unit] at t
  filter_upwards [t.eventually_const_le (u := x) (by linarith only [big])] with q l
  have := excess_le_of_dvd (K := Y.C) (e q) (Free.κ Y pos q * (r * X.vol v))
  rw [Subtype.range_coe] at this; rw [Function.comp_apply] at l
  linarith only [l, large q, mul_le_mul_of_nonneg_left this (ex_nonneg (Z.1 h) ⊥)]

end FormsAsCovers.Summit.Products.Rough
