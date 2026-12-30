import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.FreeCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Saturation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage

noncomputable section
namespace FormsAsCovers.Summit
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound
open Submodule (span)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {h v b : Deg H} {r ω : ℝ}

namespace Free

theorem excess_le_of_dvd {K F ι : Type} [OpField K] [OpField F] [Consts K F] {a β : ι → F} {σ y : F} (e : ∀ j, y ∣ σ * a j - β j) (Λ) :
    excess K Λ (.range a) ∅ ≤ 1 - ‖σ‖ + ‖y‖ + excess K Λ (.range β) ∅ := by
  obtain ⟨w, reg⟩ := OpField.regular σ
  obtain ⟨u, l, k, sum⟩ := exists_ideal_sup K (1 - w * σ) (w * y)
  grw [rank_one_sub (by rw [mul_assoc, ← mul_assoc σ, reg]), rank_quasi_mul reg, rank_mul_le_right] at sum
  refine (excess_triangle _ ((w * ·) '' .range β) _).trans (add_le_add ((excess_le_norm (Set.range_subset_iff.2 fun j => ?_)).trans sum)
    (by simpa only [Set.image_empty] using excess_lmul (K := K) w (.range β) ∅))
  exact Submodule.mem_sup.2 ⟨w * β j, Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩, _, add_mem (l ⟨a j, rfl⟩) (k (mul_dvd_mul_left w (e j))), by noncomm_ring⟩

theorem exists_large_hom (L : Flat fun _ => M) (big : X.IsBig H) (steady : IsSteady M h) (c : IsConvex v.1) (vol : 0 < X.vol v) (pos : 0 < r) (thin : Kernels M h v ω) :
    ∃ φ : module Y pos H ⟶ (spread L.mod).twist h, dim M h * (1 - dim M (h + v) / (r * X.vol v)) - ω ≤ (Rk (φ.app v).hom.range ⊥).toReal := by
  obtain ⟨Q, σ, near, lim, unit, y, null, k⟩ := exists_clears Y c vol
  have _ (q) := ((finite_pad Y Q q).image od).fintype
  choose β mβ e using fun q (a : od '' pad Y Q q) => k q a a.2
  obtain ⟨δ, z, tiny⟩ : Nonempty Tiny := inferInstance
  have κ0 q : (0 : ℝ) < κ Y pos q := mod_cast κ_pos Y pos q
  choose ξ odd small large using fun q => steady.plain.exists_generator (ρ := dim M (h + v) / (r * X.vol v) + δ q) c (mβ q) (κ_pos Y pos q) thin (mul_pos (κ0 q) (mul_pos pos vol))
    (by have := z q; have := κ0 q; rw [mul_assoc, mul_add, mul_div_cancel₀ _ (by positivity)]; gcongr; exact lt_add_of_pos_right _ (by positivity)) (z q)
  obtain ⟨φ, spec⟩ := exists_hom L big steady ⟨odd, small⟩
  obtain ⟨u, eu, mu, iu⟩ := IsNarrow.exists ⟨lim, unit⟩ (v + h)
  let W : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj (v + h)) := ⟨(φ.app v).hom.range.toAddSubmonoid,
    MulOpposite.op_surjective.forall.2 ((MulAction.surjective regroup⁻¹).forall.2 fun c _ m => (φ.app v).hom.range.smul_mem (.op c) m)⟩
  refine ⟨φ, le_trans ?_ (congrArg _ (Rk_spread (M := L.mod) (a := v + h) (U := (φ.app v).hom.range) (V := ⊥) (U' := W) (V' := ⊥) (fun _ => .rfl) (by simp))).le⟩
  refine le_trans ?_ (ENNReal.toReal_mono (Rk.ne_top _ _) ((Rk.map_bot (act L (v + h) (v + h) u.1) W).trans_le (Rk.anti_right bot_le)))
  refine le_Rk_of_lim L (V := fun q => span _ (.range fun a => mul M h (v + h) (β q a) (ξ q))) (fun _ => Submodule.fg_span (Set.finite_range _)) (fun w m => ?_) fun x l => ?_
  · choose x ex using fun q => (range_comb _).ge (m q)
    have gives := gives_comb (L := L) (ξ := ξ) (n := κ Y pos) (b := v + h) null (by rwa [add_sub_cancel_right]) e x
    have back : act L _ (v + h) u.1 (act L _ (v + h) u⁻¹.1 (L.lim _ w)) = L.lim _ w := by rw [act_act L iu mu, u.mul_inv, act_one]
    have mem q := (span_ev (od '' pad Y Q q)).ge ⟨x q, rfl⟩
    rw [funext ex, ← back, ← eu] at gives
    have core : vec Y pos _ ∈ core Y pos v := .inr ⟨_, _, near, le_rfl, _, mem, rfl⟩
    exact ⟨_, ⟨⟨_, Rk.le_closure _ core⟩, Sends.unique big steady ⟨odd, small⟩ ⟨_, _, _, near, ⟨lim, unit⟩, _, mem, rfl, gives⟩ (spec v ⟨_, _⟩ core)⟩, back⟩
  have t := (((((isStable_odd_image₂ Y pos near _ (mul_pos pos vol)).sub (((tendsto_mk₃ σ).const_sub 1).add null)).sub (tiny.const_add (dim M (h + v) / (r * X.vol v)))).const_mul
    (dim M h)).sub_const ω).sub tiny
  rw [div_self (by positivity), min_self, isUnit_iff_rank.1 unit] at t
  filter_upwards [t.eventually_const_le (u := x) (by linarith)] with q l
  have := excess_le_of_dvd (K := Y.C) (e q) (κ Y pos q * (r * X.vol v))
  rw [Subtype.range_coe] at this
  rw [add_comm v h]
  linarith [large q, mul_le_mul_of_nonneg_left this (dim_nonneg (M := M) (a := h))]

theorem coker_succ_le {𝔸 : Axes (Y.all.deg H) d} (φ : M ⟶ N) {g : Deg H} (ex : IsExactAt 𝔸 N g) :
    Rk ⊤ (φ.app (g + (d + 1) • 𝔸.h)).hom.range ≤ (d + 1) * Rk ⊤ (φ.app (g + d • 𝔸.h)).hom.range := by
  classical
  let a (T : Finset (Fin (d + 1))) := g + T.card • 𝔸.h
  suffices Rk ⊤ (φ.app (a .univ)).hom.range ≤ ∑ i, Rk ⊤ (φ.app (a (Finset.univ.erase i))).hom.range by
    rwa [show a .univ = g + (d + 1) • 𝔸.h by simp [a], Finset.sum_congr rfl fun i _ => by rw [show a (Finset.univ.erase i) = g + d • 𝔸.h by simp [a]],
      Fin.sum_const, nsmul_eq_mul, Nat.cast_succ] at this
  refine (Rk.mono_left (X' := ⨆ i, (N.act (a (Finset.univ.erase i)) (a .univ) (𝔸.x i)).hom.range) fun v _ => ?_).trans
    ((Rk.iSup_le_sum ..).trans (Finset.sum_le_sum fun i _ => (Rk.range_left ..).trans_le (Rk.anti_right ?_)))
  · obtain ⟨w, e⟩ := (ex (Pi.single .univ v)).1 <| funext fun S => (koszul_apply ..).trans <| Finset.sum_eq_zero fun i _ => by
      rw [Pi.single_eq_of_ne fun e => by simpa using congrArg (i ∈ ·) e, map_zero, smul_zero]
    replace e := congrFun e .univ
    rw [koszul_apply, Pi.single_eq_same] at e
    exact e ▸ Submodule.sum_mem_iSup fun i => zsmul_mem (LinearMap.mem_range_self ..) _
  · rintro _ ⟨w, rfl⟩; exact ⟨_, congr($(φ.comm _ _ (𝔸.x i)) w)⟩

theorem coker_add_le (reg : IsRegular N) (φ : M ⟶ N.twist h) {c : ℝ} (p : 0 < c) (k : IsConvex (v - (d * c) • (convex P).polar H + h).1) :
    Rk ⊤ (φ.app (v + c • (convex P).polar H)).hom.range ≤ (d + 1) * Rk ⊤ (φ.app v).hom.range := by
  have A := Y.all.rich H
  have ex := isExactAt_of_good (𝔸 := A.axes p) (Divisors.smul_mem p.le H.2) (fun g c => Language.good_of_noZero (A.noZero p) (A.finer p) (reg g c)) k
  have cast {a b} (e : a = b) (k : Function.Exact (koszul (A.axes p) N a) (koszul (A.axes p) N a)) : Function.Exact (koszul (A.axes p) N b) (koszul (A.axes p) N b) := by
    subst e; exact k
  have := coker_succ_le (𝔸 := A.axes p) (g := v - (d * c) • (convex P).polar H) φ (cast (funext fun _ => add_right_comm ..) ex)
  rwa [show (A.axes p).h = c • (convex P).polar H from rfl, succ_nsmul, ← add_assoc, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, sub_add_cancel] at this

end Free

namespace Model.Over.Sheaf

structure IsLike (F : Y'.Sheaf H) (E : Y.Sheaf H) : Prop where
  size {g : Deg H} : IsConvex g.1 → F.size g = E.size g
  kills {D} : 0 ≤ D → Kills E.M D → Kills F.M D
  kernels {a v : Deg H} {r δ : ℝ} : IsConvex a.1 → IsConvex v.1 → 0 < δ → Kernels E.M a (v + δ • (convex P).polar H) r → Kernels F.M a v r

theorem IsLike.hilbert [NeZero d] {F : Y'.Sheaf H} {E : Y.Sheaf H} (k : F.IsLike E) : F.hilbert = E.hilbert :=
  polyFun_ext fun _ c => by rw [F.hilbert_eq c, E.hilbert_eq c, k.size c]

variable {E : Y.Sheaf H} {f : E.M ⟶ N} (t : E.IsTidy f) (L : Flat fun _ => N) (big : X.IsBig H)

include t in
theorem IsTidy.regular : IsRegular L.mod := L.isRegular fun _ c => (isExactAt_of_good H.2 (E.regular.of_iso f t.iso) c).fault (L.finite 0) ▸ tendsto_const_nhds

@[simps] def IsTidy.flat : Y.flat.Sheaf H := have o := (t.steady (h := (convex P).polar H) H.2).plain.isOver
  ⟨L.mod, L.isPlain fun _ => o, t.regular L, (t.regular L).thick (fun a => (L.isOver fun _ => o a).finite) (L.thick big t.thick (fun _ a _ => o a) (t.regular L))⟩

theorem IsTidy.isLike : (t.flat L big).spread.IsLike E where
  size {g} c := dim_spread.trans ((tendsto_nhds_unique (L.tendsto_dim g) tendsto_const_nhds).trans (dim_of_iso f (t.iso g c)))
  kills p k := (L.kills p fun a b l => by simp [reach, show N.act a b _ = 0 from t.kills k a b l]).spread p
  kernels {a _ _ _} x y p k := (L.kernels big (fun _ => (t.steady x).plain.isOver a) p y (.of_forall fun _ =>
    k.of_iso f (t.iso a x) (t.iso _ (Divisors.add_mem x (Divisors.add_mem y (Divisors.smul_mem p.le H.2)))))).spread

include t big in
theorem IsTidy.exists_cover (x : IsConvex h.1) (c : IsConvex v.1) (vol : 0 < X.vol v) (pos : 0 < r) :
    ∃ φ : Free.module Y pos H ⟶ (Over.spread L.mod).twist h, (Rk ⊤ (φ.app v).hom.range).toReal ≤ Over.thin E.M h v + E.size h * E.size (h + v) / (r * X.vol v) := by
  have y := t.iso (h + v) (Divisors.add_mem x c)
  have thin : Kernels E.M h v (Over.thin E.M h v + dim E.M h - dim E.M (h + v)) := fun s m u => by
    linarith [loss_eq (s := s) (E.finite h) (E.finite (h + v)), loss_le_thin (E.finite h) (E.finite _) m u, reach_le_left (b := h + v) (s := s) (E.finite h)]
  refine (Free.exists_large_hom L big (t.steady x) c vol pos (thin.of_iso f (t.iso h x) y)).imp fun φ l => ?_
  have e : (Rk ⊤ (φ.app v).hom.range).toReal + (Rk (φ.app v).hom.range ⊥).toReal = dim E.M (v + h) :=
    (Rk.real_add_of_le le_top bot_le ((t.flat L big).spread.finite (v + h))).trans ((t.isLike L big).size (g := v + h) (Divisors.add_mem c x))
  rw [dim_of_iso f (t.iso h x), dim_of_iso f y] at l
  change _ ≤ _ + dim E.M h * dim E.M (h + v) / _
  rw [mul_div_assoc]
  linarith [congrArg (dim E.M) (add_comm v h)]

include big in
theorem exists_cover (E : Y.Sheaf H) : ∃ F : Y.flat.Sheaf H, F.IsLike E ∧ ∀ h v : Deg H, IsConvex h.1 → IsConvex v.1 → 0 < X.vol v → ∀ r (pos : 0 < r),
    ∃ φ : (Free.sheaf Y pos H).M ⟶ F.M.twist h, (Rk ⊤ (φ.app v).hom.range).toReal ≤ Over.thin E.M h v + E.size h * E.size (h + v) / (r * X.vol v) := by
  obtain ⟨N, f, t⟩ := E.exists_tidy
  obtain ⟨L⟩ := nonempty_flat big (fun a => (ENNReal.exists_nat_gt ((t.steady (h := (convex P).polar H) H.2).plain.isOver a).finite).imp fun _ l _ => l.le) t.thick
  exact ⟨_, t.isLike L big, fun _ _ x c vol _ => t.exists_cover L big x c vol⟩

end Model.Over.Sheaf
end FormsAsCovers.Summit
