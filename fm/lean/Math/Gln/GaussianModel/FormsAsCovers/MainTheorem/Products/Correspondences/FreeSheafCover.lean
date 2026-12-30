import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.SheafCopies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.DiagramLimits

noncomputable section

namespace FormsAsCovers.Summit.Products.Roofs

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Model.Over Summit.Free
open Transport (Ultra wideUnits)
open Rate.Seed (dim dim_mono dim_map dim_nonneg ofReal_dim)
open Submodule (span)

section
variable {K V W : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W]

theorem saturated_iInf {α : Sort*} {U : α → Submodule Kᵐᵒᵖ V} (h : ∀ i, Saturated (U i)) : Saturated (⨅ i, U i) :=
  fun _ z => le_iInf fun i => h i (le_zero_iff.1 ((Rk.anti_right (iInf_le U i)).trans z.le))

theorem saturated_comap {U : Submodule Kᵐᵒᵖ W} (h : Saturated U) (f : V →ₗ[Kᵐᵒᵖ] W) : Saturated (U.comap f) :=
  fun _ z => Submodule.map_le_iff_le_comap.1 (h (le_zero_iff.1 ((Rk.anti_right (Submodule.map_comap_le f U)).trans ((Rk.map_le ..).trans z.le))))

theorem dim_ker_pairs [Module.Finite Kᵐᵒᵖ V] (f : V →ₗ[Kᵐᵒᵖ] W) : dim (f.compLeft Bool).ker ⊥ = 2 * dim f.ker ⊥ := by
  rw [LinearMap.ker_compLeft, ← Submodule.pi_univ_bot, Rate.Seed.dim_pi]; simp

end

variable {P ι : Type} [Divisors P] [Fintype ι] {d n₀ n : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {h v b : Deg H} {r ω ρ Λ ε : ℝ}

set_option maxHeartbeats 1000000 in
theorem exists_pair (plain : IsPlain M) (c : IsConvex v.1) (e : h + v = b) {s : ι → Y.Ring} (m : ∀ j, s j ∈ Y.all.sec v) (z : 0 < n) (thin : Kernels M h v ω) (ω0 : 0 ≤ ω)
    (pos : 0 < Λ) (l : n * (2 * Model.dim M b) < Λ * ρ) (p : 0 < ε) {Z : Submodule Y.Cᵐᵒᵖ (Bool → M.obj h)} {W : Submodule Y.Cᵐᵒᵖ (Bool → M.obj b)} (sat : Saturated W)
    (into : ∀ s ∈ Y.all.sec v, ∀ z ∈ Z, (fun c => Model.Over.mul M h b s (z c)) ∈ W) : ∃ ξ : Bool → M.obj h, (∀ c, IsOdd M (ξ c)) ∧
      (∀ c, MulOpposite.op (od (corner Y.C n)) • ξ c = ξ c) ∧ letI V := span Y.Cᵐᵒᵖ (.range fun j c => Model.Over.mul M h b (s j) (ξ c))
        V ≤ W ∧ dim Z ⊥ * (excess Y.C Λ (.range (Y.fn <| s ·)) ∅ - ρ) ≤ dim V ⊥ + 2 * ω + ε := by
  subst e
  have := plain.space
  obtain ⟨N, eq⟩ : ∃ N : GradedSubmodules (power M Bool), ∀ a, N.1 a = ⨅ x, W.comap ((power M Bool).act a (h + v) x).hom := by
    refine ⟨⟨_, fun a b y w k => (Submodule.mem_iInf _).2 fun x => ?_⟩, fun _ => rfl⟩
    obtain ⟨s, -, e⟩ := Model.exists_part a b y
    rw [Submodule.mem_comap, e, ← ModuleCat.comp_apply, GrMod.act_comp _ (Tests.Filtration.of_mem ..)]
    exact (Submodule.mem_iInf _).1 k _
  have good : IsPlain (GradedSubmodules.mod N) := ⟨fun a => .of_fg (M := Bool → M.obj a) (saturated_iff_fg.1 (eq a ▸ saturated_iInf fun _ => saturated_comap sat _)), fun a =>
    let ⟨_, f, o⟩ := plain.isOver a
    IsOver.sub (M := power M Bool) (Model.IsEven.pi (β := Bool) (ρ := fun c v => Model.Over.mul M a a (Y.const c) v) o) (GradedSubmodules.incl N) (by simp [GradedSubmodules.incl])⟩
  have len a : Model.dim (GradedSubmodules.mod N) a = dim (V := Bool → M.obj a) (N.1 a) ⊥ := by
    conv_rhs => rw [← (N.1 a).map_subtype_top, dim_map, Submodule.comap_bot, Submodule.ker_subtype]
    rfl
  obtain ⟨ξ, odd, small, large⟩ := good.exists_generator (h := h) (ω := 2 * ω) (ρ := ρ) c m z (fun s m u => by
    have one := dim_le_of_injective (W := Bool → M.obj h) (U := (Model.Over.mul (GradedSubmodules.mod N) h (h + v) s).hom.ker) (U' := ((Model.Over.mul M h (h + v) s).hom.compLeft Bool).ker)
      (N.1 h).injective_subtype fun w z => congrArg Subtype.val (LinearMap.mem_ker.1 z)
    rw [dim_ker_pairs, dim, dim, Model.ker_eq (plain.isOver h).finite] at one
    linarith [(Model.ker_eq (b := h + v) (s := s) (good.isOver h).finite).ge.trans one, thin s m u]) pos (lt_of_le_of_lt (by
      gcongr; rw [len]
      simpa using! (dim_mono (X := N.1 (h + v)) (fun _ _ => rfl) le_rfl).trans (dim_ker_pairs (0 : Module.End Y.Cᵐᵒᵖ (M.obj (h + v)))).le) l) p
  refine ⟨ξ.1, fun i c => congr($(odd c).1 i), fun i => congr($(small).1 i), Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (Submodule.mem_iInf _).1 ((eq h).le ξ.2) _), ?_⟩
  obtain neg | pos := le_total (excess Y.C Λ (.range (Y.fn <| s ·)) ∅ - ρ) 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (dim_nonneg ..) neg).trans (add_nonneg (add_nonneg (dim_nonneg ..) (by positivity)) p.le)
  rw [len] at large
  refine le_trans (mul_le_mul_of_nonneg_right (dim_mono (fun w k => (eq h).ge ((Submodule.mem_iInf _).2 fun x => ?_)) le_rfl) pos) (large.trans ?_)
  · obtain ⟨s, m, e⟩ := Model.exists_part h (h + v) x
    rw [e]; exact into s (by rwa [add_sub_cancel_left] at m) w k
  · gcongr ?_ + _ + _
    exact dim_le_of_injective (W := Bool → M.obj (h + v)) (N.1 _).injective_subtype (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨j, rfl⟩))

variable (n₀) in
set_option maxHeartbeats 2000000 in
theorem exists_cover (L : Flat fun _ => M) (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.toFilter fun _ => M) (c : IsConvex v.1) (vol : 0 < X.vol v) (pos : 0 < r) (ω0 : 0 ≤ ω) :
    ∃ U : Ultra n₀ tripleUltrafilter M (spread L.mod), ∀ h, IsSteady M h → Kernels M h v ω → ∀ (Z : Submodule Y.Cᵐᵒᵖ (Bool → M.obj h)) (W : Submodule Y.Cᵐᵒᵖ (Bool → M.obj (v + h))),
      Saturated W → (∀ s ∈ Y.all.sec v, ∀ z ∈ Z, (fun c => Model.Over.mul M h (v + h) s (z c)) ∈ W) → ∃ (V : _ → _) (u : Bool → (Free.module Y pos H ⟶ (spread L.mod).twist h)),
        (LinearMap.pi fun c => (((u c).app v).hom : _ →ₗ[_] (spread L.mod).obj (v + h))).range = limit U V ∧ (∀ q, V q ≤ W) ∧
          ∀ x < dim Z ⊥ * (1 - 2 * Model.dim M (v + h) / (r * X.vol v)) - 2 * ω, ∀ᶠ q in tripleUltrafilter, x ≤ dim (V q) ⊥ := by
  obtain ⟨Q, σ, near, lim, unit, y, null, k⟩ := exists_clears Y c vol
  have _ (q) := ((finite_pad Y Q q).image od).fintype
  choose β mβ e using fun q (a : od '' pad Y Q q) => k q a a.2
  obtain ⟨δ, z, tiny⟩ : Nonempty Model.Tiny := inferInstance
  have κ0 q : (0 : ℝ) < κ Y pos q := mod_cast κ_pos Y pos q
  obtain ⟨θ, eθ⟩ : ∃ θ : wideUnits Y, mk₃ σ = θ⁻¹.1.1 := by
    obtain ⟨u, eu, mu, iu⟩ := IsNarrow.exists ⟨lim, unit⟩ v
    rw [sub_self] at mu iu; exact ⟨⟨u⁻¹, iu, mu⟩, eu⟩
  obtain ⟨U, sends⟩ := exists_flat n₀ L big thick θ
  have back (θ : wideUnits Y) (a w) : act L a a θ⁻¹.1.1 (act L a a θ.1.1 w) = w := by
    rw [act_act L (Transport.Twist.unit_mem θ a) (Transport.Twist.unit_mem θ⁻¹ a), show θ⁻¹.1.1 * θ.1.1 = 1 from θ.1.inv_mul, act_one]
  refine ⟨ultraSpread U, fun h steady thin Z W sat into => ?_⟩
  choose ξ odd small le large using fun q => exists_pair (ρ := 2 * Model.dim M (v + h) / (r * X.vol v) + δ q) steady.plain c (add_comm h v) (mβ q) (κ_pos Y pos q) thin ω0
    (mul_pos (κ0 q) (mul_pos pos vol)) (by have := z q; have := κ0 q; rw [mul_assoc, mul_add, mul_div_cancel₀ _ (by positivity)]; gcongr; exact lt_add_of_pos_right _ (by positivity))
    (z q) sat into
  have seed i : IsSeed M (κ Y pos) (ξ · i) := ⟨(odd · i), (small · i)⟩
  choose φ spec using fun i => exists_hom L big steady (seed i)
  let w q a i := Model.Over.mul M h (v + h) (β q a) (ξ q i)
  have value (x : ∀ q, od '' pad Y Q q → Y.C) (p : rows Y pos v) (eq : vec Y pos (fun q => comb (fun a : od '' pad Y Q q => ev a.1) (x q)) = p) (i) :
      unspread L.mod (v + h) ((φ i).app v p) = act L _ _ θ.1.1 (L.lim (v + h) fun q => comb (w q) (x q) i) := by
    have gives := gives_comb (L := L) (ξ := (ξ · i)) (n := κ Y pos) (b := v + h) null (by rwa [add_sub_cancel_right]) e x
    have mem q := (span_ev (od '' pad Y Q q)).ge ⟨x q, rfl⟩
    rw [← back θ _ (L.lim _ _), ← eθ] at gives
    rw [show (fun q => comb (w q) (x q) i) = fun q => comb (w q · i) (x q) by simp]
    exact Sends.unique big steady (seed i) ⟨_, _, _, near, ⟨lim, unit⟩, _, mem, eq, gives⟩ (spec i v p (.inr ⟨_, _, near, le_rfl, _, mem, eq⟩))
  refine ⟨fun q => span _ (.range (w q)), φ, le_antisymm ?_ (Submodule.span_le.2 ?_), le, fun x l => ?_⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨t, mem, eq⟩ := (rows_eq near).le p.2
    choose x ex using fun q => (span_ev (od '' pad Y Q q)).le (mem q)
    have := steady.plain.space (v + h)
    have this (q : ℕ × ℕ × ℕ) : ∃ π : (Bool → M.obj (v + h)) →ₗ[Y.Cᵐᵒᵖ] span Y.Cᵐᵒᵖ (.range (w q)), ∀ x : span Y.Cᵐᵒᵖ (.range (w q)), π x = x :=
      have : IsLat Y.C (span Y.Cᵐᵒᵖ (.range (w q))) := .of_fg (Submodule.fg_span (Set.finite_range _))
      (exists_extension (K := Y.C) (span Y.Cᵐᵒᵖ (.range (w q))).injective_subtype id (fun _ _ => rfl) fun _ _ => rfl :)
    choose π fix using this
    have one (j : Bool) : _ ∈ limit (ultraSpread U) fun q => span _ (.range (w q)) := Submodule.subset_span ⟨v + h,
      fun q i => ModuleCat.ofHom (.proj i ∘ₗ Submodule.subtype _ ∘ₗ π q ∘ₗ .single _ (fun _ => M.obj (v + h)) j),
      (unspread L.mod _).symm (act L _ _ θ.1.1 (L.lim (v + h) fun q => comb (w q) (x q) j)), .of_forall fun q y => (π q _).2, rfl⟩
    refine Eq.subst (motive := (· ∈ limit _ _)) (funext fun i => .trans ?_ (value x p (funext ex ▸ eq) i).symm) (add_mem (one true) (one false))
    refine (congrArg₂ (· + ·) (sends (v + h) (v + h) _ _) (sends (v + h) (v + h) _ _)).trans ?_
    refine ((act L (v + h) (v + h) θ.1.1).map_add _ _).symm.trans (congrArg _ (((L.lim (v + h)).map_add _ _).symm.trans (congrArg _ (funext fun q => ?_))))
    have := (map_add (π q) (Pi.single true (comb (w q) (x q) true)) (Pi.single false (comb (w q) (x q) false))).symm.trans
      ((congrArg _ ((Fintype.sum_bool _).symm.trans (Finset.univ_sum_single (comb (w q) (x q))))).trans (fix q ⟨_, (Free.range_comb (w q)).le ⟨x q, rfl⟩⟩))
    exact congrFun (congrArg Subtype.val this) i
  · rintro _ ⟨a, u, p, into, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, (unspread L.mod a).symm (act L a a θ.1.1 (L.lim a t)) = p :=
      (L.lim_surjective (act L a a θ⁻¹.1.1 (unspread L.mod a p))).imp fun _ e => by rw [e]; exact back θ⁻¹ a _
    obtain ⟨x, ex⟩ := Filter.skolem.1 (into.mono fun q m => LinearMap.mem_range.1 ((Free.range_comb (w q)).ge (m (t q))))
    refine ⟨⟨_, (rows_eq near).ge ⟨_, fun q => (span_ev (od '' pad Y Q q)).ge ⟨x q, rfl⟩, rfl⟩⟩, funext fun i => (value x _ rfl i).trans (.trans ?_ (sends a _ (u · i) t).symm)⟩
    refine congrArg _ (sub_eq_zero.1 ((map_sub ..).symm.trans (L.lim_eq_zero.2 (tendsto_const_nhds.congr' (ex.mono fun q e => ?_)))))
    simp only [Pi.sub_apply, e, sub_self, Submodule.span_zero_singleton]; simp
  have t := (((((isStable_odd_image₂ Y pos near _ (mul_pos pos vol)).sub (((tendsto_mk₃ σ).const_sub 1).add null)).sub (tiny.const_add (2 * Model.dim M (v + h) / (r * X.vol v)))).const_mul
    (dim Z ⊥)).sub_const (2 * ω)).sub tiny
  rw [div_self (by positivity), min_self, isUnit_iff_rank.1 unit] at t
  filter_upwards [t.eventually_const_le (u := x) (by linarith)] with q l
  have := excess_le_of_dvd (K := Y.C) (e q) (κ Y pos q * (r * X.vol v))
  rw [Subtype.range_coe] at this
  linarith [large q, mul_le_mul_of_nonneg_left this (dim_nonneg Z ⊥)]

end FormsAsCovers.Summit.Products.Roofs
