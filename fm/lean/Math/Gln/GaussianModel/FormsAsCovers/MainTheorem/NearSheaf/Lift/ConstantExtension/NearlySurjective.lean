import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.SectionAsRatio
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Main

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)

local notation "I" => ℕ × ℕ × ℕ

variable {P α : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} (H : (convex P).Convex) {U : P → ℝ} {σ τ : I → Y.Fn}

def Clears (U : P → ℝ) (σ : I → Y.Fn) : Prop :=
  ∃ Q, X.Near U Q ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in tripleUltrafilter, ∃ y, ‖y‖ ≤ ε ∧ ∀ a ∈ pad Y Q q, ∃ β ∈ Y.all.sec (U + ε • H.1), y ∣ σ q * a - Y.fn β

variable (Y) in
def clearing : Filter (I → Y.Fn) := (⨅ U : (convex P).Convex, 𝓟 {σ | Clears H U σ}) ⊓ 𝓟 {σ | IsUnit (mk₃ σ)}

theorem eventually_clears (c : IsConvex U) : ∀ᶠ σ in clearing Y H, Clears H U σ := mem_inf_of_left (mem_iInf_of_mem ⟨U, c⟩ (mem_principal_self _))

theorem eventually_unit : ∀ᶠ σ in clearing Y H, IsUnit (mk₃ σ) := mem_inf_of_right (mem_principal_self _)

variable {H} {M : Y.Mod H} {a b h v : Deg H}

theorem clearing_neBot (big : X.IsBig H) : (clearing Y H).NeBot := ((hasBasis_iInf_principal_finite _).inf_principal _).neBot_iff.2 fun {Δ} fin => by
  let Small (σ : I → Y.Fn) := ∀ ε > (0 : ℝ), ∀ᶠ q in tripleUltrafilter, σ q ∈ Y.secs (ε • H.1)
  have mul {U σ τ} (s : Small τ) : Clears H U σ → Clears H U (τ * σ) := .imp fun Q => .imp_right fun h ε p => by
    filter_upwards [s _ (half_pos p), h _ (half_pos p)] with q ⟨t, m, (e : Y.fn t = _)⟩ ⟨y, l, h⟩
    refine ⟨τ q * y, by linarith [rank_mul_le_right (τ q) y], fun a i => let ⟨β, n, k⟩ := h a i; ⟨t * β, Y.sec_le (le_of_eq (by module)) (Y.all.mul m n), ?_⟩⟩
    rw [map_mul, e, Pi.mul_apply, mul_assoc, ← mul_sub]; exact mul_dvd_mul_left _ k
  suffices ∃ σ, Small σ ∧ IsUnit (mk₃ σ) ∧ ∀ U ∈ Δ, Clears H U σ from this.imp fun _ h => ⟨mem_iInter₂.2 h.2.2, h.2.1⟩
  induction Δ, fin using Finite.induction_on with
  | empty => exact ⟨1, fun _ p => .of_forall fun _ => ⟨1, Y.all.one (big.smul p).nonneg, map_one Y.fn⟩, by simp, nofun⟩
  | @insert U _ _ _ ih =>
    obtain ⟨⟨σ, small, unit, old⟩, Q, near⟩ := And.intro ih (X.exists_near U.2)
    obtain ⟨δ, τ, y, u, h⟩ := exists_clear (N := fun q => (Y.variety q.1).pad (Q q.1) q.2.2) big near (fun n => ((Y.variety n).tendsto_pad _).comp tendsto_snd_pairFilter) σ
    have tiny : Small (Y.fn <| τ ·) := fun ε p => (δ.2.2.eventually_le_const p).mono fun q l => ⟨_, Y.sec_le (smul_le_smul_of_nonneg_right l big.nonneg) (h q).1, rfl⟩
    refine ⟨σ * (Y.fn <| τ ·), fun ε p => ((small _ (half_pos p)).and (tiny _ (half_pos p))).mono fun q m => ?_, map_mul mk₃ σ _ ▸ unit.mul u,
      forall_mem_insert.2 ⟨mul small ⟨Q, near, fun ε p => (δ.2.2.eventually_le_const p).mono fun q l => ⟨_, (h q).2.2.1.trans l, fun a m => ((h q).2.2.2 a m).imp fun _ =>
        .imp_left (Y.sec_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right l big.nonneg)) ·)⟩⟩,
        fun V m => (congrArg _ (funext (h · |>.2.1))).mpr (mul tiny (old V m))⟩⟩
    simpa only [← add_smul, add_halves] using! mul_mem_sections_add m.1 m.2

def Fits (U : P → ℝ) (g : Deg H) : Prop := ∃ δ > (0 : ℝ), U + δ • H.1 ≤ g

theorem auxMap_mk (s : Y.Ring) : od (Y.fn s) = Y.fn fun n => od (s n) :=
  (map_move TestsBoundedBy.odd Y.fn (fun _ _ => (UltraPower.smul_mk ..).symm) s).symm.trans (congrArg _ (funext fun n => map_move _ (fun s : Y.Ring => s n) (fun _ _ => rfl) s))

theorem Clears.exists_terms (big : X.IsBig H) : Clears H U σ → Fits U v → ∃ (Q : _) (y : I → Y.Fn) (β : ∀ q, pad Y Q q → Y.Ring), X.Near U Q ∧
    Tendsto (‖y ·‖) tripleUltrafilter (𝓝 0) ∧ ∀ q a, β q a ∈ Y.all.sec v ∧ Lies (range TestsBoundedBy.odd) (β q a) ∧ od (y q) ∣ od (σ q) * od a.1 - Y.fn (β q a) := by
  rintro ⟨Q, near, h⟩ ⟨δ, p, l⟩
  obtain ⟨ε, h⟩ := Tiny.exists (p := fun q ε => ∃ y, ‖y‖ ≤ ε ∧ ∀ a : pad Y Q q, ∃ β ∈ Y.all.sec v, y ∣ σ q * a - Y.fn β)
    (fun _ => ⟨1, by simp, fun _ => ⟨0, zero_mem _, one_dvd _⟩⟩) fun ε z => (h _ (lt_min z p)).mono fun _ => .imp fun _ h => ⟨(le_min_iff.1 h.1).1, fun a =>
      (h.2 a a.2).imp fun _ => .imp_left (Y.sec_le ((add_le_add le_rfl (smul_le_smul_of_nonneg_right (min_le_right ..) big.nonneg)).trans l) ·)⟩
  choose y small β m e using h
  refine ⟨Q, y, fun q a n => od (β q a n), near, squeeze_zero (fun _ => norm_nonneg _) small ε.2.2, fun q a => ⟨?_, lies_pi.2 fun _ => lies_range_odd_oddEmbedding _, ?_⟩⟩
  · obtain ⟨g, e⟩ := exists_move_on TestsBoundedBy.odd (countable_range (β q a))
    exact mem_of_eq_of_mem (funext fun n => e _ ⟨n, rfl⟩) (Y.hasSwaps.copy g (m q a))
  · exact (map_dvd od (e q a)).trans (dvd_of_eq (by rw [map_sub, map_mul]; exact congrArg _ (auxMap_mk ..)))

namespace EvenSiteBaseChange
variable {𝕋 : EvenSiteBaseChange Y} {A : Shown M} (big : X.IsBig H)

local instance (Q q) : Fintype (pad Y Q q) := (Free.finite_pad ..).fintype

theorem span_pad (Q q) : span 𝕋.base.Cᵐᵒᵖ (ev '' (od '' pad 𝕋.base Q q)) = (Free.comb fun a : pad Y Q q => ev (od (𝕋.change.hom a))).range := by
  rw [Free.range_comb, pad_eq, image_image, image_image, image_eq_range]

theorem Seed.sends_comb (t : 𝕋.Seed A) {Q} {y : I → Y.Fn} {β : ∀ q, pad Y Q q → Y.Ring} (near : X.Near U Q) (null : Tendsto (‖y ·‖) tripleUltrafilter (𝓝 0))
    (h : ∀ q a, β q a ∈ Y.all.sec ↑(b - t.h) ∧ Lies (range TestsBoundedBy.odd) (β q a) ∧ od (y q) ∣ od (σ q) * od a.1 - Y.fn (β q a)) (k : ∀ q, pad Y Q q → 𝕋.base.C) :
    t.Sends σ b (vec _ t.pos fun q => Free.comb (fun a : pad Y Q q => ev (od (𝕋.change.hom a))) (k q))
      fun i => mk₃ fun q => Free.comb (fun a => (𝕋.mat A).act t.h b (β q a) *ᵥ t.ξ q) (k q) i := by
  refine ⟨U, Q, _, near, fun q => (span_pad Q q).ge ⟨k q, rfl⟩, rfl, _,
    fun q => sum_mem (t := .univ) fun a _ => Submodule.smul_mem _ (op (k q a)) (Submodule.subset_span ⟨_, ⟨(h q a).1, (h q a).2.1⟩, rfl⟩),
    fun ε p => (null.eventually_le_const p).mono fun q l => ⟨_, l, ?_⟩, by simp only [Prod.snd_sum]; rfl⟩
  simp only [Prod.fst_sum, Free.comb_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun a _ => ?_
  simpa only [map_sub, map_mul, map_oddEmbedding, sub_mul, mul_assoc] using! (map_dvd ev (map_dvd 𝕋.change.hom (h q a).2.2)).mul_right (emb _ _ (k q a))

include big

theorem Seed.exists_sends (t : 𝕋.Seed A) (c : Clears H U σ) (f : Fits U (b - t.h)) {x} (m : x ∈ rows 𝕋.base t.pos U) : ∃ w, t.Sends σ b x w := by
  obtain ⟨Q, y, β, near, null, h⟩ := c.exists_terms big f
  obtain ⟨z, i, rfl⟩ := (Free.rows_eq near).le m
  choose k e using fun q => (span_pad (𝕋 := 𝕋) Q q).le (i q)
  obtain rfl : _ = z := funext e
  exact ⟨_, t.sends_comb near null h k⟩

omit big in
theorem exists_corner (𝕋 : EvenSiteBaseChange Y) (n) : ∃ u w, od u * od (corner 𝕋.base.C n) * w = 𝕋.T (od (corner Y.C n)) := by
  obtain ⟨x, e⟩ := exists_oddEmbedding_eq (s := 𝕋.T (od (corner Y.C n))) (by simpa using 𝕋.lies (S := ∅) ((lies_range_odd_oddEmbedding (corner Y.C n)).mono subset_union_left))
  obtain ⟨u, w, k⟩ := exists_sum_factor (x := x) (y := corner _ n) one_pos (by rw [← norm_hom od x, e]; simp [corner_spec.2])
  exact ⟨u 0, od (w 0 * x), by rw [← map_mul, ← map_mul, ← e]; exact congrArg _ (by simpa [mul_assoc] using k)⟩

variable (𝕋 A) in
theorem exists_seed {r ω} (steady : IsSteady M h) (e : h + v = b) (convex : IsConvex v.1) (thin : Kernels M h v ω) (c : Clears H U σ) (unit : IsUnit (mk₃ σ))
    (f : Fits U v) (vol : 0 < X.vol U) (pos : 0 < r) : ∃ (t : 𝕋.Seed A) (W : Matrix (Fin (A.n b)) (Fin (A.n b)) 𝕋.base.flat.C), t.h = h ∧ t.r = r ∧
      dim M h * (1 - dim M b / (r * X.vol U)) - ω ≤ Mx.rk W ∧ ∀ j, ∃ x ∈ rows _ t.pos U, t.Sends σ b x (W · j) := by
  subst e
  obtain ⟨Q, y, β, near, null, k⟩ := c.exists_terms big f
  obtain ⟨δ, z, tiny⟩ : Nonempty Tiny := inferInstance
  have κ0 q : (0 : ℝ) < κ Y pos q := mod_cast Free.κ_pos Y pos q
  choose ξ odd small large using fun q => steady.plain.exists_generator (ρ := dim M (h + v) / (r * X.vol U) + δ q) convex (k q · |>.1) (Free.κ_pos Y pos q) thin
    (mul_pos (κ0 q) (mul_pos pos vol))
    (by have := z q; have := κ0 q; rw [mul_assoc, mul_add, mul_div_cancel₀ _ (by positivity)]; gcongr; exact lt_add_of_pos_right _ (by positivity)) (z q)
  choose u w conj using fun q => exists_corner 𝕋 (κ Y pos q)
  choose W img using fun q => Mx.exists_eq_img ((Submodule.fg_span (R := Y.Cᵐᵒᵖ) (finite_range fun a => Over.mul M h (h + v) (β q a) (ξ q))).map (A.ι _))
  have lies q i : Lies (range TestsBoundedBy.odd) (𝕋.T (A.ι h (ξ q) i)) := by
    simpa [Over.mul, Tests.Filtration.of_one, RamanujanBound.GrMod.act_one] using 𝕋.lies (A.lies_mul (S := ∅) (odd q) (Y.all.one_mem_sub h) (.of_fixed smul_one) i)
  let t : 𝕋.Seed A := ⟨h, steady, r, pos, fun q => op (od (u q) * od (corner _ (κ Y pos q))) • (𝕋.T ∘ A.ι h (ξ q)), fun q i =>
    (lies_prod.2 ⟨lies q i, lies_range_odd_oddEmbedding (u q * corner _ (κ Y pos q))⟩).of fun g e => by
      simpa only [← smul_mul', map_mul] using! congrArg (fun x => x.1 * x.2) (show (g • _, g • _) = _ from e),
    fun q => by rw [smul_smul, ← op_mul, mul_assoc, ← map_mul]; exact congrArg (fun c => op (_ * od c) • _) corner_spec.1⟩
  refine ⟨t, limitMatrix fun q => (W q).map 𝕋.T, rfl, rfl, ?_, fun j => ?_⟩
  · have t := (((((Free.isStable_odd_image₂ Y pos near _ (mul_pos pos vol)).sub (((tendsto_mk₃ σ).const_sub 1).add null)).sub
      (tiny.const_add (dim M (h + v) / (r * X.vol U)))).const_mul (dim M h)).sub_const ω).sub tiny
    rw [div_self (by positivity), min_self, isUnit_iff_rank.1 unit] at t
    refine le_trans (by simp) (le_of_tendsto_of_tendsto' t (tendsto_limitMatrix _) fun q => ?_)
    have := Free.excess_le_of_dvd (K := Y.C) (k q · |>.2.2) (κ Y pos q * (r * X.vol U))
    rw [← image_eq_range od, norm_hom od, norm_hom od] at this
    rw [Mx.rk_map (φ := 𝕋.T) (by simp), Mx.rk, ← img, Gauge.real, Rk.map_bot, LinearMap.ker_eq_bot.2 (A.injective _)]
    linarith [large q, mul_le_mul_of_nonneg_left this (dim_nonneg (M := M) (a := h))]
  have this q : ∃ c, A.ι (h + v) (Free.comb (C := Y.C) (fun a => Over.mul M h (h + v) (β q a) (ξ q)) c) = (W q · j) := by
    obtain ⟨x, m, e⟩ := (img q).ge ⟨Pi.single j 1, mulVec_single_one (W q) j⟩
    obtain ⟨c, rfl⟩ := (Free.range_comb _).ge m; exact ⟨c, e⟩
  choose c e using this
  refine ⟨_, (Free.rows_eq near).ge ⟨_, fun q => (span_pad Q q).ge ⟨_, rfl⟩, rfl⟩, (congrArg _ (funext fun i => congrArg mk₃ (funext fun q => ?_))).mp
    (t.sends_comb (b := h + v) (β := β) near null (by rwa [add_sub_cancel_left]) fun q a => w q * 𝕋.T (c q a))⟩
  have fix i : A.ι h (ξ q) i * od (corner Y.C (κ Y pos q)) = A.ι h (ξ q) i := by simpa using congr(A.ι h $(small q) i)
  refine .trans ?_ (congrArg 𝕋.T (congrFun (e q) i))
  simp only [Free.comb_apply, map_sum, map_smul, ← A.of.comm (mem_step (k q _).1 h), Finset.sum_apply, Pi.smul_apply, op_smul_eq_mul, mulVec, dotProduct, map_mul,
    Finset.sum_mul, t, Function.comp]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← fix, map_mul, ← conj]
  simp only [mul_assoc, mat_apply]

end EvenSiteBaseChange
end FormsAsCovers.Summit.Near
