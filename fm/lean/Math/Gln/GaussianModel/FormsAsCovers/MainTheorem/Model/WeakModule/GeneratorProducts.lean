import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Defs

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set Summit.Near
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)
open EvenSiteBaseChange (op_smul_mulVec pad_eq span_pad value)

local notation "I" => ℕ × ℕ × ℕ

variable {P α : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {G : Degrees H} {𝕋 : EvenSiteBaseChange Y} {a b h v : Deg H} {s : Y.Ring} {ε : ℝ} {U : P → ℝ} {σ : I → Y.Fn}

local notation "𝐡" => Tests.Space.polar H

variable (G 𝕋) in
structure Ready extends Action G 𝕋.change.j where
  spans {a : Deg H} {ε : ℝ} : G a → 0 < ε → ∃ᶠ θ in 𝓝[>] 0, ∃ D, toAction.Spans (Over.lower a θ) (θ • 𝐡) ε D

variable (H) in
def IsSmall (σ : I → Y.Fn) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ q in tripleUltrafilter, σ q ∈ Y.secs (ε • H.1)

theorem frequently_small (big : X.IsBig H) : ∃ᶠ σ in clearing Y H, IsSmall H σ := ((hasBasis_iInf_principal_finite _).inf_principal _).frequently_iff.2 fun Δ fin => by
  have mul {U σ τ} (s : IsSmall H τ) : Clears H U σ → Clears H U (τ * σ) := .imp fun Q => .imp_right fun h ε p => by
    filter_upwards [s _ (half_pos p), h _ (half_pos p)] with q ⟨t, m, (e : Y.fn t = _)⟩ ⟨y, l, h⟩
    refine ⟨τ q * y, by linarith [rank_mul_le_right (τ q) y], fun a i => let ⟨β, n, k⟩ := h a i; ⟨t * β, Y.sec_le (le_of_eq (by module)) (Y.all.mul m n), ?_⟩⟩
    rw [map_mul, e, Pi.mul_apply, mul_assoc, ← mul_sub]; exact mul_dvd_mul_left _ k
  suffices ∃ σ, IsSmall H σ ∧ IsUnit (mk₃ σ) ∧ ∀ U ∈ Δ, Clears H U σ from this.imp fun _ h => ⟨⟨mem_iInter₂.2 h.2.2, h.2.1⟩, h.1⟩
  induction Δ, fin using Finite.induction_on with
  | empty => exact ⟨1, fun _ p => .of_forall fun _ => ⟨1, Y.all.one (big.smul p).nonneg, map_one Y.fn⟩, by simp, nofun⟩
  | @insert U _ _ _ ih =>
    obtain ⟨⟨σ, small, unit, old⟩, Q, near⟩ := And.intro ih (X.exists_near U.2)
    obtain ⟨δ, τ, y, u, h⟩ := exists_clear (N := fun q => (Y.variety q.1).pad (Q q.1) q.2.2) big near (fun n => ((Y.variety n).tendsto_pad _).comp tendsto_snd_pairFilter) σ
    have tiny : IsSmall H (Y.fn <| τ ·) := fun ε p => (δ.2.2.eventually_le_const p).mono fun q l => ⟨_, Y.sec_le (smul_le_smul_of_nonneg_right l big.nonneg) (h q).1, rfl⟩
    refine ⟨σ * (Y.fn <| τ ·), fun ε p => ((small _ (half_pos p)).and (tiny _ (half_pos p))).mono fun q m => ?_, map_mul mk₃ σ _ ▸ unit.mul u,
      forall_mem_insert.2 ⟨mul small ⟨Q, near, fun ε p => (δ.2.2.eventually_le_const p).mono fun q l => ⟨_, (h q).2.2.1.trans l, fun a m => ((h q).2.2.2 a m).imp fun _ =>
        .imp_left (Y.sec_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right l big.nonneg)) ·)⟩⟩,
        fun V m => (congrArg _ (funext (h · |>.2.1))).mpr (mul tiny (old V m))⟩⟩
    simpa only [← add_smul, add_halves] using! mul_mem_sections_add m.1 m.2

namespace Ready
variable (A : Ready G 𝕋)

def proj (a) := limitMatrix fun _ => A.R.act a a 1

theorem commute_mat {S k} (m : s ∈ Y.all.sec ↑(b - a)) (o : Lies S s) (l : Lies Sᶜ k) (i j) : Commute (ev k) (A.R.act a b s i j) :=
  ((lies_move even l).apart (A.lies m o i j)
    ((disjoint_halves.mono_left (image_subset_range ..)).sup_right ((disjoint_image_iff even.injective).2 disjoint_compl_left))).commute

structure Seed where
  h : Deg H
  good : G h
  r : ℝ
  pos : 0 < r
  ξ : I → Fin (A.n h) → 𝕋.base.C
  odd (q i) : Lies (range odd) (ξ q i)
  small (q) : op (od (corner 𝕋.base.C (κ 𝕋.base pos q))) • ξ q = ξ q

namespace Seed
variable {A} (t : A.Seed) {q : I} {B : Set Y.Ring} {x : 𝕋.base.Fn × (Fin (A.n b) → 𝕋.base.C)}

def graph (B : Set Y.Ring) (q : I) (b : Deg H) : Submodule 𝕋.base.Cᵐᵒᵖ (𝕋.base.Fn × (Fin (A.n b) → 𝕋.base.C)) :=
  span _ ((fun s => (ev (𝕋.change.hom (Y.fn s)), A.R.act t.h b s *ᵥ t.ξ q)) '' (Y.all.sec ↑(b - t.h) ∩ B))

theorem commute (k i) : Commute (ev k) (t.ξ q i) := ((lies_ev k).apart (t.odd q i) disjoint_halves).commute

theorem exists_small (big : X.IsBig H) (g : G b) (p : 0 < ε) :
    ∃ η > 0, ∀ q y, ‖y‖ ≤ η → ∀ x ∈ t.graph univ q b, ev (𝕋.change.hom y) ∣ x.1 → ∀ i, ‖x.2 i‖ ≤ ε + ε := by
  obtain ⟨η, z, shared⟩ := A.exists_shared big t.good g p
  refine ⟨_, half_pos z, fun q y l x m dvd i => ?_⟩
  obtain ⟨m, k, v, rfl⟩ := Submodule.mem_span_set'.1 m
  choose s mem e using fun α => (v α).2
  simp only [← e, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk] at dvd ⊢
  obtain ⟨w, small, near⟩ := exists_relations_nearly_spanned 𝕋.change (Y.fn <| s ·) y (lt_min p (half_pos z))
  let f := Free.comb (C := 𝕋.base.C) fun α => A.R.act t.h b (s α) *ᵥ t.ξ q
  let W := A.shared t.h b w
  have few : Rk W ⊥ ≤ .ofReal ε := shared w (by linarith [min_le_right ε (η / 2)])
  have close : Rk (𝕋.base.Cᵐᵒᵖ ∙ f (k · |>.unop)) W ≤ .ofReal ε := by
    refine le_trans (Rk.mono ((Submodule.span_singleton_le_iff_mem ..).2 (Submodule.mem_map_of_mem ?_)) (Submodule.map_le_iff_le_comap.2 ?_))
      ((Rk.map_le f ..).trans ((Rk_push_le ev ..).trans (near.trans (ENNReal.ofReal_le_ofReal (min_le_left ..)))))
    · exact Submodule.span_mono (image_mono fun c m => by simpa using m) (Free.mem_span_ev (s := (𝕋.change.hom <| Y.fn <| s ·)) (x := (k · |>.unop)) dvd)
    refine Submodule.span_le.2 (forall_mem_image.2 fun x m => Submodule.span_le.2 ?_
      (map_mem_span ev ((ev : 𝕋.base.C →+* _).toAddMonoidHom.compLeft _) (fun _ _ => funext fun _ => map_mul ev ..) m))
    rintro _ ⟨_, ⟨c, dvd, rfl⟩, rfl⟩
    obtain ⟨u, sec, val, eq⟩ := A.exists_comb (mem · |>.1) c
    refine Submodule.mem_iSup_of_mem ⟨u, sec, by simpa [val] using dvd⟩ ⟨t.ξ q, ?_⟩
    rw [Mx.lin_apply, eq, sum_mulVec]
    exact Finset.sum_congr rfl fun _ _ => op_smul_mulVec _ (t.commute _)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((Rk_img (f (k · |>.unop) i)).ge.trans (le_trans ?_ (((Rk.triangle _ W _).trans (add_le_add close few)).trans_eq
    (ENNReal.ofReal_add p.le p.le).symm)))
  exact le_trans (by rw [Submodule.map_span, image_singleton, Submodule.map_bot]; rfl) (Rk.map_le (.proj i) ..)

theorem cut_mem (m : x ∈ t.graph B q b) : (cut 𝕋.base.C 𝕋.base.Fn (κ 𝕋.base t.pos q) * x.1, x.2) ∈ t.graph B q b := by
  refine (Submodule.span_le (p := (t.graph B q b).comap ((lmul _ _).prodMap .id))).2 ?_ m
  rintro _ ⟨s, m, rfl⟩
  refine (congrArg (· ∈ t.graph B q b) ?_).mpr ((t.graph B q b).smul_mem (op (od (corner _ (κ 𝕋.base t.pos q)))) (Submodule.subset_span ⟨s, m, rfl⟩))
  exact Prod.ext ((commute_evenEmbedding_oddEmbedding ..).eq.symm.trans (congrArg _ (map_oddEmbedding (emb 𝕋.base.C 𝕋.base.Fn) _).symm))
    ((congrArg _ (t.small q).symm).trans ((Mx.lin (A.R.act t.h b s)).map_smul ..))

theorem lim_eq_zero (big : X.IsBig H) (g : G b) {x : I → _} (m : ∀ᶠ q in tripleUltrafilter, x q ∈ t.graph univ q b) (h : IsNullModuloBase 𝕋.change (κ 𝕋.base t.pos) (x · |>.1)) (i) :
    mk₃ (x · |>.2 i) = 0 := norm_le_zero_iff.1 <| le_of_forall_pos_le_add fun e p => le_of_tendsto (tendsto_mk₃ _) <| by
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt p 3
  obtain ⟨η, z, small⟩ := t.exists_small big g p
  filter_upwards [m, h _ (lt_min z p)] with q m ⟨y, k, u, v, dvd⟩
  have : ‖(x q).2 i * (1 - k)‖ ≤ _ := small q y (le_min_iff.1 u).1 _ (Submodule.smul_mem _ (op (1 - k)) (t.cut_mem m)) dvd i
  rw [mul_one_sub] at this
  linarith [norm_sub_norm_le ((x q).2 i) ((x q).2 i * k), rank_mul_le_right ((x q).2 i) k, (le_min_iff.1 v).2]

def Sends (σ : I → Y.Fn) (b : Deg H) (v : FreeAmbientModule 𝕋.base t.pos) (w : Fin (A.n b) → 𝕋.base.flat.C) : Prop :=
  ∃ U Q z, X.Near U Q ∧ (∀ q, z q ∈ span 𝕋.base.Cᵐᵒᵖ (ev '' (od '' pad 𝕋.base Q q))) ∧ vec _ t.pos z = v ∧ ∃ x : I → _,
    (∀ q, x q ∈ t.graph {s | Lies (range TestsBoundedBy.odd) s} q b) ∧
      Shares (ev.comp (od.comp 𝕋.change.hom.toRingHom)) (fun q => ev (od (𝕋.change.hom (σ q))) * z q - (x q).1) ∧ (fun i => mk₃ (x · |>.2 i)) = w

variable {t} {v v' : FreeAmbientModule 𝕋.base t.pos} {w w' : Fin (A.n b) → 𝕋.base.flat.C}

theorem Sends.add : t.Sends σ b v w → t.Sends σ b v' w' → t.Sends σ b (v + v') (w + w') := by
  rintro ⟨U, Q, z, h, m, rfl, x, g, s, rfl⟩ ⟨V, R, z', k, n, rfl, x', g', s', rfl⟩
  have mono {Q R} (l : Q ≤ R) (q) : span 𝕋.base.Cᵐᵒᵖ (ev '' (od '' pad 𝕋.base Q q)) ≤ span _ (ev '' (od '' pad 𝕋.base R q)) :=
    Submodule.span_mono (image_mono (image_mono (image_mono ((𝕋.base.variety _).pad_mono (l _)))))
  exact ⟨_, _, z + z', h.sup k, fun q => add_mem (mono le_sup_left q (m q)) (mono le_sup_right q (n q)), map_add .., x + x', fun q => add_mem (g q) (g' q),
    (s.add s').dvd fun q => dvd_of_eq (by simp only [Pi.add_apply, Prod.fst_add, mul_add, add_sub_add_comm]), funext fun _ => map_add mk₃ ..⟩

theorem Sends.smul (c : 𝕋.base.flat.C) : t.Sends σ b v w → t.Sends σ b (op c • v) (op (regroup⁻¹ • c) • w) := by
  rintro ⟨U, Q, z, h, m, rfl, x, g, s, rfl⟩
  obtain ⟨c, rfl⟩ := mk₃_surjective (R := 𝕋.base.C) c
  exact ⟨U, Q, _, h, fun q => Submodule.smul_mem _ (op (regroup⁻¹ • c q)) (m q), (Free.op_vec ..).symm, _, fun q => Submodule.smul_mem _ (op (regroup⁻¹ • c q)) (g q),
    s.dvd fun q => ⟨emb _ _ (regroup⁻¹ • c q), by rw [sub_mul, mul_assoc]; rfl⟩, funext fun _ => by rw [smul_mk₃]; exact map_mul mk₃ ..⟩

theorem Sends.proj : t.Sends σ b v w → A.proj b *ᵥ w = w := by
  rintro ⟨-, -, -, -, -, -, x, g, -, rfl⟩
  have e q : A.R.act b b 1 *ᵥ (x q).2 = (x q).2 := LinearMap.eqOn_span (f := Mx.lin _ ∘ₗ .snd ..) (g := .snd ..)
    (forall_mem_image.2 fun _ m => (mulVec_mulVec ..).trans (congrArg (· *ᵥ _) (A.R.one_mul m.1))) (g q)
  exact (Flat.limitMatrix_mulVec₂ _ (x · |>.2)).trans (by simp only [e])

end Seed
variable {A} (big : X.IsBig H)

local instance (Q q) : Fintype (pad Y Q q) := (Free.finite_pad ..).fintype

theorem Seed.sends_comb (t : A.Seed) {Q} {y : I → Y.Fn} {β : ∀ q, pad Y Q q → Y.Ring} (near : X.Near U Q) (null : Tendsto (‖y ·‖) tripleUltrafilter (𝓝 0))
    (h : ∀ q a, β q a ∈ Y.all.sec ↑(b - t.h) ∧ Lies (range TestsBoundedBy.odd) (β q a) ∧ od (y q) ∣ od (σ q) * od a.1 - Y.fn (β q a)) (k : ∀ q, pad Y Q q → 𝕋.base.C) :
    t.Sends σ b (vec _ t.pos fun q => Free.comb (fun a : pad Y Q q => ev (od (𝕋.change.hom a))) (k q))
      fun i => mk₃ fun q => Free.comb (fun a => A.R.act t.h b (β q a) *ᵥ t.ξ q) (k q) i := by
  refine ⟨U, Q, _, near, fun q => (span_pad Q q).ge ⟨k q, rfl⟩, rfl, _,
    fun q => sum_mem (t := .univ) fun a _ => Submodule.smul_mem _ (op (k q a)) (Submodule.subset_span ⟨_, ⟨(h q a).1, (h q a).2.1⟩, rfl⟩),
    fun ε p => (null.eventually_le_const p).mono fun q l => ⟨_, l, ?_⟩, by simp only [Prod.snd_sum]; rfl⟩
  simp only [Prod.fst_sum, Free.comb_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun a _ => ?_
  simpa only [map_sub, map_mul, map_oddEmbedding, sub_mul, mul_assoc] using! (map_dvd ev (map_dvd 𝕋.change.hom (h q a).2.2)).mul_right (emb _ _ (k q a))

include big

theorem Seed.exists_sends (t : A.Seed) (c : Clears H U σ) (f : Fits U (b - t.h)) {x} (m : x ∈ rows 𝕋.base t.pos U) : ∃ w, t.Sends σ b x w := by
  obtain ⟨Q, y, β, near, null, h⟩ := c.exists_terms big f
  obtain ⟨z, i, rfl⟩ := (Free.rows_eq near).le m
  choose k e using fun q => (span_pad (𝕋 := 𝕋) Q q).le (i q)
  obtain rfl : _ = z := funext e
  exact ⟨_, t.sends_comb near null h k⟩

variable (A) in
theorem exists_seed {r ω D} (good : G h) (e : h + v = b) (spans : A.Spans h v ω D) (c : Clears H U σ) (unit : IsUnit (mk₃ σ)) (narrow : IsSmall H σ)
    (f : Fits U v) (vol : 0 < X.vol U) (pos : 0 < r) : ∃ (t : A.Seed) (W : Matrix (Fin (A.n b)) (Fin (A.n b)) 𝕋.base.flat.C), t.h = h ∧ t.r = r ∧
      A.R.dim h * (1 - D / (r * X.vol U)) - ω ≤ Mx.rk W ∧ ∀ j, ∃ x ∈ rows _ t.pos U, t.Sends σ b x (W · j) := by
  subst e
  obtain ⟨Q, y, β, near, null, k⟩ := c.exists_terms big f
  obtain ⟨δ, z, tiny⟩ : Nonempty Tiny := inferInstance
  have κ0 q : (0 : ℝ) < κ Y pos q := mod_cast Free.κ_pos Y pos q
  obtain ⟨ε, spans, (p : 0 < ε)⟩ := (Eventually.and spans self_mem_nhdsWithin).exists
  have fixed : ∀ᶠ q in tripleUltrafilter, NearlyFixed H ε (β q) := by
    filter_upwards [narrow ε p, null.eventually_le_const p, (tendsto_mk₃ σ).eventually_const_le (u := 1 - ε) (by linarith [isUnit_iff_rank.1 unit])] with q ⟨τ, m, (e : Y.fn τ = _)⟩ l u
    obtain ⟨g, moved⟩ := exists_move_on TestsBoundedBy.odd (countable_range τ)
    refine ⟨fun n => od (τ n), mem_of_eq_of_mem (funext fun n => moved _ ⟨n, rfl⟩) (Y.hasSwaps.copy g m), ?_⟩
    rw [← Summit.Near.auxMap_mk, e, norm_hom]
    exact ⟨u, od (y q), (norm_hom ..).trans_le l, fun a => let ⟨f, _, e⟩ := a.2; ⟨od f, by rw [map_oddEmbedding, e]; exact (k q a).2.2⟩⟩
  have each q : ∃ ξ : Fin (A.n h) → 𝕋.base.C, (∀ i, Lies (range odd) (ξ i)) ∧ op (od (corner 𝕋.base.C (κ Y pos q))) • ξ = ξ ∧ (NearlyFixed H ε (β q) →
      A.R.dim h * (excess Y.C (κ Y pos q * (r * X.vol U)) (range (Y.fn <| β q ·)) ∅ - (D / (r * X.vol U) + δ q)) ≤
        Rk.real (Free.comb (C := 𝕋.base.C) fun i => A.R.act h (h + v) (β q i) *ᵥ ξ).range ⊥ + ω) :=
    (em (NearlyFixed H ε (β q))).symm.elim (fun n => ⟨0, fun _ => .of_fixed smul_zero, smul_zero _, (absurd · n)⟩) fun n =>
      (spans n (ρ := D / (r * X.vol U) + δ q) (k q · |>.1) (Free.κ_pos Y pos q) (mul_pos (κ0 q) (mul_pos pos vol))
        (by have := z q; have := κ0 q; rw [mul_assoc, mul_add, mul_div_cancel₀ _ (by positivity)]; gcongr; exact lt_add_of_pos_right _ (by positivity))).imp fun _ k => ⟨k.1, k.2.1, fun _ => k.2.2⟩
  choose ξ odd small large using each
  choose W img using fun q => Mx.exists_eq_img (Submodule.fg_range (Free.comb (C := 𝕋.base.C) fun a => A.R.act h (h + v) (β q a) *ᵥ ξ q))
  let t : A.Seed := ⟨h, good, r, pos, ξ, odd, small⟩
  refine ⟨t, limitMatrix W, rfl, rfl, ?_, fun j => ?_⟩
  · have t := ((((Free.isStable_odd_image₂ Y pos near _ (mul_pos pos vol)).sub (((tendsto_mk₃ σ).const_sub 1).add null)).sub
      (tiny.const_add (D / (r * X.vol U)))).const_mul (A.R.dim h)).sub_const ω
    rw [div_self (by positivity), min_self, isUnit_iff_rank.1 unit] at t
    refine le_trans (by simp) (le_of_tendsto_of_tendsto t (tendsto_limitMatrix _) (fixed.mono fun q n => ?_))
    have := Free.excess_le_of_dvd (K := Y.C) (k q · |>.2.2) (κ Y pos q * (r * X.vol U))
    rw [← image_eq_range od, norm_hom od, norm_hom od] at this
    dsimp only; rw [Mx.rk, ← img]
    linarith [large q n, mul_le_mul_of_nonneg_left this (A.R.dim_nonneg h)]
  choose c e using fun q => (img q).ge (Mx.col_mem (W q) j)
  exact ⟨_, (Free.rows_eq near).ge ⟨_, fun q => (span_pad Q q).ge ⟨_, rfl⟩, rfl⟩, (congrArg _ (funext fun i => congrArg mk₃ (funext fun q => congrFun (e q) i))).mp
    (t.sends_comb (b := h + v) (β := β) near null (by rwa [add_sub_cancel_left]) c)⟩

end Ready

end FormsAsCovers.Summit.Weak
