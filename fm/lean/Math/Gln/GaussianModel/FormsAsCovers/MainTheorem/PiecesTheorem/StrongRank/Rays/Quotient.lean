import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.Product
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.CoveredModuleRank

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory QuaternionForms RamanujanBound Filter Topology Robustness Robustness.Link Robustness.Values Finset
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths ex_mono)
open Transport (IsAmple AreSmall)
open Transport.Frame (rowModuleFunctor)
open Summit.Near (EvenSiteBaseChange)
open Ranks (IsRank)
open Prime.StrongRankDescent hiding exists_true
open Products.Rough (convex_of convex_add convex_smul shift)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {h e g b W : Deg H} {N L : ℕ} {η m : ℝ} {M : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ)}

variable (d) in
def routes (K : ℕ) (h e : Deg H) : List (Deg H × Deg H) := letI x : ℝ := (K + (d + 2) : ℝ)⁻¹; [(h + e, 0), (h, (K + (2 * d + 3)) • e), (x • h + e, ((d + 1) * (1 - x)) • h)]

variable (h e W N η m M) in
structure IsWide (K : ℕ) : Prop where
  ample : IsAmple (Y.all.rich H) h
  cv : IsConvex e.1
  kills (a b : Deg H) : M.act a b (Y.all.of W 1) = 0
  rows : ∀ q ∈ routes d K h e, ∃ 𝔸 : Axes (Y.all.deg H) d, 𝔸.h = q.1 ∧ ∀ n ∈ Set.Icc 1 N, Ranks.koszulHomologyLength₃ 𝔸 M (n • q.1 + q.2) ≤ η ∧ len (M.obj (n • q.1 + q.2)) + η ≤ m

theorem IsWide.len_le {K} (w : IsWide h e W N η m M K) (n : ℕ) {a} (l : 1 ≤ n ∧ n ≤ N) (eq : n • (h + e) = a ∨ n • h + (K + (2 * d + 3)) • e = a) : len (M.obj a) + η ≤ m := by
  obtain rfl | rfl := eq
  exacts [add_zero (n • (h + e)) ▸ ((w.rows _ (.head _)).choose_spec.2 n l).2, ((w.rows _ (.tail _ (.head _))).choose_spec.2 n l).2]

theorem isAmple_and_nef_of_mem_routes {K q} (am : IsAmple (Y.all.rich H) h) (cv : e ∈ (Y.all.rich H).nef) (m : q ∈ routes d K h e) : IsAmple (Y.all.rich H) q.1 ∧ q.2 ∈ (Y.all.rich H).nef := by
  simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at m
  obtain rfl | rfl | rfl := m
  exacts [⟨am.add cv, zero_mem _⟩, ⟨am, nsmul_mem cv _⟩, ⟨(am.smul (by positivity)).add cv,
    (Y.all.rich H).nef.smul_mem (mul_nonneg (by positivity) (sub_nonneg.2 (inv_le_one_of_one_le₀ (by norm_cast; omega)))) am.nef⟩]

theorem IsWide.isRegularRay_of_isWide {K q} (w : IsWide h e W N η m M K) (mem : q ∈ routes d K h e) : IsRegularRay N η ((rowModuleFunctor _ _).obj M) q.1 q.2 W :=
  ⟨(isAmple_and_nef_of_mem_routes w.ample w.cv mem).1, (w.rows q mem).imp fun 𝔸 ⟨deg, k⟩ => ⟨deg, fun n l =>
    (congrArg (Products.Rough.submoduleKoszulLength 𝔸.cen · ⊤ _) deg).ge.trans (Products.Rough.koszulDefect_top_rowModule.trans_le (k n l).1)⟩, fun _ _ _ _ _ _ => gradedPoints_act_eq_zero (w.kills ..)⟩

theorem IsRegularRay.start {M} [HasLengths M] (r : IsRegularRay (𝕋 := 𝕋) N η M h b W) {I : Products.GradedSubmodules M} {δ v e₀ c a} {R K : ℕ} (first : Products.Rough.ex ⊤ (I.1 a) ≤ δ) (le : η ≤ δ)
    (l : L + Values.margin d ≤ R ∧ R + (d + 2) ≤ N) (cv : IsConvex c.1) (top : ∀ n ≤ L + Values.margin d, IsConvex (K • v - (n • h + c)).1) (p : (d + 1) • h + b = a := by module)
    (q : c + 2 • v + e₀ = a := by module) : IsTrack I v e₀ W K L ((d + 2) ^ R * δ) c h :=
  ⟨r.ample, cv, top, r.flaw.imp fun _ => .imp_right fun reg n ⟨_, _⟩ x e => by
    obtain rfl : (n + (d + 1)) • h + b = x := by linear_combination (norm := module) e + p - q
    exact ⟨(reg _ ⟨by omega, by omega⟩).trans (le.trans (le_mul_of_one_le_left ((Products.Rough.ex_nonneg ..).trans first) (one_le_pow₀ (by linarith [d.cast_nonneg (α := ℝ)])))),
      r.fills (n := n) le p first (by omega) l.2 (by rw [← p]; module), (r.kill _ ⟨by omega, by omega⟩ · _ rfl)⟩⟩

theorem quot_twists {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] {M : GrMod 𝒜 (ModuleCat.{0} R)}
    (Z : Products.GradedSubmodules M) {a b c e f : G} (k : b + a = f + (e + c)) :
    (Products.GradedSubmodules.quot (Products.Rough.twist Z a)).twist b = ((Products.GradedSubmodules.quot (Products.Rough.twist Z c)).twist e).twist f := by
  have key a : Products.GradedSubmodules.quot (Products.Rough.twist Z a) = (Products.GradedSubmodules.quot Z).twist a := rfl
  rw [key, key, twist_eq _ k, twist_eq (a := c) _ rfl, twist_eq _ rfl]

theorem quot_sheaf (E : Y.Sheaf H) (Z : Products.GradedSubmodules E.M) {a b c e f p q} (k : b + a = f + (e + c)) : (Products.GradedSubmodules.quot (M := (E.twist a p).M) (Products.Rough.twist Z a)).twist b =
    ((Products.GradedSubmodules.quot (M := (E.twist c q).M) (Products.Rough.twist Z c)).twist e).twist f := quot_twists Z k

variable [Fact (X.IsBig H)]

variable (h W L η m M) in
structure Serves {E : 𝕋.base.flat.Sheaf H} (S : Products.GradedSubmodules E.M) : Prop where
  tame (a : Deg H) : tame E.M a = ⊤
  link : Converts h (last d L) η ((((rowModuleFunctor _ _).obj M).twist ((d + 1) • h)).twist (1 • h)) S
  rows : letI Q := (Products.GradedSubmodules.quot S).twist ((d + 1) • h); ∃ y : Fin (d + 1) → Subring.center 𝕋.base.flat.Ring, (∀ i, (y i).1 ∈ 𝕋.base.flat.all.sec h) ∧
    ∀ i ∈ Icc 1 L, Link.rowKoszulLength Q y h (i • h) ≤ .ofReal (conversionConstantCost d * η) ∧ Summit.Model.dim Q (i • h) ≤ m
  kills : ∀ i ∈ Icc 1 L, ∀ a b, i • h = b → a + W = b → Summit.Model.Over.mul ((Products.GradedSubmodules.quot S).twist ((d + 1) • h)) a b 1 = 0

set_option maxHeartbeats 1600000 in
theorem serves {r : ℝ} {r0 : 0 < r} {S : Products.GradedSubmodules (Free.module 𝕋.base r0 H)} (am : IsAmple (𝕋.base.flat.all.rich H) h) (cv : IsConvex b.1)
    (link : Converts h (last d L) η ((((rowModuleFunctor _ _).obj M).twist ((d + 1) • h)).twist (1 • h)) (Products.Rough.twist S b))
    (size : ∀ j ≤ last d L, len (M.obj (j • h + 1 • h + (d + 1) • h)) + 2 * η ≤ m)
    (kills : ∀ n ∈ Set.Icc 1 (last d L), ∀ a c, n • h + b = c → a + W = c → ∀ x, Summit.Model.Over.mul (Free.module 𝕋.base r0 H) a c 1 x ∈ S.1 c) :
    Serves h W L η m M (E := (Free.sheaf 𝕋.base r0 H).twist b cv) (Products.Rough.twist S b) := by
  have mem {j} (m : j ∈ Icc 1 L) : j + (d + 1) ∈ Set.Icc 1 (last d L) := by rw [mem_Icc] at m; unfold last; constructor <;> omega
  refine ⟨tame_twist (tame_free r0) b, link, ⟨scalars am.axes, (Tests.Filtration.value_mem <| am.axes.mem ·), fun j k => ⟨?_, ?_⟩⟩, fun j k a c p q => ?_⟩
  · refine ((congrArg (kos Rk _ · h _) (funext fun i => Subtype.ext (Tests.Filtration.of_value (am.axes.mem i)))).trans (Prime.StrongRankDescent.kos_eq am.axes _)).trans_le (ENNReal.ofReal_le_ofReal ?_)
    exact (Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans_le (add_smul j (d + 1) h ▸ link.flaw am.axes rfl _ (mem k))
  · have := ((link.linked _ le_rfl).ex_le ((Free.sheaf 𝕋.base r0 H).twist b cv) (mem k)).trans (size _ (mem k).2)
    rw [add_smul] at this; exact (congrArg ENNReal.toReal (Rk.top_bot_quotient _)).trans_le this
  refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 ?_))
  have := kills _ (mem k) (a + (d + 1) • h + b) (c + (d + 1) • h + b) (by rw [← p]; module) (by rw [← q]; module) x
  rwa [Summit.Model.Over.mul, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at this

set_option maxHeartbeats 2000000 in
theorem exists_serves (d K L : ℕ) [NeZero d] : ∃ C ≥ (1 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ B, ∀ η > 0, ∃ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ ρ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H}
    {h e W : Deg H} {𝕋 : EvenSiteBaseChange Y} [Fact (X.IsBig H.1)] {Γ : Bed H 𝕋} {M m}, IsWide (𝕋 := 𝕋) h e W N η m M K → (∃ δ > (0 : ℝ), δ • H.1 ≤ (h + e).1) → Values.Covers Γ {W.1} (h + e) N η M →
    (∀ x ∈ Set.Icc (1 : ℝ) N, Γ.R.dim (x • (h + e)) ≤ B ∧ Hall Γ.R (x • (h + e)) ((θ / 2) • (h + e)) ω) →
    ∃ (E E' : 𝕋.base.flat.Sheaf H) (S : Products.GradedSubmodules E.M) (S' : Products.GradedSubmodules E'.M), letI Q := (Products.GradedSubmodules.quot S).twist ((d + 1) • (h + e))
      Serves (h + e) W L (C * η) (2 * C * m) M S ∧ Serves h W L (C * η) (2 * C * m) (M.twist ((K + (2 * d + 3)) • e)) S' ∧
        (Products.GradedSubmodules.quot S').twist ((d + 1) • h) = Q.twist (K • e) ∧ IsReady Q (h + e) {W.1} L (conversionConstantCost d * (C * η)) (2 * C * m) ρ := by
  classical
  obtain ⟨R, hR⟩ : ∃ R, last d L + Values.margin d + (K + (d + 2)) = R := ⟨_, rfl⟩
  have d1 : (1 : ℝ) ≤ d := mod_cast NeZero.pos d
  have one : (1 : ℝ) ≤ (d + 2) ^ R := one_le_pow₀ (by linarith)
  have C1 : (1 : ℝ) ≤ 2 * ((d + 2) ^ R * (d + 2) ^ R) := by nlinarith only [one]
  refine ⟨_, C1, ?_⟩
  filter_upwards [eventually_ge_atTop (R + K + 3 * d + 6)] with N large B η pos
  refine (exists_free d (2 * R) B (η := (d + 2) ^ R * ((d + 2) ^ R * η)) (by positivity)).imp fun ω => .imp_right fun main => ?_
  filter_upwards [main, Ioc_mem_nhdsGT one_pos] with θ ⟨ρ, main⟩ ⟨θ0, θ1⟩
  refine ⟨2 ^ d * ρ, fun {P _ X Y H h e W 𝕋} big Γ M m w eff cover hall => ?_⟩
  obtain ⟨_, _, f, of, onto⟩ := cover.onto
  have am := w.ample.add (show e ∈ (Y.all.rich H).nef from w.cv); have W0 := (cover.small _ rfl).1
  have nef : IsConvex (h + e).1 := am.nef
  have room : (R + K + 3 * d + 6 : ℝ) ≤ N := mod_cast large
  have R0 := R.cast_nonneg (α := ℝ); have K0 := K.cast_nonneg (α := ℝ)
  obtain ⟨r, r0, S, rfl, link⟩ := main (v := (2⁻¹ : ℝ) • (h + e)) (e₀ := (d + 1) • (h + e)) (W := W) f of ⟨am.smul (by simp), ample_nsmul am d.succ_pos,
    let ⟨δ, p, l⟩ := eff; ⟨2⁻¹ * δ, by positivity, mul_smul (2⁻¹ : ℝ) δ H.1 ▸ smul_le_smul_of_nonneg_left l (by simp)⟩, W0, (cover.small.dom rfl).of_le am.nef (inv_anti₀ two_pos (by linarith)),
    fun x ⟨_, _⟩ => by convert hall (x / 2 + (d + 1)) ⟨by linarith, by linarith⟩ using 2 <;> first | module | exact congrArg _ (by module)⟩ (last d L) {(0, h + e), ((K + (d + 1)) • e, h)}
  clear main hall
  have first := (ex_gen f ((d + 1) • (h + e))).trans (ENNReal.toReal_le_of_le_ofReal pos.le (onto (d + 1) ⟨by omega, by omega⟩))
  have less := le_mul_of_one_le_left pos.le one
  have ray : IsRegularRay N η _ (h + e) 0 W := w.isRegularRay_of_isWide (.head _)
  have line : IsRegularRay N η _ h ((K + (2 * d + 3)) • e) W := w.isRegularRay_of_isWide (.tail _ (.head _))
  have long := link (mem_insert_self ..) ((ray.isRegularRay_shift (K := R + (d + 2)) (j := 1) (c := h + e) (by omega) (by module)).start (a := (d + 2) • (h + e)) (R := R)
    (ray.fills (n := 1) (R := R) le_rfl (add_zero _) first (by omega) (by omega) (by module))
    less (by omega) (convex_of (convex_nsmul w.cv 0) (by module)) fun n _ => convex_of (convex_nsmul nef (R - n)) (by rw [sub_nsmul _ (by omega)]; module))
  have short := link (mem_insert_of_mem (mem_singleton_self _)) ((line.isRegularRay_shift (K := R + (d + 2)) (j := 1) (by omega) rfl).start (a := (d + 2) • h + (K + (2 * d + 3)) • e) (R := R)
    ((w.isRegularRay_of_isWide (.tail _ (.tail _ (.head _)))).fills (n := K + (d + 2)) (R := R) le_rfl (by dsimp only; module) first (by omega) (by omega)
      (by dsimp only; match_scalars <;> field_simp <;> ring)) less (by omega) (convex_nsmul w.cv _)
    fun n _ => convex_add (convex_nsmul w.ample.nef (R - n)) (convex_nsmul w.cv (R - (K + (d + 1)))) (by rw [sub_nsmul _ (by omega), sub_nsmul _ (by omega)]; module))
  have cg : IsConvex (0 + (1 + θ / 2) • (2⁻¹ : ℝ) • (h + e)).1 := convex_of (convex_smul (show IsConvex (h + e).1 from am.nef) (show 0 ≤ (1 + θ / 2) / 2 by positivity)) (by module)
  have heavy {x : ℝ} (p : 0 ≤ x) (l : x + η ≤ m) : x + 2 * (2 * ((d + 2) ^ R * (d + 2) ^ R) * η) ≤ 2 * (2 * ((d + 2) ^ R * (d + 2) ^ R)) * m := by grw [← l]; nlinarith only [p, C1]
  rw [← mul_assoc _ _ η, ← mul_assoc _ _ η] at long short
  replace long := serves (M := M) (W := W) am cg (by rw [twist_eq _ rfl]; exact long.1 _ _ (by module) rfl)
    (fun j _ => heavy (len_nonneg _) (w.len_le (j + (d + 2)) (by omega) (.inl (by module)))) fun n l a c p => long.2 n ⟨l.1, le_add_right l.2⟩ a c ((add_assoc ..).trans p)
  replace short := serves (M := M.twist ((K + (2 * d + 3)) • e)) (W := W) (b := (K + (d + 1)) • e + (1 + θ / 2) • (2⁻¹ : ℝ) • (h + e)) w.ample
    (convex_add (convex_nsmul w.cv (K + (d + 1))) cg (by module)) (by rw [gradedPoints_obj_twist, twist_eq _ rfl, twist_eq _ rfl]; exact short.1 _ _ (by module) rfl)
    (fun j _ => heavy (len_nonneg _) (w.len_le (j + (d + 2)) (by omega) (.inr (by module)))) fun n l a c p => short.2 n ⟨l.1, le_add_right l.2⟩ a c ((add_assoc ..).trans p)
  refine ⟨_, _, _, _, long, short, ?_, ⟨_, (GrMod.twistF _ _ _).map (Products.GradedSubmodules.proj _), r, d + 1 + (1 + θ / 2) / 2,
    isFree_twist r0 ⟨by linarith only [θ0, d1], by linarith only [θ1]⟩ nef (by module), ?_, fun _ => Submodule.mkQ_surjective _⟩, long.rows, fun y eq j k => ?_⟩
  · exact quot_sheaf (Free.sheaf 𝕋.base r0 H) S (by module)
  · erw [X.vol_smul nef (by simp)]; rw [inv_pow]; field_simp
  obtain rfl : y = W := Subtype.ext eq
  rw [Summit.Model.Over.mul, add_sub_cancel_left]; rw [mem_Icc] at k
  exact long.link.kill_quot am W0 (one_smul ℝ (h + e) ▸ (cover.small.dom rfl).of_le am.nef N.cast_inv_le_one) (fun _ _ => by exact gradedPoints_act_eq_zero (M := M) (w.kills ..)) (n := j + (d + 1))
    ⟨by omega, by unfold last; omega⟩ (add_smul ..) (add_right_comm ..)

end FormsAsCovers.Summit.Prime.Rays
