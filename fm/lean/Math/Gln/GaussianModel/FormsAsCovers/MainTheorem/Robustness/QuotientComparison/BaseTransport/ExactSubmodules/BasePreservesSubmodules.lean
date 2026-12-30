import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.Bertini
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.BaseModels

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Along
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Model Summit.Model.Over Matrix
open Grand.Limit (Divisors IsConvex)
open Weak (ample terms)
open Summit.Prime.StrongRankDescent (Stiff Termwise)
open Robustness.Link.Wide (Cone OnBase HasMatrices)
variable {P P₀ K ι : Type} [Divisors P] [Divisors P₀] [OpField K] [Fintype ι] [DecidableEq ι] {d d₀ r n₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {Y : X.Over} {H : (convex P).Convex}
  {n : Deg H → ℕ} {a b Q Z : Deg H} {ε x : ℝ} {pull : (P₀ → ℝ) → P → ℝ}
local notation "𝐡" => FormsAsCovers.Tests.Space.polar H

variable (f : X₀.Lower X pull) (S₀ : Subring Y.Fn) (𝓒 : ∀ n, Submodule ℚ (X₀.E n))

abbrev exps (n : ℕ) : Submodule ℚ (X.E n) := (𝓒 n).map (f.exp n).toRatLinearMap

variable (Z) in
structure IsBase : Prop where
  has : HasMatrices (Y := f.under Y) 𝓒 S₀
  cvx : IsConvex Z.1
  bounded : ∃ C > (0 : ℝ), Z.1 ∈ Set.Icc 0 (C • H.1)
  dom : ∃ C > (0 : ℝ), pull X₀.first ≤ C • Z.1
  inner : ∀ x ≥ (0 : ℝ), ∀ θ > (0 : ℝ), ∃ (n r : ℕ) (φ : Fin (r + 1) → X₀.E n) (Q : _), Link.Wide.HasVertices 𝓒 Q φ ∧ pull Q ∈ Deg H ∧
    x • Z.1 - pull Q ∈ Set.Icc 0 (θ • H.1)

theorem hasVertices_pull {φ : Fin (r + 1) → X₀.E n₀} {Q 𝓑} (v : Link.Wide.HasVertices 𝓑 Q φ) : Link.Wide.HasVertices (exps f 𝓑) (pull Q) (f.exp n₀ <| φ ·) := by
  refine ⟨fun j => ⟨_, v.mem j, rfl⟩, fun p => ?_, fun p => ?_⟩ <;> obtain ⟨q, e⟩ | e := f.isPull.apply p <;> simp only [fun ψ => congrFun (f.val n₀ ψ) p, e]
  exacts [v.top q, by simp, v.nonneg q, le_rfl]

theorem wide_pull {D} (c : IsConvex D) {s} (m : s ∈ (f.under Y).wideSec D) : s ∈ Y.wideSec (pull D) :=
  (mem_wideSec (f.isPull.convex c)).2 (((mem_wideSec c).1 m).imp fun _ => .imp_right (·.mono_right (Summit.Prime.Yoneda.nearby_under f Y c)))

variable (Z) in
def IsKept (R : Weak.Rows K (ample H) n Y.all.sec) (U : ∀ a, Submodule Kᵐᵒᵖ (Fin (n a) → K)) (a b : Deg H) : Prop := ∀ t > (0 : ℝ), Rk (U (b + t • Z)) ⊥ ≤ Rk (U b) ⊥ ∧
  ∀ g ∈ [a, b], ∀ s ∈ Y.all.sec ↑(b + t • Z - g), (U g).map (Mx.lin (R.act g _ s)) ≤ U (b + t • Z)

theorem mul_of_le {α β : Type} [Fintype α] [Fintype β] {E : Matrix α α K} {N : Matrix α β K} (i : E * E = E) (l : Mx.img N ≤ Mx.img E) : E * N = N := by
  classical
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  obtain ⟨w, e : _ *ᵥ w = N *ᵥ v⟩ := l ⟨v, rfl⟩
  rw [← mulVec_mulVec, ← e, mulVec_mulVec, i]

theorem le_image (W : Weak.Rows (Power K) (ample H) n Y.wideSec) {U : Submodule Kᵐᵒᵖ (Fin (n a) → K)} (fg : U.FG) (le : Values.grow diag U ≤ Mx.img (W.act a a 1)) {s}
    (mem : s ∈ Y.wideSec ↑(b - a)) (full : W.dim a ≤ Mx.rk (W.act a b s) + ε) : Rk U ⊥ ≤ .ofReal ε + Rk (image W U b s) ⊥ := by
  obtain ⟨M, rfl⟩ := exists_img fg
  rw [Values.grow_img] at le
  have key := Summit.Model.rk_frobenius (W.act a b s) (W.act a a 1) (M.map diag)
  rw [W.mul_one mem, mul_of_le (W.mul_one (W.one a)) le, Weak.Action.rk_map] at key
  rw [image, Values.grow_img, map_img, Mx.Rk_img, Mx.Rk_img]
  exact (ENNReal.ofReal_le_ofReal (by rw [Weak.Rows.dim] at full; linarith only [key, full])).trans ENNReal.ofReal_add_le

namespace IsBase
variable {f S₀ 𝓒} (h : IsBase Z f S₀ 𝓒) {R : Weak.Rows K (ample H) n Y.all.sec} {W : Weak.Rows (Power K) (ample H) n Y.wideSec} {S : Submonoid Y.Fn}
include h

theorem isFilled : IsFilled Z (exps f 𝓒) := fun x p θ z => let ⟨_, _, _, _, v, m, l⟩ := h.inner x p θ z; ⟨_, _, _, ⟨_, m⟩, hasVertices_pull f v, l⟩

theorem hasMatrices : HasMatrices (exps f 𝓒) S₀ := ⟨h.has.copy, by
  rintro n _ ⟨φ, mem, rfl⟩
  exact (h.has.unit (φ := φ) mem).imp fun _ => .imp_right fun t => f.val n φ ▸ t.mono_right (Summit.Prime.Yoneda.nearby_under f Y (Divisors.unit_mem (X₀.unit n φ)))⟩

variable (big : X.IsBig H)
include big

set_option maxHeartbeats 800000 in
theorem keeps (stiff : Stiff R) (seq : Termwise (.id _) R W) {U : ∀ a, Submodule Kᵐᵒᵖ (Fin (n a) → K)} (gb : ample H b) (kept : IsKept Z R U a b)
    (fg : (U a).FG ∧ (U b).FG) (inside : U b ≤ Mx.img (R.act b b 1)) {D s} (cv : IsConvex D) (pos : 0 ≤ D) (mem : s ∈ (f.under Y).wideSec D) (le : pull D ≤ (b - a).1)
    (x0 : 0 ≤ x) (step : b - a = x • Z) : Rk (image W (U a) b s) (Values.grow diag (U b)) = 0 := by
  classical
  obtain ⟨⟨M, eM⟩, N, eN⟩ := fg.imp exists_img exists_img
  rw [image, eM, eN, Values.grow_img, Values.grow_img, map_img, ← Rk.sup_self, Weak.Rk_eq_sub le_sup_right, ← Mx.img_fromCols, ENNReal.ofReal_eq_zero, sub_nonpos]
  change Mx.rk _ ≤ Mx.rk _
  rw [Weak.Action.rk_map]
  refine le_of_forall_pos_le_add fun ε z => ?_
  obtain ⟨θ, ⟨-, thick⟩, θ0 : 0 < θ⟩ := ((stiff.upper gb z).and self_mem_nhdsWithin).exists
  obtain ⟨H₀, large, dom, E, E0, above⟩ : ∃ H₀ : (convex P₀).Convex, X₀.IsBig H₀ ∧ D ∈ Deg H₀ ∧ ∃ E > (0 : ℝ), pull H₀.1 ≤ E • Z.1 := let ⟨E, z, l⟩ := h.dom
    ⟨⟨_, X₀.isConvex_first.add cv⟩, isBig_add X₀.isBig_first cv pos, ⟨1, cv.add (Divisors.smul_mem zero_le_one (X₀.isConvex_first.add cv)) |>.congr fun _ => add_comm ..,
      X₀.isConvex_first.congr fun _ => by simp⟩, E + x, by positivity, (f.isPull.linear.map_add X₀.first D).trans_le ((add_le_add l (le.trans (congrArg Subtype.val step).le)).trans (add_smul E x Z.1).ge)⟩
  obtain ⟨C, C0, low⟩ := h.bounded
  have t0 := div_pos θ0 C0
  obtain ⟨σ, i, γ, j, unit, eq⟩ := Weak.Rows.exists_left (Y := f.under Y) (a := 0) (b := ⟨D, dom⟩) (s := s) large (by rwa [sub_zero]) (div_pos t0 E0) rfl
  have narrow : pull ((θ / C / E) • H₀.1) ≤ (θ / C) • Z.1 := (f.isPull.linear.map_smul ..).trans_le
    ((smul_le_smul_of_nonneg_left above (div_pos t0 E0).le).trans_eq (by rw [smul_smul, div_mul_cancel₀ _ E0.ne']))
  have short : (θ / C) • Z.1 ≤ θ • H.1 := (smul_le_smul_of_nonneg_left low.2 t0.le).trans_eq (by rw [smul_smul, div_mul_cancel₀ _ C0.ne'])
  have cZ : IsConvex ((θ / C) • Z).1 := Divisors.smul_mem t0.le h.cvx
  obtain ⟨size, kept⟩ := kept _ t0
  rw [add_sub_cancel_left] at i; rw [sub_zero] at j
  replace i : σ ∈ terms Y ↑((θ / C) • Z) := fun q => Y.sec_le narrow (f.sec Y (i q))
  replace j : γ ∈ terms Y ↑(b + (θ / C) • Z - a) := fun q => by
    rw [add_sub_right_comm]; exact Y.sec_le ((f.isPull.linear.map_add ..).trans_le (add_le_add le narrow)) (f.sec Y (j q))
  have full := stiff.le_lim thick (big.smul θ0).convex (t := σ) (fun q => Y.sec_le short (i q)) unit
  replace i : σ ∈ terms Y ↑(b + (θ / C) • Z - b) := by rwa [add_sub_cancel_left]
  replace full : R.dim b ≤ Mx.rk (limitMatrix fun q => R.act b (b + (θ / C) • Z) (σ q)) + ε := full.trans (add_le_add (le_of_tendsto_of_tendsto' (tendsto_limitMatrix _) (tendsto_limitMatrix _) fun q =>
    (congrArg Mx.rk ((R.mul (t := 1) ((ample H).add gb cZ) (i q) (Y.all.one (sub_nonneg.2 (add_le_add le_rfl short)))).trans (congrArg _ (one_mul _)))).ge.trans
      (Mx.rk_mul_le_right ..)) le_rfl)
  have ms := wideSec_mono le (wide_pull f cv mem)
  have mσ := Summit.Free.seq_mem i (by rwa [add_sub_cancel_left])
  have one : W.act b b 1 = (R.act b b 1).map diag := (congrArg _ (_root_.map_one Y.seq).symm).trans (act_seq seq (t := 1) fun _ => Y.all.one_mem_sub b)
  have fix := mul_of_le (R.mul_one (R.one b)) (eN.ge.trans inside)
  have key := Summit.Model.rk_frobenius (W.act b (b + (θ / C) • Z) (Y.seq σ)) (W.act b b 1) (fromCols (W.act a b s * M.map diag) (N.map diag))
  rw [W.mul_one mσ, mul_fromCols, mul_fromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc, W.one_mul ms, W.mul gb ms mσ, show Y.seq σ * s = Y.seq γ from eq, one, ← Matrix.map_mul, fix,
    act_seq seq i, act_seq seq j, Weak.Action.rk_map] at key
  have last : Mx.rk (fromCols ((limitMatrix fun q => R.act a _ (γ q)) * M.map diag) ((limitMatrix fun q => R.act b (b + (θ / C) • Z) (σ q)) * N.map diag)) ≤ Mx.rk N := by
    refine le_of_eq_of_le (congrArg Mx.rk ((congrArg₂ fromCols (limitMatrix_mul₂ _ fun _ => M) (limitMatrix_mul₂ _ fun _ => N)).symm.trans (by ext _ (_ | _) <;> rfl)))
      (le_of_tendsto' (tendsto_limitMatrix fun q => fromCols (R.act a _ (γ q) * M) (R.act b (b + (θ / C) • Z) (σ q) * N)) fun q => ?_)
    rw [← ENNReal.ofReal_le_ofReal_iff (Mx.rk_nonneg _), ← Mx.Rk_img, ← Mx.Rk_img, Mx.img_fromCols, ← map_img, ← map_img, ← eM, ← eN]
    exact (Rk.mono_left (sup_le (kept a (by simp) _ (j q)) (kept b (by simp) _ (i q)))).trans size
  rw [Weak.Rows.dim] at full
  linarith only [key, last, full]

set_option maxHeartbeats 800000 in
theorem carries {n : ι → Deg H → ℕ} {R : ∀ l, Weak.Rows K (ample H) (n l) Y.all.sec} {W} (stiff : ∀ l, Stiff (R l)) (seq : ∀ l, Termwise (.id _) (R l) ((W : ∀ l, _) l))
    (flat : ∀ l, IsFlat (exps f 𝓒) (R l)) {taken : Set Site} (few : taken.Countable) (sub : ∀ f ∈ S₀, Lies takenᶜ f → f ∈ S) (am : ample H a) (x0 : 0 ≤ x) {U}
    (kept : IsKept Z (sum Y.all R) U a (a + x • Z)) (lin : IsLinear (a := a) S (sum Y.wide W) (U a) (a + x • Z)) (fg : (U (a + x • Z)).FG)
    (inside : U (a + x • Z) ≤ Mx.img ((sum Y.all R).act (a + x • Z) (a + x • Z) 1)) (size : Rk (U (a + x • Z)) ⊥ ≤ Rk (U a) ⊥) :
    Carries (a := a) (b := a + x • Z) S (sum Y.wide W) (U a) (U (a + x • Z)) := by
  refine ⟨⟨lin.fg, fg⟩, lin.le, size, fun y my => le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε z _ => ?_)⟩
  obtain ⟨⟨J, off⟩, δ, δ0, small⟩ := And.intro (Summit.Prime.Pairs.exists_avoid few) (exists_pos_mul_lt (NNReal.coe_pos.2 z) (Fintype.card ι))
  have cZ : IsConvex (x • Z).1 := Divisors.smul_mem x0 h.cvx
  obtain ⟨_, le, s, ⟨⟨_, ⟨g, rfl⟩, eq⟩, D, ⟨cD, D0⟩, mem, rfl⟩, full⟩ := exists_step big stiff flat seq
    (p := fun E s => s ∈ (Link.Wide.limits S₀).map (moveHom J : Y.flat.Fn →+* Y.flat.Fn) ∧ ∃ D, (IsConvex D ∧ 0 ≤ D) ∧ s ∈ (f.under Y).wideSec D ∧ pull D = E)
    ⟨one_mem _, 0, ⟨.zero, le_rfl⟩, (f.under Y).wide.one le_rfl, f.isPull.linear.map_zero⟩
    (fun ⟨a, D, b, c, e⟩ ⟨i, E, j, k, l⟩ => ⟨mul_mem i a, E + D, ⟨j.1.add b.1, add_nonneg j.2 b.2⟩, (f.under Y).wide.mul k c, by
      rw [← e, ← l, add_comm]; exact f.isPull.linear.map_add ..⟩) (h.isFilled.onBase.smul x0) cZ (fun θ z => by
      obtain ⟨k, _, φ, Q, v, dom, close⟩ := h.inner x x0 θ z
      refine ⟨_, _, _, ⟨_, dom⟩, hasVertices_pull f v, close, fun t t0 => ?_⟩
      obtain ⟨y, comm, each⟩ := h.has.stocks (v.smul t0)
      choose base mem u zero eq using each
      have cv := (v.smul t0).isConvex
      have scale : pull ((t : ℝ) • Q) = (t : ℝ) • pull Q := f.isPull.linear.map_smul ..
      replace mem (j) : moveHom J (y j) ∈ (f.under Y).wideSec _ := Summit.Prime.Yoneda.smul_mem_wideSec cv _ (mem j)
      refine ⟨(moveHom J <| y ·), fun i j => (comm i j).map _, fun c => ⟨sum_mem fun j _ => nsmul_mem (Subring.mem_map.2 ⟨_, base j, rfl⟩) _, _, ⟨cv, (v.smul t0).nonneg⟩,
        sum_mem fun j _ => nsmul_mem (mem j) _, scale⟩, fun j => ⟨wideSec_mono scale.le (wide_pull f cv (mem j)), moveHom J (u j),
          wideSec_mono f.isPull.linear.map_zero.le (wide_pull f (D := 0) .zero (Summit.Prime.Yoneda.smul_mem_wideSec .zero _ (zero j))), ?_⟩⟩
      have same : (Products.Lat.unit (f.under Y) (t • φ j)).1 = (Products.Lat.unit Y (t • f.exp k (φ j))).1 :=
        congrArg (Summit.Transport.fixed Y) ((f.x k _).trans (congrArg _ (map_rat_smul ..)))
      rw [← _root_.map_mul, eq, Pi.smul_apply, same]
      exact (move_mk₃ ..).trans (congrArg mk₃ (funext fun _ => (map_move J Y.fn fn_smul _).symm.trans (congrArg Y.fn (Summit.Prime.Yoneda.smul_center _ _)))))
    (fun _ => am) δ0
  rw [← add_sub_cancel_left a (x • Z)] at le
  have wide := wideSec_mono le (wide_pull f cD mem)
  replace eq := (move_mk₃ ..).symm.trans eq
  obtain ⟨_, same, near⟩ := (mem_wideSec (by rwa [add_sub_cancel_left])).1 wide
  have pair := lin.pair y my s ⟨_, ⟨nearby_congr near (mk₃_eq_iff.1 (same.trans eq.symm)), fun q => sub _ (h.has.copy _ (g q).2)
    ((lies_move J (Nominal.lies _)).mono (Set.image_subset_iff.2 fun t _ => off t))⟩, eq⟩
  have long := le_image (sum Y.wide W) (ε := ε) lin.fg lin.le wide (by
    simp only [Weak.Rows.dim, Summit.Prime.rk_diagOf]
    exact (Finset.sum_le_sum fun l _ => (rk_one (seq l) le_rfl).trans_le (full l)).trans (by simpa [Finset.sum_add_distrib] using small.le))
  rw [← Rk.add_of_le le_sup_right bot_le, Rk.sup_self] at pair
  refine (Rk.triangle _ (image (a := a) (sum Y.wide W) (U a) (a + x • Z) s) _).trans ?_
  rw [h.keeps big (stiff_sum stiff) (termwise_sum seq) ((ample H).add am cZ) kept ⟨lin.fg, fg⟩ inside cD D0 mem le x0 (add_sub_cancel_left ..), add_zero, zero_add, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.le_of_add_le_add_right finite (pair.trans long)

end IsBase
end FormsAsCovers.Summit.Robustness.Along
