import Gln.GaussianModel.RankTwo.SignComparison.Places.Basic
import Gln.GaussianModel.RankTwo.SignComparison.Places.FrobeniusLimit
import Gln.GaussianModel.RankTwo.SignComparison.Places.CongruentEmbeddings
import Gln.GaussianModel.RankTwo.Square.FarImages.TaylorTests

noncomputable section
namespace RankTwoForms.Same.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Arithmetic Lin.Sub ValuedField Filter Topology

variable {L : Lin} [World L] [Sheaves L] [GaussianFoundations.Places L] [Large L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor] [Q.Reciprocity] {τ : Scale}
  {W : AllFields τ L} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (C : Closure Θ) {F F' : Far W} {c c' θ : ℝ} {A B : L.Sub κ}

theorem eval_expr {I : Type} {𝒰 : Ultrafilter I} {σ : I → LogLeg} (big : Tendsto σ 𝒰 remote) (g) (a : C.field A) (b : C.field B) (f : Mat κ ι) :
    C.eval big g ((udiag infinity L A ⊓ C.far B).map f) = ulim 𝒰 fun i => (A ⊓ C.move (σ i) (g i) B).map f := by
  rw [← C.germ_expr a b, C.eval_germ _ _ (C.isFunction_expr a b f)]

theorem eval_congr {I : Type} {𝒰 : Ultrafilter I} {σ σ' : I → LogLeg} (big : Tendsto σ 𝒰 remote) (big' : Tendsto σ' 𝒰 remote) (t : Tendsto (σ - σ') 𝒰 (𝓝 0)) (g)
    (X : (FieldUltrapower infinity L).Sub ι) : C.eval big g X = C.eval big' g X := by
  have a := C.isFunction_fn X
  have := a.hasLim σ g; have := a.hasLim σ' g
  refine eq_of_forall_dist_le fun ε e => dist_ultralimit_le ?_
  obtain ⟨δ, d, V, v, h⟩ := a.uniform e
  filter_upwards [big'.eventually h, Metric.tendsto_nhds.1 t δ d] with i h l
  simpa using h (σ i - σ' i) (by simpa using l) 1 (mem_of_mem_nhds v) (g i)

theorem tendsto_add_log (F : Far W) (ξ) : Tendsto (fun i => ξ + (F.p i).leg.log) F.𝒰 remote :=
  tendsto_remote.2 (tendsto_atTop_add_const_left _ ξ.1 (tendsto_remote.1 (tendsto_log F)))

theorem eval_path (H : Arithmetic.Path W) (g) (X : (FieldUltrapower infinity L).Sub ι) :
    C.eval (tendsto_leg H) g X = C.eval (tendsto_add_log H.toFar H.ξ) g X :=
  eval_congr C _ _ ((tendsto_sub_nhds_zero_iff.2 H.position).congr fun _ => by simp only [Pi.sub_apply]; abel) g X

variable (F) in
structure Ends (g : C.G) extends Pair F.K C where
  fst {ι : Type} [Finite ι] (A : L.Sub ι) : C.field A → α A = F.limit.lim fun _ => A
  expr {ι κ : Type} [Finite ι] [Finite κ] {A B} (f : Mat κ ι) : C.field A → C.field B →
    (α A ⊓ β B).map f = F.limit.lim fun i => (A ⊓ C.move (F.p i).leg.log g B).map f

variable {C} {g g' : C.G}

theorem nonempty_ends [Nonempty Θ.Over] (u : F.HasUnit Q c) (k : Cancels C F.𝒰 (fun i => (F.p i, F.v i)) g) : Nonempty (Ends C F g) := by
  have le := C.le
  obtain ⟨e, h⟩ := exists_emb C (ξ := 0) u (by simp) (tendsto_log F) fun _ => g
  let α := e.comp ((udiag infinity L).toPartialFieldEmb C.field) fun _ _ _ => C.udiag_mem
  let β := e.comp C.far fun _ _ _ => C.far_mem
  have fst {ι : Type} [Finite ι] (A : L.Sub ι) (a : C.field A) : α A = F.limit.lim fun _ => A :=
    (h (udiag infinity L A)).trans (by rw [← C.germ_const, C.eval_germ (F := C.field) _ _ (.const a)]; rfl)
  refine ⟨⟨α, β, ((red.toPPoint ⊤).comp α.toPPoint fun _ _ _ _ => trivial).toPartialFieldEmb fun _ _ X Y x y => ?_, fun _ => rfl, fun {_ _ B} b ε p => ?_⟩, fst, fun f a b => ?_⟩
  · have : exc (red (α X)) (red (α Y)) = exc X Y := tendsto_nhds_unique (tendsto_excMod_zero ..) (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun θ p => by
      dsimp only; rw [fst X x, fst Y y, u.excMod_eq (ξ := 0) (σ := fun i => (F.p i).frob) C.isClosure.1 (.const x) (.const y) (by simp) p, Q.taylor_const (div_pos p u.pos)]))
    rw [exc, red.rk_eq, α.rk_eq y] at this
    exact (sub_left_inj.1 this).ge
  · obtain ⟨d, q, near⟩ := k.crossing Q b p
    have := u.pos
    refine ⟨d * (c / 2), by positivity, fun s _ => ?_⟩
    have m := C.move_mem s 1 b
    have := (Closure.IsFunction.move (C := C) m).hasLim (fun i => (F.p i).leg.log) fun _ => g
    rw [fst _ m, PartialFieldEmb.comp_apply, h, C.far_apply, C.eval_germ _ _ (.move m)]
    refine F.limit.distMod_lim_le ?_
    filter_upwards [near s, u.eventually_pos, u.tendsto.eventually_const_le (half_le_self u.pos.le |>.lt_of_ne (by linarith))] with i n o l
    grw [l, testAt_dist_eq_locDist]
    convert n using 2; field_simp [o.2.ne']
  · rw [ValuedLimit.lim, ← eval_expr C (tendsto_log F) (fun _ => g) a b, ← h, PHom.map_map _ _ ((C.germs _).inf (C.udiag_mem a) (C.far_mem b)),
      PHom.map_inf _ (C.udiag_mem a) (C.far_mem b)]; rfl

omit [Large L] [Sheaves L] [GaussianFoundations.Places L] in
theorem Pair.test_eq {K : Lin} [Tensor K] [ValuedField K] (P : Pair K C) (p : 0 < θ) (m : Mat ι μ) (X : K.Sub ι) : test θ m X = excMod θ X (P.α (ker m)) := by
  have k : redMod θ (ker m : K.Sub ι) = ker m := by
    refine eq_of_le_of_rk_le (by simpa using (redMod (K := K) θ).le_comap (le_refl (ker m))) ?_
    have h := rk_map_red_le_test m (⊤ : K.Sub ι) p
    have e {K : Lin} [Tensor K] (j : PartialFieldEmb C.field K) : rk ((⊤ : K.Sub ι).map m) = rk ((⊤ : L.Sub ι).map m) := by
      rw [← j.rk_eq (C.field.map C.field.top), PHom.map_map _ _ C.field.top, PHom.map_top]
    have a := rk_exact m (⊤ : K.Sub ι)
    have b := rk_exact m (⊤ : (K.Red θ).Sub ι)
    simp only [test_eq_rk _ _ p, Lax.map_top, top_inf_eq, rk_top] at h a b
    linarith [e P.j, e P.α, (redMod θ).rk_eq (ker m : K.Sub ι)]
  rw [PHom.map_comap _ _ C.field.bot, PHom.map_bot, excMod_eq_excess _ _ p, k, test_eq_rk _ _ p, excess_eq_rank_sub_rank_inf₂]
  linarith [rk_exact m (redMod θ X)]

omit [Large L] [Sheaves L] [GaussianFoundations.Places L] in
theorem tr_expr (a : Θ.field A) (b : Θ.field B) (f : Mat κ ι) (s t) : Θ.tr t ((A ⊓ Θ.tr (s - t) B).map f) = (Θ.tr s B ⊓ Θ.tr t A).map f := by
  have m : Θ.field (Θ.tr (s - t) B) := Θ.cover.act.mem _ b
  rw [PHom.map_map _ _ (Θ.field.inf a m), PHom.map_inf _ a m, show Θ.tr t (Θ.tr (s - t) B) = Θ.tr (s - t + t) B from Θ.cover.act.apply_apply _ _ b, sub_add_cancel, inf_comm]

namespace Ends
variable (P : Ends C F g) (P' : Ends C F' g') (u : F.HasUnit Q c) (u' : F'.HasUnit Q c') (p : 0 < θ)
include u p

theorem test_eq (f : Mat κ ι) (m : Mat ι μ) (a : C.field A) (b : Θ.field B) :
    test (θ * c) m ((P.α A ⊓ P.β B).map f) = Q.taylor θ 0 (fun t => (A ⊓ Θ.tr t B).map f) fun _ => ker m := by
  have le := C.le
  have k : C.field (ker m : L.Sub ι) := by in_class
  simp only [P.toPair.test_eq (mul_pos p u.pos), P.expr f a (C.le b), P.fst _ k, move_tr C _ _ b]
  erw [u.excMod_eq (ξ := 0) (σ := fun i => (F.p i).frob) C.isClosure.1 (((Square.IsFn.const a).inf (.tr b)).map f) (.const k) (by simp) (mul_pos p u.pos),
    mul_div_cancel_right₀ _ u.pos.ne']

theorem invariant (k) : (P.conj k).Agree P.toPair (θ * c) (θ * c) C.field C.field := by
  refine .algebraic (fun _ _ _ _ _ _ f m A B a b => ?_) (mul_pos p u.pos) (mul_pos p u.pos)
  have mem t : Θ.field (Θ.tr t B) := Θ.cover.act.mem _ b
  have le := C.le
  have both t := C.field.inf a (C.le (mem t))
  have y : C.field (ker m : L.Sub _) := by in_class
  refine (P.test_eq u p f m (C.gal.mem k a) (C.gal.fixes k b |>.symm ▸ b : Θ.field (C.gal k B))).trans ?_
  rw [P.test_eq u p f m a b, ← (((Square.IsFn.const (Q := Q) a).inf (.tr b)).map f).taylor_emb (.const y) (fun t => C.field.map (both t)) (fun _ => y) (C.gal k) C.le
    (fun _ => C.gal.fixes k) p, PHom.map_comap _ _ C.field.bot, PHom.map_bot]
  congr! 2 with t
  rw [PHom.map_map _ _ (both t), PHom.map_inf _ a (C.le (mem t)), C.gal.fixes k (mem t), C.gal.fixes k b]

theorem agree_move (s : LogLeg) (z : s.2.2 = 0) : P.Agree (P.move s) (θ * c) (s.1.exp * θ * c) C.field C.field := by
  have q := mul_pos s.1.exp_pos p
  refine .all (fun _ _ _ _ _ _ f m A B a b => ?_) (mul_pos p u.pos) (mul_pos q u.pos) (P.invariant u p) fun k _ _ _ _ _ _ f m A B a b => ?_
  · rw [P.test_eq u p f m (C.le a) b, ← add_sub_cancel_right 0 (posn s),
      ← Square.Reciprocity.taylor_scale (posn s) (posn s) 0 (((Square.IsFn₂.const a).inf (.tr b)).map f) (.const (by in_class)) p]
    simp only [Pair.move, PartialFieldEmb.comp_apply, move_tr C _ _ a, move_tr C _ _ b]
    rw [P.test_eq u q f m (C.le (Θ.tr_mem _ a)) (Θ.tr_mem _ b)]
    congr 1 <;> funext t
    · rw [Square.scale, tr_expr a b, inf_comm, show Θ.tr t (Θ.tr (posn s) B) = Θ.tr (posn s + t) B from Θ.cover.act.apply_apply _ _ b, add_comm]
    · rw [Square.scale, PHom.map_comap _ _ Θ.field.bot, PHom.map_bot]
  · simpa only [Pair.move, Pair.conj, PartialFieldEmb.comp_apply, move_comm C s _ a, move_comm C s _ b] using P.invariant u q k f m (C.move_mem s 1 a) (C.move_mem s 1 b)

include u' in
theorem agree : P.Agree P'.swap (θ * c) (θ * c') C.field C.field := by
  refine .all (fun _ _ _ _ _ _ f m A B a b => ?_) (mul_pos p u.pos) (mul_pos p u'.pos) (P.invariant u p) fun k => (P'.invariant u' p k).swap
  have := Square.Reciprocity.taylor_mirror 0 (((Square.IsFn₂.const (Q := Q) a).inf (.tr b)).map f) (.const (X := ker m) (by in_class)) p
  rw [Prod.fst_zero, Real.exp_zero, one_mul, neg_zero] at this
  rw [P.test_eq u p f m (C.le a) b, inf_comm (P'.swap.α A), ← this]
  refine .trans ?_ (P'.test_eq u' p f m (C.le b) a).symm
  congr 1 <;> funext t
  · rw [Square.mirror, ← zero_sub, tr_expr a b, show Θ.tr 0 B = B from Θ.cover.act.one_apply b]
  · rw [Square.mirror, PHom.map_comap _ _ Θ.field.bot, PHom.map_bot]

end Ends
end RankTwoForms.Same.Places
