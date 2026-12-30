import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.WideModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.NearlyRegular
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Modules

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Link.Wide
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Matrix Tests.Filtration Set
open Summit.Model Summit.Model.Over
open GaussianFoundations.TestsBoundedBy (even odd spare)
variable {P α β : Type} [Divisors P] [Fintype α] [Fintype β] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {G : Weak.Degrees H} {n : Deg H → ℕ}
  {R : Weak.Rows Y.C G n Y.all.sec} {M : Y.Mod H} {ι : ∀ a, M.obj a →ₗ[Y.Cᵐᵒᵖ] Fin (n a) → Y.C}

theorem rows_exact (of : R.IsRowMatrixModel M ι) {a} (g : G a) [IsLat Y.C (M.obj a)] : Function.Injective (ι a) ∧ ∀ w, ∃ v, ι a v = R.act a a 1 *ᵥ w := by
  refine ⟨LinearMap.ker_eq_bot.1 (le_bot_iff.1 (saturated_bot (of.shows g).ker)), fun w => (saturated_range (ι a) ?_ : Mx.img (R.act a a 1) ≤ _) ⟨w, rfl⟩⟩
  cases of.shows g; assumption

variable (smul : ∀ {a b : Deg H} {s} (g : 𝔖), s ∈ Y.all.sec ↑(b - a) → R.act a b (g • s) = spare g • R.act a b s)
include smul

theorem rk_spectator {a : α → Deg H} {b : β → Deg H} {s : β → α → Y.Ring} (m : ∀ j i, s j i ∈ Y.all.sec ↑(b j - a i)) (c : Y.C) :
    letI B := Matrix.of fun (p : Σ j, Fin (n (b j))) (q : Σ i, Fin (n (a i))) => R.act _ _ (Y.toEven (s p.1 q.1)) p.2 q.2
    ev (od c) ⫫ B ∧ Mx.rk (ev (od c) • B) = ‖c‖ * Mx.rk (Matrix.of fun (p : Σ j, Fin (n (b j))) (q : Σ i, Fin (n (a i))) => R.act _ _ (s p.1 q.1) p.2 q.2) := by
  obtain ⟨g, e⟩ := exists_move_eq even s
  obtain ⟨S, sub, count, lies⟩ := (lies_move even (Nominal.lies s)).exists_countable
  have eq j i : Y.toEven (s j i) = move even s j i := funext fun n => (map_move even (fun s : β → α → Y.Ring => s j i n) (fun _ _ => rfl) s).symm
  refine (and_iff_left_of_imp fun apart => ?_).2 ?_
  rw [Mx.rk_smul apart, rkOf_field, norm_hom, norm_hom, ← rk_map (MulSemiringAction.toRingHom 𝔖 Y.C (spare g)) (Matrix.of fun (p : Σ j, Fin (n (b j))) (q : Σ i, Fin (n (a i))) =>
    R.act _ _ (s p.1 q.1) p.2 q.2)]
  · exact congrArg (_ * Mx.rk ·) (Matrix.ext fun p q => by simp only [of_apply, eq, e]; exact congrFun₂ (smul g (m p.1 q.1)) p.2 q.2)
  refine (lies_move even (lies_range_odd_oddEmbedding c)).apart (T := range odd ∪ even '' S) (lies_pi.2 fun p => lies_pi.2 fun q => Weak.lies_of_spare count fun g f =>
    congrFun₂ ((smul g (toEven_mem (m p.1 q.1))).symm.trans (congrArg _ (by rw [eq]; exact congrFun₂ (lies.fixed f) p.1 q.1))) p.2 q.2) ?_
  refine disjoint_union_right.2 ⟨disjoint_halves.mono_left (image_subset_range ..), (disjoint_image_iff even.injective).2 (disjoint_halves.symm.mono_right (sub.trans (image_subset_range ..)))⟩

set_option maxHeartbeats 800000 in
theorem blockRank_times (const : ∀ a c, R.act a a (Y.const c) = ev (UltraPower.mk late c) • R.act a a 1) (of : R.IsRowMatrixModel M ι) {H'} (T : PolarisedCircleProduct Y H H') {w} {a : α → Deg H'} {b : β → Deg H'}
    (good : ∀ c ∈ range a ∪ range b, slopes c = w ∧ G (T.mid c) ∧ IsLat Y.C (M.obj (T.mid c)) ∧ tame M (T.mid c) = ⊤) {s : β → α → Y.Ring}
    (m : ∀ j i, s j i ∈ Y.all.sec ↑(T.mid (b j) - T.mid (a i))) (up : ∀ j i, (raise Y).ring (s j i) ∈ Y.line.all.sec ↑(b j - a i)) :
    blockRank (T.times M) a b (fun j i => Y.line.all.of (b j - a i) ((raise Y).ring (s j i))) =
      width T.L w * blockRank M (T.mid <| a ·) (T.mid <| b ·) fun j i => Y.all.of (T.mid (b j) - T.mid (a i)) (s j i) := by
  choose sa ga la ta using fun i => good (a i) (.inl ⟨i, rfl⟩)
  choose _ gb lb _ using fun j => good (b j) (.inr ⟨j, rfl⟩)
  have share i : UltraPower.mk late (T.share (a i)) = od (UltraPower.diag late (UltraPower.diag late (T.cut (arc T.L w)))) := by
    rw [← sa i]; exact map_move odd (fun x : Y.K => UltraPower.diag late (UltraPower.diag late x)) (fun _ _ => by simp) _
  rw [blockRank_turn, blockRank_eq (M := M) (fun i => ι (T.mid (a i))) (fun j => ι (T.mid (b j))) (fun j => (rows_exact of (gb j)).1) (fun j i => R.act _ _ (s j i))
      (fun i w => ((rows_exact of (ga i)).2 w).imp fun v e j => by rw [e, mulVec_mulVec, R.mul_one (m j i)]) fun j i v => (of.comm (ga i) (gb j) (m j i) v).symm,
    show width T.L w = ‖UltraPower.diag late (UltraPower.diag late (T.cut (arc T.L w)))‖ by rw [norm_map, norm_map, T.norm_cut], ← (rk_spectator smul m _).2]
  generalize UltraPower.diag late (UltraPower.diag late (T.cut (arc T.L w))) = c at share ⊢
  have cut i v : ι _ (Over.mul M _ _ (Y.const (T.share (a i))) v) = ev (od c) • ι (T.mid (a i)) v := by
    rw [← of.comm (ga i) (ga i) (const_mem_sub ..), const, share, smul_mulVec, (of.shows (ga i)).fix]
  have comm j i (v : _ → Y.C) : R.act (T.mid (a i)) (T.mid (b j)) (Y.toEven (s j i)) *ᵥ (ev (od c) • v) = (ev (od c) • R.act _ _ (Y.toEven (s j i))) *ᵥ v := funext fun p => by
    simp only [mulVec, dotProduct, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun q _ => (mul_assoc ..).symm.trans
      (congrArg (· * v q) ((rk_spectator smul m c).1.symm.of fun _ e => congrFun₂ e ⟨j, p⟩ ⟨i, q⟩).commute)
  have fix i v : ev (od c) • ι _ (T.incl M (a i) v) = ι _ (T.incl M (a i) v) :=
    (cut ..).symm.trans (congrArg _ ((apply_fn (const_mem_sub ..) v.2.1).symm.trans ((congrArg (apply M _ _ · v.1) T.fn_share).trans v.2.2)))
  refine blockRank_eq (M := T.long M) (fun i => ι _ ∘ₗ T.incl M (a i)) (fun j => ι _ ∘ₗ T.incl M (b j)) (fun j => (rows_exact of (gb j)).1.comp T.incl_injective)
    (fun j i => ev (od c) • R.act (T.mid (a i)) (T.mid (b j)) (Y.toEven (s j i))) (fun i w => ?_) fun j i v => ?_
  · obtain ⟨u, e⟩ := (rows_exact of (ga i)).2 w
    obtain ⟨v, k⟩ := (T.range_incl (ta i)).ge ⟨u, rfl⟩
    refine ⟨v, fun j => ?_⟩
    rw [← comm, LinearMap.comp_apply, fix, k, cut, comm, e, mulVec_mulVec, Matrix.smul_mul, R.mul_one (toEven_mem (m j i))]
  rw [← comm, LinearMap.comp_apply, LinearMap.comp_apply, fix, of.comm (ga i) (gb j) (toEven_mem (m j i))]
  exact congrArg _ (T.incl_mul (up j i) (toEven_mem (m j i)) (fn_toEven.trans (T.fn_ultraPower_map_emb _).symm) v)

end FormsAsCovers.Summit.Robustness.Link.Wide
