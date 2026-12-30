import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SmallImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.Sheaf

noncomputable section
namespace FormsAsCovers.Summit.Model.Over
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology RamanujanBound
open Tests.Filtration (of_mem)
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {a b v : Deg H} {r : ℝ}
local notation "𝐡" => Tests.Space.polar H

variable (N) in
def Embeds : Prop := ∀ (a : Deg H) (k : ℕ), IsConvex (k • 𝐡 + a).1 → Function.Injective (LinearMap.pi fun i => (N.act a (k • 𝐡 + a) ((Y.all.axes H).x i ^ k)).hom)

variable (Y) in
theorem axis_mem (a : Deg H) (k : ℕ) (i) : (Y.all.axes H).x i ^ k ∈ Y.all.deg H (k • 𝐡 + a - a) :=
  (add_sub_cancel_right (k • 𝐡) a).symm ▸ SetLike.pow_mem_graded k ((Y.all.axes H).mem i)

theorem IsRegular.embeds (h : IsRegular N) (z : ∀ a v, (∀ b : Deg H, IsConvex b.1 → ∀ x, N.act a b x v = 0) → v = 0) : Embeds N := fun a k _ =>
  (injective_iff_map_eq_zero _).2 fun v e => z a v fun b c x => by
    obtain ⟨s, -, q⟩ := exists_part a b x
    refine eq_zero_of_nilpotent (h.ray c) fun i => ⟨k, fun g => ?_⟩
    rw [q, ← ModuleCat.comp_apply, N.act_comp (of_mem ..), (((Y.all.axes H).central i _).pow_left k).eq, ← N.act_comp (axis_mem Y a k i)]
    exact (congrArg (N.act _ g _) (congrFun e i)).trans (map_zero _)

namespace Embeds
variable (h : Embeds N) (fin : ∀ a, elen (N.obj a) ≠ ∞) {k : ℕ}
include h

theorem kills {D} (z : ∀ a b : Deg H, IsConvex a.1 → a.1 + D ≤ b.1 → mul N a b 1 = 0) : Kills N D := fun a b l => by
  obtain ⟨k, x, y⟩ := ((Tests.Space.eventually_convex a).and (Tests.Space.eventually_convex b)).exists
  refine ModuleCat.hom_ext (LinearMap.ext fun v => (injective_iff_map_eq_zero _).1 (h b k y) _ (funext fun i => show (mul N a b 1 ≫ N.act _ _ _) v = 0 from ?_))
  replace z := z _ (k • 𝐡 + b) x ((add_assoc ..).trans_le (add_le_add le_rfl l))
  rw [N.act_comp (of_mem ..), (((Y.all.axes H).central i _).pow_left k).eq, ← N.act_comp (axis_mem Y a k i), ← add_sub_add_left_eq_sub b a (k • 𝐡), ← Over.mul, z, Limits.comp_zero]; rfl

include fin

theorem ker_le (c : IsConvex (k • 𝐡 + a).1) (s) : dim N a - reach N a (a + v) s ≤ (d + 1) * (dim N (k • 𝐡 + a) - reach N (k • 𝐡 + a) (k • 𝐡 + a + v) s) := by
  have : Rk (mul N a (a + v) s).hom.ker ⊥ ≤ ∑ _ : Fin (d + 1), Rk (mul N (k • 𝐡 + a) (k • 𝐡 + a + v) s).hom.ker ⊥ := by
    rw [← Rk.map_eq (h a k c), Submodule.map_bot, ← Rk.pi, Submodule.pi_univ_bot]
    refine Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun w (z : N.act _ _ _ w = 0) j _ => show (N.act a _ _ ≫ N.act _ _ _) w = 0 from ?_)
    rw [add_sub_cancel_left] at z ⊢
    rw [N.act_comp (axis_mem Y a k j), ← (((Y.all.axes H).central j _).pow_left k).eq, N.act_mul _ _ (of_mem v s) (add_comm v a), ModuleCat.comp_apply, z, map_zero]
  replace := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => Rk_row_ne_top (fin _) _ _) this
  rwa [Fin.sum_const, ENNReal.toReal_nsmul, ker_eq (fin _), ker_eq (fin _), nsmul_eq_mul, Nat.cast_succ] at this

theorem areThick {I : Type} {l : Filter I} (f : M ⟶ N) (old : ∀ a, elen (M.obj a) ≠ ∞) (onto : ∀ a, Function.Surjective (f.app a))
    (iso : ∀ a : Deg H, IsConvex a.1 → IsIso (f.app a)) (thick : AreUniformlyThick l fun _ => M) : AreUniformlyThick l fun _ => N := fun a ε p => by
  obtain ⟨k, c⟩ := (Tests.Space.eventually_convex (a - 𝐡)).exists
  obtain ⟨e, z, small⟩ := exists_pos_mul_lt p (d + 2 : ℝ)
  obtain ⟨⟨δ, p, low⟩, η, q, high⟩ := And.intro (thick a e z) (thick (k • 𝐡 + a) e z)
  obtain ⟨t, pos, l₁, l₂, l₃⟩ : ∃ t > 0, t ≤ δ ∧ t ≤ η ∧ t ≤ 1 := ⟨min δ (min η 1), by positivity, by simp⟩
  refine ⟨t, pos, (low.and high).mono fun _ ⟨low, high⟩ θ i s m r => ?_⟩
  specialize low θ ⟨i.1, i.2.trans l₁⟩ s m (by linarith)
  specialize high θ ⟨i.1, i.2.trans l₂⟩ s m (by linarith)
  have x : IsConvex (k • 𝐡 + (a - θ • 𝐡)).1 := isConvex_add c (sub_nonneg.2 (i.2.trans l₃)) (by module)
  have y : IsConvex (k • 𝐡 + a).1 := isConvex_add c zero_le_one (by module)
  have ker := h.ker_le (v := θ • 𝐡) fin x s
  rw [add_assoc, sub_add_cancel, ← reach_one (a := k • 𝐡 + _), reach_of_iso f (iso _ x) (iso _ x), reach_of_iso f (iso _ x) (iso _ y), reach_one, ← add_sub_assoc] at ker
  have coker : Rk ⊤ (mul N (a - θ • 𝐡) a s).hom.range ≤ Rk ⊤ (mul M (a - θ • 𝐡) a s).hom.range :=
    (Rk.comap_eq (f := (f.app a).hom) (onto a) ..).ge.trans (Rk.mono le_top (by rintro _ ⟨v, rfl⟩; exact ⟨_, (map_mul_apply f v).symm⟩))
  replace coker := ENNReal.toReal_mono (Rk_row_ne_top (old a) _ _) coker
  rw [coker_eq (fin a), coker_eq (old a)] at coker
  rw [loss_eq (old _) (old _)] at low high
  rw [loss_eq (fin _) (fin _)]
  nlinarith [reach_le_left (b := a) (s := s) (old (a - θ • 𝐡)), reach_le_right (a := k • 𝐡 + a - θ • 𝐡) (s := s) (old (k • 𝐡 + a)), d.cast_nonneg (α := ℝ)]

end Embeds

structure Sheaf.IsTidy (E : Y.Sheaf H) (f : E.M ⟶ N) : Prop where
  iso (a : Deg H) : IsConvex a.1 → IsIso (f.app a)
  steady {h : Deg H} : IsConvex h.1 → IsSteady N h
  thick : AreUniformlyThick tripleUltrafilter.1 fun _ => N
  kills {D} : Kills E.M D → Kills N D

theorem dim_of_iso (f : M ⟶ N) (k : IsIso (f.app a)) : dim N a = dim M a := by simpa only [reach_one] using reach_of_iso f k k 1

theorem Kernels.of_iso (h : Kernels M a v r) (f : M ⟶ N) (p : IsIso (f.app a)) (q : IsIso (f.app (a + v))) : Kernels N a v r := fun s m u => by
  rw [dim_of_iso f p, reach_of_iso f p q]; exact h s m u

theorem Sheaf.exists_tidy (E : Y.Sheaf H) : ∃ (N : Y.Mod H) (f : E.M ⟶ N), E.IsTidy f := by
  obtain ⟨M, f, i, old, thick⟩ := E.exists_saturated tripleUltrafilter.1
  have reg := E.regular.of_iso f i
  obtain ⟨Q, g, zero, all, onto, j⟩ := reg.exists_reduced fun a c => (E.plain.isOver a).of_iso f (i a c)
  have fin a := (all a).finite
  have emb : Embeds Q := (reg.of_iso g j).embeds fun a => (onto a).forall.2 fun v z => zero a v fun b c x =>
    ((ConcreteCategory.isIso_iff_bijective _).1 (j b c)).1 (congr($(g.comm a b x) v).trans ((z b c x).trans (map_zero _).symm))
  obtain ⟨N, k, same, space, lies, null⟩ := exists_hull fin
  have plain : IsPlain N := ⟨space, fun a => lies a (all a)⟩
  have two (a : Deg H) (c : IsConvex a.1) : IsIso ((f ≫ g).app a) := IsIso.comp_isIso' (i a c) (j a c)
  have iso (a : Deg H) (c : IsConvex a.1) : IsIso (((f ≫ g) ≫ k).app a) := IsIso.comp_isIso' (two a c) <| by
    have := two a c
    have := E.plain.space a
    have : IsLat Y.C (Q.obj a) := .of_equiv (asIso ((f ≫ g).app a)).toLinearEquiv.symm
    exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨LinearMap.ker_eq_bot.1 (le_bot_iff.1 (QuaternionForms.saturated_bot (null a).1)),
      LinearMap.range_eq_top.1 (top_unique (saturated_iff_fg.2 (Submodule.fg_range _) (null a).2))⟩
  refine ⟨N, _, iso, fun {h} c => ⟨plain, fun a ε p => ?_, ?_⟩, ?_, fun z => Kills.quot (emb.kills fun a b c l => ?_) plain k (null · |>.2)⟩
  · obtain ⟨n, c⟩ := (Tests.Space.eventually_convex a).exists
    filter_upwards [E.eventually_kernels (v := 𝐡) (ε := ε / (d + 1)) c H.2 (by positivity), eventually_mem_nhdsWithin] with δ thin z s m u
    have := sub_le_iff_le_add'.2 (thin.of_iso (f ≫ g) (two _ c) (two _ (isConvex_add c (le_of_lt z) rfl)) s m u)
    rw [same.dim, same.reach]
    linarith [emb.ker_le (v := δ • 𝐡) fin c s, (le_div_iff₀' (by positivity)).1 this]
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (eventually_mem_nhdsWithin.mono fun δ (z : 0 < δ) => ?_) (E.tendsto_thin (v := 𝐡) c H.2))
    obtain ⟨s, m, u⟩ := Y.exists_central (Divisors.smul_mem z.le H.2)
    have := loss_le_thin (v := δ • 𝐡) (E.finite h) (E.finite _) m u
    rw [loss_eq (E.finite _) (E.finite _)] at this
    rw [dim_of_iso _ (iso h c), dim_of_iso _ (iso _ (isConvex_add c z.le rfl)), Real.norm_eq_abs, abs_le]
    constructor <;> linarith [reach_le_left (b := h + δ • 𝐡) (s := s.1) (E.finite h), reach_le_right (a := h) (s := s.1) (E.finite (h + δ • 𝐡))]
  · simpa only [AreUniformlyThick, loss_eq (plain.isOver _).finite (plain.isOver _).finite, loss_eq (fin _) (fin _), same.dim, same.reach, _root_.one_mul] using emb.areThick fin g old onto j thick
  · have := two a c
    rw [← cancel_epi ((f ≫ g).app a), ← (f ≫ g).comm, ← Over.mul, z a b l, Limits.zero_comp, Limits.comp_zero]

end FormsAsCovers.Summit.Model.Over
