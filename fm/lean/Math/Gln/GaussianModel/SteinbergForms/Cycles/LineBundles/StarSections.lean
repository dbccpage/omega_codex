import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.StageBase
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.GenericValues
import Gln.GaussianModel.MaassForms.RichFields.CountableSaturation

noncomputable section
namespace SteinbergForms.Twigs.Stage
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open GaussianFoundations.Laurent (Op unit_fun_eq)
open scoped Pointwise

variable {G : DimGroup} {ι α I κ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Countable I] [Fintype κ] {X : Stage G ι} {U W : Set Site} {R : X.Roots}
  {M T : X.Root} {s : X.Star α} {x : κ → Op X.Big} {π : I → Op X.Big} {c c' : X.Big.Sub Unit} {ε : ℝ}

section
variable {K : Lin} {a b d : Type} [Finite a] [Finite b] [Finite d] {Θ : K.Sub (a ⊕ b)}

theorem _root_.SteinbergForms.Twigs.iff_of_inf_eq {A : K.Sub a} {B : K.Sub b} (h : Θ ⊓ A.comap .fst = Θ ⊓ B.comap .snd) {t s} (m : Θ.Rel t s) : t ∈ A ↔ s ∈ B := by
  simpa [show Sum.elim t s ∈ Θ from m] using congr(Sum.elim t s ∈ $h)

theorem _root_.SteinbergForms.Twigs.quotRank_relComp_le [Ranked K] (Θ : K.Sub (a ⊕ b)) (Ψ : K.Sub (d ⊕ a)) :
    exc (Θ.map .snd) ((Θ.relComp Ψ).map .snd) ≤ exc (Θ.map .fst) (Ψ.map .snd ⊔ Θ.comap .inl) := by
  refine le_trans (excess_mono₃ (fun _ m => ?_) fun _ m => ?_) ((exc_relImage_le₂ Θ Θ _ _).trans_eq (by rw [excess_self₃, zero_add]))
  · exact mem_relImage.2 ((mem_map_snd.1 m).imp fun _ h => ⟨mem_map_fst.2 ⟨_, h⟩, h⟩)
  obtain ⟨_, n, h⟩ := mem_relImage.1 m
  obtain ⟨y, p, z, q, rfl⟩ := mem_sup.1 n
  exact mem_map_snd.2 ((mem_map_snd.1 p).imp fun _ p => rel_relComp.2 ⟨y, p, by simpa using h.sub (mem_comap_inl.1 q)⟩)

end

variable (R) in
def Roots.HasIsos : Prop := ∀ {α β : Type} [Fintype α] [Fintype β] (t : X.Star α) (s : X.Star β) {U : Set Site}, t.width = s.width → U.Countable →
  Disjoint U (t.pad.sites ∪ s.pad.sites) →
    ∃ φ : Op X.Big, IsUnit φ ∧ On Uᶜ φ.graph ∧ ∀ n, (R n).length.IsBoundedAbove (φ • t.gen.ops ∪ s.gen.ops) (widthVolume G (root n + s.width))

theorem Star.on {z} (m : z ∈ s.gen.ops) : On s.pad.sites z.graph := by classical exact s.sites_gen ▸ s.gen.on m

variable (U W M T s x c c') in
structure Merges : Prop where
  width : T.width + s.width = M.width
  mem (q : κ) : x q ∈ s.gen.ops
  len : widthVolume G M.width ≤ T.len (row x)
  countable : U.Countable ∧ W.Countable
  apart : Disjoint T.sites s.pad.sites
  off : Disjoint U (M.sites ∪ T.sites ∪ s.pad.sites ∪ W) ∧ Disjoint W (M.sites ∪ T.sites ∪ s.pad.sites)
  const : (X.const c ∧ On W c) ∧ X.const c' ∧ On W c'
  rk_eq : rk c * M.unit = rk c' * T.unit

namespace Merges
variable (h : Merges U W M T s x c c') (iso : R.HasIsos) (hπ : ∀ k, X.field (π k).graph ∧ On U (π k).graph) (one : 1 ∈ Set.range π)
include h iso hπ one

theorem exists_small {n g} {e : X.Big.Sub Unit} (d : Disjoint ((R n).move g).sites (M.sites ∪ T.sites ∪ s.pad.sites ∪ U ∪ W)) (he : X.const e ∧ On W e)
    (r : rk c * M.unit = rk e * (R n).unit) : ∃ Θ, X.const Θ ∧ On Uᶜ Θ ∧ Θ ≤ (M.space ⊓ c).prod ((T.space ⊓ c').pow κ) ∧
      exc ((T.space ⊓ c').pow κ) (Θ.map .snd) ≤ rk c * M.unit * (widthVolume G (root n + M.width) - widthVolume G M.width) ∧
      ∀ k, Θ ⊓ (M.Γ (π k).ker).comap .fst = Θ ⊓ (T.null (π k * x ·)).comap .snd := by
  classical
  obtain ⟨wd, mem, -, ⟨u, w⟩, ap, ⟨du, dw⟩, ⟨hc, hc'⟩, rc⟩ := h
  have wn : ((R n).move g).width = root n := R.width n
  have ln {κ} [Fintype κ] (y : κ → _) := (R n).len_move g (row y)
  change _ = _ * ((R n).move g).unit at r
  generalize (R n).move g = N at *
  have ox (q) := Star.on (mem q)
  obtain ⟨t₁, w₁, d₁, κ₁, _, x₁, m₁, l₁, Θ₁, c₁, o₁, f₁, s₁, h₁⟩ := M.transfer N (f := fun k => row fun _ : Unit => π k) (fun k _ _ => (hπ k).1) (fun k _ _ => (hπ k).2)
    u w (by sites) (by sites) (by sites) hc he r.le
  obtain ⟨t₂, w₂, d₂, κ₂, _, x₂, m₂, -, Θ₂, c₂, o₂, f₂, s₂, h₂⟩ := T.transfer N (f := fun k => row (π k * x ·))
    (fun k _ q => op_mul (hπ k).1 (Pad.field_of_mem (s.mem_forms (mem q)))) (fun k _ q => op_mul (On.inl (hπ k).2) (On.inr (ox q)))
    (u.union s.pad.countable) w (by sites) (by sites) (by sites) hc' he (rc ▸ r).le
  have ds : Disjoint s.pad.sites t₂.pad.sites := by sites
  obtain ⟨φ, unit, oφ, le⟩ := iso (s.sum t₂ ds) t₁ (by rw [w₁, ← wd, ← w₂, add_comm]; exact Fintype.sum_sum_type _) ((u.union w).union N.countable)
    (by rw [Star.sites_sum]; sites)
  let y (q : κ × κ₂) := φ * (x q.1 * x₂ q.2)
  have oy (q) : On (U ∪ W ∪ N.sites)ᶜ (y q).graph := op_mul oφ (op_mul (by sites [ox q.1]) (by sites [Star.on (m₂ q.2)]))
  have oz (q) : On (U ∪ W ∪ N.sites)ᶜ (x₁ q).graph := by sites [Star.on (m₁ q)]
  have oy' (q) : On N.sitesᶜ (y q).graph := by sites [oy q]
  have oz' (q) : On N.sitesᶜ (x₁ q).graph := by sites [oz q]
  have oe : On (N.sites ∪ (U ∪ W ∪ N.sites)ᶜ)ᶜ e := by sites [he.2]
  have tot := N.exists_same oz oy (by sites) oe ((ln _).trans_le ((le n (Sum.rec (.inr <| m₁ ·) (fun q => .inl ⟨_, by
    rw [Star.gen, Fintype.prod_sum_type]; exact ⟨by rwa [← s.sites_gen, ← t₂.sites_gen] at ds, _, mem q.1, _, m₂ q.2, rfl⟩, rfl⟩) ·)).trans (by rwa [w₁, ← wn])))
  replace h₁ (k) {r a} (m : Θ₁.Rel r a) : a ∈ M.Γ (π k).ker ↔ ∀ᶠ v in N.values, π k (∑ q, x₁ q (v (r q))) = 0 := by
    have := iff_of_inf_eq (h₁ k) (t := (r ·.2)) (s := a) (mem_packAlong.2 fun _ => m)
    rw [N.mem_Γ (Root.on_ker (f := twist (row fun _ : Unit => π k) x₁) fun _ _ => op_mul (x := π k) (by sites [(hπ k).2]) (oz' _))
      (mem_pow.2 fun q => (mem_pow.1 (f₁ (mem_map_fst.2 ⟨_, m⟩)) q.2).1), ker_mat_unit] at this
    simpa [twist, Fintype.sum_prod_type, unit_fun_eq] using this.symm
  replace f₂ : (packAlong κ Θ₂).map .fst ≤ (N.space ⊓ e).pow _ := by grw [map_fst_packAlong, f₂]; intro; simp +contextual
  refine ⟨(packAlong κ Θ₂).relComp ((N.same x₁ y ⊓ (N.space ⊓ e).pow _).relComp Θ₁.relSymm), ?_, ?_, rel_le_iff.2 fun a t m => ?_, ?_, fun k => rel_ext fun a t => ?_⟩
  · have := N.const_Γ (Root.on_same oz' oy'); have := N.const_space; have := he.1
    exact Class.relComp _ (Class.packAlong _ c₂) (Class.relComp _ (by in_class) (Class.relSymm _ c₁))
  · exact Class.relComp _ (Class.packAlong _ (by sites)) (Class.relComp _ (by sites [N.on_Γ (Root.on_same oz oy), N.on_space, he.2]) (Class.relSymm _ o₁))
  · simp only [rel_relComp, rel_relSymm] at m
    obtain ⟨_, ⟨_, p, -⟩, q⟩ := m
    exact mem_prod.2 ⟨s₁.le (mem_map_snd.2 ⟨_, p⟩), (s₂ ▸ map_snd_packAlong Θ₂).le (mem_map_snd.2 ⟨_, q⟩)⟩
  · have sub : N.null x₁ ⊓ (N.space ⊓ e).pow _ ≤ (N.same x₁ y ⊓ (N.space ⊓ e).pow _).comap .inl := by rw [← N.same_inl oz' oy']; intro; simp +contextual
    have big : exc (Θ₁.map .fst) (N.null x₁) = rk (M.space ⊓ c) := by
      obtain ⟨k, e⟩ := one
      rw [← s₁, ← excess_bot₂, ← Jets.excess_comap_eq, ← Jets.excess_comap_eq, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
      congr 2
      refine rel_ext fun r a => and_congr_right fun m => ?_
      have := (N.mem_null oz' (mem_pow.2 fun _ => (mem_pow.1 (f₁ (mem_map_fst.2 ⟨_, m⟩)) _).1)).trans (e ▸ h₁ k m :).symm
      rw [Op.ker_eq_bot.2 Function.injective_id, M.Γ_bot] at this
      simpa [-Lin.Sub.mem_bot] using! this
    grw [← s₂, ← map_snd_packAlong, quotRank_relComp_le, ← le_sup_left, f₂, ← tot, quotRank_relComp_le, ← sub, ← relImage_top Θ₁.relSymm, relImage_relSymm, relPreimage_top,
      inf_le_right (a := N.same ..), show ((N.space ⊓ e).pow _).map .fst ≤ (N.space ⊓ e).pow κ₁ from map_le_iff.2 fun _ => by simp +contextual,
      Jets.excess_sup_eq_sub₄, sup_eq_left.2 f₁, excess_inf_eq_of_le₂ le_rfl, excess_inf_eq_of_le₂ f₁, big, N.quotRank_pow_gamma_ker_eq_mul (f := row x₁) (fun _ => oz) (by sites) oe, ← r,
      l₁.antisymm' (w₁ ▸ t₁.len_row_le_volumes_width_add N (t₁.mem_forms <| m₁ ·)), Indep.rk_inf (by sites [M.on_space, hc.2]), M.rk_space, wn]
    exact le_of_eq (by ring)
  refine and_congr_right fun m => ?_
  obtain ⟨z, m, q⟩ := rel_relComp.1 m
  obtain ⟨r, p, m, i⟩ := rel_relComp.1 m
  have j : z ∈ N.space.pow _ := mem_pow.2 fun q => (mem_pow.1 i (.inr q)).1
  suffices a ∈ M.Γ (π k).ker ↔ t ∈ T.null (π k * x ·) by simpa using! this
  rw [h₁ k (rel_relSymm.1 p), ← iff_of_inf_eq (h₂ k) q,
    N.mem_Γ (Root.on_ker (f := twist (row (π k * x ·)) x₂) fun _ q =>
      op_mul (op_mul (x := π k) (by sites [(hπ k).2]) (by sites [ox q.1])) (by sites [Star.on (m₂ q.2)])) j]
  refine eventually_congr (((N.rel_same oz' oy' (mem_pow.2 fun q => (mem_pow.1 i (.inl q)).1) j).1 m).mono fun v e => ?_)
  rw [show ∑ q, x₁ q (v (r q)) = φ (∑ q : κ × κ₂, x q.1 (x₂ q.2 (v (z q)))) from e.trans (by simp [y]), ← Op.mul_apply,
    commute (hπ k).2 (by sites), Op.mul_apply, map_eq_zero_iff _ (Op.isUnit_iff_bijective.1 unit).1]
  simp [twist, unit_fun_eq]

theorem exists_near (p : 0 < ε) : ∃ Θ, X.const Θ ∧ On Uᶜ Θ ∧ Θ ≤ (M.space ⊓ c).prod ((T.space ⊓ c').pow κ) ∧ exc ((T.space ⊓ c').pow κ) (Θ.map .snd) < ε ∧
    ∀ k, Θ ⊓ (M.Γ (π k).ker).comap .fst = Θ ⊓ (T.null (π k * x ·)).comap .snd := by
  obtain ⟨n, small⟩ := ((((show Continuous fun w : ι → Width => rk c * M.unit * (widthVolume G (w + M.width) - widthVolume G M.width) by unfold widthVolume; fun_prop).tendsto' 0 0
    (by simp)).comp tendsto_root).eventually_lt_const p).exists
  obtain ⟨wd, mem, len, ⟨u, w⟩, ap, ⟨du, dw⟩, ⟨⟨cc, oc⟩, cc', oc'⟩, rc⟩ := h
  have := M.unit_pos; have := (R n).unit_pos; have := rk_nonneg c
  have all := (((M.countable.union T.countable).union s.pad.countable).union u).union w
  obtain ⟨V, v, dv, d, hd⟩ := X.exists_ranks all (r := ![(R n).unit / (rk c * M.unit + (R n).unit), rk c * M.unit / (rk c * M.unit + (R n).unit)])
    (Fin.forall_fin_two.2 (by constructor <;> exact ⟨by dsimp; positivity, div_le_one_of_le₀ (by simp; positivity) (by positivity)⟩))
  obtain ⟨⟨cd, od⟩, rd⟩ := hd 0
  have pos : 0 < rk (d 0) := by rw [rd]; dsimp; positivity
  obtain ⟨g, dg⟩ := (R n).exists_move (all.union v)
  have r {c} (o : On W c) : rk (c ⊓ d 0) = rk c * rk (d 0) := Indep.rk_inf (by sites)
  obtain ⟨Θ, k, o, l, e, m⟩ := exists_small (c := c ⊓ d 0) (c' := c' ⊓ d 0) ⟨wd, mem, len, ⟨u, w.union v⟩, ap, ⟨by sites, by sites⟩,
    ⟨⟨by in_class, by sites⟩, by in_class, by sites⟩, by rw [r oc, r oc']; linear_combination rk (d 0) * rc⟩ iso hπ one (n := n) (g := g) (by rwa [← Set.union_assoc])
    ⟨(hd 1).1.1, On.inr (hd 1).1.2⟩ (by rw [r oc, rd, (hd 1).2]; dsimp; ring)
  obtain ⟨Z, z, oz⟩ := exists_on Θ
  obtain ⟨q, i, j⟩ := X.rich_const.exists_cancel (Class.bot _) cd (bot_lt_iff_ne_bot.2 (mt rk_eq_zero.2 pos.ne')) v (Class.bot _) od (all.union z)
  have om := M.on_space; have ot := T.on_space
  refine ⟨q.down Θ, i.down (Class.bot _) k, by sites [q.on_down o], by grw [l, inf_le_left (a := c), inf_le_left (a := c'), q.down_off (by sites)], ?_, fun k => ?_⟩
  · rw [← q.down_map (by sites) (l.trans fun _ => by simp +contextual), q.excess_down_right_eq_div (by sites) (by sites), ← ShareLe.pow_inf, inf_assoc, pow_bot, sup_bot_eq,
      rk_bot, sub_zero, div_lt_iff₀ pos]
    grw [e, r oc]; dsimp at small; nlinarith
  have a := M.on_Γ (ker_mem (hπ k).2)
  have b := T.on_Γ (Root.on_ker (f := row (π k * x ·)) fun _ q => op_mul (On.inl (hπ k).2) (On.inr (Star.on (mem q))))
  rw [← q.down_inf_off (by sites) (by simp), m, q.down_inf_off (by sites) (by simp)]

theorem exists_map : ∃ θ : X.Big.Map κ Unit, X.const θ.graph ∧ On Uᶜ θ.graph ∧ θ.image ((T.space ⊓ c').pow κ) = M.space ⊓ c ∧
    ∀ k, ∀ t ∈ (T.space ⊓ c').pow κ, θ t ∈ M.Γ (π k).ker ↔ t ∈ T.null (π k * x ·) := by
  classical
  obtain ⟨Θ, m, l⟩ := FieldUltraproduct.saturated_in (ι := fun _ : Unit => Unit ⊕ κ) (fun _ i => (X.vars i).const.toClass ⊓ On Uᶜ) (f := fun k Θ =>
    max (max (exc (Θ ()) ((M.space ⊓ c).prod ((T.space ⊓ c').pow κ))) (exc ((T.space ⊓ c').pow κ) ((Θ ()).map .snd)))
      (dist (Θ () ⊓ (M.Γ (π k).ker).comap .fst) (Θ () ⊓ (T.null (π k * x ·)).comap .snd))) (fun _ => by internal) fun _ ε p =>
    have ⟨Θ, k, o, l, e, m⟩ := h.exists_near iso hπ one p
    ⟨fun _ => Θ, fun _ => Class.uprod_inf_on.2 ⟨k, o⟩, fun k _ => by simp [excess_eq_zero₂.2 l, e, m, p]⟩
  simp only [max_le_iff, dist_le_zero, (exc_nonneg ..).ge_iff_eq', excess_eq_zero₂] at l
  replace m := Class.uprod_inf_on.1 (m ())
  generalize Θ () = Θ at m l
  obtain ⟨k, e⟩ := one
  have ker : M.Γ (π k).ker = ⊥ := by rw [e, Op.ker_eq_bot.2 Function.injective_id, M.Γ_bot]
  obtain ⟨θ, a, b, g⟩ := exists_extension_off X.rich_const h.countable.1 (Class.relSymm _ m.1) (Class.relSymm _ m.2)
    fun _ m => ker.le ((iff_of_inf_eq (l k).2 (rel_relSymm.1 m)).2 (zero_mem _))
  have rel {t} (m : t ∈ (T.space ⊓ c').pow κ) : Θ.Rel (θ t) t := have ⟨_, m⟩ := mem_map_snd.1 ((l k).1.2 m); g _ _ (rel_relSymm.2 m) ▸ m
  refine ⟨θ, a, b, eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (mem_prod.1 ((l k).1.1 (rel m))).1) ?_,
    fun k _ m => iff_of_inf_eq (l k).2 (rel m)⟩
  obtain ⟨-, mem, len, -, ap, ⟨-, dw⟩, ⟨⟨-, oc⟩, -, oc'⟩, rc⟩ := h
  have := rk_nonneg c'; have := T.unit_pos
  grw [Lin.Map.rk_image, ← excess_inf_eq_of_le₂ le_rfl, show θ.ker ⊓ (T.space ⊓ c').pow κ ≤ T.null x from fun _ m => by
    simpa [e] using (iff_of_inf_eq (l k).2 (rel m.2)).1 (ker.ge (Lin.Map.mem_preimage.1 m.1)), T.quotRank_pow_gamma_ker_eq_mul (f := row x) (fun _ q => Star.on (mem q)) ap (by sites),
    ← len, ← rc, Indep.rk_inf (by sites [M.on_space]), M.rk_space]
  exact le_of_eq (by ring)

end Merges
end SteinbergForms.Twigs.Stage
