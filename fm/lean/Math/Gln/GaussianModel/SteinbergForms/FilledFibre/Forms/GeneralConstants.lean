import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Matrices
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HallLemma

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open Maass.Reduction.ValuationRanks.Valuations (diag)
open SteinbergRankThree.Bop (toMap)
open FilledFibreForms

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {ε : ℝ}

omit [SteinbergRankThree.Datum] in
theorem FilledFibreForms.exists_dist_turn {Θ : K.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) :
    ∃ θ : K.Map Unit Unit, θ.graph = Θ ∧ ∀ a b : K.Map Unit Unit, dist (Galois.turn Θ a.graph) b.graph = 2 * rk (θ * a - b * θ).range := by
  have a := rk_exact Mat.fst Θ
  have b := rk_exact Mat.snd Θ
  rw [p.functional] at a; rw [p.injective, p.target] at b
  obtain ⟨θ, rfl⟩ : ∃ θ : K.Map Unit Unit, θ.graph = Θ := ⟨_, Lin.Map.graph_ofGraph Θ (eq_of_le_of_rk_le le_top (by linarith)) <|
    le_bot_iff.1 fun x m => by simpa [funext_iff] using p.functional.le ⟨mem_comap.1 m, by simp [Pi.zero_def]⟩⟩
  have s : Function.Surjective θ := fun y => by simpa using mem_map_snd.1 (p.target.ge (mem_top (x := y)))
  have h : Function.Bijective θ := ⟨(θ.injective_iff_surjective rfl).2 s, s⟩
  refine ⟨θ, rfl, fun a b => ?_⟩
  have : Galois.turn θ.graph a.graph = (θ * a * θ.inv h).graph := by
    ext y
    simp only [Galois.mem_turn, Lin.Map.mem_graph, Sum.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, Lin.Map.mul_apply]
    refine ⟨fun ⟨x, e, p, q⟩ => ?_, fun e => ⟨Sum.elim (θ.inv h fun i => y (.inl i)) (a (θ.inv h fun i => y (.inl i))), rfl, θ.apply_inv_apply h _, e⟩⟩
    change θ (a (θ.inv h fun _ => y (.inl default))) = fun _ => y (.inr default)
    rw [← p, ← q, θ.inv_apply_apply]; exact congrArg θ e
  rw [this, Lin.Map.dist_graph, show θ * a - b * θ = (θ * a * θ.inv h - b).comp θ by ext; simp, Lin.Map.range, Lin.Map.range, Lin.Map.image_comp,
    show θ.image ⊤ = ⊤ from θ.surjective_iff.1 s]

namespace Frames.Vertex
variable {Y : Frames n K} (v : Y.Vertex) {D : Divisor n}

private theorem exists_turn {a} (h : a ∈ Y.forms D) (o : Off Y.sites a) {g : Equiv.Perm Site} (f : ∀ s ∈ Y.sites, g s = s) (e : 0 < ε) :
    ∃ Θ, (v.mean fun y => dist (Galois.turn Θ (Bop.val (a y)).graph) (Bop.val (g • a y)).graph) < 9 * ε := by
  obtain ⟨Θ, -, on, p, d⟩ := (IsRich.out (k := K)).swaps g _ Y.countable f (X := (Bop.val (v.value a)).graph) trivial ε e
  obtain ⟨θ, rfl, r⟩ := exists_dist_turn p
  obtain ⟨c, on, l⟩ := Bop.exists_near_off Y.countable on e
  have near (a b : Bop K) : |(c * a - b * c).rank - rk (θ * Bop.val a - Bop.val b * θ).range| ≤ 2 * ε := by
    have t (x y : K.Map Unit Unit) : |rk x.range - rk y.range| ≤ rk (x - y).range := by
      simpa [Lin.Map.dist_graph, ← mul_sub] using abs_dist_sub_le x.graph y.graph (0 : K.Map Unit Unit).graph
    refine (t ..).trans ?_
    rw [show Bop.val (c * a - b * c) - (θ * Bop.val a - Bop.val b * θ) = (Bop.val c - θ).comp (Bop.val a) + (-Bop.val b).comp (Bop.val c - θ) by ext1; simp; abel]
    grw [Lin.Map.rk_image_add_le, Lin.Map.image_comp, Lin.Map.image_comp, (-Bop.val b).rk_image_le, le_top (a := (Bop.val a).image ⊤), l, two_mul]
  have k := Y.perm_mem g h
  have x : (fun _ => c) * a ∈ Y.forms D := Y.mul_mem' (Y.const_mem c) h
  have y : g • a * (fun _ => c) ∈ Y.forms D := Y.mul_mem' k (Y.const_mem c)
  have oc : Off Y.sites fun _ : Y.Pt => c := fun _ => on
  have z := v.rank_value (sub_mem x y) ((oc.mul o).sub ((o.perm f).mul oc))
  rw [v.value_sub x y (oc.mul o) ((o.perm f).mul oc), v.value_mul (Y.const_mem c) h oc o, v.value_mul k (Y.const_mem c) (o.perm f) oc, v.value_const on, v.value_perm h o f] at z
  rw [Hom.map_graph, ← Bop.val_perm, r] at d
  refine ⟨θ.graph, (v.mean.mono (g := fun y => 2 * (c * a y - g • a y * c).rank + 4 * ε) fun y => ?_).trans_lt ?_⟩
  · rw [r]; linarith [(abs_le.1 (near (a y) (g • a y))).1]
  · simp at z ⊢; linarith [(abs_le.1 (near (v.value a) (g • v.value a))).2]

theorem base_graph_of_mem_forms {a} (h : a ∈ Y.forms D) : v.mean.IsMeanExchangeable fun y => (Bop.val (a y)).graph := by
  obtain ⟨S, c, o⟩ := Y.exists_on h
  have : HasLim fun y => (Bop.val (a y)).graph := ⟨S, c, o⟩
  refine .of_turn fun g ε e => ?_
  obtain ⟨k, d⟩ := Site.exists_disjoint (c.union (c.image g)) Y.countable
  rw [Set.image_union, Set.disjoint_union_right] at d
  obtain ⟨π, f, s⟩ := Site.exists_glue₂ Y.countable (c.image k) 1 (k * g * k⁻¹) d.1 (by simpa [Set.image_image] using d.2)
  obtain ⟨Θ, l⟩ := exists_turn v (Y.perm_mem k h) (fun y => ((o y).perm k).mono d.1.subset_compl_left) f (div_pos e (by norm_num : (0 : ℝ) < 9))
  refine ⟨perm k⁻¹ Θ, (v.mean.congr fun y => ?_).trans_lt (l.trans_eq (by ring))⟩
  have : π • k • a y = k • g • a y := by simpa only [mul_smul] using (o y).congr (g := π * k) (g' := k * g) fun x m => by simpa using s _ ⟨x, m, rfl⟩
  rw [← (perm k).dist_eq, Galois.map_turn, perm_perm_inv, Pi.smul_apply, this]; simp only [Bop.val_perm, Hom.map_graph]

theorem base_graph_of_matrix_mem_ring {a : Matrix μ ι (Y.Pt → Bop K)} (f : ∀ m i, a m i ∈ Y.ring) : v.mean.IsMeanExchangeable fun y => (toMap (a.map (· y))).graph := by
  have comp {α β γ : Type} [Finite α] [Finite β] [Finite γ] {f : Y.Pt → K.Map β γ} {g : Y.Pt → K.Map α β} (a : v.mean.IsMeanExchangeable fun y => (f y).graph)
      (b : v.mean.IsMeanExchangeable fun y => (g y).graph) : v.mean.IsMeanExchangeable fun y => ((f y).comp (g y)).graph := by simp only [Lin.Map.graph_comp, relComp, relSymm, Lin.Sub.reindex]; infer_instance
  have tuple {α β γ : Type} [Finite α] [Finite β] [Finite γ] {f : Y.Pt → α → K.Map β γ} (a : ∀ j, v.mean.IsMeanExchangeable fun y => (f y j).graph) :
      v.mean.IsMeanExchangeable fun y => (Lin.Map.tuple (f y)).graph := by simp only [Lin.Map.graph_tuple]; infer_instance
  exact comp (.const _) (comp (tuple fun m => comp (.const _) (tuple fun i => comp (v.base_graph_of_mem_forms (f m i).choose_spec) (.const _))) (.const _))

theorem _root_.SteinbergForms.Filling.FilledFibreForms.exists_general {P : Type} (w : Weight P) (Z : P → K.Sub ι) [w.IsMeanExchangeable Z] {S : Set Site} (c : S.Countable) (o : ∀ y, On S (Z y)) (e : 0 < ε) :
    ∃ c : Matrix ι Unit (Bop K), (w fun y => min 1 (exc ⊤ (Z y))) - ε ≤ w fun y => exc (toMap c).range (Z y) := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, (sub_le_self _ e.le).trans (w.mono fun y => inf_le_of_right_le (excess_mono₃ (fun x _ => Subsingleton.elim 0 x ▸ zero_mem _) le_rfl))⟩
  obtain ⟨Q⟩ := nonempty_packing (K := K) (ι := ι) c
  obtain ⟨T, t, q⟩ := GaussianFoundations.exists_on Q.map.graph
  have pos : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨l, g⟩ := exists_isGeneral (N := (⊤ : K.Sub Unit)) (c.union t) Set.countable_empty (by simp) (Class.top _) Q.q.rank_nonneg (by simpa using Q.q.rank_le_one)
  have : w.IsMeanExchangeable fun y => Q.map.preimage (Z y) := by simp only [Lin.Map.preimage, relPreimage]; infer_instance
  have := g.neBot
  obtain ⟨G, ⟨-, r, -⟩, l⟩ := (g.mem.and (g.generates w (fun y => Q.map.preimage (Z y)) (fun y => Class.HasMap.preimage (On.inr q) (On.inl (o y))) (div_pos e pos))).exists
  obtain ⟨γ, -, sq, rfl⟩ := Bop.exists_proj G
  obtain ⟨R, iso, -, s⟩ := exists_integral_iso (E := (⊤ : K.Sub Unit)) (A := (Bop.val γ).range.pow ι) (by rw [rk_pow, r, Q.rank_q]; simp)
  obtain ⟨f, rfl⟩ : ∃ f : K.Map Unit ι, f.graph = R := ⟨_, Lin.Map.graph_ofGraph R iso.source iso.slack⟩
  rw [← act_eq_relImage] at s
  obtain ⟨a, rfl⟩ := exists_toMap (s ▸ lat_within_ball _ 0)
  have le : (toMap (Q.spread γ)).range ≤ (toMap (Q.spread γ * a)).range := Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 <| by
    rw [Bop.toMap_mul, Lin.Map.range, Lin.Map.image_comp, show (toMap a).image ⊤ = (Bop.val γ).range.pow ι by simpa [-lat_pow] using congr(span $s)]
    refine Lin.Map.mem_image.2 ⟨fun i => Bop.val γ (fun _ => x i) (), mem_pow.2 fun i => Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩, ?_⟩
    have (x : Unit → K.M) : Bop.val γ (fun _ => Bop.val γ x ()) = Bop.val γ x := congr(Bop.val $sq x)
    ext; simp [Bop.toMap_apply, Packing.spread, this]
  refine ⟨Q.spread γ * a, ?_⟩
  grw [← (lt_div_iff₀' pos).1 l, ← Weight.const_mul, ← Weight.map_sub]
  refine w.mono fun y => le_trans ?_ ((Q.card_mul_quotRank_le_spread (o y) γ).trans (excess_mono₃ le le_rfl))
  grw [← le_abs_self, mul_sub, mul_min_of_nonneg _ _ pos.le, Q.rank_q, excess_of_ge₂ le_top, excess_of_ge₂ le_top, mul_sub, Q.rk_preimage (o y)]; simp

theorem exists_column {a : Matrix μ ι (Y.Pt → Bop K)} {b : Matrix μ κ (Y.Pt → Bop K)} (f : ∀ m i, a m i ∈ Y.ring) (g : ∀ m k, b m k ∈ Y.ring) (e : 0 < ε) :
    ∃ c : Matrix ι Unit (Bop K), (v.mean fun y => min 1 (exc (toMap (a.map (· y))).range (toMap (b.map (· y))).range)) - ε ≤
      v.mean fun y => exc (toMap (a.map (· y) * c)).range (toMap (b.map (· y))).range := by
  obtain ⟨S, s, p⟩ := Y.exists_sites fun x : μ × ι => f x.1 x.2
  obtain ⟨T, t, q⟩ := Y.exists_sites fun x : μ × κ => g x.1 x.2
  let Z (y) := (toMap (a.map (· y))).preimage (toMap (b.map (· y))).range
  have := v.base_graph_of_matrix_mem_ring f
  have := v.base_graph_of_matrix_mem_ring g
  have : v.mean.IsMeanExchangeable Z := by simp only [Z, Lin.Map.preimage, Lin.Map.range, Lin.Map.image, relPreimage]; infer_instance
  simpa [Z, excess_preimage₄, Bop.toMap_mul] using exists_general v.mean Z (s.union t) (fun y => (on_toMap fun i j => (p (i, j) y).mono (by simp)).preimage
    ((on_toMap fun i j => (q (i, j) y).mono (by simp)).image (Class.top _))) e
end Frames.Vertex

end SteinbergForms.Filling
