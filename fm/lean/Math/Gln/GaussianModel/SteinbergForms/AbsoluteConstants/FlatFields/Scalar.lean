import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.TightSubspaces
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic

noncomputable section
namespace SteinbergForms.Absolute.Flat
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub
open GaussianFoundations.Laurent (Op)
open Polynomial (C)

variable {K : Lin} [Tensor K] {ι κ : Type} [Finite ι] [Finite κ] {k : SubField K}

def ops (P : Class K) : Subring (Op K) :=
  have mul {x y : Op K} (a : P x.graph) (b : P y.graph) : P (x * y).graph := by rw [Op.graph_mul]; exact P.relComp a b
  have add {x y : Op K} (a : P x.graph) (b : P y.graph) : P (x + y).graph := by
    rw [Op.graph_add]; exact P.relComp (P.comap P.bot) (P.relComp (P.relProd a b) (P.comap P.bot))
  have one : P (1 : Op K).graph := by rw [Op.graph_one]; exact P.comap P.bot
  have neg : P (-1 : Op K).graph := by rw [show (-1 : Op K).graph = relOfMat (-1) from rel_ext (by simp [funext_iff, Unique.forall_iff])]; exact P.comap P.bot
  ⟨⟨⟨⟨{x | P x.graph}, mul⟩, one⟩, add, by simpa using add one neg⟩, fun h => by simpa using mul neg h⟩

theorem slowOn_ker {S : Set Site} (cS : S.Countable) {s c d : Op K} {Q : K.Sub Unit} (scalar : On ∅ s.graph) (hc : c ∈ ops (k.toClass ⊓ On S))
    (hd : d ∈ ops (k.toClass ⊓ On S)) (oQ : On S Q) (lc : c.range ≤ Q) (ld : d.range ≤ Q) (r : ‖d - c * s‖ = rk Q) (pos : 0 < rk Q) :
    SlowOn k S (d - c * s).ker := by
  have ob : On S (d - c * s).graph := (ops (On S)).sub_mem hd.2 (mul_mem hc.2 (On.mono scalar (by simp)))
  have oT : On S (d - c * s).ker := (On S).comap ob
  let ev := Polynomial.eval₂RingHom' (.id (Op K)) s fun a => (Op.tensor (Op.apart_iff.2 (On.indep (on_univ _) scalar (by simp)))).1
  refine ⟨cS, oT, by simpa [r], fun {ρ} big => ⟨ρ / (ρ - 1), fun g sp j => ?_⟩⟩
  obtain ⟨E, f, -, rE, deg, co, -, ker⟩ : ∃ (E : K.Sub Unit) (f : Polynomial (Op K)), On (reach g S j) E ∧ rk E = rk Q ^ j ∧ f.natDegree ≤ j ∧
      (∀ m, f.coeff m ∈ ops (k.toClass ⊓ On (reach g S j)) ∧ (f.coeff m).range ≤ E) ∧ On (reach g S j) (ev f).graph ∧ power g (d - c * s).ker j = (ev f).ker := by
    induction j with
    | zero => exact ⟨⊤, 1, by simp, by simp, by simp, fun m => ⟨by rw [Polynomial.coeff_one]; split <;> simp, le_top⟩,
        ev.map_one ▸ (ops (On _)).one_mem, by simpa using (Op.ker_eq_bot (x := 1).2 Function.injective_id).symm⟩
    | succ j ih =>
      obtain ⟨E, f, oE, rE, deg, co, o, ker⟩ := ih
      have dj := sp.disjoint j
      have e : ev (f * (C (g j • d) - C (g j • c) * .X)) = ev f * g j • (d - c * s) := by
        have : g j • s = s := Op.graph_inj.1 (by simpa using On.fixed scalar (by simp))
        rw [_root_.map_mul, _root_.map_sub, _root_.map_mul]; simp [ev, Polynomial.eval₂RingHom', smul_sub, smul_mul', this]
      have tens {x y : Op K} (a : On (reach g S j) x.graph) (b : On S y.graph) :=
        Op.tensor (x := x) (y := g j • y) (Op.apart_iff.2 (by simpa using On.indep a (On.image b (g j)) dj))
      rw [show reach g S (j + 1) = reach g S j ∪ g j '' S by rw [reach, Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm]; rfl]
      have step (m) {y : Op K} (h : y ∈ ops (k.toClass ⊓ On S)) (l : y.range ≤ Q) :
          f.coeff m * g j • y ∈ ops (k.toClass ⊓ On (reach g S j ∪ g j '' S)) ∧ (f.coeff m * g j • y).range ≤ E ⊓ perm (g j) Q :=
        ⟨mul_mem ⟨(co m).1.1, On.inl (co m).1.2⟩ ⟨Op.graph_smul (x := y) _ ▸ k.perm_mem _ h.1, Op.graph_smul (x := y) _ ▸ On.inr (On.image h.2 _)⟩,
          le_inf (Op.range_mul_le.trans (co m).2) ((tens (co m).1.2 h.2).1 ▸ Op.range_mul_le.trans (by simpa))⟩
      refine ⟨E ⊓ perm (g j) Q, f * (C (g j • d) - C (g j • c) * .X), by sites, by rw [Indep.rk_inf (by sites), rE, Emb.rk_eq, pow_succ],
        Polynomial.natDegree_mul_le_of_le deg (by compute_degree), fun m => ?_,
        e ▸ (ops (On _)).mul_mem (On.inl o) (show On _ _ from Op.graph_smul (x := d - c * s) _ ▸ On.inr (On.image ob _)), ?_⟩
      · rw [mul_sub, ← mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
        obtain _ | m := m
        · simpa only [Polynomial.coeff_mul_X_zero, sub_zero] using step 0 hd ld
        rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
        refine ⟨sub_mem (step _ hd ld).1 (step _ hc lc).1, ?_⟩
        rw [sub_eq_add_neg, ← mul_neg_one]
        exact Op.range_add_le.trans (sup_le (step _ hd ld).2 (Op.range_mul_le.trans (step _ hc lc).2))
      have le (x y : Op K) : y.ker ≤ (x * y).ker := fun _ => by simp +contextual
      refine eq_of_le_of_rk_le ?_ ?_
      · rw [e, power_succ, ker, ← Op.ker_smul]; exact sup_le ((tens o ob).1 ▸ le ..) (le ..)
      rw [e, power_succ, (On.indep (on_power oT g j) (On.image oT _) dj).rk_sup, ker, Op.rk_ker, (tens o ob).2, ← Op.ker_smul, Op.rk_ker, Op.rk_ker]
      simp
  have mem : (k.toClass ⊓ On (reach g S j)) ((Finset.range (j + 1)).inf fun m => (f.coeff m).ker) := Class.finsetInf _ fun m _ => Class.comap _ (co m).1
  have p := sub_pos.2 big
  rw [Op.rk_ker, sub_sub_cancel, r]
  refine ⟨_, mem.1, mem.2, ?_, ?_⟩
  · have := (Probe.Growth.excess_finsetInf_le_sum₇ (.range (j + 1)) ⊤ fun m => (f.coeff m).ker).trans
      (Finset.sum_le_sum (g := fun _ => rk E) fun m _ => by simpa [exc] using rk_mono (co m).2)
    refine le_trans (b := (j + 1) * rk Q ^ j) (by simpa [exc, rE] using this) (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have := one_add_mul_sub_le_pow (a := ρ) (by linarith) (j + 1)
    rw [div_mul_eq_mul_div, le_div_iff₀ p, ← pow_succ']; push_cast at this; linarith
  rw [excess_eq_zero₂.2, mul_zero]; · positivity
  intro v m
  rw [ker, Op.mem_ker, show ev f = _ from Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le deg) s, Op.sum_apply]
  refine Finset.sum_eq_zero fun i n => ?_
  have : Commute (f.coeff i) s := (Op.tensor (Op.apart_iff.2 (On.indep (on_univ _) scalar (by simp)))).1
  rw [RingHom.id_apply, (this.pow_right i).eq, Op.mul_apply, Op.mem_ker.1 (Finset.inf_le (f := fun m => (f.coeff m).ker) n m), _root_.map_zero]

structure Halves (k : SubField K) where
  u : K.Map Unit (Unit ⊕ Unit)
  Q : K.Sub Unit
  mem : k u.graph
  mem_Q : k Q
  ker : u.ker = ⊥
  range : u.range = Q.pow _
  pos : 0 < rk Q

theorem nonempty_halves (h : k.Rich) : Nonempty (Halves k) := by
  obtain ⟨Φ, p, m⟩ := h.packings (Unit ⊕ Unit)
  refine ⟨.ofGraph Φ.relSymm (top_unique fun v _ => ?_) (bot_unique fun v h => ?_), packBase Φ, by simpa using k.relSymm m, k.packBase m,
    bot_unique fun v h => ?_, ?_, by rw [p.rk_base]; simp⟩
  · rw [mem_map_fst]; exact (p.packs.target v).imp fun _ => rel_relSymm.2
  · have : Φ.Rel v 0 := by simpa [← relImage_bot] using h
    exact funext fun i => congrFun (p.injective.le (x := Sum.elim v 0) ⟨this, by simp⟩) (.inl i)
  · have : Φ.Rel 0 v := by simpa [← Lin.Map.rel_graph] using h
    exact funext fun i => congrFun (p.functional.le (x := Sum.elim 0 v) ⟨this, by simp⟩) (.inr i)
  · ext v; exact Iff.trans (b := ∃ x, Φ.Rel v x) (by simp [← Lin.Map.rel_graph]) (p.packs.source v)

namespace Halves
variable (h : Halves k) {s : K.Map Unit Unit}

theorem image_preimage (X) : h.u.image (h.u.preimage X) = X ⊓ h.Q.pow _ := by rw [← h.range]; ext; simp; grind

theorem slow (o : On ∅ s.graph) : Slow k (h.u.preimage s.graph) := by
  choose op g using fun f : K.Map Unit Unit => (Op.exists_graph (Γ := f.graph)).2 (by simp)
  have app (f) (v : Unit → K.M) : op f (v ()) = f v () := Op.rel_graph.1 (by simp [g])
  obtain ⟨S, c, u⟩ := exists_on h.u.graph
  have oQ : On S h.Q := by
    have : On S h.u.range := Class.HasMap.image (P := On S) u (On S).top
    convert (On S).comap (f := .pull fun _ : Unit ⊕ Unit => ()) this; rw [h.range]; ext; simp
  have mem (f : Mat _ Unit) : op ((Lin.Map.ofMat f).comp h.u) ∈ ops (k.toClass ⊓ On S) :=
    show (k.toClass ⊓ On S) _ from g _ ▸ (Class.HasMap.ofMat f).comp ⟨h.mem, u⟩
  have le (f : Mat _ Unit) : (op ((Lin.Map.ofMat f).comp h.u)).range ≤ h.Q := fun v m => by
    obtain ⟨a, e⟩ := Op.mem_range.1 m
    have : f.app (h.u fun _ => a) = v := funext fun _ => (app ((Lin.Map.ofMat f).comp h.u) fun _ => a).symm.trans e
    simpa [this] using pow_le_comap h.Q f (h.range.le (x := h.u fun _ => a) (by simp))
  have e : (op ((Lin.Map.ofMat .snd).comp h.u) - op ((Lin.Map.ofMat .fst).comp h.u) * op s).ker = h.u.preimage s.graph := by
    rw [(Op.tensor (y := op s) (Op.apart_iff.2 (On.indep (on_univ _) (g s ▸ o) (by simp)))).1]
    ext v; simp only [Op.mem_ker, Op.sub_apply, Op.mul_apply, app, sub_eq_zero]; simp [Lin.Map.mem_graph, funext_iff, Unique.forall_iff, eq_comm]
  refine ⟨S, e ▸ slowOn_ker c (g s ▸ o) (mem _) (mem _) oQ (le _) (le _) ?_ h.pos⟩
  have r (X) : rk (h.u.image X) = rk X := by simpa [h.ker] using h.u.rk_exact X
  have a := r (h.u.preimage s.graph); have b := r (h.u.preimage ⊤)
  rw [h.image_preimage, rk_inf_pow (by sites)] at a b
  rw [← e] at a; simp at a b; linarith

theorem mem_slowField [Complete K] (h : Halves k) (o : On ∅ s.graph) : slowField k s.graph := by
  have m := Class.HasMap.image (P := (slowField k).toClass) (le_slowField h.mem) (h.slow o).mem
  exact mem_of_inf_pow (h.image_preimage _ ▸ m) (by sites) h.pos

variable [ValuedField K] [IsConst k]

theorem shifts : Shifts k (h.u.preimage (scalarRel 1)) := by
  have act {X} (x : k X) : h.u.act (lat X) = lat (h.u.image X) := by
    have m := k.inf h.mem (k.comap (f := .fst) x)
    have a := IsConst.lat_map .fst m; have b := IsConst.lat_map .snd m
    rw [map_inf_comap, show h.u.graph.map .fst = ⊤ by simp, top_inf_eq] at a
    rw [show h.u.image X = (h.u.graph ⊓ X.comap .fst).map .snd by ext; rw [mem_map_snd]; simp [Lin.Sub.Rel, Lin.Map.mem_graph, and_comm], b]
    have l (v) (m : v ∈ lat (h.u.graph ⊓ X.comap .fst)) : v ∈ (sub.onMap h.u).graph := by simpa using lat_le_sub_iff.2 inf_le_left m
    ext; simp only [a, mem_act, Lin.Sub.mem_map, Lin.Map.mem_graph] at l ⊢; simp; grind
  have e : lat ((⊤ : K.Sub Unit).prod ⊥) ⊔ sub (scalarRel 1) = ball 1 ⊔ sub (scalarRel 1 : K.Sub (Unit ⊕ Unit)) := by
    have b (y) : y ∈ (ball 1 : K.Mod Unit) ↔ ∃ x ∈ (ball 0 : K.Mod Unit), (sub (scalarRel 1)).Rel x y := by
      rw [← mem_relImage, ← twist_eq_relImage]; simp
    rw [lat_prod, lat_top, lat_bot, ← ball_prod]
    refine le_antisymm (sup_le (fun v m => ?_) le_sup_right) (sup_le (fun v m => ?_) le_sup_right) <;>
      obtain ⟨x, y, rfl⟩ : ∃ x y, v = Sum.elim x y := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
    · obtain ⟨a, rfl⟩ : x ∈ ball 0 ∧ y = 0 := by simpa using m
      have r := (rel_scalarRel (K := K) (t := 1) (x := x)).2 rfl
      exact Lin.Sub.mem_sup.2 ⟨Sum.elim 0 (-_), Lin.Sub.mem_prod.2 ⟨zero_mem (ball 1), neg_mem ((b _).2 ⟨x, a, r⟩)⟩, _, r, by ext (_ | _) <;> simp⟩
    obtain ⟨a, c⟩ := Lin.Sub.mem_prod.1 m
    obtain ⟨z, c, r⟩ := (b y).1 c
    exact Lin.Sub.mem_sup.2 ⟨Sum.elim (x - z) 0, Lin.Sub.mem_prod.2 ⟨sub_mem (ball_le_ball zero_le_one a) c, zero_mem ⊥⟩, _, r, by ext (_ | _) <;> simp⟩
  have m : k (h.u.preimage ((⊤ : K.Sub Unit).prod ⊥)) := Class.HasMap.preimage (P := k.toClass) h.mem (k.prod k.top k.bot)
  have inj (M) : h.u.submodulePreimage (h.u.act M) = M := by simp [preact_act, h.ker]
  refine ⟨_, m, Function.LeftInverse.injective inj ?_⟩
  have o := on_scalarRel (K := K) (ι := Unit) ∅ 1
  have := congr(lat h.Q • $e)
  rw [smul_sup_eq, smul_sup_eq, lat_smul_lat, smul_sub_eq, smul_ball_eq, span_lat] at this
  rw [act_sup, act_sup, act m, act_sub, h.image_preimage, h.image_preimage, this, act_ball, ← lat_top, act k.top]
  simp [show h.u.image ⊤ = _ from h.range]

end Halves
end SteinbergForms.Absolute.Flat
