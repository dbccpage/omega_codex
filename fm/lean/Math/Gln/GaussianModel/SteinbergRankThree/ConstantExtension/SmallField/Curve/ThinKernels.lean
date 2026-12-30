import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Curve.SlopePreserving
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Curve.UltrapowerRealisation

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms.Slopes Lin.Sub Filter Topology
open RankTwoForms (finitary)

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) {x ε Λ : ℝ} {Y : L.Sub Unit} {R : Set Site}

omit [Integers.Large L] in
theorem cost_penalisedCorank_lt_iff {P : Pad L} {k : SubField L} (l : 0 ≤ Λ) :
    P.cost k Λ Y < x ↔ ∃ S, k S ∧ exc ⊤ S + Λ * P.κ * exc S (Y ⊔ P.A) < x * (P.κ * P.r) := by
  rw [Pad.cost, div_lt_iff₀ (mul_pos P.κ_pos P.r_pos), RankTwoForms.Slopes.pow_unit]
  refine ⟨fun h => ?_, fun ⟨S, s, h⟩ => (rawHull_le (mul_nonneg l P.κ_pos.le) s).trans_lt h⟩
  contrapose! h
  exact le_rawHull h

theorem exists_bdl_dist_lt₂ (y : N.field Y) (e : 0 < ε) : ∃ X, N.field X ∧ Bdl X ∧ dist Y X < ε := by
  obtain ⟨L', _, C, -⟩ := exists_realisation_rich_constants N
  have := C.ext.neBot_copies C.keeps C.swaps
  obtain ⟨X, expr, near⟩ := Metric.mem_closure_iff.1 (C.alg y) ε e
  obtain ⟨c, m, d, d', fix⟩ := (Eventually.and (C.alg_le_above (C.curve.alg_of_expr expr)) <| (C.ext.eventually_dom X).and <|
    (C.ext.eventually_dom (C.ext Y)).and (C.ext.eventually_fix Y)).exists
  exact ⟨c X, m, (c.ht_le d (C.curve.isBundle_of_expr expr)).1, by rwa [← fix, c.emb.dist_eq d' d]⟩

theorem exists_thin (x0 : 0 < x) (e : 0 < ε) (l : 0 < Λ) (r : R.Countable) {I : Type} [Finite I] {M : I → L.Sub Unit}
    (m : ∀ i, N.field (M i)) (b : ∀ i, Bdl (M i)) (o : ∀ i, On R (M i)) :
    ∃ P : Pad L, N.field P.A ∧ finitary P.A ∧ On Rᶜ P.A ∧ Steady x ε P ∧ ∀ i, P.cost (constants L) Λ (M i) < x - h0 ⊥ (M i) x + ε := by
  obtain ⟨L', _, C, -⟩ := exists_realisation_rich_constants N
  have := pads_neBot C.curve.square x0
  obtain ⟨P, a, off, s, up⟩ := ((pads_alg C.curve.square x).and <| (pads_off _ x r).and <| (pads_steady _ x0 e).and <|
    eventually_all.2 fun i => cost_eventually_penalisedCorank_le_sub_h0 C.curve.square (k := constOf C.curve) le_rfl x0 (C.alg (m i)) l (half_pos e)).exists
  have more i : h0 ⊥ (M i) x ≤ h0 ⊥ (C.ext (M i)) x := (HasFewerSections.of_emb C.ext.toEmb (fun _ b => ⟨C.ext.bdl_iff.2 b, C.ext.ht_eq b⟩) (b i)).sub x
  choose S const lt using fun i => (cost_penalisedCorank_lt_iff (x := x - h0 ⊥ (M i) x + ε) l.le).1 ((up i).trans_lt (by linarith [more i]))
  obtain ⟨c, stable, (mem : N.field (c P.A)), d, all⟩ := ((frequently_hasFewerSections C.keeps C.swaps).and_eventually <| Eventually.and (C.alg_le_above a) <|
    (C.ext.eventually_dom P.A).and <| eventually_all.2 fun i => (C.ext.eventually_dom (S i)).and <|
      (C.ext.eventually_dom (C.ext (M i))).and (C.ext.eventually_fix (M i))).exists
  obtain ⟨t, -, new⟩ := Site.exists_new Unit r
  obtain ⟨T, n, away, p, on⟩ := RankTwoForms.exists_merge (fun _ : Unit => c P.A) r (new ())
  have st := (stable _ d s.bdl).trans (.turn p n (stable _ d s.bdl).bdl)
  let τ : PartialFieldEmb ⟨c.dom, c.closed, fun g _ => c.dom_perm g⟩ L := ⟨c.emb, fun g _ => c.map_perm g⟩
  have off : On Rᶜ (turn T (c P.A)) := Class.turn _ away (τ.on d off)
  refine ⟨st.pad, N.act.turn_mem n mem, ⟨{t ()}, Set.finite_singleton _, On.mono (On.inter (on ()) off) fun _ h => h.1.resolve_right h.2⟩, off, st.steady s,
    fun i => ?_⟩
  obtain ⟨dS, dM, fix⟩ := all i
  refine (cost_penalisedCorank_lt_iff l.le).2 ⟨turn T (c (S i)), Class.turn _ n (c.neutral dS (C.curve.C.neutral (const i))), ?_⟩
  have := lt i
  rw [← c.emb.exc_apply_apply c.dom.top dS, ← c.emb.exc_apply_apply dS (c.dom.sup dM d), c.emb.map_sup dM d, fix, PHom.map_top, ← (Maass.turnEmb p).excess_hom_eq ⊤,
    ← (Maass.turnEmb p).excess_hom_eq (c _), (Maass.turnEmb p).map_top, Hom.map_sup, turnEmb_of_indep p (On.indep_compl (o i) away), Maass.turnEmb_apply,
    Maass.turnEmb_apply] at this
  exact st.pad_r ▸ this

def Serves (F : SubField L) (x ε : ℝ) (s : Finset (L.Sub Unit)) : Prop :=
  ∃ (P V : Pad L) (D : ℝ), F P.A ∧ F V.A ∧ Steady x ε P ∧ 0 < D ∧ IsEven ⊤ V.A D ε ε ∧
    ∀ X ∈ s, ∀ Y, ε ≤ 1 - rk Y → dist Y X ≤ ε * ε / 12 → Flat (constants L) (sys ⊤ Y * sys ⊤ P.A * sys ⊤ V.A) (P.κ * D) ε

theorem eventually_serves (x0 : 0 < x) (e : 0 < ε) {s : Finset (L.Sub Unit)} (h : ∀ X ∈ s, N.field X) :
    ∀ᶠ 𝔽 : SmallField N in atTop, Serves 𝔽.field x ε s := by
  choose M m b near using fun X : s => exists_bdl_dist_lt₂ N (ε := ε * ε / 12) (h X X.2) (by positivity)
  obtain ⟨D, D0, big⟩ := ((eventually_gt_atTop 0).and <| eventually_all.2 fun i =>
    (tendsto_id.atTop_mul_const (half_pos (mul_pos e e))).eventually_ge_atTop (ht (M i) + 2 * x + 3)).exists
  obtain ⟨δ, δ0, δx, even⟩ := exists_small ((small (ε := x) id).and (eventually_even (L := L) D0 e))
  obtain ⟨R, r, o⟩ := Site.exists_large (eventually_all.2 fun i => eventually_on (M i))
  obtain ⟨V, v, ⟨S, fin, on⟩, off, steady, -⟩ := exists_thin N D0 δ0 one_pos r m b o
  have both i : On (R ∪ S) (M i ⊔ V.A) := Class.sup _ (On.inl (o i)) (On.inr on)
  obtain ⟨P, p, ⟨S', fin', on'⟩, off', steady', up⟩ := exists_thin N x0 (lt_min e V.r_pos) (mul_pos two_pos D0) (r.union fin.countable)
    (fun i => Class.sup _ (m i) v) (fun i => Bdl.sup (b i) steady.bdl) both
  filter_upwards [SmallField.eventually_mem p fin' on', SmallField.eventually_mem v fin on] with 𝔽 p v
  refine ⟨P, V, D, p, v, steady'.mono (by simp), D0, even V steady, fun X mem Y l d => ?_⟩
  let i : s := ⟨X, mem⟩
  obtain ⟨g, fix, y⟩ := Maass.exists_perm_off (A := (S ∪ S') \ R) ((fin.union fin').countable.mono Set.sdiff_subset) (On.mono (o i) fun _ a b => b.2 a) Y
  have eq : sys ⊤ (perm g Y) = sys ⊤ Y := by simpa using sys_perm g ⊤ Y
  refine eq ▸ flat_of_steady (fun _ => id) x0 D0 (b i) (by rw [Emb.rk_eq]; linarith) ?_ ((big i).trans (by rw [Emb.rk_eq, id]; gcongr))
    (steady.mono (by simpa)) (On.indep_compl (o i) off) (On.indep_compl y (On.mono (On.inter on off) (by grind))) (steady'.mono (by simp))
    (On.indep_compl (both i) off') (On.indep_compl (Class.sup _ (On.inl y) (On.inr on)) (On.mono (On.inter on' off') (by grind)))
    ((up i).le.trans (by simp))
  rw [← fix, Emb.dist_eq, Emb.rk_eq]
  linear_combination dist_triangle Y X (M i) + d + (near i).le + ε / 6 * l

end SteinbergRankThree.Constants.Small
