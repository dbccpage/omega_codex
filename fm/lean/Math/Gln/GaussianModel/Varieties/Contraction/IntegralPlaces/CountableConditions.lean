import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.GoodFamily

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Integral
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Laurent Filter Setting Ground Topology GaussianCohomology MulOpposite TopologicalSpace Maass.Reduction.ValuationRanks.Valuations
open Pascal (Lossless Alike line Mark)
variable [Ground] {D : ℕ} {I : Type} {f : Filter I} {v : I → L.Place} {ε : ℝ}

scoped instance : Countable Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x)

open Galois Integers Pascal in
theorem lossless_closure (h : Lossless f (fun i => val (v i)) Θ.field.toClass) : Lossless f (fun i => val (v i)) Kbar.toClass := by
  refine fun ι _ X Y x y => (tendsto_iff_ultrafilter ..).2 fun 𝒰 le => ?_
  obtain ⟨σ, lim⟩ := h.exists_limit le
  obtain ⟨_, _, _, ⟨i⟩⟩ := Moduli.Tripod.exists_complete (Maass.FieldUltraproduct 𝒰 (Fib <| v ·))
  obtain ⟨Ω, _, _, j, τ, e⟩ := ((Theory.out L).facts galExt (rich Θ.constants_le)).extend ((i.toPartialFieldEmb ⊤).comp σ fun _ _ _ _ => trivial)
  obtain ⟨g, k⟩ := galExt.action.conjugate τ.toSitedFieldEmbedding.toPoint (((j.comp i).toPoint.comp (.ulim 𝒰 (point <| v ·))).after Kbar.incl)
    fun _ _ X m => ((e (galExt.fixed_action.le m)).trans (congrArg (j <| i ·) (lim _))).symm
  obtain ⟨X, rfl⟩ := Kbar.exists_incl x; obtain ⟨Y, rfl⟩ := Kbar.exists_incl y
  convert Maass.tendsto_dist_ultralimit 𝒰 (fun i => val (v i) (Kbar.incl X)) fun i => val (v i) (Kbar.incl Y) using 2
  exact .symm (((j.comp i).dist_eq ..).symm.trans ((congrArg₂ dist (k X) (k Y)).trans (by simp [-PartialFieldEmb.toFEmb_apply])))

abbrev formulas := Pascal.formulas (Integers.constants L) (Pascal.lines matrices)

open Galois Integers Pascal in
theorem exists_filter_genericOnShallowValues (h : Lossless f (fun i => val (v i)) Integral.formulas) : ∃ g, g.IsCountablyGenerated ∧ f ≤ g ∧
    ∀ u : ℕ → I, Tendsto u atTop g → Lossless atTop (fun t => val (v (u t))) Θ.field.toClass → GenericOnShallowValues atTop (v <| u ·) := by
  choose M model using fun c : (Σ n, Fin n → Option Qbar × ℚ) × ℕ × ℕ => exists_isModel (Real.log c.2.1) (fun j => (c.1.2 j).map id Rat.cast) (Nat.one_div_pos_of_nat (n := c.2.2))
  refine ⟨_, inferInstance, le_iInf fun c => le_principal_iff.2 ((model c).alike_point (point <| v ·) h), fun u lim k => ⟨lossless_closure k, fun b J _ m ε p => ?_⟩⟩
  obtain ⟨⟨n, ⟨e⟩⟩, k, small⟩ := And.intro (Finite.exists_equiv_fin J) (exists_nat_one_div_lt (half_pos p))
  choose q near using fun j => exists_rat_near (m j).2 (half_pos p)
  let c : (Σ n, Fin n → Option Qbar × ℚ) × ℕ × ℕ := (⟨n, fun i => ((m (e.symm i)).1, q (e.symm i))⟩, b, k)
  have d (j) : dist (line matrices (Real.log b) ((c.1.2 (e j)).map id Rat.cast)) (line matrices (Real.log b) (m j)) ≤ ε / 2 := by
    simp only [c, e.symm_apply_apply]; rw [dist_comm]; exact (dist_step ..).trans (near j).le
  exact ⟨(M c <| e ·), fun _ => field_le ((model c).1 _), (((model c).alike_self.comp e).trans (.of_dist d)).mono (by linarith),
    (tendsto_principal.1 (tendsto_iInf.1 lim c)).mono fun t a => ((Alike.comp a e).trans (.of_dist fun j => ((val _).dist_le ..).trans (d j))).mono (by linarith)⟩

theorem isSeparable_tame {s : Set F} (c : s.Countable) : IsSeparable (tame s : Set F) := by
  have := c.to_subtype
  have (x : F) : IsSeparable (.range (actOp · x)) := by
    have k : Continuous fun z => act z (graphIn x) := (continuous_prod_of_continuous_lipschitzWith (fun p : {X : L.Sub _ // Kbar X} × ℝ => flow p.2 p.1.1) 1
      (fun X => (flow_spec X.2).2.1) fun t => .mk_one fun X Y => ((flow t).dist_eq X.2 Y.2).le).comp
        (((galExt.continuous (graphIn_mem x)).comp continuous_snd.inv).subtype_mk (fun _ => galExt.mem _ (graphIn_mem x)) |>.prodMk (continuous_toAdd.comp continuous_fst))
    have k : Continuous (actOp · x) := continuous_iff_continuous_dist.2 (((continuous_iff_continuous_dist.1 k).div_const 2).congr fun _ => by
      simp only [← graphIn_actOp]; simp only [← graph_toOps, dist_graph, ← map_sub, Neumann.norm_map, dist_eq_norm]; simp)
    have : SigmaCompactSpace (Multiplicative ℝ) := inferInstanceAs (SigmaCompactSpace ℝ)
    obtain ⟨K, c, e⟩ := isSigmaCompact_range k
    exact e ▸ .iUnion fun n => (c n).isSeparable
  obtain ⟨C, c, l⟩ := IsSeparable.iUnion fun x : s => this x
  have := c.to_subtype
  refine ⟨Algebra.adjoin Qbar C, Cardinal.mk_le_aleph0_iff.1 ((Algebra.cardinalMk_adjoin_le ..).trans (by simp)), Algebra.adjoin_le (S := (Algebra.adjoin Qbar C).topologicalClosure) ?_⟩
  exact Set.iUnion_subset fun z => Set.image_subset_iff.2 fun x m => closure_mono Algebra.subset_adjoin (l (Set.mem_iUnion.2 ⟨⟨x, m⟩, z, rfl⟩))

open Lin.Sub in
theorem rk_sub_le {Ω : Lin} [Ranked Ω] (x : Spec L Ω) {a b : L.Map Unit Unit} (e : x a.graph = x b.graph) : rk ((x (a - b).graph).map .snd) ≤ 3 * pol x b := by
  let g : GaussianFoundations.Mat (Unit ⊕ Unit ⊕ Unit) (Unit ⊕ Unit) := .prod 1 (.fst - .snd)
  have l : (x (a.pair b).graph).map g ≤ x (a - b).graph := map_le_iff.2 (x.le_comap fun u => by simp +contextual [g, Lin.Map.mem_graph, funext_iff])
  have mem : ((x (a.pair b).graph).map g).map .snd ≤ poles x b.graph := by
    refine map_le_iff.2 (map_le_iff.2 fun u m => ?_)
    obtain ⟨p, q⟩ := rel_pair (x := x) (a := a) (b := b) (u := (u <| .inl ·)) (w := (u <| .inr <| .inl ·)) (z := (u <| .inr <| .inr ·)) (by unfold Lin.Sub.Rel; convert m; ext (_ | _ | _) <;> rfl)
    have := (e ▸ p).sub q; rw [sub_self] at this; simpa [g] using! this
  have h := pol_pair x a b; have k := rk_map_le .fst ((x (a.pair b).graph).map g); have n := dist_map_le .snd ((x (a.pair b).graph).map g) (x (a - b).graph)
  rw [pol_eq, show pol x a = pol x b by simp only [pol, poles, e]] at h; rw [map_map_eq _ _ _ .fst (by simp [g])] at k
  rw [dist_of_le l, dist_of_le (Lin.Sub.map_mono _ l), x.rk_eq, Lin.Map.rk_graph] at n
  linarith [show _ ≤ pol x b from rk_mono mem]

theorem eventually_near {v z} (fix : Fixes z v) {x : F} (h : toOps (actOp z x - x) ∈ typical v) (small : pol (val v) (toMap (toOps x)) ≤ ε) (pos : 0 < ε) :
    ∀ᶠ t in 𝓝[>] 0, ∀ ρ : Root D v, z = 1 ∨ tail (im (asMap ρ.π.1)) v t < 1 → ∃ y u : (integralOperators₂ v)ᵐᵒᵖ, ‖up y - toOps x‖ ≤ 15 * ε ∧ ‖up (y + u * op ρ.π) - toOps (actOp z x)‖ ≤ 15 * ε := by
  have e : val v (toMap (toOps (actOp z x))).graph = val v (toMap (toOps x)).graph := by simpa using fix (graphIn_mem x)
  obtain ⟨⟨y, a⟩, y', b⟩ := And.intro (exists_near (v := v) (toOps x) pos) (exists_near (v := v) (toOps (actOp z x)) pos)
  rw [pol, poles, e, ← poles, ← pol] at b
  have d := (abs_le.1 (abs_tailOf_sub_le .snd (toMap (up (y' - y))).graph (toMap (toOps (actOp z x - x))).graph v 0)).1
  grw [h.2.out, dist_graph, tailOf_eq _ (X := (toMap (up (y' - y))).graph) (y' - y).unop.2.bdl, map_sub toOps, show up (y' - y) - _ = _ from sub_sub_sub_comm (up y') (up y) .., Neumann.sub_le (_ - _)] at d
  have r := rk_sub_le _ e
  rw [value, show ∀ a b, toMap (a - b) = toMap a - toMap b from fun a b => map_sub asOp.symm (unop a) (unop b), show ∀ y : (integralOperators₂ v)ᵐᵒᵖ, toMap (up y) = asMap y.unop.1 from fun _ => rfl, ← im] at d
  obtain ⟨c, c0, l⟩ := exists_lt_tail (F := im (asMap (y' - y).unop.1)) (v := v) (a := 0) (t := 1 - 12 * ε) (by linarith only [a, b, small, pos, r, d])
  obtain ⟨w, n, deep⟩ := exists_deep (y' - y).unop c0.le pos
  filter_upwards [Ioo_mem_nhdsGT c0] with t m ρ k
  obtain rfl | k := k
  · exact ⟨y, 0, by rw [actOp_one, zero_mul, add_zero, and_self]; linarith only [a, small, pos]⟩
  obtain ⟨u, e⟩ := ρ.dvd m.1.le k (deep.tail m.1.le m.2)
  refine ⟨y, op u, by linarith only [a, small, pos], ?_⟩
  grw [← op_mul, ← e, op_mul, op_unop, op_sub, op_one, mul_one_sub, ← add_sub_assoc, add_sub_cancel, map_sub, sub_right_comm, Neumann.sub_le (_ - _), map_mul, Neumann.mul_le_right]
  linarith only [b, small, l, show ‖up (op w)‖ ≤ _ from n]

variable (D) (A : Type) [CommRing A] [IsLocalization.Away (D : ℤ) A] [Algebra A Qbar] [Transfer.Rational A] (s : Set F) (f v) (z : I → Z)

structure GoodPlaceFilter : Prop where
  lossless : Lossless f (fun i => val (v i)) formulas
  countable : ∃ g, g.IsCountablyGenerated ∧ f ≤ g ∧ Lossless g (fun i => val (v i)) Θ.field.toClass
  fixes : ∀ᶠ i in f, Fixes (z i) (v i) ∧ IsTame (v i) (needed D A (tame s))
  root (u : Finset Qbar) : ∀ η > 0, ∀ᶠ i in f, ∃ q : ℕ+, modulus (z i) = q ∧
    ∀ t > 0, ∃ ρ : Root D (v i), (z i = 1 ∨ tail (im (asMap ρ.π.1)) (v i) t < 1) ∧ ∀ a ∈ u, a ∈ away D → ρ.Congruent q η a (gal (z i) a)

variable {D A s f v z}

theorem GoodPlaceFilter.exists_family (h : GoodPlaceFilter D f v A s z) (c : s.Countable) {U : ℕ → I → Prop} (large : ∀ t, ∃ᶠ i in f, U t i) :
    ∃ u : ℕ → I, (∀ t, U t (u t)) ∧ Nonempty (Family D A s (v <| u ·) (z <| u ·)) := by
  classical
  obtain ⟨⟨g, _, le, calm⟩, g', _, le', loss⟩ := And.intro (exists_filter_genericOnShallowValues h.lossless) h.countable
  have := (isSeparable_tame c).separableSpace
  obtain ⟨⟨B, basis⟩, ⟨x, dense⟩, a, onto⟩ := And.intro (g ⊓ g').exists_antitone_basis (And.intro (exists_dense_seq (tame s : Set F)) (exists_surjective_nat Qbar))
  have pos (t : ℕ) := Nat.one_div_pos_of_nat (α := ℝ) (n := t)
  choose u mem far fix pol q mod root using fun t => ((large t).and_eventually (Eventually.and (le_inf le le' (basis.mem t)) (h.fixes.and
    (((Finset.range t).eventually_all.2 fun j _ => (tendsto_pol h.lossless.closure (x j)).eventually_le_const (pos t)).and (h.root ((Finset.range t).image a) _ (pos t)))))).exists
  choose δ δ0 near using fun t => (((Finset.range t).eventually_all.2 fun j m => eventually_near (D := D) (fix t).1
    ((fix t).2.1 (.inl ⟨_, sub_mem (mapsTo_tame s _ (x j).2) (x j).2, rfl⟩)) (pol t j m) (pos t)) |> eventually_mem_nhdsWithin.and).exists
  choose ρ thin cong using fun t => root t _ (δ0 t)
  obtain ⟨l, l'⟩ := tendsto_inf.1 (basis.tendsto far)
  have late (j) {η : ℝ} (p : 0 < η) := (eventually_gt_atTop j).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p)
  refine ⟨u, mem, q, mod, ρ, calm u l fun _ _ _ _ a b => (loss a b).comp l', (fix · |>.2), onto.forall.2 fun j m η p => (late j p).mono fun t k => ?_, fun y m ε p => ?_⟩
  · obtain ⟨O, a, b, p, g, h, h₁, h₂, h₃, h₄, h₅, l⟩ := cong t _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 k.1)) m
    exact ⟨O, a, b, p, g, h, h₁, h₂, h₃, h₄, h₅, l.mono fun _ l => by grw [l, k.2]⟩
  obtain ⟨j, d⟩ := dense.exists_dist_lt ⟨y, m⟩ (half_pos p)
  rw [Subtype.dist_eq, dist_eq_norm'] at d
  filter_upwards [late j (η := ε / 30) (by positivity)] with t k
  obtain ⟨w, w', a, b⟩ := near t j (Finset.mem_range.2 k.1) _ (thin t)
  refine ⟨w, w', (Neumann.triangle _ _ _).trans ((add_le_add a le_rfl).trans ?_), (Neumann.triangle _ _ _).trans ((add_le_add b le_rfl).trans ?_)⟩ <;>
    simp only [← map_sub, Neumann.norm_map] <;> linarith only [d, k.2]

end GaussianVarieties.Integral
