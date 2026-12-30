import Gln.GaussianModel.Varieties.Descent.SpinStates.NearlyBalanced
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology
open RamanujanBound (copyAlong IsHard)
open Marked (pair)
variable {F U R J : Type} [OpField F] [OpField U] [OpField R] {S : Blocks}

private abbrev extend {F : Type} [One F] (w : Option J → F) (j : Option (Option J)) : F := j.elim (w none) (·.elim 1 (w <| some ·))

private theorem map_extend {F U : Type} [Ring F] [Ring U] (φ : F →+* U) (w : Option J → F) : (φ <| extend w ·) = extend (φ <| w ·) := by ext (_ | _ | _) <;> simp

private theorem exists_scaled [Countable J] (φ : F →ₒ U) (f : Option (Option J) → F) {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1) :
    ∃ m : Option J → Submodule U U, (∀ j, IsRat φ (m j)) ∧ rdim U (m none) ≤ r ∧ HasType m fun s w => pair s.insertNone (extend w) (φ <| f ·) * r := by
  obtain ⟨q, -, rfl⟩ := exists_idempotent (R := F) a b
  obtain ⟨g, -, d⟩ := Apart.exists_copy ((Nominal.lies f).apart (lying F _).one_mem disjoint_compl_right).symm q
  obtain ⟨T, c, l⟩ := exists_lies (f, g • q)
  obtain ⟨e, r⟩ := Angles.Exact.exists_onto_compl c
  let m := marksOf (φ <| f ·)
  let Q := U ∙ φ (g • q)
  have dim : rdim U Q = ‖q‖ := by simp [Q]
  have lQ : Lies T Q := lies_span (φ.lies_iff.2 (lies_prod.1 l).2)
  have lf j := lies_pre lies_bot (φ.lies_iff.2 ((lies_prod.1 l).1.apply j))
  have rat j : IsRat φ (m j) := .inf (.pre _ .bot) (.pre _ .bot)
  have lm j : Lies T (m j) := lies_inf (lf _) (lf _)
  refine ⟨fun j => m (some none) ⊓ m (some j) ⊓ Q, fun j => ((rat _).inf (rat _)).inf ⟨F ∙ g • q, inferInstance, along_span⟩, (dim_mono inf_le_right).trans dim.le,
    hasType_of (fun _ _ k => ⟨⟨k.1.1, k.1.1⟩, k.2⟩) e (by rw [r, compl_compl]; exact lies_pi.2 fun _ => lies_inf (lies_inf (lm _) (lm _)) lQ) fun s w => ?_⟩
  have o (x : U) : Lies Tᶜ (copyAlong e x) := r ▸ RamanujanBound.lies_copyAlong ..
  rw [show pair s.insertNone (extend w) _ = _ from (Marked.solve_copy _ e ..).symm.trans
    ((hasType_marksOf (φ <| f ·)).eq ((lies_pi.2 lm).apart (lies_pi.2 fun _ => o _) disjoint_compl_right)), ← dim, ← rdim_inf_eq_mul_of_indep]
  · refine congrArg (fun X : Submodule U U => rdim U X) (Submodule.ext fun x => ?_)
    have k {X : Submodule U U} [Module.Finite U X] (l : Lies T X) y := keeps_apart (l.apart (o y) disjoint_compl_right) x
    rw [map_extend]
    refine ⟨fun h => ⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.1⟩, h.1.2⟩, (Submodule.mem_iInf _).2 ?_⟩, h.1.1.2⟩, fun h => ?_⟩
    · rintro ⟨_ | j, m⟩; exacts [mem_pre.2 ((mul_one x).symm ▸ h.1.1.1.1), ((Submodule.mem_iInf _).1 h.2 ⟨j, by simpa using m⟩).1.2]
    have t : x ∈ m (some none) := mul_one x ▸ (Submodule.mem_iInf _).1 h.1.2 ⟨none, by simp⟩
    exact ⟨⟨⟨⟨t, t⟩, h.2⟩, h.1.1.2⟩, (Submodule.mem_iInf _).2 fun j => ⟨⟨k (lm _) _ t, (Submodule.mem_iInf _).1 h.1.2 ⟨j.1, by simp⟩⟩, k lQ _ h.2⟩⟩
  obtain ⟨D, -, a, b⟩ := d.exists_countable
  have lf j := lies_pre lies_bot (φ.lies_iff.2 ((b.apply j).mono (Set.subset_union_left (t := Tᶜ))))
  have o' x := (o x).mono (Set.subset_union_right (s := D))
  exact (lies_inf (lies_inf (lies_inf (lf _) (lf _)) (lies_pre lies_bot (o' _))) (lies_iInf fun _ => lies_pre (lies_inf (lf _) (lf _)) (o' _))).apart
    ((lies_span (φ.lies_iff.2 a)).inter lQ) (by grind only [= Set.disjoint_left, = Set.mem_compl_iff, = Set.mem_union, = Set.mem_inter_iff])

theorem rdim_img_unit (X : Submodule U U) (θ : Uˣ) : rdim U (img X θ) = rdim U X := Marked.realDim_map_eq₂ (by simp)

def Small (φ : F →ₒ U) (r : ℝ) (m : Option J → Submodule U U) : Prop := rdim U (m none) ≤ r ∧ ∃ θ : Uˣ, ∀ j, IsRat φ (img (m j) θ)

variable [Algebra Qbar F] [Algebra Qbar R] [IsHard (lin F)] [Nonempty S.ι] (γ : Germs F R) [γ.HasSections] {a₀ : ℕ} (div : S.Divides a₀) {r : ℝ} (pos : 0 < r)

private theorem exists_model [Countable J] {γ : Germs F R} {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] {x : ∀ i, Marked R R J (V i)} {w}
    (h : γ.IsRational w x) (_ : ∀ i, FinDim R (x i).top) : ∃ (c : ℝ) (f : _), 0 < c ∧ ∀ s, ∀ ε > 0, ∀ᶠ i in γ.filter, ∀ v, |rdim R ((x i).solve s v) / w i - c * pair s v (γ.stage f i)| ≤ ε := by
  simpa only [Germs.IsModel, Germs.isNear_iff] using h.eventually_isModel.exists

include div pos

set_option maxHeartbeats 800000 in
theorem eventually_small (K : Heart.Bundle R S.width) {L a : ℕ} (le : a ≤ L) (large : a₀ ≤ K.tw 1) (H) :
    ∀ᶠ C in atTop, ∀ P : Probe K γ.n L, P.v.C * P.C = C → Adapted R P.sites H → Small γ.emb.toOpHom r (P.marks γ.filter a) := by
  have : IsHard (lin (UltraPower R γ.filter)) := .map γ.emb.toLin.toEmb
  let κ (j : Option S.Spot) : Jets.Idx := j.elim (K.cx.V 0) fun _ => K.cx.V 1
  have rat := (Marked.isRational_toric γ (moveBy H) H (fun _ => rfl) (Heart.commute_odd (moveBy H)) div (d := K.tw 1 + a) (by omega)
    (fun j : Option S.Spot => j.elim .zero (·.mark)) (κ := (κ ·)) (f := fun | none => K.cx.d 0 | some _ => (1 : Matrix (K.cx.V 1) (K.cx.V 1) _))
    (fun | none => ⟨_, K.cx.maps 0⟩ | some _ => ⟨_, Jets.Scale.maps_one (a := 0)⟩))
  obtain ⟨c, f, model⟩ := exists_model rat fun _ => Marked.finDim_toric ..
  have c0 := model.1
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const (lt_min pos one_pos), eventually_gt_atTop 0] with C small C0 P eq h
  obtain ⟨m, rat, dim, type⟩ := exists_scaled γ.emb.toOpHom f (r := c / C) (by positivity) (le_min_iff.1 small).2
  obtain ⟨e, d, odd⟩ := h.odd
  suffices HasType (P.marks γ.filter a) _ from let ⟨θ, e⟩ := this.exists_unit type
    ⟨(rdim_img_unit _ θ).ge.trans (e none ▸ dim.trans (le_min_iff.1 small).1), θ, fun j => e j ▸ rat j⟩
  refine hasType_of (fun j => lim_mono fun i => inf_le_inf_left _ (Real.cond_mono _ le_top)) e ((P.lies_marks a).mono d.subset_compl_right) fun s v => ?_
  obtain ⟨v, rfl⟩ := (UltraPower.mk_surjective γ.filter).comp_left v
  rw [show solutions _ s _ = lim γ.filter fun i => solutions (P.marksAt a · i) s (copyAlong e <| v · i) by simp [lim_iInf, Marked.mk_copyAlong, solutions, Probe.marks], ← mul_div_assoc, mul_comm _ c]
  have t := (γ.tendsto_pair s.insertNone (fun i j => extend v j i) f).const_mul c
  rw [map_extend (UltraPower.mk γ.filter) v] at t
  refine eq_div_of_mul_eq (by positivity) (tendsto_nhds_unique ((tendsto_realDim ..).mul_const _) (t.congr_dist (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p =>
    (model.2 s.insertNone ε p).mono fun i k => le_of_eq_of_le ?_ (k (extend v · i)))))
  rw [Real.dist_eq, sub_zero, Real.dist_eq, abs_abs, abs_sub_comm]
  refine congrArg (|· - _|) (eq_div_of_mul_eq (by have := γ.volume_pos S i; rw [Marked.card_turn]; positivity) ?_)
  classical
  have := (P.shows' eq h i le).dim_eq (Flat.problem (Subtype.val : s.insertNone → _) (v · i))
  rw [Flat.val_problem, show Flat.map _ (Heart.odd (moveBy H)) = _ from Flat.map_problem _ _ (Heart.odd (moveBy H)).toRingHom, Flat.eval_problem] at this
  rw [mul_assoc, mul_comm, show (extend v · i) = _ from map_extend (Pi.evalRingHom _ i) v]
  refine .trans (congrArg₂ (fun n (X : Submodule R R) => n * rdim R X) (by simp) ?_) (this.symm.trans (.trans (b := rdim R ((K.on (stage S (γ.n i) H) (γ.n i) a).solve s (v · i))) ?_
    (congrArg (fun X : Submodule R _ => rdim R X) (Submodule.ext fun x => ?_))))
  · ext; simp only [Submodule.mem_inf, Submodule.mem_iInf, Subtype.forall, Finset.forall_mem_insertNone, and_assoc, Option.elim, ← odd]; rfl
  · have : FinDim R (K.on (stage S (γ.n i) H) (γ.n i) a).top := Marked.finDim_inf
    rw [Marked.rdim_solve_eq_dim, Marked.Conds.ofTuple, Set.image_eq_range]; simp only [one_mul]; rfl
  have one y : Marked.pulled (stage (R := R) S (γ.n i) H) (γ.n i) (1 : Matrix (K.cx.V 1) (K.cx.V 1) _) y = y := by
    exact (congrArg (Matrix.vecMul y) (((Matrix.compRingEquiv ..).toRingHom.comp ((stage (R := R) S (γ.n i) H).pull (γ.n i)).toRingHom.mapMatrix).map_one)).trans (Matrix.vecMul_one y)
  simp only [Marked.mem_solve, Finset.forall_mem_insertNone]
  refine and_assoc.trans (and_congr .rfl (and_left_comm.trans (and_congr .rfl (and_congr ?_ (forall₂_congr fun p _ => ?_)))))
  · simp [Marked.toricSpace, Blocks.Mark.map_zero (S.units_pos (γ.pos i)), funext_iff]; rfl
  · exact iff_of_eq (congrArg (· ∈ Submodule.pi .univ fun _ => (S.marked R (S.units (γ.n i))).mark p.mark) (one _).symm)

variable (S) in
theorem exists_rig (K : Heart.Probes R S.width) (L) (large : a₀ ≤ K.src.tw 1 ∧ a₀ ≤ K.tgt.tw 1 ∧ a₀ ≤ K.mid.tw 1) : ∃ P : Rig K γ.n L,
    Small γ.emb.toOpHom r (P.src.marks γ.filter 0) ∧ Small γ.emb.toOpHom r (P.tgt.marks γ.filter 0) ∧ ∀ a ≤ L, Small γ.emb.toOpHom r (P.mid.marks γ.filter (a : ℕ)) := by
  have one (K : Heart.Bundle R S.width) (L) (large : a₀ ≤ K.tw 1) :
      ∀ᶠ C in atTop, ∃ P : Probe K γ.n L, P.v.C * P.C = C * C ∧ ∀ a ≤ L, Small γ.emb.toOpHom r (P.marks γ.filter (a : ℕ)) := by
    obtain ⟨T, c, ex⟩ := exists_toricTestObject γ K L
    obtain ⟨H, h, -⟩ := exists_adapted R c Set.countable_empty (by simp)
    filter_upwards [ex, tendsto_mul_self_atTop.eventually ((Set.finite_Iic L).eventually_all.2 fun a l => eventually_small γ div pos K l large H)] with C ⟨P, s, a, b⟩ k
    exact ⟨P, by rw [a, b], fun _ l => k _ l P (by rw [a, b]) (h.mono s.subset)⟩
  obtain ⟨C, ⟨x, a, p⟩, ⟨y, b, q⟩, M, c, r⟩ := ((one _ 0 large.1).and ((one _ 0 large.2.1).and (one _ L large.2.2))).exists
  exact ⟨⟨x, y, M, _, a, b, c⟩, p 0 le_rfl, q 0 le_rfl, r⟩
end GaussianVarieties.Descent
